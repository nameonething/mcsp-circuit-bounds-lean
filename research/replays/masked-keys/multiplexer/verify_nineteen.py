"""Rebuild the finite proof for the 19-gate multiplexer with one fixed datum."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import os
import shutil
import struct
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
PROFILE_HASHES = {
    4: "19ba58625ba6c9de9fc272510e93fb7661c1b1b85eae345d237bc7c8875aa671",
    5: "f4d0f07ada9b203eabd4124c82df836e5ffc129665f16184ffe3a513f6fade57",
    7: "d54575a6076fe84ad2e41d451fce4072532e1448bd5b35f1c05d7f5989efb871",
    8: "26d4c2443e7aa3c4f4258baca2f7a0e046f6227e14fb8aceaa1979767c74a8cb",
}
CATALOG_HASHES = {
    (4, 0): "6a14a7d798467f0fcff507910671aaf2572a0d481b9071fd729e81ce9df37815",
    (4, 1): "3b4b8b06d16a22978515177ba6ccf61fb849c70d886f5d0b2784234dbb54c38f",
    (4, 2): "b5ad1602dc36a365ffa753b3411d2c1274ae29d5149516f0aee44a26c7a0b684",
    (5, 0): "4da28c17ba9b2ba4cc0d733b8a4357bedbce3af2c4bfcc98c9c5c202fb824629",
    (5, 1): "3da531171511b4dc83a5f9d704086729f202d3b1815c8d1e3d729c88a53f3622",
    (5, 2): "9fc9be2aa915a84ddf277062a14adaa2fc140d80f1cfcb44492bb5820be897eb",
}


def source(name):
    for root in (HERE, HERE.parent):
        path = root / name
        if path.is_file():
            return path
    raise FileNotFoundError(name)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def native():
    if os.name == "nt":
        for folder in ("Framework64", "Framework"):
            path = Path(os.environ["WINDIR"]) / "Microsoft.NET" / folder / "v4.0.30319" / "csc.exe"
            if path.is_file():
                return str(path), [], "/"
        if shutil.which("csc"):
            return shutil.which("csc"), [], "/"
    if shutil.which("mcs") and shutil.which("mono"):
        return shutil.which("mcs"), [shutil.which("mono")], "-"
    raise SystemExit("Use the .NET Framework C# compiler on Windows, or mcs with Mono.")


def check(command, *expected):
    result = subprocess.run([str(arg) for arg in command], check=True, capture_output=True, text=True)
    lines = result.stdout.splitlines()
    for line in expected:
        require(line in lines, f"Expected {line!r}, got {lines!r}")
    return lines


def python(name, *args):
    return [sys.executable, "-B", source(name), *args]


def build_profiles(tmp, leaf_exe):
    sys.path.insert(0, str(source("mux_census.py").parent))
    from mux_census import targets
    from mux_deletion import run, submasks

    five_words, two, three = (tmp / name for name in ("target-five.bin", "pair.tsv", "triple.tsv"))
    with five_words.open("wb") as handle:
        for word, group in targets()[1].items():
            handle.write(struct.pack("<Ii", word, group))
    check(leaf_exe + [two, "8", five_words], "8 gates: 1200765 wirings, 486356960 final evaluations, 34 matched classes")
    require(two.read_text().splitlines() == source("mux_two_eight.tsv").read_text().splitlines(), "two-free leaf mismatch")
    check(leaf_exe + [three, "7"], "1720320 targets, 30 classes", "7 gates: 15440 wirings, 2187440 final evaluations, 0 matched classes")
    triples = [tuple(map(int, row.split())) for row in three.read_text().splitlines()]
    require(len(triples) == len({index for index, _, _ in triples}) == 1792 and all(cost == 8 for _, _, cost in triples),
            "three-free floor failed")
    lower, _ = run(two, three, False)
    require([min(v for (p, _), v in lower.items() if p.bit_count() == n) for n in (3, 4, 5)] == [8, 10, 13],
            "cofactor floors failed")
    print("Rebuilt the two-free leaf census and verified all 1,792 three-free cofactors require at least 8 gates.", flush=True)
    tables = {}
    for n, threshold, expected in ((4, 10, 628), (5, 13, 1808), (7, 18, 1088), (8, 20, 134)):
        table = bytearray(256 if n == 8 else 65536)
        for p in range(256):
            if p.bit_count() != n:
                continue
            for b in range(256):
                allowed = all(lower[s, (b & ~p) | z] + 2 * (n - s.bit_count()) - ((b ^ z) & (p ^ s)).bit_count() <= threshold
                              for s in submasks(p) if 2 <= s.bit_count() < n for z in submasks(p ^ s))
                table[b if n == 8 else (b << 8) | p] = int(allowed)
        require(sum(table) == expected and sha256(table).hexdigest() == PROFILE_HASHES[n], f"unexpected {n}-data profiles")
        tables[n] = tmp / f"profile-{n}.bin"
        tables[n].write_bytes(table)
    seven, full = tables[7].read_bytes(), tables[8].read_bytes()
    union = [int(any(seven[256*b:256*(b+1)])) for b in range(256)]
    require(sum(union) == 142 and all(a <= b for a, b in zip(full, union)), "old baseline inclusion failed")
    extra = bytes(x - y for x, y in zip(union, full))
    require([i for i, bit in enumerate(extra) if bit] == [23, 43, 77, 113, 142, 178, 212, 232], "eight new baselines differ")
    tables["extra"] = tmp / "extra.bin"
    tables["extra"].write_bytes(extra)
    print("Profile counts 628, 1,808, 1,088 and 134 verified by SHA-256. The 142 seven-free baselines add exactly eight.", flush=True)
    return tables


def outer_frontier(cmd, profile, tmp):
    for k, cores, constant, other, cliques, guards in ((0, 300350, 861160, 1541640, 672, 2000),
                                                        (1, 16991332, 55866993, 97054995, 141, 255)):
        check(cmd + [k, 7, 4, profile],
              f"completed cliques {cliques}, groupings {cliques}, complete guard wirings {guards}",
              f"pairs {k}, tested {cores} cores, output trials {constant} / {other}, possible False / False")
        print(f"Excluded {k} common-reader pairs over {cores:,} normalized cores.", flush=True)
    control = bytearray(65536)
    control[(87 << 8) | 122] = 1
    target = tmp / "global-control.bin"
    target.write_bytes(control)
    require("global wiring groups=5 free=122 baseline=87" in check(cmd + [0, 5, 3, target]), "joint wiring positive control failed")


def flag_groups(cmd, tables, tmp):
    old, new = tmp / "old-groups.bin", tmp / "new-groups.bin"
    check(cmd + [tables[8], old], "free 6: 44148 singleton splits, 1200 exact cofactor wirings",
          "free 7: 2048 singleton splits, 0 exact cofactor wirings",
          "two retained groups: 313693 topologies 12468915 signed circuits 709691292 flag and root trials 46452 singleton splits; completion code 0")
    data = old.read_bytes()
    require(len(data) == 1200*27 and sha256(data).hexdigest() == "788f16d775fa3e5e8e3b03d4a18568245da79674acf3af4fe38fe8b262c31764",
            "old cofactor catalogue differs")
    check(python("mux-restore-singletons.py", old), "Cofactor records 1200", "Number of individually restorable addresses and record counts [(0, 1200)]")
    check(python("mux-restore-singletons.py", "known21"), "Restorable missing addresses [3, 7]")
    check(cmd + [tables["extra"], new], "free 6: 16 singleton splits, 0 exact cofactor wirings",
          "free 7: 0 singleton splits, 0 exact cofactor wirings",
          "two retained groups: 313693 topologies 12468915 signed circuits 709691292 flag and root trials 16 singleton splits; completion code 0")
    require(new.stat().st_size == 0, "unexpected extra-baseline cofactor")
    print("The original 1,200 triple-pair records reproduced and failed restoration. The eight additional baselines supplied zero records.", flush=True)


def catalogues(commands, tables, tmp):
    records = {}
    for n, counts in ((4, (24, 24, 24)), (5, (200, 77, 32))):
        files = []
        for k, count in enumerate(counts):
            output = tmp / f"reader-{n}-{k}.txt"
            cmd = commands["MuxTwoPairCatalog" if k == 2 else "MuxReaderCatalog"]
            check(cmd + [k, n, n-2, tables[n], output], f"catalogue records {count}, distinct {count}")
            lines = output.read_text().splitlines()
            digest = sha256(("\n".join(sorted(lines)) + "\n").encode()).hexdigest()
            require(len(set(lines)) == len(lines) == count and digest == CATALOG_HASHES[n, k], f"reader wires differ for {n}, {k}")
            files.append(output)
        records[n] = files
        print(f"{n} free data, catalogue records by common-reader pairs {counts}.", flush=True)
    check(python("mux-check-reader-records.py", *records[4], *records[5]), "Ordinary circuits verified 381 total input rows 88320")
    check(python("mux-regular-orbits.py", *records[4]), "15 0 48 12", "60 3 24 12", "number of distinct cofactors in these cube orbits 24")
    universe = sum(1 << (8-p.bit_count()) for p in range(256) if p.bit_count() == 4)
    require(universe == 1120, "four-free cofactor count differs")
    print("All 88,320 circuit rows passed. The four-free list covers two size-12 orbits, or 24 of 1,120 cofactors.", flush=True)
    return records


def restore(cmd, records, tmp):
    for data, needed, count, serial, parallel in ((4, 1, 72, 6288, 13854), (5, 2, 309, 35362, 67436)):
        check(cmd + [needed, "both", *records[data]], f"records {count}, serial {serial}, parallel {parallel}, no requested insertion")
        check(python("mux-check-bad-restore.py", needed, *records[data]), f"No restoration, records/serial/parallel {count} {serial} {parallel}")
        print(f"Native and Python restoration checks agree on {count} records, {serial:,} serial and {parallel:,} parallel tests, zero matches.", flush=True)
    check(python("mux-check-reader-records.py", "controls", tmp))
    for n, needed in ((4, 1), (5, 2)):
        for mode in ("serial", "parallel"):
            lines = check(cmd + [needed, mode, tmp / f"mux-{n}-restore-control.txt"])
            require(any(row.startswith(mode.upper() + " ") for row in lines), f"{n}-data {mode} positive control failed")
    print("All four serial and parallel restoration controls passed.", flush=True)


def upper_bound():
    rows = 0
    for missing in range(8):
        for fixed in (0, 1):
            free = [i for i in range(8) if i != missing]
            for s in range(8):
                low = s & 1
                for word in range(128):
                    data = [fixed]*8
                    for k, i in enumerate(free):
                        data[i] = (word >> k) & 1
                    values = []
                    used = 0
                    for first in range(0, 8, 2):
                        if first == (missing & ~1):
                            select_other = low ^ (missing & 1)
                            answer = (select_other & data[missing ^ 1]) if fixed == 0 else ((1 ^ select_other) | data[missing ^ 1])
                            used += 1
                        else:
                            answer = ((1 ^ low) & data[first]) | (low & data[first+1])
                            used += 3
                        values.append(answer)
                    for shift in (1, 2):
                        bit = (s >> shift) & 1
                        used += 3 * (len(values) // 2)
                        values = [((1 ^ bit) & x) | (bit & y) for x, y in zip(values[::2], values[1::2])]
                    require(used == 19 and values == [data[s]], "upper circuit failed")
                    rows += 1
    print(f"The 19-gate upper circuits checked on {rows:,} input rows across all sixteen fixed choices.", flush=True)


def main():
    compiler, runner, flag = native()
    upper_bound()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        commands = {}
        for name in ("MuxThree", "MuxSevenFrontier", "MuxFinalGroups", "MuxReaderCatalog", "MuxTwoPairCatalog", "MuxBadRestore"):
            exe = tmp / (name + ".exe")
            subprocess.run([compiler, flag+"nologo", flag+"optimize+", flag+"out:"+str(exe), str(source(name+".cs"))], check=True)
            commands[name] = runner + [str(exe)]
        tables = build_profiles(tmp, commands["MuxThree"])
        with ThreadPoolExecutor(max_workers=2) as pool:
            frontier = pool.submit(outer_frontier, commands["MuxSevenFrontier"], tables[7], tmp)
            groups = pool.submit(flag_groups, commands["MuxFinalGroups"], tables, tmp)
            records = catalogues(commands, tables, tmp)
            restore(commands["MuxBadRestore"], records, tmp)
            frontier.result()
            groups.result()
    print("Every seven-free cofactor has exact De Morgan gate count 19.", flush=True)


if __name__ == "__main__":
    main()
