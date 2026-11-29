"""Rebuild the eight-gate census and the three reductions of a size-19 circuit."""
from collections import Counter
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from mux_census import targets
from mux_deletion import run as deletion_bounds, submasks


def toolchain():
    if os.name == "nt":
        framework = Path(os.environ["WINDIR"]) / "Microsoft.NET"
        for name in ("Framework64", "Framework"):
            candidate = framework / name / "v4.0.30319" / "csc.exe"
            if candidate.is_file():
                return str(candidate), [], "/"
        if shutil.which("csc"):
            return shutil.which("csc"), [], "/"
    if shutil.which("mcs") and shutil.which("mono"):
        return shutil.which("mcs"), [shutil.which("mono")], "-"
    raise SystemExit("A C# compiler is needed. Use .NET Framework on Windows or Mono with mcs.")


def check_run(command, expected):
    result = subprocess.run(command, check=True, capture_output=True, text=True)
    lines = result.stdout.splitlines()
    if expected != lines[-1]:
        raise ValueError(f"Unexpected census result. Expected {expected!r}. Got {lines!r}.")
    print(lines[-1], flush=True)


def verify_restrictions(costs):
    sizes, details = deletion_bounds(costs, verbose=False)
    minima = [min(v for (mask, _), v in sizes.items() if mask.bit_count() == r)
              for r in (5, 6, 7)]
    assert minima == [13, 15, 17] and details[255, 0][3] == 20
    def absorbing_scores(free):
        choices = []
        for retained in submasks(free):
            if retained == free or retained.bit_count() < 2:
                continue
            fixed = free ^ retained
            for values in submasks(fixed):
                choices.append((fixed, values, 2 * fixed.bit_count() + sizes[retained, values]))
        return {t: max(value - ((t ^ v) & mask).bit_count() for mask, v, value in choices)
                for t in submasks(free)}

    scores = absorbing_scores(255)
    assert Counter(scores.values()) == {19: 8, 20: 126, 21: 122}
    assert {t for t, score in scores.items() if score == 19} == {0, 15, 51, 85, 170, 204, 240, 255}
    print("Five-, six- and seven-data floors 13, 15, 17. Exactly eight possible absorbing profiles.", flush=True)
    seven = absorbing_scores(127)
    assert Counter(seven.values()) == {17: 4, 18: 64, 19: 60}
    assert {t for t, score in seven.items() if score == 17} == {0, 15, 51, 85}
    print("With datum 7 fixed to zero, exactly four profiles admit the 17-gate deletion bound.", flush=True)


def verify_upper_bounds():
    for row in range(1 << 11):
        address = row & 7
        data = [(row >> (3+i)) & 1 for i in range(8)]
        selector = [(address >> i) & 1 for i in range(3)]
        gate_count = 0

        def conjunction(x, y):
            nonlocal gate_count
            gate_count += 1
            return x & y

        def disjunction(x, y):
            nonlocal gate_count
            gate_count += 1
            return x | y

        def choose(s, x, y):
            return disjunction(conjunction(1-s, x), conjunction(s, y))

        level = data
        for s in selector:
            level = [choose(s, level[i], level[i+1]) for i in range(0, len(level), 2)]
        assert level == [data[address]] and gate_count == 21

        gate_count = 0
        low = [conjunction(int(selector[0] == (i & 1)), int(selector[1] == (i >> 1))) for i in range(4)]
        sides = []
        for offset in (0, 4):
            terms = [conjunction(low[i], data[offset+i]) for i in range(4)]
            sides.append(disjunction(disjunction(terms[0], terms[1]), disjunction(terms[2], terms[3])))
        assert choose(selector[2], sides[0], sides[1]) == data[address] and gate_count == 21
    print("Two explicit 21-gate circuits verified on all 2,048 input rows each.", flush=True)


def verify_seven(commands):
    for k, cores, const, unit in [(0, 154440, 319260, 605232), (1, 16216200, 39868296, 67885584)]:
        check_run(commands["MuxCoreSeven"] + [str(k)],
                  f"pairs {k}, tested {cores} cores, output trials {const} / {unit}, possible False / False")
    check_run(commands["MuxTwoClustersSeven"], "two groups with three and four data: 16950 topologies 281017 signed nodes "
              "11596276 root trials 0 single splits 0 survive")
    check_run(commands["MuxThreeFlagsSeven"], "410142 topologies; 16008455 signed; 358432121 flag-root trials; "
              "0 singleton splits; any pair-compatible False")
    check_run(commands["MuxCoreSeven"] + ["1", "known19"], "Known 19-gate seven-data example survives: True")
    check_run(commands["MuxTwoClustersSeven"] + ["known19"], "Known 19-gate seven-data two-flag example survives: True")
    check_run(commands["MuxThreeFlagsSeven"] + ["known19"], "known seven-data 19-gate example survives True")
    print("All four size-17 cases for a one-datum restriction are excluded.", flush=True)


def main():
    compiler, runner, prefix = toolchain()
    with tempfile.TemporaryDirectory() as scratch:
        temp = Path(scratch)
        commands = {}
        for name in ("MuxThree", "MuxCorePairs", "MuxTwoClusters", "MuxCoreSeven", "MuxTwoClustersSeven",
                     "MuxThreeFlagsSeven"):
            exe = temp / (name + ".exe")
            subprocess.run([compiler, prefix + "nologo", prefix + "optimize+",
                            prefix + "out:" + str(exe), str(HERE / (name + ".cs"))], check=True)
            commands[name] = runner + [str(exe)]
        with (temp / "five.bin").open("wb") as binary:
            for word, group in targets()[1].items():
                binary.write(struct.pack("<Ii", word, group))
        costs = temp / "recomputed.tsv"
        check_run(commands["MuxThree"] + [str(costs), "8", str(temp / "five.bin")],
                  "8 gates: 1200765 wirings, 486356960 final evaluations, 34 matched classes")
        assert costs.read_text().splitlines() == (HERE / "mux_two_eight.tsv").read_text().splitlines()
        verify_restrictions(costs)
        for number, counts in [(0, (154440, 319260, 605232)), (1, (16216200, 39868296, 67885584))]:
            cores, constants, literals = counts
            expected = (f"pairs {number}, tested {cores} cores, output trials {constants} / {literals}, "
                        "possible False / False")
            check_run(commands["MuxCorePairs"] + [str(number)], expected)
        check_run(commands["MuxTwoClusters"], "two open four-data groups: 16950 topologies 281017 signed nodes "
                  "11596276 root trials 0 single splits 0 survive")
        check_run(commands["MuxCorePairs"] + ["4", "known21"], "Known 21-gate example survives: True")
        check_run(commands["MuxTwoClusters"] + ["known21"], "Known 21-gate two-four-group example survives: True")
        verify_upper_bounds()
        print("All three size-19 cases excluded. Both size-21 controls passed.")
        verify_seven(commands)


if __name__ == "__main__":
    main()
