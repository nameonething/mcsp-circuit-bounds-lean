"""Regenerate and compare the full 20-gate exclusion and its 1,200 cofactor records."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
from verify_six import native


HERE = Path(__file__).resolve().parent
DIGEST = "788f16d775fa3e5e8e3b03d4a18568245da79674acf3af4fe38fe8b262c31764"


def check(command, *expected):
    proc = subprocess.run(command, check=True, capture_output=True, text=True)
    for line in expected:
        if line not in proc.stdout.splitlines():
            raise ValueError(f"Missing {line!r} in {proc.stdout!r}")
        print(line, flush=True)


def main():
    compiler, runner, flag = native()
    with tempfile.TemporaryDirectory() as raw:
        p = Path(raw)
        cmd = {}
        for name in ("MuxCanonicalTwenty", "MuxFinalGroups", "MuxRestoreTwo"):
            exe = p / (name + ".exe")
            subprocess.run([compiler, flag+"nologo", flag+"optimize+", flag+"out:"+str(exe), str(HERE/(name+".cs"))], check=True)
            cmd[name] = runner + [str(exe)]
        profiles = str(p / "profiles.bin")
        records = p / "records.bin"
        check([sys.executable, "-B", str(HERE / "mux-final-profiles.py"), str(HERE), profiles],
              "Eligible absorbing truth tables 134")
        for k,n,z,u in [(0,300350,861160,1541640),(1,16991332,55866993,97054995)]:
            check(cmd["MuxCanonicalTwenty"]+[str(k)],
                  f"pairs {k}, tested {n} cores, output trials {z} / {u}, possible False / False")
        check(cmd["MuxCanonicalTwenty"]+["4","known21"], "Known 21-gate example survives: True")
        check(cmd["MuxFinalGroups"]+[profiles,str(records)],
              "free 6: 44148 singleton splits, 1200 exact cofactor wirings",
              "free 7: 2048 singleton splits, 0 exact cofactor wirings",
              "free 8: 256 singleton splits, 0 exact cofactor wirings",
              "two retained groups: 313693 topologies 12468915 signed circuits 709691292 flag and root trials 46452 singleton splits; completion code 0")
        data = records.read_bytes()
        assert len(data) == 1200 * 27 and hashlib.sha256(data).hexdigest() == DIGEST
        assert data == (HERE/"cofactors.bin").read_bytes()
        print("Reproduced every byte of the shipped cofactor catalogue.", flush=True)
        for control in ("known16","known21"):
            check(cmd["MuxFinalGroups"]+[control],control+" positive control recognized True")
        check(cmd["MuxRestoreTwo"]+[str(records)],"1200 cofactors, 0 pass both singleton extensions, 0 option pairs, 0 acyclic pair-wirings, zero full extensions")
        check(cmd["MuxRestoreTwo"]+["known21"],"restores both data in a known 21-gate circuit True")
        audit=[sys.executable,"-B",str(HERE/"mux-restore-singletons.py")]
        check(audit+[str(records)],"Cofactor records 1200","Number of individually restorable addresses and record counts [(0, 1200)]")
        check(audit+["known21"],"Restorable missing addresses [3, 7]")
        print("All twenty-gate cases excluded.", flush=True)


if __name__ == "__main__":
    main()
