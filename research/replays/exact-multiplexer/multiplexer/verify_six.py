"""Rebuild the five-input leaves and the complete fifteen-gate/six-data exclusion."""
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
from mux_census import targets


HERE = Path(__file__).resolve().parent


def native():
    if os.name == "nt":
        for arch in ("Framework64","Framework"):
            p = Path(os.environ["WINDIR"])/"Microsoft.NET"/arch/"v4.0.30319"/"csc.exe"
            if p.is_file():
                return str(p), [], "/"
        if shutil.which("csc"):
            return shutil.which("csc"), [], "/"
    if shutil.which("mcs") and shutil.which("mono"):
        return shutil.which("mcs"),[shutil.which("mono")],"-"
    raise SystemExit("Use the .NET Framework C# compiler on Windows, or mcs with mono.")


def checked(command, last):
    out = subprocess.run(command,check=True,capture_output=True,text=True).stdout.splitlines()
    if not out or out[-1] != last:
        raise RuntimeError(f"Expected {last!r}, got {out[-3:]!r}")
    print(last,flush=True)


def verify_control():
    for row in range(512):
        s = row & 7
        data = [(row>>(3+i))&1 for i in range(6)]
        num = 0
        def mux(b,x,y):
            nonlocal num
            num += 3
            return ((1-b)&x) | (b&y)
        a = [mux(s&1,data[i],data[i+1]) for i in (0,2,4)]
        b = (s>>1)&1
        low = mux(b,a[0],a[1])
        high = (1-b)&a[2]
        num += 1
        answer = mux((s>>2)&1,low,high)
        assert num == 16 and answer == (data[s] if s<6 else 0)
    print("The sixteen-gate positive circuit agrees on all 512 inputs.")


def main():
    compiler,runner,flag = native()
    with tempfile.TemporaryDirectory() as raw:
        p = Path(raw)
        exe={}
        for name in ("MuxThree","MuxSixFloor","MuxSixThreePairs"):
            path=p/(name+".exe")
            subprocess.run([compiler,flag+"nologo",flag+"optimize+",flag+"out:"+str(path),str(HERE/(name+".cs"))],check=True)
            exe[name]=runner+[str(path)]
        with (p/"five.bin").open("wb") as f:
            for word,group in targets()[1].items():
                f.write(struct.pack("<Ii",word,group))
        costs=p/"mux_two_eight.tsv"
        checked(exe["MuxThree"]+[str(costs),"8",str(p/"five.bin")],
                "8 gates: 1200765 wirings, 486356960 final evaluations, 34 matched classes")
        assert costs.read_text().splitlines() == (HERE/costs.name).read_text().splitlines()
        for src in ("mux_deletion.py","mux_census.py"):
            shutil.copyfile(HERE/src,p/src)
        allowed=str(p/"allowed.bin")
        checked([sys.executable,"-B",str(HERE/"mux-six-profiles.py"),str(p),allowed],
                "Allowed baseline and free-address pairs 400")
        for k,n,z,u in [(0,6480,15947,29413),(1,300350,861160,1541640),(2,16991332,55866993,97054995)]:
            checked(exe["MuxSixFloor"]+[str(k),allowed],
                    f"pairs {k}, tested {n} cores, output trials {z} / {u}, possible False / False")
        checked(exe["MuxSixThreePairs"]+[allowed],
                "410142 topologies; 16008455 signed; 710468416 flag-root trials; 4354832 singleton splits; any pair-compatible False")
        for cmd in [exe["MuxSixFloor"]+["2",allowed,"known16"],exe["MuxSixThreePairs"]+[allowed,"known16"]]:
            checked(cmd,"Known sixteen-gate six-data example survives True")
        verify_control()
        print("All six-data cofactors require at least sixteen gates.")


if __name__ == "__main__":
    main()
