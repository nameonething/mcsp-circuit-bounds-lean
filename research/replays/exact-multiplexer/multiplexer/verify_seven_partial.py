"""Replay the zero- and one-pair cases for an 18-gate seven-free cofactor."""
from pathlib import Path
import hashlib
import subprocess
import tempfile
from mux_deletion import run, submasks
from verify_six import native


HERE=Path(__file__).resolve().parent


def profiles():
    lower,_=run(HERE/"mux_two_eight.tsv",None,False)
    table=bytearray(65536)
    for missing in range(8):
        free=255^(1<<missing)
        for baseline in range(256):
            fixed=baseline&~free
            permitted=all(lower[sub,fixed|z]+2*(7-sub.bit_count())-
                          ((baseline^z)&(free^sub)).bit_count()<=18
                          for sub in submasks(free) if 2<=sub.bit_count()<7
                          for z in submasks(free^sub))
            table[256*baseline+free]=int(permitted)
    assert sum(table)==1088
    assert hashlib.sha256(table).hexdigest()=="d54575a6076fe84ad2e41d451fce4072532e1448bd5b35f1c05d7f5989efb871"
    return bytes(table)


def main():
    compiler,runner,flag=native()
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        allowed=folder/"allowed.bin"
        allowed.write_bytes(profiles())
        print("Built 1,088 admissible pairs from the two-free leaf census.",flush=True)
        exe=folder/"SevenFrontier.exe"
        subprocess.run([compiler,flag+"nologo",flag+"optimize+",flag+"out:"+str(exe),str(HERE/"MuxSevenFrontier.cs")],check=True)
        for k,core,z,u,cliques,wirings in [(0,300350,861160,1541640,672,2000),
                                           (1,16991332,55866993,97054995,141,255)]:
            pr=subprocess.run(runner+[str(exe),str(k),"7","4",str(allowed)],check=True,
                              capture_output=True,text=True)
            lines=pr.stdout.splitlines()
            assert f"pairs {k}, tested {core} cores, output trials {z} / {u}, possible False / False" in lines,lines[-3:]
            counts=next(x for x in lines if x.startswith("completed cliques "))
            assert counts.split(",")[0]==f"completed cliques {cliques}" and counts.endswith(f"complete guard wirings {wirings}"),counts
            print(counts,flush=True)
        control=bytearray(65536)
        control[(87<<8)|122]=1
        control_path=folder/"control.bin"
        control_path.write_bytes(control)
        accepted=subprocess.run(runner+[str(exe),"0","5","3",str(control_path)],check=True,capture_output=True,text=True)
        assert "free=122" in accepted.stdout and "baseline=87" in accepted.stdout,accepted.stdout
        print("The 13-gate five-free positive control passed.",flush=True)
        print("Every remaining 18-gate seven-free candidate has two or three paired readers.")


if __name__=="__main__":
    main()
