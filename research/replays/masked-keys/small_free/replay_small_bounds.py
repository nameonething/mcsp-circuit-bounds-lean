"""Full lower-bound replay and comparison against all 4,864 live-circuit witnesses."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import shutil
import struct
import subprocess

import clamp_eight
import lower_small
import mux_census
import record_eight
import verify_small_profiles as upper

HERE=Path(__file__).resolve().parent


def replay(folder,csc,runner,cached_nine=None):
    folder.mkdir(parents=True,exist_ok=True)
    ordinary=upper.run(HERE)
    lower_small.generate(folder,csc,runner)
    small,rows=lower_small.targets()
    witnessed={}
    for n in range(2,5):
        found={}
        for line in (folder/f"matches-{n}.txt").read_text().splitlines():
            idx,g,word,*gates=map(int,line.split())
            assert idx==small[n][word] and len(gates)==g and idx not in found
            found[idx]=g
        assert set(found)==set(small[n].values())
        witnessed[n]=found
    for key,(axes,word,idx) in rows.items():
        assert ordinary[key]==(witnessed[len(axes)][idx] if idx is not None else 0)

    exe=folder/"MuxThree.exe"
    subprocess.run([str(csc),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"MuxThree.cs")],check=True)
    cmd=([str(runner)] if runner else [])+[str(exe)]
    _,pair_registry,_=mux_census.targets()
    pairbin=folder/"two-targets.bin"
    pairbin.write_bytes(b"".join(struct.pack("<Ii",word,idx) for word,idx in sorted(pair_registry.items())))
    pair_path=folder/"two-lower.tsv"
    subprocess.run([*cmd,str(pair_path),"8",str(pairbin)],check=True)
    pair=dict(tuple(map(int,line.split())) for line in pair_path.read_text().splitlines())
    assert len(pair)==39
    for (f,b),g in ordinary.items():
        if f.bit_count()==2:
            assert pair[pair_registry[lower_small.mux_word(f,b)]]==g

    tri_path=folder/"three-lower.tsv"
    if cached_nine:
        data=cached_nine.read_bytes()
        normalized=data.replace(b"\r\n",b"\n")
        assert sha256(normalized.replace(b"\n",b"\r\n")).hexdigest()=="7802ab6e821ea849311b291168da9e1195cc7d578fa09eaceef1f46cb4552851"
        tri_path.write_bytes(data)
    else:
        subprocess.run([*cmd,str(tri_path),"9"],check=True)
    tri={code:g for code,_,g in (map(int,line.split()) for line in tri_path.read_text().splitlines())}
    assert len(tri)==1792
    assert Counter(tri.values())=={8:544,9:688,10:560}

    record_eight.generate(folder,HERE/"MuxThree.cs",csc,runner)
    clamp_eight.run(folder)
    exceptions=set()
    for f,b,i in record_eight.CASES:
        assert ordinary[f^(1<<i),b]==9 and ordinary[f^(1<<i),b|(1<<i)]==8
        exceptions.update(key for key,_ in upper.symmetries(f,b))
    assert len(exceptions)==80
    for (f,b),g in ordinary.items():
        if f.bit_count()!=3:continue
        key=sum((2 if f>>i&1 else b>>i&1)*3**i for i in range(8))
        low=tri[key]
        for i in range(8):
            if f>>i&1:
                rest=f^(1<<i)
                vals=ordinary[rest,b],ordinary[rest,b|(1<<i)]
                low=max(low,1+max(vals),2+min(vals))
        if (f,b) in exceptions:low=max(low,11)
        assert low==g,(f,b,low,g)
    print("All 4864 live-circuit upper bounds equal the proved lower bounds.")


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("folder",type=Path,help="directory for the generated census files")
    p.add_argument("--csc",type=Path,help="C# compiler (autodetected on Windows and Mono)")
    p.add_argument("--runner",type=Path,help="optional executable runner, e.g. mono")
    p.add_argument("--cached-nine",type=Path,help="optional verified nine-gate TSV in place of the fresh nine-gate run")
    a=p.parse_args()
    csc=a.csc or (Path(os.environ["WINDIR"])/"Microsoft.NET/Framework64/v4.0.30319/csc.exe"
                  if os.name=="nt" else shutil.which("mcs"))
    runner=a.runner or (shutil.which("mono") if os.name!="nt" else None)
    if not csc:p.error("supply --csc with a C# compiler")
    replay(a.folder.resolve(),csc,runner,a.cached_nine)
