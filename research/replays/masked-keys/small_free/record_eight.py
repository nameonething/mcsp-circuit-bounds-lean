"""Record every live size-eight five-input gate list fitting one of three cofactors."""
from argparse import ArgumentParser
from pathlib import Path
from itertools import permutations
import struct
import subprocess
from lower_small import mux_word

HERE=Path(__file__).resolve().parent
CASES=((7,120,1),(22,104,1),(22,105,1))


def targets():
    words={}
    for case,(free,ones,address) in enumerate(CASES):
        f=free^(1<<address); b=ones|(1<<address)
        base=mux_word(f,b)
        slab=sum(1<<r for r in range(address,32,8))
        for order in permutations(range(5)):
            permuted=[sum((x>>j&1)<<i for j,i in enumerate(order)) for x in range(32)]
            for flip in range(32):
                image=sum((base>>(x^flip)&1)<<i for i,x in enumerate(permuted))
                delta=sum((slab>>(x^flip)&1)<<i for i,x in enumerate(permuted))
                for phase in (0,1):
                    key=image^(0xffffffff if phase else 0)
                    words.setdefault(key,set()).add((case,delta))
    return words


def generate(folder,source,csc,runner=None):
    folder.mkdir(parents=True,exist_ok=True)
    words=targets()
    (folder/"eight-targets.bin").write_bytes(b"".join(struct.pack("<Ii",w,0) for w in sorted(words)))
    (folder/"eight-extensions.tsv").write_text("".join(f"{w} {k} {d}\n" for w,pairs in sorted(words.items())
                                                        for k,d in sorted(pairs)))
    code=source.read_text()
    replacements=[
        ("class MuxThree {","class MuxThree {\n    static StreamWriter records;\n    static int[] flags=new int[20];"),
        ("if (best[id]==0)",'''if (limit==8) {records.Write(((uint)value).ToString());
            for (int j=0;j<limit;j++) records.Write(" "+flags[j]); records.WriteLine();}
        if (best[id]==0)'''),
        ("if(g==limit-1)", "flags[g]=128*(2*left[g]+a)+2*right[g]+b; if(g==limit-1)"),
        ("bool external = args.Length>2;",'records=new StreamWriter(args[3]); bool external = args.Length>2;'),
        ("using(var f=new StreamWriter(args[0]))","records.Dispose(); using(var f=new StreamWriter(args[0]))"),
    ]
    for old,new in replacements:
        assert code.count(old)==1,old
        code=code.replace(old,new)
    cs=folder/"RecordEight.cs"; exe=folder/"RecordEight.exe"
    cs.write_text(code)
    subprocess.run([str(csc),"/nologo","/optimize+",f"/out:{exe}",str(cs)],check=True)
    command=[str(exe),str(folder/"eight-summary.tsv"),"8",str(folder/"eight-targets.bin"),
             str(folder/"eight-gates.txt")]
    subprocess.run(([str(runner)] if runner else [])+command,check=True)


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("folder",type=Path); p.add_argument("source",type=Path); p.add_argument("csc",type=Path)
    p.add_argument("--runner",type=Path)
    a=p.parse_args();generate(a.folder.resolve(),a.source.resolve(),a.csc.resolve(),a.runner)
