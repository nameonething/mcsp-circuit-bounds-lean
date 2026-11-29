"""Generate NPN-closed targets and replay the small essential-input exact census."""
import argparse
from itertools import permutations
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def mux_word(free, fixed):
    variables = [a for a in range(8) if free >> a & 1]
    out = 0
    for x in range(8 << len(variables)):
        a = x & 7
        v = x >> (3+variables.index(a)) & 1 if a in variables else fixed >> a & 1
        out |= v << x
    return out


def essential(n, word):
    actual = [i for i in range(n) if any(((word >> x) ^ (word >> (x^(1<<i)))) & 1 for x in range(1<<n))]
    result = 0
    for x in range(1<<len(actual)):
        old = sum((x>>i&1) << j for i,j in enumerate(actual))
        result |= (word>>old&1) << x
    return actual, result


def images(n, word):
    full=(1<<(1<<n))-1
    for order in permutations(range(n)):
        permuted = [sum((x>>j&1)<<b for j,b in enumerate(order)) for x in range(1<<n)]
        for flip in range(1<<n):
            new=sum((word>>(x^flip)&1)<<i for i,x in enumerate(permuted))
            yield new, order, flip, 0
            yield new^full, order, flip, 1


def targets():
    keys = {n:{} for n in range(2,5)}
    table = {}
    for free in [0]+[1<<i for i in range(8)]:
        for fixed in range(256):
            if free & fixed:continue
            essential_bits, word = essential(3+free.bit_count(),mux_word(free,fixed))
            n=len(essential_bits)
            index = None
            if n>=2:
                words=keys[n]
                if word not in words:
                    index=len(set(words.values()))
                    for other,_,_,_ in images(n,word):
                        if other in words: assert words[other] == index
                        words[other]=index
                index=words[word]
            table[free,fixed]=(essential_bits,word,index)
    return keys,table


def generate(folder,csc,runner=None):
    folder.mkdir(parents=True,exist_ok=True)
    exe=folder/"SmallAigCensus.exe"
    subprocess.run([str(csc),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"SmallAigCensus.cs")],check=True)
    keys,_=targets()
    for n in range(2,5):
        path=folder/f"targets-{n}.txt"
        path.write_text("".join(f"{word} {i}\n" for word,i in sorted(keys[n].items())))
        command=[str(exe),str(n),str({2:3,3:6,4:8}[n]),str(path),str(folder/f"matches-{n}.txt")]
        subprocess.run(([str(runner)] if runner else [])+command,check=True)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("folder",type=Path)
    parser.add_argument("--csc",type=Path,required=True)
    parser.add_argument("--runner",type=Path)
    args=parser.parse_args()
    generate(args.folder.resolve(),args.csc,args.runner)


if __name__=="__main__":
    main()
