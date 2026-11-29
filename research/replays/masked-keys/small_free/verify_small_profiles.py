"""Check 102 ordinary live circuit representatives on every one of 4,864 named cofactors."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
PROFILES=({0:8,1:24,2:64,3:30,4:104,5:8,6:18},
          {3:208,4:96,5:384,6:208,7:112,8:16},
          {5:168,6:432,7:704,8:288,9:200},
          {8:544,9:688,10:432,11:128})


def parse(line):
    free,output,*pairs=map(int,line.split(","))
    return free,output,[divmod(x,128) for x in pairs]


def line(record):
    free,output,pairs=record
    return ",".join(map(str,[free,output,*(128*a+b for a,b in pairs)]))


def check(record):
    free,output,gates=record
    data=[i for i in range(8) if (free>>i)&1]
    rows=8<<len(data); mask=(1<<rows)-1
    prim=[sum(((r>>j)&1)<<r for r in range(rows)) for j in range(3+len(data))]
    values=[0,*prim[:3]]+[prim[3+data.index(i)] if i in data else None for i in range(8)]
    def read(s):
        assert 0<=s//2<len(values) and values[s//2] is not None, (free,s)
        return values[s//2]^(mask if s&1 else 0)
    for a,b in gates:
        values.append(read(a)&read(b))
    table=read(output)
    live=set()
    def visit(s):
        wire=s//2
        if wire>=12 and wire not in live:
            live.add(wire)
            for pin in gates[wire-12]:visit(pin)
    visit(output)
    assert len(live)==len(gates)
    ones=0
    for a in range(8):
        slab=sum(1<<r for r in range(a,rows,8))
        if a in data:
            assert (slab&table)==(slab&values[4+a])
        else:
            assert (slab&table) in (0,slab)
            if slab&table:ones|=1<<a
    return ones


def symmetries(free,ones):
    for order in permutations(range(3)):
        for shift in range(8):
            dest=tuple(sum(((a^shift)>>i&1)<<order[i] for i in range(3)) for a in range(8))
            f=sum((free>>i&1)<<dest[i] for i in range(8))
            b=sum((ones>>i&1)<<dest[i] for i in range(8))
            for flip in range(2):
                yield (f,b^((255^f) if flip else 0)),(order,shift,dest,flip)


def transfer(record,sym):
    free,output,gates=record
    order,shift,dest,flip=sym
    fmap=sum((free>>i&1)<<dest[i] for i in range(8))
    sources=[0]+[2*(1+order[i])^(shift>>i&1) for i in range(3)]
    sources.extend(2*(4+dest[i])^flip for i in range(8))
    def move(s):return sources[s//2]^(s&1) if s//2<12 else s
    return fmap,move(output)^flip,[(move(a),move(b)) for a,b in gates]


def run(folder):
    costs={}
    counts=Counter()
    for row in (folder/"small-upper-gates.txt").read_text().splitlines():
        rec=parse(row);free=rec[0];ones=check(rec);counts[free.bit_count()]+=1
        assert (free,ones)==min(k for k,_ in symmetries(free,ones))
        seen=set()
        for key,sym in symmetries(free,ones):
            if key in seen:continue
            assert key not in costs
            image=transfer(rec,sym)
            assert (image[0],check(image))==key
            costs[key]=len(rec[2]);seen.add(key)
    listed={(f,b):s for f,b,s in (map(int,row.split()) for row in (folder/"small-costs.tsv").read_text().splitlines())}
    assert listed==costs
    assert costs.keys()=={(f,b) for f in range(256) if f.bit_count()<=3 for b in range(256) if not f&b}
    for r,hist in enumerate(PROFILES):
        true=Counter(s for (f,b),s in costs.items() if f.bit_count()==r)
        assert true==hist
        print(r,"free;",counts[r],"orbit witnesses;",sum(true.values()),"labeled networks;",dict(sorted(true.items())))
    return costs


if __name__=="__main__":
    run(Path(sys.argv[1]) if len(sys.argv)>1 else HERE)
