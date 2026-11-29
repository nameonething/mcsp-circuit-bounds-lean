"""Verify all ordinary circuit rows and write serial/parallel insertion controls."""
from pathlib import Path
import sys


def decode(record):
    free,root,*packed=map(int,record.split(','))
    return free,root,[divmod(word,128) for word in packed]


def verify(free,root,gates):
    rows=[i for i in range(8) if free & (1<<i)]
    count=1<<len(rows)
    mask=(1<<count)-1
    changed=[]
    for j in range(len(rows)):
        changed.append(sum(1<<u for u in range(count) if (u>>j)&1))
    for s in range(8):
        wires=[0,*[mask*((s>>h)&1) for h in range(3)],*([0]*8)]
        for row,x in zip(rows,changed):
            wires[4+row]=x
        def value(code):
            return wires[code//2] ^ (mask if code&1 else 0)
        for left,right in gates:
            assert left//2 < len(wires) and right//2 < len(wires)
            wires.append(value(left)&value(right))
        v=value(root)
        if s in rows:
            assert v==changed[rows.index(s)]
        else:
            assert v in (0,mask)
    return 8*count


def control(free):
    gates=[]
    def both(u,v):
        result=2*(12+len(gates))
        gates.append((u,v))
        return result
    data=[2*(4+i) if free&(1<<i) else 0 for i in range(8)]
    for j in range(3):
        selector=2*(1+j)
        data=[both(both(selector^1,x)^1,both(selector,y)^1)^1 for x,y in zip(data[::2],data[1::2])]
    both(5,7)
    root,=data
    return ','.join(map(str,[free,root,*(128*min(a,b)+max(a,b) for a,b in gates)]))


if sys.argv[1]=='controls':
    folder=Path(sys.argv[2])
    for n,p in ((4,0b00111100),(5,0b01111100)):
        rec=control(p)
        assert verify(*decode(rec))==8*(1<<n)
        (folder/f'mux-{n}-restore-control.txt').write_text(rec+'\n')
else:
    records=rows=0
    for path in sys.argv[1:]:
        for record in Path(path).read_text().splitlines():
            records+=1
            rows+=verify(*decode(record))
    print('Ordinary circuits verified',records,'total input rows',rows)
