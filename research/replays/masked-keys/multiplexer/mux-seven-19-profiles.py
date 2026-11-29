"""Profile filters for the inverse census from four and five free data."""
from pathlib import Path
import sys

base=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
sys.path.insert(0,str(base))
from mux_deletion import run, submasks

lower,_=run(base/'mux_two_eight.tsv',base/'mux_three_nine.tsv',False)
for n,bound,count in ((4,10,628),(5,13,1808)):
    table=bytearray(65536)
    for free in range(256):
        if free.bit_count()!=n:
            continue
        for b in range(256):
            score=max(lower[s,(b&~free)|z]+2*(n-s.bit_count())-((b^z)&(free^s)).bit_count()
                      for s in submasks(free) if 2<=s.bit_count()<n for z in submasks(free^s))
            if score<=bound:
                table[(b<<8)|free]=1
    assert sum(table)==count
    (out/f'mux-{n}-reader-allowed.bin').write_bytes(table)
    print(n, 'free data,', count, 'admissible profiles')
if len(sys.argv)>3:
    seven=Path(sys.argv[3]).read_bytes();full=Path(sys.argv[4]).read_bytes()
    union=bytes(int(any(seven[i:i+256])) for i in range(0,65536,256))
    extra=bytes(x&(1^y) for x,y in zip(union,full))
    assert [i for i,v in enumerate(extra) if v]==[23,43,77,113,142,178,212,232]
    print(sum(union), 'seven-data baselines,', sum(extra), 'new relative to full-data profiles')
    (out/'mux-seven-18-extra.bin').write_bytes(extra)
