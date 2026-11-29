"""Generate the 134 eligible absorbing truth tables for a full size-twenty circuit."""
from pathlib import Path
import sys

base=Path(sys.argv[1]).resolve(); dest=Path(sys.argv[2]).resolve()
sys.path.insert(0,str(base))
from mux_deletion import run, submasks

lower,_=run(base/'mux_two_eight.tsv',None,False)
profiles=bytes(int(max(lower[free,fixed]+2*(8-free.bit_count())-((truth^fixed)&(255^free)).bit_count()
                       for free in submasks(255) if 2<=free.bit_count()<8
                       for fixed in submasks(255^free))<=20) for truth in range(256))
assert sum(profiles)==134
dest.write_bytes(profiles)
print('Eligible absorbing truth tables', sum(profiles))
