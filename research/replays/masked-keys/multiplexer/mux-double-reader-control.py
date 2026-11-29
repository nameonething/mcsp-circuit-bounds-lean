"""Build a constructive double-reader restoration with an overlapping output cut."""
from pathlib import Path
import sys

gates=[]
def both(a,b):
    wire=2*(12+len(gates))
    gates.append((a,b))
    return wire

def either(a,b):
    return both(a^1,b^1)^1

def choose(s,a,b):
    return either(both(s^1,a),both(s,b))

low=choose(4,choose(2,8,10),choose(2,12,14))
u=both(7,low)
minterm=both(both(3,5),6)
v=either(u,minterm)

def record(mask,out,program):
    return ','.join(map(str,[mask,out,*(128*min(a,b)+max(a,b) for a,b in program)]))
def evaluate(out,program,address,data):
    values=[0,*[(address>>j)&1 for j in range(3)],*[(data>>j)&1 for j in range(8)]]
    def read(s):
        return values[s//2] ^ (s&1)
    for p,q in program:
        values.append(read(p)&read(q))
    return read(out)

base=list(gates)
assert len(base)==13 and v==2*(12+len(base)-1)+1
final=choose(2*(4+4),u,v)
assert len(gates)==len(base)+3
for s in range(8):
    for data in range(32):
        assert evaluate(u,base,s,data)==((data>>s)&1 if s<4 else 0)
        assert evaluate(final,gates,s,data)==((data>>s)&1 if s<5 else 0)
Path(sys.argv[1]).write_text(record(15,u,base)+'\n')
print('Explicit double-reader control agrees on 256 enlarged input rows. Its two added reader gates use opposite input signs.')
