"""Export ordinary three-free circuits and test their allowed three-gate insertions."""
from itertools import combinations, product
from nets import Network

def ordinary(codes):
    rows=64;mask=(1<<64)-1
    words=[sum(1<<u for u in range(rows) if u>>j&1) for j in range(6)]
    source=[divmod(z,128) for z in codes]
    for a,b in source:
        words.append((words[a//2]^(mask if a&1 else 0))&(words[b//2]^(mask if b&1 else 0)))
    truth=words[-1]
    for sel in combinations(range(6),3):
        data=[i for i in range(6) if i not in sel]
        names=[None]*6
        for j,k in enumerate(sel):names[k]=2*(j+1)
        extras=0
        active=0
        for address in range(8):
            local=0
            for t in range(8):
                row=sum((address>>j&1)<<k for j,k in enumerate(sel))+sum((t>>j&1)<<k for j,k in enumerate(data))
                local|=(truth>>row&1)<<t
            if local==255:extras|=1<<address
            elif local!=0:
                if local not in (170,85,204,51,240,15):break
                d=(170,85,204,51,240,15).index(local)
                if names[data[d//2]] is not None:break
                names[data[d//2]]=2*(4+address)+(d&1)
                active|=1<<address
        else:
            if active.bit_count()!=3: continue
            def cv(x):
                k=x//2
                return (names[k]^(x&1)) if k<6 else x+12
            rec=(active,2*(12+len(source)-1),[(cv(a),cv(b)) for a,b in source])
            assert Network(rec).ones==extras
            yield rec



def examine(net,missing):
    opts=net.clamps()
    want={i:net.slabs[i] for i in missing}
    result={kind:set() for kind in ('serial','parallel','double')}
    basevals,_=net.evaluate(0,0)
    signed=set(basevals)|{net.mask^v for v in basevals}
    pair={v&w for v,w in product(signed,repeat=2)}
    single=[]
    for first,ia in opts:
        vals,off=net.evaluate(first,ia);delta=off^net.base
        single.append((first,ia,off,set(vals)|{net.mask^v for v in vals}))
        for i,s in want.items():
            if s&~delta==0 and any(delta&w==s for w in pair):result['serial'].add(i)
    for first,ia,off,newguards in single:
        for second,ib in opts:
            _,on=net.evaluate(first|second,(ia&~second)|ib)
            delta=on^net.base
            flip=on^off
            for i,s in want.items():
                if i not in result['parallel'] and s&~delta==0 and any(delta&w==s for w in signed):
                    result['parallel'].add(i)
                difference=off^net.base^s
                if i not in result['double'] and difference&~flip==0 and any(flip&w==difference for w in newguards):
                    result['double'].add(i)
    return result


def with_control(record, address, split):
    # Compute the other data cofactor as a spare candidate guard. The ordinary
    # mux with a fresh selector t then uses (~t & F0) | (t & F1) in three gates.
    free, root, ordinary = record
    gates = ordinary.copy()
    assert not free >> address & 1
    def both(a,b):
        result = 2*(12+len(gates))
        gates.append((a,b))
        return result
    selectors = [2*(i+1)+(1^((address>>i)&1)) for i in range(3)]
    at = both(both(*selectors[:2]), selectors[2])
    # The signed spare output is XOR(F0, address-indicator), absent from the live cone.
    both(both(root,at^1)^1,both(root^1,at)^1)
    if split:
        root = both(root^1,1)^1  # F0 OR physical zero on two separate input sockets.
    return free,root,gates


