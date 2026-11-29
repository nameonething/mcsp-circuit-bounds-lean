"""Check seed-tight padding blocks, orbit cardinalities and six-independent labels."""
from itertools import combinations
from math import comb


def xor(words):
    x=0
    for a in words: x ^= a
    return x


def statistics(points):
    points=sorted(points); n=len(points); index={x:i for i,x in enumerate(points)}
    rel=[]; rows=[]
    for i,j in combinations(range(n),2):
        k=index.get(points[i]^points[j],-1)
        if k>j: rel.append((1<<i)|(1<<j)|(1<<k))
    for row in rel:
        for x in rows: row=min(row,row^x)
        if row: rows.append(row); rows.sort(reverse=True)
    rk=n-len(rows)
    full=(1<<n)-1
    for ids in combinations(range(n),rk):
        mask=sum(1<<i for i in ids)
        while True:
            old=mask
            for t in rel:
                if (t&~mask).bit_count()==1: mask|=t
            if mask==old: break
        if mask==full: break
    else: raise AssertionError('formal rank not attained')
    assert xor(points)==0 and len(points)==len(set(points)) and 0 not in points
    return n,len(rows),len(rel)-len(rows)


def run():
    blocks=[(1,2,4,8,15),(1,2,4,8,16,31),(1,2,3),(1,2,3,4,5,6,8,16,32,63)]
    assert list(map(statistics,blocks))==[(5,0,0),(6,0,0),(3,1,0),(10,3,1)]
    for p in range(1,14):
        h=p.bit_length(); q=p-h
        if q<0: continue
        sums=1
        for j in range(q+1):
            size=comb(q,j)
            for _ in range(1<<h): sums|=sums<<size
        assert sums==(1<<((1<<p)+1))-1
    n=6; labels=[]
    pairs=list(combinations(range(n),2))
    for x in range(1<<n):
        diagonal=((1<<n)-1)^x
        labels.append(diagonal | sum((((x>>i)&(x>>j))&1)<<(n+k) for k,(i,j) in enumerate(pairs)))
    sums={0}
    for r in (1,2,3):
        for subset in combinations(labels,r):
            word=xor(subset); assert word not in sums; sums.add(word)
    print('Four seed-tight padding blocks, 13 orbit-count ranges and',len(sums),'distinct short label sums passed.')


if __name__=='__main__': run()
