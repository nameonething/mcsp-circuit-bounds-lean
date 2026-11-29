"""Finite checks for recovering a cover from a public address map and a hidden decoder."""
from collections import Counter
from itertools import combinations, product
from math import comb
from fractions import Fraction
from random import Random


def submasks(s):
    t = s
    while t:
        yield t
        t = (t-1) & s
    yield 0


def local_class(enc, region):
    candidates = []
    xs = list(submasks(region))
    for p in xs:
        zeros = {enc[x] for x in xs if not x & p}
        if all(enc[x] not in zeros for x in xs if (x&p).bit_count()==1):
            candidates.append(p)
    return candidates


def edge_orientation(enc, region):
    possible = set(local_class(enc,region))
    dimension = (len(set(enc))-1).bit_length()
    vc = max((s.bit_count() for s in submasks(region)
              if len({s&t for t in possible}) == 1 << s.bit_count()), default=0)
    assert (1 << vc) <= len(set(enc))
    remaining = possible.copy()
    leaving = {}
    while remaining:
        def neighbors(s):
            return [t for t in remaining if (s ^ t).bit_count()==1]
        s = min(remaining, key=lambda x:(len(neighbors(x)),x))
        leaving[s] = neighbors(s)
        assert len(leaving[s]) <= 2*vc <= 2*dimension
        remaining.remove(s)
    return possible, leaving


def learning():
    rng = Random(1027)
    total = 0
    for n, encoders in [(2, product(range(3),repeat=4)),(3,product(range(2),repeat=8)),
                        (4,([rng.randrange(6) for _ in range(16)] for _ in range(20)))]:
        for enc in encoders:
            for region in range(1 << n):
                possible, arrows = edge_orientation(enc,region)
                for p in possible:
                    for i in range(n):
                        if (region >> i) & 1:
                            outside = region ^ (1 << i)
                            assert p & outside in local_class(enc,outside)
                    total += 1
    for n in range(1,17):
        for u in range(n+1):
            for m in range(n+1):
                left = sum(Fraction(comb(u,k)*comb(n-u,m-k), (k+1)*comb(n,m))
                           for k in range(max(0,m-n+u),min(m,u)+1))
                choose = comb(n-u,m+1) if n-u>=m+1 else 0
                right = Fraction(n+1,(u+1)*(m+1))*(1-Fraction(choose,comb(n+1,m+1)))
                assert left == right
    print(total,"local traces met the VC, one-inclusion and projection checks; exact thinning identities through 16 vertices.")


def cover_and_repair():
    n=3
    count=0
    for table in range(0,256,2):
        f=lambda x: (table >> x) & 1
        s=sum(1<<i for i in range(n) if any(f(x)!=f(x^(1<<i)) for x in range(8)))
        p=sum(1<<i for i in range(n) if f(1<<i))
        valid=[(1<<i)|(1<<j) for i,j in combinations(range(n),2) if f((1<<i)|(1<<j))]
        for edge_mask in range(1<<len(valid)):
            edges=[e for i,e in enumerate(valid) if (edge_mask>>i)&1]
            delta=max((sum((e>>i)&1 for e in edges) for i in range(n)),default=0)
            for q in range(8):
                repaired=q
                for e in edges:
                    if not e&q:
                        repaired |= e
                assert all(repaired&e for e in edges)
                assert repaired.bit_count() <= s.bit_count()+(q&~s).bit_count()+delta*(p&~q).bit_count()
                count+=1
    print(count,"repairs checked on every legal three-vertex hidden table and graph.")


def basis_monomials(points, n):
    if not points:
        return []
    if not n:
        return [0]
    hi=1<<(n-1)
    zero={x for x in points if not x&hi}
    one={x^hi for x in points if x&hi}
    return basis_monomials(zero|one,n-1)+[t|hi for t in basis_monomials(zero&one,n-1)]


def rank_three(matrix):
    base={}
    for one in matrix:
        row=one[:]
        for i,x in enumerate(row):
            if not x:
                continue
            if i not in base:
                base[i]=[(y*x)%3 for y in row]
                break
            row[:]=[(v-x*w)%3 for v,w in zip(row,base[i])]
    return len(base)


def read_once_features():
    rng=Random(3609)
    checked=0
    for n in range(2,8):
        for _ in range(26):
            active=rng.randrange(1,1<<n)
            terms=[sum(((x>>i)&1)<<x for x in range(1<<n)) for i in range(n) if (active>>i)&1]
            while len(terms)>1:
                rng.shuffle(terms)
                a,b=terms.pop(),terms.pop()
                terms.append((a^b) if rng.getrandbits(1) else (a|b))
            bits=terms[0]
            # An address can refine either label in arbitrary ways while the decoder stays hidden.
            enc=[2*rng.randrange(4)+((bits>>x)&1) for x in range(1<<n)]
            hidden=[a%2 for a in range(8)]
            for t in range(1,1<<n):
                counts=Counter()
                for x in submasks(t):
                    counts[enc[x]]+=(-1)**((t^x).bit_count())
                c=sum(hidden[a]*v for a,v in counts.items())
                assert (c*c)%3 == int((t&~active)==0)
                checked+=1
            family={rng.randrange(1<<n) for _ in range(20)}|{active}
            monos=basis_monomials(family,n)
            assert len(monos)==len(family) and all((1<<t.bit_count())<=len(family) for t in monos)
            assert rank_three([[int((t&~p)==0) for p in family] for t in monos])==len(family)
    print(checked,"nonempty Mobius coefficients checked for ternary support recovery; 156 separating monomial bases verified.")


if __name__ == "__main__":
    learning()
    cover_and_repair()
    read_once_features()
