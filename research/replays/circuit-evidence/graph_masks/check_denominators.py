"""Exact arithmetic replay of the polynomial-denominator block decoder."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm
from random import Random


def trim(f):
    f = list(f)
    while f and not f[-1]:
        f.pop()
    return f


def value(f, x):
    result = 0
    for coefficient in reversed(f):
        result = result*x + coefficient
    return result


def multiply(f, g):
    out = [0]*(len(f)+len(g))
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            out[i+j] += a*b
    return trim(out)


def quotient(f, g):
    r = trim([Fraction(x) for x in f]); g = trim(g)
    z = [Fraction(0)] * max(0,len(r)+1-len(g))
    while len(r) >= len(g):
        d = len(r)-len(g); a = r[-1] / g[-1]; z[d] = a
        for i,x in enumerate(g):
            r[i+d] -= a*x
        r = trim(r)
    return trim(z),r


def reduce_fraction(f,g):
    u,v = f,g
    while v:
        u,v = v,quotient(u,v)[1]
    top,r = quotient(f,u); bottom,s = quotient(g,u)
    assert not r and not s
    scale = lcm(*(x.denominator for x in top+bottom))
    a,b = [int(x*scale) for x in top],[int(x*scale) for x in bottom]
    common = gcd(*(a+b)) * (1 if b[-1]>0 else -1)
    return [x//common for x in a], [x//common for x in b]


def determinant(matrix):
    rows = [[Fraction(x) for x in row] for row in matrix]
    ans = Fraction(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j,len(rows)) if rows[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[j],rows[pivot] = rows[pivot],rows[j]; ans = -ans
        p = rows[j][j]; ans *= p
        for i in range(j+1,len(rows)):
            t = rows[i][j]/p
            for k in range(j,len(rows)):
                rows[i][k] -= t*rows[j][k]
    assert ans.denominator == 1
    return int(ans)


def resultant(f,g):
    d,e = len(f)-1,len(g)-1
    matrix = []
    for coefficients,n in ((f,e),(g,d)):
        for i in range(n):
            matrix.append([0]*i + coefficients + [0]*(n-1-i))
    return determinant(matrix)


def signed_divisors(n):
    n = abs(n); assert n > 0
    for d in range(1,isqrt(n)+1):
        if n%d == 0:
            yield d; yield -d
            if d*d!=n:
                yield n//d; yield -(n//d)


def decode(f, den, p, k, length, stats):
    xvalues = list(range(length))
    direct = {x for x in xvalues if value(den,x)==0 and value(f,x)%p < k}
    usable = [x for x in xvalues if value(den,x)!=0]
    assert all(value(den,x)%p for x in usable)
    raw = multiply(f,den)
    numer = trim([(a+p//2)%p-p//2 for a in raw])
    bound = max((abs(value(numer,x)) + k*abs(value(den,x)) for x in usable),default=0)//p+1
    result = set(direct)
    for ell in range(-bound,bound+1):
        adjusted = numer[:] or [0]
        adjusted[0] += ell*p
        a,b = reduce_fraction(trim(adjusted),den)
        if len(b) < len(den):
            stats['cancelled'] += 1
        if not a or len(b)==1:
            stats['constant denominator'] += 1
            candidates = usable
        else:
            r = resultant(a,b); assert r
            stats['nonconstant denominator'] += 1
            # The proof obtains all integer roots of b(X)-v by root isolation.
            # The replay independently enumerates the small block to solve it.
            allowed = set(signed_divisors(r))
            candidates = [x for x in usable if value(b,x) in allowed]
        for x in candidates:
            av,bv = value(a,x),value(b,x)
            if bv and av%bv==0 and 0 <= av//bv < k:
                assert x not in result
                result.add(x)
    return result


def exponent(h,d):
    r = lambda u:u*(u+1)//2
    return Fraction(d+1,r(d)+r(h+d))


def run():
    rng=Random(3917); stats=Counter(); cases=0
    for _ in range(720):
        f=trim([rng.randrange(-4,5) for _ in range(rng.randrange(2,5))])
        den=trim([rng.randrange(-2,3) for _ in range(rng.randrange(2,4))])
        if not den: continue
        length=rng.randrange(2,7); p=101; k=rng.randrange(1,22)
        if any(value(den,x) and not value(den,x)%p for x in range(length)): continue
        expect = {x for x in range(length) if value(f,x)%p < k}
        assert decode(f,den,p,k,length,stats)==expect
        cases+=1
    for h in range(2,101):
        H = h*(h-1)//2
        t = 1
        while t*(t+1)<H: t+=1
        best = exponent(h,t-1)
        assert best==max(exponent(h,d) for d in range(3*h))
        assert (best>max(exponent(h,0),exponent(h,1))) == (h>=5)
    assert stats['cancelled'] and stats['nonconstant denominator']
    print(cases,'modular blocks;',dict(stats),'; optimized degrees 2 through 100')


if __name__=='__main__':
    run()
