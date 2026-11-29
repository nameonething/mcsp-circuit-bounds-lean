"""Independently replay the norm equation and quadratic-exponent branches."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from random import Random


def add(v,w,k): return (v[0]+k*w[0],v[1]+k*w[1])
def dot(v,w): return v[0]*w[0]+v[1]*w[1]
def sqfloor(f): return isqrt(f.numerator//f.denominator)


def box_vectors(modulus,u,transform):
    # In original coordinates the basis has columns (m,0),(u,1).
    a,b=(modulus,0),(u,1)
    while True:
        v,w=transform(a),transform(b)
        if dot(w,w)<dot(v,v):
            a,b=b,a
            continue
        q=round(dot(w,v)/dot(v,v))
        if not q: break
        b=add(b,a,-q)
    det=v[0]*w[1]-v[1]*w[0]
    n=dot(v,v)
    max_second=sqfloor(16*n/(det*det))
    if max_second==0:
        return {a,(-a[0],-a[1])}
    bounds=set(); span=sqfloor(16/n)+2
    for j in range(-max_second,max_second+1):
        centre=round(-j*dot(v,w)/n)
        for i in range(centre-span,centre+span+1):
            point=add((j*b[0],j*b[1]),a,i)
            obs=transform(point)
            if dot(obs,obs)<=16 and gcd(*point)==1: bounds.add(point)
    return bounds


def norm_solutions(d,m,limit):
    assert d and m
    # Trial arithmetic is enough for the finite replay. The proof factors m,d
    # and uses prime-power root lifting for the asymptotic Boolean circuit.
    square=max(t for t in range(1,isqrt(abs(d))+1) if d%(t*t)==0)
    reduced=d//(square*square)
    ans={(x,0) for x in range(-limit,limit+1) if x*x==m}
    for g in range(1,isqrt(abs(m))+1):
        if m%(g*g): continue
        bound=limit*square//g
        norm=m//(g*g); mod=abs(norm)
        for u in range(mod):
            if (u*u-reduced)%mod: continue
            dyadic=1
            while dyadic<=bound:
                if reduced>0:
                    den=8*dyadic*dyadic
                    approx=F(isqrt(reduced*den*den),den)
                    def tr(v): return (F(v[1],dyadic),F(dyadic,mod)*(v[0]-approx*v[1]))
                else:
                    extent=isqrt(mod)+1
                    def tr(v): return (F(v[0],extent),F(v[1],extent))
                for x,y in box_vectors(mod,u,tr):
                    if x<0 or not(dyadic<=y<2*dyadic) or x*x-reduced*y*y!=norm: continue
                    if (g*y)%square or gcd(x,y)!=1: continue
                    X=g*x; Y=g*y//square
                    if max(X,Y)>limit: continue
                    for sx,sy in product((-1,1),repeat=2): ans.add((sx*X,sy*Y))
                dyadic*=2
    return ans


def mul(a,b):
    out=0
    while b:
        if b&1: out ^= a
        b>>=1; a<<=1
        if a&256: a ^= 0x11b
    return out


def power(x,j):
    if x==0:
        assert j>=0
        return int(j==0)
    j%=255; out=1
    while j:
        if j&1: out=mul(out,x)
        x=mul(x,x); j>>=1
    return out


def grouped_power_sum(w,a,b,c,length):
    if not w: return sum(a*i*i+b*i+c==0 for i in range(length))%2
    step=isqrt(length)+1
    q=[power(w,a*j*j+b*j) for j in range(step)]
    parts,tail=divmod(length,step); acc=0
    for i in range(parts):
        start=i*step; z=power(w,2*a*start); val=0
        # Horner is an independent small-case evaluator for the remainder tree.
        for coef in reversed(q): val=mul(val,z)^coef
        acc ^= mul(power(w,a*start*start+b*start+c),val)
    for i in range(length-tail,length): acc ^= power(w,a*i*i+b*i+c)
    return acc


def shifted_prefix_sum(w,a,b,c,length):
    if not a or not w: return grouped_power_sum(w,a,b,c,length)
    residue=b%(2*abs(a)); shift=(b-residue)//(2*a)
    # Prefixes are anchored at index zero and allow negative positions.
    def prefix(endpoint):
        val=0
        for i in range(min(endpoint,0),max(endpoint,0)):
            val ^= power(w,a*i*i+residue*i)
        return val
    return mul(power(w,c-a*shift*shift-residue*shift),prefix(shift+length)^prefix(shift))


def run():
    norms=0
    for d in (-11,-9,-4,-3,-1,1,2,3,5,9,12,17,20):
        for m in range(-15,16):
            if not m: continue
            limit=10
            direct={(x,y) for x,y in product(range(-limit,limit+1),repeat=2) if x*x-d*y*y==m}
            assert norm_solutions(d,m,limit)==direct,(d,m,direct,norm_solutions(d,m,limit))
            norms+=1
    rng=Random(179); weighted=0
    for _ in range(1400):
        length=rng.randrange(1,75); w=rng.choice([0,1,rng.randrange(2,256)])
        a=rng.randrange(-12,13);b=rng.randrange(-30,31)
        c=-min(a*i*i+b*i for i in range(length))+rng.randrange(3)
        direct=0
        for i in range(length): direct ^= power(w,a*i*i+b*i+c)
        assert direct==grouped_power_sum(w,a,b,c,length)
        assert direct==shifted_prefix_sum(w,a,b,c,length)
        weighted+=1
    num=0
    for _ in range(2000):
        p=rng.choice([7,11,13]);f=rng.randrange(-40,41);c0=rng.randrange(-25,26);c1=rng.randrange(-30,31);a=rng.randrange(-12,13) or 1
        p1=p*c1-2*a*f; p0=p*p*c0-p*c1*f+a*f*f
        assert p1*p1-4*a*p0==p*p*(c1*c1-4*a*c0)
        z=rng.randrange(-20,21); y=f+p*z
        assert (a*y*y+p1*y+p0)%(p*p)==0
        assert (2*a*y+p1)//p==2*a*z+c1
        num+=1
    for t in range(1,130):
        step=next(a for a in range(1,t+1) if (24*a*a)%t==0)
        assert 24*step*step>=t
        for a in range(-3*t,3*t+1): assert ((24*a*a)%t==0)==(a%step==0)
    print(norms,'bounded norm equations,',weighted,'quadratic sums by both grouping and prefix shifting,',
          num,'squared-modulus identities and 129 curvature divisibility tests passed.')


if __name__=='__main__': run()
