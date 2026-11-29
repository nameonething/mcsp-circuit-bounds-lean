"""Check the degree-reduction transcript and the two binary table checks on tiny MCSP."""
from collections import Counter
from itertools import product
from random import Random
from parity_completion import BinaryField, power


FIELD=BinaryField(3)
Q=5
ZERO=(0,)*Q
ONE={ZERO:1}


def add(*polynomials):
    out=Counter()
    for p in polynomials:
        for m,v in p.items():
            out[m] ^= v
    return {m:v for m,v in out.items() if v}


def multiply(a,b):
    out=Counter()
    for m,v in a.items():
        for l,w in b.items():
            exps=tuple(x+y for x,y in zip(m,l))
            out[exps] ^= FIELD.mul(v,w)
    return {m:v for m,v in out.items() if v}


def variable(i):
    return {tuple(int(j==i) for j in range(Q)):1}


def restrict(p,i,v):
    out=Counter()
    for m,c in p.items():
        out[m[:i]+(0,)+m[i+1:]] ^= FIELD.mul(c,power(FIELD,v,m[i]))
    return {m:c for m,c in out.items() if c}


def evaluate(p,point):
    total=0
    for mon,coeff in p.items():
        for exp,z in zip(mon,point):
            coeff=FIELD.mul(coeff,power(FIELD,z,exp))
        total ^= coeff
    return total


def operator(p,op,i):
    a,b=restrict(p,i,0),restrict(p,i,1)
    if op=="and":
        return multiply(a,b)
    if op=="or":
        return add(a,b,multiply(a,b))
    return add(a,multiply(variable(i),add(a,b)))


def encoded_leaf(table):
    # Code 00/01/10/11 denotes 0, 1, x0, x1. The third code bit flips the sign.
    x=[variable(i) for i in range(Q)]
    b0,b1,sign,u,v=x
    desc=add(multiply(b0,add(ONE,b1)),multiply(multiply(add(ONE,b0),b1),u),
             multiply(multiply(b0,b1),v),sign)
    mle={}
    for row in range(4):
        if table & (1<<row):
            delta=multiply(u if row&1 else add(ONE,u), v if row&2 else add(ONE,v))
            mle=add(mle,delta)
    return add(mle,desc)


def truth_mle(table,address):
    a,b=address
    weights=[FIELD.mul(a if row&1 else 1^a,b if row&2 else 1^b) for row in range(4)]
    v=0
    for i,w in enumerate(weights):
        if table & (1<<i):
            v^=w
    return v,weights


def transcript():
    rng=Random(1406)
    tested=0
    zero_gate={0,15,10,5,12,3}
    for table in range(16):
        leaf=encoded_leaf(table)
        ops=[("reduce",i) for i in range(Q)]
        for i in reversed(range(Q)):
            ops.append(("or" if i>=3 else "and",i))
            ops.extend(("reduce",j) for j in range(i))
        assert len(ops)==Q*(Q+1)//2+Q
        polynomials=[leaf]
        for op,i in ops:
            polynomials.append(operator(polynomials[-1],op,i))
        target=int(table not in zero_gate)
        assert polynomials[-1]==(ONE if target else {})
        for _ in range(18):
            claim=target
            point=[0]*Q
            for step in reversed(range(len(ops))):
                op,i=ops[step]
                child=polynomials[step]
                old=point[i]
                point[i]=0
                a=evaluate(child,point)
                point[i]=1
                b=evaluate(child,point)
                if op=="and":
                    rhs=FIELD.mul(a,b)
                elif op=="or":
                    rhs=a^b^FIELD.mul(a,b)
                else:
                    rhs=a^FIELD.mul(old,a^b)
                assert claim==rhs
                point[i]=rng.randrange(FIELD.order)
                claim=evaluate(child,point)
                tested+=1
            actual,_=truth_mle(table,point[3:])
            assert claim == actual ^ evaluate(encoded_leaf(0),point)
    print(f"All 16 two-input tables classified at gate budget zero; {tested} honest arithmetic transitions checked.")


def fingerprints():
    tests=0
    for table, a,b in product(range(16),range(8),range(8)):
        v,weights=truth_mle(table,(a,b))
        for lam in range(8):
            mask=sum(((w&lam).bit_count()%2)<<i for i,w in enumerate(weights))
            assert (table&mask).bit_count()%2==(v&lam).bit_count()%2
            tests+=1
    for v in range(8):
        for other in range(8):
            if other != v:
                fooled=sum(all(((v^other)&l).bit_count()%2==0 for l in pair)
                           for pair in product(range(8),repeat=2))
                assert fooled==16
    print(f"{tests} binary extension-evaluation parities and every wrong-value collision count passed.")


def easy_bias():
    signed=[0]*16
    roots=[0]*16
    for a,b in product(range(8),repeat=2):
        monomials=[1,a,b,FIELD.mul(a,b)]
        for mask in range(1,16):
            probe=0
            for i,m in enumerate(monomials):
                if mask&(1<<i):
                    probe^=m
            roots[mask]+=int(probe==0)
        for beta in range(8):
            table=sum((FIELD.mul(beta,z)&1)<<i for i,z in enumerate(monomials))
            for mask in range(1,16):
                signed[mask]+=1-2*((table&mask).bit_count()%2)
    for mask in range(1,16):
        assert signed[mask]==8*roots[mask]
        assert roots[mask]*8<=2*64
    print("All 15 nonzero table masks passed the Fourier and root bounds for the interactive converse.")


if __name__=="__main__":
    transcript()
    fingerprints()
    easy_bias()
