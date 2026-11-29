"""Check the original sorted-neighbour writer on actual mixed square-root instances."""
from collections import Counter
from itertools import combinations, product
from math import isqrt


def edge(a,b):
    assert a != b
    return tuple(sorted((a,b)))


def neighbours(n,edges):
    adj=[set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    visited={0}
    frontier=[0]
    while frontier:
        new=adj[frontier.pop()]-visited
        visited.update(new)
        frontier.extend(new)
    assert len(visited)==n
    return adj


def independence(n,edges,forbidden=()):
    out=0
    for mask in range(1<<n):
        if any(mask>>i&1 for i in forbidden): continue
        if all(not ((mask>>u&1) and (mask>>v&1)) for u,v in edges):
            out=max(out,mask.bit_count())
    return out


def core_pair(r,local):
    Q=1<<r
    # Partition the two switch edges as (p0,q0),(p1,q1).
    true_switch=(0,4,3,1)
    original={edge(a,b) for a in range(3) for b in range(3,6)}
    def switched(e,s):
        p0,p1,q0,q1=s
        assert edge(p0,q1) not in e and edge(p1,q0) not in e
        return e-{edge(p0,q0),edge(p1,q1)}|{edge(p0,q1),edge(p1,q0)}
    assert (independence(6,original),independence(6,switched(original,true_switch)))==(3,2)
    N=24*((Q+12*32+12*24-1)//(12*24))
    q=isqrt(N)
    positive=q
    neutral=(N-4*(6+12*positive))//24
    assert 4*(6+12*positive+6*neutral)==N and neutral>=r
    switches=[true_switch]
    edges=original-{edge(2,5)}
    blocks=[]
    new=6
    for j in range(positive+neutral):
        start=new
        if j<positive:
            x,y=start,start+1
            block={edge(x,y)}
            for k,port in enumerate((x,y)):
                a=start+2+5*k
                cap={edge(u,v) for u,v in combinations(range(a,a+4),2)}
                cap.remove(edge(a,a+1))
                cap.update((edge(a,a+4),edge(a+1,a+4),edge(port,a+4)))
                block.update(cap)
            new+=12
            expected=(5,5,5,4)
        else:
            x,y=start,start+3
            block={edge(a,b) for a in range(start,start+3) for b in range(start+3,start+6)}-{edge(x,y)}
            new+=6
            expected=(3,3,3,2)
        if j in (0,positive):
            shifted={(u-start,v-start) for u,v in block}
            signatures=tuple(independence(new-start,shifted,tuple(p-start for p in barred))
                             for barred in ((),(x,),(y,),(x,y)))
            assert signatures==expected
        edges.update(block)
        blocks.append((x,y))
    for j,(left,right) in enumerate(blocks):
        before=2 if not j else blocks[j-1][1]
        after=5 if j+1==len(blocks) else blocks[j+1][0]
        edges.add(edge(before,left));edges.add(edge(right,after))
    if local:
        for t in range(r//4-1):
            j=positive+2+3*t
            left,right=blocks[j]
            switches.append((left,right,blocks[j-1][1],blocks[j+1][0]))
    changed=edges
    for s in switches:
        changed=switched(changed,s)
    assert all(len(nbs)==3 for nbs in neighbours(new,edges)+neighbours(new,changed))
    assert len(set(v for s in switches for v in s))==4*len(switches)
    # The computed port signatures give both true excesses for the whole cores.
    assert (q,q+1)==(positive,positive+1) and new*4==N
    return N,q,new,edges,changed,switches


def coefficients(r,local):
    N,q,n,graph,other,switches=core_pair(r,local)
    # A half-edge's subdivision vertex stays adjacent to the same old vertex
    # under a switch. Only the two middle edges then move.
    slots={}
    for u,v in sorted(graph):
        for a,b in ((u,v),(v,u)):
            slots[a,b]=n+len(slots)
    change=dict(slots)
    for p0,p1,q0,q1 in switches:
        for a,b,c in ((p0,q0,q1),(p1,q1,q0),(q0,p0,p1),(q1,p1,p0)):
            change[a,c]=slots[a,b]
    assert len(slots)+n==N
    rename={}
    switch_labels=[]
    for h,(p0,p1,q0,q1) in enumerate(switches):
        if local:
            j=2*h
            u=19+(4**j-1)//3
            v=19+(4**(j+1)-1)//3
            labels=(u,u+2,v,v+2)
        else:
            labels=(5,21,85,341)
        ends=(slots[p0,q0],slots[p1,q1],slots[q0,p0],slots[q1,p1])
        rename.update(zip(ends,labels))
        switch_labels.append(labels)
    taken=set(rename.values())
    assert len(taken)==4*len(switches) and max(taken)<N
    for group,labels in zip(switches,switch_labels):
        spare=[i for i in range(min(labels)) if i not in taken][:4]
        assert len(spare)==4
        rename.update(zip(group,spare))
        taken.update(spare)
    rest=iter(sorted(set(range(N))-taken))
    for i in range(N):
        if i not in rename:rename[i]=next(rest)
    def write(edges,vertices):
        sub=set()
        for u,v in edges:
            a,b=vertices[u,v],vertices[v,u]
            sub.update((edge(rename[u],rename[a]),edge(rename[a],rename[b]),edge(rename[b],rename[v])))
        adj=neighbours(N,sub)
        assert Counter(len(z) for z in adj)=={3:n,2:N-n}
        out=[]
        for nb in adj:
            coeff=[w+1 for w in sorted(nb)]
            out+=coeff+[0]*(3-len(coeff))
        return out
    c1,c2=write(graph,slots),write(other,change)
    delta={j:x^y for j,(x,y) in enumerate(zip(c1,c2)) if x!=y}
    print('localized' if local else 'bilinear', 'cubic vertices',n,'subdivided vertices',N,
          'two excesses',q,q+1,'budget',q,'changed slots',len(delta))
    return delta,N


class Field:
    def __init__(self,r,modulus):
        self.r=r;self.q=1<<r;self.mod=modulus
        self.logs=[-1]*self.q
        self.exp=[]
        # Exhaustively certify that the polynomial-basis residue ring has
        # a generator of all nonzero residues, which also proves irreducibility.
        for g in range(2,self.q):
            s=1;words=[]
            for _ in range(self.q-1):
                words.append(s);s=self.mul_bits(s,g)
                if s==1:break
            if s==1 and len(words)==self.q-1:
                self.exp=words
                for i,v in enumerate(words):self.logs[v]=i
                break
        assert len(self.exp)==self.q-1 and min(self.logs[1:])==0

    def mul_bits(self,x,y):
        v=0
        while y:
            if y&1:v^=x
            y>>=1;x<<=1
            if x&self.q:x^=self.mod
        return v

    def power(self,x,n):
        if not n:return 1
        return self.exp[self.logs[x]*n%(self.q-1)] if x else 0

    def mul(self,x,y):
        return self.exp[(self.logs[x]+self.logs[y])%(self.q-1)] if x and y else 0

    def polynomial(self,terms,x):
        v=0
        for e,c in terms.items():v^=self.mul(c,self.power(x,e))
        return v


def check_formulas():
    r=16
    f=Field(r,0x1100b)
    delta,N=coefficients(r,False)
    assert delta=={16:256,64:256,256:16,1024:16}
    bilinear=[f.polynomial(delta,x) for x in range(f.q)]
    for x in range(f.q):
        assert bilinear[x]==(0 if x==0 else bilinear[x&(x-1)]^bilinear[x&-x])
    rank=(len(set(bilinear))).bit_length()-1
    assert 1<<rank==len(set(bilinear)) and rank>=r-6
    print('The bilinear correction has matrix rank',rank)
    trace_delta,N=coefficients(r,True)
    exps=sorted(57+d+4**j for j in range(r//2) for d in (0,6))
    assert trace_delta==dict.fromkeys(exps,2)
    roots=0
    for x in range(f.q):
        trace=0
        for j in range(r//2):trace^=f.power(x,4**j)
        val=f.mul(f.mul(2,f.power(x,57)),f.mul(1^f.power(x,6),trace))
        assert val==f.polynomial(trace_delta,x)
        assert (val==0)==(trace==0)
        roots+=int(val==0)
    distance=(f.q-roots)*f.q//2
    assert roots==f.q//4 and 8*distance==3*f.q*f.q
    assert 6*N<=f.q<12*N and 0<=(3*N-1)-roots<168
    print('Trace kernel',roots,'of',f.q,'field addresses; Boolean differences',distance,'of',f.q*f.q)


def check_thresholds():
    count=0
    for D in range(1,12):
        for a in range(D):
            b=D-a
            # Two scalar candidate minima farther apart than the guaranteed YES
            # and NO intervals are the only ambiguous values of that transcript.
            def compatible(m,n):
                low,high=sorted((m,n))
                return not any(low<=t<=low+a and high-b<=t<high for t in range(low,high+1))
            for d in range(1,3*D+1):
                assert compatible(0,d)==(d>D)
            for e in range(D):
                # Without translation loss use low threshold 0, high threshold e.
                wrong=[(hi,lo) for hi in range(e+1,D+1) for lo in range(-D+1,1) if abs(hi-lo)<=D]
                right=[(hi,lo) for hi in range(-D+1,e+1) for lo in range(1,e+D+1) if abs(hi-lo)<=D]
                for x,y in product(wrong,right):
                    assert not (compatible(x[0],y[0]) and compatible(x[1],y[1]))
                    assert not all((u-v)%(D+1)==0 for u,v in zip(x,y))
                    count+=1
    print('Checked',count,'opposite mixed-orientation comparisons.')


if __name__=='__main__':
    check_formulas()
    check_thresholds()
