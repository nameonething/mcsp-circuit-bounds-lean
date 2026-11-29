"""Finite replay for additive path supports, projected laws, and plane-free sets."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random


def sumset(a, b):
    return {x ^ y for x in a for y in b}


def plane_free(values):
    return len(set(x ^ y for x,y in combinations(values,2))) == len(values)*(len(values)-1)//2


def two_stage_caps():
    points=range(8)
    small=[(x,) for x in points] + list(combinations(points,2))
    outcomes=Counter()
    for a,b in product(small,repeat=2):
        support=sumset(a,b)
        mask=sum(1<<v for v in support)
        outcomes[mask,len(a)+len(b)] += 1
    cap={}
    for mask in range(256):
        values=[v for v in points if mask>>v&1]
        cap[mask]=len(values)>=3 and plane_free(values)
    total=checked=0
    for (a,e),c in outcomes.items():
        for (b,f),d in outcomes.items():
            weight=c*d
            total+=weight
            m=a|b
            if cap[m]:
                checked+=weight
                assert m.bit_count()<=e+f
    assert total==36**4
    print(f"{checked:,} plane-free supports among {total:,} two-stage labelled graphs")


def distribution(graph, start):
    """A conditional enumeration of a labelled path and its probability."""
    paths=[(start,0,Fraction(1),())]
    while any(node in graph for node, *_ in paths):
        updated=[]
        for node,acc,prob,history in paths:
            if node not in graph:
                updated.append((node,acc,prob,history))
                continue
            total=sum(w for _,_,w in graph[node])
            for j,(dest,lab,w) in enumerate(graph[node]):
                edge=(node,j,dest,lab)
                updated.append((dest,acc^lab,prob*Fraction(w,total),history+(edge,)))
        paths=updated
    return paths


def collapsed(paths):
    counts=Counter()
    for _,x,p,_ in paths:
        counts[x]+=p
    assert sum(counts.values())==1
    return counts


def projected_trials():
    rng=Random(20261129)
    endpoint_tests=0
    probability_tests=0
    nonmonotone_paths=0
    strict_count_tests=0
    for trial in range(80):
        widths=[1,2,2,2,1]
        starts=[sum(widths[:i]) for i in range(len(widths))]
        sink=starts[-1]
        graph={}
        for layer in range(4):
            for node in range(starts[layer],starts[layer]+widths[layer]):
                graph[node]=[(starts[layer+1]+rng.randrange(widths[layer+1]),
                              rng.randrange(16),rng.randrange(1,4))
                             for _ in range(rng.randint(1,3))]
        paths=distribution(graph,0)
        full=collapsed(paths)
        p=max(full.values())
        suffix={node:collapsed(distribution(graph,node)) for node in range(sink+1)}
        peak={node:max(law.values()) for node,law in suffix.items()}
        pref=defaultdict(set)
        for _,final,_,history in paths:
            acc=0
            pref[0].add(0)
            for src,j,dst,z in history:
                assert {u^z for u in suffix[dst]}<=suffix[src].keys()
                if peak[dst]<peak[src]:
                    nonmonotone_paths+=1
                acc^=z
                pref[dst].add(acc)
            assert acc==final
        edges=sum(map(len,graph.values()))
        maxdeg=sum(max(len(graph[v]) for v in range(starts[i],starts[i]+widths[i])) for i in range(4))
        for v,heads in pref.items():
            assert sumset(heads,suffix[v])<=full.keys()
            endpoint_tests+=1
        # The proof only needs the extractor inequality on the node rectangles it visits.
        for _ in range(32):
            coloring=rng.randrange(1,65535)
            minority=min(sum(bool(coloring>>x&1)==i for x in full) for i in (False,True))
            gamma=Fraction(1,2)
            for v,a in pref.items():
                b=suffix[v]
                if min(len(a),len(b))>=2:
                    numerator=sum((coloring>>(u^w))&1 for u in a for w in b)
                    size=len(a)*len(b)
                    gamma=min(gamma,Fraction(min(numerator,size-numerator),size))
            if gamma:
                assert len(full)<=edges*max(1,int(minority/gamma))
                if len(full)>edges:
                    strict_count_tests+=1
        if p>=1:
            continue
        t=(1+p)/2
        stops=defaultdict(list)
        for _,final,mass,hist in paths:
            prefix=0
            for edge in hist:
                src,j,dst,z=edge
                prefix^=z
                if peak[dst]>=t:
                    stops[edge].append((prefix,final^prefix,mass))
                    break
        assert sum(prob for group in stops.values() for _,_,prob in group)==1
        for M in (2,3,4):
            leftbad=rightbad=Fraction(0)
            for (src,_,dst,_),group in stops.items():
                pre=Counter()
                joint=Counter()
                event=sum(mass for _,_,mass in group)
                for x,y,mass in group:
                    pre[x]+=mass/event
                    joint[x,y]+=mass/event
                # Test the conditional independence of observed prefix/suffix explicitly.
                assert all(joint[x,y]==u*w for x,u in pre.items() for y,w in suffix[dst].items())
                assert p>=event*max(pre.values())*peak[dst]
                if max(pre.values())>Fraction(1,M):
                    leftbad+=event
                if peak[dst]>Fraction(1,M):
                    rightbad+=event
            assert leftbad<=edges*M*p/t and rightbad<=maxdeg*M*t
            probability_tests+=1
    assert endpoint_tests and probability_tests and nonmonotone_paths
    # A distinct-sum cube has more accepting sums than edges, exercising (1) beyond its base term.
    dimensions=7
    cube=range(1<<dimensions)
    minority=sum(x.bit_count()%2 for x in cube)
    assert 2**dimensions > 2*dimensions
    assert 2**dimensions <= 2*dimensions*int(minority/Fraction(1,2))
    print(f"{endpoint_tests} state supports and {probability_tests} stopping decompositions verified")
    print(f"{nonmonotone_paths} path steps decrease conditional peak; cube checks strict support regime")


if __name__=="__main__":
    two_stage_caps()
    projected_trials()
