"""Check the necessary single-reader two-gate extension on every recorded size-eight circuit."""
from collections import Counter, defaultdict
from pathlib import Path
import sys
from lower_small import mux_word

MASK=(1<<32)-1
PRIM=[sum(1<<x for x in range(32) if x>>i&1) for i in range(5)]


def evaluate(gates,wire=-1,sockets=0):
    values=PRIM[:]
    def read(source,port):
        changed=source//2==wire and sockets & (1<<port)
        return values[source//2] ^ (MASK if bool(source&1)^bool(changed) else 0)
    for g,(a,b) in enumerate(gates):values.append(read(a,2*g)&read(b,2*g+1))
    return values,read(2*(len(values)-1),2*len(gates))


def checks(gates,base,extensions):
    values,root=evaluate(gates)
    assert root==base
    signed={value:2*i for i,value in enumerate(values)}
    assert len(signed)==len(values)
    signed.update({MASK^v:w^1 for v,w in list(signed.items())})
    guards=[*signed.items(),(MASK,-1),(0,-2)]
    ports=[0]*len(values)
    for j,(a,b) in enumerate(gates):
        ports[a//2] |= 1<<(2*j); ports[b//2] |= 1<<(2*j+1)
    ports[-1] |= 1<<(2*len(gates))
    assert all(ports), "input or gate outside the output cone"
    for wire,possible in enumerate(ports):
        chosen=possible
        while chosen:
            _,flipped=evaluate(gates,wire,chosen)
            derivative=flipped^base
            for bit,v in enumerate((values[wire],MASK^values[wire])):
                coverage=derivative&v
                wanted=[(k,delta) for k,delta in extensions if delta & ~coverage==0]
                if wanted:
                    for guard,w in guards:
                        delta=coverage&guard
                        for k,target in wanted:
                            if delta==target: yield k,target,wire,chosen,bit,w
            chosen=(chosen-1)&possible


def direct_checks(gates,base,extensions):
    """Directly overwrite the physical carrier at selected sockets in parallel guard lanes."""
    values,root=evaluate(gates)
    assert base==root
    guards=[(2*i+phase,word^(MASK if phase else 0)) for i,word in enumerate(values) for phase in (0,1)]
    guards.extend([(-1,MASK),(-2,0)])
    stride=sum(1<<(32*j) for j in range(len(guards)))
    whole=MASK*stride
    guard=sum(word<<(32*j) for j,(_,word) in enumerate(guards))
    for wire in range(len(values)):
        ports=sum(1<<(2*j+pin) for j,pair in enumerate(gates)
                  for pin,source in enumerate(pair) if source//2==wire)
        if wire==len(values)-1:ports|=1<<(2*len(gates))
        subset=ports
        while subset:
            for bit in (0,1):
                words=[x*stride for x in PRIM]
                def read(s,p):
                    val=words[s//2]
                    if subset>>p&1:
                        assert s//2==wire
                        val=(val&~guard)|(guard if bit else 0)
                    return val^(whole if s&1 else 0)
                for j,(a,b) in enumerate(gates):
                    words.append(read(a,2*j)&read(b,2*j+1))
                actual=read(2*(len(words)-1),2*len(gates))
                for j,(signed,_) in enumerate(guards):
                    observed=((actual>>(32*j))&MASK)^base
                    for k,delta in extensions:
                        if observed==delta:yield k,delta,wire,subset,bit,signed
            subset=(subset-1)&ports


def controls():
    # Both are genuine restorations of the size-10 representative (free,ones)=(7,40).
    # The second uses two sockets of a shared selector and clamps the physical value to one.
    tests=[
        (1,[1153,1413,1666,773,2049,147,2563,1943],(0,1024,0,12)),
        (2,[514,1157,1664,773,2049,1939,2563,1431],(2,9,1,1)),
    ]
    for address,packed,required in tests:
        gates=[divmod(z,128) for z in packed]
        base=evaluate(gates)[1]
        slab=sum(1<<r for r in range(address,32,8))
        assert base==mux_word(7^(1<<address),40|(1<<address))
        assert base^slab==mux_word(7^(1<<address),40)
        wanted=[(0,slab)]
        yes=set(checks(gates,base,wanted))
        assert yes==set(direct_checks(gates,base,wanted))
        assert (0,slab,*required) in yes
    # A terminal carrier can affect the output socket itself.
    wanted=[(0,base)]
    assert (0,base,12,1<<16,0,-1) in set(checks(gates,base,wanted))
    assert (0,base,12,1<<16,0,-1) in set(direct_checks(gates,base,wanted))


def run(folder):
    ex=defaultdict(list)
    for line in (folder/"eight-extensions.tsv").read_text().splitlines():
        base,case,delta=map(int,line.split())
        ex[base].append((case,delta))
    n=0;trials=Counter();hits=Counter();socket_counts=Counter()
    out=folder/"eight-clamp-hits.tsv"
    with out.open("w") as dest:
        for line in (folder/"eight-gates.txt").read_text().splitlines():
            base,*edges=map(int,line.split())
            gates=[divmod(code,128) for code in edges]
            n+=1
            case_ids=set(k for k,_ in ex[base])
            assert len(case_ids)==1
            trials.update(case_ids)
            fanout=Counter(source//2 for pair in gates for source in pair)
            fanout[12]+=1  # the ordinary output socket
            socket_counts[next(iter(case_ids))]+=sum((1<<degree)-1 for degree in fanout.values())
            yes=set(checks(gates,base,ex[base]))
            assert yes==set(direct_checks(gates,base,ex[base]))
            for hit in yes:
                hits[hit[0]]+=1
                dest.write(" ".join(map(str,[*hit,base,*edges]))+"\n")
    print(n,"gate lists;",sorted(trials.items()),"eligible by orbit;",sorted(hits.items()),"clamp hits")
    assert n==2590 and trials=={0:1652,1:590,2:348} and not hits
    assert socket_counts=={0:37748,1:13262,2:7308}
    print(sum(socket_counts.values()),"carrier/socket choices;",56*sum(socket_counts.values()),"conditional clamps")
    controls()
    print("Both genuine four-row slab insertion controls and the output-socket control passed.")


if __name__=="__main__":
    run(Path(sys.argv[1]))
