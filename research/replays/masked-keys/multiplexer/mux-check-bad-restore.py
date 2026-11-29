"""Independent integer truth-table check for one- and two-datum bad-group restoration."""
from itertools import combinations
from pathlib import Path
import sys


def search(record,needed):
    active,root,*codes=map(int,record.split(','))
    gates=[divmod(c,128) for c in codes]
    rows=[i for i in range(8) if active&(1<<i)]
    missing=[i for i in range(8) if not active&(1<<i)]
    block=1<<len(rows)
    slab=[((1<<block)-1)<<(block*i) for i in range(8)]
    mask=(1<<(8*block))-1
    primary=[0,*[sum(slab[s] for s in range(8) if (s>>k)&1) for k in range(3)],*([0]*8)]
    for j,i in enumerate(rows):
        word=sum(1<<x for x in range(block) if (x>>j)&1)
        primary[4+i]=sum(word<<(s*block) for s in range(8))
    edge=[0]*(12+len(gates))
    ancestral=edge.copy()
    for j,(u,v) in enumerate(gates):
        a,b=u//2,v//2
        edge[a]|=1<<(2*j)
        edge[b]|=2<<(2*j)
        ancestral[12+j]=ancestral[a]|ancestral[b]|(3<<(2*j))
    end=1<<(2*len(gates))
    edge[root//2]|=end
    def run(ports,ones):
        wires=primary.copy()
        def tap(signed,location):
            val=(mask if ones&location else 0) if ports&location else wires[signed//2]
            return val^(mask if signed&1 else 0)
        for j,(u,v) in enumerate(gates):
            wires.append(tap(u,1<<(2*j))&tap(v,2<<(2*j)))
        return wires,tap(root,end)
    base,output=run(0,0)
    guards=[(base[w]^(mask*phase),ancestral[w]) for w in range(len(edge))
            if not 4<=w<12 or active&(1<<(w-4)) for phase in range(2)]
    options=[]
    for ports in edge:
        cut=ports
        while cut:
            options.extend(((cut,0),(cut,cut)))
            cut=(cut-1)&ports
    missing_words={slab[i] for i in missing}
    def witness(delta,valid):
        return len({delta&guard for guard in valid}&missing_words)>=needed
    serial=parallel=0
    for ports,ones in options:
        effect=output^run(ports,ones)[1]
        if sum((effect&slab[i])==slab[i] for i in missing)<needed:
            continue
        valid=[value for value,reach in guards if not (ports&reach)]
        for common in valid:
            serial+=1
            if witness(effect&common,valid):
                return True,serial,parallel
    for (port1,ones1),(port2,ones2) in combinations(options,2):
        if port1&port2:
            continue
        ports=port1|port2
        effect=output^run(ports,ones1|ones2)[1]
        if sum((effect&slab[i])==slab[i] for i in missing)<needed:
            continue
        parallel+=1
        if witness(effect,(value for value,reach in guards if not (ports&reach))):
            return True,serial,parallel
    return False,serial,parallel


if __name__=='__main__':
    total=[0,0,0]
    for file in sys.argv[2:]:
        for record in Path(file).read_text().splitlines():
            found,s,p=search(record,int(sys.argv[1]))
            total=[total[0]+1,total[1]+s,total[2]+p]
            if found:
                print('Restoration found',record)
                raise SystemExit()
    print('No restoration, records/serial/parallel',*total)
