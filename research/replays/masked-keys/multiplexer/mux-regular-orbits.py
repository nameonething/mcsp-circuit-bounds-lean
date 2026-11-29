"""Describe cube orbits represented by ordinary cofactor circuit records."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys


def map_words():
    maps=[]
    for axes in permutations(range(3)):
        for flip in range(8):
            image=[]
            for j in range(8):
                k=sum(((j>>i)&1)<<axes[i] for i in range(3))^flip
                image.append(1<<k)
            maps.append([sum(image[j] for j in range(8) if x&(1<<j)) for x in range(256)])
    return maps


def read(word):
    free,root,*gates=map(int,word.split(','))
    wires=[0,170,204,240,*([0]*8)]
    def get(x):
        return wires[x>>1]^(255 if x&1 else 0)
    for g in gates:
        u,v=divmod(g,128)
        wires.append(get(u)&get(v))
    return free,get(root)&~free


maps=map_words()
def orbit(p,b):
    return {(t[p],t[v]) for t in maps for v in (b,b^(255^p))}


if __name__=='__main__':
    classes=Counter()
    for path in sys.argv[1:]:
        for line in Path(path).read_text().splitlines():
            classes[min(orbit(*read(line)))]+=1
    for (p,b),n in sorted(classes.items()):
        print(p,b,n,len(orbit(p,b)))
    print('number of distinct cofactors in these cube orbits',sum(len(orbit(p,b)) for p,b in classes))
