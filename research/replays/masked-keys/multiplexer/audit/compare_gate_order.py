"""Compare ordinary netlists modulo gate order, paired selector/data symmetry, and global complement."""
from itertools import permutations, product
from pathlib import Path
import sys


def transform(a, perm, shift):
    return sum((((a ^ shift) >> i) & 1) << perm[i] for i in range(3))


def representative(record):
    active, out, *packed = map(int, record.split(','))
    gates = [divmod(z, 128) for z in packed]
    forms=[]
    for perm, shift, inv in product(permutations(range(3)),range(8),range(2)):
        base = ['0'] + [f'S{perm[i]}' for i in range(3)] + [f'D{transform(i,perm,shift)}' for i in range(8)]
        pol = [0] + [(shift >> i) & 1 for i in range(3)] + [inv]*8
        address_mask = sum(1 << transform(i,perm,shift) for i in range(8) if active >> i & 1)
        def tap(code):
            return ('~' if ((code & 1) ^ pol[code//2]) else '') + base[code//2]
        for a,b in gates:
            u,v = sorted([tap(a),tap(b)])
            form=f'({u}&{v})'
            # Identically wired signed conjunctions would already save one of these minimum gates.
            assert form not in base
            base.append(form)
            pol.append(0)
        forms.append((address_mask, tap(out ^ inv)))
    return min(forms)


if __name__=='__main__':
    a,b=(Path(s) for s in sys.argv[1:3])
    x={representative(line) for line in a.read_text().splitlines()}
    y={representative(line) for line in b.read_text().splitlines()}
    assert x == y, (len(x-y),len(y-x))
    print(len(x),'identical structural classes after all topological orders and symmetry normalization')
