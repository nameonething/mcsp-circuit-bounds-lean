"""Signed-AND netlists, cube orbits, exact row simulation and socket interventions."""
from itertools import permutations, product

def decode(line):
    active, output, *packed = map(int, line.split(','))
    return active, output, [divmod(z, 128) for z in packed]


def orbit(free, ones):
    result = set()
    for p, shift, flip in product(permutations(range(3)), range(8), range(2)):
        def transform(address):
            return sum((((address ^ shift) >> i) & 1) << p[i] for i in range(3))
        free_image = 0
        ones_image = 0
        for a in range(8):
            if free & (1 << a):
                free_image |= 1 << transform(a)
            elif ((ones >> a) & 1) ^ flip:
                ones_image |= 1 << transform(a)
        result.add((free_image, ones_image))
    return frozenset(result)


class Network:
    def __init__(self, record):
        self.active, self.output, self.gates = record
        free = [i for i in range(8) if self.active >> i & 1]
        self.rows = 8 << len(free)
        self.mask = (1 << self.rows) - 1
        self.slabs = [sum(1 << j for j in range(i,self.rows,8)) for i in range(8)]
        self.primary = [0] + [self.variable(i) for i in range(3)]
        for i in range(8):
            self.primary.append(self.variable(3+free.index(i)) if i in free else 0)
        self.ports = [0] * (12 + len(self.gates))
        for j, (a,b) in enumerate(self.gates):
            assert max(a//2,b//2) < 12+j
            self.ports[a//2] |= 1 << (2*j)
            self.ports[b//2] |= 2 << (2*j)
        self.ports[self.output//2] |= 1 << (2*len(self.gates))
        _, self.base = self.evaluate(0,0)
        self.ones = 0
        for i, slab in enumerate(self.slabs):
            if i in free:
                assert self.base & slab == self.primary[4+i] & slab
            else:
                assert self.base & slab in (0,slab)
                if self.base & slab:
                    self.ones |= 1 << i

    def variable(self, position):
        return sum(1 << row for row in range(self.rows) if row >> position & 1)

    def evaluate(self, cut, ones):
        words = self.primary.copy()
        def read(source, port):
            if cut & port:
                val = self.mask if ones & port else 0
            else:
                val = words[source//2]
            return self.mask ^ val if source & 1 else val
        for j,(a,b) in enumerate(self.gates):
            p = 1 << (2*j)
            words.append(read(a,p) & read(b,p<<1))
        return words, read(self.output,1 << (2*len(self.gates)))

    def clamps(self):
        options = [(0,0)]
        for sockets in self.ports:
            cut = sockets
            while cut:
                options.extend([(cut,0),(cut,cut)])
                cut = (cut-1)&sockets
        return options



def scalar(rec):
    free,root,gates=rec
    addresses=[i for i in range(8) if free>>i&1]
    fixed=0
    for a in range(8):
        outputs=set()
        for word in range(1<<len(addresses)):
            inputs=[(word>>addresses.index(i)&1) if i in addresses else 0 for i in range(8)]
            vals=[0,*[(a>>j)&1 for j in range(3)],*inputs]
            def read(x):return vals[x//2]^(x&1)
            for x,y in gates:
                assert max(x//2,y//2)<len(vals)
                vals.append(read(x)&read(y))
            out=read(root);outputs.add(out)
            if a in addresses:assert out==inputs[a]
        if a not in addresses:
            assert len(outputs)==1
            fixed|=outputs.pop()<<a
    return fixed


