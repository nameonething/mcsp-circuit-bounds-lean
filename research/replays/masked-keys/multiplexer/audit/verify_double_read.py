"""Check a three-gate restoration of one opposite-signed, twice-read datum.

Run `python -B verify_double_read.py DIRECTORY` after running the seven-free
reader catalogue driver, producing four0.txt to four2.txt and five0.txt to
five2.txt. Original research filenames are also supported. No dependencies.
"""
from itertools import permutations, product
from pathlib import Path
import sys


def decode(line):
    active, output, *packed = map(int, line.split(','))
    return active, output, [divmod(z, 128) for z in packed]


def dataset(folder, count):
    word = 'four' if count == 4 else 'five'
    for pair in range(3):
        path = folder / f'{word}{pair}.txt'
        if not path.is_file():
            suffix = 'fast' if pair == 2 else 'nets'
            path = folder / f'mux-{word}-k{pair}-{suffix}.txt'
        for line in path.read_text().splitlines():
            yield decode(line)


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

    def possible_addresses(self, socket_pattern=None):
        options = self.clamps()
        wanted = {i:self.base^slab for i,slab in enumerate(self.slabs) if not self.active >> i & 1}
        answers = set()
        for first, ones_a in options:
            wires, off = self.evaluate(first, ones_a)
            guards = set(wires) | {self.mask ^ w for w in wires}
            for second, ones_b in options:
                if socket_pattern == 'disjoint' and (not first or not second or first & second):
                    continue
                if socket_pattern == 'overlap' and not first & second:
                    continue
                _, on = self.evaluate(first|second, (ones_a & ~second)|ones_b)
                change = on ^ off
                candidates = {i:off^t for i,t in wanted.items() if i not in answers and (off^t)&~change==0}
                if candidates:
                    effects = {change & w for w in guards}
                    answers.update(i for i,difference in candidates.items() if difference in effects)
        return answers


def with_control(record, address, split):
    # Compute the other data cofactor as a spare candidate guard. The ordinary
    # mux with a fresh selector t then uses (~t & F0) | (t & F1) in three gates.
    free, root, ordinary = record
    gates = ordinary.copy()
    assert not free >> address & 1
    def both(a,b):
        result = 2*(12+len(gates))
        gates.append((a,b))
        return result
    selectors = [2*(i+1)+(1^((address>>i)&1)) for i in range(3)]
    at = both(both(*selectors[:2]), selectors[2])
    # The signed spare output is XOR(F0, address-indicator), absent from the live cone.
    both(both(root,at^1)^1,both(root^1,at)^1)
    if split:
        root = both(root^1,1)^1  # F0 OR physical zero on two separate input sockets.
    return free,root,gates


def main():
    root = Path(sys.argv[1])
    anchors = list(dataset(root,4))
    assert len(anchors) == 72
    for rec in anchors:
        assert len(rec[2]) == 10
        assert not Network(rec).possible_addresses()
    print('All 72 four-free optimal gate lists admit zero opposite-reader insertions.')
    address = next(i for i in range(8) if not anchors[0][0] >> i & 1)
    for split in (False,True):
        control = Network(with_control(anchors[0],address,split))
        assert address in control.possible_addresses('disjoint' if split else 'overlap')
    print('Both the overlapping-socket and the disjoint-socket three-gate controls passed.')
    five = list(dataset(root,5))
    assert len(five) == 309
    found = set()
    for rec in five:
        net = Network(rec)
        assert len(net.gates) == 13
        found.add(orbit(net.active,net.ones))
    assert sorted((min(s),len(s)) for s in found) == [((31,0),48),((61,2),48)]
    assert len(set().union(*found)) == 96
    print('Exactly two size-13 orbits, each of size 48, with representatives (31,0) and (61,2).')


if __name__ == '__main__':
    main()
