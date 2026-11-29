"""Test necessary restoration on cofactor netlists, allowing every baseline wire as a guard.

Run python relax_restoration.py DIRECTORY after generating four0.txt through
four2.txt, five0.txt through five2.txt, and the two published control files.
The research directory's original catalogue filenames are accepted as well.
"""
from itertools import combinations, product
from pathlib import Path
import sys


def audit(line, needed):
    active, root, *raw = map(int, line.split(','))
    gates = [divmod(x, 128) for x in raw]
    n = active.bit_count()
    nr = 8 << n
    allrows = (1 << nr) - 1
    free = [j for j in range(8) if active >> j & 1]
    # Each block of eight rows has one fixed data assignment and all addresses in sequence.
    prim = [0] + [sum(1 << j for j in range(nr) if j >> bit & 1) for bit in range(3)]
    for addr in range(8):
        prim.append(sum(1 << j for j in range(nr) if j >> (3 + free.index(addr)) & 1)
                    if addr in free else 0)
    slabs = [sum(1 << j for j in range(i, nr, 8)) for i in range(8)]
    def simulate(forced, ones):
        words = list(prim)
        def get(s, port):
            literal = words[s >> 1] if not port & forced else (allrows if port & ones else 0)
            return (literal ^ allrows) if s & 1 else literal
        for g, (a, b) in enumerate(gates):
            first_pin = 1 << (2 * g)
            words.append(get(a, first_pin) & get(b, first_pin << 1))
        return get(root, 1 << (2 * len(gates))), words
    base, wires = simulate(0, 0)
    for i in free:
        assert base & slabs[i] == prim[4+i] & slabs[i]
    for i in range(8):
        if i not in free:
            assert (base & slabs[i]) in (0,slabs[i])
    destinations = [0] * len(wires)
    for pin, source in enumerate([v for pair in gates for v in pair] + [root]):
        destinations[source // 2] |= 1 << pin
    clamps = []
    for dest in destinations:
        choices = [1 << i for i in range(dest.bit_length()) if (dest >> i) & 1]
        for length in range(1,len(choices)+1):
            for part in combinations(choices,length):
                cut = sum(part)
                clamps.extend(((cut,0), (cut,cut)))
    signed = set(wires) | {allrows ^ x for x in wires}
    paired = {x & y for x in signed for y in signed}
    absent = {slabs[i] for i in range(8) if i not in free}
    def eligible(delta, guards):
        possible = {s for s in absent if delta & s == s}
        if len(possible) < needed:
            return False
        return len({delta & guard for guard in guards} & possible) >= needed
    effects = set()
    for cut, ones in clamps:
        effect = base ^ simulate(cut,ones)[0]
        if effect in effects:
            continue
        effects.add(effect)
        if eligible(effect, paired):
            return True, 'serial'
    # Include the possibility that the clamps collapse onto identical or overlapping raw sockets.
    tested = set()
    effects.clear()
    for (a,ia),(b,ib) in product(clamps,repeat=2):
        cut = a | b
        ones = (ia & ~b) | ib
        if (cut,ones) in tested:
            continue
        tested.add((cut,ones))
        effect = base ^ simulate(cut,ones)[0]
        if effect in effects:
            continue
        effects.add(effect)
        if eligible(effect,signed):
            return True, 'parallel'
    return False, ''


def main():
    base = Path(sys.argv[1])
    for count, needed, prefix, expected in ((4,1,'four',72),(5,2,'five',309)):
        tested = 0
        retained = {'serial':0,'parallel':0}
        for pair in range(3):
            source = base / f'{prefix}{pair}.txt'
            if not source.exists():
                source = base / (f'mux-{prefix}-k{pair}-' + ('fast.txt' if pair==2 else 'nets.txt'))
            for line in source.read_text().splitlines():
                tested += 1
                words = line.split(',')
                assert int(words[0]).bit_count() == count and len(words) - 2 == 3 * count - 2
                passed,kind = audit(line,needed)
                if passed:
                    retained[kind] += 1
        print(count, 'free:', tested, 'records, relaxed survivors:',retained,flush=True)
        assert tested == expected and not any(retained.values())
    for count, needed in ((4,1),(5,2)):
        ctl = (base / f'mux-{count}-restore-control.txt').read_text().strip()
        assert audit(ctl, needed)[0]
    print('Both positive controls admitted.')


if __name__ == '__main__':
    main()
