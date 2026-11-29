"""Return and check a minimum signed-AND circuit for an eight-data restriction."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import permutations
import json
from pathlib import Path


SPECTRUM = (
    {0: 8, 1: 24, 2: 64, 3: 30, 4: 104, 5: 8, 6: 18},
    {3: 208, 4: 96, 5: 384, 6: 208, 7: 112, 8: 16},
    {5: 168, 6: 432, 7: 704, 8: 288, 9: 200},
    {8: 544, 9: 688, 10: 432, 11: 128},
    {10: 24, 11: 664, 12: 416, 13: 16},
    {13: 96, 14: 352},
    {16: 112},
    {19: 16},
    {21: 1},
)


def parse_record(line):
    free, output, *packed = map(int, line.split(','))
    return free, output, tuple(divmod(value, 128) for value in packed)


def dump_record(record):
    free, output, gates = record
    return ','.join(map(str, (free, output, *(128*min(a,b)+max(a,b) for a,b in gates))))


@lru_cache(maxsize=256)
def input_tables(free):
    addresses = [a for a in range(8) if free >> a & 1]
    assignments = 1 << len(addresses)
    rows = 8 * assignments
    mask = (1 << rows) - 1
    selectors = [sum(1 << i for i in range(rows) if i >> j & 1) for j in range(3)]
    data = [0] * 8
    for j, address in enumerate(addresses):
        data[address] = sum(1 << i for i in range(rows) if i >> (j+3) & 1)
    target_parts = [sum(1 << (8*w + a) for w in range(assignments)) for a in range(8)]
    return mask, (0, *selectors, *data), target_parts


def validate(record):
    """Check every truth-table row, topological order, live gates and free wires."""
    free, out, gates = record
    assert 0 <= free < 256
    mask, inputs, parts = input_tables(free)
    values = list(inputs)

    def literal(w):
        assert 0 <= w//2 < len(values)
        return values[w//2] ^ (mask if w & 1 else 0)

    for a,b in gates:
        values.append(literal(a) & literal(b))
    answer = literal(out)
    dependencies = {out//2}
    for i in range(len(gates)-1, -1, -1):
        assert 12+i in dependencies, ('unused gate', i)
        dependencies.update(w//2 for w in gates[i])
    fixed_ones = 0
    for address, part in enumerate(parts):
        actual = answer & part
        if free >> address & 1:
            assert actual == inputs[4+address] & part, ('wrong datum', address)
        else:
            assert 4+address not in dependencies, ('fixed wire used', address)
            assert actual in (0,part), ('nonconstant fixed entry', address)
            if actual:
                fixed_ones |= 1 << address
    return fixed_ones


def symmetries():
    for perm in permutations(range(3)):
        for shift in range(8):
            images = [shift ^ sum(((a>>j)&1) << perm[j] for j in range(3)) for a in range(8)]
            for complement in range(2):
                yield perm, shift, images, complement


def image_masks(free, ones, images, complement):
    signed_ones = (255 ^ free ^ ones) if complement else ones
    return (sum(1 << images[a] for a in range(8) if free >> a & 1),
            sum(1 << images[a] for a in range(8) if signed_ones >> a & 1))


def transform(record, perm, shift, images, complement):
    free, output, gates = record
    mapping = [0]
    mapping.extend(2 * (1 + i) + ((shift >> i) & 1) for i in perm)
    mapping.extend(2 * (4 + a) + complement for a in images)
    mapping.extend(2 * (12+i) for i in range(len(gates)))

    def wire(w):
        return mapping[w//2] ^ (w & 1)

    transformed = tuple((wire(a), wire(b)) for a,b in gates)
    return image_masks(free, 0, images, False)[0], wire(output) ^ complement, transformed


@lru_cache(maxsize=1)
def library():
    table = {}
    all_symmetries = list(symmetries())
    lines = Path(__file__).with_name('representatives.txt').read_text().splitlines()
    for line in lines:
        rec = parse_record(line)
        fixed = validate(rec)
        previous_size = len(table)
        for perm,shift,images,complement in all_symmetries:
            key = image_masks(rec[0], fixed, images, complement)
            if key not in table:
                table[key] = transform(rec, perm, shift, images, complement)
            else:
                assert len(table[key][2]) == len(rec[2])
        assert len(table) > previous_size, 'redundant orbit representative'
    assert len(table) == 3**8
    return table


def lookup(free, fixed_ones):
    if not 0 <= free < 256 or not 0 <= fixed_ones < 256 or free & fixed_ones:
        raise ValueError('use disjoint eight-bit masks for free slots and fixed ones')
    return library()[free, fixed_ones]


def verify_all():
    counts = [Counter() for _ in range(9)]
    rows = 0
    costs = json.loads(Path(__file__).with_name('sizes-by-ternary-index.json').read_text())['minimum_gate_count']
    assert len(costs) == 3**8
    for (free,ones),rec in library().items():
        assert validate(rec) == ones
        code = sum((2 if free >> i & 1 else (ones >> i) & 1)*3**i for i in range(8))
        assert costs[code] == len(rec[2])
        n = free.bit_count()
        counts[n][len(rec[2])] += 1
        rows += 8 << n
    assert counts == list(SPECTRUM) and rows == 524288
    print('All 6,561 labeled restrictions passed all 524,288 truth-table rows.')
    for n, counts_n in enumerate(counts):
        print(f'{n} free: {dict(sorted(counts_n.items()))}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('free', nargs='?', type=lambda s:int(s,0))
    parser.add_argument('ones', nargs='?', type=lambda s:int(s,0))
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    if args.verify:
        verify_all()
    elif args.free is not None and args.ones is not None:
        rec = lookup(args.free, args.ones)
        print(f'{len(rec[2])} gates')
        print(dump_record(rec))
    else:
        parser.error('supply a free mask and a fixed-one mask, or use --verify')
