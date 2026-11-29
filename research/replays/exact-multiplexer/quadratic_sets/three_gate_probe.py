"""Exact two-equation maximum on three disjoint formal ANDs, modulo local affine symmetry."""

from collections import deque
from itertools import combinations

import numpy as np


N = 6
SIZE = 1 << N
FULL = (1 << SIZE) - 1
LIN = [sum(((i & x).bit_count() & 1) << x for x in range(SIZE)) for i in range(SIZE)]
AFF = LIN + [v ^ FULL for v in LIN]
PRODUCTS = tuple(LIN[1 << i] & LIN[1 << (i + 1)] for i in range(0, 6, 2))


def equations():
    result = set(AFF)
    for i, j in combinations(range(1, SIZE), 2):
        if i ^ j < j:
            continue
        product = LIN[i] & LIN[j]
        result.update(product ^ f for f in AFF)
    return result


def generators():
    permutations = []
    for block in range(3):
        shift = 2 * block
        for first, second in ((0, 1), (1, 2), (2, 3)):
            lookup = list(range(4))
            lookup[first], lookup[second] = lookup[second], lookup[first]
            permutations.append([(x & ~(3 << shift)) | (lookup[(x >> shift) & 3] << shift)
                                 for x in range(SIZE)])
    for block in (0, 1):
        shift = 2 * block
        permutations.append([x ^ ((((x >> shift) ^ (x >> (shift + 2))) & 3) * 5 << shift)
                             for x in range(SIZE)])
    tables = []
    for perm in permutations:
        byte_tables = []
        for i in range(8):
            addresses = perm[8 * i:8 * i + 8]
            byte_tables.append([sum(1 << a for j, a in enumerate(addresses) if (b >> j) & 1)
                                for b in range(256)])
        tables.append(byte_tables)
    return tables


def orbits(collection):
    remaining = collection.copy()
    gen = generators()
    result = []
    while remaining:
        rep = min(remaining)
        remaining.remove(rep)
        queue = deque([rep])
        size = 0
        while queue:
            v = queue.popleft()
            size += 1
            chunks = v.to_bytes(8, "little")
            for tab in gen:
                w = sum(row[b] for row, b in zip(tab, chunks))
                if w in remaining:
                    remaining.remove(w)
                    queue.append(w)
        result.append((rep, size))
    return result


def main():
    all_equations = equations()
    reps = orbits(all_equations)
    print(f"{len(all_equations)} equations, {len(reps)} orbits", flush=True)
    second = np.array(sorted(all_equations), dtype=np.uint64)
    best = 0
    witness = None
    counts = {}
    for rep, orbit in reps:
        domains = second & np.uint64(rep)
        sizes = np.bitwise_count(domains)
        ids = np.nonzero(sizes >= max(12, best))[0]
        for product in PRODUCTS:
            supported = np.zeros(len(ids), dtype=bool)
            candidates = domains[ids]
            for f in AFF:
                supported |= (candidates & np.uint64(product ^ f)) == 0
            ids = ids[supported]
        if ids.size:
            top = int(sizes[ids].max())
            if top > best:
                best = top
                i = ids[np.argmax(sizes[ids])]
                witness = (hex(rep), hex(int(second[i])), hex(int(domains[i])))
            for amt, count in zip(*np.unique(sizes[ids], return_counts=True)):
                counts[int(amt)] = counts.get(int(amt), 0) + int(count) * orbit
    print("maximum", best, "witness", witness, "partial upper tail", sorted(counts.items()))


if __name__ == "__main__":
    main()
