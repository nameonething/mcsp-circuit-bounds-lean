"""Exhaust the short-flip injection and cross-box counting bounds."""
from itertools import combinations, product
from math import comb
from random import Random

from masked_key_lists import balanced_unique_cover, nearby_cover


def check_cell(points, d, half_radius):
    used = {}
    for x in points:
        variable = 0
        for y in points:
            if (x ^ y).bit_count() <= 2 * half_radius:
                variable |= x ^ y
        missed = [j for j in range(d) if not variable & (1 << j)]
        for w in range(min(half_radius, len(missed)) + 1):
            for part in combinations(missed, w):
                reached = x ^ sum(1 << j for j in part)
                assert reached not in used
                used[reached] = x
    assert len(used) <= 1 << d
    return len(used)


rng = Random(71037)
cells = pairs = images = 0
for d in (2, 3, 4):
    masks = range(1, 1 << (1 << d)) if d <= 3 else [rng.randrange(1, 65536) for _ in range(300)]
    for mask in masks:
        S = [x for x in range(1 << d) if (mask >> x) & 1]
        for t in (1, 2):
            images += check_cell(S, d, t)
            cells += 1

d = 4
boxes = []
for spec in product((-1,0,1), repeat=d):
    pins = sum(1 << j for j, b in enumerate(spec) if b >= 0)
    bits = sum(1 << j for j, b in enumerate(spec) if b == 1)
    boxes.append((pins, bits))
for a, x in boxes:
    for b, y in boxes:
        for radius in (1, 2):
            count = sum(1 for key in range(1 << d) if key & a == x and ((key ^ y) & b).bit_count() <= radius)
            upper = sum(comb(d,j) for j in range(radius+1)) * (1 << (d - (a | b).bit_count()))
            assert count <= upper
            pairs += 1
print(f'{cells:,} cell/radius injections and {images:,} distinct images checked; {pairs:,} ordered cross-box bounds passed')

trials = 0
v, L = 2, 4
for drop in range(3):
    for i in range(5):
        # Each fine box fixes one endpoint per layer. A nonlinear bit creates
        # irregular subsets, and projecting away drop bits groups boxes in a list.
        perm = list(range(1 << L))
        rng.shuffle(perm)
        extra = [rng.getrandbits(1) for _ in range(1 << (v * L))]
        codes = []
        classes = []
        for x in range(1 << (v * L)):
            orient = [0] + [x & 1] * (L-1)
            signature = sum(((x >> (2*r+orient[r])) & 1) << r for r in range(L))
            codes.append((perm[signature] >> drop, extra[x]))
            classes.append((signature, extra[x]))
        if drop == 0:
            for t in (1,2):
                failures = 0
                for x in range(len(codes)):
                    cover = nearby_cover(v, [(0,1)], L, codes.__getitem__, x, t)
                    assert cover
                    failures += len(cover) > 1
                    trials += 1
                assert failures / len(codes) <= (1 + t) / L
        else:
            for x, value in enumerate(codes):
                cover = nearby_cover(v,[(0,1)],L,codes.__getitem__,x)
                hidden = nearby_cover(v,[(0,1)],L,classes.__getitem__,x)
                assert hidden and (cover is None or cover & {0,1})
                trials += 1
print(f'{trials:,} nonlinear single- and multiple-table radius trials checked on complete key spaces')

# The center of this three-vertex path is the unique minimum cover. Each
# center signature in the first regime may have an arbitrary balanced split.
# In mixed mode the other regime uses the two leaves in the second layer.
balanced_trials = 0
for positions in (2, 3):
    dimension = 3 * positions
    keys = range(1 << dimension)
    for mixed in (True, False):
        for _ in range(3):
            cells = {}
            for x in keys:
                centers = tuple(x >> (3*r+1) & 1 for r in range(positions))
                if mixed and centers[0]:
                    signature = ('two leaves', centers[0], centers[2:], x >> 3 & 1, x >> 5 & 1)
                else:
                    signature = ('centers', centers)
                cells.setdefault(signature, []).append(x)
            observed = {}
            for signature, cell in cells.items():
                rng.shuffle(cell)
                for j,x in enumerate(cell):
                    observed[x] = (signature, signature[0] == 'centers' and j >= len(cell)//2)
            counts = {}
            for value in observed.values():
                counts[value] = counts.get(value,0)+1
            assert set(counts.values()) == {1 << (dimension-positions-1)}
            # Check every input for two positions and a fixed sample for three.
            for x in keys if positions == 2 else rng.sample(list(keys), 50):
                assert balanced_unique_cover(3, [(0,1),(1,2)], positions, observed.__getitem__, x) == {1}
                balanced_trials += 1
print(f'{balanced_trials:,} deterministic radius-two tests passed on balanced nonlinear unique-cover examples')
