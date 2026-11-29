"""Check equal-size extensions, including repeated targets in different contexts."""
from itertools import combinations
from random import Random

from balanced_mask_grid import balanced_grid


m = 6
n = 1 << m
shapes = [0b000111, 0b011001, 0b101010]
assert all(x.bit_count() == m//2 for x in shapes)
assert min((x^y).bit_count() for x,y in combinations(shapes, 2)) == 4
rng = Random(63621)
cases = [
    [(0,0), (0,0), (0,0)],
    [(63,63), (63,63), (63,0)],
    [(3,4), (3,16), (60,4)],
]
cases.extend([[(rng.randrange(n),rng.randrange(n)) for _ in shapes] for _ in range(5)])
checked = forced = 0
for targets in cases:
    for subset in range(1 << len(shapes)):
        required = [i for i in range(len(shapes)) if subset >> i & 1]
        if len({targets[i] for i in required}) != len(required):
            continue
        balanced_grid(m, targets, shapes, required)
        checked += 1
        forced += len(required)
print(f'{checked:,} balanced grid partitions, {checked*n*n:,} cell assignments and '
      f'{forced:,} forced labels passed; each of the 128 labels has exactly 32 cells.')

# A full small instance. An isolated original vertex supplies m context
# bits and the appended edge supplies the m row bits and m column bits.
targets = [(0,0), (0,0), (3,4)]
contexts = [0, 1, 1]
default, mixed_labels = balanced_grid(m, targets, shapes, [])
overrides = {c: balanced_grid(m, targets, shapes, [i for i,k in enumerate(contexts) if k==c])[0]
             for c in set(contexts)}
available = sorted(set(range(2*n)) - set(mixed_labels))
rename = dict(zip(mixed_labels, range(3)))
rename.update(zip(available, range(3,2*n)))
sizes = [0] * (2*n)
for context in range(n):
    grid = overrides.get(context, default)
    for row in grid:
        for label in row:
            sizes[rename[label]] += 1
for i, ((a,b),ctx) in enumerate(zip(targets, contexts)):
    assert rename[overrides[ctx][a][b]] == i
assert all(size == n*n//2 for size in sizes)
print(f'All {n**3:,} keys of a graph instance satisfy the balanced count; '
      'the three designated keys receive precisely the three requested public identifiers.')
