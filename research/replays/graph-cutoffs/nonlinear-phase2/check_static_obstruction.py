"""Finite checks of the container obstruction, the cycle, and the transcript extension."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt
from random import Random


def atoms(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def submasks(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def as_mask(indices):
    mask = 0
    for i in indices:
        mask |= 1 << i
    return mask


class Dictionary:
    def __init__(self, rows, q):
        self.rows = rows
        containing = defaultdict(list)
        for row in rows:
            for part in submasks(row):
                containing[part].append(row)
        self.containers = {}
        for part, bag in containing.items():
            counts = Counter(v for row in bag for v in atoms(row))
            thresh = q * len(bag)
            frequent = sum(v for v, n in counts.items() if n >= thresh)
            assert not part & ~frequent
            assert frequent.bit_count() * q <= max(row.bit_count() for row in bag)
            self.containers[part] = frequent
        self.code = {}
        for part in containing:
            f = 0
            while part & ~self.containers[f]:
                remaining = part & ~self.containers[f]
                old_count = len(containing[f])
                f |= remaining & -remaining
                assert len(containing[f]) < q * old_count
            assert not (f & ~part or part & ~self.containers[f])
            self.code[part] = f
        self.keys = sorted(set(self.code.values()))
        self.max_length = max(f.bit_count() for f in self.keys)

    def bound_for_row(self, row, colors):
        old_keys = [f for f in submasks(row) if f.bit_count() <= self.max_length]
        region = row
        for f in old_keys:
            region |= self.containers[f]
        old_colors = {colors[f] for f in old_keys if f in colors}
        spoiled = 0
        for f, color in colors.items():
            outside = f & ~row
            if outside.bit_count() == 1 and not (outside & region) and color in old_colors:
                spoiled |= outside
        return region, spoiled


def next_prime(start):
    value = max(2, start)
    while any(value % d == 0 for d in range(2, isqrt(value) + 1)):
        value += 1
    return value


class Encoder:
    def __init__(self, dictionary, positive, n, radius, seed):
        self.dictionary = dictionary
        self.positive = positive
        self.radius = radius
        # Dense integer indices of realized fingerprints are enough for the finite construction.
        prime = next_prime(max(len(dictionary.keys), n) + 1)
        rng = Random(seed)
        poly = [rng.randrange(prime) for _ in range(8)]
        self.colors = {}
        for idx, key in enumerate(dictionary.keys):
            y = 0
            for a in poly:
                y = (y * idx + a) % prime
            self.colors[key] = y % n

    def address(self, x):
        if x.bit_count() <= self.radius:
            return ('public', x)
        if self.positive & x:
            return ('positive',)
        f = self.dictionary.code.get(x)
        if f is None:
            return ('default',)
        return ('color', self.colors[f])

    def decode(self, address):
        if address[0] == 'public':
            return bool(address[1] & self.positive)
        return address[0] == 'positive'

    def predictions(self, training, universe):
        subsets = list(submasks(training))
        old = {self.address(mask) for mask in subsets}
        return sum(v for v in atoms(universe & ~training)
                   if all(self.address(mask | v) not in old for mask in subsets))


def cycle(n):
    order = list(range(0, n, 3)) + [i for i in range(n) if i % 3]
    physical = {position: 1 << v for v, position in enumerate(order)}
    edges = [physical[i] | physical[(i + 1) % n] for i in range(n)]
    ignored = sum(physical[i] for i in range(0, n - 2, 2))
    full = (1 << n) - 1
    assert ignored.bit_count() == n // 2 and all(edge & (full ^ ignored) for edge in edges)
    greedy = 0
    for v in atoms(full):
        if all(edge & greedy == 0 for edge in edges if edge & v):
            greedy |= v
    assert greedy.bit_count() == n // 3
    # Cyclic successor is an explicit perfect matching in the bipartite double.
    assert len({physical[(i + 1) % n] for i in range(n)}) == n
    return ignored, edges


def overlap_dictionary(n, groups, axes):
    shared = groups + axes
    rows = []
    for k, start in enumerate(range(shared, n, 4)):
        rows.append(as_mask([k % groups, groups + (k // groups) % axes,
                             *range(start, min(n, start + 4))]))
    assert sum(1 for v in range(n) if any(row >> v & 1 for row in rows)) == n
    return rows


def check_instance(n, groups, axes, radius, all_guesses):
    full = (1 << n) - 1
    ignored, edges = cycle(n)
    positive = full ^ ignored
    rows = overlap_dictionary(n, groups, axes)
    dictionary = Dictionary(rows, Fraction(1, 2))
    encoder = Encoder(dictionary, positive, n, radius, 752)
    assert all(encoder.decode(encoder.address(edge)) for edge in edges)
    assert not encoder.decode(encoder.address(0))
    for part in dictionary.code:
        assert encoder.decode(encoder.address(part)) == bool(part & positive)
    most_detected = max_spoiled = honest = dishonest = 0
    for row in rows:
        region, spoiled = dictionary.bound_for_row(row, encoder.colors)
        max_spoiled = max(max_spoiled, spoiled.bit_count())
        choices = submasks(row) if all_guesses else [row & ignored]
        for training in choices:
            marked = encoder.predictions(training, full)
            if not (training & positive):
                assert positive & ~marked == 0
                detected = ignored & ~marked
                assert not detected & ~(region | spoiled)
                most_detected = max(most_detected, detected.bit_count())
                honest += 1
            else:
                if training.bit_count() <= radius:
                    assert marked == full ^ training
                else:
                    assert not marked
                dishonest += 1
    assert most_detected < ignored.bit_count() // 2
    return (len(rows), dictionary.max_length, len(dictionary.keys),
            honest, dishonest, ignored.bit_count(), most_detected, max_spoiled)


def transcript_control():
    n, m = 5, 5
    all_inputs = range(1 << n)
    all_edges = [mask for mask in all_inputs if mask.bit_count() == 2]
    count = 0
    for edge_mask in range(1 << len(all_edges)):
        graph = [edge for i, edge in enumerate(all_edges) if edge_mask >> i & 1]
        covers = [c for c in all_inputs if all(c & edge for edge in graph)]
        cover = min(covers, key=int.bit_count)
        # An adaptive sequence consults the previously assigned address on each step.
        assigned = {}
        for turns in range(m):
            labels = {a: bool(x & cover) for x, a in assigned.items()}
            representatives = {value: a for a, value in labels.items()}
            for value in {bool(x & cover) for x in all_inputs}:
                if value not in representatives:
                    a = len(labels)
                    labels[a] = value
                    representatives[value] = a
            ext = [assigned.get(x, representatives[bool(x & cover)]) for x in all_inputs]
            assert len(set(ext)) <= m
            assert all(ext[x] == a for x, a in assigned.items())
            assert all(labels[ext[x]] == bool(x & cover) for x in all_inputs)
            count += 1
            if turns < m - 1:
                prior = sum((a + 1) * (x + 3) for x, a in assigned.items())
                x = (edge_mask * 11 + 7 * turns + prior) % (1 << n)
                while x in assigned:
                    x = (x + 1) % (1 << n)
                assigned[x] = len(assigned)
    return count


def main():
    for n, g, a, radii, exhaustive in [
        (99, 5, 4, (1, 2), True),
        (1539, 12, 16, (1,), False),
    ]:
        for r in radii:
            result = check_instance(n, g, a, r, exhaustive)
            rows, rank, keys, honest, wrong, total, worst, spoiled = result
            print(f"N={n}, r={r}, {rows} overlapping rows cover every vertex, {keys} fingerprints "
                  f"of maximum length {rank}; {honest} honest and {wrong} dishonest subsets tested; "
                  f"at most {worst}/{total} ignored vertices detected in any honest test, "
                  f"at most {spoiled} extra vertices in each hash-collision allowance")
    checks = transcript_control()
    assert checks == 5120
    print(f"{checks:,} adaptive transcript extensions over all 1,024 labelled graphs on five vertices.")


if __name__ == '__main__':
    main()
