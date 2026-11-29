"""Finite checks for the all-row cutoff theorems. Run with Python 3.10 or later."""

from collections import deque
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, isqrt
from random import Random


class Ports:
    """Three ordered halfports on each old vertex, doubled on export."""

    def __init__(self, size):
        self.edges = [[None] * 3 for _ in range(size)]

    def join(self, u, i, v, j):
        assert u != v and self.edges[u][i] is None and self.edges[v][j] is None
        self.edges[u][i], self.edges[v][j] = (v, j), (u, i)

    def remove(self, socket):
        u, i = socket
        v, j = self.edges[u][i]
        self.edges[u][i] = self.edges[v][j] = None
        return v, j

    def expand(self, count):
        start = len(self.edges)
        self.edges.extend([[None] * 3 for _ in range(count)])
        return start

    def check_cubic(self):
        for u, ports in enumerate(self.edges):
            assert len({v for v, _ in ports}) == 3
            assert all(v != u and self.edges[v][j] == (u, i) for i, (v, j) in enumerate(ports))

    def rows(self):
        result = []
        for u, ports in enumerate(self.edges):
            result.append(tuple(4 * u + k for k in (1, 2, 3)))
            for v, j in ports:
                result.append(tuple(sorted((4 * u, 4 * v + 1 + j))))
        return tuple(result)

    def bipartite(self):
        colors = {0: 0}
        todo = deque([0])
        good = True
        while todo:
            u = todo.popleft()
            for v, _ in self.edges[u]:
                if v in colors:
                    good &= colors[v] != colors[u]
                else:
                    colors[v] = 1 - colors[u]
                    todo.append(v)
        assert len(colors) == len(self.edges)
        return good


def ip_core(t, x, y):
    layers = 4 * t + 1
    hub = 8 * layers
    graph = Ports(hub + 4)
    for k in range(layers):
        for copy in (0, 1):
            for rail in range(4):
                j = rail
                if k < 4 * t:
                    bit = k // 4
                    phase = k % 4
                    if phase in (0, 2) and x & (1 << bit):
                        j = (rail + (1 if phase == 0 else -1)) % 4
                    if phase in (1, 3) and y & (1 << bit):
                        j = (-rail) % 4
                here = 8 * k + 4 * copy + rail
                nxt = 8 * ((k + 1) % layers) + 4 * copy + j
                graph.join(here, 1, nxt, 0)
                if k == 0:
                    graph.join(here, 2, hub + 2 * copy + rail // 2, rail % 2)
                elif copy == 0:
                    graph.join(here, 2, here + 4, 2)
    for copy in (0, 1):
        graph.join(hub + 2 * copy, 2, hub + 2 * copy + 1, 2)
    return graph, (hub, 2), [(0, 32, layers)]


def nor_core(t, bits):
    graph = Ports(6 * t)
    for module in range(t):
        start = 6 * module
        for layer in range(3):
            for side in (0, 1):
                other = side ^ int(layer == 0 and not (bits & (1 << module)))
                graph.join(start + 2 * layer + side, 1, start + 2 * ((layer + 1) % 3) + other, 0)
        for layer in (1, 2):
            graph.join(start + 2 * layer, 2, start + 2 * layer + 1, 2)
        graph.join(start + 1, 2, 6 * ((module + 1) % t), 2)
    return graph, (2, 2), [(0, 24, t)]


def patterns():
    neutral = [(i, j) for i in range(3) for j in range(3, 6) if (i, j) != (0, 3)]
    positive = [(0, 1)]
    for port, a in ((0, 2), (1, 7)):
        positive.extend(pair for pair in combinations(range(a, a + 4), 2) if pair != (a, a + 1))
        positive.extend(((a, a + 4), (a + 1, a + 4), (port, a + 4)))
    return (12, positive, (0, 1)), (6, neutral, (0, 3))


POSITIVE, NEUTRAL = patterns()


def signature(block):
    n, edges, (a, b) = block
    possible = [m for m in range(1 << n) if all(not (m >> u & m >> v & 1) for u, v in edges)]
    return [max(m.bit_count() for m in possible if not m & forbid) for forbid in (0, 1 << a, 1 << b, (1 << a) | (1 << b))]


def pad(source, positive, neutral):
    graph, tail, runs = source
    head = graph.remove(tail)
    marked = []
    for count, (width, edges, (left, right)) in ((positive, POSITIVE), (neutral, NEUTRAL)):
        runs.append((4 * len(graph.edges), 4 * width, count))
        neighbors = [sorted(v if u == i else u for u, v in edges if u == i or v == i) for i in range(width)]
        for _ in range(count):
            start = graph.expand(width)
            for u, v in edges:
                graph.join(start + u, neighbors[u].index(v), start + v, neighbors[v].index(u))
            graph.join(*tail, start + left, 2)
            tail = start + right, 2
            if width == 6:
                marked.extend(4 * u for u in range(start, start + width))
    graph.join(*tail, *head)
    return graph, runs, tuple(marked)


def check_sources():
    assert signature(POSITIVE) == [5, 5, 5, 4]
    assert signature(NEUTRAL) == [3, 3, 3, 2]
    totals = []
    for kind in ('IP', 'NOR'):
        total = 0
        for t in ((1, 2, 3) if kind == 'IP' else (3, 4, 5)):
            bits = 2 * t if kind == 'IP' else t

            def graph_for(mask):
                if kind == 'NOR':
                    return nor_core(t, mask)[0], mask == 0
                x, y = mask & ((1 << t) - 1), mask >> t
                return ip_core(t, x, y)[0], bool((x & y).bit_count() % 2)

            baseline = graph_for(0)[0].rows()
            changes = {}
            for i in range(bits):
                trial = graph_for(1 << i)[0].rows()
                for u, (old, new) in enumerate(zip(baseline, trial)):
                    if old != new:
                        assert u not in changes
                        changes[u] = i, new
            assert len(changes) <= (64 if kind == 'IP' else 4) * t
            for mask in range(1 << bits):
                graph, expected = graph_for(mask)
                graph.check_cubic()
                assert graph.bipartite() == expected
                predicted = list(baseline)
                for u, (i, row) in changes.items():
                    if mask & (1 << i):
                        predicted[u] = row
                assert tuple(predicted) == graph.rows()
                total += 1
        totals.append(total)
    print(f'Port signatures positive [5,5,5,4], neutral [3,3,3,2]; {totals[0]} IP and {totals[1]} NOR connected cubic predicates and complete row ownerships.')


def field_modulus(r):
    def remainder(a, b):
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        return a

    divisors = list(range(3, 1 << (r // 2 + 1), 2))
    for candidate in range((1 << r) + 1, 1 << (r + 1), 2):
        if all(remainder(candidate, d) for d in divisors):
            return candidate
    raise AssertionError('no irreducible field polynomial')


def writer_at(rows, runs, x, modulus):
    r = modulus.bit_length() - 1

    def mul(a, b):
        value = 0
        while b:
            if b & 1:
                value ^= a
            b >>= 1
            a <<= 1
            if a >> r:
                a ^= modulus
        return value

    @cache
    def power_sum(z, n):
        if n == 0:
            return 1, 0
        p, g = power_sum(z, n // 2)
        both, total = mul(p, p), g ^ mul(p, g)
        return (mul(both, z), total ^ both) if n % 2 else (both, total)

    def code(row, j):
        return row[j] + 1 if j < len(row) else 0

    def weighted_bit(y, w, initial, bit, n):
        period_value = 2 << bit
        width = (1 << bit)
        period = period_value // gcd(w, period_value)
        offset = initial % period_value

        def prefix(count):
            result = 0
            for multiple in range(1 + (w * max(count - 1, 0) + offset) // period_value):
                left = max(0, (multiple * period_value + width - offset + w - 1) // w)
                right = min(count, (multiple * period_value + period_value - offset + w - 1) // w)
                if left < right:
                    result ^= mul(power_sum(y, left)[0], power_sum(y, right - left)[1])
            return result

        cycles, tail = divmod(n, period)
        result = prefix(tail)
        if cycles:
            yp = power_sum(y, period)[0]
            advance, total = power_sum(yp, cycles)
            result = mul(advance, result) ^ mul(prefix(period), total)
        return result

    direct = 0
    for row in reversed(rows):
        for j in (2, 1, 0):
            direct = mul(direct, x) ^ code(row, j)

    managed = set()
    compressed = comparisons = 0
    for start, w, count in runs:
        first, stop = 2, count - 2
        if stop <= first:
            continue
        y = power_sum(x, 3 * w)[0]
        managed.update(range(start + first * w, start + stop * w))
        for slot in range(w):
            u = start + first * w + slot
            for i in range(1, stop - first):
                assert tuple(v + w * i for v in rows[u]) == rows[u + w * i]
                comparisons += 1
            for j in range(len(rows[u])):
                initial = code(rows[u], j)
                block = 0
                for bit in range(r):
                    block ^= mul(1 << bit, weighted_bit(y, w, initial, bit, stop - first))
                compressed ^= mul(power_sum(x, 3 * u + j)[0], block)
    for u, row in enumerate(rows):
        if u not in managed:
            for j, v in enumerate(row):
                compressed ^= mul(v + 1, power_sum(x, 3 * u + j)[0])
    assert direct == compressed
    return comparisons, direct


def check_layouts():
    for b in (72, 89):
        t = 3 * (b * b // 1536)
        for kind, source in (('IP', ip_core(t, 0, 0)), ('NOR', nor_core(t, 0))):
            n = len(source[0].edges)
            a = -(-(b * b - 4 * n - 48 * b) // 24)
            graph, runs, marked = pad(source, b, a)
            graph.check_cubic()
            rows = graph.rows()
            N = len(rows)
            assert N == 24 * ((b * b + 23) // 24) and isqrt(N) == b and len(marked) == 6 * a
            assert all(tuple(sorted(row)) == row and all(u in rows[v] for v in row) for u, row in enumerate(rows))
            assert len(set().union(*(set((v,) + rows[v]) for v in marked))) == 4 * len(marked)
            modulus = field_modulus((6 * N - 1).bit_length())
            values = [writer_at(rows, runs, x, modulus) for x in (0, 1, 37)]
            print(f'  {kind}, b={b}, t={t}, N={N}, neutral marks={len(marked)}, translated rows={values[-1][0]}, field values at 0,1,37={[v for _,v in values]}.')


def relabel(rows, marks, perm):
    image = dict(zip(marks, (marks[j] for j in perm)))
    result = [None] * len(rows)
    for u, row in enumerate(rows):
        result[image.get(u, u)] = tuple(sorted(image.get(v, v) for v in row))
    return tuple(result)


def row_map(seed, prime, u, row):
    value = (seed + 1) * 0x9e3779b1 + u
    for v in row:
        value = ((value ^ (value >> 11)) * 0x85ebca6b + v + 7) & 0xffffffff
    return ((value ^ (value >> 16)) * (seed + 3)) % prime


def check_additive_rows():
    graph, _, all_marks = pad(ip_core(2, 1, 2), 1, 2)
    rows = graph.rows()
    marks = all_marks[:5]
    positions = set(marks).union(*(set(rows[m]) for m in marks))
    for prime in (2, 3, 5):
        for seed in (3, 10, 14):
            def query(u, row):
                return row_map(seed, prime, u, row)

            fixed = sum(query(u, row) for u, row in enumerate(rows) if u not in positions)
            weights = []
            for physical in marks:
                coefficients = []
                for label in marks:
                    value = query(label, rows[physical])
                    for v in rows[physical]:
                        changed = tuple(sorted(label if w == physical else w for w in rows[v]))
                        value += query(v, changed)
                    coefficients.append(value)
                weights.append(coefficients)
            encodings = set()
            for perm in permutations(range(len(marks))):
                changed = relabel(rows, marks, perm)
                signature_key = tuple(changed[m] for m in marks)
                assert signature_key not in encodings
                encodings.add(signature_key)
                expected = sum(query(u, row) for u, row in enumerate(changed)) % prime
                assert expected == (fixed + sum(weights[i][j] for i, j in enumerate(perm))) % prime
    print('All 120 private permutations injective; 1,080 exact scalar sketch factorizations modulo 2, 3, 5.')


def check_covering():
    rng = Random(88017)
    cases = [(5, 2, 1, 120), (5, 2, 2, 120), (7, 3, 1, 25)]
    for m, p, q, centers in cases:
        perms = list(permutations(range(m)))
        weights = [[[rng.randrange(p) for _ in range(q)] for _ in range(m)] for _ in range(m)]
        if (p, q) == (2, 1):
            weights = [[[int({i, j} == {0, 1})] for j in range(m)] for i in range(m)]
        colors = [tuple(sum(weights[i][j][k] for i, j in enumerate(perm)) % p for k in range(q)) for perm in perms]
        all_colors = set(colors)
        max_distance = 0
        for center in [perms[0]] + rng.sample(perms[1:], centers - 1):
            best = {k: m + 1 for k in all_colors}
            for perm, color in zip(perms, colors):
                best[color] = min(best[color], sum(a != b for a, b in zip(center, perm)))
            max_distance = max(max_distance, max(best.values()))
            if center == perms[0] and (p, q) == (2, 1):
                assert best[(1,)] == 3
        assert max_distance <= 3 * (p - 1) * q
        print(f'  S_{m}, p={p}, q={q}: {len(all_colors)} fibers, {centers} centers, maximum tested nearest distance {max_distance}.')


def feature_indices(m, d):
    features = []
    width = 0
    for k in range(d + 1):
        for rows in combinations(range(m), k):
            index = {}
            for image in permutations(range(m), k):
                index[image] = width
                width += 1
            features.append((rows, index))
    return features


def check_degree_rank(m, d):
    features = feature_indices(m, d)
    basis = {}

    def remainder(row):
        while row and row.bit_length() in basis:
            row ^= basis[row.bit_length()]
        return row

    def vector(perm):
        return sum(1 << index[tuple(perm[i] for i in rows)] for rows, index in features)

    small = big = 0
    for perm in permutations(range(m)):
        if sum(i != j for i, j in enumerate(perm)) <= 3 * d:
            row = remainder(vector(perm))
            if row:
                basis[row.bit_length()] = row
            small += 1
    for perm in permutations(range(m)):
        if sum(i != j for i, j in enumerate(perm)) > 3 * d:
            assert remainder(vector(perm)) == 0
            big += 1
    print(f'  F2 row span S_{m}, degree {d}: rank {len(basis)}, {small} points generate all {big} remaining evaluations.')


def bypasses(perm):
    unused = set(range(len(perm)))
    while unused:
        u = min(unused)
        cycle = []
        while u in unused:
            unused.remove(u)
            cycle.append(u)
            u = perm[u]
        for j in range(0, 2 * (len(cycle) // 2), 2):
            v = cycle[j]
            yield cycle[j - 1], v, perm[v]


def check_cancellation():
    m, d = 7, 2
    rng = Random(908)
    coefficients = {(u, v, i, j): rng.randrange(-100, 100) for u, v in combinations(range(m), 2) for i, j in permutations(range(m), 2)}

    @cache
    def polynomial(perm):
        return sum(coefficients[u, v, perm[u], perm[v]] for u, v in combinations(range(m), 2))

    count = 0
    for perm in permutations(range(m)):
        supp = sum(i != j for i, j in enumerate(perm))
        if supp <= 3 * d:
            continue
        edits = list(bypasses(perm))[:d + 1]
        assert len(edits) == d + 1
        value = control = 0
        for subset in range(1 << len(edits)):
            sign = (-1) ** subset.bit_count()
            altered = list(perm)
            for k, (pred, v, succ) in enumerate(edits):
                if subset & (1 << k):
                    altered[v], altered[pred] = v, succ
            assert sorted(altered) == list(range(m))
            if subset:
                assert sum(i != j for i, j in enumerate(altered)) < supp
            value += sign * polynomial(tuple(altered))
            control += sign * int(all(altered[v] == perm[v] for _, v, _ in edits))
        assert value == 0 and control == 1
        count += 1
    print(f'  Integer alternating identities on {count} seven-point permutations, with nonzero degree-three controls.')


def check_communication():
    t = 3
    n = 1 << t
    largest = [0, 0]
    for mask in range(1 << n):
        xs = [x for x in range(n) if mask & (1 << x)]
        for color in (0, 1):
            ys = [y for y in range(n) if all((x & y).bit_count() % 2 == color for x in xs)]
            largest[color] = max(largest[color], len(xs) * len(ys))
    assert max(largest) <= n
    for p in (2, 3, 5):
        points = list(product((0, 1), repeat=t))
        top = sum((-1) ** (t - sum(y)) * int(not any(y)) for y in points) % p
        assert top != 0
    print(f'IP_3 rectangle maxima by color {largest}; NOR top coefficient nonzero modulo 2, 3, 5.')


if __name__ == '__main__':
    check_sources()
    check_layouts()
    check_additive_rows()
    check_covering()
    check_degree_rank(5, 1)
    check_degree_rank(7, 2)
    check_cancellation()
    check_communication()
    print('All finite checks passed.')
