"""Exact finite checks for affine decoder costs and random reconstruction supports.

Run with Python 3.10 or later. Only the standard library is used.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial

from affine_writer import minimum_affine_decoder


def parity(x):
    return x.bit_count() % 2


def subspaces(m):
    spaces = {frozenset({0}): ()}
    queue = list(spaces)
    for space in queue:
        for x in range(1, 1 << m):
            if x in space:
                continue
            extended = space | {v ^ x for v in space}
            if extended not in spaces:
                spaces[extended] = (*spaces[space], x)
                queue.append(extended)
    return spaces


def solve(equations, dimension):
    """Return a particular solution, coefficient rank, or None if inconsistent."""
    pivots = {}
    for vector, rhs in equations:
        assert 0 <= vector < 1 << dimension and rhs in (0, 1)
        while vector:
            i = vector.bit_length() - 1
            if i not in pivots:
                pivots[i] = vector, rhs
                break
            row, value = pivots[i]
            vector ^= row
            rhs ^= value
        if not vector and rhs:
            return None
    particular = 0
    for i, (row, value) in sorted(pivots.items()):
        if parity(row & particular) != value:
            particular |= 1 << i
    return particular, len(pivots)


def mass(equations, dimension):
    result = solve(equations, dimension)
    return Fraction(0) if result is None else Fraction(1, 1 << result[1])


def columns_of(basis, width):
    return [sum(((v >> i) & 1) << j for j, v in enumerate(basis)) for i in range(width)]


def imbalance_columns(offset, columns):
    sums = Counter()
    for i, column in enumerate(columns):
        sums[column] += 1 - 2 * ((offset >> i) & 1)
    return {column: value for column, value in sums.items() if column and value}


def block_moments(offset, columns, dimension, blocks, weights, fixed=()):
    # Moment calculation from affine intersections, without listing assignments.
    denominator = mass(fixed, dimension)
    assert denominator
    tests = [tuple((columns[i], (offset >> i) & 1) for i in block) for block in blocks]
    probabilities = [mass((*fixed, *test), dimension) / denominator for test in tests]
    mean = sum(w * (1 - p) for w, p in zip(weights, probabilities))
    variance = sum(
        weights[i] * weights[j] * (mass((*fixed, *a, *b), dimension) / denominator
                                   - probabilities[i] * probabilities[j])
        for i, a in enumerate(tests) for j, b in enumerate(tests)
    )
    return mean, variance


def unequal_assignments(offset, columns, dimension, blocks, weights):
    def moments(fixed):
        return block_moments(offset, columns, dimension, blocks, weights, fixed)

    fixed = ()
    if not moments(fixed)[1]:
        return None
    for i in range(dimension):
        children = [(*fixed, (1 << i, b)) for b in (0, 1)]
        stats = [moments(child) for child in children]
        if stats[0][0] == stats[1][0]:
            fixed = children[0 if stats[0][1] else 1]
            continue
        low, high = sorted(children, key=lambda child: moments(child)[0])
        for j in range(i + 1, dimension):
            low = min(((*low, (1 << j, b)) for b in (0, 1)), key=lambda s: moments(s)[0])
            high = max(((*high, (1 << j, b)) for b in (0, 1)), key=lambda s: moments(s)[0])
        return tuple(sum(bit * col for col, bit in point) for point in (low, high))
    raise AssertionError("positive variance failed to give distinct assignments")


def partitions(indices):
    if not indices:
        yield ()
        return
    first, *rest = indices
    for part in partitions(rest):
        yield ((first,), *part)
        for i, block in enumerate(part):
            yield (*part[:i], (first, *block), *part[i + 1:])


def check_costs():
    affine = blocks_checked = unequal = 0
    for width in range(1, 6):
        for space, basis in subspaces(width).items():
            unseen = set(range(1 << width))
            while unseen:
                offset = min(unseen)
                words = {offset ^ v for v in space}
                unseen -= words
                cols = columns_of(basis, width)
                imbalances = imbalance_columns(offset, cols)
                weights = [x.bit_count() for x in words]
                mean = Fraction(sum(weights), len(words))
                var = sum((x - mean) ** 2 for x in weights) / len(weights)
                assert bool(imbalances) == (min(weights) != max(weights))
                assert var == Fraction(sum(x * x for x in imbalances.values()), 4)
                affine += 1
                if width > 4:
                    continue
                for part in partitions(list(range(width))):
                    costs = tuple(i + 1 for i in range(len(part)))
                    def cost(word):
                        return sum(w for w, block in zip(costs, part)
                                   if any(word & (1 << bit) for bit in block))
                    sample = [cost(x) for x in words]
                    expected = Fraction(sum(sample), len(sample))
                    expected_var = sum((x - expected) ** 2 for x in sample) / len(sample)
                    assert block_moments(offset, cols, len(basis), part, costs) == (expected, expected_var)
                    pair = unequal_assignments(offset, cols, len(basis), part, costs)
                    assert (pair is not None) == bool(expected_var)
                    if pair is not None:
                        def word(a):
                            return offset ^ sum(parity(a & col) << i for i, col in enumerate(cols))
                        assert cost(word(pair[0])) < expected < cost(word(pair[1]))
                        unequal += 1
                    blocks_checked += 1
    print(f"{affine} affine subspaces/cosets, {blocks_checked} weighted party partitions,"
          f" {unequal} explicit pairs across the mean")


def check_hypergraph(n, edges):
    full = (1 << n) - 1
    degrees = [sum((e >> v) & 1 for e in edges) for v in range(n)]
    choices = [[x for x in range(1, 1 << n) if (x & ~e) == 0 and parity(x)] for e in edges]
    counts = Counter({0: 1})
    for options in choices:
        updated = Counter()
        for used, count in counts.items():
            for more in options:
                updated[used | more] += count
        counts = updated
    total = sum(counts.values())
    indep_sizes = Counter()
    moments = {}
    for subset in range(1 << n):
        direct = Fraction(sum(v for mask, v in counts.items() if not mask & subset), total)
        free = all(e & subset != e for e in edges)
        expected = Fraction(1, 1 << sum(d for v, d in enumerate(degrees) if subset >> v & 1)) if free else Fraction(0)
        assert direct == expected
        moments[subset] = direct
        if free:
            indep_sizes[subset.bit_count()] += 1
    alpha = max(indep_sizes)
    opt_probability = sum(m for a, m in moments.items() if a.bit_count() == alpha)
    assert opt_probability == Fraction(sum(c for u, c in counts.items() if (full ^ u).bit_count() == alpha), total)
    radix = 1 << (n + 1)
    # Scale away vertex marginals and encode all independent-set counts in one rational evaluation.
    value = sum(Fraction(c, total) * product_fraction(
        1 + Fraction(1 << degrees[i], radix) for i in range(n) if not u >> i & 1
    ) for u, c in counts.items())
    digits = int(value * radix ** n)
    for j in range(n, -1, -1):
        digits, digit = divmod(digits, radix)
        assert digit == indep_sizes[j]
    assert digits == 0
    return len(moments)


def product_fraction(values):
    out = Fraction(1)
    for value in values:
        out *= value
    return out


def check_hypergraphs():
    graphs = joint = 0
    for n, t in ((4, 2), (5, 3)):
        edges = [sum(1 << v for v in e) for e in combinations(range(n), t)]
        for flags in range(1 << len(edges)):
            joint += check_hypergraph(n, [e for i, e in enumerate(edges) if flags >> i & 1])
            graphs += 1
    # Different edge sizes, two identical headers, and an isolated vertex.
    joint += check_hypergraph(5, [1, 7, 7, 12])
    print(f"{graphs + 1} hypergraphs, {joint} joint probabilities, optima and generating functions")


def all_three_gate_costs():
    """Exact B2 distances on three input bits, modulo free output complement."""
    rows = 8
    full = (1 << rows) - 1
    def norm(t):
        return min(t, full ^ t)
    inputs = {0, *(norm(sum(((x >> i) & 1) << x for x in range(rows))) for i in range(3))}
    costs = {x: 0 for x in inputs}
    frontier = {frozenset()}
    depth = 0
    while len(costs) < 1 << (rows - 1):
        following = set()
        depth += 1
        for state in frontier:
            wires = inputs | state
            for a, b in combinations(wires, 2):
                for f in (a ^ b, a & b, a & (full ^ b), (full ^ a) & b, (full ^ a) & (full ^ b)):
                    f = norm(f)
                    if f not in wires:
                        following.add(state | {f})
                        costs.setdefault(f, depth)
        frontier = following
    return {t: costs[norm(t)] for t in range(full + 1)}


def check_orbits():
    costs = all_three_gate_costs()
    n, m = 8, 3
    full = (1 << n) - 1
    orbits = {}
    for t in range(full + 1):
        translations = {sum(((t >> (x ^ h)) & 1) << x for x in range(n)) for h in range(n)}
        orbits[t] = translations | {full ^ s for s in translations}
        assert {costs[s] for s in orbits[t]} == {costs[t]}
    # All affine lines in the 256-element space. Compare two ways of recognizing a single orbit.
    lines = accepted = 0
    for a, b in combinations(range(full + 1), 2):
        lines += 1
        good = b in orbits[a]
        if good:
            assert costs[a] == costs[b]
            accepted += 1
        assert (len({a, b} & orbits[a]) == 2) == good
    matching = 0
    for t in (0, 1):
        q = sum(((x & 3) == 3) << x for x in range(n)) if t else 0
        for slope, c in product(range(n), (0, 1)):
            table = q ^ sum((parity(x & slope) ^ c) << x for x in range(n))
            expected = (1 + ((slope >> 2) & 1)) if t else max(0, slope.bit_count() - 1)
            assert costs[table] == expected
            matching += 1
    assert (2 ** (m + 1) * factorial(m)) % (1 << (2 * m + 1 - m.bit_count())) == 0
    print(f"256 exact ordinary B2 minima, {lines} affine lines, {accepted} translate-equivalent lines,"
          f" {matching} matching-quadratic costs")
    checks = 0
    for clear, _ in subspaces(m).items():
        for slope in range(1, 1 << m):
            if not any(parity(x & slope) for x in clear):
                continue
            for pad in range(1 << m):
                samples = [(x ^ pad, parity(x & slope)) for x in clear]
                mask = sum(1 << x for x, _ in samples)
                values = sum(bit << x for x, bit in samples)
                unrestricted = min(size for t, size in costs.items() if t & mask == values)
                h, b = minimum_affine_decoder(samples, m)
                assert all(parity(h & x) ^ b == bit for x, bit in samples)
                assert unrestricted == h.bit_count() - 1
                checks += 1
    # The domain assumption matters: label AND(x1,x2) equals the parity of r payload bits there.
    for payload in range(2, 9):
        samples = [(x | u << 2, int(x == 3)) for x in range(4) for u in range(1 << payload)
                   if parity(u) == int(x == 3)]
        assert minimum_affine_decoder(samples, payload + 2) == (((1 << payload) - 1) << 2, 0)
    assert minimum_affine_decoder([(0, 0), (0, 1)], m) is None
    print(f"{checks} translated linear sharing instances compared against every ordinary circuit minimum;"
          " 7 nonlinear-support examples")


def check_matching_reduction():
    universe = list(product(range(2), repeat=3))
    histogram = Counter()
    for flag in range(1 << len(universe)):
        triples = [t for j, t in enumerate(universe) if flag >> j & 1]
        matching = any(all(x != y for x, y in zip(a, b)) for a, b in combinations(triples, 2))
        q = len(triples)
        t = 2
        samples = [(0, 0)]
        for axis, point in product(range(3), range(t)):
            row = sum((triple[axis] == point) << i for i, triple in enumerate(triples))
            samples.append((row | 1 << q, 1))
        for j in range(1, t + 1):
            samples.append(((1 << q) | (1 << (q + j)), 0))
        fallback = ((1 << (t + 1)) - 1) << q
        assert all(parity(row & fallback) == bit for row, bit in samples)
        w, c = minimum_affine_decoder(samples, q + t + 1)
        assert c == 0 and w.bit_count() == t + int(not matching)
        histogram[w.bit_count() - 1] += 1
    print(f"{sum(histogram.values())} three-dimensional matching instances, exact gate histogram {dict(sorted(histogram.items()))}")


def check_interpolation():
    # Three address bits. The last is an unused padding bit on real samples.
    # Addresses (x,t,z) with one-bit x,t,z. Coefficients include a hidden change
    # in z, so the test also covers inconsistent observations and missed equations.
    phi = [1 << (c & 1) | (((c >> 2) & 1) << 2) for c in range(8)]
    base = [(c >> 1) & 1 for c in range(8)]
    checked = 0
    for a in range(8):
        for rows in range(1 << 8):
            eq = [(phi[i], parity(a & phi[i])) for i in range(8) if rows >> i & 1]
            possible = [b for b in range(8) if all(parity(v & b) == y for v, y in eq)]
            first, rank = solve(eq, 3)
            assert first in possible and len(possible) == 1 << (3 - rank)
            for i in range(8):
                predicted = base[i] ^ parity(phi[i] & first)
                if rows >> i & 1:
                    assert predicted == (base[i] ^ parity(phi[i] & a))
            checked += 1
    assert solve([(4, 0), (4, 1)], 3) is None
    print(f"{checked} sample systems with exact affine solution counts")


if __name__ == "__main__":
    check_costs()
    check_hypergraphs()
    check_orbits()
    check_interpolation()
    check_matching_reduction()
