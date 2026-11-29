"""Deterministic exact cover recovery from XOR labels at arbitrary support deficit."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil
from random import Random


def reduce_vector(value, basis):
    for pivot in basis:
        if value & (1 << (pivot.bit_length() - 1)):
            value ^= pivot
    return value


def adjoin(basis, value):
    value = reduce_vector(value, basis)
    if not value:
        return basis
    pivot_bit = 1 << (value.bit_length() - 1)
    rows = [row ^ value if row & pivot_bit else row for row in basis]
    rows.append(value)
    return tuple(sorted(rows, reverse=True))


def subset_spans(values):
    spaces = {()}
    for value in sorted(set(values)):
        spaces.update(adjoin(space, value) for space in tuple(spaces))
    return spaces


def coordinate_map(basis):
    coordinates = {0: 0}
    for i, row in enumerate(basis):
        coordinates.update({x ^ row: a | (1 << i) for x, a in tuple(coordinates.items())})
    return coordinates


def basis_pools(values):
    pools = defaultdict(list)
    basis_for_size = {}
    remaining = list(values)
    while remaining:
        basis = ()
        picked = []
        next_round = []
        for value in remaining:
            assert value
            expanded = adjoin(basis, value)
            if basis == expanded:
                next_round.append(value)
            else:
                picked.append(value)
                basis = expanded
        size = len(basis)
        assert size not in basis_for_size or basis_for_size[size] == basis
        basis_for_size[size] = basis
        pools[size].extend(picked)
        remaining = next_round
    return [(basis_for_size[d], pools[d]) for d in sorted(pools)]


def tail_counts(length, negative, size, delta):
    """Integer counts of bad continuations at each (prefix length, negative count)."""
    numerator, denominator = delta.numerator, delta.denominator
    table = [None] * (length + 1)
    table[length] = [int(2 * abs(k * size - negative * length) * denominator >
                         numerator * length * size) for k in range(length + 1)]
    for i in range(length - 1, -1, -1):
        after = table[i + 1]
        table[i] = [(size - negative) * after[k] + negative * after[k + 1]
                    for k in range(i + 1)]
    return table


def parity_sample(basis, values, delta):
    dimension = len(basis)
    length = ceil(2 * (dimension + 2) / delta**2)
    if len(values) <= length:
        return list(values)
    size = len(values)
    coordinates = coordinate_map(basis)
    support = sorted(set(values))
    weights = Counter(values)
    projections = [[(coordinates[x] & a).bit_count() % 2 for a in range(1, 1 << dimension)]
                   for x in support]
    frequencies = [sum(weights[x] * projections[i][j] for i, x in enumerate(support))
                   for j in range((1 << dimension) - 1)]
    tails = {n: tail_counts(length, n, size, delta) for n in set(frequencies)}
    assert sum(tails[n][0][0] for n in frequencies) < size**length
    counts = [0] * len(frequencies)
    answer = []
    for pos in range(length):
        best = min(range(len(support)),
                   key=lambda i: sum(tails[n][pos+1][k+bit]
                                     for n, k, bit in zip(frequencies, counts, projections[i])))
        answer.append(support[best])
        counts = [k + bit for k, bit in zip(counts, projections[best])]
    assert all(tails[n][length][k] == 0 for n, k in zip(frequencies, counts))
    return answer


def hitting_spaces(values, fraction):
    result = set()
    for basis, pool in basis_pools(values):
        sample = parity_sample(basis, pool, fraction / 4)
        result.update(w for w in subset_spans(sample)
                      if len(w) >= fraction * len(basis) / 2)
    return result


def recover_independent(labels, edges):
    """Return a largest candidate seen; H and the target cardinality are never passed."""
    n = len(labels)
    adjacency = [set() for _ in labels]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    fraction = Fraction(1, max(map(len, adjacency), default=0) + 1)
    pending = [()]
    seen = set()
    best = set()
    sizes = []
    while pending:
        space = pending.pop()
        if space in seen:
            continue
        seen.add(space)
        quotients = [reduce_vector(x, space) for x in labels]
        chosen = {v for v in range(n) if quotients[v] == 0}
        if any(adjacency[v] & chosen for v in chosen):
            continue
        excluded = set(chosen)
        for v in chosen:
            excluded.update(adjacency[v])
        residual = [v for v in range(n) if v not in excluded]
        candidate = set(chosen)
        for v in residual:
            if not adjacency[v] & candidate:
                candidate.add(v)
        sizes.append(len(candidate))
        if len(candidate) > len(best):
            best = candidate
        for addition in hitting_spaces([quotients[v] for v in residual], fraction):
            new_space = space
            for x in addition:
                new_space = adjoin(new_space, x)
            pending.append(new_space)
    return best, sizes


def finite_checks():
    ambient = subset_spans([1, 2, 3, 4, 5, 6, 7])
    tested = 0
    for values in combinations_with_replacement(range(1, 8), 5):
        candidates = hitting_spaces(values, Fraction(2, 5))
        for h in ambient:
            if sum(reduce_vector(v, h) == 0 for v in values) < 2:
                continue
            assert any(all(reduce_vector(v, h) == 0 for v in w) for w in candidates)
            tested += 1
    random = Random(49174)
    for case in range(12):
        values = [random.randrange(1, 8) for _ in range(150 + case)]
        basis = (4, 2, 1)
        delta = Fraction(1, 2)
        selected = parity_sample(basis, values, delta)
        assert len(selected) < len(values)
        for character in range(8):
            def frequency(items):
                return Fraction(sum((x & character).bit_count() % 2 for x in items), len(items))
            assert 2 * abs(frequency(values) - frequency(selected)) <= delta
    graphs = 0
    nonmaximum = 0
    greedy_misses = 0
    for case in range(120):
        n = random.randrange(6, 11)
        labels = [random.randrange(1, 8) for _ in range(n)]
        edges = {(u, v) for u in range(n) for v in range(u+1,n) if random.random() < 0.24}
        best, sizes = recover_independent(labels, edges)
        assert not any(u in best and v in best for u, v in edges)
        masks = [i for i in range(1 << n)
                 if not any(i >> u & i >> v & 1 for u, v in edges)]
        optimum = max(mask.bit_count() for mask in masks)
        for h in ambient:
            j = sum(1 << v for v, x in enumerate(labels) if not reduce_vector(x, h))
            if j in masks:
                assert len(best) >= j.bit_count()
                nonmaximum += j.bit_count() < optimum
                greedy_misses += j.bit_count() > sizes[0]
        graphs += 1
    assert greedy_misses
    print(f"Heavy-subspace tests on 5-label multisets: {tested}. Exact binomial "
          f"conditional-expectation samples: 12. Graphs: {graphs}.")
    print(f"Nonmaximum hidden independent-set comparisons: {nonmaximum}. "
          f"Targets strictly larger than the root greedy set: {greedy_misses}.")


if __name__ == "__main__":
    finite_checks()
