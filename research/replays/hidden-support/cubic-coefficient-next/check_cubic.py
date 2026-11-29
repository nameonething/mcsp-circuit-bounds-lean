"""Finite checks for the one-bit incidence coefficients and the radial rounding.

Run with Python 3.10 or later. No external packages are required.
"""

from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from math import acos, asin, cos, isqrt, pi, sin, sqrt


def add_edge(graph, a, b):
    graph[a].add(b)
    graph[b].add(a)


def distances(graph, start):
    distance = [-1] * len(graph)
    distance[start] = 0
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if distance[v] == -1:
                distance[v] = distance[u] + 1
                queue.append(v)
    return distance


def labelled_cubic(n):
    graph = [set() for _ in range(n)]

    def extend(v):
        if v == n:
            if -1 not in distances(graph, 0):
                yield [neighbors.copy() for neighbors in graph]
            return
        options = [u for u in range(v + 1, n) if len(graph[u]) < 3]
        for neighbors in combinations(options, 3 - len(graph[v])):
            for u in neighbors:
                add_edge(graph, u, v)
            yield from extend(v + 1)
            for u in neighbors:
                graph[u].remove(v)
                graph[v].remove(u)

    yield from extend(0)


def prism(length):
    graph = [set() for _ in range(2 * length)]
    for i in range(length):
        add_edge(graph, i, (i + 1) % length)
        add_edge(graph, length + i, length + (i + 1) % length)
        add_edge(graph, i, length + i)
    return graph


def splice_rungs(left_size, right_size):
    left, right = prism(left_size), prism(right_size)
    offset = len(left)
    graph = left + [{u + offset for u in neighbors} for neighbors in right]
    for a, b in ((0, left_size), (offset, offset + right_size)):
        graph[a].remove(b)
        graph[b].remove(a)
    add_edge(graph, 0, offset)
    add_edge(graph, left_size, offset + right_size)
    return graph


def exact_alpha(graph):
    n = len(graph)
    neighbors = [sum(1 << u for u in row) for row in graph]
    best = 0
    for mask in range(1 << n):
        if mask.bit_count() <= best:
            continue
        if all(not (mask & (1 << v) and mask & neighbors[v]) for v in range(n)):
            best = mask.bit_count()
    return best


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def normalize(a):
    norm = sqrt(dot(a, a))
    return [x / norm for x in a]


def angle(a, b):
    return acos(max(-1.0, min(1.0, dot(a, b))))


def kernel_checks(graph, radius, alpha=None):
    n = len(graph)
    phi = pi / (radius + 2)
    coefficient = 2 * sqrt(2) * cos(phi) / 3
    density = 0.5 - 3 * asin(sqrt(3 * (1 - coefficient) / 8)) / (2 * pi)
    weights = [2 ** (-t / 2) * sin((t + 1) * phi) for t in range(radius + 1)]
    matrix = [distances(graph, v) for v in range(n)]
    positive = [
        normalize([weights[d] if d <= radius else 0.0 for d in row])
        for row in matrix
    ]
    signed = [
        [x * (-1 if d % 2 else 1) for x, d in zip(vector, row)]
        for vector, row in zip(positive, matrix)
    ]
    edges_checked = good_count = 0
    expected = 0.0
    odd_girth = float("inf")
    for v, neighbors in enumerate(graph):
        good = True
        for w in neighbors:
            dv, dw = matrix[v], matrix[w]
            if w > v:
                edges_checked += 1
                assert dot(positive[v], positive[w]) + 1e-12 >= coefficient
                previous = 2
                for t in range(1, radius + 1):
                    shell = sum(x != y and min(x, y) == t for x, y in zip(dv, dw))
                    assert shell <= 2 * previous
                    previous = shell
            equal = [x for x, y in zip(dv, dw) if x == y]
            if equal:
                odd_girth = min(odd_girth, 2 * min(equal) + 1)
                if min(equal) <= radius:
                    good = False
        differences = [
            normalize([x - y for x, y in zip(signed[v], signed[w])])
            for w in neighbors
        ]
        probability = 0.5 - sum(angle(a, b) for a, b in combinations(differences, 2)) / (4 * pi)
        assert -1e-12 <= probability <= 0.5 + 1e-12
        if good:
            good_count += 1
            assert probability + 1e-12 >= density
        expected += probability
    if odd_girth > 2 * radius + 1:
        assert good_count == n
    if alpha is not None:
        assert expected <= alpha + 1e-10
    return edges_checked, good_count, expected, odd_girth


def check_conditional_writer(graph):
    """Exact integer toy distribution with center weight 2, neighbor weight -1."""
    n = len(graph)
    scores = {}
    for bits in product((-1, 1), repeat=n):
        values = [2 * bits[v] - sum(bits[w] for w in row) for v, row in enumerate(graph)]
        chosen = {v for v, row in enumerate(graph) if all(values[v] > values[w] for w in row)}
        assert all(not (graph[v] & chosen) for v in chosen)
        scores[bits] = len(chosen)
    expected_sum = sum(scores.values())
    prefix = ()
    for _ in range(n):
        totals = {
            b: sum(value for key, value in scores.items() if key[:len(prefix) + 1] == prefix + (b,))
            for b in (-1, 1)
        }
        prefix += (max((-1, 1), key=totals.get),)
    assert scores[prefix] * 2**n >= expected_sum
    return len(scores)


def rounded_sqrt_upper(q, denominator=10**12):
    a = (q.numerator * denominator**2) // q.denominator
    upper = F(isqrt(a) + 1, denominator)
    assert upper**2 >= q
    return upper


def certified_density(radius):
    # Rational lower cosine, then rational upper sine-inverse via its Taylor series.
    sqrt_two_lower = F(1414213562373, 10**12)
    assert sqrt_two_lower**2 < 2
    phi_upper = F(355, 113 * (radius + 2))
    cos_lower = 1 - phi_upper**2 / 2 + phi_upper**4 / 24 - phi_upper**6 / 720
    c = F(2, 3) * sqrt_two_lower * cos_lower
    z = rounded_sqrt_upper(F(3, 8) * (1 - c))
    asin_upper = z + z**3 / (6 * (1 - z**2))
    return F(1, 2) - 3 * asin_upper / (2 * F(333, 106))


def allowance(r, q, independent_density=None):
    # Evaluate the lower envelope of all affine deficit bounds at its breakpoints.
    lines = [(1 - r, F(0)), (1 - 3 * q / 2, F(1, 4))]
    if independent_density is not None:
        lines.append((F(1), -independent_density))
    candidates = {F(0), F(1, 2)}
    for (a, b), (c, d) in combinations(lines, 2):
        if a != c and 0 <= (d - b) / (a - c) <= F(1, 2):
            candidates.add((d - b) / (a - c))
    return max(min(a * x + b for a, b in lines) for x in candidates) / 4


def main():
    n_graphs = n_profiles = n_edges = n_good = n_labels = 0
    for n in (4, 6):
        count = 0
        for graph in labelled_cubic(n):
            count += 1
            alpha = exact_alpha(graph)
            n_labels += check_conditional_writer(graph)
            for radius in (1, 2, 3, 8):
                edges, good, _, _ = kernel_checks(graph, radius, alpha)
                n_edges += edges
                n_good += good
                n_profiles += 1
        assert count == {4: 1, 6: 70}[n]
        n_graphs += count
    print(f"All {n_graphs} labelled connected cubic graphs on four or six vertices:")
    print(f"  {n_profiles} graph/radius pairs, {n_edges} edge cosines, {n_good} clean-vertex bounds")
    print(f"  {n_labels} exact finite-label assignments, {n_graphs} conditional writers")
    for label, graph, radius, alpha, girth in (
        ("square prism", prism(4), 3, 4, float("inf")),
        ("odd prism", prism(19), 8, 18, 19),
        ("spliced odd prisms", splice_rungs(19, 21), 8, None, 19),
    ):
        _, good, score, measured_girth = kernel_checks(graph, radius, alpha)
        assert measured_girth == girth and good == len(graph)
        print(f"{label}: n={len(graph)}, odd girth={girth}, R={radius}, expected density={score/len(graph):.8f}")

    r, q = F(6, 7) - F(1, 10**6), F(932599, 10**6)
    general = allowance(r, q)
    assert general == F(1000007, 60676744) < F(1429, 86664)
    print(f"All cores, named allowance {general} = {float(general):.12f}")
    for radius, declared in ((8, F(4053, 10000)), (20, F(424, 1000)), (100, F(4295, 10000))):
        lower = certified_density(radius)
        assert lower > declared
        result = allowance(r, q, declared)
        assert result == ((declared + F(1, 4)) / (3 * q / 2) - declared) / 4
        print(f"R={radius}: rational lower density {float(lower):.10f} > {declared}; allowance {result} = {float(result):.12f}")
    limit = 0.5 - 3 * acos((1 + 2 * sqrt(2)) / 4) / (4 * pi)
    print(f"limiting large-odd-girth local-max density {limit:.12f}")


if __name__ == "__main__":
    main()
