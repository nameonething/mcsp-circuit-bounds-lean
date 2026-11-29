"""Finite checks for sparse contraction and exact residual independent-set recovery."""

from fractions import Fraction
from itertools import product


def add(x, y, p):
    return tuple((a + b) % p for a, b in zip(x, y))


def mul(x, k, p):
    return tuple(k * v % p for v in x)


def extend(space, x, p):
    return frozenset(add(a, mul(x, k, p), p) for a in space for k in range(p))


def span(columns, dim, p):
    out = frozenset({(0,) * dim})
    for x in columns:
        if x not in out:
            out = extend(out, x, p)
    return out


def signed(columns, dim, p):
    out = {(0,) * dim}
    for x in columns:
        out = {add(a, mul(x, s, p), p) for a in out for s in (-1, 0, 1)}
    return out


def quotient(x, c, p):
    i = next(i for i, v in enumerate(c) if v)
    k = -x[i] * pow(c[i], -1, p)
    return tuple((a + k * b) % p for j, (a, b) in enumerate(zip(x, c)) if j != i)


def sparse_controls(p):
    dim = 3
    all_vectors = list(product(range(p), repeat=dim))
    sparse = [x for x in all_vectors if sum(v != 0 for v in x) <= 2]
    count = 0
    for c in sparse[1:]:
        zero = (0,) * (dim - 1)
        assert {x for x in all_vectors if quotient(x, c, p) == zero} == span([c], dim, p)
        assert len({quotient(x, c, p) for x in all_vectors}) == p ** (dim - 1)
        for x in sparse:
            image = quotient(x, c, p)
            assert sum(a != 0 for a in image) <= 2
            for k in range(p):
                assert quotient(add(x, mul(c, k, p), p), c, p) == image
            count += 1
    return count


def lifted_control(p):
    u, v = (1, 1, 0), (0, 1, 1)
    shifted = add(v, mul(u, -1, p), p)
    assert sum(bool(x) for x in shifted) == 2
    copies = (p - 1) // 2
    first = [u] * copies
    second = [v if j % 2 == 0 else shifted for j in range(copies)]
    sub1 = signed(first, 3, p)
    sub2 = signed(first + second, 3, p)
    assert sub1 == span([u], 3, p)
    projected = [quotient(x, u, p) for x in second]
    assert signed(projected, 2, p) == span(projected, 2, p)
    assert sub2 == span([u, v], 3, p)
    assert sub2 == {x for x in product(range(p), repeat=3) if quotient(x, u, p) in signed(projected, 2, p)}
    # A single third direction yields only three signed coefficients when p>=5.
    w = (0, 0, 1)
    full_signed = signed(first + second + [w], 3, p)
    assert len(full_signed) == 3 * p * p
    assert len(full_signed) < len(span([u, v, w], 3, p))


def small_bag_branches(labels, p, density):
    """Full, exact frequency representatives on the tiny bags used by this replay."""
    dim = len(labels[0])
    zero = (0,) * dim
    bags = {}
    remaining = list(labels)
    while remaining:
        space, basis, unused = frozenset({zero}), [], []
        for x in remaining:
            if x in space:
                unused.append(x)
            else:
                basis.append(x)
                space = extend(space, x, p)
        d = len(basis)
        old, points = bags.setdefault(d, (space, []))
        assert d > 0 and old == space
        points.extend(basis)
        remaining = unused
    branches = {}
    for d, (_, values) in bags.items():
        generated = {frozenset({zero}): ()}
        for v in set(values):
            for sub, chosen in list(generated.items()):
                if v not in sub:
                    generated.setdefault(extend(sub, v, p), (*chosen, v))
        for sub, witness in generated.items():
            if len(witness) >= density * d / 2:
                branches[sub] = witness
    return list(branches.values())


def greedy(nodes, neighbors):
    chosen = set()
    for i in sorted(nodes):
        if not chosen & neighbors[i]:
            chosen.add(i)
    return chosen


def solve_small(nodes, neighbors):
    if not nodes:
        return set()
    pivot = min(nodes)
    selected = {pivot} | solve_small(nodes - {pivot} - neighbors[pivot], neighbors)
    excluded = solve_small(nodes - {pivot}, neighbors)
    return max((selected, excluded), key=len)


def residual_search(labels, edges, p, b):
    neighbors = [set() for _ in labels]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    degree = max(map(len, neighbors))
    density = Fraction(1, 2 * (degree + 1))
    calls, cutoffs = 0, 0

    def search(nodes, addresses, chosen):
        nonlocal calls, cutoffs
        calls += 1
        zeros = {i for i in nodes if not any(addresses[i])}
        if any(neighbors[i] & zeros for i in zeros):
            return set()
        chosen = chosen | zeros
        nodes = nodes - zeros - set().union(*(neighbors[i] for i in zeros))
        if len(nodes) <= 2 * b * (degree + 1):
            cutoffs += 1
            return chosen | solve_small(nodes, neighbors)
        best = chosen | greedy(nodes, neighbors)
        for basis in small_bag_branches([addresses[i] for i in nodes], p, density):
            projected = addresses.copy()
            todo = list(basis)
            while todo:
                c, *tail = todo
                projected = {i: quotient(projected[i], c, p) for i in nodes}
                todo = [quotient(x, c, p) for x in tail]
            found = search(nodes, projected, chosen)
            if len(found) > len(best):
                best = found
        return best

    all_nodes = set(range(len(labels)))
    best = search(all_nodes, dict(enumerate(labels)), set())
    assert all(not ({i, j} <= best) for i, j in edges)
    return len(best), len(greedy(all_nodes, neighbors)), calls, cutoffs


def main():
    results = {p: sparse_controls(p) for p in (5, 7)}
    for p in results:
        lifted_control(p)
    print(f"All sparse lines and sparse vectors in dimension three, line/vector pairs: {results}; "
          "checked every shift, kernel, quotient size and two-step signed lift.")
    p = 5
    # Eight disjoint 3-leaf stars. All leaves are ignored. The last leaf has a
    # label outside the planted line, while a unique center has twice that label.
    centers = 8
    labels = [(0, 2, 0)] + [(0, 0, 1)] * (centers - 1)
    labels += [(1, 0, 0)] * (3 * centers - 1) + [(0, 1, 0)]
    edges = [(i, centers + 3 * i + k) for i in range(centers) for k in range(3)]
    for z, w, t in product(range(2), range(2), range(p)):
        decoder = ((z + 2 * w) % p in (2, 3)) or t != 0
        assert decoder == bool(w or t)
    for i, j in edges:
        addr = add(labels[i], labels[j], p)
        assert addr[1] in (2, 3) or addr[2] != 0
    best, baseline, calls, cutoffs = residual_search(labels, edges, p, b=1)
    assert best == 3 * centers and baseline == centers and calls > 1 and cutoffs > 0
    print(f"Actual subgroup/residual search: independent set {best}/32, greedy {baseline}, "
          f"{calls} nodes, {cutoffs} exact residuals, one exceptional ignored label.")


if __name__ == '__main__':
    main()
