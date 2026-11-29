"""Finite checks for the odd prism family, using only the standard library."""

from itertools import combinations
from math import isqrt


def edge(u, v):
    return (u, v) if u < v else (v, u)


def positive_pattern():
    edges = {(0, 1)}
    for port, start in ((0, 2), (1, 7)):
        a, b, c, d, bridge = range(start, start + 5)
        edges.update(combinations((a, b, c, d), 2))
        edges.remove((a, b))
        edges.update((edge(a, bridge), edge(b, bridge), edge(port, bridge)))
    return edges


PATTERN = positive_pattern()


def independence(n, edges, forbidden=()):
    neighbors = [0] * n
    for u, v in edges:
        neighbors[u] |= 1 << v
        neighbors[v] |= 1 << u
    allowed = (1 << n) - 1
    for v in forbidden:
        allowed &= ~(1 << v)

    def maximum(mask):
        if not mask:
            return 0
        bit = mask & -mask
        v = bit.bit_length() - 1
        return max(maximum(mask ^ bit), 1 + maximum((mask ^ bit) & ~neighbors[v]))

    return maximum(allowed)


def core(t, b):
    edges = set()
    for i in range(t):
        first = 2 * i
        if i or not b:
            edges.add(edge(first, first + 1))
        for side in (0, 1):
            edges.add(edge(first + side, 2 * ((i + 1) % t) + side))
    tail = 0
    for i in range(b):
        start = 2 * t + 12 * i
        edges.add(edge(tail, start))
        edges.update((start + a, start + c) for a, c in PATTERN)
        tail = start + 1
    if b:
        edges.add(edge(tail, 1))
    return edges


def rail_edges(t, seam):
    i, j = 2 * seam, 2 * ((seam + 1) % t)
    return ((i, j), (i + 1, j + 1))


def switch(edges, t, seam):
    (u, v), (x, y) = rail_edges(t, seam)
    switched = edges - {edge(u, v), edge(x, y)}
    return switched | {edge(u, y), edge(x, v)}


def designated_order(t, b):
    order = []

    def add_edge(u, v):
        order.extend(((u, v), (v, u)))

    for i in range(t):
        u, v = 2 * i, 2 * i + 1
        order.extend((u, v))
        add_edge(u, 2 * t if b and i == 0 else v)
        for a, c in rail_edges(t, i):
            add_edge(a, c)
    for i in range(b):
        start = 2 * t + 12 * i
        order.extend(range(start, start + 12))
        for a, c in sorted(PATTERN):
            add_edge(start + a, start + c)
        add_edge(start + 1, start + 12 if i + 1 < b else 1)
    assert len(order) == len(set(order)) == 8 * t + 48 * b
    return {name: i for i, name in enumerate(order)}


def subdivision_rows(edges, labels, aliases=None):
    aliases = aliases or {}
    rows = [[] for _ in labels]
    for u, v in edges:
        x = labels[aliases.get((u, v), (u, v))]
        y = labels[aliases.get((v, u), (v, u))]
        for a, c in ((labels[u], x), (x, y), (y, labels[v])):
            rows[a].append(c)
            rows[c].append(a)
    return [tuple(sorted(row)) for row in rows]


def switched_rows(edges, labels, t, seam):
    (u, v), (x, y) = rail_edges(t, seam)
    aliases = {(u, y): (u, v), (y, u): (y, x), (x, v): (x, y), (v, x): (v, u)}
    return subdivision_rows(switch(edges, t, seam), labels, aliases)


def check_affine_run(rows, start, width, count):
    comparisons = 0
    for i in range(2, count - 3):
        for slot in range(width):
            a = rows[start + width * i + slot]
            b = rows[start + width * (i + 1) + slot]
            assert len(a) == len(b) and tuple(v + width for v in a) == b
            comparisons += 1
    return comparisons


def relabel(rows, permutation):
    changed = [None] * len(rows)
    for u, neighbors in enumerate(rows):
        changed[permutation[u]] = tuple(sorted(permutation[v] for v in neighbors))
    return tuple(changed)


def main():
    signatures = [independence(12, PATTERN, f) for f in ((), (0,), (1,), (0, 1))]
    assert signatures == [5, 5, 5, 4] and len(PATTERN) == 17
    small_seams = 0
    for t in (3, 5, 7, 9):
        straight = core(t, 0)
        assert independence(2 * t, straight) == t - 1
        for i in range(t):
            assert independence(2 * t, switch(straight, t, i)) == t
            small_seams += 1
    print(f"Positive signature {signatures}; exact independence on {small_seams} switched odd prisms.")

    for b in (51, 57, 64):
        t = (b * b - 48 * b + 7) // 8
        if t % 2 == 0:
            t += 1
        n = 8 * t + 48 * b
        assert b * b <= n < b * b + 16 and isqrt(n) == b
        edges, labels = core(t, b), designated_order(t, b)
        rows = subdivision_rows(edges, labels)
        assert sum(len(row) == 3 for row in rows) == 2 * t + 12 * b
        assert all(len(row) in (2, 3) for row in rows)
        comps = check_affine_run(rows, 0, 8, t) + check_affine_run(rows, 8 * t, 48, b)
        seen = set()
        for seam in range(t):
            new = switched_rows(edges, labels, t, seam)
            changed = {u for u, row in enumerate(rows) if row != new[u]}
            expected = {labels[pair] for a, c in rail_edges(t, seam) for pair in ((a, c), (c, a))}
            assert changed == expected and len(expected) == 4 and seen.isdisjoint(changed)
            seen.update(changed)
        print(f"b={b} t={t} N={n}: {t} disjoint four-row seams, {comps} affine row shifts.")

    t = 7
    edges, labels = core(t, 0), designated_order(t, 0)
    check_count = 0
    for seam in range(t):
        rows = switched_rows(edges, labels, t, seam)
        canonical = tuple(rows)
        seen = set()
        for mask in range(1 << (t - 1)):
            perm = list(range(len(rows)))
            touched = set()
            for i in range(1, t):
                if mask & (1 << (i - 1)):
                    u, v = 2 * i, 2 * i + 1
                    a, c = labels[u, v], labels[v, u]
                    perm[a], perm[c] = c, a
                    touched.update((labels[u], labels[v], a, c))
            new = relabel(rows, perm)
            assert {v for v in range(len(rows)) if new[v] != canonical[v]} == touched
            assert new not in seen
            seen.add(new)
            check_count += 1
    print(f"All {check_count} seam/subset cases gave their exact rung footprints and distinct tables within each seam.")


if __name__ == "__main__":
    main()
