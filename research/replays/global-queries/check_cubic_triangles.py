"""Finite combinatorial checks for cubic-triangles.md. Python 3.10+, stdlib."""

from fractions import Fraction as F
from itertools import combinations, product


def pair(u, v):
    return (min(u, v), max(u, v))


def neighbors(n, edges):
    result = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v
        result[u].add(v)
        result[v].add(u)
    assert all(len(row) == 3 for row in result)
    return result


def triangle_data(n, edges):
    adj = neighbors(n, edges)
    triangles = {tuple(sorted((u, v, w))) for u, v in edges for w in adj[u] & adj[v]}
    diamonds = []
    for u, v in sorted(edges):
        tips = sorted(adj[u] & adj[v])
        if len(tips) == 2:
            s, t = tips
            assert s not in adj[t]
            x, = adj[s] - {u, v}
            y, = adj[t] - {u, v}
            diamonds.append((u, v, s, t, x, y))
    distinct = [set(d[:4]) for d in diamonds]
    assert sum(map(len, distinct)) == len(set().union(*distinct))
    return triangles, diamonds


def attainable(mask, edges):
    return sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges)


def exact(n, edges):
    return max(attainable(mask, edges) for mask in range(1 << (n - 1)))


def local_improve(n, edges, mask, triangle_vertices):
    adj = neighbors(n, edges)
    initial_score = attainable(mask, edges)
    potential = {2: (6, 5), 3: (17, 16)}

    def state():
        bad = [{v for v in adj[u] if ((mask >> u) ^ (mask >> v)) & 1 == 0} for u in range(n)]
        score = sum(potential[len(row)][u in triangle_vertices]
                    for u, row in enumerate(bad) if len(row) >= 2)
        return bad, score

    initial_potential = state()[1]
    while True:
        bad, current_potential = state()
        threes = {u for u, row in enumerate(bad) if len(row) == 3}
        twos = {u for u, row in enumerate(bad) if len(row) == 2}
        if threes:
            u = min(threes, key=lambda v: (len(bad[v] & threes), v))
            flips = {u}
        elif twos:
            component = {min(twos)}
            todo = list(component)
            while todo:
                u = todo.pop()
                new = (bad[u] & twos) - component
                component |= new
                todo.extend(new)
            ends = [u for u in component if len(bad[u] & component) <= 1]
            u = min(ends or component)
            visit = []
            while u is not None:
                visit.append(u)
                u = min((bad[u] & component) - set(visit), default=None)
            assert len(visit) == len(component)
            if not ends and len(visit) % 2:
                visit.pop()
            flips = set(visit[::2])
        else:
            break
        before = attainable(mask, edges)
        for v in flips:
            mask ^= 1 << v
        gain = attainable(mask, edges) - before
        assert gain > 0
        allowed = 5 if before == 0 else 0
        assert 15 * gain + allowed >= current_potential - state()[1]
    assert 15 * (attainable(mask, edges) - initial_score) + 5 >= initial_potential
    return attainable(mask, edges)


def expand_triangle(n, edges, at):
    external = sorted(v for e in edges if at in e for v in e if v != at)
    result = {e for e in edges if at not in e}
    trio = (at, n, n + 1)
    result.update(pair(u, v) for u, v in zip(trio, external))
    result.update(combinations(trio, 2))
    return n + 2, result


def insert_diamond(n, edges, edge):
    x, y = edge
    u, v, s, t = range(n, n + 4)
    result = edges - {edge}
    result.update(pair(a, b) for a, b in [(u, v), (u, s), (v, s), (u, t), (v, t),
                                          (x, s), (y, t)])
    return n + 4, result


def joined_bells():
    edges = {(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 4), (3, 4)}
    return 10, edges | {(u + 5, v + 5) for u, v in edges} | {(4, 9)}


def diamond_score():
    table = {}
    for x, y in product(range(2), repeat=2):
        table[x, y] = max(attainable(sum(b << i for i, b in enumerate((*z, x, y))),
                                     [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 4), (3, 5)])
                          for z in product(range(2), repeat=4))
    assert list(table.values()) == [6, 5, 5, 6]


def reduced_checks(n, edges, diamonds):
    selected = []
    occupied = set()
    adj = neighbors(n, edges)
    for d in diamonds:
        inside = set(d[:4])
        if not occupied & inside:
            selected.append(d)
            occupied |= inside | set().union(*(adj[v] for v in inside))
    assert 3 * len(selected) >= len(diamonds)
    removed = set().union(*(set(d[:4]) for d in selected))
    remaining = [i for i in range(n) if i not in removed]
    relabel = {v: i for i, v in enumerate(remaining)}
    residual = [(relabel[u], relabel[v], 1) for u, v in edges if u not in removed and v not in removed]
    residual.extend((relabel[d[4]], relabel[d[5]], 0) for d in selected)
    optimum = [-1] * (1 << len(remaining))
    for mask in range(1 << n):
        fixed = sum((mask >> u & 1) << i for i, u in enumerate(remaining))
        optimum[fixed] = max(optimum[fixed], attainable(mask, edges))
    for mask, score in enumerate(optimum):
        residual_score = sum((((mask >> u) ^ (mask >> v)) & 1) == sign
                             for u, v, sign in residual)
        assert score == residual_score + 5 * len(selected)
    return len(optimum)


def switched_graph(n, edges, diamonds, copies):
    expanded = {(u + n * k, v + n * k) for k in range(copies) for u, v in edges}
    middle = [(d[0] + n * k, d[1] + n * k) for k in range(copies) for d in diamonds]
    assert len(middle) >= 2
    added = {pair(u, middle[(i + 1) % len(middle)][1]) for i, (u, _) in enumerate(middle)}
    assert len(added) == len(middle) and not (added & expanded)
    result = (expanded - set(middle)) | added
    triangles, diamonds_after = triangle_data(n * copies, result)
    assert not diamonds_after
    return result, triangles


def two_copy_optimum(n, edges, d):
    """Condition on the four splice terminals and exhaust each copy separately."""
    u, v = d[:2]
    internal = edges - {(u, v)}
    table = {}
    for mask in range(1 << n):
        colors = (mask >> u & 1, mask >> v & 1)
        table[colors] = max(table.get(colors, 0), attainable(mask, internal))
    return max(z1 + z2 + (u1 != v2) + (u2 != v1)
               for (u1, v1), z1 in table.items() for (u2, v2), z2 in table.items())


def numerical():
    q = F(932599, 10**6)
    r = F(6, 7) - F(1, 10**6)
    h = F(2, 3) * (F(119, 125) - F(9326, 10000))
    a = 5 * (1 - q) / 3
    gamma = a * h / (a + 4 * h + 1 + q)
    c = (1 - r) / (16 * (F(3, 2) * q - r))
    assert (h, gamma, c) == (F(97, 7500), F(2179299, 3145001000), F(1000007, 60676744))
    for t in (F(0), F(1, 5), F(1)):
        for eta in (h, gamma):
            x = (F(1, 4) - eta * t / 2) / (F(3, 2) * q - r)
            assert 0 <= x <= F(1, 2)
            assert (x - r * x) / 4 == c * (1 - 2 * eta * t)
            assert r * x == F(3, 2) * q * x - F(1, 4) + eta * t / 2
    return h, gamma, c


def main():
    diamond_score()
    h, gamma, c = numerical()
    bipartite = 6, {(u, v) for u in range(3) for v in range(3, 6)}
    triangle = expand_triangle(*bipartite, 0)
    prism_edges = {(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)}
    prism = 6, prism_edges
    pure = (0, 0, 0)
    for n, edges in (bipartite, triangle, prism):
        triangles, ds = triangle_data(n, edges)
        assert not ds
        tv = set().union(*map(set, triangles))
        for mask in range(1 << n):
            local_improve(n, edges, mask, tv)
        pure = pure[0] + 1, pure[1] + (1 << n), pure[2] + len(tv)
    one = insert_diamond(*triangle, min(triangle[1]))
    adjacent_edge = next(e for e in sorted(one[1]) if (e[0] < triangle[0]) != (e[1] < triangle[0]))
    two_adjacent = insert_diamond(*one, adjacent_edge)
    separate_edge = next(e for e in sorted(one[1]) if max(e) < triangle[0])
    two_separate = insert_diamond(*one, separate_edge)
    cases = [one, two_adjacent, two_separate, joined_bells()]
    reduced_states = 0
    switches = 0
    for n, edges in cases:
        triangles, diamonds = triangle_data(n, edges)
        dv = set().union(*(set(d[:4]) for d in diamonds))
        isolated = {triple for triple in triangles if not set(triple) & dv}
        reduced_states += reduced_checks(n, edges, diamonds)
        copies = 2 if len(diamonds) == 1 else 1
        switched, after_triangles = switched_graph(n, edges, diamonds, copies)
        assert after_triangles == {tuple(v + n * j for v in tri)
                                   for j in range(copies) for tri in isolated}
        before = copies * exact(n, edges)
        after = (two_copy_optimum(n, edges, diamonds[0]) if copies == 2
                 else exact(n, switched))
        assert abs(before - after) <= copies * len(diamonds)
        switches += 1
        print(f"Switch: n={n}, diamonds={len(diamonds)}, isolated triangles={len(isolated)}, "
              f"copies={copies}, optimum before/after={before}/{after}.")
    print(f"Local potential: {pure[1]} complete starting cuts on {pure[0]} cubic graphs. "
          f"Signed replacements: {reduced_states} conditional optima on {len(cases)} graphs. "
          f"Switched optimum checks: {switches}.")
    print(f"h={h}, gamma={gamma}, c(0)={c}; gamma={float(gamma):.12f}.")


if __name__ == "__main__":
    main()
