"""Check the cubic two-copy construction and projective independent-set bounds."""

from collections import deque
from functools import lru_cache
from itertools import product
from math import inf

from check_cubic import add_edge, distances, exact_alpha, labelled_cubic, prism


def cubic_lift(core, s):
    n = len(core)
    base = [set() for _ in core]
    paths = []
    for u in range(n):
        for v in sorted(w for w in core[u] if w > u):
            path = [u] + list(range(len(base), len(base) + 2 * s)) + [v]
            base.extend(set() for _ in range(2 * s))
            for a, b in zip(path, path[1:]):
                add_edge(base, a, b)
            paths.append(path)
    half = len(base)
    lifted = [adj.copy() for adj in base] + [{v + half for v in adj} for adj in base]
    for path in paths:
        for a, b in zip(path[1:-1:2], path[2:-1:2]):
            add_edge(lifted, a, b + half)
            add_edge(lifted, a + half, b)
    return base, lifted, paths


def odd_girth(graph):
    best = inf
    for start in range(len(graph)):
        queue = deque([(start, 0)])
        seen = {(start, 0)}
        while queue:
            vertex, depth = queue.popleft()
            if depth + 1 >= best:
                continue
            for nxt in graph[vertex]:
                state = (nxt, (depth + 1) % 2)
                if nxt == start and state[1]:
                    best = depth + 1
                if state not in seen:
                    seen.add(state)
                    queue.append((nxt, depth + 1))
    return best


def exact_lift_alpha(graph, paths, core_size, layers):
    """Eliminate each internal path at fixed selections of the core vertices."""
    half = len(graph) // layers
    states = range(1 << layers)
    tables = {}
    for path in paths:
        def compatible(index, a, b):
            u, v = path[index:index + 2]
            return all(v + j * half not in graph[u + i * half]
                       for i in range(layers) if a & (1 << i)
                       for j in range(layers) if b & (1 << j))

        table = {}
        for start in states:
            scores = {start: 0}
            for i in range(len(path) - 1):
                updated = {}
                for b in states:
                    choices = [score for a, score in scores.items() if compatible(i, a, b)]
                    if choices:
                        private = b.bit_count() if i < len(path) - 2 else 0
                        updated[b] = max(choices) + private
                scores = updated
            for end, score in scores.items():
                table[(start, end)] = score
        tables[(path[0], path[-1])] = table
    return max(sum(v.bit_count() for v in old) +
               sum(table[old[u], old[v]] for (u, v), table in tables.items())
               for old in product(states, repeat=core_size))


def generic_alpha(graph):
    neighbors = [sum(1 << w for w in row) for row in graph]

    @lru_cache(None)
    def search(active):
        if not active:
            return 0
        at = (active & -active).bit_length() - 1
        without = active ^ (1 << at)
        return max(search(without), 1 + search(without & ~neighbors[at]))

    return search((1 << len(graph)) - 1)


def main():
    graphs = [next(labelled_cubic(4)), prism(3),
              [set(range(3, 6)) for _ in range(3)] + [set(range(3)) for _ in range(3)]]
    for core in graphs:
        for s in (1, 2, 3):
            base, lift, paths = cubic_lift(core, s)
            size = len(base)
            assert -1 not in distances(lift, 0) and all(len(row) == 3 for row in lift)
            assert all(v % size in base[u % size] for u, row in enumerate(lift) for v in row)
            girth = odd_girth(lift)
            assert girth == odd_girth(base) == (2 * s + 1) * odd_girth(core)
            alpha = exact_lift_alpha(base, paths, len(core), 1)
            twice = exact_lift_alpha(lift, paths, len(core), 2)
            assert alpha == exact_alpha(core) + s * len(paths)
            assert twice == 2 * alpha
            if len(core) == 4 and s == 1:
                assert generic_alpha(lift) == twice and generic_alpha(base) == alpha
            print(f"core={len(core)}, s={s}, lifted order={2*size}, odd girth={girth}, alpha={twice}")
    print("All cubic-lift tests passed.")


if __name__ == "__main__":
    main()
