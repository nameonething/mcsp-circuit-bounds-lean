"""Exact forward-only cover recovery with a supplied chain-alternation bound."""

from collections import deque
from itertools import combinations


def submasks(bits):
    sub = bits
    while True:
        yield sub
        if sub == 0:
            return
        sub = (sub - 1) & bits


def single_bits(bits):
    while bits:
        bit = bits & -bits
        yield bit
        bits ^= bit


def saturated_candidates(R, edge, address):
    representatives = {}
    queue = deque()

    def update(x):
        key = address(x)
        old = representatives.get(key)
        if old is None or old.bit_count() < x.bit_count():
            representatives[key] = x
            queue.append((key, x))

    update(0)
    update(edge)
    while queue:
        key, x = queue.popleft()
        if representatives[key] != x:
            continue
        for bit in single_bits(R ^ x):
            update(x | bit)
    return [x for x in representatives.values() if x != R]


def independent_from_alternations(n, edges, evaluate, k):
    """Find an independent set; a valid k guarantees at least the ignored size."""
    if k < 0:
        raise ValueError("The alternation bound must be nonnegative")
    full = (1 << n) - 1
    best = 0
    for bit in single_bits(full):
        if not any(e & (best | bit) == e for e in edges):
            best |= bit
    cache = {}

    def address(x):
        if x not in cache:
            cache[x] = evaluate(x)
        return cache[x]

    queue = deque([(full, 0)])
    seen = {full}
    calls = 0
    while queue:
        R, depth = queue.popleft()
        inside_edge = next((e for e in edges if e & R == e), None)
        if inside_edge is None:
            if R.bit_count() > best.bit_count():
                best = R
            continue
        if depth == k:
            continue
        calls += 1
        for child in saturated_candidates(R, inside_edge, address):
            if child not in seen:
                seen.add(child)
                queue.append((child, depth + 1))
    return best, (calls, len(cache), len(seen))


def truth_parameters(n, truth):
    at = lambda x: truth >> x & 1
    ignored = sum(1 << i for i in range(n)
                  if all(at(x) == at(x ^ (1 << i)) for x in range(1 << n)))
    changes = [0] * (1 << n)
    for x in range(1, 1 << n):
        changes[x] = max(changes[x ^ b] + int(at(x) != at(x ^ b)) for b in single_bits(x))
    return ignored, changes[-1]


def checks():
    functions = cases = calls = states = 0
    for n in (1, 2, 3):
        all_edges = [(1 << u) | (1 << v) for u, v in combinations(range(n), 2)]
        for truth in range(0, 1 << (1 << n), 2):
            functions += 1
            ignored, k = truth_parameters(n, truth)
            positive = [e for e in all_edges if truth >> e & 1]
            for chosen in range(1 << len(positive)):
                edges = [e for i, e in enumerate(positive) if chosen >> i & 1]
                for variant in (0, 1):
                    def evaluate(x):
                        f = truth >> x & 1
                        if not variant:
                            return int(not f)
                        noise = ((97 * x) ^ (x >> 1)) % 3
                        return (1, 110, 17, 48, 42, 99)[3 * f + noise]
                    result, (_, used, searched) = independent_from_alternations(n, edges, evaluate, k)
                    assert not any(e & result == e for e in edges)
                    assert result.bit_count() >= ignored.bit_count()
                    cases += 1
                    states += searched
                    calls += used
    print(f"All zero-anchored Boolean functions through three vertices: {functions}; "
          f"fitting graph/encoder runs {cases}; search states {states}; "
          f"distinct forward calls summed by instance {calls}.")

    for centers in (3, 5):
        n = 4 * centers
        center_mask = (1 << centers) - 1
        edges = [(1 << i) | (1 << (centers + 3 * i + j)) for i in range(centers) for j in range(3)]
        for name, k, predicate in (("positive window", 2, lambda t: 1 <= t <= 2),
                                    ("alternating parity", centers, lambda t: t % 2 == 1)):
            evaluate = lambda x: (107, 38)[predicate((x & center_mask).bit_count())]
            weak, weak_stats = independent_from_alternations(n, edges, evaluate, k - 1)
            best, stats = independent_from_alternations(n, edges, evaluate, k)
            assert weak.bit_count() == centers
            assert best.bit_count() == 3 * centers
            print(f"{name}, {centers} stars: depth {k - 1} gives {weak.bit_count()}, "
                  f"depth {k} gives all {best.bit_count()} leaves; "
                  f"{stats[0]} saturation calls, {stats[1]} distinct forward queries, "
                  f"{stats[2]} residual sets.")


if __name__ == "__main__":
    checks()
