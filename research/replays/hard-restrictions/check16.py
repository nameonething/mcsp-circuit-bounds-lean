"""Independent 16-label suffix census using only Python's arbitrary-precision bitsets."""

from collections import Counter, defaultdict
from itertools import combinations


def fixture():
    from check_pascal import is_admissible, small_graph

    graph = small_graph(16)
    image = {4: 15, 0: 0, 5: 1}
    left = sorted(set(range(16)) - set(image))
    right = sorted(set(range(16)) - set(image.values()))
    image.update(zip(left, right))
    rows = [()] * 16
    for u, row in enumerate(graph):
        rows[image[u]] = tuple(sorted(image[v] for v in row))
    assert is_admissible(rows) and rows[15] == (0, 1)
    return [sum(1 << v for v in row) for row in rows]


def census(planted_identity=False):
    n = 16
    known = fixture() if planted_identity else None
    degree_sets = [sum(1 << v for v in vs) for vs in combinations(range(n), n // 4)]
    full = (1 << len(degree_sets)) - 1
    old = [sum(1 << i for i, pattern in enumerate(degree_sets) if pattern >> v & 1) for v in range(n)]
    expand = [sum(1 << (5 * j) for j in range(i + 1) if (j & i) == j) for i in range(3 * n)]
    decoded = [{} for _ in range(n)]
    grouped = defaultdict(list)
    for u in range(n):
        for size in (2, 3):
            for row in combinations((v for v in range(n) if v != u), size):
                mask = sum(1 << v for v in row)
                high = (mask >> (u + 1)) << (u + 1)
                low = tuple(v for v in row if v < u)
                if size == 2:
                    types = (full ^ old[u]) & (old[row[0]] ^ old[row[1]])
                else:
                    types = old[u] & (full ^ (old[row[0]] | old[row[1]] | old[row[2]]))
                packed = sum((v + 1) << (5 * j) for j, v in enumerate(row))
                delta = 0
                for j, v in enumerate(row):
                    delta ^= (v + 1) * expand[3 * u + j]
                if planted_identity:
                    delta = packed << (15 * u)
                decoded[u][packed] = high, low, types
                grouped[u, high].append((mask, low, types, delta))
    need_a, need_b = [0] * n, [0] * n
    visits = Counter()

    def descend(u, image, types_a, types_b, last_pair):
        visits[u] += 1
        if u < 0:
            return
        for mask, low_a, possible_a, delta in grouped[u, need_a[u]]:
            if u == n - 1 and mask != last_pair:
                continue
            if known is not None and known[u] != mask:
                continue
            next_a = types_a & possible_a
            if not next_a:
                continue
            next_image = image ^ delta
            other = decoded[u].get((next_image >> (15 * u)) & 32767)
            if other is None:
                continue
            high, low_b, possible_b = other
            next_b = types_b & possible_b
            if high != need_b[u] or not next_b:
                continue
            bit = 1 << u
            for v in low_a:
                need_a[v] ^= bit
            for v in low_b:
                need_b[v] ^= bit
            descend(u - 1, next_image, next_a, next_b, last_pair)
            for v in low_a:
                need_a[v] ^= bit
            for v in low_b:
                need_b[v] ^= bit

    cases = 0
    for c in (0, 2, 10):
        for d in (0, 1, 5):
            if d == c:
                continue
            types = old[c] & (full ^ (old[d] | old[15]))
            descend(15, 0, types, types, (1 << c) | (1 << d))
            cases += 1
    return cases, dict(sorted(visits.items(), reverse=True))


if __name__ == '__main__':
    cases, visits = census()
    print(f'{cases} forced high-neighbor pairs; visited pending-row counts {visits}.')
    print(f'{visits.get(-1, 0)} locally admissible completed pairs at N=16.')
    assert 0 == visits.get(-1, 0)
    _, controls = census(planted_identity=True)
    assert controls.get(-1, 0) == 1
    print('Planted admissible identity-control graph accepted through every row exactly once.')
