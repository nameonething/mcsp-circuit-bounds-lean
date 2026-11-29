"""Finite Pascal-support and literal graph translation checks."""

from itertools import combinations
from random import Random


def zeta(words):
    result = list(words)
    step = 1
    while step < len(result):
        for i in range(len(result) - step):
            if not i & step:
                result[i] ^= result[i + step]
        step *= 2
    return result


def support_checks():
    tested = 0
    for d in range(1, 5):
        n = 1 << d
        columns = [sum(1 << j for j in range(n) if i & j == j) for i in range(n)]
        a = b = 0
        for i in range(1, 1 << n):
            j = (i & -i).bit_length() - 1
            a ^= 1 << j
            b ^= columns[j]
            weight = max(j.bit_count() for j in range(n) if (a | b) >> j & 1)
            assert 1 << weight <= a.bit_count() * b.bit_count()
            tested += 1
    for d in (4, 5, 7, 9):
        for u, v in combinations(range(1 << d), 2):
            intersection = (u & v).bit_count()
            size = (1 << u.bit_count()) + (1 << v.bit_count()) - (2 << intersection)
            singleton = u.bit_count() == v.bit_count() == 1
            nested = (u & v == u and u.bit_count() == 1 and v.bit_count() == 2)
            assert (size == 2) == (singleton or nested)
    print(f'{tested} nonzero Pascal vectors checked exhaustively through four index bits; two-position classification checked through index 511.')


def multiply(a, b, modulus):
    r = modulus.bit_length() - 1
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> r:
            a ^= modulus
    return result


def translated(words, c, modulus):
    # Direct coefficient mixing for (X+c)^i, independently of the fast zeta routine.
    factors = [1]
    for i in range(1, len(words)):
        factors.append(multiply(factors[-1], c, modulus))
    result = [0] * len(words)
    for i, a in enumerate(words):
        j = i
        while True:
            result[j] ^= multiply(a, factors[i - j], modulus)
            if j == 0:
                break
            j = (j - 1) & i
    return result


def small_graph(n):
    # The 4-old-vertex case is K4. The six-old-vertex case is K3,3.
    if n == 16:
        old, edges = 4, list(combinations(range(4), 2))
    else:
        assert n == 24
        old, edges = 6, [(u, v) for u in range(3) for v in range(3, 6)]
    graph = [set() for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        a, b = old + 2 * i, old + 2 * i + 1
        for x, y in ((u, a), (a, b), (b, v)):
            graph[x].add(y)
            graph[y].add(x)
    return graph


def field_checks():
    rng = Random(6497)
    total = 0
    for n, modulus in ((16, 0b10000011), (24, 0b100011011)):
        q = 1 << (modulus.bit_length() - 1)
        assert 6 * n <= q < 12 * n
        e = q // 4 - 1
        graph = small_graph(n)
        minimum = 3 * n
        for _ in range(3):
            labels = list(range(n))
            rng.shuffle(labels)
            rows = [[] for _ in graph]
            for u, neighbors in enumerate(graph):
                rows[labels[u]] = sorted(labels[v] for v in neighbors)
            words = [w for row in rows for w in [v + 1 for v in row] + [0] * (3 - len(row))]
            assert words[e] and is_admissible(rows)
            for c in range(1, q):
                other = translated(words, c, modulus)
                delta = [a ^ b for a, b in zip(words, other)]
                assert delta[e - 1] == multiply(words[e], c, modulus)
                assert translated(delta, c, modulus) == delta
                if c == 1:
                    assert zeta(words) == other
                length = sum(bool(v) for v in delta)
                assert length ** 2 >= q // 8
                minimum = min(minimum, length)
                total += 1
        print(f'  N={n}, Q={q}: all {q-1} nonzero field translations in three labeled graphs, smallest coefficient distance {minimum}.')
    for r in range(7, 16):
        e = (1 << (r - 2)) - 1
        a = sum(1 << j for j in range(r - 2) if j % 2)
        b = e ^ a
        support = [int(i & a == a) for i in range(e + 1)]
        image = zeta(support)
        diff = [u ^ v for u, v in zip(support, image)]
        assert len(image) == e + 1 and diff[e - 1] == 1
        assert sum(diff) == (1 << a.bit_count()) + (1 << b.bit_count()) - 2
    print(f'{total} literal field checks and nine balanced polynomial controls attained their claimed supports.')


def is_admissible(rows):
    n = len(rows)
    old = {i for i, row in enumerate(rows) if len(row) == 3}
    if len(old) * 4 != n:
        return False
    core = {u: set() for u in old}
    for u in old:
        for v in rows[u]:
            if v in old:
                return False
            mid = next(w for w in rows[v] if w != u)
            if mid in old:
                return False
            end = next(w for w in rows[mid] if w != v)
            if end not in old or end == u or end in core[u]:
                return False
            core[u].add(end)
    start = next(iter(old))
    seen, todo = {start}, [start]
    while todo:
        x = todo.pop()
        for w in core[x] - seen:
            seen.add(w)
            todo.append(w)
    return seen == old


if __name__ == '__main__':
    support_checks()
    field_checks()
