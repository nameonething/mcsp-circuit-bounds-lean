"""Finite checks for feedback padding, its graph polynomial and adaptive parity tests."""
from collections import Counter
from fractions import Fraction
from itertools import product


def remainder(poly, divisor):
    while poly and poly.bit_length() >= divisor.bit_length():
        poly ^= divisor << (poly.bit_length() - divisor.bit_length())
    return poly


def multiply(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def irreducibles(d):
    tests = [p for j in range(1, d // 2 + 1)
             for p in range(1 << j, 2 << j)]
    return [p for p in range(1 << d, 2 << d)
            if all(remainder(p, f) for f in tests)]


def seq(poly, m, seed):
    k = poly.bit_length() - 1
    result = seed & ((1 << min(m, k)) - 1)
    for j in range(m - k):
        parity = ((result >> j) & (poly ^ (1 << k))).bit_count() & 1
        result |= parity << (j + k)
    return result


def reciprocal(poly, d):
    return int(f'{poly:0{d + 1}b}'[::-1], 2)


def evaluate(poly, y, field):
    out = 0
    for j in reversed(range(poly.bit_length())):
        out = remainder(multiply(out, y), field) ^ ((poly >> j) & 1)
    return out


def feedback_checks():
    words = identities = biases = 0
    for k, m in ((3, 8), (4, 10), (5, 11)):
        polys = irreducibles(k)
        dist = Counter()
        for p in polys:
            h = reciprocal(p, k)
            for seed in range(1 << k):
                word = seq(p, m, seed)
                dist[word] += 1
                prod = multiply(h, word)
                left, right = prod % (1 << m), prod >> m
                assert left.bit_length() <= k and right.bit_length() <= k
                for y in range(4):
                    assert evaluate(h, y, 7) != 0
                    lhs = remainder(multiply(evaluate(h, y, 7), evaluate(word, y, 7)), 7)
                    assert lhs == evaluate(left ^ (right << m), y, 7)
                    identities += 1
                words += 1
        for mask in range(1, 1 << m):
            signed = sum(count * (-1 if (word & mask).bit_count() % 2 else 1)
                         for word, count in dist.items())
            expected = sum(remainder(mask, p) == 0 for p in polys) * (1 << k)
            assert signed == expected
            biases += 1
    print(f'{words} feedback states; {identities} field evaluations; {biases} exact Walsh biases.')


def adaptive_checks():
    k, m, depth = 5, 9, 4
    dist = Counter(seq(p, m, u) for p in irreducibles(k) for u in range(1 << k))
    population = sum(dist.values())
    epsilon = max(Fraction(sum((-1)**((mask & w).bit_count() % 2) * c
                               for w, c in dist.items()), population)
                  for mask in range(1, 1 << m))
    for tree in range(32):
        def leaf(word):
            node = 1
            for level in range(depth):
                mask = (109 * node + 47 * tree + 31 * level + tree * node) % (1 << m)
                bit = (word & mask).bit_count() & 1
                node = 2 * node + bit
            return node
        a = Counter()
        b = Counter(leaf(w) for w in range(1 << m))
        for w, c in dist.items():
            a[leaf(w)] += c
        for terminal in set(a) | set(b):
            assert abs(Fraction(a[terminal], population) -
                       Fraction(b[terminal], 1 << m)) <= epsilon
    print('32 adaptive parity trees; every leaf discrepancy met the maximum parity-bias bound.')


def ring_rows(blocks):
    # A ring of K3,3-minus-one-edge blocks. Each old vertex owns its three halfports.
    stubs = {}
    for j in range(blocks):
        for u in range(3):
            for v in range(3, 6):
                if (u, v) != (0, 3):
                    stubs[(j, u, v)] = (j, v, u)
                    stubs[(j, v, u)] = (j, u, v)
        nxt = (j + 1) % blocks
        stubs[(j, 3, 'out')] = (nxt, 0, 'in')
        stubs[(nxt, 0, 'in')] = (j, 3, 'out')
    labels = {}
    for j in range(blocks):
        first = [(j, 1), (j, 4), (j, 1, 4), (j, 4, 1)]
        all_names = [(j, u) for u in range(6)] + [key for key in stubs if key[0] == j]
        order = first + [key for key in all_names if key not in first]
        assert len(set(order)) == 24
        labels.update((key, 24 * j + i) for i, key in enumerate(order))
    row = [set() for _ in labels]
    for key, partner in stubs.items():
        u, a, b = (labels[key[:2]], labels[key], labels[partner])
        row[u].add(a)
        row[a].update((u, b))
    return [tuple(sorted(v)) for v in row]


def coefficients(rows):
    return [w for row in rows for w in ([v+1 for v in row] + [0] * (3-len(row)))]


def graph_checks():
    tested = 0
    for blocks in (3, 5, 8):
        rows = ring_rows(blocks)
        base = coefficients(rows)
        seen = set()
        for bits in product(range(2), repeat=blocks):
            perm = list(range(24 * blocks))
            for j, bit in enumerate(bits):
                if bit:
                    a = 24 * j + 2
                    perm[a], perm[a+1] = perm[a+1], perm[a]
            new = [()] * len(rows)
            for u, row in enumerate(rows):
                new[perm[u]] = tuple(sorted(perm[v] for v in row))
            delta = [(a ^ b) for a, b in zip(base, coefficients(new))]
            expected = [0] * len(base)
            for j, bit in enumerate(bits):
                if bit:
                    for loc, value in ((0, 7), (3, 7), (6, 3), (9, 3)):
                        expected[72 * j + loc] = value
            assert delta == expected
            assert tuple(new) not in seen
            seen.add(tuple(new))
            tested += 1
    print(f'{tested} literal sorted-row relabelings; four word changes per selected neutral block.')


if __name__ == '__main__':
    feedback_checks()
    adaptive_checks()
    graph_checks()
