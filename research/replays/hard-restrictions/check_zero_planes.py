"""Complete seven-bit top-derivative classification in every polynomial basis."""

from collections import defaultdict
from itertools import combinations, permutations, product

from check_nonunit import field, moduli


def coordinate_image(v, perm):
    return sum(((v >> i) & 1) << j for i, j in enumerate(perm))


def signatures(points):
    return tuple(tuple(sum((x >> i) & 1 for x in points if x.bit_count() == w) for w in range(1, 8)) for i in range(7))


def compatible(left, right, a, b):
    columns = [[j for j in range(7) if b[j] == a[i]] for i in range(7)]
    for perm in product(*columns):
        if len(set(perm)) == 7:
            yield perm, {coordinate_image(v, perm) for v in left} == right


def one_term_stabilizer(table, inverse_mask):
    pairs = list(combinations(range(7), 2))
    pos = {pair: i for i, pair in enumerate(pairs)}
    values = []
    for i, j in pairs:
        a, b = inverse_mask[1 << i], inverse_mask[1 << j]
        values.append(table[table[a][b]][a ^ b])
    expression = {0: 0}
    basis = []
    for i, v in enumerate(values):
        if v not in expression:
            bit = 1 << len(basis)
            basis.append(i)
            expression.update({w ^ v: code | bit for w, code in expression.items()})
    assert len(basis) == 7 and len(expression) == 128
    decompositions = [tuple(basis[j] for j in range(7) if expression[v] >> j & 1) for v in values]
    accepted = []
    for perm in permutations(range(7)):
        mapped = [values[pos[tuple(sorted((perm[i], perm[j])))]] for i, j in pairs]
        for value, parts in zip(mapped, decompositions):
            v = 0
            for j in parts:
                v ^= mapped[j]
            if v != value:
                break
        else:
            accepted.append(perm)
    return accepted


def test_modulus(modulus):
    table = field(modulus)

    def power(x, n):
        value = 1
        while n:
            if n & 1:
                value = table[value][x]
            x = table[x][x]
            n >>= 1
        return value

    def trace(x):
        value = 0
        for _ in range(7):
            value ^= x
            x = table[x][x]
        assert value < 2
        return value

    tr = [trace(x) for x in range(128)]
    mask = [sum(tr[table[a][1 << i]] << i for i in range(7)) for a in range(128)]
    assert len(set(mask)) == 128
    inverse_mask = [mask.index(i) for i in range(128)]
    identity = tuple(range(7))
    assert one_term_stabilizer(table, inverse_mask) == [identity]

    inv = [0] + [table[x].index(1) for x in range(1, 128)]
    sums = [[power(x, e) for x in range(128)] for e in (31, 47)]
    zero = defaultdict(list)
    direct = 0
    for a in range(1, 128):
        for b in range(a + 1, 128):
            c = a ^ b
            if c < b:  # The three nonzero vectors have one sorted representation.
                continue
            g1 = table[table[a][b]][c]
            q2 = table[a][a] ^ table[a][b] ^ table[b][b]
            assert g1 and q2
            g2 = table[g1][q2]
            observed = [0, 0]
            for x in range(128):
                if (x & mask[a]).bit_count() % 2 == (x & mask[b]).bit_count() % 2 == 0:
                    observed[0] ^= sums[0][x]
                    observed[1] ^= sums[1][x]
            assert observed == [power(g1, 32), power(g2, 16)]
            lam = table[g1][inv[q2]]
            zero[lam].append((mask[a], mask[b], mask[c]))
            direct += 1
    assert direct == 2667

    base = [1 ^ inv[v] for v in range(1, 128) if not tr[v]]
    sets, sig = {}, {}
    classes = defaultdict(list)
    for lam in range(1, 128):
        points = frozenset(mask[table[lam][u]] for u in base)
        planes = zero[lam]
        assert len(planes) == 21 and len(points) == 63
        assert points == set(x for plane in planes for x in plane)
        sets[lam], sig[lam] = points, signatures(points)
        classes[tuple(sorted(sig[lam]))].append(lam)
    trials = 0
    for group in classes.values():
        for lhs in group:
            for rhs in group:
                for perm, passes in compatible(sets[lhs], sets[rhs], sig[lhs], sig[rhs]):
                    trials += 1
                    assert passes == (lhs == rhs and perm == identity)
    assert len(classes) == 127
    swap = (1, 0, 2, 3, 4, 5, 6)
    changed = {coordinate_image(v, swap) for v in sets[1]}
    positives = [perm for perm, yes in compatible(sets[1], changed, sig[1], signatures(changed)) if yes]
    assert positives == [swap]
    return trials


if __name__ == '__main__':
    total = 0
    for m in moduli():
        count = test_modulus(m)
        total += count
        print(f'Modulus {m}: 5,040 one-term bit permutations; 127 two-term signatures; {count} compatible coordinate candidates, identities only.')
    print(f'48,006 plane-derivative pairs checked directly, 90,720 one-term coordinate candidates, {total:,} two-term candidates after signature matching. All 18 planted transpositions recovered.')
