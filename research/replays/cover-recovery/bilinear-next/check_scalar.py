"""Independent finite checks of ordinary scalar circuit claims."""

from functools import cache
from itertools import combinations, product


def parity(x):
    return x.bit_count() & 1


def short_circuits(n, maximum):
    zeros = 0
    inputs = tuple(sum(((p >> i) & 1) << p for p in range(1 << n)) for i in range(n))
    costs = dict.fromkeys((zeros,) + inputs, 0)

    def visit(signals, depth):
        if depth == maximum:
            return
        for x, y in combinations(signals, 2):
            # The complete set of nondegenerate binary gates, up to an
            # output sign, on signals normalized to zero at the zero input.
            for value in (x | y, x & y, x & ~y, ~x & y, x ^ y):
                if value and value not in signals:
                    costs[value] = min(costs.get(value, depth + 1), depth + 1)
                    visit(signals + (value,), depth + 1)
    visit(inputs, 0)
    allones = (1 << (1 << n)) - 1
    return costs | {allones ^ x: g for x, g in costs.items()}


def small_scalar_checks():
    costs = short_circuits(4, 3)
    block = sum(((((t & 1) * (((t >> 2) ^ (t >> 3)) & 1)) ^
                  (((t >> 1) & 1) * ((t >> 2) & 1))) << t) for t in range(16))
    assert block not in costs
    x, xx, y, yy = [sum(((t >> i) & 1) << t for t in range(16)) for i in range(4)]
    assert ((x & (y ^ yy)) ^ (xx & y)) == block
    specs = {}
    linears = [s for s in range(1, 16) if s & 1 and all(
        not (s >> a & s >> b & 1) or s >> (a ^ b) & 1
        for a in range(4) for b in range(4))]
    for space in linears:
        for pad in range(4):
            for w in range(1, 4):
                if not any((space >> z & 1) and parity(w & z) for z in range(4)):
                    continue
                spec = tuple(parity(w & (z ^ pad)) if space >> (z ^ pad) & 1 else -1 for z in range(4))
                choices = [(v.bit_count(), v, sign) for v in range(4) for sign in (0, 1)
                           if all(l < 0 or l == (parity(v & z) ^ sign) for z, l in enumerate(spec))]
                specs[spec] = min(choices)
    checked = 0
    for lhs, rhs in product(specs, repeat=2):
        k, u, a = specs[lhs]
        l, v, b = specs[rhs]
        bound = k + l - 1
        pos = neg = 0
        witness = 0
        for t in range(16):
            x, y = t & 3, t >> 2
            witness |= ((parity(u & x) ^ a) * (parity(v & y) ^ b)) << t
            if lhs[x] >= 0 and rhs[y] >= 0:
                if lhs[x] * rhs[y]:
                    pos |= 1 << t
                else:
                    neg |= 1 << t
        assert costs[witness] == bound
        assert not any(c < bound and table & pos == pos and not (table & neg)
                       for table, c in costs.items())
        checked += 1
    print(f"All {len(costs)} four-input functions through three gates tested;"
          f" three-gate core exclusion and four-gate witness pass; {checked} translated product specifications.")


def compressed(bits, mask):
    index = 0
    for i, bit in enumerate(bits):
        if mask >> i & 1:
            index |= 1 << bit
    return index


@cache
def read_once(n, table):
    if n <= 1:
        return True
    all_inputs = (1 << n) - 1
    for side in range(1, all_inputs, 2):
        left = [i for i in range(n) if side >> i & 1]
        right = [i for i in range(n) if not side >> i & 1]
        rows = [tuple((table >> (compressed(left, a) | compressed(right, b))) & 1
                      for b in range(1 << len(right))) for a in range(1 << len(left))]
        columns = list(zip(*rows))
        if len(set(rows)) != 2 or len(set(columns)) != 2:
            continue
        lt = sum((row != rows[0]) << i for i, row in enumerate(rows))
        rt = sum((col != columns[0]) << i for i, col in enumerate(columns))
        if read_once(len(left), lt) and read_once(len(right), rt):
            return True
    return False


def graph_checks():
    checked = yes = 0
    for p, q in ((2, 2), (2, 3), (3, 3)):
        for matrix in range(1 << (p * q)):
            rows = [matrix >> (i * q) & ((1 << q) - 1) for i in range(p)]
            cols = [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(q)]
            local = [r for r in rows if r]
            clustered = all(a == b or not (a & b) for a, b in combinations(local, 2))
            l, r = [i for i in range(p) if rows[i]], [i for i in range(q) if cols[i]]
            n = len(l) + len(r)
            table = 0
            for t in range(1 << n):
                x = compressed(l, t)
                y = compressed(r, t >> len(l))
                value = sum(parity(row & y) for i, row in enumerate(rows) if x >> i & 1) & 1
                table |= value << t
            assert read_once(n, table) == clustered
            checked += 1
            yes += clustered
    print(f"Read-once decomposition from truth-table cofactors on {checked} matrices:"
          f" {yes} disjoint-biclique supports, no discrepancies.")


def hadamard_checks():
    sampled = 0
    for r in range(2, 8):
        m, d = (1 << r) - 1, 1 << (r - 1)
        rows = [sum(parity(i & j) << (j - 1) for j in range(1, m + 1))
                for i in range(1, m + 1)]
        assert all(a.bit_count() == d for a in rows)
        assert all((a ^ b).bit_count() == d and (a & b).bit_count() == d // 2
                   for a, b in combinations(rows, 2))
        if r > 3:
            continue
        all_side = (1 << m) - 1
        for k in range(d):
            for deleted in combinations(range(2 * m), k):
                lx = all_side ^ sum(1 << v for v in deleted if v < m)
                ry = all_side ^ sum(1 << (v - m) for v in deleted if v >= m)
                left_rows = [rows[i] & ry for i in range(m) if lx >> i & 1]
                right_rows = [rows[j] & lx for j in range(m) if ry >> j & 1]
                assert 0 not in left_rows and 0 not in right_rows
                assert len(set(left_rows)) == len(left_rows) and len(set(right_rows)) == len(right_rows)
                reached_l = lx & -lx
                while True:
                    reached_r = 0
                    for i, row in enumerate(rows):
                        if reached_l >> i & 1:
                            reached_r |= row & ry
                    next_l = sum(1 << i for i, row in enumerate(rows) if lx >> i & 1 and row & reached_r)
                    if next_l == reached_l:
                        break
                    reached_l = next_l
                assert (reached_l, reached_r) == (lx, ry)
                if k < d - 1:
                    assert min(z.bit_count() for z in left_rows + right_rows) >= 2
                sampled += 1
    print(f"Hadamard supports: all distances, weights and intersections for r=2..7;"
          f" all {sampled} deletions of fewer than half the field size at r=2,3.")


if __name__ == "__main__":
    small_scalar_checks()
    graph_checks()
    hadamard_checks()
