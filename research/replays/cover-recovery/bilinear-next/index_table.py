"""Gate bounds for the polynomial-length table addressed by four endpoint indices."""

from functools import cache
from itertools import combinations
from collections import Counter
from check_scalar import short_circuits


@cache
def restrict(n, f, i, b):
    rows = [z for z in range(1 << n) if (z >> i) & 1 == b]
    return sum(((f >> z) & 1) << j for j, z in enumerate(rows))


@cache
def lower(n, f):
    if n <= 1:
        return 0
    fs = [[restrict(n, f, i, b) for b in (0, 1)] for i in range(n)]
    for low, high in fs:
        if low == high:
            return lower(n - 1, low)
    # A two-primary module can be contracted exactly. Distinct cofactors
    # are indexed by the surviving primary on a transmitting one-bit slice.
    for i, j in combinations(range(n), 2):
        matrix = [[restrict(n - 1, fs[i][a], j - 1, b) for b in (0, 1)] for a in (0, 1)]
        if len({v for row in matrix for v in row}) == 2:
            transmit = next(a for a, row in enumerate(matrix) if row[0] != row[1])
            return 1 + lower(n - 1, fs[i][transmit])
    # No first gate can be the only reader of both its operands; some
    # primary is used twice, and either restriction removes >=2 gates.
    return max(n, 2 + min(max(lower(n - 1, g) for g in pair) for pair in fs))


def core():
    table = 0
    for t in range(256):
        a, b, c, d = ((t >> j) & 3 for j in (0, 2, 4, 6))
        valid_l, valid_r = int(a < 2) ^ int(b < 2), int(c < 2) ^ int(d < 2)
        clone_l, clone_r = int(a == 1) ^ int(b == 1), int(c == 1) ^ int(d == 1)
        value = (valid_l & valid_r) ^ (clone_l & clone_r)
        table |= value << t
    return table


def low_quadratic_dimension(table):
    # For fixed high bits use the four low bits as polynomial variables.
    # A quadratic coefficient is the mixed derivative at low input zero.
    vectors = []
    for high in range(16):
        base = sum(((high >> k) & 1) << (2 * k + 1) for k in range(4))
        coeff = 0
        for j, (left, right) in enumerate(combinations(range(4), 2)):
            x, y = 1 << (2 * left), 1 << (2 * right)
            c = sum((table >> a) & 1 for a in (base, base | x, base | y, base | x | y)) & 1
            coeff |= c << j
        vectors.append(coeff)
    basis = {}
    for x in vectors:
        x ^= vectors[0]
        while x:
            p = x.bit_length() - 1
            if p not in basis:
                basis[p] = x
                break
            x ^= basis[p]
    return len(basis)


def shear_low(table, mask):
    new = 0
    for z in range(256):
        high = sum(((z >> (2 * i + 1)) & 1) << i for i in range(4))
        new |= ((table >> (z ^ ((mask >> high) & 1))) & 1) << z
    return new


if __name__ == "__main__":
    t = core()
    assert lower(8, t) == 9
    floors = [lower(7, restrict(8, t, i, b)) for i in range(0, 8, 2) for b in (0, 1)]
    assert floors == [8] * 8
    assert low_quadratic_dimension(t) == 4
    for i, j in combinations(range(0, 8, 2), 2):
        assert any(((t >> z) ^ (t >> (z ^ (1 << i) ^ (1 << j)))) & 1 for z in range(256))
    candidates = [w for w in short_circuits(4, 2) if w and not w & 1]
    counts = Counter(lower(8, shear_low(t, w)) for w in candidates)
    assert counts == {9: 208, 10: 54}
    print(f"Eight compact endpoint bits: floor 9; all eight low-input cofactors have floor 8;"
          f" quadratic coefficient affine dimension 4; normalized two-gate shears {dict(counts)}.")
    print("Nine gates excluded by the earliest low reader; eight-bit core size in [10,11].")


