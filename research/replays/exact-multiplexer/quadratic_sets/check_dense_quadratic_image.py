"""Finite checks for the near-0.585 rank-two obstruction to quadratic sources."""

from itertools import combinations, product


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            high = row.bit_length() - 1
            if high not in pivots:
                pivots[high] = row
                break
            row ^= pivots[high]
    return len(pivots)


def check_annihilators():
    n = 6
    full = (1 << (1 << n)) - 1
    pairs = list(combinations(range(n), 2))
    polar_rows = []
    monomials = [0] + [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i, j in pairs]
    evaluations = [sum(((m & x) == m) << i for i, m in enumerate(monomials))
                   for x in range(1 << n)]
    monomial_tables = [sum(((m & x) == m) << x for x in range(1 << n)) for m in monomials]
    for i, j in pairs:
        row = [0] * n
        row[i] = 1 << j
        row[j] = 1 << i
        polar_rows.append(row)
    matrix = [0] * n
    word = old_gray = checked = 0
    for i in range(1, 1 << len(pairs)):
        gray = i ^ (i >> 1)
        changed = (gray ^ old_gray).bit_length() - 1
        old_gray = gray
        word ^= monomial_tables[n + 1 + changed]
        matrix = [r ^ s for r, s in zip(matrix, polar_rows[changed])]
        if rank(matrix) < 6:
            continue
        for support in (word, word ^ full):
            restricted = [evaluations[x] for x in range(1 << n) if (support >> x) & 1]
            assert rank(restricted) == len(monomials) - 1
            checked += 1
    assert checked == 27776
    # Every affine perturbation of a nondegenerate homogeneous quadratic is
    # obtained by translating its input and possibly complementing its value.
    print(f"{checked:,} rank-six quadratic fibers with one-dimensional quadratic annihilator")
    print(f"All {checked * (1 << n):,} rank-six quadratics covered by translation")


def multiply(x, y, polynomial, degree):
    value = 0
    while y:
        if y & 1:
            value ^= x
        y >>= 1
        x <<= 1
        if x & (1 << degree):
            x ^= polynomial
    return value


def check_polar_extension(degree, polynomial, target):
    count = 1 << degree
    table = [multiply(x, multiply(x, x, polynomial, degree), polynomial, degree)
             for x in range(count)]
    assert len(set(table)) == count

    def polar(x, y):
        return table[x] ^ table[y] ^ table[x ^ y]

    derivative_ranks = [rank(polar(a, 1 << j) for j in range(degree))
                        for a in range(1, count)]
    assert set(derivative_ranks) == {degree - 1}
    minimum = target * (target - 1) // 2 + 1
    assert min(derivative_ranks) >= minimum
    axes = [1]
    values = []
    candidates = 0
    for i in range(1, target):
        valid = []
        for x in range(count):
            new = [polar(a, x) for a in axes]
            if rank(values + new) == len(values) + i:
                valid.append((x, new))
        failures = count - len(valid)
        assert failures * (1 << (degree - 1)) <= (2 ** i - 1) * (1 << len(values)) * count
        assert valid
        x, new = valid[0]
        axes.append(x)
        values += new
        candidates += count
    assert rank(axes) == target and rank(values) == target * (target - 1) // 2
    print(f"GF(2^{degree}) cube map, {count - 1} derivative ranks, "
          f"{candidates:,} tested extensions to {target} axes")


def check_cube_inequality():
    n = 3
    points = range(1 << n)
    masks = []
    for z, u, v in product(points, repeat=3):
        masks.append((1 << z) | (1 << (z ^ u)) | (1 << (z ^ v)) | (1 << (z ^ u ^ v)))
    checked = 0
    for event in range(1 << (1 << n)):
        hits = sum(mask & event == mask for mask in masks)
        assert hits * (1 << n) ** 4 >= len(masks) * event.bit_count() ** 4
        checked += len(masks)
    print(f"{checked:,} affine-square and event combinations for the cube lower bound")


def main():
    check_annihilators()
    check_polar_extension(5, 0b100101, 3)
    check_polar_extension(9, 0b1000010001, 4)
    check_cube_inequality()


if __name__ == "__main__":
    main()
