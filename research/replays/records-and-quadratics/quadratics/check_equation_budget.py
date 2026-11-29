"""Finite checks for the equation-budget and leaf certificates. Standard library only."""

from itertools import combinations_with_replacement, product
from math import comb


def truth_mask(n, function):
    return sum(1 << x for x in range(1 << n) if function(x))


def xor_span(vectors):
    values = [0]
    for vector in vectors:
        values += [value ^ vector for value in values]
    return values


def polynomials(n, degree):
    monomials = [truth_mask(n, lambda x, a=a: x & a == a)
                 for a in range(1 << n) if a.bit_count() <= degree]
    return xor_span(monomials)


def minority(mask, ones, full):
    return min((mask & ones).bit_count(), (mask & (full ^ ones)).bit_count())


def ball_bound(n, degree):
    return sum(comb(n - degree, j) for j in range((n - 1) // 2 - degree + 1))


def pair_intersections(masks):
    result = set(masks)
    for i, left in enumerate(masks):
        result.update(left & masks[j] for j in range(i))
    return result


def check_majority(n, max_tests):
    full = (1 << (1 << n)) - 1
    ones = truth_mask(n, lambda x: 2 * x.bit_count() >= n)
    one_test = polynomials(n, 2)
    for budget in range(max_tests + 1):
        if budget == 0:
            varieties = [full]
        elif budget == 1:
            # Each polynomial and its complement occur, so these are all zero sets.
            varieties = one_test
        else:
            assert budget == 2
            varieties = pair_intersections(one_test)
        actual = min(minority(v, ones, full) for v in varieties if v)
        expected = ball_bound(n, min(n, 2 * budget))
        assert actual == expected, (n, budget, actual, expected)
        print(f"majority n={n} K={budget} distinct sets={len(varieties)} minority={actual}")


def affine_flats(n, dimension):
    directions = {(0,)}
    for _ in range(dimension):
        extended = set()
        for basis_span in directions:
            for h in range(1 << n):
                if h not in basis_span:
                    extended.add(tuple(sorted((*basis_span, *(x ^ h for x in basis_span)))))
        directions = extended
    return {sum(1 << (x ^ t) for x in linear) for linear in directions
            for t in range(1 << n)}


def has_disjoint_partition(mask, flats_through, cache):
    if mask in cache:
        return cache[mask]
    point = (mask & -mask).bit_length() - 1
    cache[mask] = any(piece & mask == piece
                      and has_disjoint_partition(mask ^ piece, flats_through, cache)
                      for piece in flats_through[point])
    return cache[mask]


def check_rank_two(n):
    full = (1 << (1 << n)) - 1
    affine = polynomials(n, 1)
    tests = {full ^ (a & b) ^ c for a in affine for b in affine for c in affine}
    flats = affine_flats(n, max(0, n - 2))
    assert flats <= tests
    through = [[f for f in flats if f >> x & 1] for x in range(1 << n)]
    cache = {0: True}
    assert all(has_disjoint_partition(v, through, cache) for v in tests)
    print(f"rank two n={n} K=1 distinct sets={len(tests)} extremal flats={len(flats)}")


def check_three_orientations(n, two_tests):
    full = (1 << (1 << n)) - 1
    affine = polynomials(n, 1)
    all_flats = sorted(set().union(*(affine_flats(n, d) for d in range(n + 1))),
                       key=int.bit_count, reverse=True)
    cells_per_test = {}
    for a, b, c in product(affine, repeat=3):
        accepted = full ^ (a & b) ^ c
        if accepted in cells_per_test:
            continue
        cells = set()
        for first, second, tail in [(a, b, c), (b, a, c), (a ^ b, a, c ^ a)]:
            zero_cell = (full ^ first) & (full ^ tail)
            one_cell = first & (full ^ (tail ^ second))
            assert zero_cell | one_cell == accepted
            cells.update((zero_cell, one_cell))
        assert all(cell in all_flats for cell in cells if cell)
        cells_per_test[accepted] = cells

    maximal_cache = {}
    def maximal_flats(accepted):
        if accepted not in maximal_cache:
            maximal = set()
            for flat in all_flats:
                if flat & accepted == flat and all(flat & other != flat for other in maximal):
                    maximal.add(flat)
            maximal_cache[accepted] = maximal
        return maximal_cache[accepted]

    for accepted, cells in cells_per_test.items():
        assert maximal_flats(accepted) <= cells
    print(f"maximal flats certified: n={n} all {len(cells_per_test)} single-test sets")
    if two_tests:
        count = 0
        for left, right in combinations_with_replacement(cells_per_test, 2):
            cells = {u & v for u in cells_per_test[left] for v in cells_per_test[right]}
            assert maximal_flats(left & right) <= cells
            count += 1
        print(f"maximal flats certified: n={n} all {count} pairs of single-test sets")


def check_obstructions():
    n = 4
    # xy + zw = 1 has six points and contains no plane.
    q = truth_mask(n, lambda x: ((x & 3 == 3) ^ (x & 12 == 12)))
    assert q.bit_count() == 6
    assert all(q & f != f for f in affine_flats(n, 2))
    # For n=2, K=1, s=3, a balanced bit disperses, but singleton flats do not.
    assert all(mask.bit_count() < 3 or minority(mask, 0b1100, 0b1111) >= 1
               for mask in range(16))
    # A sixteen-variable T^8 test using all 3^8 satisfying words.
    p = 8
    counts = [0] * (p + 1)
    for word in product((0, 1, 2), repeat=p):
        # 01 means the distinguished first factor is 1, leaving a singleton.
        dim = sum(pair != 1 for pair in word)
        counts[dim] += 1
    assert counts == [comb(p, d) * 2**d for d in range(p + 1)]
    assert sum(counts) == 3**p
    print(f"reachable T^{p} rank-cell counts by dimension: {counts}")


if __name__ == "__main__":
    for arity, budget in [(1, 1), (2, 1), (3, 2), (4, 2), (5, 1)]:
        check_majority(arity, budget)
    for arity in (2, 3, 4, 5):
        check_rank_two(arity)
    check_three_orientations(3, two_tests=True)
    check_three_orientations(4, two_tests=False)
    check_obstructions()
    print("all checks passed")
