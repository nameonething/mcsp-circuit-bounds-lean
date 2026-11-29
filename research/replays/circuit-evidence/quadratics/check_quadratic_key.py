"""Exhaustive small-field check for select_quadratic_key.md. Standard library only."""

from collections import Counter
from functools import reduce
from itertools import combinations, product
from math import ceil, log2
from operator import xor


M = 10
Q = 1 << M
MODULUS = 0x409  # X^10 + X^3 + 1


def field_tables():
    powers = []
    value = 1
    for _ in range(Q - 1):
        powers.append(value)
        value <<= 1
        if value & Q:
            value ^= MODULUS
    assert value == 1 and len(set(powers)) == Q - 1
    logarithms = [0] * Q
    for i, power in enumerate(powers):
        logarithms[power] = i
    return powers + powers, logarithms


EXP, LOG = field_tables()


def mul(a, b):
    return EXP[LOG[a] + LOG[b]] if a and b else 0


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def remainder(p, modulus):
    p = trim(p.copy())
    inv_lead = EXP[Q - 1 - LOG[modulus[-1]]]
    while len(p) >= len(modulus):
        shift = len(p) - len(modulus)
        factor = mul(p[-1], inv_lead)
        for j, coeff in enumerate(modulus):
            p[shift + j] ^= mul(factor, coeff)
        trim(p)
    return p


def gcd_degree(p, q):
    while q:
        p, q = q, remainder(p, q)
    return len(p) - 1


def linearized_step(value, coefficient):
    return mul(value, value ^ coefficient)


def prefix_root_count(g_mask, base, free):
    """Count g-roots in base + span(1,...,2^(free-1)) by the polynomial GCD."""
    if g_mask == 1:
        return 0
    g = [(g_mask >> j) & 1 for j in range(g_mask.bit_length())]
    reduced = remainder([0, 1], g)
    evaluations = [1 << i for i in range(free)] + [base]
    for i in range(free):
        coefficient = evaluations[i]
        squared = [0] * max(1, 2 * len(reduced))
        for j, value in enumerate(reduced):
            squared[2 * j] ^= mul(value, value)
            squared[j] ^= mul(value, coefficient)
        reduced = remainder(squared, g)
        for j in range(i + 1, len(evaluations)):
            evaluations[j] = linearized_step(evaluations[j], coefficient)
    if not reduced:
        reduced = [0]
    reduced[0] ^= evaluations[-1]
    return gcd_degree(g, trim(reduced))


def row_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            high = row.bit_length() - 1
            if high not in pivots:
                pivots[high] = row
                break
            row ^= pivots[high]
    return len(pivots)


def solve_count(masked_rows, target, free):
    """Number of binary solutions after fixing some key coordinates."""
    pivots = {}
    for row, bit in zip(masked_rows, target):
        while row:
            high = row.bit_length() - 1
            if high not in pivots:
                pivots[high] = (row, bit)
                break
            pivot_row, pivot_bit = pivots[high]
            row ^= pivot_row
            bit ^= pivot_bit
        else:
            if bit:
                return 0
    return 1 << (free - len(pivots))


def fixture():
    n = 4
    degree = 2
    width = 6
    rows = [sum(1 << j for j in range(1 << n)
                if (x & j) == j and j.bit_count() <= degree)
            for x in range(1 << n)]
    systems = [tuple(x for x in range(1 << n) if (x & mask) != mask)
               for mask in (3, 12)]
    batches = []
    subset_count = 0
    for points in systems:
        v = len(points)
        for mask in range(1 << v):
            selected = [rows[x] for i, x in enumerate(points) if (mask >> i) & 1]
            assert len(selected) * width <= v * min(width, row_rank(selected))
            subset_count += 1
        # This fixture admits two disjoint independent parts. Repeating each
        # six times gives the required v batches and equal multiplicity.
        unique = [points[i:i + width] for i in range(0, v, width)]
        assert all(row_rank(rows[x] for x in b) == width for b in unique)
        full = unique * width
        assert len(full) == v
        assert Counter(x for b in full for x in b) == Counter({x: width for x in points})
        batches.extend(unique)
    return rows, systems, sorted(set(batches)), subset_count


def xor_selected(values, mask):
    return reduce(xor, (v for i, v in enumerate(values) if (mask >> i) & 1), 0)


def specialized_rows(formal_rows):
    sketches = []
    power_vectors = []
    for alpha in range(Q):
        powers = [1]
        for _ in range(1, 16):
            powers.append(mul(powers[-1], alpha))
        power_vectors.append(powers)
        sketches.append([xor_selected(powers, row) for row in formal_rows])
    return sketches, power_vectors


def fix_bits(branch_count, brute):
    base = 0
    previous = sum(brute)
    for free in reversed(range(M)):
        jump = 1 << free
        counts = []
        for child in (base, base + jump):
            count = branch_count(child, free)
            assert count == sum(brute[child:child + jump])
            counts.append(count)
        assert sum(counts) == previous
        selected = int(counts[1] < counts[0])
        base += selected * jump
        previous = counts[selected]
    assert previous == 0
    return base


def cover_threshold(degree, width):
    rank = 0
    threshold = 0
    size = 0
    while rank < width:
        rank += size.bit_count() <= degree
        size += 1
        if rank < width:
            threshold = max(threshold, (width * size + rank - 1) // rank)
    return size, max(size, threshold)


def check_thresholds():
    cube = range(8)
    checks = 0
    for degree in range(4):
        formal = [sum(1 << j for j in cube if (j & x) == j and j.bit_count() <= degree)
                  for x in cube]
        ranks = [row_rank(formal[x] for x in cube if (mask >> x) & 1)
                 for mask in range(256)]
        for size in range(1, 9):
            predicted = sum(j.bit_count() <= degree for j in range(size))
            assert min(ranks[m] for m in range(256) if m.bit_count() == size) == predicted
        for width in range(1, ranks[-1] + 1):
            _, threshold = cover_threshold(degree, width)
            all_pass = [True] * 9
            for v in range(1, 256):
                size = v.bit_count()
                subset = v
                while subset:
                    if width * subset.bit_count() > size * min(width, ranks[subset]):
                        all_pass[size] = False
                    checks += 1
                    subset = (subset - 1) & v
            assert all_pass[1:] == [size >= threshold for size in range(1, 9)]
    print(f"{checks:,} complete-cube tests of the sharp universal batch threshold")
    n, L, degree = 24, 3750, 9
    for rho, expected in [(1 / 16, (5698, 5799, 5811)), (1 / 3, (46216, 56378, 56388))]:
        entropy = -rho * log2(rho) - (1 - rho) * log2(1 - rho)
        width = ceil((L + n + 2) / (1 - entropy))
        assert (width, *cover_threshold(degree, width)) == expected
    full_width = 16 * (L + 2)
    assert (full_width, *cover_threshold(degree, full_width)) == (60032, 76296, 77687)
    print("At n=24 the exact support cutoffs are 5,811, 56,388, and 77,687")


def check_moment():
    width = 12
    order = 4
    points = tuple(x for x in range(16) if (x & 3) != 3)
    formal = [sum(1 << j for j in range(16) if (j & x) == j and j.bit_count() <= 3)
              for x in points]
    assert len(points) == width > M and row_rank(formal) == width
    weights = [1] + [0] * (order + 1)
    for _ in range(order):
        weights = [h * (weights[h - 1] if h else 0) + (width - h) * weights[h + 1]
                   for h in range(order + 1)] + [0]
    direct_weights = Counter()
    for ordered in product(range(width), repeat=order):
        mask = reduce(xor, (1 << i for i in ordered), 0)
        direct_weights[mask] += 1
    terms = []
    for size in range(order + 1):
        for subset in combinations(range(width), size):
            mask = sum(1 << i for i in subset)
            assert direct_weights[mask] == weights[size]
            if weights[size]:
                g = xor_selected(formal, mask)
                assert g or mask == 0
                terms.append((g, weights[size]))
    sketches, powers = specialized_rows(formal)
    direct_alpha = []
    for rows in sketches:
        total = 0
        for beta in range(Q):
            count = sum((row & beta).bit_count() % 2 for row in rows)
            total += (width - 2 * count) ** order
        direct_alpha.append(total)
    alpha = 0
    checks = 0
    for free in reversed(range(M)):
        jump = 1 << free
        children = []
        for base in (alpha, alpha + jump):
            symbolic = sum(weight * (prefix_root_count(g, base, free) if g else jump)
                           for g, weight in terms)
            assert Q * symbolic == sum(direct_alpha[base:base + jump])
            children.append(symbolic)
            checks += 1
        alpha += (children[1] < children[0]) * jump
    direct_beta = [(width - 2 * sum((row & beta).bit_count() % 2 for row in sketches[alpha]))
                   ** order for beta in range(Q)]
    represented = [(xor_selected(powers[alpha], g), w) for g, w in terms]
    beta = 0
    for free in reversed(range(M)):
        jump = 1 << free
        children = []
        for base in (beta, beta + jump):
            signed_sum = sum(w * (-1) ** ((g & base).bit_count() % 2)
                             for g, w in represented if not (g & (jump - 1)))
            assert jump * signed_sum == sum(direct_beta[base:base + jump])
            children.append(signed_sum)
            checks += 1
        beta += (children[1] < children[0]) * jump
    assert direct_beta[beta] == 0
    print(f"{width ** order:,} moment tuple parities, {len(terms):,} nonzero Fourier terms")
    print(f"{checks} moment branch sums against all {Q * Q:,} keys, "
          f"with {width} formal rows and only {M} field coordinates")


def main():
    check_thresholds()
    rows, systems, batches, subset_count = fixture()
    sketches, powers = specialized_rows(rows)
    width = len(batches[0])
    combinations = Counter()
    for batch in batches:
        v = [rows[x] for x in batch]
        for mask in range(1, 1 << width):
            combinations[xor_selected(v, mask)] += 1
    assert 0 not in combinations
    explicit_roots = {g: {a for a in range(Q) if xor_selected(powers[a], g) == 0}
                      for g in combinations}
    direct_alpha = [sum((1 << (width - row_rank(sketch[x] for x in b))) - 1
                        for b in batches) for sketch in sketches]
    assert 0 < sum(direct_alpha) < Q
    root_checks = 0

    def alpha_branch(base, free):
        nonlocal root_checks
        total = 0
        for g, multiplicity in combinations.items():
            symbolic = prefix_root_count(g, base, free)
            listed = sum(base <= root < base + (1 << free) for root in explicit_roots[g])
            assert symbolic == listed
            root_checks += 1
            total += multiplicity * symbolic
        return total

    alpha = fix_bits(alpha_branch, direct_alpha)
    specialized = sketches[alpha]
    assert all(row_rank(specialized[x] for x in b) == width for b in batches)
    bad_patterns = [y for y in range(1 << width)
                    if min(y.bit_count(), width - y.bit_count()) < 2]
    direct_beta = []
    for beta in range(Q):
        bits = [(beta & row).bit_count() % 2 for row in specialized]
        direct_beta.append(sum(sum(bits[x] for x in b) not in (2, 3, 4) for b in batches))
    assert 0 < sum(direct_beta) < Q
    linear_checks = 0

    def beta_branch(base, free):
        nonlocal linear_checks
        low = (1 << free) - 1
        total = 0
        for batch in batches:
            restricted = [specialized[x] & low for x in batch]
            fixed = [(specialized[x] & base).bit_count() % 2 for x in batch]
            for pattern in bad_patterns:
                target = [bit ^ ((pattern >> i) & 1) for i, bit in enumerate(fixed)]
                total += solve_count(restricted, target, free)
                linear_checks += 1
        return total

    beta = fix_bits(beta_branch, direct_beta)
    table = [(beta & row).bit_count() % 2 for row in specialized]
    shares = [(sum(table[x] == 0 for x in v), sum(table[x] == 1 for x in v))
              for v in systems]
    assert all(min(pair) >= 4 and sum(pair) == 12 for pair in shares)
    print(f"{subset_count:,} matroid density inequalities on two rank-two varieties")
    print(f"{len(batches)} distinct independent six-row batches, each repeated six times")
    print(f"{root_checks:,} symbolic-versus-direct affine root counts")
    print(f"{linear_checks:,} conditional linear pattern counts in 20 branch checks")
    print(f"Rank-failure and bad-batch initial sums {sum(direct_alpha)}/{Q}, "
          f"{sum(direct_beta)}/{Q}")
    print(f"Selected key ({alpha}, {beta}), final color counts {shares}")
    check_moment()


if __name__ == "__main__":
    main()
