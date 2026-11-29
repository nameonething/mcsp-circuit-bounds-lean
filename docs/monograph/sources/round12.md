[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `round12/`

- [`round12/extractor/check_implicit_seed.py`](#src-round12-extractor-check-implicit-seed-py)
- [`round12/ordinary/check_canonical_columns.py`](#src-round12-ordinary-check-canonical-columns-py)
- [`round12/records/check_global_seed.py`](#src-round12-records-check-global-seed-py)

<a id="src-round12-extractor-check-implicit-seed-py"></a>

<details>
<summary>round12/extractor/check_implicit_seed.py</summary>

<!-- master-source round12/extractor/check_implicit_seed.py c4eb70682bb694969f581a4bd9f3403a46ce319841d6597d7eff1d1b7fb19733 -->
~~~~~~~python
"""Run: python -B check_implicit_seed.py (standard library only)."""

from collections import Counter
from itertools import combinations, product
from math import comb


def field(m):
    return (1 << m) | (1 << (m // 2)) | 1


def mul(a, b, modulus):
    top = 1 << (modulus.bit_length() - 1)
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & top:
            a ^= modulus
    return out


def power(a, e, modulus):
    out = 1
    while e:
        if e & 1:
            out = mul(out, a, modulus)
        a = mul(a, a, modulus)
        e >>= 1
    return out


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a


def check_fields():
    for m in (2, 6, 18, 54):
        modulus = field(m)
        assert power(2, 1 << m, modulus) == 2
        for p in (2, 3):
            if m % p == 0:
                assert gcd(power(2, 1 << (m // p), modulus) ^ 2, modulus) == 1


def parity(a, b):
    return (a & b).bit_count() & 1


def sketch(x, n, d, alpha, modulus):
    e = [1] + [0] * d
    gamma = alpha
    for i in range(n):
        if (x >> i) & 1:
            for j in range(d, 0, -1):
                e[j] ^= mul(gamma, e[j - 1], modulus)
        gamma = mul(gamma, gamma, modulus)
    out = 0
    for value in e:
        out ^= value
    return out


def rank2_varieties(n):
    full = (1 << (1 << n)) - 1
    affine = [sum(parity(mask, (x << 1) | 1) << x for x in range(1 << n))
              for mask in range(1 << (n + 1))]
    tests = {full ^ ((a & b) ^ c) for a, b, c in product(affine, repeat=3)}
    sets = {full}
    for test in sorted(tests):
        sets |= {v & test for v in sets}
    return tests, sets


def run_tiny():
    n, m, d = 3, 6, 3
    q, modulus = 1 << m, field(m)
    table_freq = Counter()
    coefficient_freq = Counter()
    evaluations = 0
    for alpha in range(q):
        powers = [power(alpha, exponent, modulus) for exponent in range(1 << n)]
        for degree in range(d + 1):
            for x in range(1 << n):
                direct = 0
                for mask, value in enumerate(powers):
                    if mask & x == mask and mask.bit_count() <= degree:
                        direct ^= value
                assert sketch(x, n, degree, alpha, modulus) == direct
                evaluations += 1
        row_sketches = [sketch(x, n, d, alpha, modulus) for x in range(1 << n)]
        for beta in range(q):
            table = sum(parity(beta, row) << i for i, row in enumerate(row_sketches))
            coeff = sum(parity(beta, value) << i for i, value in enumerate(powers))
            table_freq[table] += 1
            coefficient_freq[coeff] += 1
    max_bias = 0
    for char in range(1, 1 << (1 << n)):
        numerator = sum((1 - 2 * parity(c, char)) * t for c, t in coefficient_freq.items())
        assert abs(numerator) <= q * ((1 << n) - 1)
        max_bias = max(max_bias, abs(numerator))
    tests, varieties = rank2_varieties(n)
    assert len(tests) == 128 and len(varieties) == 248
    all_large = [v for v in varieties if v.bit_count() >= 5]
    passing = 0
    for table, count in table_freq.items():
        good = all(16 * min((v & table).bit_count(), (v & ~table).bit_count())
                   >= v.bit_count() for v in all_large)
        assert good == (table.bit_count() == 4)
        passing += good * count
    assert 0 < passing < q * q
    print(f"{evaluations} dynamic programs matched explicit monomial evaluation.")
    print(f"All 255 coefficient characters checked; maximum bias {max_bias}/{q*q}.")
    print(f"{len(tests)} single zero sets, {len(varieties)} varieties, {len(all_large)} of size >=5.")
    print(f"{passing}/{q*q} tiny keys met the minority bound on all large varieties.")


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def check_rank():
    checked = 0
    n = 4
    for k in (1, 2, 3, 4):
        d = (k + 1) // 2
        monomials = [u for u in range(1 << n) if u.bit_count() <= d]
        rows = [sum(int((x & u) == u) << j for j, u in enumerate(monomials))
                for x in range(1 << n)]
        bound = sum(comb(k, j) for j in range(d + 1))
        minimum = min(rank(a) for a in combinations(rows, 1 << k))
        assert minimum == bound
        checked += comb(1 << n, 1 << k)
    print(f"Sharp sampled-degree Hilbert bound on all {checked} four-input power-size subsets.")


def concrete_parameters(n):
    K = (102 * n + 50 + 49) // 50
    L = 3 * (n + 1) * K
    r = 16 * (L + 2)
    s = 8 * r
    k = (s // 2).bit_length() - 1
    d = (k + 1) // 2
    m = 2
    while m < r + n:
        m *= 3
    assert s <= 1 << n and sum(comb(k, i) for i in range(d + 1)) >= r
    assert m < 3 * (n + r) and L + 3 - 3 * r // 16 == -2 * L - 3
    print(f"n={n}, K={K}, s={s}, d={d}, {2*m} key bits, failure <=2^(-{2*L+3}).")


if __name__ == "__main__":
    check_fields()
    run_tiny()
    check_rank()
    concrete_parameters(24)
~~~~~~~

</details>

<a id="src-round12-ordinary-check-canonical-columns-py"></a>

<details>
<summary>round12/ordinary/check_canonical_columns.py</summary>

<!-- master-source round12/ordinary/check_canonical_columns.py aab1b559a7856e167c3212b0d13d806361abfdf69abca69d1516fb6b86cdba96 -->
~~~~~~~python
"""Finite replays for the ordinary-table and hidden-wiring results. Standard library only."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def check_rom(words, b, low_bits, group_size):
    # Every integer is one wire, represented by its truth-table bit mask.
    high_count = 1 << (b - low_bits)
    low_count = 1 << low_bits
    low_mins = [sum(1 << x for x in range(1 << b) if x % low_count == z) for z in range(low_count)]
    high_mins = [sum(1 << x for x in range(1 << b) if x // low_count == y) for y in range(high_count)]
    blocks = []
    for start in range(0, low_count, group_size):
        end = min(start + group_size, low_count)
        dictionary = [0]
        for pos in range(start, end):
            dictionary += [entry | low_mins[pos] for entry in dictionary]
        blocks.append((start, end, dictionary))
    for word in words:
        output = 0
        for y, selected in enumerate(high_mins):
            subtable = 0
            for start, end, dictionary in blocks:
                offset = y * low_count + start
                digit = (word >> offset) & ((1 << (end-start))-1)
                subtable |= dictionary[digit]
            output |= subtable & selected
        assert output == word


def all_affine_maps():
    return [[c ^ (a if i & 1 else 0) ^ (b if i & 2 else 0) for i in range(4)]
            for a, b, c in product(range(8), repeat=3)]


def check_affine_cover():
    maps = all_affine_maps()
    for i in range(4):
        for j in range(i):
            assert set(Counter((h[i], h[j]) for h in maps).values()) == {8}
    checked = 0
    for mask in range(256):
        size = mask.bit_count()
        if size < 4:
            continue
        missing = sum(not any((mask >> cell) & 1 for cell in h) for h in maps)
        assert Fraction(missing, len(maps)) <= Fraction(8, 4 * size)
        checked += 1
    return checked


def check_group():
    p, modulus, g = 5, 11, 3
    assert len({pow(g, a, modulus) for a in range(p)}) == p
    cases = 0
    for a, b, c in product(range(p), repeat=3):
        counts = Counter()
        for x, y in product(range(p), repeat=2):
            first = (pow(g, x, modulus) * pow(pow(g, a, modulus), y, modulus)) % modulus
            second = (pow(pow(g, b, modulus), x, modulus) * pow(pow(g, c, modulus), y, modulus)) % modulus
            counts[first, second] += 1
            if c == a * b % p:
                t = (x + a*y) % p
                assert (first, second) == (pow(g, t, modulus), pow(pow(g, b, modulus), t, modulus))
        assert len(counts) == (p if c == a * b % p else p * p)
        assert len(set(counts.values())) == 1
        cases += 1
    return cases


def binary_rank(rows):
    pivots = {}
    for w in rows:
        while w:
            k = w.bit_length() - 1
            if k not in pivots:
                pivots[k] = w
                break
            w ^= pivots[k]
    return len(pivots)


def check_rank():
    for rows in product(range(8), repeat=3):
        cols = [sum(((row & key).bit_count() % 2) << j for j, row in enumerate(rows)) for key in range(8)]
        tables = Counter(product(cols, repeat=2))
        assert len(tables) == 1 << (2 * binary_rank(rows))
        assert len(set(tables.values())) == 1
    return 512


def check_lists(rng):
    checked = 0
    options = (set(), {0}, {1})
    for table in product(range(2), repeat=4):
        col = Fraction(sum(c*c for c in Counter(table).values()), 16)
        for l0 in product(options, repeat=2):
            for l1 in product(options, repeat=2):
                p = Fraction(sum(t in l0[i & 1] and t in l1[i >> 1] for i, t in enumerate(table)), 4)
                assert col >= p ** 3
                checked += 1
    triangle = ((0,1), (1,2), (2,0))
    for _ in range(400):
        table = [rng.randrange(4) for _ in range(8)]
        cols = Fraction(sum(c*c for c in Counter(table).values()), 64)
        lists = [[{x for x in range(4) if rng.randrange(2)} for _ in range(4)] for _ in range(3)]
        sizes = [max(1, max(map(len, item))) for item in lists]
        def value(tape, coords):
            return ((tape >> coords[0]) & 1) | (((tape >> coords[1]) & 1) << 1)
        p = Fraction(sum(all(t in lists[j][value(i, pos)] for j, pos in enumerate(triangle))
                         for i, t in enumerate(table)), 8)
        assert cols * sizes[0] * sizes[1] * sizes[2] >= p ** 4
        # The first two views share one linear coordinate. Their private bits are independent.
        p2 = Fraction(sum(t in lists[0][value(i, triangle[0])] and t in lists[1][value(i, triangle[1])]
                          for i, t in enumerate(table)), 8)
        assert 2 * cols * sizes[0] * sizes[1] >= p2 ** 3
        checked += 2
    return checked


if __name__ == '__main__':
    rng = Random(73292)
    for pair in product(range(16), repeat=2):
        check_rom(pair, 2, 1, 1)
    for _ in range(128):
        check_rom([rng.getrandbits(32) for _ in range(7)], 5, 3, 3)
    print('384 shared-address multi-output ROMs matched all outputs.')
    print(f'{check_affine_cover()} affine preimage hitting bounds passed, with pairwise independence checked.')
    print(f'{check_group()} discrete-log matrix triples passed complete column and decoder checks.')
    print(f'{check_rank()} binary matrices passed the two-layer rank and uniformity counts.')
    print(f'{check_lists(rng)} disjoint, overlapping, or common-linear-view collision bounds passed.')
~~~~~~~

</details>

<a id="src-round12-records-check-global-seed-py"></a>

<details>
<summary>round12/records/check_global_seed.py</summary>

<!-- master-source round12/records/check_global_seed.py 56a62ac1c645dbb244ab1cd2d5251ec3c4ab9e58379e2d2decbc2e4857583a1d -->
~~~~~~~python
from itertools import combinations, product

dictionary = range(4)
easy_sets = [frozenset(pair) for pair in combinations(dictionary, 2)]
tuples = list(product(dictionary, repeat=4))
events = {easy: {i for i, words in enumerate(tuples) if set(words) <= easy}
          for easy in easy_sets}
families = tests = max_bad = 0
for easy in product(easy_sets, repeat=3):
    for source_mask in range(8):
        no_inputs = [x for x in range(3) if source_mask >> x & 1]
        failed = set().union(*(events[easy[x]] for x in no_inputs))
        for i, words in enumerate(tuples):
            witness_exists = any(all(word in easy[x] for word in words)
                                 for x in no_inputs)
            assert witness_exists == (i in failed)
        # Each NO input obstructs (2/4)^4 of the 256 choices.
        assert 16 * len(failed) <= len(no_inputs) * len(tuples)
        max_bad = max(max_bad, len(failed))
        families += 1
        tests += len(tuples)
print("families, tuple tests, maximum globally bad tuples out of 256")
print(families, tests, max_bad)
~~~~~~~

</details>
