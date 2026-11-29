[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `round7/`

- [`round7/capacity/check_capacity.py`](#src-round7-capacity-check-capacity-py)
- [`round7/quadratic/check_quadratic.py`](#src-round7-quadratic-check-quadratic-py)
- [`round7/quadratic/quad_counterexample_cnf.py`](#src-round7-quadratic-quad-counterexample-cnf-py)

<a id="src-round7-capacity-check-capacity-py"></a>

<details>
<summary>round7/capacity/check_capacity.py</summary>

<!-- master-source round7/capacity/check_capacity.py cc54982a7d22a8bb5b3ee291976c3c261719557cc3e3dab5c4ef9f7eef08fb56 -->
~~~~~~~python
"""Exact finite checks for incident-record recovery and vertex-cover recovery."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def covers(vertices, edges):
    return [c for c in subsets(vertices) if all(any(v in edge for v in c) for edge in edges)]


def local_support_fits(records, edges, key_bits):
    # Necessity and sufficiency: independently index the different incident tuples at each party.
    for v, b in enumerate(key_bits):
        incident = [i for i, e in enumerate(edges) if v in e]
        patterns = {tuple(y[i] for i in incident) for y in records}
        if len(patterns) > 1 << b:
            return False
    return True


def triangle():
    vertices = (0, 1, 2)
    edges = ((0, 1), (1, 2), (0, 2))
    authorize = covers(vertices, edges)
    binary = tuple(product(range(2), repeat=3))
    all_supports = [set(s) for s in subsets(binary) if s]
    local = [s for s in all_supports if local_support_fits(s, edges, [1] * 3)]
    assert len(all_supports) == 255 and len(local) == 36 and max(map(len, local)) == 2

    # Pick one joint key word per file. Every cover must distinguish all chosen words.
    pooled = [s for s in all_supports
              if all(len({tuple(x[v] for v in c) for x in s}) == len(s) for c in authorize)]
    maximal = [s for s in pooled if len(s) == 4]
    assert max(map(len, pooled)) == 4 and len(maximal) == 2
    assert {w for w in binary if sum(w) % 2 == 0} in maximal
    for u, v in product(range(2), repeat=2):
        keys, records = (u, v, u ^ v), (u, v, u ^ v)
        for c in authorize:
            hits = [(a, b, a ^ b) for a, b in product(range(2), repeat=2)
                    if all((a, b, a ^ b)[i] == keys[i] for i in c)]
            assert hits == [records]

    # At scale 2, one independent bit per record with an unused zero bit.
    scale2 = {tuple(2 * bit for bit in w) for w in binary}
    assert len(scale2) == 8 and local_support_fits(scale2, edges, [2] * 3)
    assert all(0 <= y < 4 for w in scale2 for y in w)
    packing = []
    for t in (1, 2):
        options = [rates for rates in product(range(t + 1), repeat=3)
                   if all(sum(rates[i] for i, e in enumerate(edges) if v in e) <= t for v in vertices)]
        packing.append(max(map(sum, options)))
    assert packing == [1, 3]
    print('Triangle: all 255 binary record supports checked; 36 allow local recovery, max support 2. '
          'All 255 nonempty joint-key codebooks checked for cover recovery; max 4, attained by two codes. '
          'Scale-two local code recovers 3 independent bits in 8 states.')


def multiply(a, b, modulus):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
    while value.bit_length() >= modulus.bit_length():
        value ^= modulus << (value.bit_length() - modulus.bit_length())
    return value


def evaluate(poly, a, modulus):
    result = 0
    for coefficient in reversed(poly):
        result = multiply(result, a, modulus) ^ coefficient
    return result


def rs_test(b, edges, lengths, q, modulus):
    family = covers(range(len(b)), edges)
    k = min(sum(b[v] for v in c) for c in family)
    L = min(k, sum(lengths))
    assert q >= sum(b) and q == 1 << (modulus.bit_length() - 1)
    selectors = []
    for c in family:
        selectors.append(tuple(i for v in c for i in range(sum(b[:v]), sum(b[:v + 1])))[:L])
    dictionaries = [dict() for _ in family]
    for file in product(range(q), repeat=L):
        record_stream = file + (0,) * (sum(lengths) - L)
        records = tuple(record_stream[sum(lengths[:i]):sum(lengths[:i + 1])] for i in range(len(edges)))
        assert sum(records, ())[:L] == file
        evaluations = tuple(evaluate(file, a, modulus) for a in range(sum(b)))
        for selector, decode in zip(selectors, dictionaries):
            view = tuple(evaluations[i] for i in selector)
            assert view not in decode
            decode[view] = records
    assert all(len(decode) == q ** L for decode in dictionaries)
    return k, L, len(family), q ** L * len(family)


def complete_hypergraphs():
    for r in range(2, 7):
        n = 2 * r - 1
        edges = tuple(combinations(range(n), r))
        degree = comb(n - 1, r - 1)
        local_rate = Fraction(len(edges), degree)
        global_rate = min(map(len, covers(range(n), edges)))
        assert local_rate == Fraction(n, r) and global_rate == r
        assert Fraction(global_rate, local_rate) == Fraction(r * r, 2 * r - 1)
        assert all(sum(v in e for e in edges) == degree for v in range(n))
    examples = [
        ((1, 1, 1), ((0, 1), (1, 2), (0, 2)), (1, 1, 1), 4, 0b111),
        ((1,) * 5, tuple(combinations(range(5), 3)), (1,) * 10, 8, 0b1011),
        ((2, 1, 0, 2), ((0, 1), (0, 2), (1, 3), (2, 3)), (1, 0, 0, 0), 8, 0b1011),
        ((0, 0), ((0, 1),), (1,), 2, 0b11),
    ]
    results = [rs_test(*e) for e in examples]
    assert results == [(2, 2, 4, 64), (3, 3, 16, 8192), (1, 1, 7, 56), (0, 0, 3, 3)], results
    # A separate record-limited instance, with k=2 but L=1.
    limited = rs_test((1, 1, 1), ((0, 1), (1, 2), (0, 2)), (1, 0, 0), 4, 0b111)
    assert limited == (2, 1, 4, 16)
    print('Complete r-uniform families r=2..6: exact fractional rate and all vertex covers checked. '
          f'Five Reed-Solomon cases: {sum(x[-1] for x in [*results, limited]):,} file/cover reconstructions, '
          'including the record cap and zero rate.')


if __name__ == '__main__':
    triangle()
    complete_hypergraphs()
~~~~~~~

</details>

<a id="src-round7-quadratic-check-quadratic-py"></a>

<details>
<summary>round7/quadratic/check_quadratic.py</summary>

<!-- master-source round7/quadratic/check_quadratic.py 2968705757e44653d5c75ab11aa4388d6f19d114fae060b3d8ee20b69e2577b6 -->
~~~~~~~python
"""Check the closure amplification and the distinction between a fixed test suite and all systems."""

from itertools import combinations
from math import comb


def features(n):
    pairs = list(combinations(range(n), 2))
    return [1 | (x << 1) | sum(((x >> i) & (x >> j) & 1) << (1 + n + h)
                               for h, (i, j) in enumerate(pairs)) for x in range(1 << n)]


def bit_positions(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask ^= first


def reduce(v, basis):
    while v and basis[v.bit_length() - 1]:
        v ^= basis[v.bit_length() - 1]
    return v


def independent(mask, rows, stop=None):
    basis = [0] * max(rows).bit_length()
    chosen = 0
    for x in bit_positions(mask):
        v = reduce(rows[x], basis)
        if v:
            basis[v.bit_length() - 1] = v
            chosen |= 1 << x
            if stop is not None and chosen.bit_count() == stop:
                break
    return chosen, basis


def dim2(k):
    return 1 + k + comb(k, 2)


def check_closure():
    rows = features(4)
    mask_all = (1 << 16) - 1
    closed = []
    closures = []
    for points in range(1 << 16):
        chosen, basis = independent(points, rows)
        hull = sum(1 << x for x, word in enumerate(rows) if not reduce(word, basis))
        assert hull & points == points
        if points:
            assert chosen.bit_count() >= dim2(points.bit_count().bit_length() - 1)
        closures.append(hull)
        if hull == points:
            closed.append(points)
    assert len(closed) == 43192
    table = 0x017f
    s = 1 + max(v.bit_count() for v in closed if not v & table or not v & (mask_all ^ table))
    max_out = 0
    for v in closed:
        for color in (table, mask_all ^ table):
            a = v & color
            missed = v & ~closures[a]
            max_out = max(max_out, missed.bit_count())
            assert missed.bit_count() <= 2 * (s - 1)
            retained = v.bit_count() - 2 * (s - 1)
            if retained > 0:
                assert a.bit_count() >= dim2(retained.bit_length() - 1)
    print(f'Four bits: {len(closures):,} subsets and {len(closed):,} closed sets; '
          f'table {table:#06x} first disperser threshold {s}, maximum outside a color closure {max_out}.')


def check_projection():
    # Every subset of F2^2 is a quadratic zero set. Test all clean-bucket choices
    # after projecting every colored legal F2^3 variety to two bits.
    rows = features(3)
    whole = (1 << 8) - 1
    legal = set()
    for v in range(1 << 8):
        _, basis = independent(v, rows)
        if all(bool(v & (1 << x)) == (reduce(word, basis) == 0) for x, word in enumerate(rows)):
            legal.add(v)
    maps = []
    for first in range(8):
        for second in range(8):
            fibers = [0] * 4
            for x in range(8):
                index = ((x & first).bit_count() & 1) + 2 * ((x & second).bit_count() & 1)
                fibers[index] |= 1 << x
            maps.append(fibers)
    count = pulls = 0
    for v in sorted(legal - {0}):
        best = min(maps, key=lambda fibers: sum((fiber & v) == 0 for fiber in fibers))
        empty = sum((fiber & v) == 0 for fiber in best)
        assert empty * v.bit_count() <= 16
        minority = v
        while True:
            clean = sum((1 << i) for i, f in enumerate(best) if f & v and not f & minority)
            assert clean.bit_count() >= 4 - empty - minority.bit_count()
            w = clean
            while True:
                lifted = v & sum(best[i] for i in bit_positions(w))
                assert lifted in legal and not lifted & minority and lifted.bit_count() >= w.bit_count()
                pulls += 1
                if not w:
                    break
                w = (w - 1) & clean
            count += 1
            if not minority:
                break
            minority = (minority - 1) & v
    print(f'Three-to-two-bit affine projection: {count:,} colored legal source varieties, '
          f'{pulls:,} clean-bucket pullbacks, all legal and all of the asserted color and size.')


def remainder(p, modulus):
    while p and p.bit_length() >= modulus.bit_length():
        p ^= modulus << (p.bit_length() - modulus.bit_length())
    return p


def field(m):
    for p in range((1 << m) + 1, 2 << m, 2):
        if all(remainder(p, d) for j in range(1, m // 2 + 1)
               for d in range(1 << j, 2 << j)):
            return p
    raise AssertionError('No irreducible modulus')


def multiply(a, b, modulus):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return remainder(out, modulus)


def small_bias_coefficients(D, r):
    m = 1
    while ((D + m - 1) // m - 1) * (1 << r) > 1 << m:
        m += 1
    modulus = field(m)
    q = 1 << m
    for alpha in range(q):
        # A packed coefficient mask v represents a polynomial over F_q, with its
        # m-bit chunks as coefficients. Compute the value on each binary unit.
        cols = []
        power = 1
        for j in range(D):
            if j and j % m == 0:
                power = multiply(power, alpha, modulus)
            cols.append(multiply(power, 1 << (j % m), modulus))
        translate = [sum(((value >> j) & 1) << i for i, value in enumerate(cols)) for j in range(m)]
        coefficients = [0]
        for unit in translate:
            coefficients += [mask ^ unit for mask in coefficients]
        for beta, mask in enumerate(coefficients):
            yield alpha, beta, mask


def test_list():
    n, s, r = 6, 20, 5
    rows = features(n)
    D = dim2(n)
    whole = (1 << len(rows)) - 1

    def table(coeff):
        return sum(((word & coeff).bit_count() & 1) << x for x, word in enumerate(rows))

    # Fix these systems independently of the seed. Both fibers of each linear form,
    # all one- and two-monomial checks, and two-equation products of the first checks.
    tests = {whole}
    for linear in range(1, 1 << n):
        word = table(linear << 1)
        tests.update((word, whole ^ word))
    checks = [table(1 << i) for i in range(1, D)]
    for left, right in combinations(checks, 2):
        word = left ^ right
        tests.update((word, whole ^ word, left & right, left & ~right,
                      ~left & right, whole & ~left & ~right))
    tests = sorted(v for v in tests if v.bit_count() >= s)
    k = (s // 2).bit_length() - 1
    assert r <= dim2(k)
    for v in tests:
        remain = v
        while remain.bit_count() >= 1 << k:
            chosen, _ = independent(remain, rows, r)
            assert chosen.bit_count() == r
            remain ^= chosen
        assert 2 * (v ^ remain).bit_count() >= v.bit_count()

    example = None
    passes = seeds = 0
    for a, b, coeff in small_bias_coefficients(D, r):
        seeds += 1
        qtable = table(coeff)
        majority = qtable if qtable.bit_count() >= len(rows) // 2 else whole ^ qtable
        assert majority.bit_count() >= s and (majority & qtable) in (0, majority)
        if all(16 * min((v & qtable).bit_count(), (v & ~qtable).bit_count()) >= v.bit_count()
               for v in tests):
            passes += 1
            if example is None:
                example = (a, b, coeff, majority.bit_count())
    assert passes > 0 and example is not None
    a, b, c, size = example
    print(f'Six bits: {passes:,} of {seeds:,} seeds achieve both 1/16 shares on all '
          f'{len(tests)} predeclared legal sets of size ≥{s}. First seed ({a},{b}), '
          f'quadratic coefficient mask {c:#x}, monochromatic one-equation fiber of size {size}.')


def arithmetic():
    n, s = 1024, 1024 ** 3
    k = (s // 2).bit_length() - 1
    r = dim2(k)
    # Exact integer version of 8*2^(-(3/16)*r) times 2^J_exponent < 1.
    exponent = max(j for j in range(r) if 16 * (3 + j) < 3 * r)
    assert (k, r, exponent) == (29, 436, 78)
    print(f'n={n}, s=n³: the conservative bound guarantees every fixed suite of '
          f'2^{exponent} tests has a common strongly splitting quadratic.')


if __name__ == '__main__':
    check_closure()
    check_projection()
    test_list()
    arithmetic()
~~~~~~~

</details>

<a id="src-round7-quadratic-quad-counterexample-cnf-py"></a>

<details>
<summary>round7/quadratic/quad_counterexample_cnf.py</summary>

<!-- master-source round7/quadratic/quad_counterexample_cnf.py 11285fad360641038de3f0ef3413e7f253a21714d436c00c533bbbdcc81e6467 -->
~~~~~~~python
"""Emit two DIMACS counterexample CNFs for the finite binary quadratic count-extractor predicate."""

from __future__ import annotations

import argparse
from io import StringIO
from itertools import combinations, product
from pathlib import Path


def monomials(n):
    """Square-free coefficient order: 1, x_i in order, then x_i*x_j for i<j."""
    return [0] + [1 << i for i in range(n)] + [
        (1 << i) | (1 << j) for i, j in combinations(range(n), 2)
    ]


class CircuitCNF:
    """Each non-input DIMACS variable has a unique value given the coefficient bits."""

    def __init__(self, input_count):
        self.input_count = input_count
        self.true = input_count + 1
        self.gates = []
        self.required = []

    @property
    def variables(self):
        return self.true + len(self.gates)

    def gate(self, op, a, b):
        if op == "and":
            if a == b or b == self.true:
                return a
            if a == self.true:
                return b
            if a == -b or a == -self.true or b == -self.true:
                return -self.true
        elif op == "xor":
            if a == b:
                return -self.true
            if a == -b:
                return self.true
            if abs(a) == self.true:
                return -b if a == self.true else b
            if abs(b) == self.true:
                return -a if b == self.true else a
        else:
            raise ValueError(f"Unknown operation {op}")
        self.gates.append((op, a, b))
        return self.variables

    def count(self, flags):
        """Little-endian binary sum, retaining the bit needed when all flags are one."""
        total = [-self.true] * len(flags).bit_length()
        for flag in flags:
            carry = flag
            for j, old in enumerate(total):
                total[j] = self.gate("xor", old, carry)
                if j + 1 < len(total):
                    carry = self.gate("and", old, carry)
        return total

    def at_least(self, flags, threshold):
        if threshold == 0:
            return self.true
        if threshold > len(flags):
            return -self.true
        comparison = self.true
        # When the next bit of the bound is zero, that bit being one suffices.
        for j, bit in enumerate(self.count(flags)):
            if threshold >> j & 1:
                comparison = self.gate("and", bit, comparison)
            else:
                comparison = -self.gate("and", -bit, -comparison)
        return comparison

    def clauses(self):
        yield (self.true,)
        for out, (op, a, b) in enumerate(self.gates, self.true + 1):
            if op == "and":
                yield (-out, a)
                yield (-out, b)
                yield (out, -a, -b)
            else:
                yield (a, b, -out)
                yield (-a, -b, -out)
                yield (a, -b, out)
                yield (-a, b, out)
        for lit in self.required:
            yield (lit,)

    def write(self, stream, description):
        clause_count = 1 + len(self.required) + sum(3 if op == "and" else 4 for op, _, _ in self.gates)
        stream.write(f"c {description}\n")
        stream.write("c first variables: equation-major, constant, singles, lexicographic i<j pairs\n")
        stream.write(f"p cnf {self.variables} {clause_count}\n")
        for clause in self.clauses():
            stream.write(" ".join(map(str, clause)) + " 0\n")

    def extend(self, coeff_word):
        values = [False] + [bool(coeff_word >> j & 1) for j in range(self.input_count)] + [True]
        for op, a, b in self.gates:
            x = values[abs(a)] != (a < 0)
            y = values[abs(b)] != (b < 0)
            values.append(x and y if op == "and" else x != y)
        return values


def validate(n, K, s, b, table):
    if any(type(v) is not int or v < 0 for v in (n, K, s, b)):
        raise ValueError("n, K, s and b must be nonnegative integers.")
    length = len(table)
    if not length or length & (length - 1) or length.bit_length() - 1 != n:
        raise ValueError("Table length must equal 2^n.")
    if any(bit not in "01" for bit in table):
        raise ValueError("The table must contain only 0 and 1 in increasing address order.")


def build(n, K, s, b, table, color):
    validate(n, K, s, b, table)
    if color not in (0, 1):
        raise ValueError("The deficient color must be 0 or 1.")
    slots = monomials(n)
    D = len(slots)
    cnf = CircuitCNF(K * D)
    members = [cnf.true] * len(table)
    for j in range(K):
        # Boolean subset/zeta transform: at row x, XOR all ANF coefficients
        # whose variable supports are subsets of x. Higher-degree coefficients vanish.
        evaluations = [-cnf.true] * len(table)
        for t, mask in enumerate(slots):
            evaluations[mask] = 1 + j * D + t
        for i in range(n):
            stride = 1 << i
            for start in range(0, len(table), 2 * stride):
                for x in range(start + stride, start + 2 * stride):
                    evaluations[x] = cnf.gate("xor", evaluations[x], evaluations[x - stride])
        for x, value in enumerate(evaluations):
            members[x] = cnf.gate("and", members[x], -value)
    colored = [flag for flag, bit in zip(members, table) if bit == str(color)]
    cnf.required = [cnf.at_least(members, s), -cnf.at_least(colored, b)]
    return cnf


def direct_counts(n, K, table, coeff_word):
    """Independently substitute each assignment in each displayed ANF, without a zeta transform."""
    counts = [0, 0]
    for x, color in enumerate(table):
        p = coeff_word
        present = True
        for _ in range(K):
            value = p & 1
            p >>= 1
            for i in range(n):
                value ^= (p & 1) * ((x >> i) & 1)
                p >>= 1
            for i, j in combinations(range(n), 2):
                value ^= (p & 1) * ((x >> i) & 1) * ((x >> j) & 1)
                p >>= 1
            if value:
                present = False
                break
        if present:
            counts[int(color)] += 1
    return counts


def parse_emitted(text):
    header = None
    clauses = []
    for line in text.splitlines():
        fields = line.split()
        if not fields or fields[0] == "c":
            continue
        if fields[0] == "p":
            assert header is None and fields[1] == "cnf"
            header = tuple(map(int, fields[2:]))
        else:
            literals = tuple(map(int, fields))
            assert literals[-1] == 0 and all(literals[:-1])
            clauses.append(literals[:-1])
    assert header is not None and len(clauses) == header[1]
    assert all(abs(lit) <= header[0] for clause in clauses for lit in clause)
    return clauses


def dpll(clauses, initial=()):
    """Complete tiny solver used only by --self-test."""
    def search(current, model):
        while current:
            if any(not c for c in current):
                return None
            unit = next((c[0] for c in current if len(c) == 1), None)
            if unit is None:
                branch = min(current, key=len)[0]
                first = search(current + [(branch,)], model.copy())
                return first if first is not None else search(current + [(-branch,)], model.copy())
            model[abs(unit)] = unit > 0
            current = [tuple(lit for lit in c if lit != -unit) for c in current if unit not in c]
        return model

    return search(clauses + [(lit,) for lit in initial], {})


def self_test():
    # Independent complete truth-table check of the signed gates' Tseitin uniqueness.
    for op, sa, sb in product(("and", "xor"), (-1, 1), (-1, 1)):
        cnf = CircuitCNF(2)
        z = cnf.gate(op, sa, 2 * sb)
        clauses = list(cnf.clauses())
        for coeff in range(4):
            expected = cnf.extend(coeff)[z]
            fixed = [j if coeff >> (j - 1) & 1 else -j for j in (1, 2)]
            assert (dpll(clauses, fixed + [z]) is not None) == expected
            assert (dpll(clauses, fixed + [-z]) is not None) != expected

    cases = []
    for n, K in ((0, 0), (0, 1), (1, 0), (1, 1), (2, 1)):
        N = 1 << n
        for word in range(1 << N):
            table = "".join(str(word >> x & 1) for x in range(N))
            for s, b in product(range(N + 2), range(N + 2)):
                cases.append((n, K, s, b, table))
    cases.extend(((2, 2, 3, 1, "0110"), (2, 2, 2, 1, "0110"), (3, 1, 5, 2, "10010110")))
    assignments = 0
    for n, K, s, b, table in cases:
        systems = [direct_counts(n, K, table, w) for w in range(1 << (K * len(monomials(n))))]
        for color in (0, 1):
            cnf = build(n, K, s, b, table, color)
            stream = StringIO()
            cnf.write(stream, "self-test")
            clauses = parse_emitted(stream.getvalue())
            for word, counts in enumerate(systems):
                vals = cnf.extend(word)
                assert all(any(vals[abs(z)] != (z < 0) for z in c) for c in clauses[:-2])
                accepted = all(vals[abs(c[0])] != (c[0] < 0) for c in clauses[-2:])
                assert accepted == (sum(counts) >= s and counts[color] < b)
                assignments += 1

    solved = 0
    for n, K, s, b, table in [(2, 1, 3, 1, "0110"), (2, 1, 2, 1, "0110"),
                               (2, 2, 3, 2, "0110"), (2, 2, 4, 2, "0110"),
                               (2, 0, 1, 1, "0000"), (0, 1, 0, 1, "1")]:
        for color in (0, 1):
            cnf = build(n, K, s, b, table, color)
            text = StringIO()
            cnf.write(text, "solver fixture")
            model = dpll(parse_emitted(text.getvalue()))
            all_counts = (direct_counts(n, K, table, w) for w in range(1 << cnf.input_count))
            exists = any(sum(c) >= s and c[color] < b for c in all_counts)
            assert (model is not None) == exists
            if model is not None:
                w = sum(int(model.get(i, False)) << (i - 1) for i in range(1, 1 + cnf.input_count))
                counts = direct_counts(n, K, table, w)
                assert sum(counts) >= s and counts[color] < b
            solved += 1

    # An earlier independent closure audit gave this four-variable witness.
    table = "".join(str(0x017F >> x & 1) for x in range(16))
    D = len(monomials(4))
    coeff = sum(mask << (j * D) for j, mask in enumerate((0x7E1, 0x772, 0x5F4, 0x3F8)))
    assert direct_counts(4, 4, table, coeff) == [7, 0]
    for color, expected in ((0, False), (1, True)):
        cnf = build(4, 4, 7, 1, table, color)
        vals = cnf.extend(coeff)
        assert all(any(vals[abs(z)] != (z < 0) for z in c) for c in cnf.clauses()) == expected
    print(f"Passed {assignments:,} coefficient/color cases against direct counts, signed-gate unique-extension "
          f"checks, {solved} complete tiny DPLL decisions, and the four-bit 0x017f seven-row witness.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--n", type=int, help="number of input bits")
    ap.add_argument("--K", "--k", dest="K", type=int, help="maximum number of quadratic equations")
    ap.add_argument("--s", type=int, help="minimum variety cardinality")
    ap.add_argument("--b", type=int, help="required number of each color")
    inp = ap.add_mutually_exclusive_group()
    inp.add_argument("--table", help="binary truth table in increasing row-address order")
    inp.add_argument("--table-file", type=Path, help="ASCII binary truth table; whitespace is ignored")
    ap.add_argument("--out-prefix", type=Path, help="prefix for .color0.cnf and .color1.cnf")
    args = ap.parse_args()
    if args.self_test:
        if any(x is not None for x in (args.n, args.K, args.s, args.b, args.table, args.table_file, args.out_prefix)):
            ap.error("--self-test takes no instance arguments")
        self_test()
        return
    if any(x is None for x in (args.n, args.K, args.s, args.b, args.out_prefix)):
        ap.error("supply --n, --K, --s, --b and --out-prefix")
    if args.table is None and args.table_file is None:
        ap.error("supply --table or --table-file")
    try:
        table = args.table
        if args.table_file is not None:
            table = "".join(args.table_file.read_text(encoding="ascii").split())
        validate(args.n, args.K, args.s, args.b, table)
        for color in (0, 1):
            path = Path(str(args.out_prefix) + f".color{color}.cnf")
            cnf = build(args.n, args.K, args.s, args.b, table, color)
            with path.open("w", encoding="ascii", newline="\n") as output:
                cnf.write(output, f"n={args.n} K={args.K} size>={args.s} color{color}<{args.b}")
            print(path)
    except (ValueError, OSError) as err:
        ap.error(str(err))


if __name__ == "__main__":
    main()
~~~~~~~

</details>
