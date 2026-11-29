[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `initial/`

- [`initial/check_denominator.py`](#src-initial-check-denominator-py)
- [`initial/check_writer_rigidity.py`](#src-initial-check-writer-rigidity-py)

<a id="src-initial-check-denominator-py"></a>

<details>
<summary>initial/check_denominator.py</summary>

<!-- master-source initial/check_denominator.py be5ff02af81797fd6edc62b09744b056b2b81cda5cf4c7286e929d1c1b4a68b4 -->
~~~~~~~python
"""Finite cross-checks for polynomial denominators in the Chapter 4 mask writer.

Polynomials use ascending coefficients. The small-instance checks use trial
division and direct scans in the constant-denominator case. The asymptotic
circuit argument in the accompanying note uses different algorithms there.
Run with Python 3.10 or later.
"""

from collections import Counter
from fractions import Fraction
from math import isqrt, lcm
from random import Random


def trim(coefficients):
    coefficients = list(coefficients)
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return tuple(coefficients)


def plus(f, g):
    size = max(len(f), len(g))
    return trim((f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0)
                for i in range(size))


def scaled(f, c):
    return trim(c * t for t in f)


def times(f, g):
    output = [0] * (len(f) + len(g))
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            output[i + j] += a * b
    return trim(output)


def evaluate(f, x):
    result = 0
    for a in reversed(f):
        result = x * result + a
    return result


def divide(f, g):
    assert g
    q = [0] * max(0, len(f) - len(g) + 1)
    while f and len(f) >= len(g):
        degree = len(f) - len(g)
        leading = Fraction(f[-1], g[-1])
        q[degree] = leading
        f = plus(f, (0,) * degree + scaled(g, -leading))
    return trim(q), f


def bezout(f, g):
    """Return the monic gcd and multipliers over the rationals."""
    a, b, u, v = (1,), (), (), (1,)
    while g:
        quotient, remainder = divide(f, g)
        f, g = g, remainder
        a, u = u, plus(a, scaled(times(quotient, u), -1))
        b, v = v, plus(b, scaled(times(quotient, v), -1))
    factor = Fraction(1, f[-1])
    return scaled(f, factor), scaled(a, factor), scaled(b, factor)


def reduced_ratio(q, d):
    common, _, _ = bezout(q, d)
    num, r_num = divide(q, common)
    den, r_den = divide(d, common)
    assert not r_num and not r_den
    scale = lcm(*(Fraction(c).denominator for c in num + den))
    return tuple(int(c * scale) for c in num), tuple(int(c * scale) for c in den)


def signed_divisors(n):
    assert n
    n = abs(n)
    result = set()
    for candidate in range(1, isqrt(n) + 1):
        if n % candidate == 0:
            other = n // candidate
            result.update((candidate, -candidate, other, -other))
    return result


def integer_roots(f):
    assert f
    result = set()
    while f[0] == 0:
        result.add(0)
        f = f[1:]
    if len(f) > 1:
        result.update(x for x in signed_divisors(f[0]) if evaluate(f, x) == 0)
    return result


def in_range(q, d, k, x):
    numerator = evaluate(q, x)
    denominator = evaluate(d, x)
    if not denominator:
        return False
    quotient, remainder = divmod(numerator, denominator)
    return remainder == 0 and 0 <= quotient < k


def sift_lift(q, d, k, width, counts):
    """Recover precisely the retained non-pole indices for one lift."""
    num, den = reduced_ratio(q, d)
    if len(den) == 1:
        counts["constant denominator"] += 1
        candidates = range(width)
    else:
        counts["nonconstant denominator"] += 1
        common, a, b = bezout(den, num)
        assert common == (1,)
        certificate = lcm(*(Fraction(t).denominator for t in a + b))
        assert plus(times(scaled(a, certificate), den),
                    times(scaled(b, certificate), num)) == (certificate,)
        candidates = set()
        for value in signed_divisors(certificate):
            candidates.update(integer_roots(plus(den, (-value,))))
    if len(den) < len(d):
        counts["degree drops after cancellation"] += 1
    return {x for x in candidates if 0 <= x < width and in_range(q, d, k, x)}


def check_lifts():
    rng = Random(527)
    counts = Counter()
    for trial in range(1200):
        common = trim(rng.randint(-2, 2) for _ in range(1 + trial % 3)) or (1,)
        d = times(common, trim(rng.randint(-3, 3) for _ in range(1 + trial % 4)) or (1,))
        q = times(common, trim(rng.randint(-3, 3) for _ in range(1 + trial % 5)))
        width, k = rng.randint(1, 18), rng.randint(0, 12)
        actual = sift_lift(q, d, k, width, counts)
        expected = {x for x in range(width) if in_range(q, d, k, x)}
        assert actual == expected, (q, d, width, k, actual, expected)
        counts["original denominator vanishes in block"] += bool(
            integer_roots(d) & set(range(width)))

    # For this part choose small enough blocks to enumerate all candidate lifts.
    # A zero of D is tested against f itself once, outside the lift loop.
    for prime in (17, 31, 67):
        for _ in range(80):
            width = rng.randint(1, 4)
            k = rng.randrange(0, prime)
            d = trim(rng.randint(-2, 2) for _ in range(3)) or (1,)
            if max(abs(evaluate(d, x)) for x in range(width)) >= prime:
                width = 1
            f = trim(rng.randint(-1, 1) for _ in range(3))
            p = trim((a + prime // 2) % prime - prime // 2 for a in times(d, f))
            direct = {x for x in range(width) if evaluate(f, x) % prime < k}
            poles = {x for x in range(width) if evaluate(d, x) == 0}
            retained = direct & poles
            lift_limit = max((abs(evaluate(p, x)) + k * abs(evaluate(d, x))) // prime
                             for x in range(width))
            for ell in range(-lift_limit, lift_limit + 1):
                part = sift_lift(plus(p, (ell * prime,)), d, k, width, counts)
                assert retained.isdisjoint(part), (prime, p, d, ell, part)
                retained |= part
            assert retained == direct, (prime, f, d, width, k, retained, direct)
    return counts


def saving(h, d):
    triangular = lambda k: k * (k + 1) // 2
    return Fraction(d + 1, triangular(d) + triangular(h + d))


if __name__ == "__main__":
    branch_counts = check_lifts()
    print("1200 rational lifts and 240 full modular blocks passed.")
    for label, count in sorted(branch_counts.items()):
        print(f"{label}: {count}")
    print("degree  denominator degree  circuit exponent")
    for h in range(3, 13):
        best = max(range(h + 1), key=lambda d: saving(h, d))
        print(f"{h:6}  {best:18}  {1 - saving(h, best)}")
~~~~~~~

</details>

<a id="src-initial-check-writer-rigidity-py"></a>

<details>
<summary>initial/check_writer_rigidity.py</summary>

<!-- master-source initial/check_writer_rigidity.py b8dfa0c4d1e72fcfda16ee1d4409919585ccf1341cef521e2ee190a924c02a22 -->
~~~~~~~python
"""Replay finite checks for WriterRigidity.tex, using only Python 3."""

from itertools import combinations


class BinaryField:
    def __init__(self, degree, modulus):
        self.degree = degree
        self.order = 1 << degree
        self.modulus = modulus
        for candidate in range(2, self.order):
            powers = [1]
            while len(powers) < self.order:
                value = self.multiply_polynomials(powers[-1], candidate)
                if value == 1 or value == 0:
                    break
                powers.append(value)
            if len(powers) == self.order - 1 and value == 1:
                break
        else:
            raise ValueError("modulus did not produce a finite field")
        assert len(set(powers)) == self.order - 1
        self.powers = powers * 2
        self.logs = [0] * self.order
        for index, element in enumerate(powers):
            self.logs[element] = index

    def multiply_polynomials(self, left, right):
        result = 0
        while right:
            if right & 1:
                result ^= left
            right >>= 1
            left <<= 1
            if left & self.order:
                left ^= self.modulus
        return result

    def multiply(self, left, right):
        return self.powers[self.logs[left] + self.logs[right]] if left and right else 0

    def frobenius(self, value, times):
        return self.powers[(self.logs[value] << times) % (self.order - 1)] if value else 0

    def trace(self, value):
        result = 0
        for _ in range(self.degree):
            result ^= value
            value = self.multiply(value, value)
        assert result in (0, 1)
        return result

    def evaluate(self, coefficients, x):
        value = 0
        for coefficient in reversed(coefficients):
            value = self.multiply(value, x) ^ coefficient
        return value


def graph_coefficients(core_size):
    """Construct the original and switched double subdivisions in Chapter 5 order."""
    if core_size == 4:
        core_edges = list(combinations(range(4), 2))
        distinguished = [(0, 1), (2, 3)]
    else:
        half = core_size // 2
        ring_edges = [(i, (i + 1) % half) for i in range(half)]
        core_edges = ring_edges + [(i + half, j + half) for i, j in ring_edges]
        core_edges.extend((i, i + half) for i in range(half))
        distinguished = [(0, half), (1, half + 1)]
    ordered = distinguished + [edge for edge in core_edges if edge not in distinguished]
    next_label = 4 + core_size
    common = []
    for index, (left, right) in enumerate(ordered):
        if index < 2:
            a, b = index, index + 2
        else:
            a, b = next_label, next_label + 1
            next_label += 2
            common.append((a, b))
        common.extend([(4 + left, a), (b, 4 + right)])
    assert next_label == 4 * core_size

    def encode(extra_edges):
        neighbors = [[] for _ in range(next_label)]
        for u, v in common + extra_edges:
            neighbors[u].append(v + 1)
            neighbors[v].append(u + 1)
        assert all(len(set(row)) == len(row) in (2, 3) for row in neighbors)
        return [entry for row in neighbors for entry in sorted(row) + [0] * (3 - len(row))]

    first = encode([(0, 2), (1, 3)])
    # Switching K4's edges would give a nonsimple core. Use only its original table.
    second = encode([(0, 3), (1, 2)]) if core_size > 4 else None
    return first, second


def rank(vectors):
    pivots = {}
    for value in vectors:
        while value:
            index = value.bit_length() - 1
            if index not in pivots:
                pivots[index] = value
                break
            value ^= pivots[index]
    return len(pivots)


def anf(table, r):
    coefficients = table[:]
    for i in range(r):
        bit = 1 << i
        for index in range(len(table)):
            if index & bit:
                coefficients[index] ^= coefficients[index ^ bit]
    return coefficients


def verify_graph_table(table, r):
    coefficients = anf(table, r)
    assert all(not value or index.bit_count() <= r - 2 for index, value in enumerate(coefficients))
    assert rank(value for i, value in enumerate(coefficients) if i.bit_count() == r - 2) == r
    return min(len({value ^ table[x ^ c] for x, value in enumerate(table)})
               for c in range(1, len(table)))


def is_affine_image(inputs, outputs):
    """Check whether there exists any binary affine L matching all given data."""
    pivots = {}
    for value, image in zip(inputs, outputs):
        x, y = value ^ inputs[0], image ^ outputs[0]
        while x:
            index = x.bit_length() - 1
            if index not in pivots:
                pivots[index] = x, y
                break
            px, py = pivots[index]
            x ^= px
            y ^= py
        else:
            if y:
                return False
    return True


def check_top_tensor(field, table, p_e):
    """Compare every complementary coordinate minor against the dual field formula."""
    r = field.degree
    basis = [1 << i for i in range(r)]
    trace_to_value = {}
    for value in range(field.order):
        mask = sum(field.trace(field.multiply(value, x)) << i for i, x in enumerate(basis))
        trace_to_value[mask] = value
    assert len(trace_to_value) == field.order
    for i, j in combinations(range(r), 2):
        a, b = trace_to_value[1 << i], trace_to_value[1 << j]
        g = field.multiply(field.multiply(a, b), a ^ b)
        dual_minor = field.multiply(p_e, field.frobenius(g, r - 2))
        direct = 0
        for x in range(field.order):
            if not x & ((1 << i) | (1 << j)):
                direct ^= table[x]
        assert direct == dual_minor
    semilinear_permutations = []
    for exponent in range(r):
        for scalar in basis:
            image = {field.multiply(scalar, field.frobenius(x, exponent)) for x in basis}
            if image == set(basis):
                semilinear_permutations.append((scalar, exponent))
    assert semilinear_permutations == [(1, 0)]


def replay(core_size, r, modulus):
    field = BinaryField(r, modulus)
    q = field.order
    n = core_size * 4
    assert n % 8 == 0 and 6 * n <= q < 12 * n
    first, second = graph_coefficients(core_size)
    table = [field.evaluate(first, x) for x in range(q)]
    smallest_image = verify_graph_table(table, r)
    assert smallest_image > 2
    d = [7, 0, 0, 7, 0, 0, 3, 0, 0, 3]
    correction = [field.evaluate(d, x) for x in range(q)]
    assert rank(value ^ correction[0] for value in correction) == r
    zero_count = correction.count(0)
    assert zero_count in ((2,) if r % 2 else (3, 6))
    result = f"N={n}, r={r}, top-form rank={r}, least derivative image={smallest_image}, correction roots={zero_count}"
    if second:
        partner = [field.evaluate(second, x) for x in range(q)]
        assert verify_graph_table(partner, r) > 2
        assert all(first[x] ^ second[x] == (d[x] if x < len(d) else 0)
                   for x in range(len(first)))
        assert all(y ^ w == z for y, w, z in zip(table, partner, correction))
        assert not any(is_affine_image(table, [partner[x ^ c] for x in range(q)])
                       for c in range(q))
        result += f", translated affine-image tests rejected={q}"
        hist1 = [sum(v.bit_count() == k for v in table) for k in range(r + 1)]
        hist2 = [sum(v.bit_count() == k for v in partner) for k in range(r + 1)]
        assert hist1 != hist2
        result += ", row-weight histograms differ"
    if r % 2 and 12 * n > q and 8 * n < q:
        check_top_tensor(field, table, first[q // 4 - 1])
        result += f", Gold complementary minors checked={r * (r - 1) // 2}"
    print(result)


if __name__ == "__main__":
    for parameters in [(4, 7, 0x83), (6, 8, 0x11B), (12, 9, 0x211),
                       (24, 10, 0x409), (48, 11, 0x805)]:
        replay(*parameters)
~~~~~~~

</details>
