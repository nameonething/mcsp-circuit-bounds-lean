[Contents](../README.md) · [Verification ledger](../verification.md) · [All source pages](../README.md#embedded-sources-and-certificates)

# Embedded sources: Standalone checking programs

**`initial/`**

- [`initial/check_denominator.py`](#src-initial-check-denominator-py)
- [`initial/check_writer_rigidity.py`](#src-initial-check-writer-rigidity-py)

**`alternative/`**

- [`alternative/check_quadratic_graphs.py`](#src-alternative-check-quadratic-graphs-py)
- [`alternative/check_read_once_witness.py`](#src-alternative-check-read-once-witness-py)

**`lift/`**

- [`lift/check_linear_interface.py`](#src-lift-check-linear-interface-py)

**`one_read/`**

- [`one_read/one_read_cover.py`](#src-one-read-one-read-cover-py)

**`quadratic/`**

- [`quadratic/check_quadratic_graphs.py`](#src-quadratic-check-quadratic-graphs-py)
- [`quadratic/check_reachable_leaf.py`](#src-quadratic-check-reachable-leaf-py)

**`sixbit/`**

- [`sixbit/sixbit_certificate.json`](#src-sixbit-sixbit-certificate-json)
- [`sixbit/sixbit_closure.py`](#src-sixbit-sixbit-closure-py)
- [`sixbit/sixbit_robust.py`](#src-sixbit-sixbit-robust-py)
- [`sixbit/sixbit_robust_certificate.json`](#src-sixbit-sixbit-robust-certificate-json)

**`source_limit/`**

- [`source_limit/source_limit.py`](#src-source-limit-source-limit-py)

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

<a id="src-alternative-check-quadratic-graphs-py"></a>

<details>
<summary>alternative/check_quadratic_graphs.py</summary>

<!-- master-source alternative/check_quadratic_graphs.py 2bb99b7bdc4577821f4274c66c226be204dccb15af8b31b8cbecb974b23730dc -->
~~~~~~~python
"""Check the quadratic graph bound against unrestricted binary-gate enumeration."""

from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import sys


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def make_graph(n, edges):
    neighbors = [0] * n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    return tuple(neighbors)


def components(neighbors, remaining):
    while remaining:
        frontier = remaining & -remaining
        block = frontier
        while frontier:
            new = 0
            for i in bits(frontier):
                new |= neighbors[i]
            frontier = new & remaining & ~block
            block |= frontier
        yield block
        remaining ^= block


def free_component(neighbors, block, linear):
    representative = next(bits(block))
    right = neighbors[representative] & block
    left = block ^ right
    monochromatic = all(linear & side in (0, side) for side in (left, right))
    return (monochromatic
            and all(neighbors[i] & block == right for i in bits(left))
            and all(neighbors[j] & block == left for j in bits(right)))


def deletion_distance(neighbors, linear=0):
    @cache
    def distance(left):
        blocks = tuple(components(neighbors, left))
        if len(blocks) != 1:
            # Equal nonempty open neighborhoods cannot meet two components.
            return sum(distance(block) for block in blocks)
        if free_component(neighbors, left, linear):
            return 0
        classes = {}
        for vertex in bits(left):
            signature = (neighbors[vertex] & left, (linear >> vertex) & 1)
            classes[signature] = classes.get(signature, 0) | (1 << vertex)
        best = left.bit_count()
        for group in classes.values():
            # Include every subset; no maximal-class optimality lemma is needed.
            subset = group
            while subset:
                best = min(best, 1 + distance(left ^ subset))
                subset = (subset - 1) & group
        return best

    return distance((1 << len(neighbors)) - 1)


def evaluate(edges, linear, constant, row):
    return ((row & linear).bit_count() + constant + sum(
        ((row >> a) & (row >> b) & 1) for a, b in edges
    )) & 1


def enumerate_circuit_ranges(n, bound):
    """Forward over wire sets, using the full gate truth table modulo output sign."""
    full = (1 << (1 << n)) - 1
    inputs = frozenset(sum(((x >> i) & 1) << x for x in range(1 << n))
                       for i in range(n))
    frontier = {inputs}
    outputs = {0, *inputs}
    ranges = []
    for spent in range(bound + 1):
        ranges.append(outputs | {t ^ full for t in outputs})
        if spent == bound:
            break
        next_frontier = set()
        for wires in frontier:
            for a, b in combinations(wires, 2):
                # All available wires are normalized to zero on the all-zero row.
                # Any normalized gate output is a union of three disjoint atoms.
                a_only, b_only, both = a & ~b, b & ~a, a & b
                for truth in (a_only, b_only, both, a_only | b_only,
                              a_only | both, b_only | both, a_only | b_only | both):
                    if truth and truth not in wires:
                        outputs.add(truth)
                        if spent + 1 < bound:
                            next_frontier.add(wires | {truth})
        frontier = next_frontier
    return ranges


def check_gate_oracle():
    root = Path(__file__).resolve().parents[2]
    legacy = root / "round5" / "rigidity"
    if (legacy / "check_code_rigidity.py").is_file():
        sys.path.insert(0, str(legacy))
        from check_code_rigidity import gate_budget_tables
    else:
        gate_budget_tables = None

    tested = sharp = 0
    for n in range(1, 5):
        covered = enumerate_circuit_ranges(n, n)
        if gate_budget_tables is not None:
            assert covered == [gate_budget_tables(n, g) for g in range(n + 1)]
        positions = tuple(combinations(range(n), 2))
        histogram = Counter()
        for edge_mask in range(1 << len(positions)):
            edges = [positions[i] for i in bits(edge_mask)]
            graph = make_graph(n, edges)
            incident = sum(1 << i for i, neighborhood in enumerate(graph) if neighborhood)
            plain_distance = deletion_distance(graph)
            for linear in range(1 << n):
                distance = deletion_distance(graph, linear)
                assert distance >= plain_distance
                p = (incident | linear).bit_count()
                lower = max(0, p - 1 + distance)
                for constant in range(2):
                    truth = sum(evaluate(edges, linear, constant, x) << x
                                for x in range(1 << n))
                    if lower:
                        assert lower - 1 < len(covered)
                        assert truth not in covered[lower - 1], (n, edges, linear, lower)
                    exact = lower <= n and truth in covered[lower]
                    if p:
                        assert (truth in covered[p - 1]) == (distance == 0)
                    sharp += exact
                    histogram[distance] += 1
                    tested += 1
        print(f"{n} variables: {sum(histogram.values())} quadratics, "
              f"deletion distances {dict(sorted(histogram.items()))}")
    print(f"{tested} labelled quadratic truth tables and all smaller budgets checked; "
          f"{sharp} equalities witnessed at the stated bound through four gates.")
    if gate_budget_tables is not None:
        print("Every enumerated circuit range also matched the independent round-5 oracle.")


def check_families():
    for n in range(2, 11):
        assert deletion_distance(make_graph(n, combinations(range(n), 2))) == n - 2
        path = make_graph(n, ((i, i + 1) for i in range(n - 1)))
        assert deletion_distance(path) == n // 4
    for k in range(1, 25):
        edges = [(4 * j + a, 4 * j + a + 1) for j in range(k) for a in range(3)]
        assert deletion_distance(make_graph(4 * k, edges)) == k
        mux_edges = [(3 * j, 3 * j + b) for j in range(k) for b in (1, 2)]
        labels = sum(1 << (3 * j + 1) for j in range(k))
        assert deletion_distance(make_graph(3 * k, mux_edges), labels) == k
        if k <= 3:
            for row in range(1 << (4 * k)):
                out = 0
                for j in range(k):
                    a, b, c, d = ((row >> (4 * j + i)) & 1 for i in range(4))
                    out ^= (b & (a ^ c)) ^ (c & d)
                assert out == evaluate(edges, 0, 0, row)
    print("Complete graphs and paths through 10 vertices, 24 disjoint-path and mux sizes, "
          "and every input to the explicit 1-, 2-, and 3-block circuits passed.")


if __name__ == "__main__":
    check_gate_oracle()
    check_families()
~~~~~~~

</details>

<a id="src-alternative-check-read-once-witness-py"></a>

<details>
<summary>alternative/check_read_once_witness.py</summary>

<!-- master-source alternative/check_read_once_witness.py 9e7844acf632019c89f64c4565028772d7825b4d0f8e75a5b5cf1b398c35bfbe -->
~~~~~~~python
"""Produce mismatches between a read-once binary-gate formula and a quadratic."""

from itertools import combinations
from random import Random


def binary(op, a, b):
    return (op >> (2 * a + b)) & 1


def run(tree, row):
    if isinstance(tree, int):
        return (row >> tree) & 1
    op, left, right = tree
    return binary(op, run(left, row), run(right, row))


def leading(tree, fixed, ones):
    """One maximum-degree monomial and the restricted function's value at zero."""
    if isinstance(tree, int):
        bit = 1 << tree
        return (0, int(bool(ones & bit))) if fixed & bit else (bit, 0)
    op, left, right = tree
    a, a0 = leading(left, fixed, ones)
    b, b0 = leading(right, fixed, ones)
    at_zero = binary(op, a0, b0)
    if a and b and (op.bit_count() & 1):
        return a | b, at_zero
    candidates = [0]
    if a and binary(op, 0, b0) != binary(op, 1, b0):
        candidates.append(a)
    if b and binary(op, a0, 0) != binary(op, a0, 1):
        candidates.append(b)
    return max(candidates, key=int.bit_count), at_zero


def evaluate_quadratic(coefficients, row):
    return sum(row & monomial == monomial for monomial in coefficients) & 1


def low_weight_rows(n):
    yield 0
    for i in range(n):
        yield 1 << i
    for i, j in combinations(range(n), 2):
        yield (1 << i) | (1 << j)


def find_mismatch(n, tree, coefficients):
    """Return a disagreeing row, or None exactly in case of equality."""
    monomial, _ = leading(tree, 0, 0)
    if monomial.bit_count() <= 2:
        rows = low_weight_rows(n)
    else:
        fixed = ones = 0
        while monomial.bit_count() > 3:
            bit = monomial & -monomial
            fixed |= bit
            candidate, _ = leading(tree, fixed, ones)
            if candidate.bit_count() < 3:
                ones |= bit
                candidate, _ = leading(tree, fixed, ones)
            assert candidate.bit_count() >= 3
            monomial = candidate
        # All other free inputs are set to zero. Exactly eight rows are needed.
        support = [i for i in range(n) if (monomial >> i) & 1]
        rows = (ones | sum(((x >> j) & 1) << i for j, i in enumerate(support))
                for x in range(8))
    return next((row for row in rows
                 if run(tree, row) != evaluate_quadratic(coefficients, row)), None)


def full_anf(truth, n):
    coefficients = list(truth)
    for i in range(n):
        bit = 1 << i
        for row in range(1 << n):
            if row & bit:
                coefficients[row] ^= coefficients[row ^ bit]
    return {mask for mask, value in enumerate(coefficients) if value}


def random_tree(rng, n):
    nodes = list(range(n))
    while len(nodes) > 1:
        left = nodes.pop(rng.randrange(len(nodes)))
        right = nodes.pop(rng.randrange(len(nodes)))
        nodes.append((rng.randrange(16), left, right))
    return nodes[0]


def check():
    rng = Random(732_316)
    comparisons = high_degree = 0
    for n in range(1, 9):
        for _ in range(80):
            tree = random_tree(rng, n)
            truth = [run(tree, x) for x in range(1 << n)]
            coefficients = full_anf(truth, n)
            monomial, at_zero = leading(tree, 0, 0)
            assert monomial.bit_count() == max(map(int.bit_count, coefficients), default=0)
            assert not monomial or monomial in coefficients
            assert at_zero == truth[0]
            truncation = {mask for mask in coefficients if mask.bit_count() <= 2}
            high_degree += truncation != coefficients
            for target in (truncation, {m for m in low_weight_rows(n) if rng.randrange(2)}):
                mismatch = find_mismatch(n, tree, target)
                brute_exists = any(v != evaluate_quadratic(target, x)
                                   for x, v in enumerate(truth))
                assert (mismatch is not None) == brute_exists
                if mismatch is not None:
                    assert truth[mismatch] != evaluate_quadratic(target, mismatch)
                comparisons += 1

    # This target agrees on all rows except one, far above Hamming weight two.
    n = 128
    tree = 0
    required_row = 1
    for i in range(1, n):
        positive = i % 3 != 0
        tree = (8 if positive else 4, tree, i)
        required_row |= int(positive) << i
    assert find_mismatch(n, tree, set()) == required_row
    print(f"{comparisons} read-once/quadratic comparisons matched exhaustive evaluation, "
          f"including {high_degree} strict degree-two truncations.")
    print("The unique disagreeing row for the 128-variable signed conjunction was recovered.")


if __name__ == "__main__":
    check()
~~~~~~~

</details>

<a id="src-lift-check-linear-interface-py"></a>

<details>
<summary>lift/check_linear_interface.py</summary>

<!-- master-source lift/check_linear_interface.py 4f5d04dfda11eee8209bde65a6e8b7d03df277c169d1242eda591f2e9352154f -->
~~~~~~~python
"""Verify saturated linear-query interfaces on small cubes. Standard Python."""

from itertools import combinations, permutations
from math import comb


def dot(left, right):
    return (left & right).bit_count() % 2


def differences(inverse, dimension):
    result = []
    for index in range(dimension):
        bit = 1 << index
        vectors = set()
        for y, x in enumerate(inverse):
            if y & bit or x is None:
                continue
            other = inverse[y ^ bit]
            if other is not None:
                vectors.add(x ^ other)
        result.append(tuple(sorted(vectors)))
    return result


def choose_basis(candidates):
    """Small-cube backtracking, using the span of the vectors already chosen."""
    if rank(v for block in candidates for v in block) < len(candidates):
        return None

    def visit(position, span):
        if position == len(candidates):
            return ()
        for v in candidates[position]:
            if v in span:
                continue
            extended = span | {w ^ v for w in span}
            tail = visit(position + 1, extended)
            if tail is not None:
                return (v,) + tail
        return None

    return visit(0, {0})


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            p = v.bit_length() - 1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)


def check_cube(inverse):
    dimension = len(inverse).bit_length() - 1
    candidates = differences(inverse, dimension)
    basis = choose_basis(candidates)
    assert basis is not None and rank(basis) == dimension
    for row in range(1 << dimension):
        # Actual conflicting responses among pairs equal on every other wire.
        essential = [
            any(dot(row, v) for v in choices) for choices in candidates
        ]
        assert all(not dot(row, v) or essential[i] for i, v in enumerate(basis))


def all_permutations_and_erasures():
    full_count = erased_count = singular_at_every_word = 0
    dimension = 3
    for p in permutations(range(1 << dimension)):
        check_cube(p)
        full_count += 1
        # Any location of a single deleted codeword is equivalent by translation.
        check_cube((None,) + p[1:])
        erased_count += 1
        if all(rank(p[y] ^ p[y ^ (1 << i)] for i in range(dimension)) < dimension
               for y in range(1 << dimension)):
            singular_at_every_word += 1
    print(f"Three bits: {full_count} complete permutations and {erased_count} "
          "one-erasure injections with a fixed deleted memory word.")
    print(f"Permutations with singular edge derivatives at every word: "
          f"{singular_at_every_word}.")


def middle_layer(dimension):
    """Check the dense partial-image obstruction with a total address table."""
    assert dimension % 2 == 0 and dimension >= 4
    size = 1 << dimension
    half = dimension // 2
    inverse = [None] * size
    for label, words in enumerate((
        [y for y in range(size) if y.bit_count() < half],
        [y for y in range(size) if y.bit_count() > half],
    )):
        for index, y in enumerate(words):
            inverse[y] = 2 * index + label
    image = {x for x in inverse if x is not None}
    assert len(image) == size - comb(dimension, half) > size // 2
    for i in range(dimension):
        previous = {}
        for y, x in enumerate(inverse):
            if x is None:
                continue
            projected = y & ~(1 << i)
            assert int(projected.bit_count() >= half) == x % 2
            assert previous.setdefault(projected, x % 2) == x % 2
    # Every linear memory direction that changes the label is witnessed.
    for direction in range(1, size, 2):
        assert any(x ^ direction in image for x in image)
    assert choose_basis(differences(inverse, dimension)) is None
    print(f"{dimension} bits: {len(image)}/{size} distinct payloads, "
          f"all {dimension} omission decoders pass; transversal fails.")


def test_inner_product():
    # All GL(4,2) bases have the same minimum total number of incidences.
    count = 0
    dimension = 4
    for basis in permutations(range(1, 1 << dimension), dimension):
        if rank(basis) != dimension:
            continue
        weights = [sum(dot(row, v) for v in basis) for row in range(1 << dimension)]
        assert sum(weights) == dimension * 2 ** (dimension - 1)
        assert max(weights) == dimension
        count += 1
    assert count == 20160
    print("Four-bit inner product: all 20160 bases have 32 row incidences; "
          "the direct scalar circuit uses seven gates.")


def component_sizes(words, directions):
    remaining = set(words)
    sizes = []
    while remaining:
        frontier = [remaining.pop()]
        total = 0
        while frontier:
            word = frontier.pop()
            total += 1
            for bit in directions:
                neighbor = word ^ bit
                if neighbor in remaining:
                    remaining.remove(neighbor)
                    frontier.append(neighbor)
        sizes.append(total)
    return sorted(sizes, reverse=True)


def can_pack(items, bin_count, capacity):
    if items[0] > capacity:
        return False
    bins = [capacity] * bin_count

    def place(i):
        if i == len(items):
            return True
        seen = set()
        for j, space in enumerate(bins):
            if space in seen or space < items[i]:
                continue
            seen.add(space)
            bins[j] -= items[i]
            if place(i + 1):
                return True
            bins[j] += items[i]
        return False

    return place(0)


def first_damaging_pattern(dimension):
    size = 1 << dimension
    cube = set(range(size))
    bits = [1 << i for i in range(dimension)]
    for count in range(size // 2):
        for erased in combinations(range(size), count):
            occupied = cube.difference(erased)
            for k in range(1, dimension + 1):
                for subset in combinations(bits, k):
                    sizes = component_sizes(occupied, subset)
                    if can_pack(sizes, 1 << (dimension - k + 1), 1 << (k - 1)):
                        print(f"{dimension} bits: first damaging erasure count "
                              f"above half occupancy is {count}; "
                              f"erased {erased}, directions {subset}, "
                              f"component sizes {sizes}.")
                        return count
    print(f"{dimension} bits: every pattern above half occupancy linearizes.")
    return None


if __name__ == "__main__":
    all_permutations_and_erasures()
    for dim in (4, 6, 8):
        middle_layer(dim)
    test_inner_product()
    for dim in (2, 3, 4):
        first_damaging_pattern(dim)
~~~~~~~

</details>

<a id="src-one-read-one-read-cover-py"></a>

<details>
<summary>one_read/one_read_cover.py</summary>

<!-- master-source one_read/one_read_cover.py 9417242d7cba1d52e037fa18855e8614d64255f57b229e8c0264b05d6a48822c -->
~~~~~~~python
"""Exact finite checks for one-read recovery from a table of incidence parities.

Run with Python 3.10 or later. No solver or third-party package is required.
All indices in a copy of the universe precede the next copy's indices.
"""

from collections import Counter
from itertools import combinations, product
from random import Random


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            column = row.bit_length() - 1
            if column not in pivots:
                pivots[column] = row
                break
            row ^= pivots[column]
    return len(pivots)


def minimum_cover(sets, universe_size):
    goal = set(range(universe_size))
    for size in range(1, len(sets) + 1):
        for selected in combinations(range(len(sets)), size):
            if set().union(*(sets[j] for j in selected)) == goal:
                return selected
    raise ValueError("The supplied sets must cover the universe")


def all_reads(sets, universe_size, copies):
    # None covers both constant outputs and reads whose response is ignored.
    return [None] + [
        (t * universe_size + v, t * len(sets) + j)
        for t in range(copies)
        for j, group in enumerate(sets)
        for v in sorted(group)
    ]


def equation_rows(route):
    """Coefficient masks of the success equations, before their signed constants."""
    count = len(route)
    rows = []
    for p, choice in enumerate(route):
        row = 1 << p
        if choice is not None:
            q, label = choice
            row ^= (1 << q) | (1 << (count + label))
        rows.append(row)
    return rows


def directed_cycles(route):
    finished = set()
    cycles = []
    for start in range(len(route)):
        path = []
        position = {}
        p = start
        while p is not None and p not in finished and p not in position:
            position[p] = len(path)
            path.append(p)
            p = None if route[p] is None else route[p][0]
        if p in position:
            cycles.append(path[position[p]:])
        finished.update(path)
    return cycles


def rank_and_cover(sets, universe_size, route):
    """Return the rank decomposition and a set cover in each address layer."""
    cycles = directed_cycles(route)
    on_cycles = set()
    selected = set()
    cycle_rows = []
    for cycle in cycles:
        row = 0
        for p in cycle:
            on_cycles.add(p)
            q, label = route[p]
            assert q // universe_size == label // len(sets)
            assert q % universe_size in sets[label % len(sets)]
            selected.add(label)
            row ^= 1 << label
        cycle_rows.append(row)
    for p in range(len(route)):
        if p not in on_cycles:
            t, v = divmod(p, universe_size)
            j = next(j for j, group in enumerate(sets) if v in group)
            selected.add(t * len(sets) + j)
    rank = len(route) - len(cycles) + binary_rank(cycle_rows)
    covers = [
        {j for j in range(len(sets)) if t * len(sets) + j in selected}
        for t in range(len(route) // universe_size)
    ]
    for cover in covers:
        assert set().union(*(sets[j] for j in cover)) == set(range(universe_size))
    assert sum(map(len, covers)) <= rank
    return rank, covers


def verify_route(sets, universe_size, route, optimum):
    rank, covers = rank_and_cover(sets, universe_size, route)
    actual = binary_rank(equation_rows(route))
    assert rank == actual
    assert all(len(cover) >= optimum for cover in covers)
    return rank


def verify_syndromes(route, set_variables):
    """Obtain all signed success probabilities by directly evaluating the lookup."""
    count = len(route)
    bits = count + set_variables
    histogram = Counter()
    for word in range(1 << bits):
        signs = 0
        for p, choice in enumerate(route):
            target = (word >> p) & 1
            reply = 0
            if choice is not None:
                q, label = choice
                reply = ((word >> q) ^ (word >> (count + label))) & 1
            signs |= (target ^ reply) << p
        histogram[signs] += 1
    rank = binary_rank(equation_rows(route))
    assert len(histogram) == 1 << rank
    assert set(histogram.values()) == {1 << (bits - rank)}


def verify_profile(sets, universe_size, copies):
    """Test the optimal advice schemes and exact information in the full tables."""
    cover = minimum_cover(sets, universe_size)
    chosen = [next(j for j in cover if v in sets[j]) for v in range(universe_size)]
    # The instance has vertex 0 in every set, giving a legal second read.
    assert all(0 in group for group in sets)
    reads = all_reads(sets, universe_size, copies)[1:]
    bins = {}
    target_count = universe_size * copies
    total_bits = target_count + len(sets) * copies
    for word in range(1 << total_bits):
        target = word & ((1 << target_count) - 1)
        masks = word >> target_count
        d = {(q, label): ((target >> q) ^ (masks >> label)) & 1 for q, label in reads}
        for p in range(target_count):
            t, v = divmod(p, universe_size)
            label = t * len(sets) + chosen[v]
            anchor = t * universe_size
            one = ((masks >> label) & 1) ^ d[p, label]
            two = ((target >> anchor) & 1) ^ d[anchor, label] ^ d[p, label]
            assert one == two == (target >> p) & 1
        side = tuple(d[read] for read in reads)
        fiber = bins.setdefault(side, set())
        assert target not in fiber
        fiber.add(target)
    assert len(bins) == 1 << (total_bits - copies)
    assert all(len(fiber) == 1 << copies for fiber in bins.values())
    return 1 << total_bits


def set_families(universe_size, count):
    # Sets have labels, including in the cases of repeated sets.
    options = [
        frozenset(i for i in range(universe_size) if mask >> i & 1)
        for mask in range(1, 1 << universe_size)
    ]
    for sets in product(options, repeat=count):
        if len(set().union(*sets)) == universe_size:
            yield sets


def main():
    rng = Random(81397)
    routes = 0
    families = 0
    histograms = 0
    for n, m, copies in [(2, 2, 2), (3, 2, 1), (3, 3, 1)]:
        for sets in set_families(n, m):
            optimum = len(minimum_cover(sets, n))
            options = all_reads(sets, n, copies)
            best = n * copies + 1
            for route in product(options, repeat=n * copies):
                best = min(best, verify_route(sets, n, route, optimum))
                routes += 1
            assert best == copies * optimum
            families += 1
            route = [rng.choice(options) for _ in range(n * copies)]
            verify_syndromes(route, m * copies)
            histograms += 1
    print(f"{routes:,} fixed read strategies exhausted across {families} labelled systems.")
    print(f"All min-ranks equal copies times optimum; {histograms} syndrome histograms checked.")

    for _ in range(400):
        n, m, copies = rng.randrange(3, 10), rng.randrange(2, 8), rng.randrange(1, 5)
        sets = [set() for _ in range(m)]
        for v in range(n):
            sets[rng.randrange(m)].add(v)
            for group in sets:
                if rng.random() < 0.2:
                    group.add(v)
        optimum = len(minimum_cover(sets, n))
        options = all_reads(sets, n, copies)
        route = [rng.choice(options) for _ in range(n * copies)]
        verify_route(sets, n, route, optimum)
    words = sum(verify_profile(sets, n, copies) for sets, n, copies in [
        (({0, 1}, {0, 2}), 3, 2),
        (({0, 1, 2}, {0, 2, 3}), 4, 1),
        (({0, 1}, {0, 2}, {0, 3}), 4, 1),
    ])
    print(f"400 wider routings checked; both decoders and every side-table fiber checked on {words:,} raw keys.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-quadratic-check-quadratic-graphs-py"></a>

<details>
<summary>quadratic/check_quadratic_graphs.py</summary>

<!-- master-source quadratic/check_quadratic_graphs.py 73d2753359792a62ef0dc290db86722f30232fc1020e86cef982b798cfb4811f -->
~~~~~~~python
"""Finite checks for quadratic-system elimination, the product grid, and plane-free graphs."""

from itertools import combinations
from math import comb
from random import Random


def basis(vectors):
    pivots = {}
    chosen = []
    for v in vectors:
        w = reduce_by(v, pivots)
        if w:
            pivots[w.bit_length() - 1] = w
            chosen.append(v)
    return pivots, chosen


def reduce_by(v, pivots):
    for i in sorted(pivots, reverse=True):
        if v & (1 << i):
            v ^= pivots[i]
    return v


def span(vectors):
    vals = [0]
    for v in vectors:
        vals.extend([x ^ v for x in vals])
    return vals


def complement(vectors, n):
    _, all_basis = basis(vectors + [1 << i for i in range(n)])
    return all_basis[len(vectors):]


def feature(x, n):
    out = 1 | (x << 1)
    for j, (u, v) in enumerate(combinations(range(n), 2)):
        out |= ((x >> u) & (x >> v) & 1) << (1 + n + j)
    return out


def is_affine(space):
    if not space:
        return True
    origin = min(space)
    return len(space) == 1 << len(basis(x ^ origin for x in space)[1])


def degree_at_most_two(table, n):
    c = list(table)
    for i in range(n):
        for x in range(1 << n):
            if x & (1 << i):
                c[x] ^= c[x ^ (1 << i)]
    return all(not val for x, val in enumerate(c) if x.bit_count() > 2)


def verify_system(table, n):
    """Input table stores all equation values as an integer at each point."""
    variety = {x for x, v in enumerate(table) if not v}
    if not variety:
        return False
    W = [w for w in range(1 << n) if all(
        table[x ^ w] ^ table[x] == table[w] ^ table[0] for x in range(1 << n))]
    wb = basis(W)[1]
    zs = span(complement(wb, n))
    r = len(zs).bit_length() - 1
    deriv = lambda w: table[w] ^ table[0]
    kernel = [w for w in W if not deriv(w)]
    kb = basis(kernel)[1]
    a = len(kb)
    image, im_basis = basis(deriv(w) for w in wb)
    section = dict(zip(span(im_basis), span([next(w for w in wb if deriv(w) == im) for im in im_basis])))
    residual = [reduce_by(table[z], image) for z in zs]
    e = len(basis(residual)[1])
    graph = [z ^ section[table[z] ^ residual[i]] ^ y for y in span(kb) for i, z in enumerate(zs)]
    assert len(set(graph)) == len(graph) and degree_at_most_two(graph, r + a)
    zero = {i for i, val in enumerate(residual) if not val}
    assert variety == {graph[(j << r) | i] for i in zero for j in range(1 << a)}

    # Construct a maximal polar-isotropic subspace, then check all affine cells.
    U = [0]
    for h in range(1, 1 << r):
        if h not in U and all(residual[h ^ u] ^ residual[h] ^ residual[u] ^ residual[0] == 0 for u in U):
            U += [u ^ h for u in U]
    t = len(U).bit_length() - 1
    assert t * (e + 1) >= r
    unseen = set(range(1 << r))
    while unseen:
        z = min(unseen)
        coset = {z ^ u for u in U}
        unseen -= coset
        cell = coset & zero
        assert is_affine(cell) and (not cell or len(cell) >= 1 << max(t - e, 0))

    # Starting from each zero, every maximally extended solution flat meets the parity bound.
    for z in zero:
        flat = {z}
        for h in range(1, 1 << r):
            if z ^ h not in flat and all(x ^ h in zero for x in flat):
                flat |= {x ^ h for x in flat}
        local_dim = len(flat).bit_length() - 1
        assert (e + 1) * local_dim + 2 * e >= r
        assert len(variety) <= 1 << ((e + 1) * (a + local_dim) + 2 * e)
    return True


def check_elimination():
    n = 3
    features = [feature(x, n) for x in range(1 << n)]
    poly = [[(coeff & f).bit_count() & 1 for f in features] for coeff in range(128)]
    checked = 0
    for p, q in combinations(range(len(poly)), 2):
        table = [v | (w << 1) for v, w in zip(poly[p], poly[q])]
        checked += verify_system(table, n)
    rng = Random(1729)
    for n in (4, 5, 6):
        features = [feature(x, n) for x in range(1 << n)]
        for p in (1, 2, 3, 4):
            for _ in range(45):
                forms = [rng.getrandbits(1 + n + comb(n, 2)) for _ in range(p)]
                table = [sum(((q & f).bit_count() & 1) << j for j, q in enumerate(forms)) for f in features]
                checked += verify_system(table, n)
    # Three nonlinear graph equations with separate linear output directions.
    tab = [sum((((x >> (3 + j)) ^ ((x >> a) & (x >> b))) & 1) << j
               for j, (a, b) in enumerate(combinations(range(3), 2))) for x in range(64)]
    assert verify_system(tab, 6)
    return checked + 1


def check_rank_count():
    for n in range(1, 5):
        m = 1 + n + comb(n, 2)
        features = [feature(x, n) for x in range(1 << n)]
        actual = 0
        for coeff in range(1 << m):
            q = [(coeff & f).bit_count() & 1 for f in features]
            rows = [sum((q[(1 << i) ^ (1 << j)] ^ q[1 << i] ^ q[1 << j] ^ q[0]) << j
                        for j in range(n)) for i in range(n)]
            actual += len(basis(rows)[1]) <= 2
        assert actual == (1 << (n + 1)) * (1 + ((1 << n) - 1) * ((1 << n) - 2) // 6)


def check_grid():
    groups = [[0, 1], [2, 3], [4]]
    v, g = 5, len(groups)
    edges = [sum(1 << i for i in (a, b)) for j in range(g) for k in range(j + 1, g)
             for a in groups[j] for b in groups[k]]
    witnesses = []
    for word in range(1 << (v + g)):
        x = word & ((1 << v) - 1)
        if any(any((x >> i) & 1 and sum((x >> j) & 1 for j in group if j < i) & 1 for i in group)
               for group in groups):
            continue
        parity, previous = 0, 0
        for j, group in enumerate(groups):
            active = sum((x >> i) & 1 for i in group) & 1
            current = (word >> (v + j)) & 1
            if previous & active or current ^ previous != (active & parity):
                break
            previous = current
            parity ^= active
        else:
            if previous and not parity:
                witnesses.append((word, x))
    assert set(edges) == {x for _, x in witnesses} and len(edges) == len(witnesses)
    for choose in range(1 << len(edges)):
        wanted = {s for j, s in enumerate(edges) if choose & (1 << j)}
        masks = [sum((s ^ (1 << i)) for s in edges if s not in wanted and (s & -s) == 1 << i)
                 for i in range(v)]
        surviving = {x for _, x in witnesses if all(not (x >> i & 1 and (x & mask).bit_count() & 1)
                                                     for i, mask in enumerate(masks))}
        assert surviving == wanted
    return len(edges)


def remainder(x, p):
    while x.bit_length() >= p.bit_length():
        x ^= p << (x.bit_length() - p.bit_length())
    return x


def make_graph(m):
    d = (3 * m).bit_length()
    q = 1 << d
    mod = next(p for p in range(q, 2 * q) if all(remainder(p, a)
               for deg in range(1, d // 2 + 1) for a in range(1 << deg, 2 << deg)))

    def mul(x, y):
        out = 0
        for j in range(d):
            if y & (1 << j):
                out ^= x << j
        return remainder(out, mod)

    pairs = list(combinations(range(1, q), 2))
    dots = [[(t & x).bit_count() & 1 for x in range(q)] for t in range(q)]
    covers = []
    for l, h in pairs:
        covers.append(sum((dots[l][a] * dots[h][b] ^ dots[l][b] * dots[h][a]) << i
                          for i, (a, b) in enumerate(pairs)))
    chosen = []
    unmatched = (1 << len(pairs)) - 1
    while unmatched:
        j = max(range(len(pairs)), key=lambda i: (unmatched & covers[i]).bit_count())
        assert 8 * (unmatched & covers[j]).bit_count() >= 3 * unmatched.bit_count()
        chosen.append(pairs[j])
        unmatched &= ~covers[j]
    assert len(chosen) <= 3 * d
    blocks = (m + d - 1) // d
    samples = 3 * (blocks - 1) + 1
    graph = []
    for x in range(1 << m):
        word = x
        at = m
        for t in range(samples):
            y = 0
            for j in reversed(range(blocks)):
                y = mul(y, t) ^ ((x >> (d * j)) & (q - 1))
            for l, h in chosen:
                word |= (dots[l][y] * dots[h][y]) << at
                at += 1
        graph.append(word)
    assert degree_at_most_two(graph, m)
    sums = {x ^ y for x, y in combinations(graph, 2)}
    assert len(sums) == comb(1 << m, 2)
    return d, samples, len(chosen), m + samples * len(chosen)


if __name__ == "__main__":
    checked = check_elimination()
    check_rank_count()
    grid = check_grid()
    print(f"Verified both entropy arguments on {checked} nonempty systems; all rank counts through n=4.")
    print(f"Verified every subset of the {grid}-point lifted grid.")
    for m in (4, 7, 9):
        d, u, inner, n = make_graph(m)
        print(f"Plane-free graph: m={m}, n={n}, field degree={d}, {u} evaluation sites, {inner} inner products.")
~~~~~~~

</details>

<a id="src-quadratic-check-reachable-leaf-py"></a>

<details>
<summary>quadratic/check_reachable_leaf.py</summary>

<!-- master-source quadratic/check_reachable_leaf.py 5b383e296e140c654667cbb3824793fabea9d28ac430cf4846d6d6987274baac -->
~~~~~~~python
"""Check the minimal read-once path and the weighted cover identities on actual truth tables."""

from itertools import combinations, product
from random import Random

from check_quadratic_graphs import basis, feature, is_affine


def tree(j):
    inputs = 2 * j
    gates = [("and", 2 * i, 2 * i + 1) for i in range(j)]
    output = inputs
    for i in range(1, j):
        gates.append(("or", output, inputs + i))
        output = inputs + len(gates) - 1
    return gates, output


def eval_tree(j, x):
    gates, out = tree(j)
    wires = [(x >> i) & 1 for i in range(2 * j)]
    for op, l, r in gates:
        wires.append((wires[l] & wires[r]) if op == "and" else (wires[l] | wires[r]))
    return wires[out]


def syndrome(x, p):
    return sum((((x >> (2 * i)) & 3) == 3) << i for i in range(p))


def check_tree(p):
    n = 2 * p
    table = [eval_tree(p, x) for x in range(1 << n)]
    assert all(bool(v) == bool(syndrome(x, p)) for x, v in enumerate(table))
    potentials = []
    for done in range(p):
        j = p - done
        gates, out = tree(j)
        fanout = [0] * (2 * j + len(gates))
        for op, l, r in gates:
            assert l != r
            fanout[l] += 1
            fanout[r] += 1
        assert fanout[:2 * j] == [1] * (2 * j)
        for i in range(j):
            w = 2 * j + i
            reads = [(op, (r if l == w else l)) for op, l, r in gates if w in (l, r)]
            if j == 1:
                assert w == out and not reads
            else:
                assert len(reads) == 1 and reads[0][0] == "or" and reads[0][1] >= 2 * j
        phi = 20 * len(gates) + 41 * 2 * j - 10 * sum(v <= 1 for v in fanout[:2 * j])
        assert phi == 102 * j - 20
        potentials.append(phi)
        residual = [eval_tree(j, y) for y in range(1 << (2 * j))]
        assert all(any(v != residual[y ^ a] for y, v in enumerate(residual))
                   for a in range(1, len(residual)))
        for x, value in enumerate(table):
            sx = syndrome(x, p)
            if not sx & ((1 << done) - 1):
                assert value == residual[x >> (2 * done)]
                if sx & (1 << done):
                    assert value
    assert all(x - y == 102 for x, y in zip(potentials, potentials[1:]))
    leaf = [x for x, v in enumerate(table) if not v]
    assert len(leaf) == 3 ** p
    assert set(syndrome(x, p) for x in range(1 << n)) == set(range(1 << p))
    rank = len(basis(feature(x, n) for x in leaf)[1])
    assert rank == 1 + n + n * (n - 1) // 2 - p
    for coeff in range(1 << p):
        q = [(coeff & syndrome(x, p)).bit_count() & 1 for x in range(1 << n)]
        rows = [sum((q[(1 << i) ^ (1 << j)] ^ q[1 << i] ^ q[1 << j] ^ q[0]) << j
                    for j in range(n)) for i in range(n)]
        assert len(basis(rows)[1]) == 2 * coeff.bit_count()
    for x in range(1 << n):
        # Three possible lines in each allowed local triple.
        lines = [[(0, 1), (0, 2), (1, 2)] for _ in range(p)]
        choices = [sum(((x >> (2 * i)) & 3) in line for line in lines[i]) for i in range(p)]
        multiplicity = 1
        for count in choices:
            multiplicity *= count
        assert multiplicity == (2 ** p if x in leaf else 0)
    return potentials


def aff(form, x):
    return (form & 1) ^ ((form >> 1) & x).bit_count() % 2


def rand_lits(rng, n, count):
    while True:
        v = [rng.randrange(1, 1 << n) for _ in range(count)]
        if len(basis(v)[1]) == count:
            return [(w << 1) | rng.getrandbits(1) for w in v]


def local(rng, n, kind):
    forms = rand_lits(rng, n, {"affine": 1, "triple": 2, "singleton": 2, "graph": 3}[kind])
    # Terms are lists of affine forms to set to zero. All nonzero weights in a given
    # identity equal 1/denominator, including for a signed affine form.
    if kind == "affine":
        a, = forms
        return lambda x: not aff(a, x), [[a]], 1, 1
    if kind == "triple":
        a, b = forms
        return lambda x: not (aff(a, x) & aff(b, x)), [[a], [b], [a ^ b ^ 1]], 2, 1
    if kind == "singleton":
        a, b = forms
        return lambda x: aff(a, x) & aff(b, x), [[a ^ 1, b ^ 1]], 1, 2
    a, b, c = forms
    return lambda x: aff(c, x) == aff(a, x) * aff(b, x), [[a, c], [a ^ 1, b ^ c]], 1, 2


def check_mixtures():
    rng = Random(424242)
    kinds = ("affine", "triple", "singleton", "graph")
    totals = [0, 0]
    for count in range(1, 5):
        for seq in product(kinds, repeat=count):
            n = 5
            tests = [local(rng, n, kind) for kind in seq]
            variety = {x for x in range(1 << n) if all(q[0](x) for q in tests)}
            denominator = 2 ** seq.count("triple")
            terms = list(product(*(q[1] for q in tests)))
            assert len(terms) == 3 ** seq.count("triple") * 2 ** seq.count("graph")
            min_dim = max(0, n - sum(q[3] for q in tests))
            volume = [0] * (1 << n)
            for cell in terms:
                flat = {x for x in range(1 << n) if not any(aff(f, x) for forms in cell for f in forms)}
                assert is_affine(flat) and (not flat or len(flat) >= 1 << min_dim)
                for x in flat:
                    volume[x] += 1
            assert all(w == denominator * (x in variety) for x, w in enumerate(volume))
            totals[0] += 1
            totals[1] += bool(variety)
    return totals


if __name__ == "__main__":
    for p in range(1, 6):
        print(f"p={p}: leaf size {3**p}, residual potentials {check_tree(p)}.")
    total, nonempty = check_mixtures()
    print(f"Verified affine-cover identities and flat dimensions on {total} signed systems ({nonempty} nonempty).")
~~~~~~~

</details>

<a id="src-sixbit-sixbit-certificate-json"></a>

<details>
<summary>sixbit/sixbit_certificate.json</summary>

<!-- master-source sixbit/sixbit_certificate.json c7e456b458c39e6f566f17072fb5a4c2c8618f23481bdef981039c2f86ec54db -->
~~~~~~~json
{
  "n": 6,
  "table": "0xc2f161c47adf83b0",
  "first_disperser_threshold": 24,
  "colors": [
    {
      "color": 0,
      "color_class_size": 32,
      "feature_rank": 22,
      "outside_rows_represented": 32,
      "forbidden_representations": 32768,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          8
        ],
        [
          13,
          10
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          13
        ],
        [
          9,
          14
        ],
        [
          8,
          14
        ]
      ],
      "largest_monochromatic_variety": 23,
      "zero_set_mask": "0x390e1e3284205849",
      "equation_masks": [
        "0x38eb2",
        "0x231694",
        "0x19ff68"
      ]
    },
    {
      "color": 1,
      "color_class_size": 32,
      "feature_rank": 22,
      "outside_rows_represented": 32,
      "forbidden_representations": 32768,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          6
        ],
        [
          14,
          8
        ],
        [
          13,
          9
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          13
        ]
      ],
      "largest_monochromatic_variety": 23,
      "zero_set_mask": "0xc09061c47a4883b0",
      "equation_masks": [
        "0x6e019",
        "0x398742",
        "0x245880"
      ]
    }
  ]
}
~~~~~~~

</details>

<a id="src-sixbit-sixbit-closure-py"></a>

<details>
<summary>sixbit/sixbit_closure.py</summary>

<!-- master-source sixbit/sixbit_closure.py e59918ae82a6ab014164512f3f5c4f6b73732daecc87e4c77546daa27bad3f7c -->
~~~~~~~python
"""Exact six-variable quadratic-disperser boundary by binary linear algebra and bitset subset transforms."""

from __future__ import annotations

import argparse
from itertools import combinations
import json
from pathlib import Path


def rem(x, modulus):
    while x and x.bit_length() >= modulus.bit_length():
        x ^= modulus << (x.bit_length() - modulus.bit_length())
    return x


def mul(x, y):
    out = 0
    while y:
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
    return rem(out, 0x43)


def trace(x):
    s = 0
    for _ in range(6):
        s ^= x
        x = mul(x, x)
    assert s in (0, 1)
    return s


def make_table():
    assert all(rem(0x43, d) for degree in range(1, 4) for d in range(1 << degree, 2 << degree))
    word = 0
    for x in range(64):
        x2 = mul(x, x)
        x3 = mul(x, x2)
        x7 = mul(x3, mul(x2, x2))
        word |= trace(mul(3, x7) ^ mul(2, x3)) << x
    coefficients = [(word >> x) & 1 for x in range(64)]
    for j in range(6):
        for x in range(64):
            if x & (1 << j):
                coefficients[x] ^= coefficients[x ^ (1 << j)]
    assert max(x.bit_count() for x in range(64) if coefficients[x]) == 3
    return word


def points(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def features(x):
    return 1 | (x << 1) | sum(((x >> i) & (x >> j) & 1) << (7 + k)
                              for k, (i, j) in enumerate(combinations(range(6), 2)))


def represent(x, basis):
    witness = 0
    while x and basis[x.bit_length() - 1] is not None:
        row, idx = basis[x.bit_length() - 1]
        x ^= row
        witness ^= idx
    return x, witness


def make_basis(rows):
    basis = [None] * 22
    kernel = []
    for i, row in enumerate(rows):
        rest, w = represent(row, basis)
        w ^= 1 << i
        if rest:
            basis[rest.bit_length() - 1] = (rest, w)
        else:
            kernel.append(w)
    return basis, kernel


def xor_values(rows):
    values = [0]
    for row in rows:
        values.extend([v ^ row for v in values])
    return values


def forbidden_masks(main, others):
    rows = [features(x) for x in main]
    basis, kernel = make_basis(rows)
    p = len(rows) // 2
    low_mask = (1 << p) - 1
    left_values, right_values = xor_values(rows[:p]), xor_values(rows[p:])
    zero = [0]
    for w in kernel:
        zero.extend([t ^ w for t in zero])
    assert len(set(zero)) == 1 << len(kernel)
    forbidden = []
    outside_represented = 0
    for x in others:
        rest, part = represent(features(x), basis)
        if not rest:
            group = [part ^ t for t in zero]
            assert all(left_values[w & low_mask] ^ right_values[w >> p] == features(x) for w in group)
            forbidden.extend(group)
            outside_represented += 1
    assert 0 not in forbidden and len(set(forbidden)) == len(forbidden)
    return forbidden, len(rows) - len(kernel), outside_represented


def right_containments(width, weight):
    """Bit i of each result says right choice i contains the indexed support."""
    choices = [v for v in range(1 << width) if v.bit_count() == weight]
    options = (1 << len(choices)) - 1
    raw = [bytearray((len(choices) + 7) // 8) for _ in range(width)]
    for i, v in enumerate(choices):
        for j in points(v):
            raw[j][i >> 3] |= 1 << (i & 7)
    single = [int.from_bytes(buf, "little") for buf in raw]
    contain = [options] + [0] * ((1 << width) - 1)
    for v in range(1, len(contain)):
        low = v & -v
        contain[v] = contain[v ^ low] & single[low.bit_length() - 1]
    return choices, options, contain


def maximum_left(main_count, forbidden, right_weight):
    p = main_count // 2
    low_mask = (1 << p) - 1
    options, all_right, right_contain = right_containments(main_count - p, right_weight)
    bad = [0] * (1 << p)
    for support in forbidden:
        bad[support & low_mask] |= right_contain[support >> p]
    # For left selection L, union the right choices forbidden by every f_left subset of L.
    for j in range(p):
        stride = 1 << j
        for start in range(stride, len(bad), 2 * stride):
            for i in range(start, start + stride):
                if bad[i] != all_right:
                    bad[i] |= bad[i - stride]
    best_weight = -1
    selected = None
    for left, excluded in enumerate(bad):
        if excluded != all_right and left.bit_count() > best_weight:
            allowed = all_right ^ excluded
            right_index = (allowed & -allowed).bit_length() - 1
            selected = left | (options[right_index] << p)
            best_weight = left.bit_count()
    return best_weight, selected


def equations(selected):
    basis, _ = make_basis([features(x) for x in selected])
    eqs = []
    for j, pivot in enumerate(basis):
        if pivot is not None:
            continue
        q = 1 << j
        for i, item in enumerate(basis):
            if item is not None and (item[0] & q).bit_count() % 2:
                q ^= 1 << i
        eqs.append(q)
    while len(eqs) > 6:
        syndromes = {sum(((features(x) & q).bit_count() % 2) << i for i, q in enumerate(eqs))
                     for x in range(64)}
        miss = next(w for w in range(1, 65) if w not in syndromes)
        j = miss.bit_length() - 1
        eqs = [q ^ (eqs[j] if miss >> i & 1 else 0) for i, q in enumerate(eqs) if i != j]
    actual = [x for x in range(64) if all((features(x) & q).bit_count() % 2 == 0 for q in eqs)]
    assert actual == sorted(selected)
    return eqs


def small_crosscheck():
    # A subset of the four-bit cube containing actual Veronese dependencies.
    main = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11]
    others = [x for x in range(16) if x not in main]
    forbidden, _, _ = forbidden_masks(main, others)
    assert forbidden
    p = len(main) // 2
    direct = [-1] * (len(main) - p + 1)
    for selected in range(1 << len(main)):
        basis, _ = make_basis([features(main[j]) for j in points(selected)])
        safe = all(represent(features(x), basis)[0] for x in others)
        assert safe == all(selected & f != f for f in forbidden)
        if safe:
            t = (selected >> p).bit_count()
            direct[t] = max(direct[t], (selected & ((1 << p) - 1)).bit_count())
    for t, answer in enumerate(direct):
        assert maximum_left(len(main), forbidden, t)[0] == answer


def solve_color(table, color):
    main = [x for x in range(64) if table >> x & 1 == color]
    other = [x for x in range(64) if table >> x & 1 != color]
    forbidden, rank, outside_represented = forbidden_masks(main, other)
    p = len(main) // 2
    best, witness = -1, None
    slices = []
    for t in reversed(range(len(main) - p + 1)):
        # The unexamined slices are bounded by their whole left half plus t.
        if p + t <= best:
            break
        maximum, selected = maximum_left(len(main), forbidden, t)
        slices.append([t, maximum])
        if maximum >= 0 and maximum + t > best:
            best, witness = maximum + t, selected
    assert witness is not None and witness.bit_count() == best
    selected = [main[i] for i in points(witness)]
    eqs = equations(selected)
    return {
        "color": color, "color_class_size": len(main), "feature_rank": rank,
        "outside_rows_represented": outside_represented, "forbidden_representations": len(forbidden),
        "right_weight_and_maximum_left_weight": slices, "largest_monochromatic_variety": best,
        "zero_set_mask": hex(sum(1 << x for x in selected)),
        "equation_masks": [hex(q) for q in eqs],
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write-certificate", type=Path, help="Write recomputed boundary data as JSON.")
    args = ap.parse_args()
    small_crosscheck()
    table = make_table()
    assert table == 0xc2f161c47adf83b0 and table.bit_count() == 32
    cs = []
    for color in (0, 1):
        c = solve_color(table, color)
        cs.append(c)
        print(f"Color {color}: rank {c['feature_rank']}, {c['forbidden_representations']:,} "
              f"representations, largest certified variety {c['largest_monochromatic_variety']}, "
              f"equations {c['equation_masks']}", flush=True)
    cutoff = 1 + max(c['largest_monochromatic_variety'] for c in cs)
    result = {"n": 6, "table": hex(table), "first_disperser_threshold": cutoff, "colors": cs}
    if args.write_certificate:
        args.write_certificate.write_text(json.dumps(result, indent=2) + "\n", encoding="ascii")
    else:
        stored = json.loads(Path(__file__).with_name("sixbit_certificate.json").read_text(encoding="ascii"))
        assert result == stored
    k = min(len(c["equation_masks"]) for c in cs if c["largest_monochromatic_variety"] == cutoff - 1)
    print(f"First threshold over every allowed system with K >= {k}: {cutoff}.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-sixbit-sixbit-robust-py"></a>

<details>
<summary>sixbit/sixbit_robust.py</summary>

<!-- master-source sixbit/sixbit_robust.py 4505cd5325b49161d986d8d5189cc8fd9b00702bc68edb64eadfedfb41a8b0ea -->
~~~~~~~python
"""Exact two-of-each-color threshold for the six-bit cubic in sixbit_closure.py."""

import argparse
import json
from pathlib import Path

from sixbit_closure import (
    equations, features, make_basis, make_table, maximum_left, points, represent, solve_color, xor_values,
)


def symmetries(table):
    # Only these two explicit affine automorphisms up to output complement are needed.
    data = [(9, (48, 20, 53, 51, 50, 27)), (16, (41, 47, 44, 8, 16, 32))]
    actions = []
    for offset, cols in data:
        perm = []
        for x in range(64):
            y = offset
            for j in points(x):
                y ^= cols[j]
            perm.append(y)
        assert len(set(perm)) == 64
        assert all((table >> x ^ table >> perm[x]) & 1 for x in range(64))
        actions.append(perm)
    remain = set(range(64))
    orbits = []
    while remain:
        seen = set()
        pending = [min(remain)]
        while pending:
            x = pending.pop()
            if x not in seen:
                seen.add(x)
                pending.extend(p[x] for p in actions)
        remain -= seen
        orbits.append(sorted(seen))
    return orbits


def solve_exception(table, orbit):
    z = orbit[0]
    color = (table >> z) & 1
    main = [x for x in range(64) if table >> x & 1 != color]
    forbidden_points = [x for x in range(64) if table >> x & 1 == color and x != z]
    rows = [features(x) for x in main]
    basis, kernel = make_basis(rows)
    p = len(main) // 2
    low_mask = (1 << p) - 1
    left_values, right_values = xor_values(rows[:p]), xor_values(rows[p:])
    choices = [0]
    for w in kernel:
        choices.extend([u ^ w for u in choices])
    forbidden = []
    for o in forbidden_points:
        for target in (features(o), features(o) ^ features(z)):
            rest, u = represent(target, basis)
            if not rest:
                group = [u ^ w for w in choices]
                assert all(left_values[w & low_mask] ^ right_values[w >> p] == target for w in group)
                forbidden.extend(group)
    assert len(forbidden) == len(set(forbidden)) == 62 * 1024 and 0 not in forbidden
    best, witness = -1, None
    slices = []
    for t in reversed(range(len(main) - p + 1)):
        if p + t <= best:
            break
        maximum, selected = maximum_left(len(main), forbidden, t)
        slices.append([t, maximum])
        if maximum >= 0 and maximum + t > best:
            best, witness = maximum + t, selected
    selected = [main[i] for i in points(witness)] + [z]
    eqs = equations(selected)
    assert len(selected) == best + 1 and sum((table >> x & 1) == color for x in selected) == 1
    return {"exception": z, "exception_color": color, "orbit": orbit, "largest_one_exception_variety": best + 1,
            "right_weight_and_maximum_left_weight": slices,
            "zero_set_mask": hex(sum(1 << x for x in selected)), "equations": [hex(q) for q in eqs]}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write-certificate", type=Path, help="Write recomputed results as JSON.")
    args = ap.parse_args()
    table = make_table()
    result = []
    for orbit in symmetries(table):
        entry = solve_exception(table, orbit)
        result.append(entry)
        print(f"Exception {orbit[0]:2d}, orbit of {len(orbit)}: maximum {entry['largest_one_exception_variety']}.",
              flush=True)
    mono = max(solve_color(table, color)["largest_monochromatic_variety"] for color in (0, 1))
    cutoff = 1 + max(mono, max(e["largest_one_exception_variety"] for e in result))
    answer = {"n": 6, "b": 2, "table": hex(table), "first_extractor_threshold": cutoff, "orbits": result}
    if args.write_certificate:
        args.write_certificate.write_text(json.dumps(answer, indent=2) + "\n", encoding="ascii")
    else:
        stored = json.loads(Path(__file__).with_name("sixbit_robust_certificate.json").read_text(encoding="ascii"))
        assert answer == stored
    k = min(len(e["equations"]) for e in result if e["largest_one_exception_variety"] == cutoff - 1)
    print(f"First threshold for two points of each color at K >= {k}: {cutoff}.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-sixbit-sixbit-robust-certificate-json"></a>

<details>
<summary>sixbit/sixbit_robust_certificate.json</summary>

<!-- master-source sixbit/sixbit_robust_certificate.json 67f3c4f173f32eff0827800cd236d3d93e5f7b29119fb921cb727ab2b37801a2 -->
~~~~~~~json
{
  "n": 6,
  "b": 2,
  "table": "0xc2f161c47adf83b0",
  "first_extractor_threshold": 26,
  "orbits": [
    {
      "exception": 0,
      "exception_color": 0,
      "orbit": [
        0,
        9,
        10,
        16,
        46,
        49,
        55,
        59
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          7
        ],
        [
          14,
          8
        ],
        [
          13,
          9
        ],
        [
          12,
          10
        ],
        [
          11,
          12
        ],
        [
          10,
          12
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x82c061c45a5e8191",
      "equations": [
        "0x2659a2",
        "0x20c904",
        "0x198240"
      ]
    },
    {
      "exception": 1,
      "exception_color": 0,
      "orbit": [
        1,
        35,
        54,
        57
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          6
        ],
        [
          14,
          9
        ],
        [
          13,
          10
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          12
        ],
        [
          9,
          13
        ],
        [
          8,
          13
        ]
      ],
      "zero_set_mask": "0x42f161c452c98032",
      "equations": [
        "0x22536b",
        "0x7f004",
        "0x26b250"
      ]
    },
    {
      "exception": 2,
      "exception_color": 0,
      "orbit": [
        2,
        13,
        29,
        63
      ],
      "largest_one_exception_variety": 25,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          6
        ],
        [
          14,
          7
        ],
        [
          13,
          8
        ],
        [
          12,
          10
        ],
        [
          11,
          13
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ]
      ],
      "zero_set_mask": "0xc01061c47a5b8334",
      "equations": [
        "0x1ec07d",
        "0x398742",
        "0x245880"
      ]
    },
    {
      "exception": 3,
      "exception_color": 0,
      "orbit": [
        3,
        22,
        26,
        28,
        36,
        39,
        45,
        61
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          5
        ],
        [
          14,
          7
        ],
        [
          13,
          9
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          12
        ],
        [
          9,
          14
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x82d1614068dc81b8",
      "equations": [
        "0x247499",
        "0x3946c4"
      ]
    },
    {
      "exception": 4,
      "exception_color": 1,
      "orbit": [
        4,
        38,
        51,
        60
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          8
        ],
        [
          13,
          10
        ],
        [
          12,
          11
        ],
        [
          11,
          11
        ],
        [
          10,
          12
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x310e1e3a84205859",
      "equations": [
        "0x2e81e2",
        "0xe19c4",
        "0x2d0f50"
      ]
    },
    {
      "exception": 5,
      "exception_color": 1,
      "orbit": [
        5,
        12,
        15,
        21,
        43,
        50,
        52,
        62
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          8
        ],
        [
          13,
          9
        ],
        [
          12,
          10
        ],
        [
          11,
          11
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x31068c1b84205c6b",
      "equations": [
        "0x231694",
        "0x47538"
      ]
    },
    {
      "exception": 6,
      "exception_color": 0,
      "orbit": [
        6,
        19,
        25,
        31,
        33,
        34,
        40,
        56
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          7
        ],
        [
          14,
          8
        ],
        [
          13,
          10
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          12
        ],
        [
          9,
          14
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x82f061c062cc81f0",
      "equations": [
        "0x6e019",
        "0x7f004",
        "0x1c2240"
      ]
    },
    {
      "exception": 7,
      "exception_color": 1,
      "orbit": [
        7,
        8,
        24,
        58
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          7
        ],
        [
          13,
          9
        ],
        [
          12,
          11
        ],
        [
          11,
          11
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x2d089a3b842048cd",
      "equations": [
        "0x22cca2",
        "0x71638"
      ]
    },
    {
      "exception": 11,
      "exception_color": 0,
      "orbit": [
        11,
        17,
        30,
        41
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          6
        ],
        [
          14,
          9
        ],
        [
          13,
          10
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          13
        ]
      ],
      "zero_set_mask": "0xc29161c47a4888b0",
      "equations": [
        "0x3d8609",
        "0x2659a2",
        "0x1f3e90"
      ]
    },
    {
      "exception": 14,
      "exception_color": 0,
      "orbit": [
        14,
        20,
        27,
        44
      ],
      "largest_one_exception_variety": 23,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          6
        ],
        [
          14,
          8
        ],
        [
          13,
          9
        ],
        [
          12,
          10
        ],
        [
          11,
          11
        ],
        [
          10,
          12
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ],
        [
          7,
          14
        ]
      ],
      "zero_set_mask": "0x42b161c462c340b0",
      "equations": [
        "0x5c239",
        "0x1e1d92",
        "0x7f004"
      ]
    },
    {
      "exception": 18,
      "exception_color": 1,
      "orbit": [
        18,
        32,
        47,
        48
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          7
        ],
        [
          13,
          9
        ],
        [
          12,
          11
        ],
        [
          11,
          11
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x2d0e883b8524184a",
      "equations": [
        "0x231863",
        "0x134b4",
        "0x71008"
      ]
    },
    {
      "exception": 23,
      "exception_color": 1,
      "orbit": [
        23,
        37,
        42,
        53
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          7
        ],
        [
          13,
          8
        ],
        [
          12,
          10
        ],
        [
          11,
          11
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x2d040c3a85a0744e",
      "equations": [
        "0x62197",
        "0x187b58",
        "0x1c0b60"
      ]
    }
  ]
}
~~~~~~~

</details>

<a id="src-source-limit-source-limit-py"></a>

<details>
<summary>source_limit/source_limit.py</summary>

<!-- master-source source_limit/source_limit.py e8dc07dee785bac0c1e7de55c0845a1aacaa9d13be18380079bf30da384388d1 -->
~~~~~~~python
"""Construct and test large quadratic varieties that avoid polynomial image sources."""

from itertools import combinations, combinations_with_replacement, product
from math import comb
from functools import reduce
from operator import xor


def remainder(a, divisor):
    while a.bit_length() >= divisor.bit_length():
        a ^= divisor << (a.bit_length() - divisor.bit_length())
    return a


def field_modulus(d):
    # Trial division is polynomial in the payload length when d is logarithmic.
    for candidate in range((1 << d) | 1, 1 << (d + 1), 2):
        if all(remainder(candidate, f) for f in range(2, 1 << (d // 2 + 1))):
            return candidate
    raise AssertionError("Irreducible modulus missing")


def field_multiply(a, b, modulus):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        b >>= 1
    return remainder(value, modulus)


def evaluate_payload(x, d, blocks, point, modulus):
    value = 0
    mask = (1 << d) - 1
    for i in reversed(range(blocks)):
        value = field_multiply(value, point, modulus) ^ ((x >> (d * i)) & mask)
    return value


def greedy_tests(d, k):
    size = 1 << (k + 1)
    uncovered = {
        sum(1 << v for v in items)
        for t in range(1, min(1 << d, size) + 1)
        for items in combinations(range(1 << d), t)
    }
    # An affine form is encoded by d linear bits and the constant at bit d.
    tables = {
        a: sum((((a >> d) ^ (a & x).bit_count()) & 1) << x for x in range(1 << d))
        for a in range(1 << (d + 1))
    }
    candidates = {}
    for forms in combinations_with_replacement(tables, k + 1):
        mask = (1 << (1 << d)) - 1
        for f in forms:
            mask &= tables[f]
        if mask:
            candidates.setdefault(mask, forms)
    output = []
    while uncovered:
        best = max(candidates, key=lambda tab: sum((tab & s).bit_count() & 1 for s in uncovered))
        missed = {s for s in uncovered if (s & best).bit_count() % 2 == 0}
        assert size * (len(uncovered) - len(missed)) >= len(uncovered)
        output.append(candidates.pop(best))
        uncovered = missed
    return output


def inner_tests(d, k):
    size = 1 << (k + 1)
    count = sum(comb(d, i) for i in range(min(d, k + 1) + 1))
    if count <= size * (size + 2) * d:
        # The product isolating a point is a sum of these coordinate monomials.
        return [
            tuple(1 << bit for bit in indices)
            for t in range(min(d, k + 1) + 1)
            for indices in combinations(range(d), t)
        ]
    return greedy_tests(d, k)


def construct(payload_bits, k=2):
    """Return a list of pairwise-product instructions for the uniquely lifted bits.

    A linear form is (variable-bit mask, constant bit). Multiplication of two
    such forms is one rank-at-most-two equation for its new variable.
    """
    size = 1 << (k + 1)
    d = 1
    while (1 << d) < comb(size, 2) * ((payload_bits - 1) // d) + 1:
        d += 1
    blocks = (payload_bits + d - 1) // d
    points = comb(size, 2) * (blocks - 1) + 1
    modulus = field_modulus(d)
    tests = inner_tests(d, k)
    instructions = []
    one = (0, 1)
    for point in range(points):
        columns = [evaluate_payload(1 << i, d, blocks, point, modulus)
                   for i in range(payload_bits)]
        def pullback(form):
            mask = sum(((form & c).bit_count() % 2) << i for i, c in enumerate(columns))
            return (mask, form >> d)

        for factors in tests:
            if len(factors) < 2:
                value = pullback(factors[0]) if factors else one
                instructions.append((value, one))
                continue
            first = pullback(factors[0])
            for form in factors[1:]:
                instructions.append((first, pullback(form)))
                first = (1 << (payload_bits + len(instructions) - 1), 0)
    return instructions, d, points


def bit(form, word):
    mask, constant = form
    return (mask & word).bit_count() % 2 ^ constant


def lift(x, payload_bits, instructions):
    word = x
    for i, (a, b) in enumerate(instructions, payload_bits):
        assert a[0] < 1 << i and b[0] < 1 << i
        word |= (bit(a, word) & bit(b, word)) << i
    return word


def check_small_sums(points, bound):
    # Equal sums on two distinct subsets of size <= bound/2 yield a forbidden
    # nonempty symmetric difference. Every forbidden subset has such a split.
    seen = set()
    for i in range(bound // 2 + 1):
        for chosen in combinations(points, i):
            value = reduce(xor, chosen, 0)
            assert value not in seen
            seen.add(value)
    return len(seen)


def main():
    print("quadratic equations from affine factors, with payload bits as a prefix")
    for m in (3, 4, 5, 6):
        instructions, d, outer = construct(m)
        points = [lift(x, m, instructions) for x in range(1 << m)]
        count = check_small_sums(points, 8)
        print(f"m={m}, n={m+len(instructions)}, outer field bits={d}, "
              f"evaluations={outer}, distinct subset sums through weight 4={count:,}")
        if m == 3:
            maximum = 0
            admissible = 0
            for sample in combinations_with_replacement(points, 8):
                if reduce(xor, sample, 0) == 0:
                    assert all(sample.count(y) % 2 == 0 for y in set(sample))
                    maximum = max(maximum, len(set(sample)))
                    admissible += 1
            assert maximum == 4
            print(f"All {comb(15,8):,} output multisets checked, {admissible} "
                  f"with degree-two cube parity, largest support {maximum}.")
    # Exercise the general greedy route separately, including its per-round guarantee.
    tests = greedy_tests(3, 2)
    found = set()
    for forms in tests:
        table = 0
        for x in range(8):
            if all(((a >> 3) ^ (a & x).bit_count()) & 1 for a in forms):
                table |= 1 << x
        found.update(s for s in range(1, 256) if (s & table).bit_count() % 2)
    assert len(found) == 255
    # Verify that a 3-cube through an arbitrary origin has pairwise independent
    # distinct indexed vertices, allowing repeated seed values.
    for a, b in combinations(range(8), 2):
        counts = [0] * 4
        for x, v1, v2, v3 in product(range(2), repeat=4):
            h = v1 | (v2 << 1) | (v3 << 2)
            i, j = x ^ ((a & h).bit_count() % 2), x ^ ((b & h).bit_count() % 2)
            counts[2*i+j] += 1
        assert counts == [4,4,4,4]
    for b in range(1, 8):
        u = next(v for v in range(1, 8) if v != b)
        w = next(v for v in range(1, 8) if v not in (b, u, b ^ u))
        signatures = set()
        for x, v1, v2, v3 in product(range(2), repeat=4):
            h = v1 | (v2 << 1) | (v3 << 2)
            signatures.add(tuple(x ^ ((a & h).bit_count() % 2) for a in (0, b, u, w)))
        assert len(signatures) == 16
    print(f"Greedy inner family detects all 255 subsets with {len(tests)} tests; "
          "28 pair marginals and seven collision-partner affine bases are independent.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>
