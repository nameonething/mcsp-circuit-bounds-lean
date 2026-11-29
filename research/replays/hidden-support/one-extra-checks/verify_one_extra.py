"""Independent finite checks of the one-repeated-wire support extractor.

Run with Python 3.10+ from any directory. The sibling implementation supplies
only the public functions under test, never the reference scalar calculations.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "one-extra-wire"))
import one_extra as impl


def bit_list(mask):
    return [1 << b for b in range(mask.bit_length()) if mask & (1 << b)]


@cache
def all_subsets(mask):
    answer = [0]
    for b in bit_list(mask):
        answer += [s | b for s in answer]
    return tuple(answer)


def insert(vector, pivots, p=3):
    line = list(vector)
    for j in range(len(line)):
        a = line[j] % p
        if not a:
            continue
        if j in pivots:
            line = [(x - a * y) % p for x, y in zip(line, pivots[j])]
        else:
            inv = pow(a, -1, p)
            pivots[j] = [(x * inv) % p for x in line]
            return True
    return False


def reference_basis(points, coords, p=3):
    # Greedy linear independence in lexicographic monomial order. No
    # projection, recursive union/intersection, or production basis code.
    bits = bit_list(coords)
    order = sorted(all_subsets(coords), key=lambda s: tuple(bool(s & b) for b in bits))
    pivots = {}
    return {s for s in order if insert([int(s & x == s) for x in sorted(points)], pivots, p)}


def determinant(matrix):
    if not matrix:
        return 1
    a = [row[:] for row in matrix]
    sign, prior = 1, 1
    for i in range(len(a) - 1):
        pivot = next((k for k in range(i, len(a)) if a[k][i]), None)
        if pivot is None:
            return 0
        if i != pivot:
            a[i], a[pivot] = a[pivot], a[i]
            sign *= -1
        for k in range(i + 1, len(a)):
            for j in range(i + 1, len(a)):
                z = a[k][j] * a[i][i] - a[k][i] * a[i][j]
                assert z % prior == 0
                a[k][j] = z // prior
        prior = a[i][i]
    return sign * a[-1][-1]


def check_bases():
    rng = Random(20261129)
    count = nested = 0
    for c in (0, 1, 5, 37, 15, 85):
        points = list(all_subsets(c))
        k = len(points)
        selection_masks = (range(1 << k) if k <= 8 else
                           [0, (1 << k) - 1, *[rng.randrange(1 << k) for _ in range(150)]])
        for selected in selection_masks:
            xs = {x for j, x in enumerate(points) if selected >> j & 1}
            b = impl.separating_tests(xs, c)
            assert len(b) == len(xs)
            assert all(set(all_subsets(t)) <= b and 1 << t.bit_count() <= len(xs) for t in b)
            assert all(reference_basis(xs, c, p) == b for p in (2, 3, 5))
            a = [[int(t & x == t) for x in sorted(xs)] for t in sorted(b)]
            assert abs(determinant(a)) == 1
            for x in set(points) - xs:
                assert b <= impl.separating_tests(xs | {x}, c)
                nested += 1
            count += 1
    print(f"Downward-closed interpolation: {count} sets, {nested} nested extensions;"
          " integer determinant ±1 and independent greedy bases in F2, F3, F5.")


def scalar_moments(values):
    a = list(values)
    n = (len(a) - 1).bit_length()
    for j in range(n):
        bit = 1 << j
        for s in range(len(a)):
            if s & bit:
                a[s] -= a[s ^ bit]
    return (1, *(int(v) ** 2 % 3 for v in a[1:]))


@cache
def four_bins(mask):
    # Enumerate ordered partitions directly, independently of repeated binary
    # square-zero convolution in the implementation.
    bins = []
    bits = bit_list(mask)
    for allocation in product(range(4), repeat=len(bits)):
        parts = [0, 0, 0, 0]
        for bit, j in zip(bits, allocation):
            parts[j] |= bit
        bins.append(tuple(parts))
    return bins


def scalar_correct(m, p, w, s):
    def b(t, context=0):
        return m[t | context] - m[t | context | p]
    terms = sum(b(t0) * (m[t1 | p | w] - m[t1 | p]) *
                (b(t2) - b(t2, w)) * (b(t3) - b(t3, w))
                for t0, t1, t2, t3 in four_bins(s))
    return (m[s | p] - terms) % 3


def truth_from_labels(addresses, selected):
    return [int(address in selected) for address in addresses]


def check_public_features():
    rng = Random(83)
    samples = [
        (2, [0, 1, 2, 3]),
        (3, [0, 1, 2, 3, 3, 2, 1, 0]),
        (3, list(range(8))),
        (4, [rng.randrange(5) for _ in range(16)]),
        (4, [0] * 16),
    ]
    base_checks = corrected_checks = max_degree = 0
    for n, codes in samples:
        coords = (1 << n) - 1
        observed = []
        def public(point):
            a = ("opaque-address", codes[point])
            if a not in observed:
                observed.append(a)
            return a
        m = impl.moments(public)
        mrows = [m(s) for s in range(coords + 1)]
        crows = []
        for p in bit_list(coords):
            for w in all_subsets(coords ^ p)[1:]:
                row = impl.corrected_moments(m, p, w)
                for s in all_subsets(coords ^ p ^ w):
                    polynomial = row(s)
                    max_degree = max([max_degree, *[t.bit_count() for t in polynomial]])
                    assert all(t.bit_count() <= 8 and v in (1, 2) for t, v in polynomial.items())
                    crows.append((p, w, s, polynomial))
        assert set(observed) == {("opaque-address", a) for a in codes}
        for label_vector in range(1 << len(observed)):
            selected = {a for j, a in enumerate(observed) if label_vector >> j & 1}
            numeric = scalar_moments(truth_from_labels(
                [("opaque-address", a) for a in codes], selected))
            def specialize(poly):
                return sum(v for mon, v in poly.items() if mon & ~label_vector == 0) % 3
            assert tuple(map(specialize, mrows)) == numeric
            base_checks += len(mrows)
            for p, w, s, polynomial in crows:
                assert specialize(polynomial) == scalar_correct(numeric, p, w, s)
                corrected_checks += 1
    print(f"Public symbolic identities: {base_checks} baseline and {corrected_checks}"
          f" corrected row specializations, all Boolean decoders per evaluator; observed degree {max_degree}.")


def network_functions(n):
    # Enumerate every live ordered n-gate circuit on n labeled inputs. The
    # five normalized operations cover every essential binary truth function
    # up to signs, including signs of internal wires.
    inputs = [sum(bool(row >> i & 1) << row for row in range(1 << n)) for i in range(n)]
    p = (1 << (1 << n)) - 1
    singletons = sum(1 << (1 << i) for i in range(n))
    functions = set()
    topologies = lists = 0
    for gates in product(*(tuple(combinations(range(n + k), 2)) for k in range(n))):
        fan = [0] * (2 * n)
        for i, j in gates:
            fan[i] += 1
            fan[j] += 1
        if any(x == 0 for x in fan[:-1]):
            continue
        assert max(fan) == 2 and fan.count(2) == 1
        topologies += 1
        def operate(signals, k):
            nonlocal lists
            if k == n:
                table = signals[-1]
                if table & singletons == singletons:
                    functions.add(table)
                    lists += 1
                return
            x, y = (signals[i] for i in gates[k])
            for t in (x & y, x | y, x ^ y, x & (p ^ y), (p ^ x) & y):
                operate(signals + [t], k + 1)
        operate(inputs, 0)
    return sorted(functions), topologies, lists


def check_numeric_circuits():
    totals = Counter()
    for n in (2, 3, 4):
        functions, topologies, lists = network_functions(n)
        core = (1 << n) - 1
        coords = (1 << (n + 1)) - 1  # include an ignored coordinate
        totals["live topologies"] += topologies
        totals["positive circuit lists"] += lists
        totals["different functions"] += len(functions)
        for table in functions:
            m = scalar_moments([(table >> (s & core)) & 1 for s in range(coords + 1)])
            bad = [s for s in all_subsets(coords) if m[s] != int(s & ~core == 0)]
            totals["functions with a missing support coefficient"] += bool(bad)
            for t in bad:
                assert not t & ~core and t
                success = False
                for p in bit_list(t):
                    for w in all_subsets(t ^ p)[1:]:
                        rest = all_subsets(coords ^ p ^ w)
                        repaired = [scalar_correct(m, p, w, s) for s in rest]
                        if all(v == int(s & ~core == 0) for s, v in zip(rest, repaired)):
                            success = True
                assert success, (n, hex(table), t)
                totals["missing rows with a valid witness"] += 1
    print("All-positive one-surplus circuits (one ignored coordinate added):", dict(totals))


def dense_list(coords, all_label_rows, tests_seen):
    # Columns are direct scalar decoder evaluations, not symbolic monomial
    # coefficients. These spans coincide because the Boolean zeta transform
    # is invertible over F3.
    bits = bit_list(coords)
    if not bits:
        return [0]
    if len(bits) == 1:
        return [0, bits[0]]
    cut = len(bits) // 2
    left = dense_list(sum(bits[:cut]), all_label_rows, tests_seen)
    right = dense_list(sum(bits[cut:]), all_label_rows, tests_seen)
    candidates = sorted(i | j for i in left for j in right)
    tests = sorted(reference_basis(candidates, coords))
    tests_seen.update(tests)
    pivots = {}
    for column in zip(*(all_label_rows(t) for t in tests)):
        insert(column, pivots)
    return [x for x in candidates if not insert([int(x & t == t) for t in tests], pivots.copy())]


def check_planted():
    core, coords = 7, 127
    names = ("copper", "indigo", "teal", "ochre")
    def public(point):
        x, y, z = (int(bool(point & (1 << i))) for i in range(3))
        return names[(x ^ y) + 2 * (x ^ z)]
    edges = [(1 << i) | (1 << j) for i in range(3) for j in range(3, 7)]
    labels = {names[i] for i in (1, 2, 3)}  # reference checks only
    points = [public(i) for i in range(coords + 1)]
    values = truth_from_labels(points, labels)
    assert not values[0] and all(values[e] for e in edges)
    assert all(values[1 << i] == (i < 3) for i in range(7))
    covers = [s for s in all_subsets(coords) if all(s & e for e in edges)]
    k = min(int.bit_count(s) for s in covers)
    assert [s for s in covers if s.bit_count() == k] == [core]
    all_m = [scalar_moments(truth_from_labels(points, {names[j] for j in range(4) if d >> j & 1}))
             for d in range(16)]
    prod_tests, ref_tests = set(), set()
    prod_m = impl.moments(public)
    baseline = impl.list_traces(coords, prod_m, prod_tests)
    assert dense_list(coords, lambda s: [m[s] for m in all_m], ref_tests) == baseline
    assert prod_tests == ref_tests and 7 in ref_tests
    assert baseline == list(range(7)) and not any(s in covers for s in baseline)
    derived = {(p, w) for t in ref_tests for p in bit_list(t) for w in all_subsets(t ^ p) if w}
    matches = 0
    for p, w in sorted(derived):
        if (p | w) & ~core:
            continue
        ref = dense_list(coords ^ p ^ w,
                         lambda t: [scalar_correct(m, p, w, t) for m in all_m], set())
        found = impl.list_traces(coords ^ p ^ w, impl.corrected_moments(prod_m, p, w))
        assert ref == found
        matches += core ^ p ^ w in found
    assert matches and impl.recover(public, coords, edges) == core
    star = [1 | 8, 2 | 8, 4 | 8]
    result = impl.recover(public, coords, star)
    assert result is not None and all(result & e for e in star) and result.bit_count() <= 3
    assert impl.recover(public, coords, []) == 0 and impl.recover(public, coords, [0]) is None
    print(f"Strict planted K3,4: baseline {baseline}, zero covers; {matches} anchored lists contain"
          f" the true residual, decoder-free cover {core}, unique optimum size {k}.")
    print(f"Strict-cover-surplus star: optimum 1, hidden support 3, returned verified mask {result}.")


def check_internal_repeat(n):
    core, coords = (1 << n) - 1, (1 << (2 * n + 1)) - 1
    if n == 5:
        p, w = 4, 18  # additional working pivot outside the repeated support
        baseline_want = [0, 3, 4, 7, 24, 27, 28]
        plain_want, repaired_want = [0, 1, 8], [0, 1, 8, 9]
    else:
        assert n == 6
        p, w = 2, 20  # proof-compatible pivot x1 and witness {x2,x4}
        baseline_want = [0, 3, 24, 27, 36, 39, 60]
        plain_want, repaired_want = [1, 9, 33], [1, 9, 33, 41]
    names = ("umber", "jade", "snow", "russet")
    def public(point):
        x0, x1, x2, x3, x4 = (int(bool(point & (1 << i))) for i in range(5))
        shared = x0 ^ x1
        q = x2 ^ int(n == 6 and bool(point & 32))
        return names[(x4 ^ (x3 ^ shared)) + 2 * (shared ^ q)]
    edges = [(1 << i) | (1 << j) for i in range(n) for j in range(n, 2 * n + 1)]
    cube = [public(s) for s in range(coords + 1)]
    values = truth_from_labels(cube, set(names[1:]))
    if n == 5:
        assert sum((1 << s) * values[s] for s in range(32)) == 0xf69f9ff6
    assert values[0] == 0 and all(values[e] for e in edges)
    assert all(values[1 << i] == int(i < n) for i in range(2 * n + 1))
    all_m = [scalar_moments(truth_from_labels(cube, {names[j] for j in range(4) if d >> j & 1}))
             for d in range(16)]
    scalar = all_m[14]
    residual = core ^ p ^ w
    assert scalar[p | w] == 0 and scalar[p | residual] == 0
    assert scalar_correct(scalar, p, w, residual) == 1
    m = impl.moments(public)
    tests, direct_tests = set(), set()
    baseline = impl.list_traces(coords, m, tests)
    assert dense_list(coords, lambda t: [mom[t] for mom in all_m], direct_tests) == baseline
    assert tests == direct_tests and p | w in tests
    assert baseline == baseline_want and all(not all(s & e for e in edges) for s in baseline)
    rest = coords ^ p ^ w
    ordinary = impl.list_traces(rest, lambda t: m(t | p))
    repaired = impl.list_traces(rest, impl.corrected_moments(m, p, w))
    assert ordinary == dense_list(rest, lambda t: [mom[t | p] for mom in all_m], set()) == plain_want
    assert repaired == dense_list(rest, lambda t: [scalar_correct(mom, p, w, t)
                                                   for mom in all_m], set()) == repaired_want
    if n == 5:
        # In this fixture the proof-compatible pivot also works, although no
        # nonzero numerical correction is needed after that choice of pins.
        p2, w2 = 2, 20
        assert p2 | w2 in tests
        assert core ^ p2 ^ w2 in impl.list_traces(coords ^ p2 ^ w2, impl.corrected_moments(m, p2, w2))
    else:
        assert p & 3 and not (w & 3)
        assert [s for s in all_subsets(residual) if scalar[p | s] == 0
                and scalar_correct(scalar, p, w, s) == 1] == [40, 41]
    best_size = min(s.bit_count() for s in all_subsets(coords) if all(s & e for e in edges))
    assert [s for s in all_subsets(coords) if s.bit_count() == best_size and all(s & e for e in edges)] == [core]
    assert impl.recover(public, coords, edges) == core
    print(f"Internal repeat K{n},{n+1}: baseline {baseline}, no cover; logged failed test {p|w},"
          f" pivot {p}, witness {w}; uncorrected public list {ordinary}, corrected {repaired}.")
    print(f"Residual {residual} has ordinary scalar row 0 and corrected row 1;"
          f" decoder-free cover {core}, unique optimum {best_size}.")


if __name__ == "__main__":
    check_bases()
    check_public_features()
    check_numeric_circuits()
    check_planted()
    check_internal_repeat(5)
    check_internal_repeat(6)
