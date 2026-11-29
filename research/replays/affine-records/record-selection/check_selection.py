"""Finite checks for advice packing and low-degree outsider-index hitting.

Run with an ordinary Python 3.10+ interpreter.  All set and field operations in
the checks are exact.  No package, randomness, or cryptographic hypothesis is
used by the replay.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd


def ball_size(d, s):
    return sum(comb(d, j) for j in range(s + 1))


def check_low_degree():
    profiles = polynomials = weights_checked = 0
    for d in range(6):
        points = range(1 << d)
        balls = [
            sum(1 << x for x in points if x.bit_count() <= s)
            for s in range(d + 1)
        ]
        for r in range(d + 1):
            monomials = [m for m in points if m.bit_count() <= r]
            if len(monomials) > 16:
                continue
            values = [
                sum(1 << x for x in points if x & m == m) for m in monomials
            ]
            distances = [ball_size(d - r, s - r) for s in range(r, d + 1)]
            minima = [1 << d] * len(distances)
            polynomial = 0
            for step in range(1, 1 << len(values)):
                # Successive binary reflected Gray words change at the
                # least-significant set bit of the ordinary integer step.
                changed = (step & -step).bit_length() - 1
                polynomial ^= values[changed]
                assert polynomial
                for j, lower in enumerate(distances):
                    weight = (polynomial & balls[r + j]).bit_count()
                    assert weight >= lower
                    minima[j] = min(minima[j], weight)
                polynomials += 1
                weights_checked += len(distances)
            assert minima == distances
            profiles += len(minima)
    print(
        f"Low-degree hitting: {polynomials:,} nonzero polynomial/degree cases, "
        f"{weights_checked:,} restricted weights, {profiles} exact minima."
    )


def check_expansion():
    # The ordinary length-four degree-one evaluation code over F_5.  A right
    # vertex is the pair (evaluation point, symbol), among 4 * 5 choices.
    lists = [
        sum(1 << (5 * x + (a * x + b) % 5) for x in range(4))
        for a in range(5) for b in range(5)
    ]
    assert len(set(lists)) == 25 and all(word.bit_count() == 4 for word in lists)
    pair_intersections = Counter(
        (a & b).bit_count() for a, b in combinations(lists, 2)
    )
    triple_neighborhoods = Counter(
        (a | b | c).bit_count() for a, b, c in combinations(lists, 3)
    )
    assert max(pair_intersections) == 1 and min(triple_neighborhoods) == 9

    trapped = Counter()
    bad_sets = 0
    for selected in combinations(range(20), 8):
        bad = sum(1 << x for x in selected)
        trapped[sum((word & bad) == word for word in lists)] += 1
        bad_sets += 1
    assert bad_sets == comb(20, 8) and max(trapped) == 2

    # Four arbitrary bad sets can trap at most eight left vertices. Conversely,
    # assign any eight proposed words to the four sets in pairs. Every pair
    # involves at most eight indices, hence can be trapped by one allowed set.
    counterexample = [lists[j] | lists[j + 1] for j in range(0, 8, 2)]
    assert all(bad.bit_count() <= 8 for bad in counterexample)
    assert all(any(w & bad == w for bad in counterexample) for w in lists[:8])
    assert any(all(w & bad != w for bad in counterexample) for w in lists[:9])
    print(
        f"Advice packing: {sum(triple_neighborhoods.values()):,} triple unions, "
        f"{bad_sets:,} bad sets of size eight, trapped counts "
        f"{dict(sorted(trapped.items()))}; exactly nine choices for four sources."
    )


def check_advice_rounding():
    # Compute floor(2^(power/q)) by integer comparison; no floating logarithms.
    def floor_root(power, q):
        target = 1 << power
        low, high = 1, 1 << (power // q + 1)
        while high - low > 1:
            mid = (high + low) // 2
            if mid**q <= target:
                low = mid
            else:
                high = mid
        return low

    dyadic = general = 0
    for q in range(2, 13):
        for u in range(1, q):
            if gcd(q, u) != 1:
                continue
            for d in range(1, 49):
                power = (q - u) * d + q
                cap = floor_root(power, q)
                for degree_bits in range(1, cap.bit_length()):
                    degree = 1 << degree_bits
                    low = cap // degree
                    high = 4 * q * cap // ((4 * q - 1) * degree)
                    j = power // q - degree_bits
                    assert (1 << j) <= low <= high < (1 << (j + 1))
                    for s in (0, 1, 5, 17):
                        sources = 1 << s
                        assert (sources * low).bit_length() == (sources * high).bit_length() == s + j + 1
                        dyadic += 1
                    for sources in (3, 5, 13, 99):
                        difference = (sources * high).bit_length() - (sources * low).bit_length()
                        assert difference in (0, 1)
                        general += 1
    print(f"Advice rounding: {dyadic:,} exact dyadic and {general:,} general cases.")


def check_robust_dictionary():
    # An arbitrary small map, including collisions; no asymptotic security is
    # claimed.  The decoder must use ranks in its nonimage dictionary.
    d, r, s = 4, 1, 2
    image = {((i * i + i + 7) ^ (i >> 1)) % (2 << d) for i in range(1 << d)}
    dictionary = sorted(set(range(2 << d)) - image)[: 1 << d]
    assert len(dictionary) == 1 << d
    ball = [i for i in range(1 << d) if i.bit_count() <= s]
    assert all(dictionary[i] not in image for i in ball)
    # Pick every nonconstant affine equation and every set of up to three
    # outliers in its one-set, admitting all zeroes as bad.  Directly test
    # the selected raw auxiliary words.  The exact threshold here is four.
    threshold = ball_size(d - r, s - r)
    checks = 0
    for normal in range(1, 1 << d):
        for phase in (0, 1):
            ones = [
                i for i in range(1 << d) if (normal & i).bit_count() % 2 ^ phase
            ]
            zeros = set(dictionary) - {dictionary[i] for i in ones}
            for size in range(threshold):
                for outliers in combinations(ones, size):
                    bad_words = zeros | {dictionary[i] for i in outliers}
                    assert any(dictionary[i] not in bad_words for i in ball)
                    checks += 1
    tight_ones = [i for i in ball if i & 1]
    assert len(tight_ones) == threshold
    tight_bad = {dictionary[i] for i in range(1 << d) if i & 1 == 0}
    tight_bad.update(dictionary[i] for i in tight_ones)
    assert all(dictionary[i] in tight_bad for i in ball)
    print(
        f"Outsider dictionary: {checks:,} robust affine cases, "
        f"{len(ball)} selected words, failure witnessed at {threshold} outliers."
    )


def encode_forest(clauses):
    # Each original edge ID is one literal occurrence. Parallel edges remain
    # valid and exactly one of a parallel pair can enter a spanning forest.
    variables = sorted({abs(value) for clause in clauses for value in clause})
    graph = {("c", c): [] for c in range(len(clauses))}
    graph.update({("v", v): [] for v in variables})
    for c, clause in enumerate(clauses):
        for j, value in enumerate(clause):
            a, b, edge = ("c", c), ("v", abs(value)), (c, j)
            graph[a].append((b, edge))
            graph[b].append((a, edge))

    shape, order, signs = [], [], []
    visited, tree = set(), set()
    roots = 0

    def visit(v):
        visited.add(v)
        shape.append("1")
        order.append(v)
        for w, edge in graph[v]:
            if w not in visited:
                tree.add(edge)
                c, j = edge
                signs.append(str(int(clauses[c][j] < 0)))
                visit(w)
        shape.append("0")

    for v in graph:
        if v not in visited:
            roots += 1
            visit(v)

    renamed = {v: j for j, (kind, v) in enumerate(w for w in order if w[0] == "v")}
    types = "".join("1" if kind == "v" else "0" for kind, _ in order)
    width = (3 * len(clauses)).bit_length()
    extra, feedback = [], 0
    for kind, c in order:
        if kind == "c":
            residual = [v for j, v in enumerate(clauses[c]) if (c, j) not in tree]
            extra.append(f"{len(residual):02b}")
            for value in residual:
                extra.extend((str(int(value < 0)), f"{renamed[abs(value)]:0{width}b}"))
            feedback += len(residual)
    assert feedback == sum(map(len, clauses)) - len(graph) + roots
    word = "".join(shape) + types + "".join(signs) + "".join(extra)
    assert len(word) == 4 * len(graph) - roots + 2 * len(clauses) + feedback * (1 + width)
    return word, len(graph), renamed, feedback


def decode_forest(word, nodes, clauses):
    # The decoder knows only the two displayed size parameters and the bits.
    shape, types = word[: 2 * nodes], word[2 * nodes : 3 * nodes]
    i = 3 * nodes

    def get(width):
        nonlocal i
        value = int(word[i : i + width], 2)
        i += width
        return value

    cnum, vnum = {}, {}
    for u, kind in enumerate(types):
        index = cnum if kind == "0" else vnum
        index[u] = len(index)
    assert len(cnum) == clauses
    output = [[] for _ in range(clauses)]
    stack = []
    next_node = 0
    for char in shape:
        if char == "0":
            stack.pop()
            continue
        u = next_node
        next_node += 1
        if stack:
            parent = stack[-1]
            c, v = (u, parent) if u in cnum else (parent, u)
            signed = (vnum[v] + 1) * (-1 if get(1) else 1)
            output[cnum[c]].append(signed)
        stack.append(u)
    assert len(stack) == 0 and next_node == nodes
    width = (3 * clauses).bit_length()
    for c in range(clauses):
        for _ in range(get(2)):
            negative, v = get(1), get(width)
            assert v < len(vnum)
            output[c].append((v + 1) * (-1 if negative else 1))
    assert i == len(word)
    return output


def check_incidence():
    literals = (-3, -2, -1, 1, 2, 3)
    choices = tuple(combinations_with_replacement(literals, 3))
    formulas = assignments = 0
    feedbacks = Counter()
    for formula in product(choices, repeat=2):
        word, nodes, rename, beta = encode_forest(formula)
        decoded = decode_forest(word, nodes, len(formula))
        expected = [
            sorted((rename[abs(v)] + 1) * (-1 if v < 0 else 1) for v in clause)
            for clause in formula
        ]
        assert sorted(expected) == sorted(sorted(clause) for clause in decoded)
        for assignment in range(1 << len(rename)):
            def evaluate(clauses, index):
                return all(
                    any(bool(assignment >> index[abs(v)] & 1) == (v > 0) for v in clause)
                    for clause in clauses
                )
            assert evaluate(formula, rename) == evaluate(
                decoded, {j + 1: j for j in range(len(rename))}
            )
            assignments += 1
        feedbacks[beta] += 1
        formulas += 1
    print(
        f"Incidence encoding: {formulas:,} signed formulas, {assignments:,} paired "
        f"assignments, cycle-rank histogram {dict(sorted(feedbacks.items()))}."
    )


if __name__ == "__main__":
    from check_planar import run as check_planar

    check_low_degree()
    check_expansion()
    check_advice_rounding()
    check_robust_dictionary()
    check_incidence()
    check_planar()
