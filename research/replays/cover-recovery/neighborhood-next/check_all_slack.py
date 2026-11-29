"""Independent all-slack XOR and nonlinear toggle-subspace checks."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import gcd
from random import Random

from check_neighborhood import graph_data, members, neighborhood, truth_partitions


@cache
def add(space, v):
    return space | sum(1 << (x ^ v) for x in members(space))


def span(vectors):
    space = 1
    for v in vectors:
        space = add(space, v)
    return space


def rank(space):
    return space.bit_count().bit_length() - 1


@cache
def all_spans(vectors):
    spaces = {1}
    for v in vectors:
        spaces.update(add(u, v) for u in tuple(spaces))
    return tuple(sorted(spaces))


def peel(items):
    remaining = list(items)
    groups = {}
    while remaining:
        base, next_items = [], []
        subspace = 1
        for v in remaining:
            if subspace & (1 << v):
                next_items.append(v)
            else:
                base.append(v)
                subspace = add(subspace, v)
        assert base
        d = len(base)
        if d not in groups:
            groups[d] = (subspace, base, Counter())
        bag_space, _, bag = groups[d]
        assert bag_space == subspace
        bag.update(base)
        remaining = next_items
    return groups


def coordinates(basis):
    vector = [0]
    for v in basis:
        vector += [x ^ v for x in vector]
    return tuple(vector), {x: i for i, x in enumerate(vector)}


def parity(v, a):
    return (v & a).bit_count() & 1


def fourier_errors(histogram, sample, d):
    n, m = sum(histogram.values()), len(sample)
    for a in range(1 << d):
        true_ones = sum(count for v, count in histogram.items() if parity(v, a))
        tested = sum(parity(v, a) for v in sample)
        yield Fraction(2 * abs(tested * n - true_ones * m), n * m)


@cache
def choose_sample(counts, d, degree_plus_one):
    hist = dict(counts)
    n = sum(hist.values())
    common = 0
    for count in hist.values():
        common = gcd(common, count)
    cap = 128 * (d + 1) * degree_plus_one ** 2
    if n // common <= cap:
        return tuple(v for v, count in hist.items() for _ in range(count // common))

    # Exact multiplicative-weights derandomization, stopped as soon as the
    # measured Fourier errors meet the target. Each plus/minus potential is a
    # martingale for a draw from the bag. Taking its minimum next sum suffices.
    eta = Fraction(1, 8 * degree_plus_one)
    target = Fraction(1, 4 * degree_plus_one)
    vectors = tuple(hist)
    features = tuple((a, sign) for a in range(1, 1 << d) for sign in (0, 1))
    feature_bits = {v: tuple(parity(v, a) ^ sign for a, sign in features) for v in vectors}
    means = [Fraction(sum(hist[v] * feature_bits[v][i] for v in vectors), n)
             for i in range(len(features))]
    denominators = [1 + eta * mean for mean in means]
    potential = [Fraction(1)] * len(features)
    hits = [0] * len(features)
    sample = []
    while len(sample) < cap:
        discounted = [w / den for w, den in zip(potential, denominators)]
        v = min(vectors, key=lambda x: sum(w for w, bit in zip(discounted, feature_bits[x])
                                          if bit))
        sample.append(v)
        for i, bit in enumerate(feature_bits[v]):
            potential[i] = discounted[i] * (1 + eta * bit)
            hits[i] += bit
        assert sum(potential) <= len(features)
        if all(2 * abs(Fraction(h, len(sample)) - mean) <= target
               for h, mean in zip(hits, means)):
            return tuple(sample)
    raise AssertionError("the proved sample cap was reached")


def solve(columns, closed):
    """Each column is a subspace bit mask. No slack, decoder or period is input."""
    n = len(columns)
    full = (1 << n) - 1
    degree_plus_one = max((x.bit_count() for x in closed), default=1)
    stats = Counter()

    @cache
    def visit(space):
        stats["states"] += 1
        fixed = sum(1 << v for v, col in enumerate(columns) if not col & ~space)
        if any(closed[v] & fixed != (1 << v) for v in members(fixed)):
            return -1
        residual = full ^ neighborhood(fixed, closed)
        best = fixed
        free = residual
        while free:
            v = (free & -free).bit_length() - 1
            best |= 1 << v
            free &= ~closed[v]
        if not residual:
            return best
        reps = []
        for v in members(residual):
            unseen = columns[v] & ~space
            x = (unseen & -unseen).bit_length() - 1
            reps.append(min(x ^ u for u in members(space)))
        for d, (_, basis, bag) in peel(reps).items():
            actual, index = coordinates(basis)
            histogram = tuple(sorted((index[v], count) for v, count in bag.items()))
            sample = choose_sample(histogram, d, degree_plus_one)
            for lower in all_spans(tuple(sorted({actual[x] for x in sample}))):
                if 2 * degree_plus_one * rank(lower) < d:
                    continue
                child = space
                for x in members(lower):
                    child = add(child, x)
                assert rank(child) == rank(space) + rank(lower)
                trial = visit(child)
                if trial >= 0 and trial.bit_count() > best.bit_count():
                    best = trial
        return best

    return visit(1), stats["states"]


def check_targets(columns, edges, subspaces):
    closed, independent, _ = graph_data(len(columns), edges)
    candidate, states = solve(columns, closed)
    assert candidate in independent
    trials = 0
    for hidden in subspaces:
        ignored = sum(1 << v for v, col in enumerate(columns) if not col & ~hidden)
        if ignored in independent:
            assert candidate.bit_count() >= ignored.bit_count()
            trials += 1
    return trials, states


def small_replay():
    spaces2 = all_spans((1, 2, 3))
    edges3 = tuple(combinations(range(3), 2))
    calls = targets = states = 0
    for weights in product(range(4), repeat=3):
        columns = tuple(add(1, x) for x in weights)
        for bits in range(8):
            edges = tuple(edges3[i] for i in members(bits))
            closed, independent, _ = graph_data(3, edges)
            # An edge among always-forced zero columns admits no independent target.
            if sum(1 << v for v, x in enumerate(weights) if not x) not in independent:
                continue
            t, s = check_targets(columns, edges, spaces2)
            calls += 1
            targets += t
            states += s
    rng = Random(351013)
    spaces3 = all_spans(tuple(range(1, 8)))
    for _ in range(90):
        n = rng.randrange(4, 9)
        columns = tuple(rng.choice(spaces3[1:]) for _ in range(n))
        edges = tuple(e for e in combinations(range(n), 2) if rng.randrange(4) == 0)
        t, s = check_targets(columns, edges, spaces3)
        calls += 1
        targets += t
        states += s
    print(f"Finite-state all-slack search: {calls:,} graphs/labelings, {targets:,} eligible "
          f"independent hidden subspace targets and {states:,} visited public states.")


def nonlinear_control():
    # Masked h(s,t)=(s t,s(1-t)), plus two independent address-mask inputs.
    table = tuple((x & 3) ^ (0 if not x & 4 else 1 if x & 8 else 2) for x in range(16))
    relations = truth_partitions(table, 4)
    cols = tuple(sum(1 << a for a in range(4) if p[a] == p[0]) for p in relations)
    assert cols == (3, 5, 15, 9)
    calls = targets = 0
    for mask in range(1 << 6):
        edge_list = tuple(combinations(range(4), 2))
        edges = tuple(edge_list[i] for i in members(mask))
        closed, independent, _ = graph_data(4, edges)
        candidate, _ = solve(cols, closed)
        assert candidate in independent
        calls += 1
        for decoder in range(0, 16, 2):
            if any(not decoder & (1 << table[(1 << a) | (1 << b)]) for a, b in edges):
                continue
            ignored = sum(1 << v for v in range(4) if
                          all(((decoder >> table[x]) ^ (decoder >> table[x ^ (1 << v)])) & 1 == 0
                              for x in range(16)))
            periods = sum(1 << z for z in range(4) if
                          all(((decoder >> x) ^ (decoder >> (x ^ z))) & 1 == 0 for x in range(4)))
            assert ignored == sum(1 << v for v, col in enumerate(cols) if not col & ~periods)
            assert candidate.bit_count() >= ignored.bit_count()
            targets += 1
    print(f"Nonlinear masked encoder: all {calls} four-vertex graphs, {targets} fitted decoders; "
          "toggle-subspace dimensions 1,1,2,1.")


def slack_control():
    stars, isolated = 17, 9
    n = 3 * stars + isolated
    closed = [1 << v for v in range(n)]
    for c in range(stars):
        for v in (stars + 2 * c, stars + 2 * c + 1):
            closed[c] |= 1 << v
            closed[v] |= 1 << c
    weights = (2,) * stars + (1,) * (2 * stars) + (2,) * isolated
    columns = tuple(add(1, x) for x in weights)
    found, states = solve(columns, tuple(closed))
    assert stars + isolated < 2 * stars
    assert found.bit_count() == 2 * stars + isolated
    print(f"Unbounded-slack star family at 17 stars plus 9 isolated essential vertices: "
          f"root greedy has 26, true J has 34, search returns 43 independent vertices "
          f"in {states} states (support deficit 9).")


def numerical_sample():
    rng = Random(8155)
    d = 5
    basis_count = 3000
    hist = Counter()
    for _ in range(basis_count):
        basis = []
        current = 1
        while len(basis) < d:
            v = rng.randrange(1, 1 << d)
            if not current & (1 << v):
                basis.append(v)
                current = add(current, v)
        hist.update(basis)
    sample = choose_sample(tuple(sorted(hist.items())), d, 3)
    error = max(fourier_errors(hist, sample, d))
    assert len(sample) < sum(hist.values()) and error <= Fraction(1, 12)
    n = sum(hist.values())
    spaces = all_spans(tuple(range(1, 1 << d)))
    heavy = 0
    for h in spaces:
        mass = sum(hist[v] for v in members(h))
        found = [v for v in sample if h & (1 << v)]
        assert d * mass <= n * rank(h)
        assert abs(Fraction(len(found), len(sample)) - Fraction(mass, n)) <= Fraction(1, 12)
        if 3 * mass >= n:
            assert 6 * rank(span(found)) >= d
            heavy += 1
    print(f"Exact rational Fourier sampling: 15,000 labeled occurrences in 3,000 "
          f"rank-5 bases, {len(sample)} sampled points, maximum character error "
          f"{error} <= 1/12, all {len(spaces)} subspaces checked ({heavy} heavy).")
    # The rank-charge condition asks for two or more new dimensions here.
    d = 12
    basis = tuple(1 << v for v in range(d))
    counts = tuple((v, 300) for v in basis)
    sample = choose_sample(counts, d, 3)
    assert sample == basis
    hidden = span(basis[:5])
    captured = span(v for v in sample if hidden & (1 << v))
    assert 3 * 5 >= d and rank(captured) == 5 and 6 * rank(captured) >= d
    print("Rank-12 heavy-bag control: all 3,600 occurrences reduce to 12 points, "
          "and the planted 5/12-heavy space contributes five independent dimensions.")


if __name__ == "__main__":
    small_replay()
    nonlinear_control()
    slack_control()
    numerical_sample()
    print("All checks passed.")
