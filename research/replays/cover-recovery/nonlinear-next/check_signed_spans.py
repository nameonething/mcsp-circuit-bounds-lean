"""Finite checks of signed Boolean spans and the abelian heavy-subgroup branches."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random


class Group:
    def __init__(self, plus):
        self.plus = plus
        self.size = len(plus)
        self.neg = [row.index(0) for row in plus]
        self.powers = []
        for x in range(self.size):
            seq = [0]
            y = x
            while y != 0:
                seq.append(y)
                y = plus[y][x]
            self.powers.append(seq)

    @classmethod
    def cyclic_product(cls, *moduli):
        vectors = list(product(*(range(p) for p in moduli)))
        lookup = {x: i for i, x in enumerate(vectors)}
        return cls([[lookup[tuple((a + b) % p for a, b, p in zip(x, y, moduli))]
                     for y in vectors] for x in vectors])

    def extend(self, sub, g):
        return frozenset(self.plus[u][x] for u in sub for x in self.powers[g])

    def span(self, columns):
        sub = frozenset({0})
        for g in columns:
            if g not in sub:
                sub = self.extend(sub, g)
        return sub

    def subgroups(self):
        start = frozenset({0})
        seen, queue = {start}, [start]
        for sub in queue:
            for x in range(1, self.size):
                if x not in sub:
                    nxt = self.extend(sub, x)
                    if nxt not in seen:
                        seen.add(nxt)
                        queue.append(nxt)
        return queue

    def quotient(self, sub):
        reps, ids = [], {}
        for x in range(self.size):
            if x not in ids:
                idx = len(reps)
                reps.append(x)
                ids.update((self.plus[x][h], idx) for h in sub)
        return Group([[ids[self.plus[x][y]] for y in reps] for x in reps]), ids

    def addresses(self, cols):
        addr = [0] * (1 << len(cols))
        for mask in range(1, len(addr)):
            bit = mask & -mask
            addr[mask] = self.plus[addr[mask ^ bit]][cols[bit.bit_length() - 1]]
        return addr


def signed_circuits(group, length):
    counts = Counter()
    decs = list(range(0, 1 << group.size, 2))
    for cols in product(range(group.size), repeat=length):
        inverse_class = [min(g, group.neg[g]) for g in cols]
        multiplicity = Counter(inverse_class)
        if any(2 * k + 1 < len(group.powers[g]) for g, k in multiplicity.items()):
            continue
        addr = group.addresses(cols)
        cache = {}
        for dec in decs:
            truth = [dec >> a & 1 for a in addr]
            ignored = sum(1 << i for i in range(length)
                          if all(truth[m] == truth[m ^ (1 << i)] for m in range(len(truth))))
            if ignored not in cache:
                generators = [v for i, v in enumerate(cols) if ignored >> i & 1]
                sub = group.span(generators)
                addresses = {addr[m] for m in range(len(addr)) if not m & ~ignored}
                difference = {group.plus[a][group.neg[b]] for a in addresses for b in addresses}
                assert difference == sub
                _, ids = group.quotient(sub)
                cache[ignored] = sub, [ids[a] for a in addr]
            sub, cosets = cache[ignored]
            assert all(bool(ignored >> i & 1) == (g in sub) for i, g in enumerate(cols))
            output = {}
            for c, value in zip(cosets, truth):
                assert output.setdefault(c, value) == value
            edges = [m for m in range(len(addr)) if m.bit_count() == 2 and truth[m]]
            assert all(m & ~ignored for m in edges)
            counts['decoders'] += 1
            counts['nonempty graphs'] += bool(edges)
            counts['proper ignored subgroup'] += 1 < len(sub) < group.size
    return counts


def least_prime(n):
    return next(p for p in range(2, n + 1) if n % p == 0)


def log_dimension(size, prime):
    dimension = 0
    while size > 1:
        assert size % prime == 0
        size //= prime
        dimension += 1
    return dimension


def basis_bags(group, labels):
    by_prime = defaultdict(list)
    for x in labels:
        order = len(group.powers[x])
        assert order > 1
        prime = least_prime(order)
        z = group.powers[x][order // prime]
        assert len(group.powers[z]) == prime
        by_prime[prime].append(z)
    bags = {}
    for prime, remaining in by_prime.items():
        while remaining:
            span, basis, unused = frozenset({0}), [], []
            for z in remaining:
                if z in span:
                    unused.append(z)
                else:
                    basis.append(z)
                    span = group.extend(span, z)
            d = len(basis)
            assert len(span) == prime ** d
            points, same = bags.setdefault((prime, d), ([], span))
            assert same == span
            points.extend(basis)
            remaining = unused
    return bags


def heavy_branch_controls(group, rng):
    checked = 0
    for proposal in group.subgroups():
        q, _ = group.quotient(proposal)
        if q.size == 1:
            continue
        subgroups = q.subgroups()
        for _ in range(8):
            labels = [rng.randrange(1, q.size) for _ in range(20)]
            bags = basis_bags(q, labels)
            for hidden in subgroups:
                true_mass = Fraction(sum(x in hidden for x in labels), len(labels))
                best = Fraction(0)
                for (prime, d), (points, space) in bags.items():
                    inside = [z for z in points if z in hidden]
                    fraction = Fraction(len(inside), len(points))
                    assert fraction <= Fraction(log_dimension(len(hidden & space), prime), d)
                    best = max(best, fraction)
                    if fraction and fraction >= true_mass:
                        branch = q.span(inside)
                        assert len(branch) > 1 and branch.issubset(hidden)
                        assert log_dimension(len(branch), prime) >= true_mass * d
                assert best >= true_mass
                checked += 1
    return checked


def exact_sample_controls():
    prime, dimension = 3, 2
    delta = Fraction(1, 4)
    vectors = list(product(range(prime), repeat=dimension))
    bag = [(1, 0)] * 5 + [(0, 1)] * 3 + [(2, 1)] * 2 + [(1, 1), (1, 2)]
    bag_size = len(bag)
    m = int(2 * (dimension * (prime - 1).bit_length() + 2) / delta**2)
    forms = [tuple((a * x + b * y) % prime == 0 for x, y in bag) for a, b in vectors]
    zero_counts = [sum(row) for row in forms]
    # levels[t][k] counts all completions reaching a bad final zero frequency,
    # conditional on k zeros among the t draws already fixed.
    tables = {}
    for zeros in set(zero_counts):
        levels = [None] * (m + 1)
        levels[m] = [int(abs(Fraction(k, m) - Fraction(zeros, bag_size)) > delta / 2)
                     for k in range(m + 1)]
        for t in reversed(range(m)):
            later = levels[t + 1]
            levels[t] = [(bag_size - zeros) * later[k] + zeros * later[k + 1]
                         for k in range(t + 1)]
        tables[zeros] = levels
    current = [0] * len(forms)
    before = sum(tables[z][0][0] for z in zero_counts)
    assert before < bag_size**m
    sample = []
    for t in range(m):
        scores = [sum(tables[z][t + 1][k + row[i]] for z, k, row in zip(zero_counts, current, forms))
                  for i in range(bag_size)]
        assert sum(scores) == before
        idx = min(range(bag_size), key=lambda i: scores[i])
        assert bag_size * scores[idx] <= before
        before = scores[idx]
        sample.append(bag[idx])
        current = [k + row[idx] for k, row in zip(current, forms)]
    assert before == 0
    for k, z in zip(current, zero_counts):
        assert abs(Fraction(k, m) - Fraction(z, bag_size)) <= delta / 2
    group = Group.cyclic_product(prime, prime)
    errors = []
    for sub in group.subgroups():
        real = Fraction(sum(vectors.index(v) in sub for v in bag), bag_size)
        estimate = Fraction(sum(vectors.index(v) in sub for v in sample), m)
        errors.append(abs(estimate - real))
    assert max(errors) <= delta
    return m, max(errors)


def exceptional_classes(group, length):
    count = 0
    for cols in product(range(group.size), repeat=length):
        labels = [min(g, group.neg[g]) for g in cols]
        multiplicity = Counter(labels)
        failures = {g for g, k in multiplicity.items() if 2 * k + 1 < len(group.powers[g])}
        if not failures:
            continue
        addr = group.addresses(cols)
        for dec in range(0, 1 << group.size, 2):
            truth = [dec >> t & 1 for t in addr]
            ignored = {i for i in range(length) if all(truth[m] == truth[m ^ (1 << i)]
                                                        for m in range(len(truth)))}
            good = {i for i, g in enumerate(labels) if g not in failures}
            core = group.span(cols[i] for i in good & ignored)
            assert {i for i, g in enumerate(cols) if g in core}.issubset(ignored)
            assert all((cols[i] in core) == (i in ignored) for i in good)
            assert all(len({i in ignored for i, a in enumerate(labels) if a == g}) == 1 for g in failures)
            count += 1
    return count


def main():
    models = [("F3^2", (3, 3), 3), ("Z4", (4,), 4),
              ("Z5", (5,), 4), ("Z2 x Z3", (2, 3), 4)]
    for name, moduli, length in models:
        counts = signed_circuits(Group.cyclic_product(*moduli), length)
        print(f"{name}: {dict(counts)}")
    assert signed_circuits(Group.cyclic_product(3), 3)['decoders'] == 108
    g4 = Group.cyclic_product(4)
    a = g4.addresses((1, 2))
    assert [int(x in (2, 3)) for x in a] == [0, 0, 1, 1]
    assert g4.span([1]) == frozenset(range(4))
    assert {g4.plus[x][g4.neg[y]] for x in (0, 1) for y in (0, 1)} == {0, 1, 3}
    rng = Random(162)
    checked = sum(heavy_branch_controls(Group.cyclic_product(*moduli), rng)
                  for moduli in [(3, 3), (5, 5), (2, 4, 3), (4, 6)])
    print(f"Order-four obstruction and {checked:,} quotient/bag/hidden-subgroup tests passed")
    m, err = exact_sample_controls()
    print(f"Integer conditional expectation: {m} successive draws over F3^2, max subspace mass error {err}")
    rescued = sum(exceptional_classes(Group.cyclic_product(order), 3) for order in (4, 5, 7))
    print(f"Exceptional-class guessing: {rescued:,} further Boolean decoder/column cases")


if __name__ == "__main__":
    main()
