"""Small-group audit of prime-order residuals, normal atoms, and exact graph search."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from random import Random

from check_neighborhood import graph_data, members, neighborhood, quaternion


class Group:
    def __init__(self, table):
        self.table = tuple(tuple(row) for row in table)
        self.size = len(table)
        self.inverse = tuple(row.index(0) for row in table)
        self.abelian = all(table[i][j] == table[j][i] for i in range(self.size) for j in range(i))

    def generate(self, generators):
        gens = set(generators) - {0}
        answer, stack = {0}, [0]
        while stack:
            x = stack.pop()
            for g in gens:
                y = self.table[x][g]
                if y not in answer:
                    answer.add(y)
                    stack.append(y)
        return frozenset(answer)

    @cache
    def normal_one(self, x):
        conjugates = frozenset(self.table[self.table[g][x]][self.inverse[g]]
                               for g in range(self.size))
        return self.from_conjugates(conjugates)

    @cache
    def from_conjugates(self, xs):
        return self.generate(xs)

    def normal_closure(self, xs):
        return self.generate(set().union(*(self.normal_one(x) for x in xs)))

    @cache
    def all_subgroups(self, only_normal):
        gens = {self.normal_one(i) if only_normal else self.generate((i,))
                for i in range(self.size)}
        subgroups = {frozenset({0})}
        for g in gens:
            subgroups.update(self.generate(s | g) for s in tuple(subgroups) if not g <= s)
        # For noncommuting generators a previous subgroup may need to be closed
        # under conjugation during generation; generate() recomputes the full group.
        return tuple(sorted(subgroups, key=lambda x: (len(x), tuple(sorted(x)))))

    @cache
    def quotient(self, sub):
        ids, reps = {}, []
        for g in range(self.size):
            if g in ids:
                continue
            left = {self.table[g][h] for h in sub}
            assert left == {self.table[h][g] for h in sub}
            ids.update((a, len(reps)) for a in left)
            reps.append(g)
        table = tuple(tuple(ids[self.table[a][b]] for b in reps) for a in reps)
        return Group(table), tuple(ids[g] for g in range(self.size))

    def power(self, x, k):
        y = 0
        for _ in range(k):
            y = self.table[y][x]
        return y

    @cache
    def pick(self, sub):
        if self.abelian:
            x = min(sub - {0})
            m = len(self.generate((x,)))
            p = next(p for p in range(2, m + 1) if m % p == 0)
            y = self.power(x, m // p)
            assert len(self.generate((y,))) == p
            return ("p", p), y
        atom = min((self.normal_one(x) for x in sub if x), key=lambda a: (len(a), tuple(sorted(a))))
        assert atom <= sub
        if all(self.table[a][b] == self.table[b][a] for a in atom for b in atom):
            y = min(atom - {0})
            p = len(self.generate((y,)))
            assert all(p % i for i in range(2, p))
            return ("p", p), y
        assert all(x == 0 or any(self.table[x][a] != self.table[a][x] for a in atom) for x in atom)
        return ("nonabelian", 2), atom


def vadd(a, b, p):
    total, place = 0, 1
    while a or b:
        a, x = divmod(a, p)
        b, y = divmod(b, p)
        total += ((x + y) % p) * place
        place *= p
    return total


def scalar(x, k, p):
    ans = 0
    for _ in range(k):
        ans = vadd(ans, x, p)
    return ans


def vspan(space, x, p):
    if x in space:
        return space
    return frozenset(vadd(y, scalar(x, k, p), p) for y in space for k in range(p))


def vdim(space, p):
    size, d = len(space), 0
    while size > 1:
        assert size % p == 0
        size //= p
        d += 1
    return d


def bags(values, p):
    groups = {}
    while values:
        base, rem = [], []
        space = frozenset({0})
        for x in values:
            if x in space:
                rem.append(x)
            else:
                space = vspan(space, x, p)
                base.append(x)
        d = len(base)
        f, hist = groups.setdefault(d, (space, Counter()))
        assert f == space
        hist.update(base)
        values = rem
    return groups


def elementary_coordinates(group, elements, p):
    ids = {0: 0}
    for x in elements:
        if x in ids:
            continue
        assert group.power(x, p) == 0
        assert all(group.table[x][a] == group.table[a][x] for a in ids)
        old = tuple(ids.items())
        for k in range(1, p):
            for a, v in old:
                y = group.table[a][group.power(x, k)]
                assert y not in ids
                ids[y] = v + k * len(old)
    return ids


def solve(group, labels, edges):
    n = len(labels)
    closed, independent, _ = graph_data(n, edges)
    full = (1 << n) - 1
    q = max(x.bit_count() for x in closed)

    @cache
    def visit(u):
        fixed = sum(1 << v for v, lab in enumerate(labels) if lab <= u)
        if fixed not in independent:
            return -1
        res = full ^ neighborhood(fixed, closed)
        free, best = res, fixed
        while free:
            v = (free & -free).bit_length() - 1
            best |= 1 << v
            free &= ~closed[v]
        if not res:
            return best
        quotient, images = group.quotient(u)
        buckets = {}
        for v in members(res):
            tag, atom = quotient.pick(frozenset(images[x] for x in labels[v]))
            buckets.setdefault(tag, []).append(atom)
        for (kind, p), atoms in buckets.items():
            if kind == "p":
                ids = elementary_coordinates(quotient, atoms, p)
                physical = {v: frozenset({x}) for x, v in ids.items()}
            else:
                distinct = sorted(set(atoms), key=lambda a: tuple(sorted(a)))
                ids = {atom: 1 << i for i, atom in enumerate(distinct)}
                physical = {v: atom for atom, v in ids.items()}
                combined = quotient.generate(set().union(*distinct))
                order = 1
                for atom in distinct:
                    order *= len(atom)
                assert len(combined) == order
            for d, (_, bag) in bags([ids[a] for a in atoms], p).items():
                # On these small graphs the entire bag is already smaller than
                # the general Fourier-sample bound; test every subset span.
                spaces = {frozenset({0})}
                for x in bag:
                    spaces.update(vspan(w, x, p) for w in tuple(spaces))
                for w in spaces:
                    if 2 * q * vdim(w, p) < d:
                        continue
                    loc = set().union(*(physical[x] for x in bag if x in w))
                    normal = quotient.normal_closure(loc)
                    assert len(normal) >= len(w)
                    lift = frozenset(x for x, y in enumerate(images) if y in normal)
                    assert len(lift) > len(u)
                    cand = visit(lift)
                    if cand >= 0 and cand.bit_count() > best.bit_count():
                        best = cand
        return best

    return visit(frozenset({0}))


def cyclic(n):
    return Group(tuple(tuple((i + j) % n for j in range(n)) for i in range(n)))


def direct(a, b):
    return Group(tuple(tuple(a.table[i // b.size][j // b.size] * b.size +
                             b.table[i % b.size][j % b.size]
                             for j in range(a.size * b.size)) for i in range(a.size * b.size)))


def alternating_five():
    ps = tuple(p for p in permutations(range(5))
               if sum(x > y for x, y in combinations(p, 2)) % 2 == 0)
    ids = {p: i for i, p in enumerate(ps)}
    return Group(tuple(tuple(ids[tuple(p[q[i]] for i in range(5))] for q in ps) for p in ps))


def finite_searches():
    rng = Random(51452)
    a5 = alternating_five()
    assert a5.size == 60 and len(a5.all_subgroups(True)) == 2
    groups = (("Z12", cyclic(12)), ("Z4 x Z6", direct(cyclic(4), cyclic(6))),
              ("Q8", Group(tuple(tuple(quaternion(a, b) for b in range(8)) for a in range(8)))),
              ("A5 x C2", direct(a5, cyclic(2))))
    for name, group in groups:
        normal = group.all_subgroups(True)
        targets = group.all_subgroups(group.size > 24)
        actual = 0
        for _ in range(28):
            labels = tuple(rng.choice(normal[1:]) for _ in range(6))
            pairs = tuple(p for p in combinations(range(6), 2) if rng.randrange(4) == 0)
            independent = graph_data(6, pairs)[1]
            result = solve(group, labels, pairs)
            assert result in independent
            for h in targets:
                j = sum(1 << i for i, l in enumerate(labels) if l <= h)
                if j in independent:
                    assert result.bit_count() >= j.bit_count()
                    actual += 1
        print(f"{name}: 28 finite-state searches, {actual} eligible hidden subgroups, "
              f"{len(normal)} normal label choices including the identity.")


def dot(a, b, p):
    s = 0
    while a or b:
        a, x = divmod(a, p)
        b, y = divmod(b, p)
        s += x * y
    return s % p


def odd_fourier():
    p, d, q = 5, 2, 3
    rng = Random(31588)
    hist = Counter()
    for _ in range(3500):
        first = rng.randrange(1, p * p)
        line = vspan(frozenset({0}), first, p)
        second = rng.choice([x for x in range(1, p * p) if x not in line])
        hist.update((first, second))
    n = sum(hist.values())
    # Retain one copy of each distinct arc-predicate trace and its complement.
    keys = tuple(sorted(hist))
    masks = set()
    for a in range(1, p ** d):
        for threshold in range(p // 2):
            row = tuple(min(dot(a, x, p), (-dot(a, x, p)) % p) <= threshold for x in keys)
            masks.add(row)
            masks.add(tuple(not v for v in row))
    rows = tuple(sorted(masks))
    eta = Fraction(1, 8 * q)
    means = tuple(Fraction(sum(hist[x] for x, bit in zip(keys, row) if bit), n) for row in rows)
    den = [1 + eta * m for m in means]
    w, hits, sample = [Fraction(1)] * len(rows), [0] * len(rows), []
    while True:
        base = [s / t for s, t in zip(w, den)]
        i = min(range(len(keys)), key=lambda col: sum(s for s, row in zip(base, rows) if row[col]))
        sample.append(keys[i])
        for j, row in enumerate(rows):
            bit = int(row[i])
            hits[j] += bit
            w[j] = base[j] * (1 + eta * bit)
        assert sum(w) <= len(rows)
        if all(abs(Fraction(count, len(sample)) - m) <= eta for count, m in zip(hits, means)):
            break
        assert len(sample) < 128 * (1 + len(rows).bit_length()) * q * q
    spaces = {frozenset({0}), frozenset(range(p * p))}
    spaces.update(vspan(frozenset({0}), x, p) for x in range(1, p * p))
    for h in spaces:
        freq = Fraction(sum(hist[x] for x in h), n)
        tested = Fraction(sum(x in h for x in sample), len(sample))
        assert abs(freq - tested) <= Fraction(1, 4 * q)
    print(f"F5^2 rational arc sampler: {len(rows)} tests, {n} occurrences, {len(sample)} "
          f"points; all {len(spaces)} subgroup discrepancies meet 1/12.")


if __name__ == "__main__":
    finite_searches()
    odd_fourier()
    print("All checks passed.")
