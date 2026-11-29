"""Finite checks for unrestricted singleton support lists and one-inclusion learning.

Only Python's standard library is required. The extractor and prediction pool
use a public address map. Truth tables and decoder labels occur only in the
independent audit of the resulting lists, predictors and verified covers.
"""

from collections import Counter
from itertools import combinations, product
from math import factorial, log, prod, sqrt
from random import Random


def bits(mask):
    return tuple(1 << j for j in range(mask.bit_length()) if mask >> j & 1)


def subsets(mask):
    t = mask
    while True:
        yield t
        if not t:
            break
        t = (t - 1) & mask


def vc(points, coords):
    return max((b.bit_count() for b in subsets(coords)
                if len({a & b for a in points}) == 1 << b.bit_count()), default=-1)


def decoded_sets(rows, n):
    image = tuple(sorted(set(rows)))
    where = {a: j for j, a in enumerate(image)}
    for lab in range(1 << len(image)):
        f = tuple((lab >> where[a]) & 1 for a in rows)
        if f[0]:
            continue
        positive = sum(1 << j for j in range(n) if f[1 << j])
        support = sum(1 << j for j in range(n)
                      if any(f[t] != f[t ^ (1 << j)] for t in range(1 << n)))
        yield f, positive, support


class Public:
    def __init__(self, evaluate, n, address_bound):
        self.evaluate = evaluate
        self.n = n
        self.d = address_bound.bit_length() - 1
        self.patterns = {}
        self.orientations = {}

    def feasible(self, block):
        if block not in self.patterns:
            table = {t: self.evaluate(t) for t in subsets(block)}
            possible = set()
            for a in subsets(block):
                rest = tuple(subsets(block ^ a))
                zero = {table[t] for t in rest}
                if all(table[t | bit] not in zero for bit in bits(a) for t in rest):
                    possible.add(a)
            self.patterns[block] = possible
        return self.patterns[block]

    def support_list(self):
        empty = self.evaluate(0)
        classes = {}
        for j in range(self.n):
            b = 1 << j
            code = self.evaluate(b)
            if code != empty:
                classes[code] = classes.get(code, 0) | b
        reps = {group & -group: group for group in classes.values()}
        traces, prefix = {0}, []
        for bit in sorted(reps):
            new_checks = [bit | sum(t) for k in range(min(self.d, len(prefix)) + 1)
                          for t in combinations(prefix, k)]
            traces = {a | mark for a in traces for mark in (0, bit)
                      if all(((a | mark) & b) in self.feasible(b) for b in new_checks)}
            prefix.append(bit)
        result = {sum(group for bit, group in reps.items() if a & bit) for a in traces}
        return result, traces, reps

    def orient(self, block):
        if block not in self.orientations:
            points = self.feasible(block)
            neighbors = {a: {a ^ b for b in bits(block) if a ^ b in points} for a in points}
            heads = {}
            while neighbors:
                tail = min(neighbors, key=lambda a: (len(neighbors[a]), a))
                assert len(neighbors[tail]) <= 2 * self.d
                for head in neighbors.pop(tail):
                    heads[min(tail, head), max(tail, head)] = head
                    neighbors[head].remove(tail)
            self.orientations[block] = heads
        return self.orientations[block]

    def predict(self, train, labels, test):
        if train & test:
            return int(bool(labels & test))
        block = train | test
        available = self.feasible(block)
        low, high = labels, labels | test
        if low in available and high in available:
            return int(self.orient(block)[low, high] == high)
        return int(high in available)

    def pool(self, m):
        full = (1 << self.n) - 1
        masks = set()
        for t in subsets(full):
            if t.bit_count() > m or (m > 0 and t == 0):
                continue
            for labels in self.feasible(t):
                masks.add(sum(x for x in bits(full) if self.predict(t, labels, x)))
        return masks


def direct_patterns(rows, b):
    # Independent local reference: try every binary decoder and verify the
    # label at each subcube point with zero or one selected coordinate.
    indices = tuple(subsets(b))
    image = tuple(sorted({rows[t] for t in indices}))
    where = {a: j for j, a in enumerate(image)}
    result = set()
    for lab in range(1 << len(image)):
        decoded = {t: (lab >> where[rows[t]]) & 1 for t in indices}
        for selected in indices:
            if all((t & selected).bit_count() > 1 or
                   decoded[t] == (t & selected).bit_count() for t in indices):
                result.add(selected)
    return result


def check_lists():
    rng = Random(48351)
    tables = [(2, r) for r in product(range(3), repeat=4)]
    tables.extend((3, r) for r in product(range(2), repeat=8))
    for n, m, count in ((3, 4, 120), (4, 5, 140), (5, 5, 30)):
        tables.extend((n, tuple(rng.randrange(m) for _ in range(1 << n)))
                      for _ in range(count))
    records = Counter()
    strict = None
    for n, rows in tables:
        d = len(set(rows)).bit_length() - 1
        public = Public(rows.__getitem__, n, len(set(rows)))
        listed, traces, reps = public.support_list()
        true = {s for _, p, s in decoded_sets(rows, n) if p == s}
        assert true <= listed and vc(traces, sum(reps)) <= d
        assert vc(listed, (1 << n) - 1) <= d
        all_direct = direct_patterns(rows, sum(reps))
        for size in range(min(len(reps), d + 1) + 1):
            for group in combinations(reps, size):
                b = sum(group)
                assert public.feasible(b) == direct_patterns(rows, b)
        reference = set()
        for a in subsets(sum(reps)):
            if all((a & b) in direct_patterns(rows, b)
                   for b in subsets(sum(reps)) if b.bit_count() <= d + 1):
                reference.add(a)
        assert traces == reference and all_direct <= traces
        records["public maps"] += 1
        records["genuine supports"] += len(true)
        records["extra listed supports"] += len(listed - true)
        if listed != true and strict is None:
            strict = (n, rows, sorted(true), sorted(listed))
    assert strict is not None
    print("Singleton lists:", dict(records), "; first strict inclusion:", strict)
    n = 80
    a = sum(1 << i for i in (0, 19, 47, 79))
    b = sum(1 << i for i in (2, 26, 52))
    calls = set()
    def sparse(t):
        calls.add(t)
        return ("jade", "plum", "sand", "snow")[int(bool(t & a)) + 2 * ((t & b).bit_count() % 2)]
    listed, traces, reps = Public(sparse, n, 4).support_list()
    assert {0, a, b, a | b} <= listed and len(reps) == 2 and len(calls) < 100
    print(f"Sparse 80-coordinate control: {len(reps)} representatives, {len(calls)} queried points,"
          f" {len(traces)} traces.")


def loo(public, data, target):
    counts = Counter(data)
    block = sum(counts)
    assert target & block in public.feasible(block)
    errors = 0
    for x, multiplicity in counts.items():
        train = block if multiplicity > 1 else block ^ x
        pred = public.predict(train, target & train, x)
        if multiplicity > 1:
            assert pred == bool(target & x)
        errors += multiplicity * (pred != bool(target & x))
    vertex = target & block
    tails = sum(1 for x, k in counts.items() if k == 1 and vertex ^ x in public.feasible(block)
                and public.orient(block)[min(vertex, vertex ^ x), max(vertex, vertex ^ x)] != vertex)
    assert errors == tails <= 2 * public.d
    return errors


def compositions(size, n):
    if n == 1:
        yield (size,)
    else:
        for k in range(size + 1):
            for rest in compositions(size - k, n - 1):
                yield (k, *rest)


def mass(counts, weights):
    return (factorial(sum(counts)) // prod(factorial(c) for c in counts)
            * prod(w ** c for w, c in zip(weights, counts)))


def verify_weighted_loo(public, domain, target):
    m = 8 * public.d
    sites = bits(domain)
    train_stats = []
    for counts in compositions(m, len(sites)):
        train = sum(x for x, k in zip(sites, counts) if k)
        error = [public.predict(train, target & train, x) != bool(target & x) for x in sites]
        train_stats.append((counts, error))
    test_stats = []
    for counts in compositions(m + 1, len(sites)):
        bag = [x for x, k in zip(sites, counts) for _ in range(k)]
        test_stats.append((counts, loo(public, bag, target)))
    checked = 0
    for weights in product(range(3), repeat=len(sites)):
        total = sum(weights)
        if total == 0:
            continue
        average_test = sum(mass(c, weights) * sum(w for w, e in zip(weights, err) if e)
                           for c, err in train_stats)
        average_loo = sum(mass(c, weights) * err for c, err in test_stats)
        assert average_test * (m + 1) == average_loo
        assert 4 * average_test <= total ** (m + 1)
        assert any(4 * sum(w for w, e in zip(weights, err) if e) <= total
                   and mass(c, weights) > 0 for c, err in train_stats)
        checked += 1
    return checked


def check_prediction():
    rng = Random(147)
    maps = [tuple(rng.randrange(4) for _ in range(16)) for _ in range(25)]
    maps += [(0,) * 16, tuple(t & 1 for t in range(16))]
    bags = nonzero = weights = 0
    for rows in maps:
        public = Public(rows.__getitem__, 4, len(set(rows)))
        for b in subsets(15):
            assert public.feasible(b) == direct_patterns(rows, b)
            assert vc(public.feasible(b), b) <= public.d
            heads = public.orient(b)
            assert len(heads) == sum((a ^ x in public.feasible(b))
                                     for a in public.feasible(b) for x in bits(b)) // 2
            for a in public.feasible(b):
                for repeated in subsets(b):
                    bag = list(bits(b)) + list(bits(repeated))
                    nonzero += bool(loo(public, bag, a))
                    bags += 1
    # Expand both sides of the i.i.d. leave-one-out identity using integer
    # multinomial masses, independently of the distinct-set error bound.
    for rows in ((0, 1, 0, 1, 0, 1, 0, 1), (0, 1, 1, 1, 0, 1, 1, 1),
                 (0, 1, 2, 3, 0, 1, 2, 3), (0,) * 8):
        public = Public(rows.__getitem__, 3, len(set(rows)))
        for a in public.feasible(7):
            weights += verify_weighted_loo(public, 7, a)
    # Sparse, nontrivial sample-size regime: 16 eligible sites exceed the
    # eight training examples. The first two coordinates are hidden,
    # singleton-negative essential variables; the third is positive.
    n = 18
    public = Public(lambda t: int(bool(t & 4) or t & 3 == 3), n, 2)
    domain = ((1 << n) - 1) ^ 3
    for _ in range(35):
        distinct = rng.sample(bits(domain), 9)
        assert loo(public, distinct, 4) <= 2
        assert loo(public, distinct[:8] + [distinct[0]], 4) <= 2
    print(f"One-inclusion: {bags} leave-one-out bags, {nonzero} with positive error;"
          f" {weights} exact i.i.d. integer-weight distributions; 70 sparse long-domain bags.")


def repair(prediction, edges):
    answer = prediction
    for edge in edges:
        if not prediction & edge:
            answer |= edge
    return answer


def check_repair_boost():
    n = 6
    full = (1 << n) - 1
    positive, support = 1, 7
    domain = positive | (full ^ support)
    def hidden(t):
        return int(bool(t & 1) or t & 6 == 6)
    def public_map(t):
        noise = (t >> 3) ^ (int(t & 34 == 34) << 2)
        return ("opaque", hidden(t), noise)
    edges = [1 | 8, 1 | 16, 1 | 32, 2 | 4]
    rows = [public_map(t) for t in range(1 << n)]
    assert hidden(0) == 0 and all(hidden(e) for e in edges)
    assert any(f == tuple(map(hidden, range(1 << n))) and p == positive and s == support
               for f, p, s in decoded_sets(rows, n))
    public = Public(rows.__getitem__, n, len(set(rows)))
    pool = public.pool(8 * public.d)
    votes = [0] * n
    weights = {x: 1 for x in bits(domain)}
    used = Counter()
    errors_seen = 0
    rounds = int(log(n) / log(sqrt(2) / 1.25)) + 1
    for t in range(1, rounds + 1):
        total = sum(weights.values())
        candidates = [(sum(w for x, w in weights.items() if (h ^ positive) & x), h) for h in pool]
        error, chosen = max(((e, h) for e, h in candidates if 4 * e <= total),
                            key=lambda value: (value[0], -value[1]))
        errors_seen += bool(error)
        used[chosen] += 1
        for x in weights:
            if (chosen ^ positive) & x:
                weights[x] *= 2
        assert sum(weights.values()) == total + error
        assert (4 ** t) * sum(weights.values()) <= (5 ** t) * n
        for j in range(n):
            votes[j] += (chosen >> j) & 1
    q = sum(1 << i for i, v in enumerate(votes) if 2 * v > rounds)
    assert q & domain == positive and all(2 * votes[x.bit_length() - 1] != rounds for x in bits(domain))
    assert positive & ~q == 0 and q & ~support == 0
    result = repair(q, edges)
    assert result & ~support == 0 and all(result & e for e in edges)
    assert repair(positive, edges) == support
    # This public subpool of the possible ensembles uses one classifier
    # repeated at every round. Check every output as a cover without using
    # the target, then compare its best size against the audited support.
    outputs = [repair(h, edges) for h in pool]
    assert all(all(c & e for e in edges) for c in outputs)
    minimum_returned = min(c.bit_count() for c in outputs)
    assert minimum_returned <= support.bit_count() and errors_seen >= 3 and len(used) >= 3
    print(f"Boost and repair: {len(pool)} public classifiers, {rounds} rounds,"
          f" {errors_seen} rounds with mistakes, {len(used)} distinct classifiers;"
          f" majority {q}, repaired cover {result}, best public single-classifier repair size {minimum_returned}.")


if __name__ == "__main__":
    check_lists()
    check_prediction()
    check_repair_boost()
