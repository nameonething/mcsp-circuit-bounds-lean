"""Finite aperiodic sumset and simultaneous prime-quotient basis checks."""

from collections import Counter
from itertools import combinations_with_replacement
from math import floor, lcm, log, log2
from random import Random

from check_signed_spans import Group, least_prime, log_dimension


def prime_factors(n):
    factors = []
    while n > 1:
        prime = least_prime(n)
        factors.append(prime)
        n //= prime
    return factors


def limit(group):
    exponent = lcm(*(len(seq) for seq in group.powers))
    return (floor(2 * exponent * log(log2(group.size))) + 1) * len(prime_factors(group.size))


def subset_sums(group, data):
    values = {0}
    for x in data:
        values |= {group.plus[a][x] for a in values}
    return values


def stabilizer(group, values):
    return frozenset(x for x in range(group.size)
                     if all(group.plus[a][x] in values for a in values))


def structural_check(group, max_length):
    n = group.size
    q_limits = {sub: limit(group.quotient(sub)[0]) for sub in group.subgroups() if len(sub) < n}
    ambient_limit = limit(group)
    counts = Counter()
    for length in range(max_length + 1):
        for data in combinations_with_replacement(range(1, n), length):
            ordinary = subset_sums(group, data)
            if len(stabilizer(group, ordinary)) == 1:
                assert length < ambient_limit
                counts['aperiodic'] += 1
            signed = {group.plus[a][group.neg[b]] for a in ordinary for b in ordinary}
            assert signed == subset_sums(group, tuple(data) + tuple(group.neg[x] for x in data))
            stable = stabilizer(group, signed)
            exceptions = sum(x not in stable for x in data)
            if exceptions:
                assert 2 * exceptions < q_limits[stable]
            counts['signed'] += 1
            counts['proper nontrivial stabilizer'] += 1 < len(stable) < n
            counts['positive loss'] += exceptions > 0
    return counts


def packing(group, data, k, subs):
    c = lambda sub: len(prime_factors(len(sub)))
    score = lambda sub: sum(x in sub for x in data) - k * c(sub)
    if len(data) < k * c(range(group.size)):
        return None
    f = max(subs, key=lambda sub: (score(sub), len(sub)))
    assert len(f) > 1 and score(f) >= 0
    pos = [x for x in data if x in f]
    p_list = sorted(set(prime_factors(len(f))))
    n = len(pos)
    all_mask = (1 << n) - 1
    spans = [frozenset({0})]
    for mask in range(1, 1 << n):
        bit = mask & -mask
        spans.append(group.extend(spans[mask ^ bit], pos[bit.bit_length() - 1]))
    ranks = {}
    for p in p_list:
        p_times = {group.powers[x][p % len(group.powers[x])] for x in f}
        rank = [log_dimension(len({group.plus[x][y] for x in p_times for y in g}) // len(p_times), p)
                for g in spans]
        assert rank[-1] == log_dimension(len(f) // len(p_times), p)
        ranks[p] = rank
    for mask in range(1 << n):
        deficiency = sum(rank[-1] - rank[mask] for rank in ranks.values())
        assert n - mask.bit_count() >= k * deficiency
    bins = []
    for i in range(k):
        for p, rank in ranks.items():
            bases = [m for m in range(1, 1 << n) if m.bit_count() == rank[-1] == rank[m]]
            assert bases
            bins.append((i, bases))

    def assign(index, remaining):
        if index == len(bins):
            return []
        for base in bins[index][1]:
            if base & ~remaining:
                continue
            rest = assign(index + 1, remaining ^ base)
            if rest is not None:
                return [base] + rest
        return None

    result = assign(0, all_mask)
    assert result is not None
    unions = [0] * k
    all_used = 0
    for (i, _), mask in zip(bins, result):
        assert not mask & all_used
        all_used |= mask
        unions[i] |= mask
    assert all(spans[mask] == f for mask in unions)
    return len(p_list)


def main():
    models = [(2, 2, 2), (3, 3), (2, 4), (2, 3), (2, 2, 3), (5,), (7,)]
    sums = Counter()
    packs = Counter()
    rng = Random(141)
    for moduli in models:
        group = Group.cyclic_product(*moduli)
        sums += structural_check(group, 5)
        subgroups = group.subgroups()
        for k in (1, 2):
            for _ in range(90):
                n = rng.randint(3, 9)
                data = [rng.randrange(1, group.size) for _ in range(n)]
                primes = packing(group, data, k, subgroups)
                if primes is not None:
                    packs['instances'] += 1
                    packs['multiple primes'] += primes > 1
                    packs['two disjoint generating sets'] += k == 2
    assert sums['positive loss'] and sums['proper nontrivial stabilizer']
    assert packs['multiple primes'] and packs['two disjoint generating sets']
    print(f"Exhaustive multiset checks: {dict(sums)}")
    print(f"Disjoint assignment checks: {dict(packs)}")


if __name__ == '__main__':
    main()
