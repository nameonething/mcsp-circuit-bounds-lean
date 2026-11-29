"""Exact finite tests of the ignored-only predictor and singleton-class pooling."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random


def subsets(mask):
    s = mask
    while s:
        yield s
        s = (s - 1) & mask
    yield 0


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def predictor_values(addresses, train, n):
    left = {addresses[s] for s in subsets(train)}
    chosen = 0
    for bit in bits(((1 << n) - 1) ^ train):
        if all(addresses[s | bit] not in left for s in subsets(train)):
            chosen |= bit
    return chosen


def injective_dimension(addresses, allowed):
    return max(b.bit_count() for b in subsets(allowed)
               if len({addresses[s] for s in subsets(b)}) == 1 << b.bit_count())


def instance(addresses, decoder, n):
    f = [bool(decoder & (1 << a)) for a in addresses]
    assert not f[0]
    full = (1 << n) - 1
    active = sum(bit for bit in bits(full) if any(f[s] != f[s ^ bit] for s in range(1 << n)))
    positive = sum(bit for bit in bits(full) if f[bit])
    edges = [s for s in range(1 << n) if s.bit_count() == 2 and f[s]]
    return active, full ^ active, positive, edges


def repair(q, edges):
    cover = q
    for edge in edges:
        if not edge & q:
            cover |= edge
    assert all(edge & cover for edge in edges)
    return cover


def check_all_local(addresses, decoder, n):
    active, ignored, positive, edges = instance(addresses, decoder, n)
    if not edges:
        return 0
    dim = injective_dimension(addresses, ignored)
    predicted = {t: predictor_values(addresses, t, n) for t in subsets(ignored)}
    for t, q in predicted.items():
        assert positive & ~q == 0
        out = repair(q, edges)
        assert (out & ignored) == (q & ignored)
        assert out.bit_count() <= active.bit_count() + (q & ignored).bit_count()
    for b in subsets(ignored):
        recoverable = sum(v for v in bits(b) if predicted[b ^ v] & v)
        assert recoverable.bit_count() <= dim
        # Every two rows with the same address agree on all recoverable coordinates.
        memory = {}
        for sub in subsets(b):
            key = addresses[sub]
            assert memory.setdefault(key, sub & recoverable) == sub & recoverable
    return 1


def classes(addresses, n):
    grouped = defaultdict(list)
    for bit in bits((1 << n) - 1):
        grouped[addresses[bit]].append(bit)
    return list(grouped.values())


def pooled(grouped, indices):
    return [tuple(sorted({group[i % len(group)] for i in indices})) for group in grouped]


def classify_classes(grouped, pools, predicted):
    return sum(sum(group) for group, pool in zip(grouped, pools) if all(predicted & b for b in pool))


def full_pool_check(addresses, decoder, n, t=2, m=2):
    active, ignored, positive, edges = instance(addresses, decoder, n)
    if not edges:
        return 0
    grouping = classes(addresses, n)
    dim = injective_dimension(addresses, ignored)
    missed_sum = 0
    best_full = n
    for indices in product(range(n), repeat=t):
        pools = pooled(grouping, indices)
        witnesses = {}
        unhit = 0
        for group, pool in zip(grouping, pools):
            weight = (sum(group) & ignored).bit_count()
            avail = [b for b in pool if b & ignored]
            if avail:
                witnesses[avail[0]] = weight
            else:
                unhit += weight
        missed_sum += unhit
        # Verify the finite weighted leave-one-out experiment directly.
        mass = sum(witnesses.values())
        if mass:
            error_num = 0
            for seq in product(witnesses, repeat=m):
                prob_num = 1
                for b in seq:
                    prob_num *= witnesses[b]
                q = predictor_values(addresses, sum(set(seq)), n)
                error_num += prob_num * sum(value for b, value in witnesses.items() if b & q)
            assert error_num * (m + 1) <= dim * mass ** (m + 1)
        # Entire public algorithm enumerates every small training set from the pool.
        all_bits = sorted(set(x for pool in pools for x in pool))
        best_seed = n
        for size in range(min(m, len(all_bits)) + 1):
            for training in combinations(all_bits, size):
                predicted = predictor_values(addresses, sum(training), n)
                q = classify_classes(grouping, pools, predicted)
                cover = repair(q, edges)
                best_seed = min(best_seed, cover.bit_count())
                if sum(training) & ~ignored == 0:
                    assert not (positive & ~q)
                    assert (cover & ignored) == (q & ignored)
        assert (best_seed - active.bit_count() - unhit) * (m + 1) <= dim * mass
        best_full = min(best_full, best_seed)
    assert missed_sum * (t + 1) <= 2 * n * n**t
    assert best_full - active.bit_count() <= Fraction(2 * n, t + 1) + Fraction(n * dim, m + 1)
    return 1


def mixed_negative_singletons():
    # F = x_2 OR (x_0 AND x_3). Indices 1 and 4 are ignored.
    addresses = []
    for s in range(32):
        if s & 4 or (s & 1 and s & 8):
            a = 2
        elif s in (1, 2):
            a = 1
        elif s in (8, 16):
            a = 3
        else:
            a = 0 if not s else 3 - 2 * (s.bit_count() % 2)
        addresses.append(a)
    return addresses, 1 << 2


def general_range_dimension_one():
    n, support = 8, 0b10100010
    rng = Random(772)
    values = [(0, 0)] + [(i + 1, (1 << i) & support != 0) for i in range(n)]
    labels = sum(1 << address for address, positive in values if positive)
    addresses = [0] * (1 << n)
    for s in range(1, 1 << n):
        if s.bit_count() == 1:
            addresses[s] = s.bit_length()
        elif s.bit_count() == 2:
            options = list(bits(s & support or s))
            addresses[s] = options[rng.randrange(len(options))].bit_length()
        else:
            options = [address for address, positive in values if bool(positive) == bool(s & support)]
            addresses[s] = rng.choice(options)
    assert len(classes(addresses, n)) == n
    assert injective_dimension(addresses, (1 << n) - 1) == 1
    assert instance(addresses, labels, n)[0] == support
    assert check_all_local(addresses, labels, n) == 1
    return n


def main():
    total = 0
    for addresses in product(range(3), repeat=8):
        for decoder in range(8):
            if decoder & (1 << addresses[0]) == 0:
                total += check_all_local(addresses, decoder, 3)
    print(f"All 6,561 length-eight ternary address maps and every zero-at-origin decoder:"
          f" {total} fitted nonempty graphs; every ignored training subset and held-out subcube")
    rng = Random(457641)
    count = 0
    for n in (4, 5):
        for _ in range(90):
            addresses = tuple(rng.randrange(4) for _ in range(1 << n))
            decoder = rng.randrange(16) & ~(1 << addresses[0])
            count += full_pool_check(addresses, decoder, n)
    addresses, decoder = mixed_negative_singletons()
    active, ignored, positive, _ = instance(addresses, decoder, 5)
    assert (active, ignored, positive) == (13, 18, 4)
    assert predictor_values(addresses, 1 | 8, 5) & positive == 0
    assert full_pool_check(addresses, decoder, 5)
    print(f"Class pooling on {count} seeded fitted instances plus the mixed negative-singleton control:"
          " all index tuples, weighted training pairs, public repaired covers")
    print(f"Nonlinear dimension-one control with {general_range_dimension_one()} distinct singleton classes passed")


if __name__ == "__main__":
    main()
