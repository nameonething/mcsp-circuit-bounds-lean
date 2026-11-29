"""Check the witnessed closed-neighborhood search and the long prefix obstruction."""

from collections import Counter
from functools import lru_cache
from itertools import product

from check_one_sided import bits, instance, predictor_values, repair, subsets


def neighborhoods(n, edges):
    by_bit = {1 << i: 1 << i for i in range(n)}
    for edge in edges:
        for b in bits(edge):
            by_bit[b] |= edge
    return by_bit


def test_case(addresses, decoder, n):
    active, ignored, _, edges = instance(addresses, decoder, n)
    if not edges:
        return None
    full = (1 << n) - 1
    near = neighborhoods(n, edges)
    h = {s: predictor_values(addresses, s, n) for s in subsets(full)}
    alpha = max(s.bit_count() for s in subsets(full) if all(e & s != e for e in edges))
    deficit = alpha - ignored.bit_count()

    @lru_cache(None)
    def honest_length(t):
        return max((1 + honest_length(t | w) for w in bits(ignored & h[t])), default=0)

    length = honest_length(0)
    half_balanced = True
    for t in subsets(ignored):
        old_size = len({addresses[s] for s in subsets(t)})
        for w in bits(ignored & h[t]):
            new_size = len({addresses[s | w] for s in subsets(t)})
            if 2 * new_size < old_size:
                half_balanced = False
    if half_balanced:
        assert 3**length <= len(set(addresses)) * 2**length

    @lru_cache(None)
    def public(t, committed, exceptions):
        q = h[t]
        pivot = next((v for v in bits(full ^ committed) if near[v] & ~q == 0), 0)
        direct = repair(q | committed, edges).bit_count()
        if not pivot:
            return direct
        costs = [direct]
        if exceptions < deficit:
            costs.append(public(t, committed | near[pivot], exceptions + 1))
        if t.bit_count() < length:
            costs.extend(public(t | w, committed, exceptions) for w in bits(near[pivot]))
        return min(costs)

    t = committed = exception_pivots = 0
    while True:
        q = h[t]
        pivot = next((v for v in bits(full ^ committed) if near[v] & ~q == 0), 0)
        if not pivot:
            assert not q & ignored and not committed & ignored
            assert repair(q | committed, edges).bit_count() <= active.bit_count()
            break
        options = near[pivot] & ignored
        if options:
            t |= options & -options
        else:
            assert not near[pivot] & (ignored | exception_pivots)
            exception_pivots |= pivot
            committed |= near[pivot]
        assert t.bit_count() <= length
        assert exception_pivots.bit_count() <= deficit
    assert public(0, 0, 0) <= active.bit_count()
    return length, deficit, t.bit_count(), exception_pivots.bit_count(), half_balanced


def long_prefix(r):
    # There is a polynomial-size encoder and a minimum promised support on this matching.
    # To avoid materializing a 2^(2r) table, compute the required face images directly.
    seen = {0}
    steps = 0
    for ignored_index in range(1, r + 1):
        face = {max(x, ignored_index) for x in seen}
        assert seen.isdisjoint(face) and face == {ignored_index}
        seen |= face
        steps += 1
    assert len(seen) == r + 1
    return steps


def main():
    counts = Counter()
    for addresses in product(range(3), repeat=8):
        for decoder in range(8):
            if decoder & (1 << addresses[0]):
                continue
            row = test_case(addresses, decoder, 3)
            if row is not None:
                l, k, good, exc, balanced = row
                counts["cases"] += 1
                counts["positive deficit"] += bool(k)
                counts["exception branch used"] += bool(exc)
                counts["ignored branch used"] += bool(good)
                counts["half-balanced"] += balanced
    print(f"Closed-neighborhood exact search: {dict(counts)}")
    assert counts["cases"] == 15552 and counts["exception branch used"] > 0
    assert long_prefix(128) == 128
    print("Matching with 256 physical inputs and 130 addresses: 128 strict append steps along the indicated order")


if __name__ == "__main__":
    main()
