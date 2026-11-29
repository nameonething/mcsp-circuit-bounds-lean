"""Independent bit-parallel search for the endpoint-index core (standard Python)."""

from collections import Counter
from functools import cache, lru_cache
from itertools import combinations
from time import perf_counter


def endpoint_value(x):
    # Compute the listed three entries of the 2-by-2 block directly.
    i, j, k, l = ((x >> shift) & 3 for shift in (0, 2, 4, 6))
    left = tuple(int(i == a) ^ int(j == a) for a in (0, 1))
    right = tuple(int(k == a) ^ int(l == a) for a in (0, 1))
    return (left[0] & right[0]) ^ (left[0] & right[1]) ^ (left[1] & right[0])


@cache
def lower_lane(n, i):
    step = 1 << i
    return sum(((1 << step) - 1) << j for j in range(0, 1 << n, 2 * step))


def flip(word, n, i):
    low, shift = lower_lane(n, i), 1 << i
    return ((word & low) << shift) | ((word >> shift) & low)


def split(word, n, i):
    low = lower_lane(n, i)
    zero, one = word & low, (word >> (1 << i)) & low
    for j in range(i + 1, n):
        keep, shift = lower_lane(n, j), 1 << (j - 1)
        zero = (zero | (zero >> shift)) & keep
        one = (one | (one >> shift)) & keep
    return zero, one


def four(word, n, i, j):
    a, b = split(word, n, i)
    a0, a1 = split(a, n - 1, j - 1)
    b0, b1 = split(b, n - 1, j - 1)
    return a0, b0, a1, b1


@cache
def destinations(s, h, keep):
    retained = keep.bit_count()
    positions = []
    for z in range(4):
        address = ((h >> z) & 1) << retained
        if keep & 1:
            address |= z & 1
        if keep & 2:
            address |= (z >> 1) << (keep & 1)
        positions.append(address << (s - 2))
    return tuple(positions)


def project(cofactors, places):
    a, b, c, d = cofactors
    i, j, k, l = places
    return (a << i) | (b << j) | (c << k) | (d << l)


def masks_of_word(word, n):
    full = (1 << (1 << n)) - 1
    return word, word ^ full


class Bound:
    def __init__(self):
        self.histogram = Counter()
        self.test = lru_cache(maxsize=220000)(self.search)

    def search(self, s, extra, positive, negative):
        self.histogram[s, extra] += 1
        if s == 1:
            return (not positive & 1 and not negative & 2) or (
                       not positive & 2 and not negative & 1)
        # Points p where the conflicting opposite label occurs at p XOR 2^i.
        shifted_neg = [flip(negative, s, i) for i in range(s)]
        single = [positive & w for w in shifted_neg]
        low = [lower_lane(s, i) for i in range(s)]
        has_zero = lambda mask, i: bool(mask & low[i])
        has_one = lambda mask, i: bool(mask & ~low[i])
        keeps = (0,) if extra == 0 else (0, 1, 2) if extra == 1 else (0, 1, 2, 3)
        for i, j in combinations(range(s), 2):
            diagonal = positive & flip(shifted_neg[j], s, i)
            # A corner indicator toggles with i only on a fixed j-slice, and
            # toggles with j only on a fixed i-slice. All simultaneous flips
            # preserve XOR. A corner changes on exactly one of the diagonals.
            bad_x = (has_one(single[i], j), has_zero(single[i], j))
            bad_y = (has_one(single[j], i), has_zero(single[j], i))
            odd = low[i] ^ low[j]
            bad_diagonal = (bool(diagonal & odd), bool(diagonal & ~odd))
            pos_slices = neg_slices = None
            for keep in keeps:
                ops = []
                if keep or not diagonal:
                    ops.append(6)
                for z in range(4):
                    x, y = z & 1, z >> 1
                    if not keep & 1 and bad_x[y]:
                        continue
                    if not keep & 2 and bad_y[x]:
                        continue
                    if not keep and bad_diagonal[x ^ y]:
                        continue
                    ops.append(1 << z)
                if ops and pos_slices is None:
                    pos_slices = four(positive, s, i, j)
                    neg_slices = four(negative, s, i, j)
                for h in ops:
                    places = destinations(s, h, keep)
                    a, b = project(pos_slices, places), project(neg_slices, places)
                    assert not a & b
                    # The labels can be interchanged by the free final sign.
                    if a > b:
                        a, b = b, a
                    spent = keep.bit_count()
                    if self.test(s - 1 + spent, extra - spent, a, b):
                        return True
        return False


def truth_wire(n, i):
    return sum(1 << x for x in range(1 << n) if x & (1 << i))


def gates(a, b, full):
    return (a ^ b, (~a & ~b) & full, a & ~b, ~a & b, a & b)


def unrestricted_small_minima(n, gate_cap):
    """Unpruned forward generation, independent of future uses and projections."""
    full = (1 << (1 << n)) - 1
    primary = tuple(truth_wire(n, i) for i in range(n))
    norm = lambda w: w if not w & 1 else w ^ full
    prim = frozenset(norm(p) for p in primary)
    frontier = {prim}
    costs = {p: 0 for p in prim | {0}}
    for k in range(1, gate_cap + 1):
        next_frontier = set()
        for available in frontier:
            for a, b in combinations(available, 2):
                for value in gates(a, b, full):
                    out = norm(value)
                    if out and out not in available:
                        costs.setdefault(out, k)
                        next_frontier.add(available | {out})
        frontier = next_frontier
    return costs


def small_controls():
    oracle = unrestricted_small_minima(3, 3)
    bound = Bound()
    cases = 0
    for w in range(0, 256, 2):
        if not all(flip(w, 3, i) != w for i in range(3)):
            continue
        for cap in (2, 3):
            assert bound.test(3, cap - 2, *masks_of_word(w, 3)) == (oracle.get(w, 4) <= cap)
            cases += 1
    print(f"Independent three-input all-gate enumeration agrees on {cases} full-support threshold tests.")


def check_schedule(schedule):
    output = []
    for x in range(256):
        wires = [(x >> i) & 1 for i in range(8)]
        for i, j, op, keep in schedule:
            a, b = wires[i], wires[j]
            w = (op >> (a + 2 * b)) & 1
            wires = [v for k, v in enumerate(wires) if k not in (i, j)] + (
                [a] if keep & 1 else []) + ([b] if keep & 2 else []) + [w]
        assert len(wires) == 1
        output.append(wires[0])
    target = [endpoint_value(x) for x in range(256)]
    assert output == target or output == [1 ^ x for x in target]


def replay_witness():
    schedule = ((0, 1, 2, 2),) * 4 + ((0, 2, 6, 0), (0, 1, 6, 0),
                  (0, 2, 6, 0), (0, 1, 6, 0), (0, 2, 8, 0), (0, 1, 8, 0), (0, 1, 6, 0))
    check_schedule(schedule)
    print("The supplied 11-gate schedule matches the index specification on all 256 rows.")


if __name__ == "__main__":
    small_controls()
    replay_witness()
    core = sum(endpoint_value(x) << x for x in range(256))
    assert core.bit_count() == 68
    assert all(flip(core, 8, i) != core for i in range(8))
    start = perf_counter()
    search = Bound()
    assert not search.test(8, 3, *masks_of_word(core, 8))
    info = search.test.cache_info()
    print(f"Eight inputs, ten gates, all first gates: UNSAT after {info.misses:,} "
          f"packed partial-table states ({info.hits:,} cache hits), {perf_counter()-start:.2f} s.")
    print("The eight-input endpoint core costs exactly 11 gates.")
