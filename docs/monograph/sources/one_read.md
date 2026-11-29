[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `one_read/`

- [`one_read/one_read_cover.py`](#src-one-read-one-read-cover-py)

<a id="src-one-read-one-read-cover-py"></a>

<details>
<summary>one_read/one_read_cover.py</summary>

<!-- master-source one_read/one_read_cover.py 9417242d7cba1d52e037fa18855e8614d64255f57b229e8c0264b05d6a48822c -->
~~~~~~~python
"""Exact finite checks for one-read recovery from a table of incidence parities.

Run with Python 3.10 or later. No solver or third-party package is required.
All indices in a copy of the universe precede the next copy's indices.
"""

from collections import Counter
from itertools import combinations, product
from random import Random


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            column = row.bit_length() - 1
            if column not in pivots:
                pivots[column] = row
                break
            row ^= pivots[column]
    return len(pivots)


def minimum_cover(sets, universe_size):
    goal = set(range(universe_size))
    for size in range(1, len(sets) + 1):
        for selected in combinations(range(len(sets)), size):
            if set().union(*(sets[j] for j in selected)) == goal:
                return selected
    raise ValueError("The supplied sets must cover the universe")


def all_reads(sets, universe_size, copies):
    # None covers both constant outputs and reads whose response is ignored.
    return [None] + [
        (t * universe_size + v, t * len(sets) + j)
        for t in range(copies)
        for j, group in enumerate(sets)
        for v in sorted(group)
    ]


def equation_rows(route):
    """Coefficient masks of the success equations, before their signed constants."""
    count = len(route)
    rows = []
    for p, choice in enumerate(route):
        row = 1 << p
        if choice is not None:
            q, label = choice
            row ^= (1 << q) | (1 << (count + label))
        rows.append(row)
    return rows


def directed_cycles(route):
    finished = set()
    cycles = []
    for start in range(len(route)):
        path = []
        position = {}
        p = start
        while p is not None and p not in finished and p not in position:
            position[p] = len(path)
            path.append(p)
            p = None if route[p] is None else route[p][0]
        if p in position:
            cycles.append(path[position[p]:])
        finished.update(path)
    return cycles


def rank_and_cover(sets, universe_size, route):
    """Return the rank decomposition and a set cover in each address layer."""
    cycles = directed_cycles(route)
    on_cycles = set()
    selected = set()
    cycle_rows = []
    for cycle in cycles:
        row = 0
        for p in cycle:
            on_cycles.add(p)
            q, label = route[p]
            assert q // universe_size == label // len(sets)
            assert q % universe_size in sets[label % len(sets)]
            selected.add(label)
            row ^= 1 << label
        cycle_rows.append(row)
    for p in range(len(route)):
        if p not in on_cycles:
            t, v = divmod(p, universe_size)
            j = next(j for j, group in enumerate(sets) if v in group)
            selected.add(t * len(sets) + j)
    rank = len(route) - len(cycles) + binary_rank(cycle_rows)
    covers = [
        {j for j in range(len(sets)) if t * len(sets) + j in selected}
        for t in range(len(route) // universe_size)
    ]
    for cover in covers:
        assert set().union(*(sets[j] for j in cover)) == set(range(universe_size))
    assert sum(map(len, covers)) <= rank
    return rank, covers


def verify_route(sets, universe_size, route, optimum):
    rank, covers = rank_and_cover(sets, universe_size, route)
    actual = binary_rank(equation_rows(route))
    assert rank == actual
    assert all(len(cover) >= optimum for cover in covers)
    return rank


def verify_syndromes(route, set_variables):
    """Obtain all signed success probabilities by directly evaluating the lookup."""
    count = len(route)
    bits = count + set_variables
    histogram = Counter()
    for word in range(1 << bits):
        signs = 0
        for p, choice in enumerate(route):
            target = (word >> p) & 1
            reply = 0
            if choice is not None:
                q, label = choice
                reply = ((word >> q) ^ (word >> (count + label))) & 1
            signs |= (target ^ reply) << p
        histogram[signs] += 1
    rank = binary_rank(equation_rows(route))
    assert len(histogram) == 1 << rank
    assert set(histogram.values()) == {1 << (bits - rank)}


def verify_profile(sets, universe_size, copies):
    """Test the optimal advice schemes and exact information in the full tables."""
    cover = minimum_cover(sets, universe_size)
    chosen = [next(j for j in cover if v in sets[j]) for v in range(universe_size)]
    # The instance has vertex 0 in every set, giving a legal second read.
    assert all(0 in group for group in sets)
    reads = all_reads(sets, universe_size, copies)[1:]
    bins = {}
    target_count = universe_size * copies
    total_bits = target_count + len(sets) * copies
    for word in range(1 << total_bits):
        target = word & ((1 << target_count) - 1)
        masks = word >> target_count
        d = {(q, label): ((target >> q) ^ (masks >> label)) & 1 for q, label in reads}
        for p in range(target_count):
            t, v = divmod(p, universe_size)
            label = t * len(sets) + chosen[v]
            anchor = t * universe_size
            one = ((masks >> label) & 1) ^ d[p, label]
            two = ((target >> anchor) & 1) ^ d[anchor, label] ^ d[p, label]
            assert one == two == (target >> p) & 1
        side = tuple(d[read] for read in reads)
        fiber = bins.setdefault(side, set())
        assert target not in fiber
        fiber.add(target)
    assert len(bins) == 1 << (total_bits - copies)
    assert all(len(fiber) == 1 << copies for fiber in bins.values())
    return 1 << total_bits


def set_families(universe_size, count):
    # Sets have labels, including in the cases of repeated sets.
    options = [
        frozenset(i for i in range(universe_size) if mask >> i & 1)
        for mask in range(1, 1 << universe_size)
    ]
    for sets in product(options, repeat=count):
        if len(set().union(*sets)) == universe_size:
            yield sets


def main():
    rng = Random(81397)
    routes = 0
    families = 0
    histograms = 0
    for n, m, copies in [(2, 2, 2), (3, 2, 1), (3, 3, 1)]:
        for sets in set_families(n, m):
            optimum = len(minimum_cover(sets, n))
            options = all_reads(sets, n, copies)
            best = n * copies + 1
            for route in product(options, repeat=n * copies):
                best = min(best, verify_route(sets, n, route, optimum))
                routes += 1
            assert best == copies * optimum
            families += 1
            route = [rng.choice(options) for _ in range(n * copies)]
            verify_syndromes(route, m * copies)
            histograms += 1
    print(f"{routes:,} fixed read strategies exhausted across {families} labelled systems.")
    print(f"All min-ranks equal copies times optimum; {histograms} syndrome histograms checked.")

    for _ in range(400):
        n, m, copies = rng.randrange(3, 10), rng.randrange(2, 8), rng.randrange(1, 5)
        sets = [set() for _ in range(m)]
        for v in range(n):
            sets[rng.randrange(m)].add(v)
            for group in sets:
                if rng.random() < 0.2:
                    group.add(v)
        optimum = len(minimum_cover(sets, n))
        options = all_reads(sets, n, copies)
        route = [rng.choice(options) for _ in range(n * copies)]
        verify_route(sets, n, route, optimum)
    words = sum(verify_profile(sets, n, copies) for sets, n, copies in [
        (({0, 1}, {0, 2}), 3, 2),
        (({0, 1, 2}, {0, 2, 3}), 4, 1),
        (({0, 1}, {0, 2}, {0, 3}), 4, 1),
    ])
    print(f"400 wider routings checked; both decoders and every side-table fiber checked on {words:,} raw keys.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>
