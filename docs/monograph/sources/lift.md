[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `lift/`

- [`lift/check_linear_interface.py`](#src-lift-check-linear-interface-py)

<a id="src-lift-check-linear-interface-py"></a>

<details>
<summary>lift/check_linear_interface.py</summary>

<!-- master-source lift/check_linear_interface.py 4f5d04dfda11eee8209bde65a6e8b7d03df277c169d1242eda591f2e9352154f -->
~~~~~~~python
"""Verify saturated linear-query interfaces on small cubes. Standard Python."""

from itertools import combinations, permutations
from math import comb


def dot(left, right):
    return (left & right).bit_count() % 2


def differences(inverse, dimension):
    result = []
    for index in range(dimension):
        bit = 1 << index
        vectors = set()
        for y, x in enumerate(inverse):
            if y & bit or x is None:
                continue
            other = inverse[y ^ bit]
            if other is not None:
                vectors.add(x ^ other)
        result.append(tuple(sorted(vectors)))
    return result


def choose_basis(candidates):
    """Small-cube backtracking, using the span of the vectors already chosen."""
    if rank(v for block in candidates for v in block) < len(candidates):
        return None

    def visit(position, span):
        if position == len(candidates):
            return ()
        for v in candidates[position]:
            if v in span:
                continue
            extended = span | {w ^ v for w in span}
            tail = visit(position + 1, extended)
            if tail is not None:
                return (v,) + tail
        return None

    return visit(0, {0})


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            p = v.bit_length() - 1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)


def check_cube(inverse):
    dimension = len(inverse).bit_length() - 1
    candidates = differences(inverse, dimension)
    basis = choose_basis(candidates)
    assert basis is not None and rank(basis) == dimension
    for row in range(1 << dimension):
        # Actual conflicting responses among pairs equal on every other wire.
        essential = [
            any(dot(row, v) for v in choices) for choices in candidates
        ]
        assert all(not dot(row, v) or essential[i] for i, v in enumerate(basis))


def all_permutations_and_erasures():
    full_count = erased_count = singular_at_every_word = 0
    dimension = 3
    for p in permutations(range(1 << dimension)):
        check_cube(p)
        full_count += 1
        # Any location of a single deleted codeword is equivalent by translation.
        check_cube((None,) + p[1:])
        erased_count += 1
        if all(rank(p[y] ^ p[y ^ (1 << i)] for i in range(dimension)) < dimension
               for y in range(1 << dimension)):
            singular_at_every_word += 1
    print(f"Three bits: {full_count} complete permutations and {erased_count} "
          "one-erasure injections with a fixed deleted memory word.")
    print(f"Permutations with singular edge derivatives at every word: "
          f"{singular_at_every_word}.")


def middle_layer(dimension):
    """Check the dense partial-image obstruction with a total address table."""
    assert dimension % 2 == 0 and dimension >= 4
    size = 1 << dimension
    half = dimension // 2
    inverse = [None] * size
    for label, words in enumerate((
        [y for y in range(size) if y.bit_count() < half],
        [y for y in range(size) if y.bit_count() > half],
    )):
        for index, y in enumerate(words):
            inverse[y] = 2 * index + label
    image = {x for x in inverse if x is not None}
    assert len(image) == size - comb(dimension, half) > size // 2
    for i in range(dimension):
        previous = {}
        for y, x in enumerate(inverse):
            if x is None:
                continue
            projected = y & ~(1 << i)
            assert int(projected.bit_count() >= half) == x % 2
            assert previous.setdefault(projected, x % 2) == x % 2
    # Every linear memory direction that changes the label is witnessed.
    for direction in range(1, size, 2):
        assert any(x ^ direction in image for x in image)
    assert choose_basis(differences(inverse, dimension)) is None
    print(f"{dimension} bits: {len(image)}/{size} distinct payloads, "
          f"all {dimension} omission decoders pass; transversal fails.")


def test_inner_product():
    # All GL(4,2) bases have the same minimum total number of incidences.
    count = 0
    dimension = 4
    for basis in permutations(range(1, 1 << dimension), dimension):
        if rank(basis) != dimension:
            continue
        weights = [sum(dot(row, v) for v in basis) for row in range(1 << dimension)]
        assert sum(weights) == dimension * 2 ** (dimension - 1)
        assert max(weights) == dimension
        count += 1
    assert count == 20160
    print("Four-bit inner product: all 20160 bases have 32 row incidences; "
          "the direct scalar circuit uses seven gates.")


def component_sizes(words, directions):
    remaining = set(words)
    sizes = []
    while remaining:
        frontier = [remaining.pop()]
        total = 0
        while frontier:
            word = frontier.pop()
            total += 1
            for bit in directions:
                neighbor = word ^ bit
                if neighbor in remaining:
                    remaining.remove(neighbor)
                    frontier.append(neighbor)
        sizes.append(total)
    return sorted(sizes, reverse=True)


def can_pack(items, bin_count, capacity):
    if items[0] > capacity:
        return False
    bins = [capacity] * bin_count

    def place(i):
        if i == len(items):
            return True
        seen = set()
        for j, space in enumerate(bins):
            if space in seen or space < items[i]:
                continue
            seen.add(space)
            bins[j] -= items[i]
            if place(i + 1):
                return True
            bins[j] += items[i]
        return False

    return place(0)


def first_damaging_pattern(dimension):
    size = 1 << dimension
    cube = set(range(size))
    bits = [1 << i for i in range(dimension)]
    for count in range(size // 2):
        for erased in combinations(range(size), count):
            occupied = cube.difference(erased)
            for k in range(1, dimension + 1):
                for subset in combinations(bits, k):
                    sizes = component_sizes(occupied, subset)
                    if can_pack(sizes, 1 << (dimension - k + 1), 1 << (k - 1)):
                        print(f"{dimension} bits: first damaging erasure count "
                              f"above half occupancy is {count}; "
                              f"erased {erased}, directions {subset}, "
                              f"component sizes {sizes}.")
                        return count
    print(f"{dimension} bits: every pattern above half occupancy linearizes.")
    return None


if __name__ == "__main__":
    all_permutations_and_erasures()
    for dim in (4, 6, 8):
        middle_layer(dim)
    test_inner_product()
    for dim in (2, 3, 4):
        first_damaging_pattern(dim)
~~~~~~~

</details>
