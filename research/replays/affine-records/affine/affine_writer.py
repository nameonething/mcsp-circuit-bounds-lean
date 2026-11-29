"""Construct one ordinary, scalar MCSP instance from public binary measurements.

Use write_instance with independent training and validation samples. The paper
specifies the promise under which this computation is a reduction. No routine
in this module queries circuit size. Python 3.10+, standard library only.
"""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


@dataclass(frozen=True)
class OrdinaryInstance:
    table: tuple[int, ...]
    cutoff: int


FIXED_NO = OrdinaryInstance((0, 0, 0, 1), 0)


def parity(value):
    return value.bit_count() & 1


def minimum_affine_decoder(examples, address_bits):
    """Return (minimum-weight slope mask, output constant), or None if inconsistent.

    On samples from a full affine coset carrying an affine label, when the
    samples span that coset this also minimizes the size of an arbitrary
    Boolean circuit correct on the entire specified domain.
    """
    if address_bits < 0:
        raise ValueError("negative address length")
    anchor = None
    row_basis = {}
    for point, bit in examples:
        if not 0 <= point < 1 << address_bits or bit not in (0, 1):
            raise ValueError("invalid labeled point")
        if anchor is None:
            anchor = (point, bit)
            continue
        vector, label = point ^ anchor[0], bit ^ anchor[1]
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in row_basis:
                row_basis[pivot] = (vector, label)
                break
            row, right = row_basis[pivot]
            vector ^= row
            label ^= right
        if vector == 0 and label:
            return None
    if anchor is None:
        return 0, 0
    rows = tuple(row_basis.values())
    target = sum(label << j for j, (_, label) in enumerate(rows))
    choices = {}
    for i in range(address_bits):
        column = sum(((row >> i) & 1) << j for j, (row, _) in enumerate(rows))
        if column:
            choices.setdefault(column, i)
    previous = {0: None}
    queue = deque([0])
    while target not in previous:
        syndrome = queue.popleft()
        for column, i in choices.items():
            adjacent = syndrome ^ column
            if adjacent not in previous:
                previous[adjacent] = syndrome, i
                queue.append(adjacent)
    slope = 0
    current = target
    while previous[current] is not None:
        current, i = previous[current]
        slope ^= 1 << i
    return slope, anchor[1] ^ parity(slope & anchor[0])


def affine_system(equations, dimension):
    """Return (particular, nullspace_basis) or None, using binary vector masks."""
    rows = {}
    for vector, label in equations:
        if not 0 <= vector < 1 << dimension or label not in (0, 1):
            raise ValueError("invalid binary equation")
        while vector:
            i = vector.bit_length() - 1
            if i not in rows:
                rows[i] = (vector, label)
                break
            row, right = rows[i]
            vector ^= row
            label ^= right
        if vector == 0 and label:
            return None

    def back_substitute(free, use_rhs):
        point = free
        for i, (row, rhs) in sorted(rows.items()):
            if parity(row & point) != (rhs if use_rhs else 0):
                point |= 1 << i
        return point

    return back_substitute(0, True), tuple(
        back_substitute(1 << i, False) for i in range(dimension) if i not in rows
    )


def interpolate(offsets, features, dimension, examples):
    n = len(offsets)
    if n < 1 or n & (n - 1) or len(features) != n or dimension < 0:
        raise ValueError("a power-of-two table and matching binary features are required")
    if any(b not in (0, 1) for b in offsets) or any(v < 0 or v >= 1 << dimension for v in features):
        raise ValueError("offset or feature outside its specified range")
    equations = []
    for address, label in examples:
        if not 0 <= address < n or label not in (0, 1):
            raise ValueError("invalid labeled address")
        equations.append((features[address], label ^ offsets[address]))
    system = affine_system(equations, dimension)
    if system is None:
        return None
    coefficient, nullspace = system
    table = tuple(b ^ parity(v & coefficient) for b, v in zip(offsets, features))
    # Row-reduce the induced differences. Different coefficients may describe the same word.
    pivots = {}
    for h in nullspace:
        difference = sum(parity(v & h) << i for i, v in enumerate(features))
        while difference:
            j = difference.bit_length() - 1
            if j not in pivots:
                pivots[j] = difference
                break
            difference ^= pivots[j]
    return table, tuple(pivots.values())


def write_instance(offsets, features, dimension, training, validation, gate_cutoff, error_cutoff):
    """The caller supplies fresh validation data and an exact rational cutoff."""
    if gate_cutoff < 0 or not 0 <= error_cutoff <= 1:
        raise ValueError("invalid cutoff")
    fit = interpolate(offsets, features, dimension, training)
    if fit is None:
        return FIXED_NO
    table, _ = fit
    mistakes = total = 0
    for address, label in validation:
        if not 0 <= address < len(table) or label not in (0, 1):
            raise ValueError("invalid validation row")
        total += 1
        mistakes += table[address] != label
    if not total:
        raise ValueError("validation requires at least one labeled row")
    if Fraction(mistakes, total) > error_cutoff:
        return FIXED_NO
    return OrdinaryInstance(table, gate_cutoff)


def transformed(table, permutation, flip, sign):
    m = len(permutation)
    if set(permutation) != set(range(m)) or not 0 <= flip < 1 << m or sign not in (0, 1):
        raise ValueError("invalid signed input permutation")
    out = 0
    for x in range(1 << m):
        y = sum(((x >> j) & 1) << i for i, j in enumerate(permutation)) ^ flip
        out |= (((table >> y) & 1) ^ sign) << x
    return out


def transitive_on_fiber(table, independent_differences, generators):
    """Test a given group. Reject generators that fail to preserve the specified fiber."""
    n = len(table)
    m = n.bit_length() - 1
    if n != 1 << m or any(x not in (0, 1) for x in table):
        raise ValueError("invalid binary table")
    basis = tuple(independent_differences)
    generators = tuple(generators)
    if any(v < 0 or v >= 1 << n for v in basis):
        raise ValueError("a difference lies outside the truth table")
    if any(len(perm) != m for perm, _, _ in generators):
        raise ValueError("generator has the wrong number of input bits")
    pivots = {}
    def reduce_word(v):
        for i in sorted(pivots, reverse=True):
            if v >> i & 1:
                v ^= pivots[i]
        return v
    for v in basis:
        remainder = reduce_word(v)
        if not remainder:
            raise ValueError("difference basis is dependent")
        pivots[remainder.bit_length() - 1] = remainder
    start = sum(value << x for x, value in enumerate(table))
    for perm, flip, sign in generators:
        if reduce_word(transformed(start, perm, flip, sign) ^ start):
            raise ValueError("generator moves the base point outside the affine fiber")
        if any(reduce_word(transformed(v, perm, flip, 0)) for v in basis):
            raise ValueError("generator fails to preserve the difference space")
    if len(basis) > 2 * m + 1 - m.bit_count():
        return False
    target_size = 1 << len(basis)
    reached = {start}
    queue = deque([start])
    while queue and len(reached) < target_size:
        v = queue.popleft()
        for perm, flip, sign in generators:
            w = transformed(v, perm, flip, sign)
            if w not in reached:
                reached.add(w)
                queue.append(w)
    return len(reached) == target_size


if __name__ == "__main__":
    # Exhaust over all samples in two bits and compare the solver with a brute-force coefficient list.
    features = (1, 2, 1, 2)
    offsets = (0, 0, 1, 1)
    checked = 0
    for partial in product((None, 0, 1), repeat=4):
        samples = [(i, bit) for i, bit in enumerate(partial) if bit is not None]
        possibilities = {
            tuple(b ^ parity(c & v) for b, v in zip(offsets, features))
            for c in range(4) if all(offsets[i] ^ parity(c & features[i]) == bit for i, bit in samples)
        }
        fit = interpolate(offsets, features, 2, samples)
        assert (fit is None) == (not possibilities)
        if fit:
            table, differences = fit
            assert table in possibilities and 1 << len(differences) == len(possibilities)
        checked += 1
    assert write_instance(offsets, features, 2, [(0, 1), (1, 0)], [(2, 0), (3, 1)], 1, Fraction(0)) == OrdinaryInstance((1, 0, 0, 1), 1)
    assert write_instance(offsets, features, 2, [(0, 1), (0, 0)], [(2, 0)], 1, Fraction(0)) == FIXED_NO
    assert write_instance(offsets, features, 2, [(0, 1)], [(0, 0)], 1, Fraction(0)) == FIXED_NO
    # Four input bits. Signed translations traverse the 32 affine perturbations of a matching quadratic.
    q = tuple(int(x & 3 == 3) ^ int(x & 12 == 12) for x in range(16))
    linear_words = [sum(((x >> j) & 1) << x for x in range(16)) for j in range(4)]
    basis = [*linear_words, (1 << 16) - 1]
    identity = tuple(range(4))
    flips = [(identity, 1 << j, 0) for j in range(4)]
    assert transitive_on_fiber(q, basis, [*flips, (identity, 0, 1)])
    assert not transitive_on_fiber(q, basis, flips)
    print(f"writer checked on {checked} partial inputs, both rejection paths and a 32-word orbit")
