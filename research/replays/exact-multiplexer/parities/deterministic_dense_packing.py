"""A common binary rank compression for interval-diagonal parity specifications.

Run with Python 3.10+ and no dependencies. A row or column is a Python integer,
with coordinate zero in its least significant bit. shared_columns returns the
columns of the P-by-ell matrix R. The constructor never enumerates a row space.
"""

from random import Random


def dot(x, y):
    return (x & y).bit_count() & 1


def echelon(rows):
    """Return a basis ordered by strictly increasing highest pivot position."""
    pivots = {}
    for row in rows:
        while row:
            key = row.bit_length()
            if key not in pivots:
                pivots[key] = row
                break
            row ^= pivots[key]
    return tuple(pivots[key] for key in sorted(pivots))


def prefix_score(basis, prefix, fixed):
    """Twice the expected count of nonzero rows annihilated by this column."""
    u = 0
    nonzero_dot = False
    for row in basis:
        if row.bit_length() > fixed:
            break
        u += 1
        nonzero_dot |= bool(dot(row, prefix))
    u_zero = u - int(nonzero_dot)
    return (1 << len(basis)) - (1 << u) + 2 * ((1 << u_zero) - 1)


def kernel_basis(basis, column):
    """Intersect the space with the new kernel, retaining the pivot order."""
    first = 0
    kept = []
    for row in basis:
        if dot(row, column):
            if not first:
                first = row
                continue
            row ^= first
        kept.append(row)
    return tuple(kept)


def shared_columns(spaces, width, cap=None):
    """Find R injective on every supplied full-rank row space in F_2^width."""
    if width < 0:
        raise ValueError("negative input width")
    spaces = [tuple(rows) for rows in spaces]
    if any(row < 0 or row.bit_length() > width for rows in spaces for row in rows):
        raise ValueError("row outside the ambient space")
    live = [echelon(rows) for rows in spaces]
    if any(len(rows) != len(basis) for rows, basis in zip(spaces, live)):
        raise ValueError("a supplied row family is dependent")
    maximum = max(map(len, live), default=0)
    cap = maximum if cap is None else cap
    if cap < maximum:
        raise ValueError("dimension exceeds the cap")
    ell = cap + (2 * len(live) + 1).bit_length()  # ceil(log2(2J+2))
    columns = []
    for _ in range(ell):
        column = 0
        for bit in range(width):
            alternative = column | (1 << bit)
            zero_score = sum(prefix_score(w, column, bit + 1) for w in live)
            one_score = sum(prefix_score(w, alternative, bit + 1) for w in live)
            if one_score < zero_score:
                column = alternative
        columns.append(column)
        live = [kernel_basis(w, column) for w in live]
        if not any(live):
            return tuple(columns + [0] * (ell - len(columns)))
    raise AssertionError("conditional expectation left a nonzero kernel vector")


def compressed(row, columns):
    return sum(dot(row, c) << i for i, c in enumerate(columns))


def solve_rows(rows, rhs):
    """Solve independent binary equations with nonpivot variables fixed to zero."""
    pivots = {}
    for row, bit in zip(rows, rhs):
        while row:
            key = row.bit_length() - 1
            if key not in pivots:
                pivots[key] = (row, bit)
                break
            other, value = pivots[key]
            row ^= other
            bit ^= value
        else:
            raise ValueError("expected independent equations")
    answer = 0
    for key in sorted(pivots):
        row, bit = pivots[key]
        answer |= (bit ^ dot(row, answer)) << key
    return answer


def all_subspace_prefixes():
    """Independently count every completion of every prefix in F_2^4."""
    width = 4
    pending = [(0,)]
    seen = set(pending)
    checks = 0
    for space in pending:
        basis = echelon(space)
        for fixed in range(width + 1):
            extensions = 1 << (width - fixed)
            for prefix in range(1 << fixed):
                tally = sum(not dot(v, prefix | (high << fixed))
                            for high in range(extensions) for v in space if v)
                assert prefix_score(basis, prefix, fixed) * extensions == 2 * tally
                checks += 1
        for v in range(1 << width):
            if v not in space:
                grown = tuple(sorted(space + tuple(x ^ v for x in space)))
                if grown not in seen:
                    seen.add(grown)
                    pending.append(grown)
    assert len(seen) == 67
    return checks


def triangular_fixture(rng, width, dimensions):
    """Compile a shared R, solve all right sides and query the actual lookup table."""
    groups = len(dimensions)
    rows = []
    diagonal = []
    offsets = [0]
    for g, count in enumerate(dimensions):
        own = ()
        while len(own) < count:
            own = echelon((*own, rng.getrandbits(width)))
        diagonal.append(own)
        for v in own:
            rows.append([0] * g + [v] + [rng.getrandbits(width) for _ in range(g + 1, groups)])
        offsets.append(len(rows))
    columns = shared_columns(diagonal, width)
    ell = len(columns)
    assert width > ell
    packed = [[compressed(v, columns) for v in row] for row in rows]
    for g, count in enumerate(dimensions):
        assert len(echelon(row[g] for row in packed[offsets[g]:offsets[g + 1]])) == count
    assert len(echelon(sum(v << (ell * g) for g, v in enumerate(row)) for row in packed)) == len(rows)

    lookup_masks = [sum(((column >> y) & 1) << h for h, column in enumerate(columns))
                    for y in range(width)]
    raw_rows = [sum(v << (width * g) for g, v in enumerate(row)) for row in rows]
    for target in range(1 << len(rows)):
        memory = [0] * groups
        for g in reversed(range(groups)):
            indices = range(offsets[g], offsets[g + 1])
            residual = [((target >> i) & 1) ^ (sum(dot(v, h) for v, h in zip(packed[i], memory)) & 1)
                        for i in indices]
            memory[g] = solve_rows([packed[i][g] for i in indices], residual)
        table = sum(dot(memory[g], mask) << (width * g + y)
                    for g in range(groups) for y, mask in enumerate(lookup_masks))
        assert sum(dot(row, table) << i for i, row in enumerate(raw_rows)) == target
    return width, ell, 1 << len(rows)


if __name__ == "__main__":
    checks = all_subspace_prefixes()
    print(f"{checks:,} exact conditional counts on all 67 binary four-space subspaces")
    rng = Random(271828)
    total = 0
    for width, dims in [(11, (2, 1, 2)), (17, (2, 3, 2, 1)), (23, (3, 0, 3, 2))]:
        ambient, ell, syndromes = triangular_fixture(rng, width, dims)
        total += syndromes
        print(f"{ambient} to {ell} columns per interval, {len(dims)} intervals, "
              f"{syndromes} complete syndromes")
    print(f"{total} binary memory tables checked against their original parity rows")
