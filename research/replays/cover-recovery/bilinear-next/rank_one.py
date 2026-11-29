"""Sparse rank-one feasibility with a fixed four-gate rank-two completion."""

from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement, product


def pair(i, j):
    assert i != j
    return (1 << i) | (1 << j)


def dot(a, b):
    return (a & b).bit_count() & 1


@dataclass(frozen=True)
class Measurements:
    left: int
    right: int
    rows: tuple


def encode(inputs, gates, copies=0):
    """AND/NOT circuit, with the last signal required to equal one."""
    n = inputs + len(gates)
    base = n + 2 + 2 * copies
    anchor = pair(0, 1)
    rows = {(anchor, anchor, 1)}
    def forbid(a, b):
        rows.add((a, b, 0))
    def val(z):
        return pair(0, z + 2)
    def neg(z):
        return pair(1, z + 2)
    for z in range(n):
        forbid(val(z), neg(z))
        forbid(neg(z), val(z))
    for z, (op, x, y) in enumerate(gates, inputs):
        assert 0 <= x < z
        if op == "not":
            forbid(val(x), val(z))
            forbid(neg(x), neg(z))
        else:
            assert op == "and" and 0 <= y < z
            forbid(val(z), neg(x))
            forbid(val(z), neg(y))
            forbid(pair(x + 2, z + 2), pair(y + 2, z + 2))
    forbid(neg(n - 1), anchor)
    for k in range(copies):
        fresh = n + 2 + 2 * k
        for i in (0, 1):
            equality = pair(fresh + i, i)
            forbid(equality, anchor)
            forbid(anchor, equality)
    return Measurements(base, base, tuple(sorted(rows)))


def fixed_fallback(system):
    """Clone the distinguished zero-index endpoint on each side."""
    anchor = pair(0, 1)
    left_clone, right_clone = system.left, system.right
    rows = set()
    for a, b, c in system.rows:
        if c == 0 and a & 1 and b & 1:
            a ^= pair(0, left_clone)
            b ^= pair(0, right_clone)
        rows.add((a, b, c))
    rows.add((pair(0, left_clone), anchor, 0))
    rows.add((anchor, pair(0, right_clone), 0))
    rows.add((pair(1, left_clone + 1), anchor, 0))
    rows.add((anchor, pair(1, right_clone + 1), 0))
    return Measurements(system.left + 2, system.right + 2, tuple(sorted(rows)))


def scalar_four(a, b, left_clone, right_clone):
    x = a & 1
    xx = (a >> left_clone) & 1
    y = b & 1
    yy = (b >> right_clone) & 1
    return (x & (y ^ yy)) ^ (xx & y)


def accepts(inputs, gates):
    for setting in product((0, 1), repeat=inputs):
        signals = list(setting)
        for op, x, y in gates:
            signals.append(1 ^ signals[x] if op == "not" else signals[x] & signals[y])
        if signals[-1]:
            return True
    return False


def consistent(equations):
    pivots = {}
    for mask, label in equations:
        while mask:
            bit = mask.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = mask, label
                break
            row, rhs = pivots[bit]
            mask ^= row
            label ^= rhs
        if not mask and label:
            return False
    return True


def has_rank_one(system):
    # Enumerate the left cut and independently solve the right linear
    # equations. Translation invariance fixes its first endpoint to zero.
    for rest in range(1 << (system.left - 2)):
        left = (rest << 2) | 2
        right = [(1, 0), (2, 1)]
        if all(dot(a, left) or not c for a, b, c in system.rows):
            right.extend((b, c) for a, b, c in system.rows if dot(a, left))
            if consistent(right):
                return True
    return False


def check_system(system):
    lc, rc = system.left - 2, system.right - 2
    anchor = 3
    assert [r for r in system.rows if r[2]] == [(anchor, anchor, 1)]
    for a, b, c in system.rows:
        assert a.bit_count() == b.bit_count() == 2
        assert int((a & anchor) == anchor and (b & anchor) == anchor) == c
        assert scalar_four(a, b, lc, rc) == c
    diffs = [((1 << i) | (1 << j)) << side for i, j, side in
             [(0, lc + 1, 0), (1, lc, 0), (0, rc + 1, system.left),
              (1, rc, system.left)]]
    zeroes = {(a ^ anchor) | ((b ^ anchor) << system.left)
              for a, b, c in system.rows if not c}
    assert all(d in zeroes for d in diffs)
    assert all(not (a & b) for a, b in combinations(diffs, 2))


def check_common_factor_mixtures(system):
    count = 0
    for left_fixed in (False, True):
        groups = {}
        for a, b, c in system.rows:
            fixed, moving = (a, b) if left_fixed else (b, a)
            groups.setdefault(fixed, []).append((moving, c))
        for fixed, group in groups.items():
            # Check every distinct linear mixture here; the same XOR can
            # arise from many subsets. Reachability retains its parity label.
            span = {(0, 0)}
            for moving, c in group:
                span |= {(x ^ moving, y ^ c) for x, y in span}
            for moving, c in span:
                a, b = (fixed, moving) if left_fixed else (moving, fixed)
                assert scalar_four(a, b, system.left - 2, system.right - 2) == c
                count += 1
    return count


def circuits(inputs, count):
    choices = []
    for z in range(inputs, inputs + count):
        choices.append([("not", i, i) for i in range(z)] +
                       [("and", i, j) for i, j in combinations_with_replacement(range(z), 2)])
    return product(*choices)


if __name__ == "__main__":
    yes = no = mixtures = 0
    for inputs, limit in [(1, 3), (2, 3)]:
        for length in range(1, limit + 1):
            for gates in circuits(inputs, length):
                system = fixed_fallback(encode(inputs, gates))
                expected = accepts(inputs, gates)
                assert has_rank_one(system) == expected
                check_system(system)
                yes += expected
                no += not expected
                if length <= 2:
                    mixtures += check_common_factor_mixtures(system)
    # Independent enumeration of every left and right vector on a small
    # padded instance, including all four translations of each cut pair.
    padded = fixed_fallback(encode(1, (), copies=2))
    best_weight = None
    solutions = 0
    for u in range(1 << padded.left):
        for v in range(1 << padded.right):
            if all(dot(u, a) * dot(v, b) == c for a, b, c in padded.rows):
                solutions += 1
                w = u.bit_count() + v.bit_count()
                best_weight = w if best_weight is None else min(w, best_weight)
    assert solutions and best_weight >= 4
    print(f"Exhaustive circuit sources: {yes} satisfiable, {no} unsatisfiable;"
          " all rank-one decisions agree; every three-gate partial certificate and fixed rank-two matrix pass.")
    print(f"Common-factor span: {mixtures} distinct header/mixture/side tests.")
    print(f"Padded scalar witness control: {solutions} rank-one vector pairs, minimum combined weight {best_weight}.")
