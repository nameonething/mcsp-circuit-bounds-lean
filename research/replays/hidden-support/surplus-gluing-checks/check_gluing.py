"""Independent exact F3 replay for one-cut reconstruction and nested lifts.

No third-party dependencies. Masks name physical variables throughout.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random


def subsets(mask):
    current = mask
    while current:
        yield current
        current = (current - 1) & mask
    yield 0


def ones(mask):
    return dict.fromkeys(subsets(mask), 1)


def add(a, b):
    out = a.copy()
    for key, value in b.items():
        new = (out.get(key, 0) + value) % 3
        if new:
            out[key] = new
        else:
            out.pop(key, None)
    return out


def scale(a, k):
    return {key: (k * v) % 3 for key, v in a.items()} if k % 3 else {}


def convolution(a, b):
    out = {}
    for key, x in a.items():
        for other, y in b.items():
            if key & other == 0:
                joined = key | other
                out[joined] = (out.get(joined, 0) + x * y) % 3
    return {k: v for k, v in out.items() if v}


def hadamard(a, b):
    return {k: v * b[k] % 3 for k, v in a.items() if k in b}


def discard(a, mask):
    return {k: v for k, v in a.items() if not k & mask}


def slice_at(a, mask):
    return {k ^ mask: v for k, v in a.items() if k & mask == mask}


def embed(phase, z_mask, x_array):
    out = {}
    for z_part in subsets(z_mask):
        factor = pow(phase, z_part.bit_count(), 3)
        if factor:
            out.update({z_part | k: factor * v % 3 for k, v in x_array.items()})
    return out


class Expressions:
    """A DAG using only the operations allowed in the gluing identity."""

    def __init__(self):
        self.nodes = []
        self.ids = {}
        self.zero = self.make("literal", 0)
        self.one = self.make("literal", 1)
        self.raw = self.make("raw")

    def make(self, op, *args):
        key = (op, *args)
        if key not in self.ids:
            self.ids[key] = len(self.nodes)
            self.nodes.append(key)
        return self.ids[key]

    def plus(self, a, b):
        if a == self.zero:
            return b
        if b == self.zero:
            return a
        return self.make("plus", *sorted((a, b)))

    def total(self, values):
        out = self.zero
        for value in values:
            out = self.plus(out, value)
        return out

    def times(self, a, b):
        if self.zero in (a, b):
            return self.zero
        if a == self.one:
            return b
        if b == self.one:
            return a
        return self.make("times", *sorted((a, b)))

    def circ(self, a, b):
        if self.zero in (a, b):
            return self.zero
        return self.make("circ", *sorted((a, b)))

    def neg(self, a):
        return self.make("neg", a) if a != self.zero else a

    def minus(self, a, b):
        return self.plus(a, self.neg(b))

    def remove(self, a, mask):
        return self.make("remove", a, mask) if mask and a != self.zero else a

    def shift(self, a, mask):
        return self.make("shift", a, mask) if mask and a != self.zero else a

    def const(self, a):
        return self.make("const", a) if a != self.zero else a

    def inv(self, a):
        return self.times(self.const(a), self.times(a, a))

    def evaluator(self, raw, extra=None):
        extra = {} if extra is None else extra

        @lru_cache(None)
        def evaluate(index):
            op, *args = self.nodes[index]
            if op == "raw":
                return raw
            if op == "supplied":
                return extra[args[0]]
            if op == "literal":
                return {0: args[0]} if args[0] else {}
            a = evaluate(args[0])
            if op == "neg":
                return scale(a, 2)
            if op == "const":
                return {0: a[0]} if 0 in a else {}
            if op == "remove":
                return discard(a, args[1])
            if op == "shift":
                return slice_at(a, args[1])
            b = evaluate(args[1])
            return {"plus": add, "times": convolution, "circ": hadamard}[op](a, b)

        return evaluate

    def lift(self, target, pivot, supplied=None):
        """Input a symbolic correction on the cofactor; output its three layers."""
        tail = self.shift(self.raw, pivot)
        initial = (self.minus(self.remove(self.raw, pivot), tail), tail, self.zero)

        @lru_cache(None)
        def visit(node):
            op, *args = self.nodes[node]
            if op == "raw":
                return initial
            if op == "supplied":
                return supplied[args[0]]
            if op == "literal":
                return (node, self.zero, self.zero)
            a = visit(args[0])
            if op == "neg":
                return tuple(self.neg(v) for v in a)
            if op == "remove":
                return tuple(self.remove(v, args[1]) for v in a)
            if op == "shift":
                return tuple(self.shift(v, args[1]) for v in a)
            if op == "const":
                return (self.total(self.const(v) for v in a), self.zero, self.zero)
            b = visit(args[1])
            if op == "plus":
                return tuple(self.plus(x, y) for x, y in zip(a, b))
            bins = [[], [], []]
            for j, x in enumerate(a):
                for k, y in enumerate(b):
                    if op == "times":
                        bins[(j + k) % 3].append(self.times(x, y))
                    elif op == "circ":
                        bins[(j * k) % 3].append(self.circ(x, y))
                    else:
                        raise ValueError(op)
            return tuple(self.total(row) for row in bins)

        return visit(target), tail


def differences(arrays, x_mask):
    base = tuple(a.get(0, 0) for a in arrays)
    assert sum(base) % 3 == 1
    basis = []
    for anchor in sorted(subsets(x_mask)):
        v = tuple((a.get(anchor, 0) - b) % 3 for a, b in zip(arrays, base))
        assert sum(v) % 3 == 0
        if any(v) and (not basis or (v[1] * basis[0][1][2] - v[2] * basis[0][1][1]) % 3):
            basis.append((anchor, v))
            if len(basis) == 2:
                break
    return base, basis


def repair(expr, c, aux, values, x_mask):
    """Choose witnesses from the stated projected affine plane and emit the DAG."""
    base, witnesses = differences(values, x_mask)
    rank = len(witnesses)
    if rank == 0:
        for j in (1, 2):
            if base[j]:
                return expr.circ(c[j], c[j]), 0, (0, f"phase{j}")
        ux = expr.circ(c[0], c[0])
        z = expr.times(aux, expr.inv(expr.circ(aux, ux)))
        return expr.times(z, ux), 0, (0, "aux")

    removed = 0
    for anchor, _ in witnesses:
        removed |= anchor
    restricted = tuple(expr.remove(v, removed) for v in c)
    d = [
        [expr.minus(expr.remove(expr.shift(old, anchor), removed), keep)
         for old, keep in zip(c, restricted)]
        for anchor, _ in witnesses
    ]
    if rank == 1:
        vector = witnesses[0][1]
        j, k = next((j, (j + 1) % 3) for j in range(3) if vector[j] and vector[(j + 1) % 3])
        ratio = expr.times(d[0][k], expr.inv(d[0][j]))
        z = expr.times(ratio, expr.const(ratio))
        label = (1, "support" + str(sum(bool(i) for i in vector)))
    else:
        # D_i1 y + D_i2 z = -D_i0 with y=Z^-1, z=Z^-2=Z.
        def det(a, b, c, d):
            return expr.minus(expr.times(a, d), expr.times(b, c))

        a, b = d
        denominator = det(a[1], a[2], b[1], b[2])
        numerator = det(a[1], expr.neg(a[0]), b[1], expr.neg(b[0]))
        z = expr.times(numerator, expr.inv(denominator))
        label = (2, "overlap" if witnesses[0][0] & witnesses[1][0] else "disjoint")
    z_squared = expr.times(z, z)
    result = expr.total((expr.times(z, restricted[0]), restricted[1], expr.times(z_squared, restricted[2])))
    return result, removed, label


def algebra_case(points, x_mask, z_mask, auxiliary, ignored=0):
    assert (x_mask & z_mask) == 0 and not ignored & (x_mask | z_mask)
    h = tuple({k: pt[j] for k, pt in points.items() if pt[j]} for j in range(3))
    layers = [embed(j, z_mask, h[j]) for j in range(3)]
    inputs = [*layers, embed(1, z_mask, auxiliary)]
    expr = Expressions()
    names = [expr.make("supplied", j) for j in range(4)]
    result, removed, label = repair(expr, names[:3], names[3], layers, x_mask)
    got = expr.evaluator({}, inputs)(result)
    assert got == ones(z_mask | (x_mask & ~removed))
    assert all(not key & ignored for key in got)
    return label, removed


def algebra_checks():
    plane = tuple((a, b, (1 - a - b) % 3) for a, b in product(range(3), repeat=2))
    labels = Counter()
    for points in product(plane, repeat=4):
        label, _ = algebra_case(dict(enumerate(points)), 3, 4, {0: 1, 1: 2, 2: 1})
        labels[label] += 1
    # First independent witnesses are 011 and 110. Variable 1000 survives both.
    points = dict.fromkeys(subsets(15), (1, 0, 0))
    points.update({3: (0, 1, 0), 6: (0, 0, 1), 11: (1, 2, 1), 14: (2, 1, 1)})
    label, removed = algebra_case(points, 15, 48, {0: 1, 1: 2, 8: 1}, ignored=64)
    assert label == (2, "overlap") and removed == 7
    # Rank one may have all three nonzero coordinates in characteristic three.
    points = {s: tuple((i + (s % 3)) % 3 for i in (2, 1, 1)) for s in subsets(7)}
    label, removed = algebra_case(points, 7, 24, {0: 1, 2: 1, 4: 2}, ignored=32)
    assert label == (1, "support3") and removed == 1
    # An empty W after deleting its pivot, and empty X, are both legal.
    for base in plane:
        algebra_case({0: base}, 0, 0, {0: 1}, ignored=1)
    assert sum(labels.values()) == 9**4
    assert {key[0] for key in labels} == {0, 1, 2}
    return labels


def check_units():
    count = 0
    identity = {0: 1}
    for tail in product(range(3), repeat=7):
        for base in (1, 2):
            a = {i: v for i, v in enumerate((base, *tail)) if v}
            inverse = scale(convolution(a, a), base)
            assert convolution(a, inverse) == identity
            count += 1
    return count


def mobius_moments(fn, active):
    """Multilinear coefficients c_T from the Boolean truth table; square modulo 3."""
    data = {s: int(fn(s)) for s in subsets(active)}
    bit = 1
    while bit <= active:
        if bit & active:
            for s in data:
                if s & bit:
                    data[s] = (data[s] - data[s ^ bit]) % 3
        bit <<= 1
    data[0] = 1
    return {k: v * v % 3 for k, v in data.items() if v}


def gate_tree(depth, modes):
    """Nested NAE blocks; each W consists of two physical inputs."""
    controls = [3 << (2 * i) for i in range(depth)]
    leaves = [1 << (2 * depth + i) for i in range(depth + 1)]
    active = sum(controls) | sum(leaves)

    def truth(mask):
        v = bool(mask & leaves[-1])
        for i in reversed(range(depth)):
            bits = (mask & controls[i]).bit_count()
            s = bool(bits % 2) if modes[i] == "xor" else bool(bits)
            other = bool(mask & leaves[i])
            v = (s != v) or (s != other)
        return v

    return truth, active, controls


def check_boolean_chain(truth, active, controls, check_ignored=False):
    depth = len(controls)
    expr = Expressions()
    by_depth = []

    def compile_stage(index, active):
        mu = mobius_moments(truth, active)
        if index == depth:
            assert mu == ones(active)
            return expr.raw, 0
        group = controls[index]
        pivot = group & -group
        z_mask = group ^ pivot
        rest = active & ~group
        inner, already_removed = compile_stage(index + 1, rest)
        x_mask = rest & ~already_removed
        c, aux = expr.lift(inner, pivot)
        aux = expr.remove(aux, already_removed)
        run = expr.evaluator(mu)
        values = [run(col) for col in c]
        for phase, col in enumerate(values):
            assert col == embed(phase, z_mask, discard(col, z_mask))
            assert all(not s & (already_removed | pivot) for s in col)
        projected = {}
        for col in values:
            projected = add(projected, discard(col, z_mask))
        assert projected == ones(x_mask)
        assert run(aux) == embed(1, z_mask, discard(run(aux), z_mask)) and run(aux)[0] == 1
        result, anchors, label = repair(expr, c, aux, values, x_mask)
        removed = already_removed | anchors | pivot
        assert run(result) == ones(active & ~removed)
        by_depth.append((label, removed.bit_count()))
        return result, removed

    output, gone = compile_stage(0, active)
    self_run = expr.evaluator(mobius_moments(truth, active))
    assert self_run(output) == ones(active & ~gone)
    if check_ignored:
        ignore_bit = 1 << active.bit_length()
        mu = mobius_moments(lambda m: truth(m & active), active | ignore_bit)
        assert mu == mobius_moments(truth, active)
        assert expr.evaluator(mu)(output) == ones(active & ~gone)
    return len(expr.nodes), by_depth


def random_boolean_chain(seed, depth):
    """Actual Boolean cofactors, with OR blocks and a read-once OR leaf."""
    rng = Random(seed)
    controls = [3 << (2 * i) for i in range(depth)]
    leaves = 7 << (2 * depth)
    active = sum(controls) | leaves
    remaining = active
    branches = []
    for group in controls:
        remaining &= ~group
        values = {k: bool(rng.randrange(2)) for k in sorted(subsets(remaining))}
        values[0] = True
        branches.append((group, remaining, values))

    def truth(mask):
        for group, after, values in branches:
            if mask & group:
                return values[mask & after]
        return bool(mask & leaves)

    return truth, active, controls


def nested_algebra(seed):
    """Lift an inner Cramer correction twice through independently supplied layers."""
    rng = Random(seed)
    expr = Expressions()
    extras = {}
    def supply(value):
        label = len(extras)
        extras[label] = value
        return expr.make("supplied", label)

    def random_array(mask):
        values = {s: rng.randrange(3) for s in sorted(subsets(mask))}
        return {s: x for s, x in values.items() if x}

    # Witnesses 1 and 2 force Cramer's branch. Other coefficients vary freely.
    pts = {s: (1, 0, 0) for s in subsets(15)}
    pts.update({1: (0, 1, 0), 2: (0, 0, 1), 5: (2, 0, 2), 6: (1, 1, 2)})
    h = [{s: p[j] for s, p in pts.items() if p[j]} for j in range(3)]
    layers = [embed(j, 16, row) for j, row in enumerate(h)]
    aux = embed(1, 16, {0: 1, 1: 2, 2: 1, 4: 2})
    names = [supply(a) for a in (*layers, aux)]
    target, removed, label = repair(expr, names[:3], names[3], layers, 15)
    assert label[0] == 2
    ambient = 31
    active = ambient & ~removed
    assert expr.evaluator({}, extras)(target) == ones(active)
    result = [label]
    for outer_z in (32, 64):
        # Only the previous generation's leaves occur in the expression.
        used = {}
        seen = set()

        def collect(index):
            if index in seen:
                return
            seen.add(index)
            op, *args = expr.nodes[index]
            if op == "supplied":
                used[args[0]] = None
            elif op in ("times", "circ", "plus"):
                collect(args[0])
                collect(args[1])
            elif op in ("neg", "const", "remove", "shift"):
                collect(args[0])

        collect(target)
        for key in used:
            a, b = random_array(ambient), random_array(ambient)
            c = add(extras[key], scale(add(a, b), -1))
            used[key] = tuple(supply(embed(j, outer_z, part)) for j, part in enumerate((a, b, c)))
        # The raw leaf is absent from this supplied-layer control.
        new_layers, _ = expr.lift(target, outer_z << 3, supplied=used)
        run = expr.evaluator({}, extras)
        values = [run(x) for x in new_layers]
        projected = {}
        for j, row in enumerate(values):
            base = discard(row, outer_z)
            assert row == embed(j, outer_z, base)
            assert all(not s & ~active for s in base)
            projected = add(projected, base)
        assert projected == ones(active)
        a = random_array(active)
        a[0] = 1
        auxiliary = supply(embed(1, outer_z, a))
        target, removed, label = repair(expr, new_layers, auxiliary, values, active)
        active = (active & ~removed) | outer_z
        ambient |= outer_z
        assert expr.evaluator({}, extras)(target) == ones(active)
        result.append(label)
    return result


def main():
    print(f"Three-variable algebra: {check_units()} units inverse-checked")
    labels = algebra_checks()
    print(f"Affine-plane maps on two X variables: {sum(labels.values())}")
    for (rank, branch), count in sorted(labels.items()):
        print(f"  rank {rank}, {branch}: {count}")
    print("Additional cases: overlapping rank-two witnesses with a surviving X variable,")
    print("  three-coordinate rank-one difference, ignored labels, nine empty-universe cases")
    layers = Counter()
    max_nodes = 0
    for depth in (1, 2, 3):
        for modes in product(("or", "xor"), repeat=depth):
            size, trace = check_boolean_chain(*gate_tree(depth, modes), check_ignored=True)
            max_nodes = max(max_nodes, size)
            layers.update(label for label, _ in trace)
        print(f"Nested NAE: {2**depth} actual {depth}-cut circuits, {3*depth+1} physical inputs")
    print(f"Actual circuit correction branches: {dict(sorted(layers.items()))}")
    print(f"Largest explicit NAE-circuit DAG: {max_nodes} nodes")
    truth_lifts = Counter()
    for depth, number in ((2, 24), (3, 12)):
        for seed in range(number):
            _, trace = check_boolean_chain(*random_boolean_chain(seed, depth))
            truth_lifts.update(label for label, _ in trace)
        print(f"Additional Boolean OR-multiplexer cofactor chains: {number} at depth {depth}")
    print(f"Additional Boolean chain branches: {dict(sorted(truth_lifts.items()))}")
    _, hard_trace = check_boolean_chain(*random_boolean_chain(60, 3), check_ignored=True)
    assert [label for label, _ in hard_trace] == [(1, "support2"), (2, "overlap"), (1, "support3")]
    print(f"Boolean seed 60: overlapping Cramer correction lifted through an outer rank-one cut: {hard_trace}")
    abstract = Counter()
    for seed in range(12):
        abstract.update(nested_algebra(seed))
    print(f"12 independent three-cut algebraic chains with forced inner Cramer: {dict(sorted(abstract.items()))}")
    print("All exact identities passed.")


if __name__ == "__main__":
    main()
