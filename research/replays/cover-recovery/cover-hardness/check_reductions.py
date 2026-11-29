"""Finite independent controls for two SAT reductions to encoded vertex cover."""

from collections import Counter
from itertools import combinations, product


MODULUS = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011}


def mul(a, b, width):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a >> width:
            a ^= MODULUS[width]
        b >>= 1
    return value


def line(t, s, width):
    middle = mul(t, s, width)
    return s | (middle << width) | (mul(t, middle, width) << (2 * width))


def xor_all(values):
    result = 0
    for value in values:
        result ^= value
    return result


def true_clause(clause, assignment):
    return any(bool(assignment >> (abs(literal) - 1) & 1) == (literal > 0)
               for literal in clause)


def forbidden(q, width, clauses):
    """This table is built locally without searching for a satisfying assignment."""
    size = 1 << (3 * width)
    families = {}
    for clause in clauses:
        direction = 0
        for literal in clause:
            direction |= 1 << ((abs(literal) - 1) // width)
        families.setdefault(direction, []).append(clause)
    allowed = {0: {0}}
    for direction in range(1, 1 << q):
        indices = [i for i in range(q) if direction >> i & 1]
        if len(indices) > 2 and direction not in families:
            continue
        good = set()
        for states in product(range(1 << width), repeat=len(indices)):
            assignment = sum(a << (i * width) for i, a in zip(indices, states))
            if all(true_clause(c, assignment) for c in families.get(direction, ())):
                good.add(xor_all(line(i, a, width) for i, a in zip(indices, states)))
        allowed[direction] = good
    return {x * size + y for x, vertical in allowed.items()
            for y in range(size) if y not in vertical}


def full_transversals(q, width, bad):
    """Enumerate arbitrary transversals with f(0)=0 by incremental graph checks."""
    step = 1 << (3 * width)
    values = [0]

    def extend():
        x = len(values)
        if x == 1 << q:
            yield tuple(values)
            return
        for y in range(step):
            if all((x ^ u) * step + (y ^ v) not in bad for u, v in enumerate(values)):
                values.append(y)
                yield from extend()
                values.pop()

    yield from extend()


def cubic_control():
    line_checks = 0
    for width in (1, 2, 3, 4):
        slopes = range(min(1 << width, 5))
        for count in range(1, min(3, len(slopes)) + 1):
            for indices in combinations(slopes, count):
                values = {xor_all(line(t, s, width) for t, s in zip(indices, states))
                          for states in product(range(1 << width), repeat=count)}
                assert len(values) == 1 << (width * count)
                line_checks += 1
    families = [
        (2, 1, ((1, 2), (-1, -2))),
        (2, 1, ((1,), (-1,))),
        (2, 2, ((1, 2), (-1, 3), (2, -3, 4))),
        (2, 2, ((1,), (3,), (-1, -3))),
        (3, 2, ((1, 3, 5), (2,), (4,), (6,), (-1, -3, -5))),
        (3, 2, ((1,), (3,), (5,), (-1, -3, -5))),
    ]
    crossed = 0
    for q, width, clauses in families:
        bad = forbidden(q, width, clauses)
        expected = set()
        for assignment in range(1 << (q * width)):
            if all(true_clause(c, assignment) for c in clauses):
                columns = [line(i, (assignment >> (i * width)) % (1 << width), width)
                           for i in range(q)]
                expected.add(tuple(xor_all(c for i, c in enumerate(columns) if x >> i & 1)
                                   for x in range(1 << q)))
        possible = set(full_transversals(q, width, bad))
        assert possible == expected
        crossed += len(possible)
    print(f"Vandermonde direct sums: {line_checks}. Cayley instances: {len(families)}. "
          f"Anchored full independent transversals checked: {crossed}.")


def chunks(items, width):
    return [tuple(items[i:i+width]) for i in range(0, len(items), width)]


def grouped(nvars, clauses, width):
    left = chunks(list(range(nvars)), width)
    right = chunks(list(range(len(clauses))), width // 2)
    groups = []
    labels = []
    residual = []
    q = len(left) + len(right)
    for i, block in enumerate(left + right):
        variable_side = i < len(left)
        states = (product((0, 1), repeat=len(block)) if variable_side else
                  product(*(range(len(clauses[c])) for c in block)))
        group = []
        for state in states:
            code = sum(a << (j if variable_side else 2*j) for j, a in enumerate(state))
            value = code if variable_side else code << width
            vertex = len(labels)
            labels.append((1 << i) | (value << q))
            residual.append((i, value))
            group.append((vertex, dict(zip(block, state))))
        groups.append(group)
    edges = {tuple(sorted((a[0], b[0]))) for group in groups
             for a, b in combinations(group, 2)}
    for source in groups[:len(left)]:
        for target in groups[len(left):]:
            for u, assignments in source:
                for v, witnesses in target:
                    for c, slot in witnesses.items():
                        literal = clauses[c][slot]
                        variable = abs(literal) - 1
                        if variable in assignments and bool(assignments[variable]) != (literal > 0):
                            edges.add((u, v))
                            break
    rows = [[v for v, a in group] for group in groups]
    return rows, labels, residual, edges


def independent_optimum(groups, edges):
    """Try all partial clique transversals, permitting a skipped group."""
    best = []
    for options in product(*([None] + g for g in groups)):
        chosen = [v for v in options if v is not None]
        if len(chosen) > len(best) and all(pair not in edges for pair in combinations(chosen, 2)):
            best = chosen
    return best


def grouped_control():
    families = [
        (2, 2, ((1, 2), (-1, -2))),
        (2, 2, ((1,), (-1,))),
        (3, 2, ((1, 2, -3), (-1, 2), (3,))),
        (3, 2, ((1,), (2,), (3,), (-1, -2, -3))),
        (4, 3, ((1, 2, 3), (-1, 4), (-3,), (-4,))),
        (4, 4, ((1, 2, 3), (-1, 4), (-3,), (-4,))),
    ]
    edge_count = 0
    for nvars, width, clauses in families:
        groups, labels, residual, base_edges = grouped(nvars, clauses, width)
        q = len(groups)
        n0 = len(labels)
        optimum = independent_optimum(groups, base_edges)
        sat = any(all(true_clause(c, a) for c in clauses) for a in range(1 << nvars))
        assert (len(optimum) == q) == sat
        surplus = 2 * ((1 << width) - width - 1)
        copies = surplus + 1
        half = max(q * copies, 1 << (q + 2 * width))
        base = n0 * copies
        total = base + 2 * half
        tag = 1 << (q + 2 * width)
        all_labels = labels * copies + [v for _ in range(half) for v in (0, tag)]
        edges = [(u + c * n0, v + c * n0) for c in range(copies) for u,v in base_edges]
        edges.extend((v, v + 1) for v in range(base, total - 1))
        edges.extend((c * n0 + group[0], base + 2 * (c*q+i) + 1)
                     for c in range(copies) for i, group in enumerate(groups))
        edge_count += len(edges)
        degree = Counter(v for edge in edges for v in edge)
        assert max(degree.values()) <= max(3, (3 * width + 1) * (1 << width) + 1)
        assert len(degree) == total
        assert all(all_labels[u] != all_labels[v] for u,v in edges)
        assert (tag << 1) <= total
        target = copies * (n0 - q) + half
        lower = copies * (n0 - len(optimum)) + half
        if not sat:
            assert lower >= target + copies > target + surplus
            continue
        sigma = [residual[v][1] for v in optimum]

        def syndrome(address):
            raw = address >> q
            return raw ^ xor_all(s for i, s in enumerate(sigma) if address >> i & 1)

        active = [syndrome(v) != 0 for v in all_labels]
        assert sum(active) == target == lower
        assert all(active[u] or active[v] for u,v in edges)
        assert all(syndrome(all_labels[u] ^ all_labels[v]) for u,v in edges)
        assert all(syndrome(v) < (1 << width) or not (syndrome(v) % (1 << width))
                   for v in all_labels)
    print(f"Grouped, copied and connected instances: {len(families)}. "
          f"Edges checked against the public labels: {edge_count}.")


def gate_control():
    def nonzero(bits, width):
        if width == 1:
            return bits[1], 0
        high = 1 << (width - 1)
        low_bits = [0] + [bits[v] ^ bits[v + high] for v in range(1, high)]
        low, previous = nonzero(low_bits, width - 1)
        return low | xor_all(bits[high:]), previous + 2 * (high - 1) + 1

    checks = 0
    for width in range(1, 5):
        size = 1 << width
        masks = (range(1 << (size - 1)) if width < 4 else
                 [0, (1 << (size - 1)) - 1, 857, 17771, 3301, 4456, 8431])
        for mask in masks:
            bits = [0] + [(mask >> i) & 1 for i in range(size - 1)]
            value, gates = nonzero(bits, width)
            assert value == bool(xor_all(i for i in range(1, size) if bits[i]))
            assert gates - (size - 2) == size - width - 1
            checks += 1
    print(f"Recursive full-basis syndrome circuit: {checks} truth/size comparisons.")


if __name__ == "__main__":
    cubic_control()
    grouped_control()
    gate_control()
