"""Independent finite replay for independent-proof.md. Python 3.10+, stdlib."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Graph:
    def __init__(self):
        self.n = 0
        self.edges = []

    def vertices(self, count):
        old = self.n
        self.n += count
        return list(range(old, self.n))

    def edge(self, u, v):
        assert u != v
        self.edges.append(tuple(sorted((u, v))))

    def copy_in(self, other):
        shift = self.n
        self.n += other.n
        self.edges.extend((u + shift, v + shift) for u, v in other.edges)

    def meeting(self, e, f):
        if e == f:
            return False
        a, b = self.edges[e]
        c, d = self.edges[f]
        return a == c or a == d or b == c or b == d

    def neighborhood(self):
        rows = [0] * self.n
        for u, v in self.edges:
            assert not rows[u] >> v & 1
            rows[u] |= 1 << v
            rows[v] |= 1 << u
        return rows

    def check_structure(self, triangle_free=False):
        rows = self.neighborhood()
        assert all(row.bit_count() <= 3 for row in rows)
        if triangle_free:
            assert all(not (rows[u] & rows[v]) for u, v in self.edges)

    def cover_number(self):
        neighbors = self.neighborhood()

        @lru_cache(None)
        def alpha(alive):
            if not alive:
                return 0
            best_degree = -1
            for u in bits(alive):
                adjacent = neighbors[u] & alive
                degree = adjacent.bit_count()
                if degree <= 1:
                    return 1 + alpha(alive & ~(adjacent | (1 << u)))
                if degree > best_degree:
                    pick, best_degree = u, degree
            component = alive & -alive
            active = component
            while active:
                reached = 0
                for u in bits(active):
                    reached |= neighbors[u]
                active = reached & alive & ~component
                component |= active
            if component != alive:
                return alpha(component) + alpha(alive ^ component)
            rest = alive ^ (1 << pick)
            return max(alpha(rest), 1 + alpha(rest & ~neighbors[pick]))

        return self.n - alpha((1 << self.n) - 1)


def var_count(formula):
    return max((abs(lit) for clause in formula for lit in clause), default=0)


def best_clauses(formula):
    n = var_count(formula)
    return max(sum(any((x >> (abs(lit) - 1) & 1) == (lit > 0) for lit in clause)
                   for clause in formula) for x in range(1 << n))


def guarded(formula):
    guard = var_count(formula) + 1
    fresh = guard + 1
    output = [(guard,)]
    for clause in formula:
        if len(clause) < 3:
            output.append((-guard, *clause))
        else:
            a, b, c = clause
            output.extend(((-guard, a, fresh), (-fresh, b, c)))
            fresh += 1
    return output


def variable_clique_graph(formula):
    graph = Graph()
    occurrences = {}
    for ci, clause in enumerate(formula):
        for pos, lit in enumerate(clause):
            occurrences.setdefault(abs(lit), []).append((ci, pos, lit))
    false_vertex = {}
    for appearances in occurrences.values():
        ring = graph.vertices(2 * len(appearances))
        if len(ring) == 2:
            graph.edge(*ring)
        else:
            for j, u in enumerate(ring):
                graph.edge(u, ring[(j + 1) % len(ring)])
        for j, (ci, pos, lit) in enumerate(appearances):
            # Even member is selected by a false variable assignment.
            false_vertex[ci, pos] = ring[2 * j + (lit < 0)]
    for ci, clause in enumerate(formula):
        clique = graph.vertices(len(clause))
        for u, v in combinations(clique, 2):
            graph.edge(u, v)
        for pos, u in enumerate(clique):
            graph.edge(u, false_vertex[ci, pos])
    return graph


def matching(count):
    graph = Graph()
    for _ in range(count):
        graph.edge(*graph.vertices(2))
    return graph


def row(formula, S=None, exhaustive=True):
    sat = int(best_clauses(formula) == len(formula))
    guard = guarded(formula)
    assert best_clauses(guard) == len(guard) - 1 + sat
    orig = variable_clique_graph(guard)
    orig.check_structure()
    base = 2 * sum(map(len, guard)) - len(guard) + 1
    if exhaustive:
        assert orig.cover_number() == base - sat
    graph = Graph()
    graph.vertices(orig.n)
    for u, v in orig.edges:
        s, t = graph.vertices(2)
        graph.edge(u, s)
        graph.edge(s, t)
        graph.edge(t, v)
    m = len(graph.edges)
    if S is None:
        S = 1 << (m - 1).bit_length()
    assert S >= m and not S & (S - 1)
    graph.copy_in(matching(S - m))
    graph.check_structure(triangle_free=True)
    a = base + len(orig.edges) + S - m
    assert len(graph.edges) == S
    if exhaustive:
        assert graph.cover_number() == a - sat
    return graph, a, sat


class WrapperGates:
    """One input is the output of the factored common row table."""
    def __init__(self, q, ell, plus):
        self.gates = []
        # Input bits use little-endian ordering within each field.
        self.widths = (1, ell, ell, q, 1, ell, ell, q)
        start = 0
        fields = []
        for width in self.widths:
            fields.append(list(range(start, start + width)))
            start += width
        self.primary = start + 1
        u, i, j, e, v, k, l, f = fields

        def binary(op, left, right):
            self.gates.append((op, left, right))
            return self.primary + len(self.gates) - 1

        def equal(left, right):
            result = "1"
            for a, b in zip(left, right):
                bit = binary("XNOR", a, b)
                result = bit if result == "1" else binary("AND", result, bit)
            return result

        cell_eq = equal(j, l)
        diagonal = binary("AND", binary("AND", equal(i, k), cell_eq), equal(e, f))
        active = "1"
        for digit, threshold in zip(j, i):
            if not plus:
                threshold = ~threshold
            less = binary("LEFT_ZERO_RIGHT_ONE", digit, threshold)
            same = binary("XNOR", digit, threshold)
            active = binary("OR", less, binary("AND", same, active))
        adj = binary("AND", binary("AND", start, cell_eq), active)
        diag_tag = binary("OR", ~u[0], v[0])
        self.output = binary("OR", binary("AND", adj, ~v[0]), binary("AND", diagonal, diag_tag))
        assert len(self.gates) <= 20 * (q + ell + 1)

    def packed(self, inputs, size):
        all_bits = (1 << size) - 1
        wires = list(inputs)

        def value(wire):
            if wire == "1":
                return all_bits
            return wires[wire] if wire >= 0 else all_bits ^ wires[~wire]

        for op, a, b in self.gates:
            x, y = value(a), value(b)
            if op == "AND":
                result = x & y
            elif op == "OR":
                result = x | y
            elif op == "XNOR":
                result = all_bits ^ (x ^ y)
            else:
                assert op == "LEFT_ZERO_RIGHT_ONE"
                result = (all_bits ^ x) & y
            wires.append(result)
        return wires[self.output]


def wrappers(rows):
    L = len(rows)
    S = len(rows[0][0].edges)
    q, ell = S.bit_length() - 1, L.bit_length() - 1
    output_counts = []
    for plus in (True, False):
        graph = Graph()
        expected_budget = 0
        dummy = matching(S)
        for i, (component, a, b) in enumerate(rows):
            for j in range(L):
                use = j <= (i if plus else L - 1 - i)
                graph.copy_in(component if use else dummy)
                expected_budget += a - b if use else S
        graph.check_structure(triangle_free=True)
        # Cover optimization is independently checked in each of the disjoint cells.
        assert expected_budget == sum(
            (i + 1 if plus else L - i) * component.cover_number()
            + (L - (i + 1 if plus else L - i)) * dummy.cover_number()
            for i, (component, _, _) in enumerate(rows))
        if sum(b for _, _, b in rows) == 1:
            unique = next(i for i, (_, _, b) in enumerate(rows) if b)
            baseline = sum((i + 1 if plus else L - i) * a
                           + (L - (i + 1 if plus else L - i)) * S
                           for i, (_, a, _) in enumerate(rows))
            assert expected_budget == baseline - (unique + 1 if plus else L - unique)
        circuit = WrapperGates(q, ell, plus)
        count = (2 * len(graph.edges)) ** 2
        truth = bytearray((count + 7) // 8)
        samples = [bytearray(len(truth)) for _ in range(circuit.primary)]
        addresses = [(tag, i, j, e) for tag in (0, 1) for i in range(L)
                     for j in range(L) for e in range(S)]
        wire_bits = []
        for address in addresses:
            wire_bits.append([bool(value >> k & 1) for value, width in zip(address, (1, ell, ell, q))
                              for k in range(width)])
        restriction = 0
        for x, (u, i, j, e) in enumerate(addresses):
            for y, (v, k, l, f) in enumerate(addresses):
                index = x * len(addresses) + y
                slot, bit = index // 8, 1 << (index % 8)
                edge1 = (i * L + j) * S + e
                edge2 = (k * L + l) * S + f
                D = edge1 == edge2
                A = graph.meeting(edge1, edge2)
                actual = ((D or A, D), (A, D))[u][v]
                core = (i == k) and rows[i][0].meeting(e, f)
                if u == 1 and v == 0 and j == l == 0:
                    assert actual == core
                    restriction += 1
                if actual:
                    truth[slot] |= bit
                for w, enabled in enumerate((*wire_bits[x], *wire_bits[y], core)):
                    if enabled:
                        samples[w][slot] |= bit
        inputs = [int.from_bytes(data, "little") for data in samples]
        assert circuit.packed(inputs, count) == int.from_bytes(truth, "little")
        output_counts.append((count, restriction, len(circuit.gates), expected_budget))
    return output_counts


def feasible(plus, minus, delta):
    """Input entries are (last infeasible bound, inclusive right endpoint)."""
    answer = []
    for i, ((a, b), (c, d)) in enumerate(zip(plus, minus)):
        if a < b and c < d and a + 1 <= d + delta and c + 1 <= b + delta:
            answer.append(i)
    return answer


def interval_tests():
    L = 4
    ordered = list(combinations_with_replacement(range(-1, 5), L))
    tested = 0
    for a in ordered:
        pos = list(zip((-1, *a[:-1]), a))[::-1]
        for b in ordered:
            neg = list(zip((-1, *b[:-1]), b))
            for delta in range(4):
                keep = feasible(pos, neg, delta)
                brute = [i for i in range(L) if any(abs(x - y) <= delta
                         for x in range(pos[i][0] + 1, pos[i][1] + 1)
                         for y in range(neg[i][0] + 1, neg[i][1] + 1))]
                assert keep == brute and len(keep) <= delta + 1
                tested += 1
    for delta in range(7):
        pos = [(delta - i - 1, delta - i) for i in range(delta + 1)]
        neg = [(i - 1, i) for i in range(delta + 1)]
        assert len(feasible(pos, neg, delta)) == delta + 1
    return tested


def simulated_prune(status, delta):
    """Synthetic cutoff arithmetic; the output integers are not circuit-minimum measurements."""
    live = list(status)
    L = 1 << (len(live) - 1).bit_length()
    steps = 0
    first_possible = None
    while len(live) > delta + 1:
        padded = live + [0] * (L - len(live))
        all_int = []
        for sign in (0, 1):
            w = [(i + 1 if sign == 0 else L - i) for i in range(L)]
            base = 2 * L * L
            tau = base - sum(m * b for m, b in zip(w, padded))
            C = 23 + sign * delta
            running = -1
            maxes = {-1: -1}
            for k in range(base + 1):
                raw = C + (k % 4) if k >= tau else C - 1 - (k % 5)
                running = max(running, raw)
                maxes[k] = running
            all_int.append([(maxes[base - wi - 1], maxes[base - wi]) for wi in w])
        possible = feasible(*all_int, delta)
        if first_possible is None:
            first_possible = possible
        assert len(possible) <= delta + 1
        drop = next(i for i in range(len(live)) if i not in possible)
        before = any(live)
        live.pop(drop)
        assert any(live) == before
        steps += 1
    return steps, first_possible


def main():
    clauses = [(), (1,), (-1,), (2,), (-2,), (1, 2), (-1, 2), (1, -2),
               (-1, -2), (1, 1), (1, -1), (1, 2, -1)]
    formulas = [()] + [(c,) for c in clauses] + list(combinations(clauses, 2))
    formulas.extend([((1, 2, 3), (-1,), (-2,), (-3,)),
                     ((1, 2, -3), (-1, -2, 3), (1,), (3,))])
    counts = [0, 0]
    sizes = []
    for formula in formulas:
        g, _, sat = row(formula)
        counts[sat] += 1
        sizes.append(g.n)
    print(f"Guarded CNFs: {len(formulas)} formulas ({counts[1]} SAT, {counts[0]} UNSAT); "
          f"exact original and padded cover optima independently checked, "
          f"largest padded row {max(sizes)} vertices.")
    for source in (((), ((),)), (((),), ())):
        data = [row(formula, 32) for formula in source]
        results = wrappers(data)
        print(f"Actual guarded row bits {[b for _, _, b in data]}: plus/minus "
              f"(table entries, shared restriction entries, wrapper gates, cover) {results}.")
    # Power-of-two edge count and multiple row/cell bits, now with four simple
    # hand-numbered row graphs so all physical tagged entries remain small.
    small = []
    for i in range(4):
        g = Graph()
        g.vertices(i + 2)
        for j in range(i + 1):
            g.edge(j, j + 1)
        g.copy_in(matching(4 - len(g.edges)))
        b = int(i == 2)
        small.append((g, g.cover_number() + b, b))
    print(f"Four numbered row graphs, edge count four per cell: {wrappers(small)}.")
    minimum = matching(1)
    print(f"Zero-width cell and local-edge fields: {wrappers([(minimum, 2, 1)])}.")
    tested = interval_tests()
    deletions = 0
    counterexamples_to_batch = 0
    for status in product((0, 1), repeat=7):
        for delta in range(4):
            steps, first = simulated_prune(status, delta)
            deletions += steps
            if any(status) and not any(status[i] for i in first if i < len(status)):
                counterexamples_to_batch += 1
    print(f"Ordered integer interval experiments: {tested}; sharpness from delta 0 through 6.")
    print(f"Simulated cutoff pruning: {128*4} status/slack cases; {deletions} safe "
          f"one-row deletions; {counterexamples_to_batch} cases would lose every true "
          f"row under the initial batch deletion.")


if __name__ == "__main__":
    main()
