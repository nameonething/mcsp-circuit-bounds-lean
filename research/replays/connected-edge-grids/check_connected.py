"""Build connected cubic grids, compute exact covers, and verify ordinary wrappers."""

from collections import deque
from heapq import heapify, heappop, heappush
from itertools import combinations
from random import Random


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


class Graph:
    def __init__(self):
        self.n = 0
        self.edges = []

    def new(self, count=1):
        self.n += count
        return tuple(range(self.n - count, self.n))

    def add(self, u, v):
        self.edges.append(edge(u, v))

    def copy(self, other):
        offset = self.n
        self.n += other.n
        self.edges.extend((offset + u, offset + v) for u, v in other.edges)
        return offset

    def adjacency(self):
        neighbors = [set() for _ in range(self.n)]
        for u, v in self.edges:
            assert not (u == v or v in neighbors[u])
            neighbors[u].add(v)
            neighbors[v].add(u)
        return neighbors

    def check(self, ports=(), regular=True):
        neighbors = self.adjacency()
        assert all(not (neighbors[u] & neighbors[v]) for u, v in self.edges)
        seen = {0}
        todo = deque([0])
        while todo:
            u = todo.popleft()
            for v in neighbors[u] - seen:
                todo.append(v)
                seen.add(v)
        assert len(seen) == self.n
        if regular:
            assert all(len(ws) == (2 if u in ports else 3) for u, ws in enumerate(neighbors))
        else:
            assert all(len(ws) <= 3 for ws in neighbors)


def cover_number(graph, force_in=()):
    """Independent min-sum variable elimination; records peak neighborhood width."""
    n = graph.n
    adj = graph.adjacency()
    factors = {}
    incidence = [set() for _ in range(n)]
    next_id = 0

    def register(variables, values):
        nonlocal next_id
        factors[next_id] = variables, values
        for w in variables:
            incidence[w].add(next_id)
        next_id += 1

    for v in range(n):
        register((v,), (n + 1 if v in force_in else 0, 1))
    for u, v in graph.edges:
        register((u, v), (n + 1, 0, 0, 0))
    queue = [(len(ws), u) for u, ws in enumerate(adj)]
    heapify(queue)
    alive = [True] * n
    answer = peak = 0
    while queue:
        degree, v = heappop(queue)
        if not alive[v] or degree != len(adj[v]):
            continue
        peak = max(peak, degree)
        assert peak <= 15, "Replay test exceeded its finite width budget"
        rest = tuple(sorted(adj[v]))
        local = (v, *rest)
        at = {w: i for i, w in enumerate(local)}
        values = [0] * (1 << len(local))
        for fid in sorted(incidence[v]):
            variables, old = factors.pop(fid)
            positions = [at[w] for w in variables]
            for w in variables:
                incidence[w].remove(fid)
            for mask in range(len(values)):
                key = sum(((mask >> pos) & 1) << i for i, pos in enumerate(positions))
                values[mask] += old[key]
        reduced = [min(values[j], values[j + 1]) for j in range(0, len(values), 2)]
        if rest:
            register(rest, reduced)
        else:
            answer += reduced[0]
        alive[v] = False
        for w in rest:
            adj[w].remove(v)
            adj[w].update(x for x in rest if x != w)
            heappush(queue, (len(adj[w]), w))
    assert not factors
    return answer, peak


def rooted_source(formula):
    var_count = max((abs(x) for c in formula for x in c), default=0)
    sat = int(any(all(any(bool(assignment >> (abs(x) - 1) & 1) == (x > 0) for x in c)
                          for c in formula) for assignment in range(1 << var_count)))
    t = var_count + 1
    fresh = t + 1
    clauses = [(t,)]
    for original in formula:
        if len(original) == 3:
            a, b, c = original
            clauses.extend(((-t, a, fresh), (-fresh, b, c)))
            fresh += 1
        else:
            clauses.append((-t, *original))
    positions = {}
    for ci, c in enumerate(clauses):
        for j, lit in enumerate(c):
            positions.setdefault(abs(lit), []).append((ci, j, lit))
    raw = Graph()
    conflict = {}
    for records in positions.values():
        ring = raw.new(2 * len(records))
        if len(ring) == 2:
            raw.add(*ring)
        else:
            for pos, u in enumerate(ring):
                raw.add(u, ring[(pos + 1) % len(ring)])
        for j, (ci, pos, lit) in enumerate(records):
            conflict[ci, pos] = ring[2 * j + (lit < 0)]
    for ci, c in enumerate(clauses):
        clique = raw.new(len(c))
        if ci == 0:
            root, = clique
        for u, v in combinations(clique, 2):
            raw.add(u, v)
        for j, u in enumerate(clique):
            raw.add(u, conflict[ci, j])
    H = Graph()
    H.new(raw.n)
    for u, v in raw.edges:
        x, y = H.new(2)
        H.add(u, x)
        H.add(x, y)
        H.add(y, v)
    H.check(regular=False)
    assert len(H.adjacency()[root]) == 1
    a = 2 * sum(map(len, clauses)) - len(clauses) + 1 + len(raw.edges)
    assert cover_number(H)[0] == a - sat
    return H, root, a, sat


def block(s):
    graph = Graph()
    graph.new(2 * s)
    if s == 3:
        terminals = 0, 3
        graph.edges = [(u, v) for u in range(3) for v in range(3, 6) if (u, v) != terminals]
    else:
        assert s == 4
        terminals = 0, 1
        graph.edges = [(u, v) for u in range(8) for v in range(u + 1, 8)
                       if (u ^ v).bit_count() == 1 and (u, v) != terminals]
    return graph, terminals


def regularize(formula):
    H, root, a, sat = rooted_source(formula)
    left, leaf, right, other = H.new(4)
    H.add(root, left)
    H.add(left, leaf)
    H.add(root, right)
    H.add(right, other)
    a += 2
    deficits = [(u, (2 if u in (left, right) else 3) - len(ws))
                for u, ws in enumerate(H.adjacency())]
    neutral, (x, y) = block(3)
    z, = neutral.new()
    neutral.add(x, z)
    neutral.add(y, z)
    for u, deficit in deficits:
        assert deficit >= 0
        for _ in range(deficit):
            shift = H.copy(neutral)
            H.add(u, shift + z)
            a += 4
    H.check((left, right))
    assert H.n % 2 == 0
    return H, (left, right), a, sat


def pad(row, K):
    H, terminals, a, sat = row
    gap = K - H.n // 2
    assert gap >= 6
    fours = gap % 3
    threes = (gap - 4 * fours) // 3
    assert 3 * threes + 4 * fours == gap and min(threes, fours) >= 0
    for s in [3] * threes + [4] * fours:
        idx = next(i for i, (u, v) in enumerate(H.edges) if u not in terminals and v not in terminals)
        u, v = H.edges.pop(idx)
        b, (x, y) = block(s)
        idx = H.copy(b)
        H.add(u, x + idx)
        H.add(v, y + idx)
        a += s
    H.check(terminals)
    assert H.n == 2 * K and len(H.edges) == 3 * K - 1
    result = numbered(H, terminals, K), a, sat
    assert cover_number(H)[0] == a - sat == cover_number(H, terminals)[0]
    return result


def numbered(graph, terminals, K):
    left, right = terminals
    incoming = sorted(e for e in graph.edges if left in e)
    assert len(incoming) == 2
    ordered = [None] * (3 * K)
    ordered[0], ordered[K - 1] = incoming
    available = (x for x in graph.edges if x not in incoming)
    for j in range(3 * K):
        if ordered[j] is None and j != 2 * K:
            ordered[j] = next(available)
    assert next(available, None) is None
    return graph, left, right, ordered


def ladder(K):
    g = Graph()
    g.new(2 * K)
    codes = [None] * (3 * K)
    for j in range(K):
        pj = (j + 1) % K
        codes[j] = edge(j, pj)
        codes[K + j] = edge(K + j, K + pj)
        if j:
            codes[2 * K + j] = edge(j, K + j)
    g.edges = [e for e in codes if e is not None]
    g.check((0, K))
    assert cover_number(g)[0] == cover_number(g, (K,))[0] == K
    return g, 0, K, codes


def mobius_eight():
    K = 4
    g = Graph()
    g.new(8)
    for j in range(8):
        g.add(j, (j + 1) % 8)
    for j in (1, 2, 3):
        g.add(j, j + 4)
    g.check((0, 4))
    price, _ = cover_number(g)
    assert cover_number(g, (4,))[0] == price
    return numbered(g, (0, 4), K), price, 0


class Circuit:
    def __init__(self, q, ell, plus):
        self.widths = (1, 2, ell, ell, q, 1, 2, ell, ell, q)
        first = 0
        fields = []
        for width in self.widths:
            fields.append(list(range(first, first + width)))
            first += width
        self.n = first + 1  # Last input is the one common row lookup.
        self.gates = []
        u, b, i, j, p, v, d, k, l, t = fields

        def gate(op, x, y):
            self.gates.append((op, x, y))
            return self.n + len(self.gates) - 1

        def AND(*xs):
            out = xs[0]
            for x in xs[1:]:
                out = gate("AND", out, x)
            return out

        def OR(*xs):
            out = xs[0]
            for x in xs[1:]:
                out = gate("OR", out, x)
            return out

        def EQ(x, y):
            return AND(*[gate("EQ", a, b) for a, b in zip(x, y)])

        def IS(x, value):
            return AND(*[a if value >> n & 1 else ~a for n, a in enumerate(x)])

        def NEXT(x, y):
            out = [~x[0]]
            carry = x[0]
            for a in x[1:]:
                out.append(gate("XOR", a, carry))
                carry = AND(a, carry)
            return EQ(out, y)

        active = OR(~j[0], i[0] if plus else ~i[0])
        for x, y in zip(j[1:], i[1:]):
            y = y if plus else ~y
            active = OR(AND(~x, y), AND(gate("EQ", x, y), active))
        bc = [IS(b, s) for s in range(4)]
        dc = [IS(d, s) for s in range(4)]
        p0, t0 = IS(p, 0), IS(t, 0)
        pm, tm = IS(p, (1 << q) - 1), IS(t, (1 << q) - 1)
        out1, out2 = AND(bc[2], p0), AND(dc[2], t0)
        in1, in2 = AND(bc[0], OR(p0, pm)), AND(dc[0], OR(t0, tm))
        cells1, cells2 = j + i, l + k
        common_cell = EQ(cells1, cells2)
        common_rim = OR(AND(bc[0], dc[0]), AND(bc[1], dc[1]))
        pt, tp, eqp = NEXT(p, t), NEXT(t, p), EQ(p, t)
        rim = AND(common_rim, OR(pt, tp))
        rung2 = AND(OR(bc[0], bc[1]), dc[2], OR(~t0, bc[1]), OR(eqp, pt))
        rung1 = AND(OR(dc[0], dc[1]), bc[2], OR(~p0, dc[1]), OR(eqp, tp))
        dummy = OR(rim, rung2, rung1)
        local = AND(common_cell, OR(AND(active, first), AND(~active, dummy)))
        across = OR(AND(out1, in2, NEXT(cells1, cells2)), AND(out2, in1, NEXT(cells2, cells1)))
        diagonal = AND(common_cell, EQ(b, d), eqp)
        self.output = AND(~bc[3], ~dc[3],
                          OR(AND(OR(local, across), ~v[0]), AND(diagonal, OR(~u[0], v[0]))))
        assert len(self.gates) <= 300 * (q + ell + 1)

    def evaluate(self, examples):
        size = len(examples)
        full = (1 << size) - 1
        data = [bytearray((size + 7) // 8) for _ in range(self.n)]
        want = bytearray((size + 7) // 8)
        for ix, (x, y, oracle, expected) in enumerate(examples):
            which, bit = divmod(ix, 8)
            w = 0
            for value, width in zip((*x, *y), self.widths):
                for k in range(width):
                    if value >> k & 1:
                        data[w][which] |= 1 << bit
                    w += 1
            if oracle:
                data[w][which] |= 1 << bit
            if expected:
                want[which] |= 1 << bit
        wires = [int.from_bytes(row, "little") for row in data]

        def get(w):
            return wires[w] if w >= 0 else full ^ wires[~w]

        for op, a, b in self.gates:
            a, b = get(a), get(b)
            if op == "AND":
                wires.append(a & b)
            elif op == "OR":
                wires.append(a | b)
            elif op == "EQ":
                wires.append(full ^ a ^ b)
            else:
                wires.append(a ^ b)
        assert wires[self.output] == int.from_bytes(want, "little")


def grid(rows, K, plus, full_check):
    L = len(rows)
    dummy = ladder(K)
    G = Graph()
    cells = []
    labels = {}
    price = 0
    for i, (real, a, sat) in enumerate(rows):
        for j in range(L):
            active = j <= (i if plus else L - 1 - i)
            g, hL, hR, local = real if active else dummy
            off = G.copy(g)
            cells.append((off + hL, off + hR))
            price += (a - sat) if active else K
            for e, item in enumerate(local):
                if item is not None:
                    x, y = item
                    labels[e // K, i, j, e % K] = (off + x, off + y)
    for c, (_, v) in enumerate(cells):
        w = cells[(c + 1) % len(cells)][0]
        G.add(v, w)
        labels[2, c // L, c % L, 0] = edge(v, w)
    G.check()
    answer, width = cover_number(G)
    assert answer == price and len(set(labels.values())) == len(G.edges) == 3 * K * L**2
    circuit = Circuit(K.bit_length() - 1, L.bit_length() - 1, plus)
    keys = [(b, i, j, p) for b in range(4) for i in range(L) for j in range(L) for p in range(K)]
    incidence = {}
    for key, e in labels.items():
        for w in e:
            incidence.setdefault(w, []).append(key)
    assert all(len(keys_at) == 3 for keys_at in incidence.values())
    if full_check:
        pairs = [(x, y) for x in keys for y in keys]
    else:
        pairs = {(x, x) for x in keys}
        pairs.update((x, y) for keys_at in incidence.values() for x in keys_at for y in keys_at)
        rng = Random(120 + int(plus))
        pairs.update((rng.choice(keys), rng.choice(keys)) for _ in range(4000))
        pairs = sorted(pairs)
    examples = []
    for x, y in pairs:
        b, i, j, p = x
        d, k, l, t = y
        valid = b < 3 and d < 3
        A = valid and x != y and not set(labels[x]).isdisjoint(labels[y])
        D = valid and x == y
        F = False
        if b < 3 and d < 3 and i == k and (b, p) != (d, t):
            _, _, hR, local = rows[i][0]
            e = local[b * K + p] or (hR, -1)
            f = local[d * K + t] or (hR, -1)
            F = not set(e).isdisjoint(f)
        if j == l == 0:
            assert A == F
        for u, v in ((0,0), (0,1), (1,0), (1,1)):
            examples.append(((u, *x), (v, *y), F, ((D or A, D), (A, D))[u][v]))
    circuit.evaluate(examples)
    return G.n, len(G.edges), answer, width, len(examples), len(circuit.gates)


def main():
    neutral, (x, y) = block(3)
    z, = neutral.new()
    neutral.add(x, z)
    neutral.add(y, z)
    assert cover_number(neutral)[0] == cover_number(neutral, (z,))[0] == 4
    for s in (3, 4):
        g, (x, y) = block(s)
        profile = [g.n - cover_number(g, exclude)[0] for exclude in ((), (x,), (y,), (x,y))]
        assert profile == [s, s, s, s - 1]
    print("Neutralizer cover with and without the port: 4. Replacement profiles: 3,3,3,2 and 4,4,4,3.")
    small = [mobius_eight(), (ladder(4), 5, 1)]
    for plus in (True, False):
        print(f"Exhaustive sign={int(plus)} (vertices, edges, exact cover, induced width, "
              f"tagged comparisons, wrapper gates): {grid(small, 4, plus, True)}.")
    actual = [regularize(()), regularize(((),))]
    K = 1 << (max(r[0].n // 2 for r in actual) + 5).bit_length()
    rows = [pad(r, K) for r in actual]
    print(f"Guarded SAT/UNSAT cells: K={K}, adjusted baselines/satisfiability "
          f"{[(a, b) for _, a, b in rows]}.")
    for plus in (True, False):
        print(f"Actual guarded sign={int(plus)} (vertices, edges, exact cover, induced width, "
              f"tagged comparisons, wrapper gates): {grid(rows, K, plus, False)}.")
    for q in range(2, 11):
        for ell in range(1, 9):
            for positive in (True, False):
                Circuit(q, ell, positive)
    print("144 additional width/sign gate counts checked.")


if __name__ == "__main__":
    main()
