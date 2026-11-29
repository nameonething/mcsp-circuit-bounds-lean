"""Finite replay of the principal-ideal and character cover algorithm."""

from cmath import exp
from collections import Counter
from itertools import combinations, product
from math import log, log2, pi
from random import Random


class Monoid:
    def __init__(self, names, operation):
        self.names = tuple(names)
        self.size = len(self.names)
        index = {v: i for i, v in enumerate(self.names)}
        self.mul = [[index[operation(a, b)] for b in self.names] for a in self.names]
        self.ideals = [frozenset(row) for row in self.mul]
        r = range(self.size)
        assert all(self.mul[0][a] == self.mul[a][0] == a for a in r)
        assert all(self.mul[a][b] == self.mul[b][a] for a, b in product(r, repeat=2))
        assert all(self.mul[self.mul[a][b]][c] == self.mul[a][self.mul[b][c]]
                   for a, b, c in product(r, repeat=3))
        self.classes = [self.group(a) for a in r]

    def group(self, a):
        """Tabulate the faithful translation group via its orbit of a."""
        cls = tuple(x for x in range(self.size) if self.ideals[x] == self.ideals[a])
        pos = {x: i for i, x in enumerate(cls)}
        lifts = {self.mul[a][g]: g for g in range(self.size) if self.mul[a][g] in pos}
        assert len(lifts) == len(cls)
        table = [[pos[self.mul[x][lifts[y]]] for y in cls] for x in cls]
        for g in range(self.size):
            if self.mul[a][g] in pos:
                assert all(pos[self.mul[x][g]] == table[pos[x]][pos[self.mul[a][g]]] for x in cls)
        members = set(range(len(cls)))
        assert all(set(row) == members for row in table)
        assert all(table[i][j] == table[j][i] for i, j in product(members, repeat=2))
        chars = characters(table, pos[a])
        return pos, table, chars

    def addresses(self, cols):
        data = [0] * (1 << len(cols))
        for s in range(1, len(data)):
            low = s & -s
            data[s] = self.mul[data[s ^ low]][cols[low.bit_length() - 1]]
        return data


def characters(table, identity):
    """Extend character exponents modulo |G| one group generator at a time."""
    size = len(table)
    labels = [{identity: 0}]
    current = {identity}
    for g in range(size):
        if g in current:
            continue
        reps = [identity]
        x = g
        while x not in current:
            reps.append(x)
            x = table[x][g]
        index = len(reps)
        next_labels = []
        for old in labels:
            for phase in range(size):
                if index * phase % size == old[x]:
                    extended = {table[y][rep]: (value + j * phase) % size
                                for y, value in old.items() for j, rep in enumerate(reps)}
                    next_labels.append(extended)
        labels = next_labels
        current = set(labels[0])
        assert len(labels) == len(current)
    out = [tuple(row[j] for j in range(size)) for row in labels]
    assert len(set(out)) == size
    assert all(row[table[i][j]] == (row[i] + row[j]) % size
               for row in out for i, j in product(range(size), repeat=2))
    return out


def cyclic_value(power, preperiod, period):
    return power if power < preperiod else preperiod + (power - preperiod) % period


def direct_product(parameters):
    names = product(*(range(k + p) for k, p in parameters))
    return Monoid(names, lambda a, b: tuple(cyclic_value(x + y, k, p)
                                           for x, y, (k, p) in zip(a, b, parameters)))


def clifford_example():
    names = [(0, x) for x in range(4)] + [(1, x) for x in range(2)]

    def op(a, b):
        lower = max(a[0], b[0])
        return lower, (a[1] + b[1]) % (2 if lower else 4)

    return Monoid(names, op)


def submasks(mask):
    s = mask
    while s:
        yield s
        s = (s - 1) & mask
    yield 0


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def detected(phase, size):
    return size <= 6 * phase <= 5 * size


def adjacency(n, edges):
    neighbors = [0] * n
    for edge in edges:
        x, y = positions(edge)
        neighbors[x] |= 1 << y
        neighbors[y] |= 1 << x
    return neighbors


def open_neighbors(vertices, neighbors):
    adjacent = 0
    for v in positions(vertices):
        adjacent |= neighbors[v]
    return adjacent


def deficiency_repair(negative, neighbors):
    """Find a maximum Hall deficiency in the bipartite double of the negative graph."""
    n = len(neighbors)
    left_mate = [-1] * n
    right_mate = [-1] * n

    def augment(left, seen):
        for right in positions(neighbors[left] & negative):
            if right in seen:
                continue
            seen.add(right)
            previous = right_mate[right]
            if previous == -1 or augment(previous, seen):
                left_mate[left] = right
                right_mate[right] = left
                return True
        return False

    for left in positions(negative):
        augment(left, set())
    exposed = sum(1 << v for v in positions(negative) if left_mate[v] == -1)
    reached = frontier = exposed
    right_reached = 0
    while frontier:
        right_frontier = open_neighbors(frontier, neighbors) & negative & ~right_reached
        right_reached |= right_frontier
        frontier = 0
        for right in positions(right_frontier):
            partner = right_mate[right]
            assert partner != -1
            frontier |= 1 << partner
        frontier &= ~reached
        reached |= frontier
    assert right_reached == open_neighbors(reached, neighbors) & negative
    deficit = reached.bit_count() - right_reached.bit_count()
    assert deficit == exposed.bit_count()
    independent = reached & ~right_reached
    assert not independent & open_neighbors(independent, neighbors)
    return ((1 << n) - 1) ^ independent, deficit


def anchored(M, cols, addrs, judge, is_clifford):
    n = len(cols)
    full = (1 << n) - 1
    f = [judge(x) for x in addrs]
    if f[0]:
        return None
    s = sum(1 << i for i in range(n) if any(f[t] != f[t ^ (1 << i)] for t in range(1 << n)))
    j_mask = full ^ s
    p_mask = sum(1 << i for i in range(n) if f[1 << i])
    edges = [edge for edge in range(1 << n) if edge.bit_count() == 2 and f[edge]]
    if not edges:
        return None
    neighbors = adjacency(n, edges)
    best_b = None
    for b in submasks(j_mask):
        a = addrs[b]
        if all(M.ideals[M.mul[a][cols[i]]] == M.ideals[a] for i in positions(j_mask ^ b)):
            if best_b is None or b.bit_count() < best_b.bit_count():
                best_b = b
    assert best_b is not None
    b = best_b
    if is_clifford:
        assert 2**b.bit_count() <= len(set(M.ideals))
    a = addrs[b]
    pos, table, chars = M.classes[a]
    size = len(pos)
    after = [M.mul[a][x] for x in cols]
    public_outside = sum(1 << i for i, x in enumerate(after) if x not in pos)
    assert not (public_outside & j_mask & ~b)
    mu = Counter(pos[addrs[b | t]] for t in submasks(j_mask ^ b))
    total = sum(mu.values())
    for p in positions(p_mask & ~public_outside):
        moved = {table[x][pos[after[p]]] for x in mu}
        assert not moved.intersection(mu)
    roots = [exp(2j * pi * k / size) for k in range(size)]
    z = [abs(sum(c * roots[row[x]] for x, c in mu.items()) / total)**2 for row in chars]
    weights = [weight / sum(z) for weight in z]
    tests = [public_outside | sum(1 << i for i, x in enumerate(after)
                                  if x in pos and detected(row[pos[x]], size)) for row in chars]
    for p in positions(p_mask):
        chance = sum(weight for weight, check in zip(weights, tests) if check >> p & 1)
        assert chance + 1e-9 >= 1 / 3
    false = sum(weight * (j_mask & check & ~b).bit_count() for weight, check in zip(weights, tests))
    assert false <= 4 * log(size) + 1e-8
    for check in tests:
        missed = p_mask & ~check
        fp = (j_mask & check).bit_count()
        repaired, _ = deficiency_repair(full ^ check, neighbors)
        assert all(repaired & edge for edge in edges)
        assert repaired.bit_count() <= s.bit_count() + fp + missed.bit_count()
    return b.bit_count(), int(size > 1), int(bool(public_outside)), int(bool(p_mask & ~public_outside))


def main():
    rng = Random(6009)
    models = [
        ("unequal Clifford groups", clifford_example(), True, True),
        ("tail-two, period-two", direct_product([(2, 2)]), False, True),
        ("cap x parity x OR", direct_product([(3, 1), (0, 2), (1, 1)]), False, False),
    ]
    for name, M, is_clifford, exhaustive in models:
        count = stable = group = nons = pos = 0
        if exhaustive:
            cases = ((cols, lab) for cols in product(range(M.size), repeat=3)
                     for lab in range(0, 1 << M.size, 2))
        else:
            cases = [(tuple(rng.randrange(M.size) for _ in range(6)), rng.randrange(1 << (M.size - 1)) << 1)
                     for _ in range(3200)]
        for cols, lab in cases:
            data = M.addresses(cols)
            res = anchored(M, cols, data, lambda x: bool(lab & (1 << x)), is_clifford)
            if res is not None:
                b, g, outside, p = res
                count += 1
                stable += bool(b)
                group += g
                nons += outside
                pos += p
        assert count and stable and group and nons and pos
        print(f"{name}: {count} fitting labelled instances; positive anchor {stable}, nontrivial group {group},"
              f" outside test {nons}, positive group-branch {pos}")
    for n in range(1, 9):
        for k, period in ((0, 5), (1, 3), (3, 2), (7, 1)):
            size = k + period
            modulus = (n + 1) * (size - 1) + 1
            for _ in range(40):
                cols = [rng.randrange(size) for _ in range(n)]
                base = rng.randrange(size)
                for mask in range(1 << n):
                    original = base
                    lifted = base
                    for i in positions(mask):
                        original = cyclic_value(original + cols[i], k, period)
                        lifted = (lifted + cols[i]) % modulus
                    assert original == cyclic_value(lifted, k, period)
    print("Cyclic lifts: 81,600 subset evaluations with offsets, modular and transient phases")
    edge_pool = [(1 << u) | (1 << v) for u, v in combinations(range(5), 2)]
    cases = 0
    for graph in range(1 << len(edge_pool)):
        edges = [edge_pool[i] for i in positions(graph)]
        neighbors = adjacency(5, edges)
        for negative in range(1 << 5):
            output, deficit = deficiency_repair(negative, neighbors)
            brute = max(a.bit_count() - (negative & open_neighbors(a, neighbors)).bit_count()
                        for a in submasks(negative))
            assert deficit == brute
            assert all(edge & output for edge in edges)
            assert 5 - output.bit_count() >= brute
            cases += 1
    leaves = 128
    star = [1 | (1 << i) for i in range(1, leaves + 1)]
    cover, deficit = deficiency_repair((1 << (leaves + 1)) - 1, adjacency(leaves + 1, star))
    assert cover == 1 and deficit == leaves - 1
    print(f"Degree-free matching repair: {cases:,} graph/prediction cases exhaust all five-vertex graphs; "
          f"the {leaves}-leaf star returns its center when every vertex was predicted negative")


if __name__ == "__main__":
    main()
