"""Test the finite-state coefficient claim against independent Boolean truth tables.

Each generated normalized binary circuit has one connected output and all
constructed gates are live.  Its truth table is computed before the circuit
is cut at fanout.  Only circuits with a positive singleton at every live
primary are eligible.  The comparison uses every subset, with an additional
ignored coordinate.  No numeric coefficient values enter the structural key.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from random import Random


def gate_value(table, first, second):
    return (table >> (2 * first + second)) & 1


def truth_table(n, gates):
    nrows = 1 << n
    mask = (1 << nrows) - 1
    wires = [sum(1 << row for row in range(nrows) if row & (1 << i))
             for i in range(n)]
    for a, b, table in gates:
        inputs = ((~wires[a] & ~wires[b]), (~wires[a] & wires[b]),
                  (wires[a] & ~wires[b]), wires[a] & wires[b])
        out = 0
        for i, part in enumerate(inputs):
            if (table >> i) & 1:
                out |= part
        wires.append(out & mask)
    return wires[-1]


def coefficients(n, table):
    values = [(table >> row) & 1 for row in range(1 << n)]
    for i in range(n):
        bit = 1 << i
        for row in range(1 << n):
            if row & bit:
                values[row] -= values[row ^ bit]
    return values


@dataclass(frozen=True)
class Tree:
    wire: int
    private: tuple
    terminals: int
    children: tuple = ()


def decompose(n, gates):
    uses = Counter(w for a, b, _ in gates for w in (a, b))
    marked = {wire for wire, count in uses.items() if count > 1}
    output = n + len(gates) - 1

    def tree(wire, root=False):
        if not root and wire in marked:
            return Tree(wire, (), 1)
        if wire < n:
            return Tree(wire, (wire,), 0)
        left, right, _ = gates[wire - n]
        a, b = tree(left), tree(right)
        return Tree(wire, a.private + b.private, a.terminals + b.terminals, (a, b))

    # Each entry is one object. A chain is a sequence of (private mask, kappa).
    objects = []
    chain_starts = Counter()
    def record(node):
        if not node.terminals:
            objects.append(((sum(1 << i for i in node.private), 1),))
            return
        if not node.children:
            return
        chain = []
        while node.children:
            left, right = node.children
            if left.terminals and right.terminals:
                break
            private_at_right = not right.terminals
            below, side = (left, right) if private_at_right else (right, left)
            table = gates[node.wire - n][2]
            # Orient the table so the chain signal is the first coordinate.
            a = gate_value(table, int(private_at_right), int(not private_at_right))
            b = gate_value(table, int(not private_at_right), int(private_at_right))
            assert b == 1
            gamma = (gate_value(table, 1, 1) - a - b) % 3
            chain.append((side.private, a, gamma))
            node = below
        if chain:
            chain.reverse()
            first_a = chain[0][1]
            chain_starts[(first_a, chain[0][2])] += 1
            types = []
            for index, (private, a, gamma) in enumerate(chain):
                if index:
                    assert a == 1 and gamma in (1, 2)
                kappa = gamma if index == 0 else first_a * gamma % 3
                types.append((sum(1 << i for i in private), kappa))
            objects.append(tuple(types))
        for child in node.children:
            record(child)

    for wire in sorted(marked | {output}):
        record(tree(wire, root=True))
    excess = len(gates) - n + 1
    assert sum(uses[v] - 1 for v in marked) == excess
    assert len(objects) <= 5 * excess + 1
    # Check that every live primary occurs in exactly one private side block.
    union = 0
    for obj in objects:
        for mask, _ in obj:
            assert not union & mask
            union |= mask
    assert union == (1 << n) - 1
    return objects, chain_starts, marked


def check(n, gates, stats):
    tab = truth_table(n, gates)
    if not all(tab & (1 << (1 << i)) for i in range(n)):
        return False
    objects, starts, marked = decompose(n, gates)
    coeffs = coefficients(n + 1, tab | (tab << (1 << n)))
    observed = defaultdict(set)
    for mask, c in enumerate(coeffs):
        key = (not mask, bool(mask & (1 << n)),
               tuple(next((kind for side, kind in obj if side & mask), 3)
                     for obj in objects))
        observed[key].add(c % 3)
    for key, residues in observed.items():
        empty = key[0]
        assert len({1 if empty else c * c % 3 for c in residues}) == 1
        if residues == {1, 2}:
            stats["opposite-sign classes"] += 1
    e = len(gates) - n + 1
    stats[f"surplus {e}"] += 1
    stats["masks"] += len(coeffs)
    stats["structural classes"] += len(observed)
    stats["reused internal signals"] += sum(i >= n for i in marked)
    stats["chains starting with a=0"] += sum(v for (a, _), v in starts.items() if a == 0)
    stats["chains starting with a=1"] += sum(v for (a, _), v in starts.items() if a == 1)
    return True


def circuit(rng, n, e):
    roots = list(range(n))
    gates = []
    plan = [False] * (n - 2) + [True] * e
    rng.shuffle(plan)
    for reuse in plan + [False]:
        a, b = rng.sample(roots, 2)
        roots.remove(a)
        if not reuse:
            roots.remove(b)
        # Positive normalized OR/XOR are common. Include all five proper
        # zero-preserving binary functions so a chain can erase its input.
        table = rng.choice([14] * 6 + [6] * 5 + [8, 2, 4])
        gates.append((a, b, table))
        roots.append(n + len(gates) - 1)
    return gates


def main():
    rng = Random(1795949000)
    stats = Counter()
    for e in range(6):
        accepted = 0
        while accepted < 220:
            n = rng.randrange(3, 9)
            accepted += check(n, circuit(rng, n, e), stats)
    assert stats["opposite-sign classes"] and stats["chains starting with a=0"]
    assert stats["reused internal signals"]
    for key in sorted(stats):
        print(f"{key}: {stats[key]}")
    print("Every structural class had a unique squared coefficient modulo three.")


if __name__ == "__main__":
    main()
