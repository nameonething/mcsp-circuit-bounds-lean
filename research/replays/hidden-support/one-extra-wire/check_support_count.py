"""Check the explicit-list lower family over the two-element field."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random


def annihilators(r, q):
    """Enumerate reduced row-echelon bases with leftmost pivot in low bits."""
    from itertools import combinations
    for pivots in combinations(range(r), q):
        free = [(i, j) for i, p in enumerate(pivots)
                for j in range(p + 1, r) if j not in pivots]
        for values in product((0, 1), repeat=len(free)):
            rows = [1 << p for p in pivots]
            for b, (i, j) in zip(values, free):
                rows[i] |= b << j
            yield rows


def syndrome(rows, v):
    return sum(((row & v).bit_count() % 2) << i for i, row in enumerate(rows))


def build(r, rows):
    q = len(rows)
    groups = [[] for _ in range(1 << q)]
    for v in range(1, 1 << r):
        groups[syndrome(rows, v)].append(v - 1)
    gates = []
    n = (1 << r) - 1

    def gate(op, a, b):
        wire = n + len(gates)
        gates.append((op, a, b))
        return wire

    def fold(op, wires):
        result = wires[0]
        for w in wires[1:]:
            result = gate(op, result, w)
        return result

    def measurements(bits, depth):
        if depth == 1:
            return [bits[1]]
        half = 1 << (depth - 1)
        high = fold("xor", bits[half:])
        lower = [None] + [gate("xor", bits[j], bits[half + j]) for j in range(1, half)]
        return measurements(lower, depth - 1) + [high]

    blocks = [None] + [fold("xor", group) for group in groups[1:]]
    out = fold("or", measurements(blocks, q))
    support = sum(1 << i for group in groups[1:] for i in group)
    assert len(gates) == support.bit_count() - 1 + (1 << q) - q - 1
    return gates, out, support


def verify(r, q, rng):
    n = (1 << r) - 1
    supports = set()
    complements = 0
    samples = list(range(1 << n)) if r <= 3 else (
        [0] + [1 << i for i in range(n)] + [rng.getrandbits(n) for _ in range(32)])
    public = []
    for x in samples:
        address = 0
        for i in range(n):
            if x & (1 << i):
                address ^= i + 1
        public.append(address)
    # Simulate all samples as packed independent truth-table columns.
    inputs = [sum(((x >> i) & 1) << j for j, x in enumerate(samples)) for i in range(n)]
    for rows in annihilators(r, q):
        gates, out, support = build(r, rows)
        assert support not in supports
        supports.add(support)
        # Adjoin the unused input indexed by v=0. The low q bits span L.
        # Each coset is a public clique, and all edges have address in L-0.
        if all(syndrome(rows, v) for v in range(1, 1 << q)):
            complements += 1
            for offset in range(0, 1 << r, 1 << q):
                assert sum(syndrome(rows, offset + v) == 0 for v in range(1 << q)) == 1
            assert support.bit_count() == (1 << r) - (1 << (r - q))
        wires = inputs.copy()
        for op, a, b in gates:
            wires.append(wires[a] ^ wires[b] if op == "xor" else wires[a] | wires[b])
        expected = sum(int(bool(syndrome(rows, address))) << j for j, address in enumerate(public))
        assert wires[out] == expected
    formula = prod(Fraction((1 << r) - (1 << i), (1 << q) - (1 << i)) for i in range(q))
    assert len(supports) == formula
    assert complements == 1 << (q * (r - q))
    return len(supports), len(samples) * len(supports)


def main():
    rng = Random(28)
    total = 0
    for r in range(1, 7):
        counts = []
        for q in range(1, r + 1):
            distinct, evaluations = verify(r, q, rng)
            counts.append(distinct)
            total += evaluations
        print(f"r={r}, N={2**r-1}, distinct supports by q: {counts}")
    print(f"{total} circuit/point evaluations matched the linear encoder and hidden decoder.")
    for r in range(1, 5):
        m = 1 << r
        classified = [0] * (r + 1)
        for decoder in range(0, 1 << m, 2):
            labels = [(decoder >> a) & 1 for a in range(m)]
            periods = {v for v in range(m) if all(labels[a] == labels[a ^ v] for a in range(m))}
            if all(v in periods or labels[v] for v in range(m)):
                assert periods == {v for v in range(m) if not labels[v]}
                q = r - (len(periods).bit_length() - 1)
                classified[q] += 1
        assert classified == [sum(1 for _ in annihilators(r, q)) for q in range(r + 1)]
        print(f"r={r}, all {1 << (m-1)} zero-normalized decoders classified: {classified}")


if __name__ == "__main__":
    main()
