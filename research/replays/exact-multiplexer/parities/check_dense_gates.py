from random import Random

from dense_compiler import prepare


def ordinary_gate_value(circuit, root, address):
    wires = [0] + [(address >> i) & 1 for i in range(circuit.n)]

    def read(wire):
        if wire < 0:
            return 1 ^ wires[~wire]
        return wires[wire]

    for op, left, right in circuit.gates:
        a, b = read(left), read(right)
        if op == 'and':
            wires.append(a & b)
        else:
            assert op == 'xor'
            wires.append(a ^ b)
    return read(root)


def orthogonal_parities(table, rows):
    return tuple((table & mask).bit_count() % 2 for mask in rows)


rng = Random(24573)
checks = 0
for n, d, k in [(3, 8, None), (5, 9, 2), (5, 18, 3)]:
    # Designating the least d bits as an identity minor makes every matrix full rank.
    rows = [(rng.getrandbits((1 << n) - d) << d) | (1 << j) for j in range(d)]
    system = prepare(n, rows, block_rank=k)
    for _ in range(8):
        a = rng.getrandbits(d)
        b = rng.getrandbits(d)
        tables = []
        for s in [a, b, a ^ b]:
            rhs = tuple((s >> j) & 1 for j in range(d))
            gates, wire = system.gate_list(rhs)
            table = sum(ordinary_gate_value(gates, wire, addr) << addr for addr in range(1 << n))
            assert table == system.table(rhs) and orthogonal_parities(table, rows) == rhs
            tables.append(table)
            checks += 1
        assert tables[0] ^ tables[1] == tables[2]
    print(n, d, len(system.ends), 'intervals passed')
print(checks, 'generated gate lists passed scalar per-address evaluation, all syndromes, and additivity')
