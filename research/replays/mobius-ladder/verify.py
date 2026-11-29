"""Build the 52-gate full-binary witness and check its complete tagged truth table."""

from functools import reduce
from operator import and_, or_, xor


def circuit(low_width):
    width = low_width + 2
    inputs = 2 * width + 2
    gates = []

    def gate(op, first, second):
        gates.append((op, first, second))
        return inputs + len(gates) - 1

    def disjoin(wires):
        return reduce(lambda a, b: gate("or", a, b), wires)

    x = list(range(width))
    y = list(range(width, 2 * width))
    b, c = inputs - 2, inputs - 1
    diff = [gate("xor", a, d) for a, d in zip(x, y)]
    low_diff = disjoin(diff[:low_width])

    def successor(source):
        carry, agree = source[0], diff[0]
        for i in range(1, low_width):
            agree = gate("and", agree, gate("eq", diff[i], carry))
            carry = gate("and", carry, source[i])
        return agree, gate("and", agree, gate("eq", diff[low_width], carry))

    low_x, full_x = successor(x)
    low_y, full_y = successor(y)
    both_cycle = gate("nor", x[-1], y[-1])
    two_rim = gate("and", both_cycle, gate("or", full_x, full_y))
    rim_chord = gate("and", gate("andNot", y[-1], x[-1]), gate("orNot", low_x, low_diff))
    chord_rim = gate("and", gate("andNot", x[-1], y[-1]), gate("orNot", low_y, low_diff))
    adjacent = disjoin([two_rim, rim_chord, chord_rim])
    different = disjoin([low_diff, *diff[low_width:]])
    diagonal = gate("andNot", gate("orNot", c, b), different)
    tagged = gate("or", diagonal, gate("andNot", adjacent, c))
    valid = gate("and", gate("nand", x[-1], x[-2]), gate("nand", y[-1], y[-2]))
    output = gate("and", tagged, valid)
    return inputs, gates, output


def verify(low_width):
    half = 1 << low_width
    width = low_width + 2
    n, gates, output = circuit(low_width)
    rows = 1 << n
    mask = (1 << rows) - 1
    wires = []
    for k in range(n):
        step = 1 << k
        pattern = ((1 << step) - 1) << step
        wires.append((mask // ((1 << (2 * step)) - 1)) * pattern)
    ops = {"and": and_, "or": or_, "xor": xor, "eq": lambda a, b: ~(a ^ b),
           "andNot": lambda a, b: a & ~b, "orNot": lambda a, b: a | ~b,
           "nand": lambda a, b: ~(a & b), "nor": lambda a, b: ~(a | b)}
    for op, a, b in gates:
        wires.append(ops[op](wires[a], wires[b]) & mask)
    edges = [{i, (i + 1) % (2 * half)} for i in range(2 * half)]
    edges.extend({i, i + half} for i in range(half))
    expected = bytearray((rows + 7) // 8)
    for index in range(rows):
        e = index & ((1 << width) - 1)
        f = (index >> width) & ((1 << width) - 1)
        if max(e, f) >= len(edges):
            continue
        b, c = (index >> (n - 2)) & 1, index >> (n - 1)
        value = (e == f and (not b or c)) or (not c and e != f and bool(edges[e] & edges[f]))
        if value:
            expected[index // 8] |= 1 << (index % 8)
    actual = wires[output]
    assert actual == int.from_bytes(expected, "little")
    for bit in range(n):
        step = 1 << bit
        assert (actual ^ (actual >> step)) & (~wires[bit] & mask)
    print(f"{2*half} vertices, {len(edges)} edges, {len(gates)} gates, {n} essential bits, {rows} exact row checks")
    return len(gates)


if __name__ == "__main__":
    assert verify(4) == 52
    assert verify(5) == 60
