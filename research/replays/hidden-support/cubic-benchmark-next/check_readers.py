"""Finite checks for primary-reader constraints on the 14-input cubic pair."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path


H = ((22, 23), (23, 22), (23, 22), (23, 21), (23, 19), (22, 18),
     (22, 23), (23, 22), (23, 22), (23, 21), (23, 18), (22, 17),
     (21, 23), (22, 23))


def census():
    special = {i for i, bounds in enumerate(H) if set(bounds) == {22, 23}}
    capped = {i for i, bounds in enumerate(H) if max(bounds) == 23}
    signatures = [(i, j, a, b) for i, j in combinations(range(14), 2)
                  for a, b in product(range(2), repeat=2)
                  if max(H[i][1 - a], H[j][1 - b]) <= 22]
    count_special = Counter((i in special) + (j in special)
                            for i, j, a, b in signatures)
    absorbing = Counter(max(H[i][1 - a], H[j][1 - b])
                        for i, j, a, b in signatures)
    known_removed = (5, 11, 1, 1)
    assert known_removed in signatures and not special.intersection(known_removed[:2])
    assert count_special == {0: 34, 1: 63, 2: 21}
    assert absorbing == {22: 97, 21: 15, 19: 3, 18: 3}
    assert len(signatures) == 118 and len(capped) == 12
    pairs = set(combinations(sorted(capped), 2))
    exceptions = {(i, i + 6) for i in range(1, 6)} & pairs
    assert len(pairs) == 66 and exceptions == {(1, 7), (2, 8), (3, 9), (4, 10)}
    print("Pre-fold signatures", len(signatures), "absorbing-floor histogram", sorted(absorbing.items()))
    print("Special inputs", sorted(special), "endpoints per signature", sorted(count_special.items()))
    print("Among 97 final signatures: at least", absorbing[22] - 21,
          "one-consumer with fixed transmitting polarity;",
          count_special[1] + count_special[2] - 20, "with a forced secondary XOR;",
          count_special[2] - 20, "with both endpoint obligations")
    print("Two primary-pair gates excluded on at least", len(pairs) - len(exceptions),
          "of", len(pairs), "; remaining pairs", sorted(exceptions))


def primaries(n):
    return [sum(((r >> i) & 1) << r for r in range(1 << n)) for i in range(n)]


def operations(x, y):
    # Each function is normalized to zero at the all-zero address. For the
    # first four, the exceptional corner is 00, 01, 10, 11 respectively.
    return (x | y, (~x) & y, x & (~y), x & y, x ^ y)


def extensions(signals):
    for i, j in combinations(range(len(signals)), 2):
        for op, result in enumerate(operations(signals[i], signals[j])):
            if result and result not in signals:
                yield (i, j, op), result


def short_costs(n, max_size):
    costs = {0: 0, **dict.fromkeys(primaries(n), 0)}

    def visit(signals, size):
        if size == max_size:
            return
        for gate, result in extensions(signals):
            costs[result] = min(costs.get(result, size + 1), size + 1)
            visit(signals + [result], size + 1)

    visit(primaries(n), 0)
    return costs


def normalize(table, n):
    return table ^ ((1 << (1 << n)) - 1) if table & 1 else table


@cache
def cofactor(table, variable, value, n):
    result = 0
    low = (1 << variable) - 1
    for reduced in range(1 << (n - 1)):
        row = (reduced & low) | (value << variable) | ((reduced & ~low) << 1)
        result |= ((table >> row) & 1) << reduced
    return result


def depends(table, variable, n):
    return cofactor(table, variable, 0, n) != cofactor(table, variable, 1, n)


@cache
def first_pair_diagonal(table, parity):
    result = 0
    for short in range(8):
        row = (short << 1) | ((short & 1) ^ parity)
        result |= ((table >> row) & 1) << short
    return result


def transmits(op, position, fixed_value):
    return op == 4 or fixed_value == ((op >> (1 - position)) & 1)


def small_circuits():
    # A size-five circuit whose table is absent from the size-at-most-four
    # census is minimum. The four-input normal forms for the first gate are
    # AND and XOR, by primary permutations and wire complementation.
    costs3 = short_costs(3, 3)
    costs4 = short_costs(4, 4)
    counters = Counter()

    def examine(table, gates):
        if table in costs4 or any(not depends(table, i, 4) for i in range(4)):
            return
        counters["minimum five-gate lists"] += 1
        bounds = [[costs3.get(normalize(cofactor(table, i, b, 4), 3), 4)
                   for b in (0, 1)] for i in range(4)]
        readers = [[t for t, gate in enumerate(gates) if x in gate[:2]] for x in range(4)]
        for x in range(4):
            if min(bounds[x]) >= 2 and max(bounds[x]) >= 3:
                counters["critical primary instances"] += 1
                assert len(readers[x]) <= 2
                assert sum(gates[t][2] != 4 for t in readers[x]) <= 1
        consumers = [t for t, gate in enumerate(gates) if 4 in gate[:2]]
        if gates[0][2] != 3:
            for c in (0, 1):
                diagonal = normalize(first_pair_diagonal(table, c), 3)
                if costs3.get(diagonal, 4) == 4 - len(consumers) > 0:
                    counters["tight affine parity incidences"] += 1
                    assert all(transmits(gates[t][2], gates[t][:2].index(4), c)
                               for t in consumers)
            return
        if not (depends(cofactor(table, 0, 0, 4), 0, 3)
                and depends(cofactor(table, 1, 0, 4), 0, 3)):
            return
        for x in (0, 1):
            assert len(readers[x]) >= 2
            if bounds[x][0] < 2:
                continue
            counters["tight absorbing-primary instances"] += 1
            assert bounds[x][0] == 2 and len(readers[x]) == 2 and len(consumers) == 1
            b, k = gates[readers[x][1]], gates[consumers[0]]
            assert transmits(b[2], b[:2].index(x), 0)
            assert transmits(k[2], k[:2].index(4), 0)
            if bounds[x][1] >= 3:
                assert bounds[x][1] == 3 and b[2] == 4
                counters["forced secondary XOR instances"] += 1

    def visit(signals, gates):
        if len(gates) == 5:
            examine(signals[-1], gates)
            return
        for gate, result in extensions(signals):
            visit(signals + [result], gates + [gate])

    for op in (3, 4):
        inputs = primaries(4)
        first = operations(inputs[0], inputs[1])[op]
        visit(inputs + [first], [(0, 1, op)])
    print("Complete four-input five-gate control, fixing first-gate orbit", dict(counters))
    assert all(counters[k] for k in ("critical primary instances",
               "tight absorbing-primary instances", "forced secondary XOR instances",
               "tight affine parity incidences"))


def check_table(path):
    rows = "".join(path.read_text(encoding="ascii").split())
    if len(rows) != 16384 or set(rows) != {"0", "1"}:
        raise ValueError(f"{path} must contain a 16,384-row binary truth table")
    t = tuple(map(int, rows))
    for i, j in combinations(range(14), 2):
        for v in (0, 1):
            assert any(t[r] != t[r ^ (1 << i)] for r in range(16384) if (r >> j) & 1 == v)
            assert any(t[r] != t[r ^ (1 << j)] for r in range(16384) if (r >> i) & 1 == v)
        assert any(t[r] != t[r ^ (1 << i) ^ (1 << j)] for r in range(16384))
    possible = []
    for i, j in combinations([i for i, h in enumerate(H) if max(h) == 23], 2):
        a, b = H[i].index(23), H[j].index(23)
        if all(t[r] == t[r ^ (1 << i) ^ (1 << j)] for r in range(16384)
               if (r >> i) & 1 == a and (r >> j) & 1 == 1 - b):
            possible.append((i, j))
    assert set(possible) <= {(1, 7), (2, 8), (3, 9), (4, 10)}
    print(path.name, "pairs passing the necessary two-primary-gate face test", possible)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="optional original nine- or ten-cover row file")
    args = parser.parse_args()
    census()
    small_circuits()
    if args.table:
        check_table(args.table)
