"""Finite checks for the quadratic-cutoff global-evidence note."""

from functools import cache
from itertools import product
from random import Random


def variables(n):
    return [sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n)]


@cache
def two_input_values(a, b, full):
    cells = (full ^ (a | b), (full ^ a) & b, a & (full ^ b), a & b)
    values = {0}
    for cell in cells:
        values |= {old | cell for old in values}
    return values


@cache
def cheap(n, size):
    full = (1 << (1 << n)) - 1
    prim = set(variables(n)) | {0}
    prim |= {full ^ x for x in prim}
    if size == 0:
        return frozenset(prim)
    roots = set(prim)
    for a, b in product(prim, repeat=2):
        roots |= two_input_values(a, b, full)
    if size == 1:
        return frozenset(roots)
    assert size == 2
    out = set(roots)
    # Both gates can be live only if the second uses the first.
    for g in roots:
        for a in prim:
            out |= two_input_values(g, a, full)
    return frozenset(out)


def check_stabilizers():
    cases = 0
    for n, s in ((3, 1), (4, 1), (4, 2), (5, 1), (5, 2)):
        assert len(cheap(n - 1, s)) > len(cheap(n - 1, s - 1))
        easy = cheap(n, s)
        stabilizers = {d for d in easy if all((g ^ d) in easy for g in easy)}
        assert stabilizers == {0, (1 << (1 << n)) - 1}
        cases += len(easy)
    return cases


def check_universal_matrix():
    n = 3
    accepted_tables = set()
    tests = 0
    for left, right, op in product(range(8), range(8), range(16)):
        truth = 0
        for x in range(8):
            data = [(x >> j) & 1 for j in range(n)] + [0, 1, 0, 0, 0]
            u, v = data[left], data[right]
            got = (op >> (2 * u + v)) & 1
            gate_polynomial = sum(
                ((op >> (2 * a + b)) & 1) * (u if a else 1 - u) * (v if b else 1 - v)
                for a, b in product(range(2), repeat=2)
            )
            for shown_bit, trace in product(range(2), repeat=2):
                matrix = (1 - trace - gate_polynomial + 2 * trace * gate_polynomial) * (
                    trace + shown_bit - 2 * trace * shown_bit
                )
                assert matrix == int(trace == got and trace != shown_bit)
                tests += 1
            truth |= got << x
        accepted_tables.add(truth)
    assert accepted_tables == cheap(3, 1)
    assert sum(T not in accepted_tables for T in range(256)) == 218
    return tests


def check_streamed_extension():
    modulus = 101
    count = 0
    points = [(0, 1, 2), (3, 17, 65), (51, 42, 49), (99, 100, 0)]
    for truth in range(256):
        for point in points:
            stack = []
            direct = 0
            for x in range(8):
                bit = (truth >> x) & 1
                term = bit
                for j, value in enumerate(point):
                    term *= value if (x >> j) & 1 else 1 - value
                direct = (direct + term) % modulus
                level = 0
                streamed = bit
                while (x >> level) & 1:
                    old = stack.pop()
                    streamed = ((1 - point[level]) * old + point[level] * streamed) % modulus
                    level += 1
                stack.append(streamed)
            assert stack == [direct]
            count += 1
    return count


def check_lookup():
    rng = Random(27004)
    checks = 0
    for r in range(2, 7):
        for k in range(1, r):
            low_count = 1 << k
            for block_size in range(1, min(4, low_count + 1)):
                for length in range(1, 1 << r):
                    data = [rng.randrange(16) for _ in range(length)]
                    for output in range(4):
                        groups = [
                            list(range(i, min(i + block_size, low_count)))
                            for i in range(0, low_count, block_size)
                        ]
                        # A low minterm is represented by its one-hot truth table.
                        library = []
                        for group in groups:
                            gates = [0]
                            for low in group:
                                gates += [v | (1 << low) for v in gates]
                            library.append(gates)
                        lookup_truth = 0
                        for high in range((length + low_count - 1) // low_count):
                            combination = 0
                            for group, gates in zip(groups, library):
                                selector = 0
                                for i, low in enumerate(group):
                                    address = high * low_count + low
                                    if address < length:
                                        selector |= ((data[address] >> output) & 1) << i
                                combination |= gates[selector]
                            lookup_truth |= combination << (high * low_count)
                        expected = sum(((word >> output) & 1) << i for i, word in enumerate(data))
                        assert lookup_truth == expected
                        checks += 1
    return checks


def check_coupling():
    matrices = list(product(range(8), repeat=2))
    queries = 0
    paths = 0
    for payload in product(range(8), repeat=2):
        for coins in range(8):
            history = []
            for step in range(3):
                y = (coins + step + sum(history)) % 2
                z = (3 * coins + 2 * step + sum(history)) % 8
                answer = int(z == payload[y])
                history.append(answer)
            divergences = 0
            for rows in matrices:
                first_history = []
                for step in range(3):
                    y = (coins + step + sum(first_history)) % 2
                    z = (3 * coins + 2 * step + sum(first_history)) % 8
                    difference = z ^ payload[y]
                    hashed = not any((row & difference).bit_count() % 2 for row in rows)
                    first_history.append(int(hashed))
                divergences += first_history != history
                paths += 1
            assert divergences * 4 <= len(matrices) * len(history)
            queries += len(history)
    return paths, queries


if __name__ == "__main__":
    paths, queries = check_coupling()
    print(
        f"{check_stabilizers():,} candidate stabilizer translations, "
        f"{check_universal_matrix():,} Boolean trace checks, "
        f"{check_streamed_extension():,} streamed multilinear evaluations, "
        f"{check_lookup():,} padded lookup outputs, {paths:,} coupled paths "
        f"against {queries:,} hard-transcript queries"
    )
