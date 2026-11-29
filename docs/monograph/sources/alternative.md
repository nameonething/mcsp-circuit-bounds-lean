[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `alternative/`

- [`alternative/check_quadratic_graphs.py`](#src-alternative-check-quadratic-graphs-py)
- [`alternative/check_read_once_witness.py`](#src-alternative-check-read-once-witness-py)

<a id="src-alternative-check-quadratic-graphs-py"></a>

<details>
<summary>alternative/check_quadratic_graphs.py</summary>

<!-- master-source alternative/check_quadratic_graphs.py 2bb99b7bdc4577821f4274c66c226be204dccb15af8b31b8cbecb974b23730dc -->
~~~~~~~python
"""Check the quadratic graph bound against unrestricted binary-gate enumeration."""

from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import sys


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def make_graph(n, edges):
    neighbors = [0] * n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    return tuple(neighbors)


def components(neighbors, remaining):
    while remaining:
        frontier = remaining & -remaining
        block = frontier
        while frontier:
            new = 0
            for i in bits(frontier):
                new |= neighbors[i]
            frontier = new & remaining & ~block
            block |= frontier
        yield block
        remaining ^= block


def free_component(neighbors, block, linear):
    representative = next(bits(block))
    right = neighbors[representative] & block
    left = block ^ right
    monochromatic = all(linear & side in (0, side) for side in (left, right))
    return (monochromatic
            and all(neighbors[i] & block == right for i in bits(left))
            and all(neighbors[j] & block == left for j in bits(right)))


def deletion_distance(neighbors, linear=0):
    @cache
    def distance(left):
        blocks = tuple(components(neighbors, left))
        if len(blocks) != 1:
            # Equal nonempty open neighborhoods cannot meet two components.
            return sum(distance(block) for block in blocks)
        if free_component(neighbors, left, linear):
            return 0
        classes = {}
        for vertex in bits(left):
            signature = (neighbors[vertex] & left, (linear >> vertex) & 1)
            classes[signature] = classes.get(signature, 0) | (1 << vertex)
        best = left.bit_count()
        for group in classes.values():
            # Include every subset; no maximal-class optimality lemma is needed.
            subset = group
            while subset:
                best = min(best, 1 + distance(left ^ subset))
                subset = (subset - 1) & group
        return best

    return distance((1 << len(neighbors)) - 1)


def evaluate(edges, linear, constant, row):
    return ((row & linear).bit_count() + constant + sum(
        ((row >> a) & (row >> b) & 1) for a, b in edges
    )) & 1


def enumerate_circuit_ranges(n, bound):
    """Forward over wire sets, using the full gate truth table modulo output sign."""
    full = (1 << (1 << n)) - 1
    inputs = frozenset(sum(((x >> i) & 1) << x for x in range(1 << n))
                       for i in range(n))
    frontier = {inputs}
    outputs = {0, *inputs}
    ranges = []
    for spent in range(bound + 1):
        ranges.append(outputs | {t ^ full for t in outputs})
        if spent == bound:
            break
        next_frontier = set()
        for wires in frontier:
            for a, b in combinations(wires, 2):
                # All available wires are normalized to zero on the all-zero row.
                # Any normalized gate output is a union of three disjoint atoms.
                a_only, b_only, both = a & ~b, b & ~a, a & b
                for truth in (a_only, b_only, both, a_only | b_only,
                              a_only | both, b_only | both, a_only | b_only | both):
                    if truth and truth not in wires:
                        outputs.add(truth)
                        if spent + 1 < bound:
                            next_frontier.add(wires | {truth})
        frontier = next_frontier
    return ranges


def check_gate_oracle():
    root = Path(__file__).resolve().parents[2]
    legacy = root / "round5" / "rigidity"
    if (legacy / "check_code_rigidity.py").is_file():
        sys.path.insert(0, str(legacy))
        from check_code_rigidity import gate_budget_tables
    else:
        gate_budget_tables = None

    tested = sharp = 0
    for n in range(1, 5):
        covered = enumerate_circuit_ranges(n, n)
        if gate_budget_tables is not None:
            assert covered == [gate_budget_tables(n, g) for g in range(n + 1)]
        positions = tuple(combinations(range(n), 2))
        histogram = Counter()
        for edge_mask in range(1 << len(positions)):
            edges = [positions[i] for i in bits(edge_mask)]
            graph = make_graph(n, edges)
            incident = sum(1 << i for i, neighborhood in enumerate(graph) if neighborhood)
            plain_distance = deletion_distance(graph)
            for linear in range(1 << n):
                distance = deletion_distance(graph, linear)
                assert distance >= plain_distance
                p = (incident | linear).bit_count()
                lower = max(0, p - 1 + distance)
                for constant in range(2):
                    truth = sum(evaluate(edges, linear, constant, x) << x
                                for x in range(1 << n))
                    if lower:
                        assert lower - 1 < len(covered)
                        assert truth not in covered[lower - 1], (n, edges, linear, lower)
                    exact = lower <= n and truth in covered[lower]
                    if p:
                        assert (truth in covered[p - 1]) == (distance == 0)
                    sharp += exact
                    histogram[distance] += 1
                    tested += 1
        print(f"{n} variables: {sum(histogram.values())} quadratics, "
              f"deletion distances {dict(sorted(histogram.items()))}")
    print(f"{tested} labelled quadratic truth tables and all smaller budgets checked; "
          f"{sharp} equalities witnessed at the stated bound through four gates.")
    if gate_budget_tables is not None:
        print("Every enumerated circuit range also matched the independent round-5 oracle.")


def check_families():
    for n in range(2, 11):
        assert deletion_distance(make_graph(n, combinations(range(n), 2))) == n - 2
        path = make_graph(n, ((i, i + 1) for i in range(n - 1)))
        assert deletion_distance(path) == n // 4
    for k in range(1, 25):
        edges = [(4 * j + a, 4 * j + a + 1) for j in range(k) for a in range(3)]
        assert deletion_distance(make_graph(4 * k, edges)) == k
        mux_edges = [(3 * j, 3 * j + b) for j in range(k) for b in (1, 2)]
        labels = sum(1 << (3 * j + 1) for j in range(k))
        assert deletion_distance(make_graph(3 * k, mux_edges), labels) == k
        if k <= 3:
            for row in range(1 << (4 * k)):
                out = 0
                for j in range(k):
                    a, b, c, d = ((row >> (4 * j + i)) & 1 for i in range(4))
                    out ^= (b & (a ^ c)) ^ (c & d)
                assert out == evaluate(edges, 0, 0, row)
    print("Complete graphs and paths through 10 vertices, 24 disjoint-path and mux sizes, "
          "and every input to the explicit 1-, 2-, and 3-block circuits passed.")


if __name__ == "__main__":
    check_gate_oracle()
    check_families()
~~~~~~~

</details>

<a id="src-alternative-check-read-once-witness-py"></a>

<details>
<summary>alternative/check_read_once_witness.py</summary>

<!-- master-source alternative/check_read_once_witness.py 9e7844acf632019c89f64c4565028772d7825b4d0f8e75a5b5cf1b398c35bfbe -->
~~~~~~~python
"""Produce mismatches between a read-once binary-gate formula and a quadratic."""

from itertools import combinations
from random import Random


def binary(op, a, b):
    return (op >> (2 * a + b)) & 1


def run(tree, row):
    if isinstance(tree, int):
        return (row >> tree) & 1
    op, left, right = tree
    return binary(op, run(left, row), run(right, row))


def leading(tree, fixed, ones):
    """One maximum-degree monomial and the restricted function's value at zero."""
    if isinstance(tree, int):
        bit = 1 << tree
        return (0, int(bool(ones & bit))) if fixed & bit else (bit, 0)
    op, left, right = tree
    a, a0 = leading(left, fixed, ones)
    b, b0 = leading(right, fixed, ones)
    at_zero = binary(op, a0, b0)
    if a and b and (op.bit_count() & 1):
        return a | b, at_zero
    candidates = [0]
    if a and binary(op, 0, b0) != binary(op, 1, b0):
        candidates.append(a)
    if b and binary(op, a0, 0) != binary(op, a0, 1):
        candidates.append(b)
    return max(candidates, key=int.bit_count), at_zero


def evaluate_quadratic(coefficients, row):
    return sum(row & monomial == monomial for monomial in coefficients) & 1


def low_weight_rows(n):
    yield 0
    for i in range(n):
        yield 1 << i
    for i, j in combinations(range(n), 2):
        yield (1 << i) | (1 << j)


def find_mismatch(n, tree, coefficients):
    """Return a disagreeing row, or None exactly in case of equality."""
    monomial, _ = leading(tree, 0, 0)
    if monomial.bit_count() <= 2:
        rows = low_weight_rows(n)
    else:
        fixed = ones = 0
        while monomial.bit_count() > 3:
            bit = monomial & -monomial
            fixed |= bit
            candidate, _ = leading(tree, fixed, ones)
            if candidate.bit_count() < 3:
                ones |= bit
                candidate, _ = leading(tree, fixed, ones)
            assert candidate.bit_count() >= 3
            monomial = candidate
        # All other free inputs are set to zero. Exactly eight rows are needed.
        support = [i for i in range(n) if (monomial >> i) & 1]
        rows = (ones | sum(((x >> j) & 1) << i for j, i in enumerate(support))
                for x in range(8))
    return next((row for row in rows
                 if run(tree, row) != evaluate_quadratic(coefficients, row)), None)


def full_anf(truth, n):
    coefficients = list(truth)
    for i in range(n):
        bit = 1 << i
        for row in range(1 << n):
            if row & bit:
                coefficients[row] ^= coefficients[row ^ bit]
    return {mask for mask, value in enumerate(coefficients) if value}


def random_tree(rng, n):
    nodes = list(range(n))
    while len(nodes) > 1:
        left = nodes.pop(rng.randrange(len(nodes)))
        right = nodes.pop(rng.randrange(len(nodes)))
        nodes.append((rng.randrange(16), left, right))
    return nodes[0]


def check():
    rng = Random(732_316)
    comparisons = high_degree = 0
    for n in range(1, 9):
        for _ in range(80):
            tree = random_tree(rng, n)
            truth = [run(tree, x) for x in range(1 << n)]
            coefficients = full_anf(truth, n)
            monomial, at_zero = leading(tree, 0, 0)
            assert monomial.bit_count() == max(map(int.bit_count, coefficients), default=0)
            assert not monomial or monomial in coefficients
            assert at_zero == truth[0]
            truncation = {mask for mask in coefficients if mask.bit_count() <= 2}
            high_degree += truncation != coefficients
            for target in (truncation, {m for m in low_weight_rows(n) if rng.randrange(2)}):
                mismatch = find_mismatch(n, tree, target)
                brute_exists = any(v != evaluate_quadratic(target, x)
                                   for x, v in enumerate(truth))
                assert (mismatch is not None) == brute_exists
                if mismatch is not None:
                    assert truth[mismatch] != evaluate_quadratic(target, mismatch)
                comparisons += 1

    # This target agrees on all rows except one, far above Hamming weight two.
    n = 128
    tree = 0
    required_row = 1
    for i in range(1, n):
        positive = i % 3 != 0
        tree = (8 if positive else 4, tree, i)
        required_row |= int(positive) << i
    assert find_mismatch(n, tree, set()) == required_row
    print(f"{comparisons} read-once/quadratic comparisons matched exhaustive evaluation, "
          f"including {high_degree} strict degree-two truncations.")
    print("The unique disagreeing row for the 128-variable signed conjunction was recovered.")


if __name__ == "__main__":
    check()
~~~~~~~

</details>
