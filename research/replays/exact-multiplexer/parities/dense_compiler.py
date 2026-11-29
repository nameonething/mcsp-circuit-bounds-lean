"""Compile dense binary parity specifications into signed two-input gate lists.

Use prepare(n, rows).gate_list(rhs) for a (Circuit, output_wire) pair. Each
integer in rows is a truth-table parity mask, indexed by the binary address.
prepare fixes the shared family; changing rhs only changes the interval memory.
Run this file with Python 3.10+ for the finite all-address replay.
"""

from bisect import bisect_right
from dataclasses import dataclass
from math import ceil, log2
from random import Random

from parity_completion import (
    BinaryField, add_binary, binary_solve, bucket_boundaries, deterministic_weights,
    feature_values, field_rank, folded, pivot_hash, table_columns, xor_values,
)
from parity_gates import Circuit

try:
    from deterministic_dense_packing import compressed, shared_columns
except ModuleNotFoundError as error:
    if error.name != "deterministic_dense_packing":
        raise
    from synthesis.deterministic_dense_packing import compressed, shared_columns


def combine(words, selector):
    result = 0
    while selector:
        bit = selector & -selector
        result ^= words[bit.bit_length() - 1]
        selector ^= bit
    return result


@dataclass(frozen=True)
class Fold:
    field: BinaryField
    columns: tuple
    width: int
    weights: tuple


def select_fold(n, rows, field, width=None):
    """Separate greedy pivots and specialize the field product deterministically."""
    basis = {}
    pivots = [i for i, col in enumerate(table_columns(rows, 1 << n))
              if add_binary(basis, col)]
    if len(pivots) != len(rows):
        raise ValueError("expected linearly independent parity rows")
    if width is None:
        width, columns = pivot_hash(n, pivots)
    elif width == n:
        columns = [1 << i for i in range(n)]
    else:
        address_field = BinaryField(n)
        mask = (1 << width) - 1
        for seed in range(1, address_field.order):
            if len({address_field.mul(seed, x) & mask for x in pivots}) == len(pivots):
                columns = [address_field.mul(seed, 1 << i) & mask for i in range(n)]
                break
        else:
            raise ValueError("specified local hash width does not separate the pivots")
    hashed = xor_values(columns)
    count = 1 << width
    for repeated in (1, 2):
        if repeated >= field.order:
            continue
        weights = [repeated] * n
        matrix = folded(rows, count, hashed, weights, field)
        if field_rank(matrix, field) == len(rows):
            break
    else:
        weights = deterministic_weights(n, field, rows, count, hashed)
        matrix = folded(rows, count, hashed, weights, field)
        if field_rank(matrix, field) != len(rows):
            raise AssertionError("deterministic specialization lost rank")
    return Fold(field, tuple(columns), width, tuple(weights)), matrix


@dataclass(frozen=True)
class DensePacking:
    first: Fold
    locals: tuple
    ends: tuple
    jwidth: int
    shared: tuple
    equations: tuple

    def memory(self, rhs):
        rhs = tuple(rhs)
        if len(rhs) != len(self.equations) or any(b not in (0, 1) for b in rhs):
            raise ValueError("expected one binary syndrome bit per original row")
        word = binary_solve(self.equations, rhs)
        ell = len(self.shared)
        return [(word >> (i * ell)) & ((1 << ell) - 1) for i in range(len(self.ends))]

    def table(self, rhs):
        """Direct scalar formula, independent of the gate-list evaluation."""
        memory = self.memory(rhs)
        ys = xor_values(self.first.columns)
        weights = feature_values(self.first.weights, self.first.field)
        responses = []
        for local, beta in zip(self.locals, memory):
            rb = combine(self.shared, beta)
            local_weights = feature_values(local.weights, local.field)
            local_addresses = xor_values(local.columns)
            responses.append([((rb >> (a * local.field.bits)) & w).bit_count() & 1
                              for a, w in zip(local_addresses, local_weights)])
        table = 0
        for x, y in enumerate(ys):
            response = responses[bisect_right(self.ends, y)]
            offset = y << self.jwidth
            bit = sum(response[offset + j] for j in range(self.first.field.bits)
                      if (weights[x] >> j) & 1) & 1
            table |= bit << x
        return table

    def gate_list(self, rhs):
        """Emit the actual circuit, using one pooled lookup for seeds and beta."""
        memory = self.memory(rhs)
        circuit = Circuit(len(self.first.columns))
        xs = list(range(1, circuit.n + 1))
        ys = circuit.linear(xs, self.first.columns, self.first.width)
        global_weight = circuit.features(xs, self.first.weights, self.first.field)
        field = self.locals[0].field
        u, p, ell = len(self.locals[0].columns), self.locals[0].width, len(self.shared)
        words = []
        for beta, local in zip(memory, self.locals):
            hashes = sum(v << (i * p) for i, v in enumerate(local.columns))
            weights = sum(v << (i * field.bits) for i, v in enumerate(local.weights))
            words.append(beta | (hashes << ell) | (weights << (ell + u * p)))
        rom = circuit.lookup(circuit.bucket_index(ys, self.ends), words, ell + u * (p + field.bits))
        rb = circuit.linear(rom[:ell], self.shared, (1 << p) * field.bits)
        hashes = [rom[ell + i * p:ell + (i + 1) * p] for i in range(u)]
        start = ell + u * p
        weights = [rom[start + i * field.bits:start + (i + 1) * field.bits] for i in range(u)]
        contributions = []
        for j, present in enumerate(global_weight):
            if present == 0:
                continue
            z = [-((j >> bit) & 1) for bit in range(self.jwidth)] + ys
            local_address = [circuit.xor_many(circuit.gate("and", bit, col[h])
                                               for bit, col in zip(z, hashes)) for h in range(p)]
            terms = circuit.minterms(local_address)
            local_weight = [-1] + [0] * (field.bits - 1)
            for selector, factor in zip(z, weights):
                if selector == 0:
                    continue
                # Select factor when the address bit is one, and field one otherwise.
                selected = [~circuit.gate("and", selector, ~factor[0])]
                selected += [circuit.gate("and", selector, bit) for bit in factor[1:]]
                local_weight = circuit.multiply(local_weight, selected, field)
            slots = [circuit.or_many(circuit.gate("and", term, rb[a * field.bits + h])
                                     for a, term in enumerate(terms)) for h in range(field.bits)]
            inner = circuit.xor_many(circuit.gate("and", a, b) for a, b in zip(local_weight, slots))
            contributions.append(circuit.gate("and", present, inner))
        return circuit, circuit.xor_many(contributions)


def prepare(n, rows, *, block_rank=None, local_hash_width=None):
    """Build a deterministic linear right inverse for an explicit full-rank matrix.

    The default widths follow the dense synthesis bound. Smaller block_rank and
    local_hash_width exercise multiple intervals and collisions in finite tests.
    """
    rows = tuple(rows)
    if n < 1 or not rows or any(v < 0 or v.bit_length() > 1 << n for v in rows):
        raise ValueError("expected positive arity and nonempty in-range parity rows")
    d = len(rows)
    k = min(d, ceil(log2(d + 2) ** 4)) if block_rank is None else block_rank
    if k < 1:
        raise ValueError("block_rank must be positive")
    first, field_rows = select_fold(n, rows, BinaryField((2 * n * d).bit_length()))
    ends = tuple(bucket_boundaries(field_rows, first.field, k))
    jwidth = (first.field.bits - 1).bit_length()
    stride = 1 << jwidth
    u = first.width + jwidth
    expanded = tuple(sum(value << (y * stride) for y, value in enumerate(row)) for row in field_rows)
    all_columns = table_columns(expanded, 1 << u)
    pivots, wanted, basis = [], [], {}
    first_pivot = 0
    start = 0
    for end in ends:
        for col in all_columns[start * stride:end * stride]:
            if add_binary(basis, col):
                pivots.append(col)
        wanted.append(range(first_pivot, len(pivots)))
        first_pivot, start = len(pivots), end
    if len(pivots) != d or any(not indices for indices in wanted):
        raise AssertionError("the first fold did not provide all interval pivots")
    # transform[i] sends pivot j to delta_ij as a binary form on the original equations.
    transform = [binary_solve(pivots, [int(i == j) for j in range(d)]) for i in range(d)]
    cap = max(map(len, wanted))
    p = min(u, (4 * (cap + 1) ** 2 - 1).bit_length())
    if local_hash_width is not None:
        if not 1 <= local_hash_width <= u:
            raise ValueError("local_hash_width is outside the padded address")
        p = local_hash_width
    field = BinaryField((2 * u * (cap + 1)).bit_length())
    local_data, diagonal, all_folded = [], [], []
    start = 0
    for end, indices in zip(ends, wanted):
        earlier = (1 << (start * stride)) - 1
        interval = ((1 << (end * stride)) - 1) ^ earlier
        segment = [row & interval for row in expanded]
        current = [combine(expanded, transform[i]) for i in indices]
        if any(row & earlier for row in current):
            raise AssertionError("a transformed diagonal row reaches an earlier interval")
        local, diag_matrix = select_fold(u, [row & interval for row in current], field, p)
        matrix = folded(segment, 1 << p, xor_values(local.columns), local.weights, field)
        diagonal.append([sum(v << (a * field.bits) for a, v in enumerate(row)) for row in diag_matrix])
        all_folded.append([sum(v << (a * field.bits) for a, v in enumerate(row)) for row in matrix])
        local_data.append(local)
        start = end
    shared = shared_columns(diagonal, (1 << p) * field.bits, cap)
    packed = tuple(sum(compressed(block[i], shared) << (g * len(shared))
                       for g, block in enumerate(all_folded)) for i in range(d))
    rank = {}
    if not all(add_binary(rank, row) for row in packed):
        raise AssertionError("the final memory matrix does not have full row rank")
    return DensePacking(first, tuple(local_data), ends, jwidth, shared, packed)


def self_check():
    rng = Random(3)
    half = 16
    first_half = [(1 << i) | (rng.getrandbits(half - 8) << 8) for i in range(8)]
    repeated = [v | (v << half) for v in first_half]
    full_rank = [(1 << i) | (rng.getrandbits(15 - i) << (i + 1)) for i in range(16)]
    fixtures = [
        (1, [3], {}, range(2)),
        (4, [(1 << 2) | (1 << 4)], {}, range(2)),
        (4, [(1 << i) | (1 << (i + 4)) for i in range(4)], {"block_rank": 2}, range(16)),
        (5, repeated, {"block_rank": 3, "local_hash_width": 2}, range(256)),
        (4, full_rank, {}, [0, 1, 0x1234, 0x8001, 0xabcd, 0xffff]),
    ]
    total_gates = total_tables = total_addresses = 0
    for case, (n, rows, options, targets) in enumerate(fixtures):
        pack = prepare(n, rows, **options)
        d = len(rows)
        units = [pack.table([int(i == j) for j in range(d)]) for i in range(d)]
        if case == 1:
            assert len(set(pack.first.weights)) > 1  # exact univariate fallback
        if case == 3:
            assert len(pack.ends) >= 3 and len(set(f.columns for f in pack.locals)) >= 2
            assert len(set(f.weights for f in pack.locals)) >= 2
            assert any(len(set(f.weights)) > 1 for f in pack.locals)  # local fallback
            assert any(w > 1 for w in pack.first.weights)
            assert any(w > 1 for f in pack.locals for w in f.weights)
            local = pack.locals[0]
            assert (1 << local.width) * local.field.bits > len(pack.shared)
        for target in targets:
            rhs = [(target >> i) & 1 for i in range(d)]
            circuit, output = pack.gate_list(rhs)
            table = circuit.evaluate_table(output)
            assert table == pack.table(rhs) == combine(units, target)
            assert [((row & table).bit_count() & 1) for row in rows] == rhs
            total_gates += len(circuit.gates)
            total_tables += 1
            total_addresses += 1 << n
    print(f"{len(fixtures)} deterministic compilers, {total_tables} signed two-input gate lists, "
          f"{total_gates:,} emitted gates")
    print(f"{total_addresses:,} all-address checks against scalar tables and linear right inverses")
    print("Global and local specialization fallbacks, variable interval seeds, strict shared "
          "compression, and full table rank all exercised.")


if __name__ == "__main__":
    self_check()
