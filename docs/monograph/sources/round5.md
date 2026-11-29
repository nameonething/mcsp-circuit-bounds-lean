[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `round5/`

- [`round5/excess/check_one_excess.py`](#src-round5-excess-check-one-excess-py)
- [`round5/native/b2_range.py`](#src-round5-native-b2-range-py)
- [`round5/native/fixed_mask.py`](#src-round5-native-fixed-mask-py)
- [`round5/native/one_seed_bit.py`](#src-round5-native-one-seed-bit-py)
- [`round5/native/pad_mcsp.py`](#src-round5-native-pad-mcsp-py)
- [`round5/native/tagged_range.py`](#src-round5-native-tagged-range-py)
- [`round5/records/AnchorRecovery.lean`](#src-round5-records-anchorrecovery-lean)
- [`round5/rigidity/check_code_rigidity.py`](#src-round5-rigidity-check-code-rigidity-py)

<a id="src-round5-excess-check-one-excess-py"></a>

<details>
<summary>round5/excess/check_one_excess.py</summary>

<!-- master-source round5/excess/check_one_excess.py 15efd1424bb3e7d833009cb40acb14abc85edf98f5d223a2469c1d2f41f97d9f -->
~~~~~~~python
"""Decide whether a scalar full-B2 table on p essential inputs costs at most p gates."""

from __future__ import annotations

import argparse
import importlib.util
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from random import Random


def full(n: int) -> int:
    return (1 << (1 << n)) - 1


def unsigned(word: int, mask: int) -> int:
    """Choose the representative whose row-zero bit is zero."""
    return word ^ mask if word & 1 else word


@lru_cache(maxsize=16384)
def offsets(group: int) -> tuple[int, ...]:
    """Scatter compact row numbers into the indicated variable positions."""
    if not group:
        return (0,)
    high = 1 << (group.bit_length() - 1)
    lower = offsets(group ^ high)
    return lower + tuple(row | high for row in lower)


@lru_cache(maxsize=32768)
def lift(n: int, group: int, column: int) -> int:
    word = 0
    for i, row in enumerate(offsets(group)):
        if column & (1 << i):
            word |= 1 << row
    for i in range(n):
        if not group & (1 << i):
            word |= word << (1 << i)
    return word


def restrict(word: int, rows: tuple[int, ...], outside: int = 0) -> int:
    result = 0
    for i, row in enumerate(rows):
        result |= ((word >> (row | outside)) & 1) << i
    return result


@lru_cache(maxsize=65536)
def essential(n: int, word: int) -> int:
    mask = full(n)
    variables = 0
    for i in range(n):
        coordinate = lift(n, 1 << i, 2)
        if (word ^ (word >> (1 << i))) & (mask ^ coordinate):
            variables |= 1 << i
    return variables


@lru_cache(maxsize=65536)
def columns(n: int, word: int, group: int) -> tuple[int, ...]:
    """Return up to three nonconstant restriction classes, modulo complement."""
    local_mask = full(group.bit_count())
    local_rows = offsets(group)
    seen = set()
    for outside in offsets(((1 << n) - 1) ^ group):
        column = unsigned(restrict(word, local_rows, outside), local_mask)
        if column:
            seen.add(column)
            if len(seen) == 3:
                break
    return tuple(sorted(seen))


def essential_gate_outputs(a: int, b: int, mask: int) -> tuple[int, ...]:
    """Represent the ten genuine binary operations modulo output inversion."""
    return (a & b, a & (mask ^ b), (mask ^ a) & b, a | b, a ^ b)


def subgroups(group: int):
    sub = group
    while True:
        yield sub
        if sub == 0:
            return
        sub = (sub - 1) & group


@lru_cache(maxsize=65536)
def read_once(n: int, word: int) -> bool:
    """Test read-once composition by both sides of each binary variable split."""
    mask = full(n)
    if word & 1:
        return read_once(n, word ^ mask)
    all_vars = (1 << n) - 1
    used = essential(n, word)
    if used != all_vars:
        return read_once(used.bit_count(), restrict(word, offsets(used)))
    if n <= 1:
        return True
    for left in subgroups(all_vars):
        right = left ^ all_vars
        if not left or not right or left > right:
            continue
        first = columns(n, word, left)
        second = columns(n, word, right)
        if len(first) != 1 or len(second) != 1:
            continue
        a, b = first[0], second[0]
        if word in essential_gate_outputs(lift(n, left, a), lift(n, right, b), mask):
            # Both factors are signed restrictions of this table. Any read-once
            # realization stays read-once under restriction, so this first
            # valid decomposition decides the question in both directions.
            return read_once(left.bit_count(), a) and read_once(right.bit_count(), b)
    return False


@lru_cache(maxsize=32768)
def port_pairs(arity: int, observed: tuple[int, ...]) -> tuple[tuple[int, int, int], ...]:
    """Enumerate read-once two-slice tables, with one external bit as the last input."""
    if len(observed) > 2:
        return ()
    mask = full(arity)
    choices = (0, mask) + tuple(x for col in observed for x in (col, col ^ mask))
    candidates = []
    privates = (1 << arity) - 1
    for lo in choices:
        if lo & 1:
            continue  # An output inversion is absorbed at the next gate or the final output.
        for hi in choices:
            word = lo | (hi << (1 << arity))
            variables = essential(arity + 1, word)
            if (variables & privates) != privates or not read_once(arity + 1, word):
                continue
            cost = max(0, variables.bit_count() - 1)
            candidates.append((lo, hi, cost))
    return tuple(candidates)


def multiplex(port: int, lo: int, hi: int) -> int:
    return lo ^ (port & (lo ^ hi))


@lru_cache(maxsize=65536)
def minimum_through_one_excess(n: int, word: int) -> int | None:
    """Return the exact minimum when it is at most the essential arity, else None."""
    if n < 0 or word < 0:
        raise ValueError("Expected an n-input table with row r stored in bit r.")
    if word == 0:
        return 0
    if word.bit_length() > 1 << n:
        raise ValueError("Expected an n-input table with row r stored in bit r.")
    mask = full(n)
    if word & 1:
        return minimum_through_one_excess(n, word ^ mask)
    all_vars = (1 << n) - 1
    used = essential(n, word)
    if used != all_vars:
        return minimum_through_one_excess(used.bit_count(), restrict(word, offsets(used)))
    if read_once(n, word):
        return max(0, n - 1)

    # From here every input is essential and a successful circuit costs exactly n.
    @lru_cache(maxsize=None)
    def modules(group: int) -> tuple[tuple[int, int, int], ...]:
        return tuple((lift(n, group, lo), lift(n, group, hi), cost)
                     for lo, hi, cost in port_pairs(group.bit_count(), columns(n, word, group)))

    @lru_cache(maxsize=None)
    def evaluated(group: int, shared: int) -> tuple[tuple[int, int], ...]:
        return tuple((multiplex(shared, lo, hi), cost) for lo, hi, cost in modules(group))

    for source in range(1, all_vars + 1):
        source_columns = columns(n, word, source)
        if len(source_columns) != 1 or not read_once(source.bit_count(), source_columns[0]):
            continue
        shared = lift(n, source, source_columns[0])
        source_cost = source.bit_count() - 1
        remaining = all_vars ^ source
        for outer in subgroups(remaining):
            outer_modules = modules(outer)
            if not outer_modules:
                continue
            branch_vars = remaining ^ outer
            for left in subgroups(branch_vars):
                right = branch_vars ^ left
                if left > right:
                    continue
                for left_word, left_cost in evaluated(left, shared):
                    for right_word, right_cost in evaluated(right, shared):
                        # A degenerate reunion removes one branch or the shared fan-out,
                        # yielding a read-once function already tested above.
                        cost = source_cost + left_cost + right_cost + 1
                        for middle in essential_gate_outputs(left_word, right_word, mask):
                            for sign in (0, mask):
                                value = middle ^ sign
                                for lo, hi, outer_cost in outer_modules:
                                    if cost + outer_cost <= n and unsigned(
                                            multiplex(value, lo, hi), mask) == word:
                                        return n
    return None


def load_oracle():
    path = Path(__file__).resolve().parents[1] / "rigidity" / "check_code_rigidity.py"
    spec = importlib.util.spec_from_file_location("independent_gate_enumeration", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.gate_budget_tables


def four_bit_orbits():
    """Partition all four-input tables by signed input permutations and output polarity."""
    transforms = []
    for order in permutations(range(4)):
        for signs in range(16):
            transforms.append(tuple(1 << (signs ^ sum(
                ((x >> i) & 1) << order[i] for i in range(4))) for x in range(16)))
    unseen = set(range(65536))
    while unseen:
        representative = min(unseen)
        points = [i for i in range(16) if representative & (1 << i)]
        orbit = {sum(transform[i] for i in points) for transform in transforms}
        orbit.update(x ^ 65535 for x in tuple(orbit))
        unseen.difference_update(orbit)
        yield representative, orbit


def check_examples() -> None:
    oracle = load_oracle()
    for n in range(4):
        optimum = {}
        for gates in range(n + 1):
            for word in oracle(n, gates):
                optimum.setdefault(word, gates)
        for word in range(1 << (1 << n)):
            bound = essential(n, word).bit_count()
            expected = optimum.get(word)
            if expected is not None and expected > bound:
                expected = None
            assert minimum_through_one_excess(n, word) == expected, (n, word, expected)
        print(f"All {1 << (1 << n)} tables at displayed arity {n} match the exhaustive oracle.")

    optimum = {}
    for gates in range(5):
        for word in oracle(4, gates):
            optimum.setdefault(word, gates)
    rng = Random(2207)
    classes = calls = covered = accepted = 0
    for representative, orbit in four_bit_orbits():
        bound = essential(4, representative).bit_count()
        expected = optimum.get(representative)
        if expected is not None and expected > bound:
            expected = None
        # Check the oracle's optimum at every orbit point. Exercise the actual
        # decoder on its representative and several transformed truth words.
        assert all(optimum.get(x) == optimum.get(representative) for x in orbit)
        sample = {representative, representative ^ 65535,
                  *rng.sample(sorted(orbit), min(7, len(orbit)))}
        for word in sample:
            assert minimum_through_one_excess(4, word) == expected, (hex(word), expected)
        classes += 1
        calls += len(sample)
        covered += len(orbit)
        accepted += len(orbit) if expected is not None else 0
    assert classes == 222 and covered == 65536
    print(f"Four inputs: {calls:,} direct checks across all {classes} NPN classes "
          f"covering {covered:,} tables; {accepted:,} meet their essential-arity budget.")

    # Fixed extra variables in nonconsecutive positions. Also exercise constants.
    for base in range(256):
        padded = lift(7, 0b1010010, base)
        assert minimum_through_one_excess(7, padded) == minimum_through_one_excess(3, base)
    assert minimum_through_one_excess(7, 0) == minimum_through_one_excess(7, full(7)) == 0
    print("All 256 three-bit functions survived nonconsecutive padding to seven inputs.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arity", type=int, nargs="?")
    parser.add_argument("table", nargs="?", help="integer such as 0x6996, with row 0 in bit 0")
    args = parser.parse_args()
    if args.arity is None and args.table is None:
        check_examples()
    elif args.arity is None or args.table is None:
        parser.error("Supply both the input arity and the packed truth table.")
    else:
        word = int(args.table, 0)
        score = minimum_through_one_excess(args.arity, word)
        print(score if score is not None else "above essential arity")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round5-native-b2-range-py"></a>

<details>
<summary>round5/native/b2_range.py</summary>

<!-- master-source round5/native/b2_range.py c3b3380cac35a937da9ef7119c0f3723e04a78f5bf99ddc5e5b6e8d35c3bf1af -->
~~~~~~~python
"""Direct full-B2 truth-table generator. Run without arguments for regression checks."""

from __future__ import annotations

import argparse
import itertools
from dataclasses import dataclass
from functools import lru_cache
from random import Random


@dataclass(frozen=True)
class Circuit:
    gates: tuple[tuple[int, int, int], ...]  # (four operation bits, left, right)
    output: int | None  # None denotes the constant-zero output before polarity.
    negate: bool = False


def layout(n: int, slots: int) -> tuple[int, int]:
    """Return the wire-index width and the total number of payload bits."""
    if n < 1 or slots < 0:
        raise ValueError("The codec requires positive input arity and nonnegative slots.")
    width = (n + slots).bit_length()
    return width, slots * (2 * width + 4) + width + 1


def encode_payload(n: int, slots: int, circuit: Circuit) -> int:
    """Pack a circuit with at most slots gates; append unused constant-zero gates."""
    width, _ = layout(n, slots)
    if len(circuit.gates) > slots:
        raise ValueError("The circuit exceeds the gate budget.")
    code = 0
    for gate_index, (op, left, right) in enumerate(circuit.gates):
        if not (0 <= op < 16 and 0 <= left < n + gate_index and 0 <= right < n + gate_index):
            raise ValueError("A gate has an invalid operation or wire.")
        field = op | (left << 4) | (right << (4 + width))
        code |= field << (gate_index * (4 + 2 * width))
    output = circuit.output
    if output is None:
        output = n + slots
    elif not 0 <= output < n + len(circuit.gates):
        raise ValueError("The selected output wire does not exist.")
    suffix = output | (int(circuit.negate) << width)
    return code | (suffix << (slots * (4 + 2 * width)))


def decode_payload(n: int, slots: int, code: int) -> Circuit | None:
    """Decode the low-bit-first field layout. Return None for a malformed payload."""
    width, length = layout(n, slots)
    if code < 0 or code.bit_length() > length:
        return None
    index_mask = (1 << width) - 1
    gates = []
    for gate_index in range(slots):
        op = code & 15
        left = (code >> 4) & index_mask
        right = (code >> (4 + width)) & index_mask
        if left >= n + gate_index or right >= n + gate_index:
            return None
        gates.append((op, left, right))
        code >>= 4 + 2 * width
    output = code & index_mask
    if output > n + slots:
        return None
    return Circuit(tuple(gates), None if output == n + slots else output, bool(code >> width))


@lru_cache(maxsize=8)
def input_columns(n: int) -> tuple[int, ...]:
    """Each bit r is the input value on row r. Coordinate i is bit i of r."""
    rows = 1 << n
    columns = []
    for i in range(n):
        run = 1 << i
        word = ((1 << run) - 1) << run
        period = 2 * run
        while period < rows:
            word |= word << period
            period *= 2
        columns.append(word)
    return tuple(columns)


def table_bits(n: int, circuit: Circuit) -> int:
    """Evaluate a well-formed circuit, with output row r in bit r."""
    mask = (1 << (1 << n)) - 1
    if circuit.output is None:
        return mask if circuit.negate else 0
    wires = list(input_columns(n))
    for op, left, right in circuit.gates:
        a, b = wires[left], wires[right]
        value = 0
        if op & 1:
            value |= (mask ^ a) & (mask ^ b)
        if op & 2:
            value |= (mask ^ a) & b
        if op & 4:
            value |= a & (mask ^ b)
        if op & 8:
            value |= a & b
        wires.append(value)
    value = wires[circuit.output]
    return value ^ mask if circuit.negate else value


def generate(n: int, slots: int, seed: str) -> str:
    """Map a (2**n - 1)-bit seed to its full table in increasing row order."""
    if n < 2 or slots < 0 or slots > (1 << n) // (8 * n):
        raise ValueError("The generator requires n >= 2 and 0 <= slots <= 2**n // (8*n).")
    rows = 1 << n
    _, length = layout(n, slots)
    if len(seed) != rows - 1 or any(bit not in "01" for bit in seed):
        return "0" * rows
    circuit = decode_payload(n, slots, int(seed[-length:], 2))
    bits = 0 if circuit is None else table_bits(n, circuit)
    return format(bits, f"0{rows}b")[::-1]


def reference_range(n: int, slots: int) -> set[int]:
    """Enumerate reachable sets of wire functions using scalar row evaluation."""
    rows = 1 << n
    mask = (1 << rows) - 1
    inputs = frozenset(sum(((r >> i) & 1) << r for r in range(rows)) for i in range(n))
    states = {inputs}
    for _ in range(slots):
        extended = set()
        for available in states:
            for left, right, op in itertools.product(available, available, range(16)):
                val = 0
                for r in range(rows):
                    a = (left >> r) & 1
                    b = (right >> r) & 1
                    val |= ((op >> (2 * a + b)) & 1) << r
                extended.add(available | {val})
        states = extended
    answer = {0, mask}
    for available in states:
        answer.update(available)
        answer.update(mask ^ word for word in available)
    return answer


def check_ranges() -> None:
    for n, slots in ((2, 0), (3, 0), (2, 1), (3, 1), (6, 1), (2, 2), (3, 2)):
        width, length = layout(n, slots)
        attained = set()
        if slots <= 1:
            # Include every invalid input as well as every legal circuit.
            codes = range(1 << length)
        else:
            # Walk every legal two-gate program and every output. All invalid
            # payloads have the same all-zero fallback, checked separately.
            def gate_fields(i: int):
                for left, right, op in itertools.product(range(n + i), range(n + i), range(16)):
                    yield op + (left << 4) + (right << (4 + width))

            stride = 4 + 2 * width
            outputs = (w + (neg << width) for w in range(n + slots + 1) for neg in range(2))
            codes = (a + (b << stride) + (o << (2 * stride))
                     for a, b, o in itertools.product(gate_fields(0), gate_fields(1), outputs))
        count = 0
        for code in codes:
            circuit = decode_payload(n, slots, code)
            if circuit is not None:
                assert encode_payload(n, slots, circuit) == code
            attained.add(0 if circuit is None else table_bits(n, circuit))
            count += 1
        assert attained == reference_range(n, slots), (n, slots)
        print(f"n={n} G={slots}: {count:,} payloads, {len(attained)} distinct tables")


def check_public_generator() -> None:
    for n in range(2, 513):
        bound = (1 << n) // (8 * n)
        for slots in {0, bound // 2, bound}:
            width, length = layout(n, slots)
            assert (1 << (width - 1)) < n + slots + 1 <= 1 << width
            assert length <= (1 << n) - 1
    # Every public seed at arities 2 and 3, including every padding choice.
    for n in (2, 3):
        rows = 1 << n
        attained = set()
        for i in range(1 << (rows - 1)):
            seed = format(i, f"0{rows - 1}b")
            attained.add(int(generate(n, 0, seed)[::-1], 2))
        assert attained == reference_range(n, 0)

    # At the first arity allowing one gate, pass every payload through the
    # public seed interface, with high padding alternating between its extremes.
    _, length = layout(6, 1)
    one_gate_range = set()
    for payload in range(1 << length):
        fill = str(payload % 2) * (63 - length)
        low = format(payload, f"0{length}b")
        one_gate_range.add(int(generate(6, 1, fill + low)[::-1], 2))
    assert one_gate_range == reference_range(6, 1)

    n, slots = 7, 2
    rows = 1 << n
    width, length = layout(n, slots)
    surplus = rows - 1 - length
    def two_gate_value(r: int) -> int:
        return (r & 1) ^ (((r >> 2) & 1) & (1 ^ ((r >> 3) & 1)))

    gate_case = Circuit(((4, 2, 3), (6, 0, n)), n + 1)
    cases = [
        (gate_case, two_gate_value),
        (Circuit(gate_case.gates, n + 1, True), lambda r: 1 ^ two_gate_value(r)),
        (Circuit(((8, 1, 5),), n), lambda r: ((r >> 1) & (r >> 5)) & 1),
        (Circuit((), 6, True), lambda r: 1 ^ ((r >> 6) & 1)),
        (Circuit((), None), lambda _: 0),
        (Circuit((), None, True), lambda _: 1),
    ]
    for circuit, expected in cases:
        low = format(encode_payload(n, slots, circuit), f"0{length}b")
        answer = "".join(str(expected(r)) for r in range(rows))
        for fill in ("0" * surplus, "1" * surplus, ("10" * surplus)[:surplus]):
            assert generate(n, slots, fill + low) == answer

    # Invalid first or later operand, unused output index, and invalid text length.
    negate = 1 << (length - 1)
    stride = 4 + 2 * width
    for bad in (n << 4, (n + 1) << (stride + 4 + width),
                (n + slots + 1) << (2 * stride)):
        assert decode_payload(n, slots, bad | negate) is None
        assert generate(n, slots, format(bad | negate, f"0{rows - 1}b")) == "0" * rows
    for bad_text in ("0" * (rows - 2), "1" * rows, "x" + "0" * (rows - 2)):
        assert generate(n, slots, bad_text) == "0" * rows

    # Compare denser programs against a separate row-by-row evaluator.
    rng = Random(27)
    for n, slots in ((8, 4), (9, 7)):
        rows = 1 << n
        for _ in range(64):
            gates = tuple((rng.randrange(16), rng.randrange(n + i), rng.randrange(n + i))
                          for i in range(slots))
            circuit = Circuit(gates, n + slots - 1, bool(rng.randrange(2)))
            seed = format(encode_payload(n, slots, circuit), f"0{rows - 1}b")
            answer = generate(n, slots, seed)
            for row, bit in enumerate(answer):
                wires = [(row >> i) & 1 for i in range(n)]
                for op, left, right in gates:
                    wires.append((op >> (2 * wires[left] + wires[right])) & 1)
                assert int(bit) == (wires[-1] ^ int(circuit.negate))
    print("Public generator: 136 full seeds at n=2,3; all 16,384 payloads at n=6,G=1; "
          "128 multislot regressions; budget bounds through n=512; padding and errors passed.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    generate_parser = parser.add_subparsers(dest="command").add_parser("generate")
    generate_parser.add_argument("n", type=int)
    generate_parser.add_argument("slots", type=int)
    generate_parser.add_argument("seed")
    args = parser.parse_args()
    if args.command == "generate":
        print(generate(args.n, args.slots, args.seed))
    else:
        check_ranges()
        check_public_generator()
        print("All checks passed.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round5-native-fixed-mask-py"></a>

<details>
<summary>round5/native/fixed_mask.py</summary>

<!-- master-source round5/native/fixed_mask.py 7c3692df9c3ec883917b83abccd06c9285e9c39531c1fe942a60ecdbdc583adc -->
~~~~~~~python
"""A length-dependent mask for the unchanged tagged generator, with a distance gap."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
import json
from random import Random

import b2_range
import tagged_range


def poly_rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


@lru_cache(maxsize=None)
def field_modulus(h):
    for p in range((1 << h) + 1, 2 << h, 2):
        if all(poly_rem(p, d) for degree in range(1, h//2+1)
               for d in range(1 << degree, 2 << degree)):
            return p
    raise AssertionError("No irreducible polynomial found.")


def mul(a, b, h):
    value = 0
    for i in range(h):
        if (b >> i) & 1:
            value ^= a << i
    return poly_rem(value, field_modulus(h))


def encoding(data, length, h, a, b):
    result = 0
    mask = (1 << h)-1
    for i in reversed(range((length+h-1)//h)):
        result = mul(result, a, h) ^ ((data >> (i*h)) & mask)
    return (result & b).bit_count() & 1


def describe(clauses, variables):
    if not clauses or variables < 1:
        raise ValueError("Use at least one variable and one clause.")
    width = max(1, (variables-1).bit_length())
    data = 0
    pos = 0
    for c in clauses:
        if len(c) != 3 or any(type(lit) is not int or not 1 <= abs(lit) <= variables for lit in c):
            raise ValueError("Expected three signed variable indices per clause.")
        for lit in c:
            value = abs(lit) - 1 + ((lit < 0) << width)
            data |= value << pos
            pos += width + 1
    return data


class Builder:
    def __init__(self, arity, program_bits):
        self.arity = arity
        self.gates = [(0,0,0)] * program_bits
        self.zero = self.add(0,0,0)

    def add(self, op, left, right):
        self.gates.append((op,left,right))
        return self.arity + len(self.gates) - 1

    def xor(self, a, b):
        return self.add(6,a,b)

    def select(self, select, a, b):
        return self.xor(a, self.add(8,select,self.xor(a,b)))

    def lookup(self, address, values):
        values = list(values)
        for s in address:
            values = [self.select(s,values[i],values[i+1]) for i in range(0,len(values),2)]
        return values[0]

    def vector_mul(self, a, b, h):
        coeffs = [self.zero] * (2*h-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                coeffs[i+j] = self.xor(coeffs[i+j],self.add(8,x,y))
        modulus = field_modulus(h)
        for i in reversed(range(h,len(coeffs))):
            for j in range(h):
                if (modulus >> j) & 1:
                    coeffs[i-h+j] = self.xor(coeffs[i-h+j],coeffs[i])
        return coeffs[:h]


@dataclass(frozen=True)
class Template:
    arity: int
    variables: int
    clauses: int
    data_bits: int
    h: int
    gates: tuple
    guard_gate: int

    @property
    def free_bits(self):
        return self.data_bits + self.variables

    def mask(self):
        base = list(self.seed(0,0))
        w, _ = b2_range.layout(self.arity,len(self.gates))
        for i in range(self.free_bits):
            base[-1-i*(4+2*w)] = "?"
        return "".join(base)

    def seed(self, data, assignment, change_guard=False):
        if not 0 <= data < (1 << self.data_bits) or not 0 <= assignment < (1 << self.variables):
            raise ValueError("Free program values exceed the template width.")
        values = data | (assignment << self.data_bits)
        g = len(self.gates)
        circuit = b2_range.Circuit(self.gates, self.arity+g-1)
        code = b2_range.encode_payload(self.arity,g,circuit)
        w, _ = b2_range.layout(self.arity,g)
        stride = 4+2*w
        for i in range(self.free_bits):
            code |= ((values >> i) & 1) << (i*stride)
        if change_guard:
            code ^= 1 << (self.guard_gate*stride)
        return format(g,f"0{self.arity}b") + format(code,f"0{(1<<self.arity)-1}b")

    def body(self, data, accept):
        q = 1 << self.h
        period = "".join(str(int(not z and (accept if mode else encoding(data,self.data_bits,self.h,a,b))))
                         for b in range(q) for a in range(q) for mode in range(2) for z in range(2))
        return period * ((1 << self.arity)//len(period))

    def target(self, data):
        return tagged_range.pack_tag(self.arity,len(self.gates),self.body(data,True))


def build(variables, clauses, min_arity=0):
    if variables < 1 or clauses < 1:
        raise ValueError("Positive variable and clause counts are required.")
    width = max(1,(variables-1).bit_length())
    length = 3*clauses*(width+1)
    h = 2
    while (1 << h) < 2*((length+h-1)//h):
        h += 1

    def assemble(m):
        b = Builder(m,length+variables)
        data = list(range(m,m+length))
        witness = list(range(m+length,m+length+variables))
        witness.extend([witness[0]]*((1 << width)-variables))
        literals = []
        for i in range(0,length,width+1):
            variable = b.lookup(data[i:i+width],witness)
            literals.append(b.xor(variable,data[i+width]))
        passed = [b.add(14,b.add(14,x,y),z) for x,y,z in zip(literals[::3],literals[1::3],literals[2::3])]
        valid = passed[0]
        for wire in passed[1:]:
            valid = b.add(8,valid,wire)
        guard = len(b.gates)
        valid = b.add(14,valid,valid)
        point = range(2,2+h)
        mask = range(2+h,2+2*h)
        coeffs = [data[i:i+h] for i in range(0,length,h)]
        coeffs[-1] += [b.zero] * (h-len(coeffs[-1]))
        field_value = coeffs[-1]
        for value in reversed(coeffs[:-1]):
            field_value = [b.xor(x,y) for x,y in zip(b.vector_mul(field_value,point,h),value)]
        parity = b.zero
        for x,y in zip(field_value, mask):
            parity = b.xor(parity,b.add(8,x,y))
        selected = b.select(1,parity,valid)
        b.add(2,0,selected)  # (NOT z) AND selected
        return Template(m,variables,clauses,length,h,tuple(b.gates),guard)

    m = max(min_arity,2+2*h)
    trial = assemble(m)
    while (1 << m) < 8*m*len(trial.gates):
        m += 1
    return trial if m == trial.arity else assemble(m)


def reduce_cnf(clauses):
    """Return one mask and one tagged table. Renumber actual variables densely."""
    if any(len(c)>3 or any(type(x) is not int or x == 0 for x in c) for c in clauses):
        raise ValueError("Expected at most three nonzero signed variable numbers per clause.")
    if any(not c for c in clauses):
        clauses = [(1,1,1),(-1,-1,-1)]
    elif not clauses:
        clauses = [(1,1,1)]
    names = sorted({abs(x) for c in clauses for x in c})
    label = {v:i+1 for i,v in enumerate(names)}
    normalized = []
    for c in clauses:
        full = list(c) + [c[-1]]*(3-len(c))
        normalized.append(tuple(label[abs(x)]*(1 if x>0 else -1) for x in full))
    inst = build(len(names),len(normalized))
    return inst,inst.mask(),inst.target(describe(normalized,len(names)))


def test():
    rng = Random(174)
    count = 0
    for variables, clauses in ((1,1),(1,2),(2,2),(3,3)):
        inst = build(variables,clauses)
        base = list(inst.mask())
        assert base.count("?") == inst.free_bits
        candidates = [tuple(rng.choice((1,-1))*rng.randint(1,variables) for _ in range(3))
                      for _ in range(clauses)]
        data = describe(candidates,variables)
        target = inst.target(data)
        for a in range(1 << variables):
            valid = all(any(bool((a >> (abs(l)-1)) & 1) == (l>0) for l in c) for c in candidates)
            seed = inst.seed(data,a)
            assert all(s=="?" or s==t for s,t in zip(base,seed))
            assert tagged_range.generate(seed)[inst.arity:] == inst.body(data,valid)
            changed = inst.seed(data,a,True)
            assert sum(s!=t and s!="?" for s,t in zip(base,changed)) == 1
            assert tagged_range.generate(changed) == target
            count += 1
    inst = build(1,2)
    data = describe([(1,1,1),(-1,-1,-1)],1)
    # Exploit the proven period and linearity only for this exhaustive distance computation.
    q = 1 << inst.h
    weight = [sum(encoding(x,inst.data_bits,inst.h,a,b) for a,b in product(range(q),repeat=2))
              for x in range(1 << inst.data_bits)]
    distances = []
    for x in range(1 << inst.data_bits):
        outputs = []
        for w in range(2):
            literal_bits = [w ^ ((x >> i) & 1) for i in range(1,inst.data_bits,2)]
            valid = any(literal_bits[:3]) and any(literal_bits[3:])
            outputs.append(weight[x^data] + (0 if valid else q*q))
        distances += outputs
    nrows = 4*q*q
    assert min(distances)*16 >= nrows
    target_bits = int(inst.body(data,True)[::-1],2)
    for program in range(1 << inst.free_bits):
        data_choice = program & ((1 << inst.data_bits)-1)
        w = program >> inst.data_bits
        free_gates = tuple(((program >> i) & 1,0,0) for i in range(inst.free_bits))
        gates = free_gates + inst.gates[inst.free_bits:]
        circ = b2_range.Circuit(gates,inst.arity+len(gates)-1)
        actual = (b2_range.table_bits(inst.arity,circ) ^ target_bits).bit_count()
        assert actual*nrows == (1 << inst.arity)*distances[2*data_choice+w]
    for x in (0,data,(1 << inst.data_bits)-1, rng.randrange(1 << inst.data_bits)):
        for w in range(2):
            y = tagged_range.generate(inst.seed(x,w))[inst.arity:]
            actual = sum(a!=b for a,b in zip(y,inst.body(data,True)))
            assert actual*nrows == len(y)*distances[2*x+w]
    print(f"{count} native witness/guard pairs passed for four template shapes.")
    print(f"Contradiction fixture: all {len(distances)} allowed programs,"
          f" exact minimum mismatch {min(distances)}/{nrows} of the table rows.")
    for cnf in ([],[[]],[[1000003],[-3,1000003]]):
        template,pattern,destination = reduce_cnf(cnf)
        assert pattern.count("?") == template.free_bits
        assert len(pattern)+1 == len(destination)
    check_equal_cost_pair()


def check_equal_cost_pair():
    no = [(-3,1,-2),(3,2,-1),(1,-2,3),(-2,3,-1),(-1,2,-3),
          (2,3,1),(7,6,8),(6,5,4),(-3,-2,-1),(2,-3,1)]
    yes = [(7,-1,-6),(2,-8,4),(1,-2,-7),(2,5,-4),(3,2,-7),
           (-2,7,4),(4,1,5),(-1,5,4),(-4,2,-1),(4,-3,1)]
    def satisfies(formula,w):
        return all(any(bool(w >> (abs(lit)-1) & 1) == (lit>0) for lit in c) for c in formula)
    for formula in (no,yes):
        assert len({tuple(sorted(c)) for c in formula}) == 10
        assert all(len({abs(lit) for lit in c}) == 3 for c in formula)
        assert {abs(lit) for c in formula for lit in c} == set(range(1,9))
        assert sum(lit>0 for c in formula for lit in c) == 18
    assert not any(satisfies(no,w) for w in range(256))
    assert satisfies(yes,10)
    inst = build(8,10)
    assert (inst.h,inst.data_bits) == (6,120)
    left,right = (describe(f,8) for f in (no,yes))
    # On every evaluation point, the two polynomials differ only by X -> X+1.
    q = 1 << inst.h
    for a in range(q):
        for j in range(inst.h):
            assert encoding(left,120,inst.h,a^1,1<<j) == encoding(right,120,inst.h,a,1<<j)
    lhs,rhs = inst.body(left,True),inst.body(right,True)
    assert all(rhs[i] == lhs[i ^ 4] for i in range(len(lhs)))
    print(f"Strict 8-variable 3-CNF pair: opposite SAT answers, equal mask, "
          f"identical target tables after complementing address bit 2 on all {len(lhs)} rows.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formula",help="Emit the mask and tagged target for a JSON list of clauses.")
    args = parser.parse_args()
    if args.formula is None:
        test()
    else:
        template,mask,target = reduce_cnf(json.loads(args.formula))
        print(json.dumps({"mask": mask,"target": target,"address_bits": template.arity,
                          "gate_slots": len(template.gates),"free_bits": template.free_bits}))
~~~~~~~

</details>

<a id="src-round5-native-one-seed-bit-py"></a>

<details>
<summary>round5/native/one_seed_bit.py</summary>

<!-- master-source round5/native/one_seed_bit.py 3358725d9325d425a73dbddf2bfb6e923e151f87a7837bb06a7abf85432f9edf -->
~~~~~~~python
"""One-bit involutive re-encoding of U with NP-complete leading-one preimages."""

from __future__ import annotations

import argparse
from functools import lru_cache
import json
from random import Random

import fixed_mask
import b2_range
import tagged_range


@lru_cache(maxsize=16)
def shape(t):
    if t < 1:
        raise ValueError("Positive integer dimension exponent required.")
    # At most the previous arity plus one is needed for separation.
    minimum = 0 if t == 1 else shape(t-1).arity + 1
    return fixed_mask.build(1 << t,2 << t,min_arity=minimum)


@lru_cache(maxsize=32)
def pattern_for(m):
    t = 1
    while t <= m:
        template = shape(t)
        if template.arity >= m:
            return template.mask() if template.arity == m else None
        t += 1
    return None


def permute_seed(seed):
    if any(x not in "01" for x in seed):
        raise ValueError("Expected a binary word.")
    m = tagged_range.shape_arity(len(seed)+1)
    if m is None:
        return seed
    mask = pattern_for(m)
    if mask is None or any(x != "?" and x != y for x,y in zip(mask[1:],seed[1:])):
        return seed
    return ("1" if seed[0]=="0" else "0") + seed[1:]


def generate(seed):
    return tagged_range.generate(permute_seed(seed))


def canonical_formula(clauses):
    if any(len(c)>3 or any(type(x) is not int or x == 0 for x in c) for c in clauses):
        raise ValueError("Expected clauses of at most three signed, nonzero integers.")
    if any(not c for c in clauses):
        clauses = [(1,1,1),(-1,-1,-1)]
    elif not clauses:
        clauses = [(1,1,1)]
    names = sorted({abs(x) for c in clauses for x in c})
    number = {name:i+1 for i,name in enumerate(names)}
    # M variables and 2M clauses leave one unit clause per added variable.
    t = (max(2,len(names),len(clauses)-len(names))-1).bit_length()
    size = 1 << t
    normalized = []
    for c in clauses:
        full = list(c)+[c[-1]]*(3-len(c))
        normalized.append(tuple(number[abs(x)]*(1 if x>0 else -1) for x in full))
    normalized += [(-i,-i,-i) for i in range(len(names)+1,size+1)]
    normalized += [(1,-1,1)]*(2*size-len(normalized))
    return t,normalized


def reduce_cnf(clauses):
    t,cs = canonical_formula(clauses)
    template = shape(t)
    data = fixed_mask.describe(cs,template.variables)
    return template,data,template.target(data)


def flip_native_input(seed,coordinate):
    """Permute native seed descriptions to absorb negation of one primary input."""
    m=tagged_range.shape_arity(len(seed)+1)
    if m is None or not 0 <= coordinate < m:
        raise ValueError("This transform needs a native shape and a valid input coordinate.")
    g=int(seed[:m],2)
    if g > (1<<m)//(8*m):
        return seed
    _,length=b2_range.layout(m,g)
    circuit=b2_range.decode_payload(m,g,int(seed[-length:],2))
    if circuit is None:
        return seed
    gates=[]
    for op,l,r in circuit.gates:
        index_mask=2*(l==coordinate)+(r==coordinate)
        translated=sum(((op>>(u^index_mask)) & 1) << u for u in range(4))
        gates.append((translated,l,r))
    changed=b2_range.Circuit(tuple(gates),circuit.output,circuit.negate ^ (circuit.output==coordinate))
    return seed[:-length]+format(b2_range.encode_payload(m,g,changed),f"0{length}b")


def checks():
    checked = 0
    rng = Random(47)
    for t in range(1,4):
        inst = shape(t)
        pat = pattern_for(inst.arity)
        assert pat[0]=="0" and pat.count("?")==inst.free_bits
        for _ in range(5):
            native = inst.seed(rng.randrange(1<<inst.data_bits),rng.randrange(1<<inst.variables))
            altered = "1"+native[1:]
            assert permute_seed(altered)==native and permute_seed(native)==altered
            assert generate(altered)==tagged_range.generate(native)
            assert generate(native)=="0"*(len(native)+1)
            # Change a protected padding bit that is outside the native program.
            off = inst.arity
            assert pat[off] == "0"
            outside = altered[:off]+"1"+altered[off+1:]
            assert permute_seed(outside)==outside and generate(outside)=="0"*(len(outside)+1)
            checked += 3
    for length in range(13):
        for code in range(1 << length):
            seed = "" if length==0 else format(code,f"0{length}b")
            assert permute_seed(permute_seed(seed)) == seed
            assert generate(seed)==tagged_range.generate(seed)
    no = [(1,1,1),(-1,-1,-1),(2,2,2),(1,-1,2)]
    yes = [(1,1,-2),(-1,-2,-2),(2,2,-2),(2,-1,2)]
    ninst,ndata,ny = reduce_cnf(no)
    yinst,ydata,yy = reduce_cnf(yes)
    assert ninst==yinst and (ninst.arity,ninst.h)==(16,4)
    assert all(a==ny[ninst.arity+(i^4)] for i,a in enumerate(yy[ninst.arity:]))
    for c,data,target,wanted in ((no,ndata,ny,0),(yes,ydata,yy,1)):
        hits=0
        for w in range(4):
            native = ninst.seed(data,w)
            leading = "1"+native[1:]
            sat = all(any(bool((w>>(abs(x)-1))&1)==(x>0) for x in cl) for cl in c)
            assert (generate(leading)==target)==sat
            hits += int(sat)
            bypass=ninst.seed(data,w,True)
            assert bypass[0]=="0" and generate(bypass)==target
            partner=flip_native_input(bypass,2)
            assert flip_native_input(partner,2)==bypass
            assert tagged_range.generate(partner)==(yy if c==no else ny)
        assert hits == wanted
    for m,g in ((6,1),(8,3)):
        _,length=b2_range.layout(m,g)
        for i in range(30):
            if i%3==0:
                code=rng.randrange(1<<length)
            else:
                gates=tuple((rng.randrange(16),rng.randrange(m+j),rng.randrange(m+j)) for j in range(g))
                changed=b2_range.Circuit(gates,rng.choice([None,*range(m+g)]),bool(rng.randrange(2)))
                code=b2_range.encode_payload(m,g,changed)
            native=format(g,f"0{m}b")+"1"*((1<<m)-1-length)+format(code,f"0{length}b")
            j=rng.randrange(m)
            partner=flip_native_input(native,j)
            lhs,rhs=(tagged_range.generate(x)[m:] for x in (native,partner))
            assert flip_native_input(partner,j)==native and all(rhs[i]==lhs[i^(1<<j)] for i in range(1<<m))
    def count(formula,n):
        return sum(all(any(bool((w>>(abs(l)-1))&1)==(l>0) for l in c) for c in formula)
                   for w in range(1<<n))
    padding_cases = [[],[[]],[(1,-1,2)],[(1,)],[(1,),(2,),(3,)]]
    for _ in range(24):
        padding_cases.append([tuple(rng.randint(1,5)*rng.choice((-1,1)) for _ in range(3))
                              for _ in range(rng.randint(1,9))])
    for c in padding_cases:
        names=sorted({abs(l) for cl in c for l in cl})
        compact=[tuple((names.index(abs(l))+1)*(1 if l>0 else -1) for l in cl) for cl in c]
        t,normalized=canonical_formula(c)
        assert count(compact,len(names)) == count(normalized,1<<t)
    print("Verified the seed involution on all 8,191 words of length <=12 and "
          f"{checked} active/idle samples at three designated lengths.")
    print("Canonical two-variable/four-clause targets of equal ordinary cost have 1 and 0 "
          "leading-one preimages. Both have leading-zero preimages. "
          f"Assignment counts survived {len(padding_cases)} padding tests.")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="command")
    sub.add_parser("generate").add_argument("seed")
    sub.add_parser("reduce").add_argument("formula",help="JSON list of clauses")
    args=p.parse_args()
    if args.command=="generate":
        print(generate(args.seed))
    elif args.command=="reduce":
        inst,_,target=reduce_cnf(json.loads(args.formula))
        print(json.dumps({"target": target,"address_bits": inst.arity}))
    else:
        checks()
~~~~~~~

</details>

<a id="src-round5-native-pad-mcsp-py"></a>

<details>
<summary>round5/native/pad_mcsp.py</summary>

<!-- master-source round5/native/pad_mcsp.py 8d2b7a9aa1db7e874b192f40309c3e118f374d3296b1def30e48bc355bbc5bff -->
~~~~~~~python
"""Reduce full-table MCSP to direct-generator range membership and back."""

from __future__ import annotations

import argparse


# AND has size one on two inputs and cannot be computed with zero gates.
NO_INSTANCE = "10 0 0001"


def parse_record(record: str) -> tuple[int, str, str] | None:
    """Validate 'binary-arity binary-cutoff rows' without trusting either integer."""
    fields = record.split(" ", 2)
    if len(fields) != 3:
        return None
    arity, cutoff, table = fields
    if not all(field and all(bit in "01" for bit in field) for field in fields):
        return None
    rows = len(table)
    if rows & (rows - 1):
        return None
    n = rows.bit_length() - 1
    if (arity.lstrip("0") or "0") != format(n, "b"):
        return None
    return n, cutoff.lstrip("0") or "0", table


def at_most(bits: str, limit: int) -> bool:
    """Compare a validated, normalized binary string with a small integer."""
    cap = format(limit, "b")
    return (len(bits), bits) <= (len(cap), cap)


def gate_cap(n: int) -> int:
    """Universal size caps proved in PaddedRange.md and LinearPadding.md."""
    rows = 1 << n
    if n <= 1:
        return 0
    if n <= 14:
        high_rows = rows // 4
        synthesis = 3 * (high_rows - 1) + min(high_rows, 16)
    elif n <= 63:
        low_rows = 8 if n <= 32 else 16
        high_rows = rows // low_rows
        synthesis = 3 * (high_rows - 1) + 3 * (low_rows - 1) * (1 << low_rows)
    else:
        synthesis = 2 * rows // (n + 4)
    cap = min(3 * (rows - 1), synthesis)
    if n >= 16:
        cap = min(cap, (18 * rows) // n)
    return cap


def padded_arity(n: int, gates: int) -> int:
    m = max(n, 2)
    while 8 * m * gates > 1 << m:
        m += 1
    return m


def forward(record: str) -> str:
    """Map an arbitrary source record to one valid direct-range instance."""
    parsed = parse_record(record)
    if parsed is None:
        return NO_INSTANCE
    n, cutoff, table = parsed
    cap = gate_cap(n)
    gates = int(cutoff, 2) if at_most(cutoff, cap) else cap
    m = padded_arity(n, gates)
    return f"{m:b} {gates:b} " + table * (1 << (m - n))


def reverse(record: str) -> str:
    """Keep valid generator parameters and route all invalid records to NO."""
    parsed = parse_record(record)
    if parsed is None:
        return NO_INSTANCE
    m, cutoff, table = parsed
    if m < 2 or not at_most(cutoff, len(table) // (8 * m)):
        return NO_INSTANCE
    return record


def check_reductions() -> None:
    from functools import lru_cache
    from b2_range import reference_range

    @lru_cache(maxsize=None)
    def exact_range(n: int, g: int) -> set[int]:
        return {0, 1} if n == 0 else reference_range(n, g)

    comparisons = 0
    for n in range(4):
        rows = 1 << n
        for s in (0, 1, 2):
            source_range = exact_range(n, s)
            for word in range(1 << rows):
                table = format(word, f"0{rows}b")[::-1]
                encoded = f"{n:b} {s:b} {table}"
                mapped = forward(encoded)
                assert reverse(mapped) == mapped
                m_text, g_text, target = mapped.split(" ")
                m, g = int(m_text, 2), int(g_text, 2)
                assert 8 * m * g <= len(target) == 1 << m
                assert m == max(n, 2) or 8 * (m - 1) * g > 1 << (m - 1)
                assert (word in source_range) == (int(target[::-1], 2) in exact_range(m, g))
                comparisons += 1
    # An instance already meeting the range budget can remain byte-for-byte fixed.
    for word in ("01" * 32, "01101001" * 8):
        instance = "110 1 " + word
        assert forward(instance) == reverse(instance) == instance
        expected = word == "01" * 32
        assert (int(word[::-1], 2) in exact_range(6, 1)) == expected
    print(f"{comparisons} exhaustive membership comparisons for n=0..3 and s=0..2 passed.")


def check_wire_maps() -> None:
    from random import Random
    from b2_range import Circuit, table_bits

    def rewire(circuit: Circuit, old: int, new: int) -> Circuit:
        def wire(i: int) -> int:
            if i >= old:
                return new + i - old
            return i if i < new else 0

        gates = tuple((op, wire(left), wire(right)) for op, left, right in circuit.gates)
        out = None if circuit.output is None else wire(circuit.output)
        return Circuit(gates, out, circuit.negate)

    rng = Random(812)
    for trial in range(256):
        n = rng.randrange(1, 5)
        m = rng.randrange(n + 1, n + 5)
        for old in (n, m):
            g = rng.randrange(6)
            gates = tuple((rng.randrange(16), rng.randrange(old + i), rng.randrange(old + i))
                          for i in range(g))
            index = rng.randrange(old + g + 1)
            c = Circuit(gates, None if index == old + g else index, bool(trial % 2))
            if old == n:
                lifted = rewire(c, n, m)
                assert rewire(lifted, m, n) == c
                source, target = table_bits(n, c), table_bits(m, lifted)
                for r in range(1 << m):
                    assert ((target >> r) & 1) == ((source >> (r % (1 << n))) & 1)
            else:
                projected = rewire(c, m, n)
                target, source = table_bits(m, c), table_bits(n, projected)
                for x in range(1 << n):
                    dummy = ((1 << m) - (1 << n)) if x & 1 else 0
                    assert ((source >> x) & 1) == ((target >> (x | dummy)) & 1)
    print("256 circuit lifts and 256 arbitrary-circuit projections passed row by row.")


def check_boundaries() -> None:
    for n in range(513):
        cap = gate_cap(n)
        m = padded_arity(n, cap)
        assert m <= n + (4 if n >= 64 else 7) and 8 * m * cap <= 1 << m
        assert m == max(n, 2) or 8 * (m - 1) * cap > 1 << (m - 1)
    huge = "1" * 100_000
    for bit in "01":
        assert forward("0 " + huge + " " + bit) == "10 0 " + bit * 4
    assert reverse("00010 0000 0001") == "00010 0000 0001"
    for bad in ("", "1 0", "1 0 1", "1 -1 01", "1 0 0x", "1 0 010",
                "1  0 01", huge + " 0 0", "1 " + huge + "x 01"):
        assert forward(bad) == reverse(bad) == NO_INSTANCE
    for bad_range in ("1 0 01", "10 1 0001", "10 " + huge + " 0000"):
        assert reverse(bad_range) == NO_INSTANCE
    # First arity using the stronger cap, including a gigantic legal binary cutoff.
    n = 16
    table = "0110" * (1 << (n - 2))
    mapped = forward("10000 " + huge + " " + table)
    m_text, g_text, output = mapped.split(" ")
    m, g = int(m_text, 2), int(g_text, 2)
    assert g == 3 * ((1 << 13) - 1) + 3 * 7 * (1 << 8) == gate_cap(n) == 29949
    assert len(output) == 1 << m <= 128 * len(table)
    assert output == table * (1 << (m - n))
    assert reverse(mapped) == mapped
    print(f"Budget bound through n=512; malformed records and a 100,000-bit cutoff passed "
          f"(n=16 maps to m={m}, G={g:,}).")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action")
    for name in ("forward", "reverse"):
        command = actions.add_parser(name)
        command.add_argument("arity", help="binary input arity")
        command.add_argument("cutoff", help="binary gate cutoff")
        command.add_argument("table", help="truth bits in increasing row order")
    args = parser.parse_args()
    if args.action:
        transform = forward if args.action == "forward" else reverse
        print(transform(" ".join((args.arity, args.cutoff, args.table))))
    else:
        check_reductions()
        check_wire_maps()
        check_boundaries()
        print("All padding checks passed.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round5-native-tagged-range-py"></a>

<details>
<summary>round5/native/tagged_range.py</summary>

<!-- master-source round5/native/tagged_range.py cecf21fdf3bcb57ad3d7150d23293a9396536cea87d2c68ee35a44d3b0bb0152 -->
~~~~~~~python
"""A single one-bit-stretch generator whose image is Karp-equivalent to full-basis MCSP."""

from __future__ import annotations

import argparse
from itertools import product

import b2_range
import pad_mcsp


YES = (2, 0, "0000")
NO = (2, 0, "0001")  # Two-input AND requires one gate.


def shape_arity(output_length: int) -> int | None:
    """Recognize L = 2**m + m, m >= 2, in time polynomial in the bit length of L."""
    if output_length <= 0:
        return None
    m = output_length.bit_length() - 1
    return m if m >= 2 and (1 << m) + m == output_length else None


def generate(seed: str) -> str:
    """Total on binary words, including the empty word; length strictly increases by one."""
    if any(c not in "01" for c in seed):
        raise ValueError("The generator's alphabet is binary.")
    out_length = len(seed) + 1
    m = shape_arity(out_length)
    if m is None:
        return "0" * out_length
    tag = seed[:m]
    budget = int(tag, 2)
    if budget > (1 << m) // (8*m):
        return "0" * out_length
    return tag + b2_range.generate(m, budget, seed[m:])


def pack_tag(m: int, budget: int, table: str) -> str:
    """Serialize a valid canonical query; bit zero of table is the value at row zero."""
    if (m < 2 or len(table) == 0 or len(table).bit_length() - 1 != m or
            len(table) & (len(table) - 1) or any(c not in "01" for c in table)):
        raise ValueError("Invalid arity or truth table.")
    if not 0 <= budget <= len(table) // (8*m):
        raise ValueError("This tagged format requires the short-seed gate budget.")
    return format(budget, f"0{m}b") + table


def mcsp_record_to_tagged(record: str) -> str:
    """Karp reduction on complete encoded inputs, including pad_mcsp's malformed cases."""
    padded = pad_mcsp.parse_record(pad_mcsp.forward(record))
    if padded is None:
        raise RuntimeError("The padding transform returned a malformed MCSP record.")
    m, budget_bits, table = padded
    return pack_tag(m, int(budget_bits, 2), table)


def mcsp_to_tagged(n: int, budget: int, table: str) -> str:
    """Typed convenience entry point; use the record interface for arbitrary numeric text."""
    return mcsp_record_to_tagged(f"{n:b} {budget:b} {table}")


def tagged_to_mcsp(word: str) -> tuple[int, int, str]:
    """Reverse Karp reduction, expressed as an ordinary arity, gate budget and truth table."""
    if not word or any(c not in "01" for c in word):
        return NO
    m = shape_arity(len(word))
    if m is None:
        return YES if "1" not in word else NO
    budget = int(word[:m], 2)
    if budget > (1 << m) // (8*m):
        return NO
    return m, budget, word[m:]


def tagged_to_record(word: str) -> str:
    n, budget, table = tagged_to_mcsp(word)
    return f"{n:b} {budget:b} {table}"


def binary_words(n: int):
    for row in product("01", repeat=n):
        yield "".join(row)


def exhaustive_small() -> None:
    known = {(n, 0): b2_range.reference_range(n, 0) for n in (2, 3)}
    seeds_tested = words_tested = 0
    for length in range(12):
        attained = set()
        if length > 0:
            for seed in binary_words(length - 1):
                value = generate(seed)
                assert len(value) == length
                attained.add(value)
                seeds_tested += 1
        for word in binary_words(length):
            instance = tagged_to_mcsp(word)
            n, budget, table = instance
            expected = int(table[::-1], 2) in known[n, budget]
            assert (word in attained) == expected, (length, word, instance)
            if length in (6, 11):
                m = 2 if length == 6 else 3
                tag = int(word[:m], 2)
                if tag:
                    assert instance == NO
                else:
                    assert instance == (m, 0, word[m:])
            elif length:
                assert instance == (YES if word == "0"*length else NO)
            else:
                assert instance == NO
            words_tested += 1
    print(f"Exhausted all {seeds_tested:,} seeds and all {words_tested:,} "
          "candidate outputs through output length 11.")


def nonzero_tags() -> None:
    m = 6
    rows = 1 << m
    tag = format(1, f"0{m}b")
    _, payload_bits = b2_range.layout(m, 1)
    attained = set()
    for code in range(1 << payload_bits):
        fill = str(code & 1) * (rows - 1 - payload_bits)
        seed = tag + fill + format(code, f"0{payload_bits}b")
        out = generate(seed)
        assert out[:m] == tag
        assert tagged_to_mcsp(out) == (m, 1, out[m:])
        attained.add(int(out[m:][::-1], 2))
    assert attained == b2_range.reference_range(m, 1)
    # A malformed native gate gets an all-zero table with the valid tag retained.
    bad_payload = m << 4
    assert generate(tag + format(bad_payload, f"0{rows-1}b")) == tag + "0"*rows
    invalid = format(2, "06b") + "1"*(rows-1)
    assert generate(invalid) == "0"*(m+rows)
    assert tagged_to_mcsp(format(2, "06b") + "0"*rows) == NO
    m, budget = 7, 2
    circ = b2_range.Circuit(((8, 1, 2), (6, 0, 7)), 8)
    seed = format(budget, "07b") + format(b2_range.encode_payload(m, budget, circ), "0127b")
    table = "".join(str((r & 1) ^ ((r >> 1) & (r >> 2) & 1)) for r in range(128))
    assert generate(seed) == pack_tag(m, budget, table)
    print(f"All {1 << payload_bits:,} one-gate payloads retain tag 1, with "
          f"{len(attained)} different tables; invalid tags and a two-gate tag passed.")


def reductions() -> None:
    for n in range(4):
        rows = 1 << n
        for table in binary_words(rows):
            for budget in (0, 1, 2, 10**10):
                tagged = mcsp_to_tagged(n, budget, table)
                m, g, padded_table = tagged_to_mcsp(tagged)
                assert g == min(budget, pad_mcsp.gate_cap(n))
                assert padded_table == table * (1 << (m-n))
                source = f"{n:b} {budget:b} {table}"
                assert tagged_to_record(tagged) == pad_mcsp.forward(source)
    for malformed in ("", "x", "10 0 000", "1 -1 00", "0 0 0 0"):
        assert tagged_to_mcsp(mcsp_record_to_tagged(malformed)) == NO
    # End-to-end witness after dummy padding, including the location of the output wire.
    tagged = mcsp_to_tagged(2, 1, "0001")
    m, g, _ = tagged_to_mcsp(tagged)
    assert (m, g) == (6, 1)
    lifted_and = b2_range.Circuit(((8, 0, 1),), m)
    code = b2_range.encode_payload(m, g, lifted_and)
    assert generate(format(g, f"0{m}b") + format(code, f"0{(1<<m)-1}b")) == tagged
    assert tagged_to_mcsp(mcsp_to_tagged(2, 0, "0001")) == NO
    assert tagged_to_mcsp("1x1") == NO
    print("Both reduction interfaces agree with the independent padding module on "
          "all tables at n=0,1,2,3 and multiple thresholds.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="command")
    subs.add_parser("generate").add_argument("seed")
    subs.add_parser("forward").add_argument("record")
    subs.add_parser("reverse").add_argument("word")
    args = parser.parse_args()
    if args.command == "generate":
        print(generate(args.seed))
    elif args.command == "forward":
        print(mcsp_record_to_tagged(args.record))
    elif args.command == "reverse":
        print(tagged_to_record(args.word))
    else:
        exhaustive_small()
        nonzero_tags()
        reductions()


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round5-records-anchorrecovery-lean"></a>

<details>
<summary>round5/records/AnchorRecovery.lean</summary>

<!-- master-source round5/records/AnchorRecovery.lean 71918eb4a0f45f8ab186147e91ed730e5cc73a9bfcefc95bf9ec2ac95b5ade4f -->
~~~~~~~lean
import Std

/-!
# Exact recovery from XOR-consistency proofs on a one-cover star

Every edge consists of all the anchors and one leaf. A header assigns
amplifier coordinates and a ciphertext to each vertex. Only the vertices
on its designated edge are read. A query is built from one baseline bit
per vertex, the requested input, and the proposed bit. Its construction
never reads the requested raw key bit.

The final theorem assumes an exact proof verifier for the OR of an
auxiliary assertion and consistency. It proves the equivalence with a
bounded proof-existence test at one false auxiliary assertion. It does
not formalize computation time, cryptographic security, or the MCSP reduction.
-/

namespace RecordAnchor

abbrev Vertex (a l : Nat) := Sum (Fin (a + 1)) (Fin (l + 1))

def OnEdge {a l : Nat} (leaf : Fin (l + 1)) : Vertex a l → Prop
  | .inl _ => True
  | .inr i => i = leaf

def incident {a l : Nat} : Vertex a l → Fin (l + 1)
  | .inl _ => 0
  | .inr i => i

theorem oneVertexCover {a l : Nat} (leaf : Fin (l + 1)) :
    OnEdge (a := a) leaf (.inl 0) := trivial

private theorem self_on {a l : Nat} (v : Vertex a l) : OnEdge (incident v) v := by
  cases v <;> simp [OnEdge, incident]

private theorem other_on {a l : Nat} (v : Vertex a l) :
    ∃ w, OnEdge (incident v) w ∧ w ≠ v := by
  cases v with
  | inl i => exact ⟨.inr 0, rfl, by simp⟩
  | inr i => exact ⟨.inl 0, trivial, by simp⟩

def parityCopies : Nat → Bool → Bool
  | 0, _ => false
  | j + 1, b => b ^^ parityCopies j b

theorem parityCopies_even (j : Nat) (b : Bool) : parityCopies (2 * j) b = false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ]
    simp only [parityCopies, ih]
    cases b <;> rfl

theorem parityCopies_odd (j : Nat) (b : Bool) : parityCopies (2 * j + 1) b = b := by
  simp only [parityCopies, parityCopies_even]
  cases b <;> rfl

def xorPad {I : Type} (row : I → Bool) : List I → Bool
  | [] => false
  | i :: is => row i ^^ xorPad row is

private theorem pad_replicate {I : Type} (row : I → Bool) (j : Nat) (z : I) :
    xorPad row (List.replicate j z) = parityCopies j (row z) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, xorPad, parityCopies, ih]

structure Header (a l : Nat) (I : Type) where
  leaf : Fin (l + 1)
  seeds : Vertex a l → List I
  cipher : Vertex a l → Bool

def FullSeeds {a l : Nat} {I : Type} (t : Nat) (h : Header a l I) : Prop :=
  ∀ w, OnEdge h.leaf w → (h.seeds w).length = t

def decrypt {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (h : Header a l I) (w : Vertex a l) : Bool :=
  h.cipher w ^^ xorPad (key w) (h.seeds w)

def Consistent {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (h : Header a l I) : Prop :=
  ∃ color : Bool, ∀ w, OnEdge h.leaf w → decrypt key h w = color

def query {a l : Nat} {I : Type} (baseline : Vertex a l → Bool)
    (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool) : Header a l I where
  leaf := incident v
  seeds w := if w = v then u :: List.replicate tail zero else List.replicate (tail + 1) zero
  cipher w := if w = v then b ^^ parityCopies tail (baseline w)
              else parityCopies (tail + 1) (baseline w)

theorem query_fullSeeds {a l : Nat} {I : Type} (baseline : Vertex a l → Bool)
    (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool) :
    FullSeeds (tail + 1) (query baseline tail zero u v b) := by
  intro w _
  by_cases eq : w = v <;> simp [query, eq]

private theorem xor_cancel (b p c : Bool) : ((b ^^ p) ^^ (c ^^ p)) = (b ^^ c) := by
  cases b <;> cases p <;> cases c <;> rfl

private theorem xor_self (b : Bool) : (b ^^ b) = false := by cases b <;> rfl

private theorem xor_zero (b c : Bool) : (b ^^ c) = false ↔ c = b := by
  cases b <;> cases c <;> decide

theorem target_decrypt {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (baseline : Vertex a l → Bool) (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool)
    (correct : ∀ w, baseline w = key w zero) :
    decrypt key (query baseline tail zero u v b) v = (b ^^ key v u) := by
  simp only [decrypt, query, ite_true, xorPad, pad_replicate, correct]
  exact xor_cancel b (parityCopies tail (key v zero)) (key v u)

theorem other_decrypt {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (baseline : Vertex a l → Bool) (tail : Nat) (zero u : I) (v w : Vertex a l)
    (b : Bool) (correct : ∀ i, baseline i = key i zero) (different : w ≠ v) :
    decrypt key (query baseline tail zero u v b) w = false := by
  simp [decrypt, query, different, pad_replicate, correct]

theorem query_consistent_iff {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (baseline : Vertex a l → Bool) (tail : Nat) (zero u : I) (v : Vertex a l)
    (b : Bool) (correct : ∀ w, baseline w = key w zero) :
    Consistent key (query baseline tail zero u v b) ↔ key v u = b := by
  constructor
  · rintro ⟨color, all_color⟩
    obtain ⟨w, member, different⟩ := other_on v
    have h₀ := all_color w member
    rw [other_decrypt key baseline tail zero u v w b correct different] at h₀
    have ht := all_color v (self_on v)
    rw [target_decrypt key baseline tail zero u v b correct, ← h₀] at ht
    exact (xor_zero b (key v u)).mp ht
  · intro h
    refine ⟨false, fun w _ => ?_⟩
    by_cases eq : w = v
    · subst w
      rw [target_decrypt key baseline tail zero u v b correct, h, xor_self]
    · exact other_decrypt key baseline tail zero u v w b correct eq

/-- For a fixed false auxiliary assertion, the single query recognizes the
raw key's exact bit graph through existence of a q-bit proof. -/
theorem keyBit_iff_existsProof {a l q : Nat} {I Y : Type}
    (key : Vertex a l → I → Bool) (baseline : Vertex a l → Bool)
    (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool)
    (correct : ∀ w, baseline w = key w zero)
    (aux : Y → Prop) (y : Y) (outside : ¬aux y)
    (accept : Y → Header a l I → (Fin q → Bool) → Bool)
    (verifier : ∀ h, FullSeeds (tail + 1) h →
      ((∃ p, accept y h p = true) ↔ aux y ∨ Consistent key h)) :
    key v u = b ↔ ∃ p, accept y (query baseline tail zero u v b) p = true := by
  rw [verifier _ (query_fullSeeds baseline tail zero u v b),
      query_consistent_iff key baseline tail zero u v b correct]
  exact ⟨Or.inr, fun h => h.elim (fun ha => (outside ha).elim) id⟩

#print axioms parityCopies_even
#print axioms parityCopies_odd
#print axioms oneVertexCover
#print axioms query_consistent_iff
#print axioms keyBit_iff_existsProof

end RecordAnchor
~~~~~~~

</details>

<a id="src-round5-rigidity-check-code-rigidity-py"></a>

<details>
<summary>round5/rigidity/check_code_rigidity.py</summary>

<!-- master-source round5/rigidity/check_code_rigidity.py dfabceccced3b2d7df60cbb2702c57c42af80ea6f859ab502fe83e2582c8b4bf -->
~~~~~~~python
"""Finite checks of scalar circuit bounds for supports with no adjacent cube points."""

from itertools import combinations, permutations, product


def input_wires(n):
    return tuple(sum(1 << row for row in range(1 << n) if (row >> i) & 1)
                 for i in range(n))


def possible_gates(a, b, full):
    # All ten essential binary truth tables modulo output polarity.
    values = (a & b, a & (b ^ full), (a ^ full) & b, (a | b) ^ full, a ^ b)
    return {value ^ full if value & 1 else value for value in values}


def edge_free(table, inputs, full):
    return table != 0 and all(
        not (table & (table >> (1 << i)) & (variable ^ full))
        for i, variable in enumerate(inputs)
    )


def partitions(n):
    choices = [()]
    for i in range(n):
        extended = []
        for blocks in choices:
            extended.append(blocks + (1 << i,))
            for j, old in enumerate(blocks):
                extended.append(blocks[:j] + (old | (1 << i),) + blocks[j + 1:])
        choices = extended
    return choices


def partition_cells(n):
    tables = set()
    for blocks in partitions(n):
        cosets = [0] * (1 << len(blocks))
        for row in range(1 << n):
            syndrome = sum((((row & block).bit_count() & 1) << j)
                           for j, block in enumerate(blocks))
            cosets[syndrome] |= 1 << row
        tables.update(cosets)
    return tables


def read_once_tables(n):
    wires = input_wires(n)
    full = (1 << (1 << n)) - 1
    by_inputs = {1 << i: {wire} for i, wire in enumerate(wires)}
    for support in range(1, 1 << n):
        if support in by_inputs:
            continue
        results = set()
        left = (support - 1) & support
        while left:
            right = support ^ left
            if right and left < right:
                for a, b in product(by_inputs[left], by_inputs[right]):
                    results.update(possible_gates(a, b, full))
            left = (left - 1) & support
        by_inputs[support] = results
    return {truth for t in by_inputs[(1 << n) - 1] for truth in (t, t ^ full)}


def gate_budget_tables(n, bound):
    # An optimal circuit can omit any repeated or complemented wire function.
    # Constants, unary gates and output negation can all be absorbed.
    full = (1 << (1 << n)) - 1
    inputs = frozenset(input_wires(n))
    frontier = {inputs}
    covered = {0, *inputs}
    for count in range(1, bound + 1):
        next_frontier = set()
        for available in frontier:
            for a, b in combinations(available, 2):
                for result in possible_gates(a, b, full) - available - {0}:
                    covered.add(result)
                    if count < bound:
                        next_frontier.add(available | {result})
        frontier = next_frontier
    return {truth for t in covered for truth in (t, t ^ full)}


def check_low_excess():
    for n in range(1, 6):
        full = (1 << (1 << n)) - 1
        inputs = input_wires(n)
        observed = {t for t in read_once_tables(n) if edge_free(t, inputs, full)}
        expected = partition_cells(n)
        assert observed == expected
        print(f"{n} inputs: {len(observed)} nonempty edge-free read-once tables.")

    n = 4
    full = (1 << (1 << n)) - 1
    inputs = input_wires(n)
    cells = partition_cells(n)
    two_cells = cells | {a | b for a, b in combinations(cells, 2) if not (a & b)}
    all_small = gate_budget_tables(n, 4)
    observed = {t for t in all_small if edge_free(t, inputs, full)}
    assert observed <= two_cells
    # The indicator of {0000,1111} has a two-cell partition but requires ≥5 gates.
    all_equal = 1 | (1 << 15)
    assert all_equal in two_cells and all_equal not in all_small
    print(f"4 inputs: {len(observed)} nonempty edge-free tables at most 4 gates, "
          f"all unions of at most two disjoint cells.")


def path_permutation(x, d, steps):
    work = [(x >> i) & 1 for i in range(d)]
    for i in range(min(steps, d - 1)):
        work[i + 1] ^= work[i]
    if steps == d:
        work[0] ^= work[-1]
    return sum(bit << i for i, bit in enumerate(work))


def syndrome_components(points):
    unseen = set(points)
    classes = 0
    while unseen:
        todo = [unseen.pop()]
        while todo:
            x = todo.pop()
            near = {y for y in unseen if (x ^ y).bit_count() == 2}
            unseen.difference_update(near)
            todo.extend(near)
        classes += 1
    return classes


def check_permutations():
    for d in range(3, 8):
        for steps in range(d + 1):
            pi = [path_permutation(x, d, steps) for x in range(1 << d)]
            assert len(set(pi)) == 1 << d
            assert sum(pi[1 << i].bit_count() > 1 for i in range(d)) == steps
            graph = {x | (y << d) for x, y in enumerate(pi)}
            assert syndrome_components(graph) == 1 << steps
        print(f"Permutation graphs on 2 x {d} inputs: every exact cost "
              f"{2*d-1}..{3*d-1} witnessed.")

    # For three bits enumerate all invertible linear maps, separately from the path.
    tested = 0
    for cols in permutations(range(1, 8), 3):
        images = [0]
        for col in cols:
            images += [x ^ col for x in images]
        if len(set(images)) < 8:
            continue
        units = sum(c.bit_count() == 1 for c in cols)
        assert syndrome_components({x | (y << 3) for x, y in enumerate(images)}) == 1 << (3-units)
        tested += 1
    assert tested == 168
    print("All 168 invertible three-bit binary matrices satisfy the component formula.")


if __name__ == "__main__":
    check_low_excess()
    check_permutations()
~~~~~~~

</details>
