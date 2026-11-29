"""Recognize and synthesize the first two sizes for code membership circuits.

Run without arguments to replay the finite checks in the accompanying paper.
With --arity P --word HEX, bit x specifies whether row x is accepted. The
promise is a nonempty power-of-two support with pairwise distance at least 3.
Add --embed-cutoff S to map any source table and cutoff to a perfect-code
instance of ordinary MCSP under the additive-gap promise in the paper.
This prints the full target.
Python 3.10+; no third-party dependencies. Wire ~i denotes the complement of i.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from dataclasses import dataclass, field
from functools import cache
from itertools import combinations, product


def ensure(condition, message):
    if not condition:
        raise AssertionError(message)


def rref(rows):
    """A reduced binary row basis, with the highest set bit as pivot."""
    pivots = {}
    for row in rows:
        for bit in sorted(pivots, reverse=True):
            if row & (1 << bit):
                row ^= pivots[bit]
        if not row:
            continue
        bit = row.bit_length() - 1
        for old in pivots:
            if pivots[old] & (1 << bit):
                pivots[old] ^= row
        pivots[bit] = row
    return tuple(pivots[bit] for bit in sorted(pivots, reverse=True))


def parity_check_columns(arity, generators):
    pivots = {row.bit_length() - 1 for row in generators}
    checks = []
    for free in range(arity):
        if free in pivots:
            continue
        check = 1 << free
        for row in generators:
            if row & (1 << free):
                check |= 1 << (row.bit_length() - 1)
        checks.append(check)
    return [sum(((row >> i) & 1) << j for j, row in enumerate(checks))
            for i in range(arity)]


def syndrome(columns, word):
    result = 0
    for i, col in enumerate(columns):
        if word & (1 << i):
            result ^= col
    return result


def extension_order(columns, basis):
    """Return (new, left, right) indices for the line closure of a basis."""
    index = {col: i for i, col in enumerate(columns)}
    known = list(basis)
    included = set(basis)
    additions = []
    # When a newly appended item is processed, every earlier partner is tried.
    for j, right in enumerate(known):
        for left in known[:j]:
            new = index.get(columns[left] ^ columns[right])
            if new is not None and new not in included:
                included.add(new)
                known.append(new)
                additions.append((new, left, right))
    return additions


def find_basis(columns, original_count=None):
    rank = len(rref(columns))
    if original_count is None:
        original_count = len(columns)
    for basis in combinations(range(original_count), rank):
        if len(rref(columns[i] for i in basis)) != rank:
            continue
        additions = extension_order(columns, basis)
        if len(additions) + rank == len(columns):
            return basis, additions
    return None


@dataclass
class Circuit:
    arity: int
    gates: list[tuple[str, int, int]] = field(default_factory=list)
    output: int | None = None

    def gate(self, kind, left, right):
        self.gates.append((kind, left, right))
        return self.arity + len(self.gates) - 1

    def truth_word(self):
        wires, mask = input_words(self.arity)
        values = list(wires)

        def read(wire):
            return values[wire] if wire >= 0 else mask ^ values[~wire]

        for kind, left, right in self.gates:
            a, b = read(left), read(right)
            if kind == "XOR":
                values.append(a ^ b)
            elif kind == "AND":
                values.append(a & b)
            else:
                raise ValueError(f"unknown gate {kind}")
        return read(self.output)


@cache
def input_words(arity):
    row_count = 1 << arity
    mask = (1 << row_count) - 1
    byte_count = (row_count + 7) // 8
    inputs = []
    for i in range(arity):
        if i < 3:
            period = bytes([(0xAA, 0xCC, 0xF0)[i]])
        else:
            run = 1 << (i - 3)
            period = bytes(run) + b"\xff" * run
        column = period * (byte_count // len(period))
        inputs.append(int.from_bytes(column, "little") & mask)
    return tuple(inputs), mask


def add_membership(circuit, wires, basis, additions, offset=0):
    """Check the translated syndrome. A missing auxiliary wire is fixed to zero."""
    accum = [~wire if offset & (1 << i) else wire
             for i, wire in enumerate(wires)]
    for new, left, right in reversed(additions):
        if accum[new] is None:
            continue
        for parent in (left, right):
            if accum[parent] is None:
                accum[parent] = accum[new]
            else:
                accum[parent] = circuit.gate("XOR", accum[parent], accum[new])
    output = ~accum[basis[0]]
    for i in basis[1:]:
        output = circuit.gate("AND", output, ~accum[i])
    return output


def at_bound(arity, support, *, one_extra=False):
    """Return an optimum through the floor (or floor+1), otherwise None."""
    points = set(support)
    if arity < 1 or not points or min(points) < 0 or max(points) >= 1 << arity:
        raise ValueError("supply a nonempty set of binary words of the given positive arity")
    if len(points) & (len(points) - 1):
        raise ValueError("support size must be a power of two")
    flips = [1 << i for i in range(arity)]
    flips += [(1 << i) | (1 << j) for i, j in combinations(range(arity), 2)]
    if any((x ^ flip) in points for x in points for flip in flips):
        raise ValueError("two support words have distance less than three")
    offset = min(points)
    gen = rref(x ^ offset for x in points)
    if (1 << len(gen)) != len(points):
        return None
    columns = parity_check_columns(arity, gen)
    witness = find_basis(columns)
    wires = list(range(arity))
    if witness is None and one_extra:
        candidates = {a ^ b for a, b in combinations(columns, 2)} - set(columns)
        for column in sorted(candidates):
            witness = find_basis(columns + [column], arity)
            if witness is not None:
                wires.append(None)
                break
    if witness is None:
        return None
    circuit = Circuit(arity)
    circuit.output = add_membership(circuit, wires, *witness, offset)
    return circuit


def word_of(points):
    return sum(1 << x for x in points)


def small_circuits(arity, limit):
    """Independent unrestricted gate enumeration through a specified size."""
    inputs, mask = input_words(arity)

    def canonical(x):
        return min(x, mask ^ x)

    @cache
    def next_gates(a, b):
        # All essential binary operations, modulo output complementation.
        return tuple({canonical(g) for g in (a ^ b, a & b, a & ~b,
                                             ~a & b, mask & ~a & ~b)})

    primaries = tuple(sorted(canonical(x) for x in inputs))
    sizes = {0: 0, **dict.fromkeys(primaries, 0)}
    states = {()}
    for size in range(1, limit + 1):
        following = set()
        for state in states:
            wires = tuple(sorted(primaries + state))
            known = {0, *wires}
            for a, b in combinations(wires, 2):
                for value in next_gates(a, b):
                    if value in known:
                        continue
                    sizes.setdefault(value, size)
                    if size < limit:
                        following.add(tuple(sorted((*state, value))))
        states = following
    return sizes


def check_small_circuits():
    pair_counts = []
    for arity in (3, 4):
        # A two-word support has floor arity. Enumerate without using the theorem.
        sizes = small_circuits(arity, arity)
        mask = (1 << (1 << arity)) - 1
        seen = passed = 0
        for x, y in combinations(range(1 << arity), 2):
            if (x ^ y).bit_count() < 3:
                continue
            seen += 1
            target = word_of((x, y))
            cost = sizes.get(min(target, mask ^ target))
            circuit = at_bound(arity, (x, y))
            ensure((cost == arity) == (circuit is not None), "small-circuit disagreement")
            ensure(cost is None or cost == arity, "below the proposed floor")
            if circuit is not None:
                ensure(len(circuit.gates) == cost and circuit.truth_word() == target,
                       "incorrect synthesized circuit")
                passed += 1
        pair_counts.append((arity, seen, passed))
    print("Unrestricted enumeration (arity, eligible pairs, attaining):", pair_counts)


def check_four_word_supports():
    for arity in (5, 6):
        # Translation brings each candidate to one containing zero. A support
        # with four words has exactly four translations containing zero, counted
        # with multiplicity, so total labelled counts scale by 2**arity / 4.
        candidates = [x for x in range(1, 1 << arity) if x.bit_count() >= 3]
        affine = eligible = attaining = one_above = 0
        for a, b, c in combinations(candidates, 3):
            if min((a ^ b).bit_count(), (a ^ c).bit_count(), (b ^ c).bit_count()) < 3:
                continue
            eligible += 1
            is_plane = (a ^ b ^ c) == 0
            affine += is_plane
            explicit = is_plane and sum(x.bit_count() == 3 for x in (a, b, c)) >= 2
            support = (0, a, b, c)
            circuit = at_bound(arity, support)
            ensure(explicit == (circuit is not None), "four-word criterion")
            if circuit is not None:
                ensure(len(circuit.gates) == arity + 1, "four-word size")
                ensure(circuit.truth_word() == word_of(support), "four-word truth table")
                attaining += 1
            elif is_plane:
                raised = at_bound(arity, support, one_extra=True)
                if raised is not None:
                    ensure(len(raised.gates) == arity + 2 and
                           raised.truth_word() == word_of(support), "one-extra plane circuit")
                    one_above += 1
        scale = (1 << arity) // 4
        print(f"Four-word supports on {arity} bits (all, affine, floor, floor+1):",
              tuple(scale * u for u in (eligible, affine, attaining, one_above)))


def check_private_coordinates(arity=5):
    """Check the disjoint dependence lemma directly from read-once truth tables."""
    inputs, mask = input_words(arity)

    def canonical(x):
        return min(x, mask ^ x)

    @cache
    def read_once(variables):
        if variables.bit_count() == 1:
            return {canonical(inputs[variables.bit_length() - 1])}
        found = set()
        left = (variables - 1) & variables
        while left:
            right = variables ^ left
            if left < right:
                for a in read_once(left):
                    for b in read_once(right):
                        for value in (a ^ b, a & b, ~a & b, a & ~b, mask & ~a & ~b):
                            found.add(canonical(value))
            left = (left - 1) & variables
        return found

    def owners_exist(records, private, token_count):
        # A record uses one token per boundary position plus the root demand.
        # Reserve every essential input of singleton feasibility for that test.
        feasible = {setting for setting, _ in records}
        available = [j for j in range(token_count)
                     if all((setting ^ (1 << j)) in feasible for setting in feasible)]
        needed = [set() for _ in range(private)]
        for (s, x), (t, y) in combinations(records, 2):
            for i in range(private):
                if (x ^ y) & (1 << i):
                    needed[i].add(s ^ t)
        for owners in product(range(private), repeat=len(available)):
            owned = [0] * private
            for j, i in zip(available, owners):
                owned[i] |= 1 << j
            if all(all(diff & owned[i] for diff in differences)
                   for i, differences in enumerate(needed)):
                return True
        return False

    tables = read_once((1 << arity) - 1)
    # All smaller variable sets too, on the same full truth-word coordinates.
    all_read_once = {0}
    for subset in range(1, 1 << arity):
        all_read_once.update(read_once(subset))
    for table in tables:
        for private in range(1, arity + 1):
            boundary = arity - private
            width = 1 << private
            block = (1 << width) - 1
            records = []
            for setting in range(1 << boundary):
                ones = (table >> (setting * width)) & block
                for demand, level in enumerate((block ^ ones, ones)):
                    if level.bit_count() == 1:
                        key = setting | (demand << boundary)
                        records.append((key, level.bit_length() - 1))
            ensure(owners_exist(records, private, boundary + 1), "private/validity overlap")
            pattern_width = 1 << (boundary + 1)
            short_validity = sum(1 << key for key, _ in records)
            expanded = short_validity * (mask // ((1 << pattern_width) - 1))
            ensure(canonical(expanded) in all_read_once, "validity is not read-once")
    print(f"Disjoint validity and private dependence: {len(tables)} read-once functions"
          f" on {arity} leaves up to output complement; private block sizes 1 to {arity}.")


def hamming_data(rank):
    columns = list(range(1, 1 << rank))
    # Columns are one-based binary vectors; wire indices are zero-based.
    basis = tuple((1 << j) - 1 for j in range(rank))
    additions = extension_order(columns, basis)
    ensure(len(basis) + len(additions) == len(columns), "Hamming basis failed")
    return columns, basis, additions


def perfect_code_instance(arity, source_word, cutoff):
    """Embed an arbitrary explicit table. Return target arity, word and cutoff."""
    if arity < 1 or source_word < 0 or source_word.bit_length() > 1 << arity or cutoff < 0:
        raise ValueError("supply a positive arity, a fitting table, and a nonnegative cutoff")
    rank = 2
    while (1 << rank) - 1 - rank < arity:
        rank += 1
    columns, basis, _ = hamming_data(rank)
    m = len(columns)
    info = [i for i in range(m) if i not in basis]
    target_arity = 2 * m + 1
    packed = bytearray(1 << (target_arity - 3))
    source_bytes = source_word.to_bytes(((1 << arity) + 7) // 8, "little")
    address_mask = (1 << arity) - 1
    for message in range(1 << len(info)):
        y = sum(((message >> j) & 1) << pos for j, pos in enumerate(info))
        check = syndrome(columns, y)
        for j, pos in enumerate(basis):
            y |= ((check >> j) & 1) << pos
        address = message & address_mask
        twist = (source_bytes[address >> 3] >> (address & 7)) & 1
        for u in range(1 << m):
            tag = (u.bit_count() & 1) ^ twist
            row = u | ((u ^ y) << m) | (tag << (2 * m))
            packed[row >> 3] |= 1 << (row & 7)
    return target_arity, int.from_bytes(packed, "little"), cutoff + 4 * m - rank + 1


def check_hamming_and_twists():
    for rank in (2, 3, 4):
        columns, basis, additions = hamming_data(rank)
        p = len(columns)
        support = [x for x in range(1 << p) if syndrome(columns, x) == 0]
        circuit = Circuit(p)
        circuit.output = add_membership(circuit, range(p), basis, additions)
        ensure(len(circuit.gates) == 2 * p - rank - 1, "Hamming circuit size")
        ensure(circuit.truth_word() == word_of(support), "Hamming circuit truth table")
        print(f"Hamming length {p}: {len(support)} words, {len(circuit.gates)} gates")

    columns, basis, additions = hamming_data(3)
    h7 = [y for y in range(128) if syndrome(columns, y) == 0]
    # The selected information coordinates have column labels 3 and 5.
    for payload in range(16):
        def f(y):
            address = ((y >> 2) & 1) | (((y >> 4) & 1) << 1)
            return (payload >> address) & 1

        points = set()
        for u in range(128):
            for y in h7:
                t = (u.bit_count() & 1) ^ f(y)
                points.add(u | ((u ^ y) << 7) | (t << 14))
        expected = word_of(points)
        ensure(perfect_code_instance(2, payload, 1) == (15, expected, 27),
               "perfect-code reduction disagrees with direct row generation")
        balls = set()
        for x in points:
            balls.add(x)
            balls.update(x ^ (1 << i) for i in range(15))
        ensure(len(points) == 2048 and len(balls) == len(points) * 16 == 32768,
               "radius-one balls do not partition the cube")
        offset = min(points)
        is_affine = len(rref(x ^ offset for x in points)) == 11
        ensure(is_affine == (payload.bit_count() % 2 == 0), "twist affinity")
        for address in range(4):
            # Systematic encoding with all other information coordinates zero.
            y = ((address & 1) << 2) | (((address >> 1) & 1) << 4)
            check = syndrome(columns, y)
            for j, i in enumerate(basis):
                y |= ((check >> j) & 1) << i
            ensure(syndrome(columns, y) == 0, "invalid section")
            section_point = (y << 7) | (1 << 14)
            ensure((section_point in points) == bool((payload >> address) & 1),
                   "payload extraction")

        if not is_affine:
            circuit = Circuit(15)
            y_wires = [circuit.gate("XOR", i, i + 7) for i in range(7)]
            valid = add_membership(circuit, y_wires, basis, additions)
            # Every essential nonlinear binary gate is a signed minterm.
            invert = payload.bit_count() == 3
            exceptional = (payload ^ (15 if invert else 0)).bit_length() - 1
            first = y_wires[2] if exceptional & 1 else ~y_wires[2]
            second = y_wires[4] if exceptional & 2 else ~y_wires[4]
            twist = circuit.gate("AND", first, second)
            if invert:
                twist = ~twist
            parity = 0
            for i in range(1, 7):
                parity = circuit.gate("XOR", parity, i)
            residual = circuit.gate("XOR", parity, 14)
            mismatch = circuit.gate("XOR", residual, twist)
            circuit.output = circuit.gate("AND", valid, ~mismatch)
            ensure(len(circuit.gates) == 27 and circuit.truth_word() == expected,
                   "27-gate nonlinear membership circuit")
            ensure(at_bound(15, points, one_extra=True) is None,
                   "nonlinear code passed the one-extra test")
            if payload == 8:
                ensure({0, 896, 3200} <= points and (896 ^ 3200) == 3840 and
                       3840 not in points, "four-row witness of nonaffinity")
    print("All 16 two-input payloads: perfect partitions and systematic recovery.")
    print("All 8 nonlinear twists: checked every one of the 32768 outputs at 27 gates.")


def check_adjacent_gate_counts():
    # Add a fixed zero coordinate to two disjoint length-three repetitions.
    smallest = (0, 0b0000111, 0b0111000, 0b0111111)
    circuit = at_bound(7, smallest)
    ensure(circuit is not None and len(circuit.gates) == 8 and
           circuit.truth_word() == word_of(smallest), "8-gate code")
    # Replace the fixed coordinate by a fourth copy in the second block.
    other = (0, 0b0000111, 0b1111000, 0b1111111)
    ensure(at_bound(7, other) is None, "ineligible ordered triple basis")
    synthesized = at_bound(7, other, one_extra=True)
    ensure(synthesized is not None and len(synthesized.gates) == 9 and
           synthesized.truth_word() == word_of(other), "one-column synthesis")
    circuit = Circuit(7)
    comparisons = [~circuit.gate("XOR", a, b) for a, b in
                   ((0, 1), (0, 2), (3, 4), (3, 5), (3, 6))]
    out = comparisons[0]
    for wire in comparisons[1:]:
        out = circuit.gate("AND", out, wire)
    circuit.output = out
    ensure(len(circuit.gates) == 9 and circuit.truth_word() == word_of(other),
           "9-gate code")
    print("Two length-7, size-4, distance-3 codes: 8 and 9 gates.")


def check_distance_bound():
    # Product of a degree-at-most-11 binary message polynomial and g, followed
    # by a parity bit at position 23. The map is linear over the binary field.
    generator = sum(1 << j for j in (11, 9, 7, 6, 5, 1, 0))
    words = set()
    for message in range(1 << 12):
        product_word = 0
        for i in range(12):
            if message & (1 << i):
                product_word ^= generator << i
        words.add(product_word | ((product_word.bit_count() & 1) << 23))
    weights = Counter(x.bit_count() for x in words)
    ensure(weights == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}, "Golay weights")
    ensure(len(words) == 4096 and len(rref(words)) == 12, "Golay dimension")
    distance = min(w for w in weights if w)
    bound = 24 + (len(words) - 1).bit_length() + distance - 4
    ensure(bound == 40, "Golay circuit bound")
    generators = rref(words)
    ensure(all((a & b).bit_count() % 2 == 0 for a in generators for b in generators),
           "Golay generators must be orthogonal")
    ensure(2 * len(generators) == 24, "self-orthogonality implies self-duality here")
    # The general proof in the note converts dual distance to full projections.
    projection_bound = 2 * 24 - 1 - (24 - len(generators)) // distance
    ensure(projection_bound == 46, "Golay projection bound")
    # If size were 46, the token inequality has at most four units of slack.
    profiles = set()
    for excess in range(1, 24):
        for guards in range(excess + 3):
            for data in range(excess + 3 - guards):
                if guards == 0 and data < distance:
                    continue
                allowance = 8 * excess - int((excess, guards) != (1, 1))
                charge = 7 * ((data + 1) // 2) + data // 2
                ensure(allowance >= charge, "single-donor inequality")
                if allowance - charge <= 4:
                    profiles.add((excess, guards, data))
    ensure(profiles == {(1, 1, 2), (1, 1, 1), (1, 2, 1), (2, 1, 3)},
           "46-gate profile classification")
    for controllers in range(12, 17):
        for three_slot in range(17 - controllers):
            safe_directions = controllers if three_slot < 2 else 7 - three_slot
            ensure(len(words) * (1 + safe_directions) > 1 << controllers,
                   "second-stage packing failed to exclude profile")
    print("Length-24 example:", sorted(weights.items()), "self-dual; lower bound 47.")


def check_graphic_codes():
    """Compare triangle closure in graphs with line generation of their columns."""
    vertices = range(5)
    edges = list(combinations(vertices, 2))

    def connected(graph):
        reached = {0}
        for _ in range(4):
            for a, b in graph:
                if a in reached or b in reached:
                    reached.update((a, b))
        return len(reached) == 5

    def closes_in_graph(graph, tree):
        known = set(tree)
        while True:
            before = len(known)
            for a, b in graph - known:
                if any(tuple(sorted((a, v))) in known and tuple(sorted((v, b))) in known
                       for v in vertices if v != a and v != b):
                    known.add((a, b))
            if len(known) == before:
                return known == graph

    total = at_floor = 0
    for mask in range(1 << len(edges)):
        graph = {edge for j, edge in enumerate(edges) if mask & (1 << j)}
        if not connected(graph):
            continue
        total += 1
        graphic = any(closes_in_graph(graph, tree) for tree in combinations(graph, 4))
        columns = [((1 << a) | (1 << b)) & 15 for a, b in sorted(graph)]
        algebraic = find_basis(columns) is not None
        ensure(graphic == algebraic, "graphic triangle closure")
        at_floor += graphic
    ensure(total == 728, "missing connected five-vertex graph")
    print(f"Graphic check: {total} connected labelled five-vertex graphs, {at_floor} at floor.")

    # Two 4-cycles joined at one vertex. Select all or none of each cycle.
    points = (0, 15, 240, 255)
    ensure(at_bound(8, points, one_extra=True) is None, "two-copy gap")
    circuit = Circuit(8)
    equalities = [~circuit.gate("XOR", start, start + j)
                  for start in (0, 4) for j in range(1, 4)]
    output = equalities[0]
    for wire in equalities[1:]:
        output = circuit.gate("AND", output, wire)
    circuit.output = output
    ensure(len(circuit.gates) == 11 and circuit.truth_word() == word_of(points),
           "two 4-cycles gate list")
    print("Two joined 4-cycles: lower bound and witness meet at 11 gates.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arity", type=int, help="number of input bits")
    parser.add_argument("--word", help="hexadecimal integer with truth-table bit x at row x")
    parser.add_argument("--embed-cutoff", type=int, metavar="S",
                        help="write the complete perfect-code target as JSON at source cutoff S")
    args = parser.parse_args()
    if args.arity is None and args.word is None and args.embed_cutoff is None:
        check_small_circuits()
        check_four_word_supports()
        check_private_coordinates()
        check_adjacent_gate_counts()
        check_distance_bound()
        check_graphic_codes()
        check_hamming_and_twists()
        return
    if args.arity is None or args.word is None:
        parser.error("--arity and --word must be supplied together")
    try:
        p, word = args.arity, int(args.word, 16)
        if p < 1 or word < 0 or word.bit_length() > 1 << p:
            raise ValueError("truth word does not fit the positive arity")
        if args.embed_cutoff is not None:
            target_p, target_word, s = perfect_code_instance(p, word, args.embed_cutoff)
            print(json.dumps({"arity": target_p, "truth_word": hex(target_word), "cutoff": s}))
            return
        data = word.to_bytes(((1 << p) + 7) // 8, "little")
        rows = [i for i in range(1 << p) if data[i >> 3] & (1 << (i & 7))]
        circuit = at_bound(p, rows, one_extra=True)
    except ValueError as error:
        parser.error(str(error))
    floor = p + len(rows).bit_length() - 2
    if circuit is None:
        print(f"Minimum size is at least {floor + 2}.")
        return
    size = len(circuit.gates)
    ensure(circuit.truth_word() == word and floor <= size <= floor + 1, "replay failed")
    print(f"Exact minimum {size}. Inputs are 0 through {p - 1}; negative wires use ~i.")
    for i, (kind, a, b) in enumerate(circuit.gates, p):
        print(f"  {i} = {kind}({a}, {b})")
    print(f"Output wire {circuit.output}")


if __name__ == "__main__":
    main()
