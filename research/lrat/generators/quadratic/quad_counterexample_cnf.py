"""Emit two DIMACS counterexample CNFs for the finite binary quadratic count-extractor predicate."""

from __future__ import annotations

import argparse
from io import StringIO
from itertools import combinations, product
from pathlib import Path


def monomials(n):
    """Square-free coefficient order: 1, x_i in order, then x_i*x_j for i<j."""
    return [0] + [1 << i for i in range(n)] + [
        (1 << i) | (1 << j) for i, j in combinations(range(n), 2)
    ]


class CircuitCNF:
    """Each non-input DIMACS variable has a unique value given the coefficient bits."""

    def __init__(self, input_count):
        self.input_count = input_count
        self.true = input_count + 1
        self.gates = []
        self.required = []

    @property
    def variables(self):
        return self.true + len(self.gates)

    def gate(self, op, a, b):
        if op == "and":
            if a == b or b == self.true:
                return a
            if a == self.true:
                return b
            if a == -b or a == -self.true or b == -self.true:
                return -self.true
        elif op == "xor":
            if a == b:
                return -self.true
            if a == -b:
                return self.true
            if abs(a) == self.true:
                return -b if a == self.true else b
            if abs(b) == self.true:
                return -a if b == self.true else a
        else:
            raise ValueError(f"Unknown operation {op}")
        self.gates.append((op, a, b))
        return self.variables

    def count(self, flags):
        """Little-endian binary sum, retaining the bit needed when all flags are one."""
        total = [-self.true] * len(flags).bit_length()
        for flag in flags:
            carry = flag
            for j, old in enumerate(total):
                total[j] = self.gate("xor", old, carry)
                if j + 1 < len(total):
                    carry = self.gate("and", old, carry)
        return total

    def at_least(self, flags, threshold):
        if threshold == 0:
            return self.true
        if threshold > len(flags):
            return -self.true
        comparison = self.true
        # When the next bit of the bound is zero, that bit being one suffices.
        for j, bit in enumerate(self.count(flags)):
            if threshold >> j & 1:
                comparison = self.gate("and", bit, comparison)
            else:
                comparison = -self.gate("and", -bit, -comparison)
        return comparison

    def clauses(self):
        yield (self.true,)
        for out, (op, a, b) in enumerate(self.gates, self.true + 1):
            if op == "and":
                yield (-out, a)
                yield (-out, b)
                yield (out, -a, -b)
            else:
                yield (a, b, -out)
                yield (-a, -b, -out)
                yield (a, -b, out)
                yield (-a, b, out)
        for lit in self.required:
            yield (lit,)

    def write(self, stream, description):
        clause_count = 1 + len(self.required) + sum(3 if op == "and" else 4 for op, _, _ in self.gates)
        stream.write(f"c {description}\n")
        stream.write("c first variables: equation-major, constant, singles, lexicographic i<j pairs\n")
        stream.write(f"p cnf {self.variables} {clause_count}\n")
        for clause in self.clauses():
            stream.write(" ".join(map(str, clause)) + " 0\n")

    def extend(self, coeff_word):
        values = [False] + [bool(coeff_word >> j & 1) for j in range(self.input_count)] + [True]
        for op, a, b in self.gates:
            x = values[abs(a)] != (a < 0)
            y = values[abs(b)] != (b < 0)
            values.append(x and y if op == "and" else x != y)
        return values


def validate(n, K, s, b, table):
    if any(type(v) is not int or v < 0 for v in (n, K, s, b)):
        raise ValueError("n, K, s and b must be nonnegative integers.")
    length = len(table)
    if not length or length & (length - 1) or length.bit_length() - 1 != n:
        raise ValueError("Table length must equal 2^n.")
    if any(bit not in "01" for bit in table):
        raise ValueError("The table must contain only 0 and 1 in increasing address order.")


def build(n, K, s, b, table, color):
    validate(n, K, s, b, table)
    if color not in (0, 1):
        raise ValueError("The deficient color must be 0 or 1.")
    slots = monomials(n)
    D = len(slots)
    cnf = CircuitCNF(K * D)
    members = [cnf.true] * len(table)
    for j in range(K):
        # Boolean subset/zeta transform: at row x, XOR all ANF coefficients
        # whose variable supports are subsets of x. Higher-degree coefficients vanish.
        evaluations = [-cnf.true] * len(table)
        for t, mask in enumerate(slots):
            evaluations[mask] = 1 + j * D + t
        for i in range(n):
            stride = 1 << i
            for start in range(0, len(table), 2 * stride):
                for x in range(start + stride, start + 2 * stride):
                    evaluations[x] = cnf.gate("xor", evaluations[x], evaluations[x - stride])
        for x, value in enumerate(evaluations):
            members[x] = cnf.gate("and", members[x], -value)
    colored = [flag for flag, bit in zip(members, table) if bit == str(color)]
    cnf.required = [cnf.at_least(members, s), -cnf.at_least(colored, b)]
    return cnf


def direct_counts(n, K, table, coeff_word):
    """Independently substitute each assignment in each displayed ANF, without a zeta transform."""
    counts = [0, 0]
    for x, color in enumerate(table):
        p = coeff_word
        present = True
        for _ in range(K):
            value = p & 1
            p >>= 1
            for i in range(n):
                value ^= (p & 1) * ((x >> i) & 1)
                p >>= 1
            for i, j in combinations(range(n), 2):
                value ^= (p & 1) * ((x >> i) & 1) * ((x >> j) & 1)
                p >>= 1
            if value:
                present = False
                break
        if present:
            counts[int(color)] += 1
    return counts


def parse_emitted(text):
    header = None
    clauses = []
    for line in text.splitlines():
        fields = line.split()
        if not fields or fields[0] == "c":
            continue
        if fields[0] == "p":
            assert header is None and fields[1] == "cnf"
            header = tuple(map(int, fields[2:]))
        else:
            literals = tuple(map(int, fields))
            assert literals[-1] == 0 and all(literals[:-1])
            clauses.append(literals[:-1])
    assert header is not None and len(clauses) == header[1]
    assert all(abs(lit) <= header[0] for clause in clauses for lit in clause)
    return clauses


def dpll(clauses, initial=()):
    """Complete tiny solver used only by --self-test."""
    def search(current, model):
        while current:
            if any(not c for c in current):
                return None
            unit = next((c[0] for c in current if len(c) == 1), None)
            if unit is None:
                branch = min(current, key=len)[0]
                first = search(current + [(branch,)], model.copy())
                return first if first is not None else search(current + [(-branch,)], model.copy())
            model[abs(unit)] = unit > 0
            current = [tuple(lit for lit in c if lit != -unit) for c in current if unit not in c]
        return model

    return search(clauses + [(lit,) for lit in initial], {})


def self_test():
    # Independent complete truth-table check of the signed gates' Tseitin uniqueness.
    for op, sa, sb in product(("and", "xor"), (-1, 1), (-1, 1)):
        cnf = CircuitCNF(2)
        z = cnf.gate(op, sa, 2 * sb)
        clauses = list(cnf.clauses())
        for coeff in range(4):
            expected = cnf.extend(coeff)[z]
            fixed = [j if coeff >> (j - 1) & 1 else -j for j in (1, 2)]
            assert (dpll(clauses, fixed + [z]) is not None) == expected
            assert (dpll(clauses, fixed + [-z]) is not None) != expected

    cases = []
    for n, K in ((0, 0), (0, 1), (1, 0), (1, 1), (2, 1)):
        N = 1 << n
        for word in range(1 << N):
            table = "".join(str(word >> x & 1) for x in range(N))
            for s, b in product(range(N + 2), range(N + 2)):
                cases.append((n, K, s, b, table))
    cases.extend(((2, 2, 3, 1, "0110"), (2, 2, 2, 1, "0110"), (3, 1, 5, 2, "10010110")))
    assignments = 0
    for n, K, s, b, table in cases:
        systems = [direct_counts(n, K, table, w) for w in range(1 << (K * len(monomials(n))))]
        for color in (0, 1):
            cnf = build(n, K, s, b, table, color)
            stream = StringIO()
            cnf.write(stream, "self-test")
            clauses = parse_emitted(stream.getvalue())
            for word, counts in enumerate(systems):
                vals = cnf.extend(word)
                assert all(any(vals[abs(z)] != (z < 0) for z in c) for c in clauses[:-2])
                accepted = all(vals[abs(c[0])] != (c[0] < 0) for c in clauses[-2:])
                assert accepted == (sum(counts) >= s and counts[color] < b)
                assignments += 1

    solved = 0
    for n, K, s, b, table in [(2, 1, 3, 1, "0110"), (2, 1, 2, 1, "0110"),
                               (2, 2, 3, 2, "0110"), (2, 2, 4, 2, "0110"),
                               (2, 0, 1, 1, "0000"), (0, 1, 0, 1, "1")]:
        for color in (0, 1):
            cnf = build(n, K, s, b, table, color)
            text = StringIO()
            cnf.write(text, "solver fixture")
            model = dpll(parse_emitted(text.getvalue()))
            all_counts = (direct_counts(n, K, table, w) for w in range(1 << cnf.input_count))
            exists = any(sum(c) >= s and c[color] < b for c in all_counts)
            assert (model is not None) == exists
            if model is not None:
                w = sum(int(model.get(i, False)) << (i - 1) for i in range(1, 1 + cnf.input_count))
                counts = direct_counts(n, K, table, w)
                assert sum(counts) >= s and counts[color] < b
            solved += 1

    # An earlier independent closure audit gave this four-variable witness.
    table = "".join(str(0x017F >> x & 1) for x in range(16))
    D = len(monomials(4))
    coeff = sum(mask << (j * D) for j, mask in enumerate((0x7E1, 0x772, 0x5F4, 0x3F8)))
    assert direct_counts(4, 4, table, coeff) == [7, 0]
    for color, expected in ((0, False), (1, True)):
        cnf = build(4, 4, 7, 1, table, color)
        vals = cnf.extend(coeff)
        assert all(any(vals[abs(z)] != (z < 0) for z in c) for c in cnf.clauses()) == expected
    print(f"Passed {assignments:,} coefficient/color cases against direct counts, signed-gate unique-extension "
          f"checks, {solved} complete tiny DPLL decisions, and the four-bit 0x017f seven-row witness.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--n", type=int, help="number of input bits")
    ap.add_argument("--K", "--k", dest="K", type=int, help="maximum number of quadratic equations")
    ap.add_argument("--s", type=int, help="minimum variety cardinality")
    ap.add_argument("--b", type=int, help="required number of each color")
    inp = ap.add_mutually_exclusive_group()
    inp.add_argument("--table", help="binary truth table in increasing row-address order")
    inp.add_argument("--table-file", type=Path, help="ASCII binary truth table; whitespace is ignored")
    ap.add_argument("--out-prefix", type=Path, help="prefix for .color0.cnf and .color1.cnf")
    args = ap.parse_args()
    if args.self_test:
        if any(x is not None for x in (args.n, args.K, args.s, args.b, args.table, args.table_file, args.out_prefix)):
            ap.error("--self-test takes no instance arguments")
        self_test()
        return
    if any(x is None for x in (args.n, args.K, args.s, args.b, args.out_prefix)):
        ap.error("supply --n, --K, --s, --b and --out-prefix")
    if args.table is None and args.table_file is None:
        ap.error("supply --table or --table-file")
    try:
        table = args.table
        if args.table_file is not None:
            table = "".join(args.table_file.read_text(encoding="ascii").split())
        validate(args.n, args.K, args.s, args.b, table)
        for color in (0, 1):
            path = Path(str(args.out_prefix) + f".color{color}.cnf")
            cnf = build(args.n, args.K, args.s, args.b, table, color)
            with path.open("w", encoding="ascii", newline="\n") as output:
                cnf.write(output, f"n={args.n} K={args.K} size>={args.s} color{color}<{args.b}")
            print(path)
    except (ValueError, OSError) as err:
        ap.error(str(err))


if __name__ == "__main__":
    main()
