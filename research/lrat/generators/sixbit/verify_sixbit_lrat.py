"""Independently refute a monochromatic 24-point variety via short XOR dependencies."""

import argparse
from functools import reduce
from itertools import combinations
from operator import xor
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
QUADRATIC = HERE.parent / "quadratic"
sys.path.insert(0, str(QUADRATIC))
from quad_counterexample_cnf import CircuitCNF


def affine_three_flats():
    directions = set()
    for a, b, c in combinations(range(1, 64), 3):
        span = frozenset([0, a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c])
        if len(span) == 8:
            directions.add(span)
    assert len(directions) == 1395
    for span in directions:
        unvisited = set(range(64))
        while unvisited:
            start = min(unvisited)
            flat = frozenset(start ^ d for d in span)
            yield flat
            unvisited.difference_update(flat)


def evaluation(x):
    vector = 1 | (x << 1)
    for j, (a, b) in enumerate(combinations(range(6), 2)):
        vector |= ((x >> a) & (x >> b) & 1) << (7 + j)
    return vector


def write_relations(path, color, minority=0):
    truth = 0xc2f161c47adf83b0
    good = [i for i in range(64) if (truth >> i) & 1 == color]
    indices = {x: i for i, x in enumerate(good)}
    supports = set()
    paired = set()
    exceptions = {x: 33 + i for i, x in enumerate(x for x in range(64) if x not in indices)}
    for flat in affine_three_flats():
        chosen = [x for x in flat if x in indices]
        if len(chosen) == 7:
            assert reduce(xor, map(evaluation, flat), 0) == 0
            bad, = flat.difference(chosen)
            supports.add((sum(1 << indices[x] for x in chosen), exceptions[bad]))
        elif minority and len(chosen) == 6:
            assert reduce(xor, map(evaluation, flat), 0) == 0
            mask = sum(1 << indices[x] for x in chosen)
            for bad in flat.difference(chosen):
                paired.add((mask, exceptions[bad]))
    assert len(supports) == 272
    def negative_bits(mask):
        return tuple(-(i + 1) for i in range(len(good)) if mask >> i & 1)
    constraints = [negative_bits(mask) + ((bad,) if minority else ())
                   for mask, bad in sorted(supports)]
    circuit = CircuitCNF(64 if minority else 32)
    if minority:
        # Seven included cube vertices force the eighth. If six are of the
        # majority color, selecting either remaining vertex would force both.
        constraints.extend(negative_bits(mask) + (-bad,) for mask, bad in sorted(paired))
        constraints.extend((-a, -b) for a, b in combinations(exceptions.values(), 2))
        circuit.required = [circuit.at_least(list(range(1, 33)), 25)]
    else:
        circuit.required = [circuit.at_least(list(range(1, 33)), 24)]
    clauses = list(circuit.clauses()) + constraints
    with path.open("w", encoding="ascii", newline="\n") as out:
        out.write(f"p cnf {circuit.variables} {len(clauses)}\n")
        for clause in clauses:
            out.write(" ".join(map(str, clause)) + " 0\n")
    return len(supports), len(paired)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="write both DIMACS inputs into this directory")
    parser.add_argument("--minority", type=int, choices=(0, 1), default=0,
                        help="maximum minority allowed in the putative counterexample")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="sixbit-lrat-") as tmp:
        directory = args.emit if args.emit else Path(tmp)
        directory.mkdir(exist_ok=True, parents=True)
        for color in (0, 1):
            name = ("relations" if args.minority == 0 else "one-exception") + f".color{color}"
            formula = directory / (name + ".cnf")
            count = write_relations(formula, color, args.minority)
            print(f"Color {color}: {count[0]} seven-point and {count[1]} marked six-point relations", flush=True)
            if not args.emit:
                proof = HERE / "certificates" / (name + ".lrat")
                subprocess.run(["lean", "+leanprover/lean4:v4.36.0", "-DwarningAsError=true",
                                "--run", str(QUADRATIC / "CheckLRAT.lean"), str(formula), str(proof)],
                               check=True)


if __name__ == "__main__":
    main()
