"""Replay explicit bad varieties and, with --lean, verify saved UNSAT certificates."""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from quad_counterexample_cnf import build, direct_counts


# (identifier, arity, truth word, count of each color required, first passing threshold,
#  deficient color at the previous threshold, equation coefficient masks)
CASES = (
    ("four-disperse", 4, 0x017F, 1, 8, 1, [0x701, 0x514, 0, 0x286]),
    ("five-disperse", 5, 0xBEA56C44, 1, 14, 1, [0xe220, 0xd864, 0, 0x1244, 0]),
    ("five-count-two", 5, 0xBEA56C44, 2, 15, 1, [0x586, 0, 0, 0, 0xca20]),
)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="check all six LRAT certificates")
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    for name, n, truth, b, s, color, masks in CASES:
        table = "".join(str((truth >> i) & 1) for i in range(1 << n))
        d = 1 + n + n * (n - 1) // 2
        coeff_word = sum(word << (j * d) for j, word in enumerate(masks))
        counts = direct_counts(n, len(masks), table, coeff_word)
        assert sum(counts) >= s - 1 and counts[color] < b, (name, counts)
        print(f"{name} at s={s-1}: explicit equations give {counts[0]} zeros, {counts[1]} ones",
              flush=True)
        if args.lean:
            with TemporaryDirectory(prefix="quad-lrat-") as scratch:
                for deficient in (0, 1):
                    formula = Path(scratch) / "formula.cnf"
                    circuit = build(n, n, s, b, table, deficient)
                    with formula.open("w", encoding="ascii", newline="\n") as output:
                        circuit.write(output, "finite counterexample replay")
                    proof = directory / "certificates" / f"{name}.color{deficient}.lrat"
                    subprocess.run(["lean", "+leanprover/lean4:v4.36.0", "-DwarningAsError=true",
                                    "--run", str(directory / "CheckLRAT.lean"), str(formula), str(proof)],
                                   check=True)


if __name__ == "__main__":
    main()
