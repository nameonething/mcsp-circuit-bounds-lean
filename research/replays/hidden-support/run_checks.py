"""Run every finite experiment in the fixed-surplus research archive."""

from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
CHECKS = (
    ("Public one-wire extractor and interpolation", "one-extra-checks/verify_one_extra.py"),
    ("Essential zero singletons", "one-extra-wire/check_signed_graphs.py"),
    ("Coefficient states", "one-extra-wire/check_coefficient_states.py"),
    ("Subspace counts and exact-surplus examples", "one-extra-wire/check_support_count.py"),
    ("Unrestricted local patterns and cover recovery", "one-extra-wire/check_unrestricted.py"),
    ("Rank cases and nested corrections", "surplus-gluing-checks/check_gluing.py"),
    ("Gaussian independent sets and writer coefficients", "cubic-coefficient-next/check_cubic.py"),
    ("Cubic lift preserving odd girth", "cubic-coefficient-next/check_odd_girth_lift.py"),
    ("Reader constraints on minimum circuits", "cubic-benchmark-next/check_readers.py"),
)


if __name__ == "__main__":
    for heading, relative in CHECKS:
        script = ROOT / relative
        print(f"\n{heading}\n{'-' * len(heading)}", flush=True)
        subprocess.run([sys.executable, "-B", str(script)], cwd=script.parent, check=True)
    print(f"\nAll {len(CHECKS)} verification programs passed.")
