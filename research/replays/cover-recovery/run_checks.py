"""Run the research archive's independent finite checks with stock Python 3.10+."""

import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
CHECKS = [
    ("SAT reductions and gate counts", "cover-hardness/check_reductions.py"),
    ("Rank-weighted search and exact parity sampling", "cover-hardness/basis_layers.py"),
    ("Independent structural neighborhood search", "neighborhood-next/check_neighborhood.py"),
    ("Independent subgroup and nonlinear tests", "neighborhood-next/check_all_slack.py"),
    ("Finite groups and normal subgroup labels", "neighborhood-next/check_group_slack.py"),
    ("One-sided nonlinear prediction", "nonlinear-next/check_one_sided.py"),
    ("Nonlinear closed-neighborhood recursion", "nonlinear-next/check_neighborhood.py"),
    ("Deficiency repair and commutative monoids", "nonlinear-next/check_monoids.py"),
    ("Abstract sampling barrier", "nonlinear-next/check_sampler_barrier.py"),
    ("Nonbinary signed subset sums", "nonlinear-next/check_signed_spans.py"),
    ("Aperiodic signed sums and base packing", "nonlinear-next/check_aperiodic_stabilizer.py"),
    ("Rank-one reduction and common-factor mixtures", "bilinear-next/rank_one.py"),
    ("Ordinary scalar completions", "bilinear-next/check_scalar.py"),
    ("Endpoint index gate floors", "bilinear-next/index_table.py"),
]


if __name__ == "__main__":
    environment = {**os.environ, "PYTHONIOENCODING": "utf-8", "PYTHONDONTWRITEBYTECODE": "1"}
    for title, relative in CHECKS:
        print(f"\n{title}\n{'-' * len(title)}", flush=True)
        script = ROOT / relative
        subprocess.run([sys.executable, "-B", str(script)], cwd=script.parent,
                       check=True, env=environment)
    print(f"\nAll {len(CHECKS)} verification programs passed.")
