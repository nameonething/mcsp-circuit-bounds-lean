"""Run every new finite checker in this unpacked archive with stock Python 3.10+."""
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    scripts = ("additive/additive_tables.py", "quadratics/check_equation_budget.py",
               "records/check_sparse_hits.py", "completion/check_masked_frontier.py",
               "cutwidth/check_read_once_rectangles.py")
    for script in scripts:
        print(f"Running {script}", flush=True)
        subprocess.run([sys.executable, "-B", str(root / script)], cwd=root, check=True)
    with TemporaryDirectory() as scratch:
        emitted = Path(scratch) / "membership.json"
        print("Running the Golay circuit on every 24-bit word", flush=True)
        subprocess.run([sys.executable, "-B", str(root / "golay/check_golay.py"),
                        "--emit", str(emitted)], cwd=root, check=True)
        assert json.loads(emitted.read_text()) == json.loads((root / "golay/golay_membership.json").read_text())
    print("All finite checks passed.")
