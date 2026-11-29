"""Run the independent research checks. Python 3.10+ and no dependencies."""
from pathlib import Path
import subprocess
import sys


root = Path(__file__).resolve().parent
for checker in (
    root / "affine" / "affine_writer.py",
    root / "affine" / "check_measurements.py",
    root / "original-writer" / "check_original.py",
    root / "record-selection" / "check_selection.py",
):
    print(f"\n{checker.name}", flush=True)
    subprocess.run([sys.executable, "-B", str(checker)], cwd=checker.parent, check=True)
print("\nAll checks passed.")
