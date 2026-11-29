"""Rebuild all three native stages including their table and positive controls."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
for script in ("verify_twenty.py", "verify_six.py", "verify_last_cases.py"):
    print(script, flush=True)
    subprocess.run([sys.executable, "-B", str(root / script)], cwd=root, check=True)
print("Every stage of the 21-gate proof passed.")
