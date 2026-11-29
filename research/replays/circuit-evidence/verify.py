"""Run the finite checks in the companion archive using only standard Python."""
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent
CHECKS=['multiplexer/mux_deletion.py', 'graph_masks/check_denominators.py', 'graph_masks/check_modular_lifts.py', 'symmetry/check_symmetry.py', 'evidence/check_global_evidence.py', 'quadratics/check_quadratic_key.py', 'quadratics/check_projected_leaves.py', 'cutwidth/cut_rank.py']
for name in CHECKS:
    path=root/name
    print("\n"+name,flush=True)
    subprocess.run([sys.executable,"-B",str(path)],cwd=path.parent,check=True)
print("\nAll eight checks passed.")
