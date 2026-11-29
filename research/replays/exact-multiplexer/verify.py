"""Run the finite companion checks. Use the native driver for the full multiplexer census."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
def run(script, *args):
    p = root / script
    print(p.relative_to(root), flush=True)
    result = subprocess.run([sys.executable, "-B", str(p), *args], cwd=p.parent, check=True,
                            capture_output=True, text=True)
    print(result.stdout, end="", flush=True)
    return result.stdout
for script in ("parities/check_affine_specs.py", "parities/check_random_parities.py","parities/check_adaptive_parities.py",
               "parities/check_interactive_parities.py","parities/check_static_parities.py","parities/deterministic_dense_packing.py",
               "parities/dense_compiler.py", "parities/check_dense_gates.py",
               "encoders/check_wide.py", "quadratic_sets/check_fixed_degree_image.py",
               "quadratic_sets/check_dense_quadratic_image.py", "quadratic_sets/check_dependent_ands.py"):
    run(script)
half = run("quadratic_sets/three_gate_probe.py")
assert "83456 equations, 70 orbits" in half and "maximum 12 " in half and "[(12, 179712)]" in half
cuts = run("multiplexer/mux-restore-singletons.py","cofactors.bin")
assert "[(0, 1200)]" in cuts
control = run("multiplexer/mux-restore-singletons.py","known21")
assert "[3, 7]" in control
run("multiplexer/mux-small-witnesses.py")
print("All finite checks passed.")
