"""Rebuild the native double-reader test and its overlapping-cut control."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

from verify_nineteen import check, native


def main():
    here = Path(__file__).resolve().parent
    compiler, runner, flag = native()
    records = [here / f"mux-four-k{i}-{'fast' if i == 2 else 'nets'}.txt" for i in range(3)]
    with TemporaryDirectory() as folder:
        temporary = Path(folder)
        executable = temporary / "MuxDoubleReader.exe"
        subprocess.run([compiler, flag + "nologo", flag + "optimize+",
                        flag + "out:" + str(executable), str(here / "MuxDoubleReader.cs")], check=True)
        run = [*runner, str(executable)]
        census = "72 circuits, 323208 ordered cut pairs, 14221152 guarded whole-table simulations, 0 missing-address hits"
        for line in check([*run, *records], census):
            print(line, flush=True)
        control = temporary / "overlap.txt"
        subprocess.run([sys.executable, "-B", str(here / "mux-double-reader-control.py"),
                        str(control)], check=True)
        expected = ("Constructive opposite-reader control passes at address 4 with two "
                    "nontrivial interventions on the output socket.")
        for line in check([*run, "control", control], expected):
            print(line, flush=True)


if __name__ == "__main__":
    main()
