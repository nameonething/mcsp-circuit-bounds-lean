"""Rebuild the independently written verifier and replay the endpoint result."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from verify_endpoint import check_schedule


def run_output(command):
    result = subprocess.run(command, check=True, stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="", flush=True)
    return result.stdout


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    default = Path(os.environ.get("WINDIR", "C:/Windows")) / "Microsoft.NET/Framework64/v4.0.30319/csc.exe"
    args = argparse.ArgumentParser()
    args.add_argument("--csc", default=str(default))
    args.add_argument("--runner", help="optional managed-executable runtime, e.g. mono")
    settings = args.parse_args()
    run_output([sys.executable, "-B", str(here / "verify_endpoint.py")])
    with tempfile.TemporaryDirectory(prefix="endpoint-replay-") as tmp:
        exe = Path(tmp) / "EndpointSearch.exe"
        subprocess.run([settings.csc, "/nologo", "/optimize+", "/out:" + str(exe),
                        str(here / "EndpointSearch.cs")], check=True)
        cmd = ([settings.runner] if settings.runner else []) + [str(exe)]
        lower = run_output([*cmd, "core", "10", "--plain"])
        assert "cap=10 yes=False first=204" in lower
        nodes = [int(x) for x in re.search(r"nodes=\[([0-9,]+)\]", lower).group(1).split(",")]
        assert nodes[:7] == [1, 204, 33392, 640508, 11036, 6400, 48] and not any(nodes[7:])
        # Starting with the known gated low bit accelerates only the upper run.
        upper = run_output([*cmd, "core", "11", "--single=4"])
        line = next(line for line in upper.splitlines() if line.startswith("WITNESS "))
        schedule = [tuple(map(int, token.split(","))) for token in line.split()[1:]]
        assert len(schedule) == 11
        check_schedule(schedule)
    print("Both lower-bound verifiers and the newly synthesized upper witness passed.")
