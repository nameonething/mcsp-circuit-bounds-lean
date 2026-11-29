"""Replay 16-vertex signed rigidity. Python alone suffices; --native reruns the separate C# search."""

import argparse
import csv
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from check_nonunit import moduli


HERE = Path(__file__).resolve().parent


def native_replay():
    windows = os.name == 'nt'
    compiler = shutil.which('csc') or shutil.which('mcs')
    if not compiler and windows:
        for name in ('Framework64', 'Framework'):
            candidate = Path(os.environ['WINDIR']) / 'Microsoft.NET' / name / 'v4.0.30319' / 'csc.exe'
            if candidate.exists():
                compiler = str(candidate)
                break
    if not compiler:
        raise SystemExit('Optional native pass requires csc or mcs. The default replay uses Python alone.')
    with (HERE / 'all-shifts.csv').open(encoding='ascii', newline='') as f:
        expected = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
    with tempfile.TemporaryDirectory() as scratch:
        exe = Path(scratch) / 'SearchShifts.exe'
        if Path(compiler).stem.lower() == 'mcs':
            args = [compiler, '-optimize+', '-out:' + str(exe), str(HERE / 'SearchShifts.cs')]
        else:
            args = [compiler, '/nologo', '/optimize+', '/out:' + str(exe), str(HERE / 'SearchShifts.cs')]
        subprocess.run(args, check=True, cwd=scratch)
        prefix = [str(exe)] if windows else ['mono', str(exe)]
        actual = []
        for f in moduli():
            run = subprocess.run(prefix + [str(f), '1', '127'], capture_output=True, text=True, check=True, cwd=scratch)
            actual.extend(tuple(map(int, line.split(','))) for line in run.stdout.splitlines())
        assert actual == expected and len(actual) == 2286 and all(row[-1] == 0 for row in actual)
        print('Native replay independently regenerated all 2,286 CSV rows.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native', action='store_true')
    args = parser.parse_args()
    for script in ('check16.py', 'check_nonunit.py', 'check_zero_planes.py'):
        subprocess.run([sys.executable, '-B', str(HERE / script)], cwd=HERE, check=True)
    if args.native:
        native_replay()
    print('All first-order checks passed.', flush=True)
