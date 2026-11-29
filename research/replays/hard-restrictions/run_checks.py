"""Verify a fresh proof bundle and reproduce all of its default finite checks."""

from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PROGRAMS = ('check_hard_no.py', 'check_grammar.py', 'check_pascal.py', 'replay_first_order.py',
            'symmetric_recovery.py', 'check_asymmetric_layers.py', 'alternating_recovery.py',
            'check_edge_incidence.py', 'check_budget_classes.py')


def verify_manifest():
    manifest = HERE/'SHA256SUMS.txt'
    if not manifest.is_file():
        return
    items = set()
    for entry in manifest.read_text(encoding='ascii').splitlines():
        expected,name = entry.split('  ',1)
        path = HERE/name
        if path.parent != HERE or not path.is_file() or sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f'File digest mismatch for {name}')
        items.add(name)
    actual = {p.name for p in HERE.iterdir() if p.is_file() and p != manifest}
    if actual != items:
        raise ValueError('File manifest and archive contents differ')


def main():
    verify_manifest()
    for name in PROGRAMS:
        print(f'[{name}]',flush=True)
        run = subprocess.run([sys.executable,'-B',str(HERE/name)], cwd=HERE,
                             env={**os.environ,'PYTHONIOENCODING':'utf-8'}, capture_output=True,encoding='utf-8')
        if run.returncode:
            raise RuntimeError(run.stdout+'\n'+run.stderr)
        print(run.stdout.rstrip(),flush=True)
    print('All nine default program groups passed.',flush=True)


if __name__=='__main__':
    main()
