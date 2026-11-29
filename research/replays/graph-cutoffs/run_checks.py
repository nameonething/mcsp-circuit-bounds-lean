"""Replay the finite checks. Stock Python 3.10+ is sufficient for the default run."""

import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
SCRIPTS = [
    ('Square-root graph family', 'ordinary-forward/check_probe_family.py'),
    ('Sparse polynomial evaluation', 'square-root-followup/check_sparse.py'),
    ('Endpoint circuit minimum', 'endpoint-exact/verify_endpoint.py'),
    ('Static nonlinear training', 'nonlinear-phase2/check_static_obstruction.py'),
    ('Adaptive representatives', 'square-root-followup/check_representatives.py'),
    ('Sparse prime-field columns', 'nonlinear-phase2/check_sparse_prime.py'),
    ('Dense repeated prime-field columns', 'square-root-followup/check_repeated_columns.py'),
    ('Physical Walsh dictionary and common map', 'nonlinear-phase2/check_physical_parities.py'),
    ('Normalized disjunction re-encoding', 'square-root-followup/check_disjunction.py'),
    ('Subgroup-search foundation', 'nonlinear-next/check_signed_spans.py'),
    ('Aperiodic sumset foundation', 'nonlinear-next/check_aperiodic_stabilizer.py'),
]


def run(script):
    if not script.is_file():
        raise FileNotFoundError(script)
    completed = subprocess.run([sys.executable, '-B', str(script)], cwd=script.parent,
                               env={**os.environ, 'PYTHONIOENCODING': 'utf-8'},
                               stdout=subprocess.PIPE, text=True, encoding='utf-8', check=True)
    return re.sub(r', [\d.]+ s\.(?=\n)', '.', completed.stdout.rstrip() + '\n')


if __name__ == '__main__':
    root = ROOT if (ROOT / 'ordinary-forward').is_dir() else ROOT.parent
    for label, relative in SCRIPTS:
        print(f'\n{label}\n' + '-' * len(label), flush=True)
        print(run(root / relative), end='', flush=True)
    print(f'\nAll {len(SCRIPTS)} programs passed.')
