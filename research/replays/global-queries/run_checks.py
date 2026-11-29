"""Verify the supplied hashes, then run all standalone finite proof controls."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PROGRAMS = [
    'check_global_rows.py', 'check_feedback.py', 'check_interfaces.py',
    'check_relations.py', 'check_selector_product.py', 'check_cubic_paths.py',
    'check_triangle_ratio.py', 'check_cubic_triangles.py',
    'prerequisites/check_sparse.py', 'prerequisites/check_modular_lifts.py',
]


def run(program):
    path = HERE / program
    result = subprocess.run([sys.executable, '-B', str(path)], cwd=path.parent,
                            env={**os.environ, 'PYTHONIOENCODING': 'utf-8'},
                            capture_output=True, encoding='utf-8')
    if result.returncode:
        raise RuntimeError(f'{program} failed\n{result.stdout}\n{result.stderr}')
    return f'[{program}]\n{result.stdout.rstrip()}\n'


def main():
    manifest = HERE / 'SHA256SUMS.txt'
    if manifest.exists():
        for line in manifest.read_text(encoding='utf-8').splitlines():
            expected, name = line.split('  ', 1)
            path = HERE / name
            assert sha256(path.read_bytes()).hexdigest() == expected, name
    with ThreadPoolExecutor(max_workers=4) as pool:
        for report in pool.map(run, PROGRAMS):
            print(report)
    print(f'All {len(PROGRAMS)} programs passed.')


if __name__ == '__main__':
    main()
