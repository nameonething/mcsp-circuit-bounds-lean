"""Regenerate the ten finite quadratic DIMACS instances and check their LRAT proofs."""

import argparse
import hashlib
import importlib.util
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
QUADRATIC = HERE / 'generators' / 'quadratic'
SIXBIT = HERE / 'generators' / 'sixbit'
TOOLCHAIN = 'leanprover/lean4:v4.36.0'
CHECKER_SHA256 = '54ef115b269ef78de5caedcf548fef0d53c570ad71904e6104c10a096cb04682'
EXPECTED = {
    'four-disperse': [(1139, 124), (1139, 392)],
    'five-disperse': [(3092, 3812), (3092, 2391)],
    'five-count-two': [(3092, 14818), (3092, 14939)],
    'relations': [(1399, 13366), (1399, 15233)],
    'one-exception': [(4192, 26831), (4192, 28204)],
}


def digest(content):
    return hashlib.sha256(content).hexdigest()


def verify_manifest():
    entries = {}
    for line in (HERE / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        expected, relative = line.split('  ', 1)
        if relative in entries or Path(relative).is_absolute() or '..' in Path(relative).parts:
            raise ValueError(f'invalid manifest path: {relative}')
        source = HERE / relative
        raw = source.read_bytes()
        # Git checkouts can translate text line endings. LRAT payloads retain exact archive bytes.
        if source.suffix != '.lrat':
            raw = raw.replace(b'\r\n', b'\n')
        if digest(raw) != expected:
            raise ValueError(f'SHA-256 mismatch: {relative}')
        entries[relative] = expected
    wanted = {f'certificates/{family}.color{c}.lrat' for family in EXPECTED for c in (0, 1)}
    if {name for name in entries if name.endswith('.lrat')} != wanted:
        raise ValueError('certificate names differ from the five published pairs')


def project_directory(given):
    choices = [given.resolve()] if given else [HERE, *HERE.parents]
    for path in choices:
        pin = path / 'lean-toolchain'
        checker = path / 'scripts' / 'CheckMonographLRAT.lean'
        if pin.is_file() and checker.is_file():
            if pin.read_text(encoding='utf-8').strip() != TOOLCHAIN:
                raise ValueError(f'unexpected Lean toolchain pin in {pin}')
            if digest(checker.read_bytes().replace(b'\r\n', b'\n')) != CHECKER_SHA256:
                raise ValueError(f'Lean checker differs from the published source: {checker}')
            return path, checker
    raise FileNotFoundError('use --project-root to point to the checkout containing the Lean checker')


def load_source(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project-root', type=Path, help='repository root for the pinned Lean checker')
    args = parser.parse_args()
    verify_manifest()
    project, checker = project_directory(args.project_root)
    lake = shutil.which('lake')
    if lake is None:
        raise FileNotFoundError('lake is required; use the toolchain in lean-toolchain')

    def check(family, color, formula):
        proof = HERE / 'certificates' / f'{family}.color{color}.lrat'
        result = subprocess.run([lake, 'env', 'lean', '-DwarningAsError=true', '--run', str(checker),
                                 str(formula), str(proof)], cwd=project, text=True, encoding='utf-8',
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(f'{proof.name}:\n{result.stdout}')
        detail = re.fullmatch(r'UNSAT checked: (\d+) clauses, (\d+) proof actions', result.stdout.strip())
        if not detail or tuple(map(int, detail.groups())) != EXPECTED[family][color]:
            raise ValueError(f'unexpected checker result for {proof.name}: {result.stdout}')
        print(f'{proof.name}: {result.stdout.strip()}', flush=True)

    sys.path.insert(0, str(QUADRATIC))
    model = load_source('certified_examples', QUADRATIC / 'certified_examples.py')
    cube = load_source('verify_sixbit_lrat', SIXBIT / 'verify_sixbit_lrat.py')
    passed = []
    with TemporaryDirectory(prefix='monograph-lrat-') as temporary:
        directory = Path(temporary)
        for family, n, truth, count, threshold, deficient, masks in model.CASES:
            table = ''.join(str(truth >> i & 1) for i in range(1 << n))
            width = 1 + n + n * (n - 1) // 2
            packed = sum(mask << (j * width) for j, mask in enumerate(masks))
            explicit = model.direct_counts(n, len(masks), table, packed)
            if sum(explicit) < threshold - 1 or explicit[deficient] >= count:
                raise ValueError(f'{family}: the archived lower-threshold witness failed')
            for color in (0, 1):
                formula = directory / f'{family}.color{color}.cnf'
                with formula.open('w', encoding='ascii', newline='\n') as output:
                    model.build(n, n, threshold, count, table, color).write(output, 'finite counterexample replay')
                check(family, color, formula)
                passed.append((family, color))
        for minority, family in [(0, 'relations'), (1, 'one-exception')]:
            for color in (0, 1):
                formula = directory / f'{family}.color{color}.cnf'
                counts = cube.write_relations(formula, color, minority)
                if counts != (272, 2288 if minority else 0):
                    raise ValueError(f'{family}: unexpected relation counts {counts}')
                check(family, color, formula)
                passed.append((family, color))
    if sorted(passed) != sorted((family, c) for family in EXPECTED for c in (0, 1)):
        raise ValueError('the ten expected checks were not all completed')
    print('All ten regenerated DIMACS instances passed their LRAT checks.')


if __name__ == '__main__':
    main()
