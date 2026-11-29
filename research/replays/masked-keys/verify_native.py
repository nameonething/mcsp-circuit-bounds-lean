"""Regenerate every stage of the eight-data multiplexer restriction spectrum."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent
folder=root/'multiplexer'
for name in ('verify_twenty.py','verify_six.py','verify_nineteen.py','verify_five_readers.py'):
    print(name,flush=True)
    subprocess.run([sys.executable,'-B',str(folder/name)],cwd=folder,check=True)
path = root/'four_free'/'replay_four.py'
print(path.name,flush=True)
subprocess.run([sys.executable,'-B',str(path)],cwd=path.parent,check=True)
path = root/'small_free'/'replay_small_bounds.py'
print(path.name,flush=True)
with TemporaryDirectory() as generated:
    subprocess.run([sys.executable,'-B',str(path),generated],cwd=path.parent,check=True)
print('All native circuit census stages passed.',flush=True)
