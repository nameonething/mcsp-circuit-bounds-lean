"""Portable finite replay. Native gate-list generation is a separate command."""
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent
def run(name,*args):
    file=root/name
    print(name,flush=True)
    subprocess.run([sys.executable,'-B',str(file),*map(str,args)],cwd=file.parent,check=True)

run('masked_keys/check_masked_key_lists.py')
run('masked_keys/check_nearby_covers.py')
run('masked_keys/check_balanced_mask_grid.py')
run('masked_keys/check_record_simulation.py')
run('parity_clauses/check_parity_clause_extraction.py')
run('lookup/cofactor_lookup.py','--verify')
run('small_free/verify_small_profiles.py')
run('small_free/independent/check_clamp.py')
mux=root/'multiplexer'
records={}
for n in ('four','five'):
    records[n]=[mux/(f'mux-{n}-k{k}-'+('fast.txt' if k==2 else 'nets.txt')) for k in range(3)]
run('multiplexer/mux-check-reader-records.py',*records['four'],*records['five'])
run('multiplexer/mux-check-bad-restore.py',1,*records['four'])
run('multiplexer/mux-check-bad-restore.py',2,*records['five'])
run('multiplexer/mux-regular-orbits.py',*records['four'])
run('multiplexer/audit/relax_restoration.py',mux)
run('multiplexer/audit/verify_double_read.py',mux)
run('multiplexer/audit/verify_small_upper.py')
print('All three companion checks passed.',flush=True)
