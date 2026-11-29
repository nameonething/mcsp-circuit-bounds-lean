"""Generate the allowed baseline and free-address pairs for the six-data lower bound."""
from pathlib import Path
import sys

base = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
sys.path.insert(0, str(base))
from mux_deletion import run, submasks

lower, _ = run(base / 'mux_two_eight.tsv', None, False)
words = bytearray(65536)
for free in range(256):
    if free.bit_count() != 6:
        continue
    for truth in range(256):
        inherited = truth & ~free
        score = max(
            lower[sub, inherited | fixed] + 2 * (6 - sub.bit_count())
            - ((truth ^ fixed) & (free ^ sub)).bit_count()
            for sub in submasks(free) if 2 <= sub.bit_count() < 6
            for fixed in submasks(free ^ sub)
        )
        if score <= 15:
            words[(truth << 8) | free] = 1
assert sum(words) == 400
out.write_bytes(words)
print('Allowed baseline and free-address pairs', sum(words))
