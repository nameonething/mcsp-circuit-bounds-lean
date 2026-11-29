"""Confirm the seven-free absorbing-profile floors using the five-input cofactor census."""

from collections import Counter
from pathlib import Path
import sys

baseline_dir = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(baseline_dir))
from mux_deletion import run, submasks

lower, _ = run(baseline_dir / 'mux_two_eight.tsv', None, False)
values = {}
for profile in range(128):
    values[profile] = max(
        lower[free, fixed] + 2 * (7 - free.bit_count())
        - ((fixed ^ profile) & (127 ^ free)).bit_count()
        for free in submasks(127) if 2 <= free.bit_count() <= 6
        for fixed in submasks(127 ^ free)
    )

histogram = dict(sorted(Counter(values.values()).items()))
survivors = [profile for profile, score in values.items() if score == 17]
print('Lower-bound histogram', histogram)
print('Seventeen-gate profiles', survivors)
assert histogram == {17: 4, 18: 64, 19: 60}
assert survivors == [0, 15, 51, 85]
