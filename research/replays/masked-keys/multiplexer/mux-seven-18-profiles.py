"""Write the baseline/free-mask test for an eighteen-gate, seven-free multiplexer."""
from pathlib import Path
import sys

base = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(base))
from mux_deletion import run, submasks


def main():
    lower, _ = run(base / "mux_two_eight.tsv", base / "mux_three_nine.tsv", False)
    table = bytearray(65536)
    for free in range(256):
        if free.bit_count() != 7:
            continue
        for baseline in range(256):
            inherited = baseline & ~free
            score = max(
                lower[sub, inherited | fixed] + 2 * (7 - sub.bit_count())
                - ((baseline ^ fixed) & (free ^ sub)).bit_count()
                for sub in submasks(free) if 2 <= sub.bit_count() < 7
                for fixed in submasks(free ^ sub)
            )
            if score <= 18:
                table[(baseline << 8) | free] = 1
    assert sum(table) == 1088
    Path(sys.argv[2]).write_bytes(table)
    print("Allowed seven-data baseline and free-address pairs", sum(table))
    if len(sys.argv) > 3:
        control = bytearray(65536)
        control[(87 << 8) | 122] = 1
        Path(sys.argv[3]).write_bytes(control)


if __name__ == "__main__":
    main()
