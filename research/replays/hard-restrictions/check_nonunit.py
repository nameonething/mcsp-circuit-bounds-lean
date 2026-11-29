"""Independent suffix enumeration for every nonunit translation at N=16.

Run with no argument for all 18 moduli, or pass one decimal modulus, e.g. 131.
A comparison with the included CSV is applied only after a branch is exhausted.
"""

import csv
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def moduli():
    return [f for f in range(129, 256, 2) if all(remainder(f, d) for d in range(3, 16, 2))]


def field(modulus):
    def mul(a, b):
        v = 0
        for i in range(7):
            if (b >> i) & 1:
                v ^= a << i
        return remainder(v, modulus)

    table = [[mul(u, v) for v in range(128)] for u in range(128)]
    assert all(len(set(row)) == 128 for row in table[1:])
    return table


class Suffix:
    def __init__(self):
        self.lowest = 10
        n = 16
        ordered = list(combinations(range(n), 4))
        full = (1 << len(ordered)) - 1
        old = [sum(1 << j for j, pattern in enumerate(ordered) if i in pattern) for i in range(n)]
        self.full = full
        self.read = {}
        self.rows = defaultdict(list)
        for u in range(self.lowest, n):
            codes = self.read[u] = {}
            for size in (2, 3):
                for row in combinations((i for i in range(n) if i != u), size):
                    high = sum(1 << i for i in row if i > u)
                    below = tuple(i for i in row if self.lowest <= i < u)
                    if size == 2:
                        types = (full ^ old[u]) & (old[row[0]] ^ old[row[1]])
                    else:
                        types = old[u] & (full ^ (old[row[0]] | old[row[1]] | old[row[2]]))
                    words = [i + 1 for i in row] + [0] * (3 - size)
                    code = words[0] | words[1] << 7 | words[2] << 14
                    codes[code] = high, below, types
                    self.rows[u, high].append((words, below, types))

    def scan(self, table, c):
        bottom = 3 * self.lowest
        powers = [1]
        for i in range(48 - bottom):
            powers.append(table[c][powers[-1]])
        impact = {}
        for i in range(bottom, 48):
            parts = [(powers[i - j], 7 * (j - bottom)) for j in range(bottom, i + 1) if j & i == j]
            impact[i] = [sum(table[w][p] << loc for p, loc in parts) for w in range(17)]
        grouped = {}
        for (u, high), choices in self.rows.items():
            t0, t1, t2 = (impact[3 * u + j] for j in range(3))
            grouped[u, high] = [(t0[words[0]] ^ t1[words[1]] ^ t2[words[2]], low, types) for words, low, types in choices]
        need_a, need_b = [0] * 16, [0] * 16
        nodes = [0] * 16

        def go(u, tail, old_a, old_b):
            nodes[u] += 1
            if u < self.lowest:
                # Such a state would invalidate this short exclusion certificate.
                return
            p = 21 * (u - self.lowest)
            outputs = self.read[u]
            for delta, low_a, type_a in grouped.get((u, need_a[u]), ()):
                new_tail = tail ^ delta
                b = outputs.get((new_tail >> p) & 0x1fffff)
                if b is None:
                    continue
                high_b, low_b, type_b = b
                if high_b != need_b[u]:
                    continue
                a_dom, b_dom = old_a & type_a, old_b & type_b
                if not a_dom or not b_dom:
                    continue
                bit = 1 << u
                for v in low_a:
                    need_a[v] ^= bit
                for v in low_b:
                    need_b[v] ^= bit
                go(u - 1, new_tail, a_dom, b_dom)
                for v in low_b:
                    need_b[v] ^= bit
                for v in low_a:
                    need_a[v] ^= bit

        go(15, 0, self.full, self.full)
        assert nodes[self.lowest - 1] == 0
        return sum(nodes), min(i for i, count in enumerate(nodes) if count)


if __name__ == '__main__':
    supported = moduli()
    assert len(supported) == 18
    selected = [int(sys.argv[1])] if len(sys.argv) > 1 else supported
    assert set(selected) <= set(supported)
    with Path(__file__).with_name('all-shifts.csv').open(encoding='ascii', newline='') as f:
        native = {(int(row['modulus']), int(row['shift'])): (int(row['nodes']), int(row['lowest_pending_row'])) for row in csv.DictReader(f)}
    suffix = Suffix()
    histogram = Counter()
    for f in selected:
        table = field(f)
        for c in range(2, 128):
            nodes, lowest = suffix.scan(table, c)
            assert native[f, c] == (nodes, lowest)
            histogram[lowest] += 1
        print(f'Modulus {f}: 126 nonunit shifts excluded, node for node.', flush=True)
    print(f'{sum(histogram.values())} nonunit tests. Lowest pending row histogram {dict(sorted(histogram.items()))}.')
