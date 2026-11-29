"""Independently check singleton restoration on all 512 inputs of each six-data circuit."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys


ROW = (1 << 64) - 1
FULL = (1 << 512) - 1
ROW_MASKS = tuple(ROW << (64 * i) for i in range(8))
DATA = tuple(sum(sum(((x >> j) & 1) << x for x in range(64)) << (64*s) for s in range(8)) for j in range(6))
SELECTORS = tuple(sum(ROW_MASKS[s] for s in range(8) if (s >> j) & 1) for j in range(3))
CONST = 12


def subsets(mask):
    while mask:
        yield mask
        mask = (mask-1) & mask


def restore(raw, first, second, first_baseline, second_baseline, root, group, free, guards):
    raw_start, guard_start = 5, 2*len(raw)
    output_socket = guard_start+8
    slots = {2*g+t: arg for g,pair in enumerate(raw) for t,arg in enumerate(pair)}
    data_rows = [i for i in range(8) if free >> i & 1]
    assert len(data_rows) == 6 and group.bit_count() == 3
    for i in data_rows:
        slots[guard_start+i] = guards[i]
    slots[output_socket] = 2*root
    wires = (*range(raw_start+len(raw)),CONST)
    outgoing = {w: sum(1 << socket for socket, value in slots.items() if value//2 == w) for w in wires}
    inputs = dict(zip((i for i in range(5) if i not in (first,second)),SELECTORS))
    inputs[CONST] = 0

    def compute(invert, capture=False):
        def read(socket):
            wire, phase = divmod(slots[socket], 2)
            phase ^= (invert >> socket) & 1
            return evaluate(wire) ^ (FULL if phase else 0)

        @cache
        def evaluate(wire):
            if wire in inputs:
                return inputs[wire]
            if wire in (first,second):
                word = 0
                is_first = wire == first
                for j,i in enumerate(data_rows):
                    if bool(group >> i & 1) == is_first:
                        word |= DATA[j] & read(guard_start+i)
                return word ^ (FULL if (first_baseline if is_first else second_baseline) else 0)
            index = 2*(wire-raw_start)
            return read(index) & read(index+1)

        output = read(output_socket)
        return (output, {w:evaluate(w) for w in wires}) if capture else output

    baseline, wire_values = compute(0, True)
    for s,row in enumerate(ROW_MASKS):
        expected = DATA[data_rows.index(s)] if s in data_rows else 0
        assert (row & (baseline ^ expected)) in (0,row)
    missing = {ROW_MASKS[i]:i for i in range(8) if i not in data_rows}
    supported = set()
    for v in wires:
        for cut in subsets(outgoing[v]):
            influence = baseline ^ compute(cut)
            for carrier in (wire_values[v], FULL ^ wire_values[v]):
                effect = influence & carrier
                if not any((effect & row) == row for row in missing):
                    continue
                for w in wire_values.values():
                    for guard in (w, FULL ^ w):
                        result = effect & guard
                        if result in missing:
                            supported.add(missing[result])
    return supported


def decode(rec):
    raw = list(zip(rec[0:12:2],rec[1:12:2]))
    return (raw, *rec[12:19], rec[19:27])


def run():
    if sys.argv[1] == 'known21':
        raw = [(1,3),(0,3),(1,2),(0,2),(6,5),(8,4),(19,21)]
        found = restore(raw,3,4,0,0,11,7,119,[2*(5+(i&3)) for i in range(8)])
        print('Restorable missing addresses', sorted(found))
        assert found == {3,7}
        return
    records = Path(sys.argv[1]).read_bytes()
    assert len(records)%27 == 0
    counts = Counter(len(restore(*decode(records[i:i+27]))) for i in range(0,len(records),27))
    print('Cofactor records', len(records)//27)
    print('Number of individually restorable addresses and record counts', sorted(counts.items()))
    assert counts[2] == 0


if __name__ == '__main__':
    run()
