"""Verify a systematic Golay XOR encoder and membership circuit on all 2^24 rows."""

import argparse
import json
from collections import Counter
from pathlib import Path


POLYNOMIAL = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))


def encode_polynomial(message):
    result = 0
    for j in range(12):
        if message >> j & 1:
            result ^= POLYNOMIAL << j
    return result | ((result.bit_count() & 1) << 23)


def integer_masks(start, gates):
    values = start[:]
    for left, right in gates:
        assert 0 <= left < len(values) and 0 <= right < len(values)
        values.append(values[left] ^ values[right])
    return values


def compile_membership(cert):
    code = [encode_polynomial(1 << i) for i in range(12)]
    columns = [sum(((row >> i) & 1) << j for j, row in enumerate(code)) for i in range(24)]
    basis = cert["basis"]
    gates = cert["gates"]
    outputs = cert["outputs"]
    assert len(basis) == len(set(basis)) == 12 and len(outputs) == 24
    symbolic = integer_masks(basis, gates)
    assert [symbolic[i] for i in outputs] == columns

    if all(value in columns for value in basis):
        taps = [columns.index(v) for v in basis]
        circuit = []
        encoder_wires = taps[:]
        for left, right in gates:
            circuit.append(("XOR", encoder_wires[left], encoder_wires[right]))
            encoder_wires.append(23 + len(circuit))
        checks = []
        for coord, out in enumerate(outputs):
            if coord not in taps:
                circuit.append(("XNOR", coord, encoder_wires[out]))
                checks.append(23 + len(circuit))
    else:
        # Transpose a nonsystematic encoder. The extended Golay code is self-dual.
        assert all((r & s).bit_count() % 2 == 0 for r in code for s in code)
        circuit, checks = [], []
        contributions = [[] for _ in symbolic]
        for coord, wire in enumerate(outputs):
            contributions[wire].append(coord)
        for wire in reversed(range(len(symbolic))):
            uses = contributions[wire]
            assert uses, "dead encoder gate or input"
            acc = uses[0]
            for other in uses[1:]:
                circuit.append(("XOR", acc, other))
                acc = 23 + len(circuit)
            if wire >= 12:
                left, right = gates[wire - 12]
                contributions[left].append(acc)
                contributions[right].append(acc)
            else:
                checks.append(~acc)
    assert len(checks) == 12
    acc = checks[0]
    for wire in checks[1:]:
        circuit.append(("AND", acc, wire))
        acc = 23 + len(circuit)
    return circuit


def input_words(n):
    bits = 1 << n
    full = (1 << bits) - 1
    words = []
    for i in range(n):
        run = 1 << i
        pattern = ((1 << run) - 1) << run
        words.append(pattern * (full // ((1 << (2 * run)) - 1)))
    return full, words


def verify(cert):
    circuit = compile_membership(cert)
    code = sorted(encode_polynomial(i) for i in range(4096))
    assert len(set(code)) == 4096
    distribution = Counter(x.bit_count() for x in code)
    assert distribution == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
    buckets = [0] * 256
    for x in code:
        buckets[x >> 16] |= 1 << (x & 65535)
    full, slow = input_words(16)
    for hi, expected in enumerate(buckets):
        signals = slow + [full if hi >> j & 1 else 0 for j in range(8)]
        def read(index):
            return signals[index] if index >= 0 else full ^ signals[~index]
        for op, left, right in circuit:
            a, b = read(left), read(right)
            if op == "AND":
                value = a & b
            elif op == "XNOR":
                value = full ^ a ^ b
            else:
                assert op == "XOR"
                value = a ^ b
            signals.append(value)
        assert signals[-1] == expected, hi
    print(f"{len(cert['gates'])} encoder XORs, membership {len(circuit)} gates {dict(Counter(g[0] for g in circuit))}")
    print("All 16,777,216 rows checked, accepted exactly the 4,096 specified polynomial words.")
    return circuit


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", nargs="?", default=str(Path(__file__).with_name("golay_encoder.json")))
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    result = verify(json.loads(Path(args.certificate).read_text()))
    if args.emit:
        args.emit.write_text(json.dumps(result, indent=2))
