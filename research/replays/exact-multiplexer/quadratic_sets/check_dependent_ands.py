"""Exhaustive certificates on fixed finite circuits with dense matrix dependencies."""

from itertools import product
from random import Random


def linear(mask, basis):
    ans = 0
    for i, word in enumerate(basis):
        if (mask >> i) & 1:
            ans ^= word
    return ans


def inverse(rows):
    size = len(rows)
    matrix = [row | (1 << (size + i)) for i, row in enumerate(rows)]
    for col in range(size):
        pivot = next((i for i in range(col, size) if (matrix[i] >> col) & 1), None)
        if pivot is None:
            return None
        matrix[pivot], matrix[col] = matrix[col], matrix[pivot]
        for i in range(size):
            if i != col and (matrix[i] >> col) & 1:
                matrix[i] ^= matrix[col]
    return [row >> size for row in matrix]


def check_instance(n, transform, rng):
    r = len(transform)
    inv = inverse(transform)
    assert inv is not None
    size = 1 << n
    full = (1 << size) - 1
    inputs = [full] + [sum(((x >> j) & 1) << x for x in range(size)) for j in range(n)]
    affine = {linear(m, inputs) for m in range(1 << (n + 1))}
    pre = []
    for i in range(3):
        pre.append((rng.randrange(1 << (n + 1 + i)), rng.randrange(1 << (n + 1 + i))))
    prefix_size = len(inputs) + len(pre)
    producers = [(rng.randrange(1 << prefix_size), rng.randrange(1 << prefix_size))
                 for _ in range(r)]
    offsets = [rng.randrange(1 << prefix_size) for _ in range(r)]
    other = [rng.randrange(1 << (prefix_size + r + i)) for i in range(r)]
    tail_size = prefix_size + 2 * r
    output_forms = [rng.randrange(1 << tail_size) for _ in range(3)]

    def final_output(wires):
        a, b, c = (linear(mask, wires) for mask in output_forms)
        return (a & b) ^ c

    exact = inputs.copy()
    for a, b in pre:
        exact.append(linear(a, exact) & linear(b, exact))
    true_prefix = exact.copy()
    values = [(linear(a, true_prefix) & linear(b, true_prefix)) for a, b in producers]
    exact.extend(values)
    for i in range(r):
        factor = linear(offsets[i], true_prefix) ^ linear(transform[i], values)
        exact.append(factor & linear(other[i], exact))
    truth = final_output(exact)

    coverage = [0] * size
    for corner, b1, b2, sigmas, value in product(range(4), range(2), range(2),
                                                 range(1 << r), range(2)):
        wires = inputs.copy()
        a, b = (linear(mask, wires) for mask in pre[0])
        ca, cb = corner & 1, corner >> 1
        mismatch = (a ^ ((1 ^ ca) * full)) & (b ^ ((1 ^ cb) * full))
        keep = full ^ mismatch
        wires.append((a & b) ^ mismatch)
        required = []
        for bit, gate in zip((b1, b2), pre[1:]):
            a, b = (linear(mask, wires) for mask in gate)
            required.append(full ^ a ^ bit * full)
            wires.append(bit * b)
        keep &= required[0] & required[1]
        assert set(wires) <= affine
        prefix = wires.copy()
        rhs = [linear(offsets[i], prefix) ^ (((sigmas >> i) & 1) * full) for i in range(r)]
        replacements = [linear(row, rhs) for row in inv]
        for (a, b), replacement in zip(producers, replacements):
            keep &= full ^ (linear(a, prefix) & linear(b, prefix)) ^ replacement
        wires += replacements
        for i in range(r):
            assert (linear(offsets[i], prefix) ^ linear(transform[i], replacements)
                    == ((sigmas >> i) & 1) * full)
            wires.append(((sigmas >> i) & 1) * linear(other[i], wires))
        assert set(wires) <= affine
        keep &= full ^ final_output(wires) ^ value * full
        assert keep & (truth ^ value * full) == 0
        for x in range(size):
            if (keep >> x) & 1:
                coverage[x] += 1
    assert coverage == [3] * size
    return (1 << r) * 32, size


def main():
    rng = Random(0)
    circuits = tests = rows = 0
    for r in (1, 2, 3):
        matrices = [m for m in product(range(1 << r), repeat=r) if inverse(m) is not None]
        for m in matrices:
            count, points = check_instance(3 + (r > 1), m, rng)
            tests += count
            circuits += 1
            rows += points
    print(f"{circuits} circuits, using every invertible matrix of orders 1, 2, and 3")
    print(f"{tests:,} certificates with exact monochromaticity and {rows:,} input coverages")


if __name__ == "__main__":
    main()
