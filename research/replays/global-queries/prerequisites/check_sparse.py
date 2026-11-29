"""Check sparse field-polynomial compilation against direct evaluation, bit by bit."""

from itertools import combinations
from math import isqrt
from random import Random


def reduce_polynomial(value, modulus):
    while value.bit_length() >= modulus.bit_length():
        value ^= modulus << (value.bit_length() - modulus.bit_length())
    return value


def field_product(left, right, modulus):
    result = 0
    while right:
        if right & 1:
            result ^= left
        left <<= 1
        right >>= 1
    return reduce_polynomial(result, modulus)


def raw_karatsuba_tensor(bits):
    """Each term (a,b,c) contributes c * parity(a & x) * parity(b & y)."""
    if bits == 1:
        return [(1, 1, 1)]
    half = bits // 2
    result = []
    for a, b, c in raw_karatsuba_tensor(half):
        result.append((a, b, c ^ (c << half)))
        result.append((a << half, b << half, (c << half) ^ (c << (2 * half))))
        result.append((a ^ (a << half), b ^ (b << half), c << half))
    return result


def parity(mask):
    return mask.bit_count() & 1


def tensor_product(left, right, tensor):
    result = 0
    for a, b, c in tensor:
        if parity(a & left) and parity(b & right):
            result ^= c
    return result


def pooled_xors(row_masks, input_bits, block_width, chunk_size):
    blocks = []
    for start in range(0, len(input_bits), block_width):
        length = min(block_width, len(input_bits) - start)
        values = {0: 0}
        for size in range(1, min(length, chunk_size) + 1):
            for group in combinations(range(length), size):
                last = group[-1]
                mask = sum(1 << j for j in group)
                values[mask] = values[mask ^ (1 << last)] ^ input_bits[start + last]
        blocks.append((start, length, values))
    results = []
    for mask in row_masks:
        row_value = 0
        for start, length, lookup in blocks:
            remaining = (mask >> start) & ((1 << length) - 1)
            while remaining:
                chunk = 0
                for _ in range(min(remaining.bit_count(), chunk_size)):
                    lowest = remaining & -remaining
                    remaining ^= lowest
                    chunk |= lowest
                row_value ^= lookup[chunk]
        results.append(row_value)
    return results


def compile_rows(coefficients, tensor):
    width = isqrt(len(coefficients) - 1) + 1
    rows = [coefficients[i:i + width] for i in range(0, len(coefficients), width)]
    layers = []
    for a, b, c in tensor:
        masks = [sum(parity(a & value) << j for j, value in enumerate(row)) for row in rows]
        assert sum(mask.bit_count() for mask in masks) <= sum(value != 0 for value in coefficients)
        layers.append((b, c, masks))
    return width, len(rows), layers


def evaluate_compiled(compiled, x, modulus, block_width, chunk_size):
    width, height, layers = compiled
    powers = [1]
    for _ in range(width):
        powers.append(field_product(powers[-1], x, modulus))
    row_outputs = [0] * height
    for b, c, masks in layers:
        input_bits = [parity(b & value) for value in powers[:width]]
        for i, bit in enumerate(pooled_xors(masks, input_bits, block_width, chunk_size)):
            if bit:
                row_outputs[i] ^= c
    result = 0
    for value in reversed(row_outputs):
        result = field_product(result, powers[width], modulus) ^ value
    return result


def horner(coefficients, x, modulus):
    result = 0
    for value in reversed(coefficients):
        result = field_product(result, x, modulus) ^ value
    return result


def sorted_rows(adjacency, permutation):
    rows = [None] * len(adjacency)
    for source, neighbors in enumerate(adjacency):
        translated = sorted(permutation[v] + 1 for v in neighbors)
        rows[permutation[source]] = tuple(translated + [0] * (3 - len(translated)))
    return rows


def main():
    rng = Random(23149)
    products = polys = scalar_cells = matrix_rows = relabelings = 0
    for bits, modulus in [(1, 0b11), (2, 0b111), (4, 0b10011)]:
        order = 1 << bits
        tensor = [(a, b, reduce_polynomial(c, modulus)) for a, b, c in raw_karatsuba_tensor(bits)]
        for left in range(order):
            for right in range(order):
                assert tensor_product(left, right, tensor) == field_product(left, right, modulus)
                products += 1
        for length in [1, 2, 7, 16, 23, 37, 64]:
            for weight in sorted({0, 1, length // 3, length // 2, length}):
                coefficients = [0] * length
                for slot in rng.sample(range(length), weight):
                    coefficients[slot] = rng.randrange(1, order)
                compiled = compile_rows(coefficients, tensor)
                for x in range(order):
                    result = evaluate_compiled(compiled, x, modulus, 2 + x % 4, 1 + x % 3)
                    direct = horner(coefficients, x, modulus)
                    for z in range(order):
                        assert parity(result & z) == parity(direct & z)
                        scalar_cells += 1
                polys += 1
    for width in range(1, 13):
        rows = list(range(1 << width))
        for block_width, chunk_size in [(2, 1), (4, 2), (7, 3)]:
            value = rng.randrange(1 << width)
            inputs = [(value >> j) & 1 for j in range(width)]
            assert pooled_xors(rows, inputs, block_width, chunk_size) == [parity(row & value) for row in rows]
            matrix_rows += len(rows)
    for order in range(8, 34, 2):
        adjacency = [{(v - 1) % order, (v + 1) % order, (v + order // 2) % order} for v in range(order)]
        identity = list(range(order))
        before = sorted_rows(adjacency, identity)
        for _ in range(30):
            permutation = identity.copy()
            moving = rng.sample(identity, rng.randrange(order + 1))
            after = rng.sample(moving, len(moving))
            for v, w in zip(moving, after):
                permutation[v] = w
            rows = sorted_rows(adjacency, permutation)
            moved = sum(x != y for x, y in zip(identity, permutation))
            changed = sum(row != other for row, other in zip(before, rows))
            words = sum(x != y for row, other in zip(before, rows) for x, y in zip(row, other))
            assert words <= 3 * changed and changed <= 4 * moved
            relabelings += 1
    print(f'{products} exact field products; {polys} polynomial arrays; {scalar_cells} scalar cells')
    print(f'{matrix_rows} pooled binary row evaluations; {relabelings} cubic relabelings')


if __name__ == '__main__':
    main()
