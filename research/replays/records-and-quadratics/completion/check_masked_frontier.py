"""Exact finite checks of the encoding, transcript extraction and rounding lemmas."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def toeplitz(vector, diagonals, row_count, column_count):
    output = 0
    for row in range(row_count):
        charge = 0
        for column in range(column_count):
            index = column_count - 1 + row - column
            charge ^= (vector >> column) & (diagonals >> index) & 1
        output |= charge << row
    return output


def check_pairwise():
    cases = 0
    for rows in range(1, 4):
        for columns in range(1, 4):
            for first, second in combinations(range(1 << columns), 2):
                counts = Counter()
                for diagonal in range(1 << (rows + columns - 1)):
                    left = toeplitz(first, diagonal, rows, columns)
                    right = toeplitz(second, diagonal, rows, columns)
                    for offset in range(1 << rows):
                        counts[left ^ offset, right ^ offset] += 1
                assert len(counts) == 1 << (2 * rows)
                assert set(counts.values()) == {1 << (columns - 1)}
                cases += 1
    return cases


def base_response(raw, state):
    # Two pairwise-independent samples in a four-cell array.
    offset = state & 3
    column = (state >> 2) & 3
    selectors = state >> 4
    first = (raw >> offset) & selectors & 1
    second = (raw >> (offset ^ column)) & (selectors >> 1) & 1
    return first ^ second


def neighbors(state):
    x, y = divmod(state, 8)
    for sign in (1, -1):
        for shift in (0, 1):
            yield ((x + sign * (2 * y + shift)) % 8) * 8 + y
            yield x * 8 + (y + sign * (2 * x + shift)) % 8


def check_walk_bias():
    paths = 0
    for raw in range(1, 16):
        base = [base_response(raw, state) for state in range(64)]
        weight = raw.bit_count()
        # Both addresses are independent. Average the two selectors.
        assert Fraction(sum(base), 64) == (1 - (1 - Fraction(weight, 4)) ** 2) / 2
        walk_bias = 0
        misses = 0
        for s0 in range(64):
            for s1 in neighbors(s0):
                for s2 in neighbors(s1):
                    values = base[s0] | (base[s1] << 1) | (base[s2] << 2)
                    misses += values == 0
                    signed_sum = sum(
                        (-1) ** ((values & selection).bit_count() % 2)
                        for selection in range(8)
                    )
                    assert signed_sum == (8 if values == 0 else 0)
                    walk_bias += signed_sum
                    paths += 1
        assert walk_bias == 8 * misses
        mass = 1 - Fraction(sum(base), 64)
        assert Fraction(misses, 64 * 64) <= mass * (Fraction(9, 10) + mass / 10) ** 2
    return paths


def check_packing():
    # This complete orthogonal family permits checking the proof for every predictor.
    codewords = [
        sum(((point & message).bit_count() % 2) << point for point in range(8))
        for message in range(8)
    ]
    cases = 0
    for predictor in range(256):
        for a in (Fraction(1, 8), Fraction(1, 4), Fraction(3, 8)):
            candidates = [
                i for i, word in enumerate(codewords)
                if 1 - Fraction((word ^ predictor).bit_count(), 8) >= Fraction(1, 2) + a
            ]
            for distance in (1, 2, 3):
                chosen = []
                for candidate in candidates:
                    if all((candidate ^ previous).bit_count() >= distance for previous in chosen):
                        chosen.append(candidate)
                assert all(any((x ^ y).bit_count() < distance for y in chosen) for x in candidates)
                assert len(chosen) <= (1 - a * a) / (3 * a * a)
                cases += 1
    return cases


def check_noise_stability():
    cases = 0
    size = 8
    for truth in range(1 << size):
        signs = [1 - 2 * ((truth >> x) & 1) for x in range(size)]
        coeff = [
            sum(s * (-1) ** ((x & mask).bit_count() % 2) for x, s in enumerate(signs))
            for mask in range(size)
        ]
        degree = max(mask.bit_count() for mask in range(size) if coeff[mask])
        for numerator in (1, 2, 3):
            decay = Fraction(8 - 2 * numerator, 8)
            expectation = sum(
                weight ** 2 * decay ** mask.bit_count() for mask, weight in enumerate(coeff)
            ) / size ** 2
            exact = sum(
                signs[x] * signs[x ^ change] * numerator ** change.bit_count()
                * (8 - numerator) ** (3 - change.bit_count())
                for x, change in product(range(size), repeat=2)
            )
            assert expectation == Fraction(exact, size * 8 ** 3)
            assert expectation >= decay ** degree
            cases += 1
    return cases


def check_hamming_balls():
    cases = 0
    for bits in range(1, 8):
        for numerator in (1, 2, 3):
            probabilities = [
                numerator ** x.bit_count() * (8 - numerator) ** (bits - x.bit_count())
                for x in range(1 << bits)
            ]
            for radius in range(bits + 1):
                origin_mass = sum(prob for x, prob in enumerate(probabilities) if x.bit_count() <= radius)
                for center in range(1 << bits):
                    other_mass = sum(
                        prob for x, prob in enumerate(probabilities) if (x ^ center).bit_count() <= radius
                    )
                    assert other_mass <= origin_mass
                    cases += 1
    return cases


def check_private_decoders():
    random = Random(317)
    threshold = Fraction(1, 8)
    checked = 0
    for _ in range(360):
        alphabet = random.randrange(2, 5)
        table = [[random.randrange(alphabet) for _ in range(4)] for _ in range(4)]
        pads = [random.randrange(4) for _ in range(4)]
        hist = [Counter(table[z][clear ^ pads[z]] for z in range(4)) for clear in range(4)]
        flagged = set()
        for clear in range(4):
            for slot in range(2):
                other = clear ^ (1 << slot)
                event = {symbol for symbol in range(alphabet) if hist[clear][symbol] > hist[other][symbol]}
                difference = sum(hist[clear][symbol] - hist[other][symbol] for symbol in event)
                if Fraction(difference, 4) > 2 * threshold:
                    flagged.add(slot)
                double_success = 0
                for z in range(4):
                    true = table[z][clear ^ pads[z]] in event
                    false = table[z][other ^ pads[z]] in event
                    double_success += 1 + true - false
                assert Fraction(double_success, 8) == Fraction(1, 2) + Fraction(difference, 8)
        for policy in ("AND", "OR"):
            honest = (
                [(x, x.bit_count() % 2) for x in range(4)] if policy == "AND"
                else [(0, 0), (3, 1)]
            )
            authorized = (len(flagged) == 2) if policy == "AND" else bool(flagged)
            for classifier in range(1 << alphabet):
                correct = sum(
                    ((classifier >> table[z][clear ^ pads[z]]) & 1) == secret
                    for clear, secret in honest for z in range(4)
                )
                if not authorized:
                    assert Fraction(correct, 4 * len(honest)) <= Fraction(1, 2) + (2 - len(flagged)) * threshold
                checked += 1
    return checked


def check_rounding():
    cases = 0
    for count, max_slots in product(range(1, 65), range(1, 9)):
        a = Fraction(1, 8 * max_slots * count)
        for k in range(1, count + 1):
            max_failed = Fraction(1, 2) + Fraction(k - 1, 2 * count) + (1 - Fraction(k - 1, count)) * max_slots * a
            assert max_failed < Fraction(1, 2) + Fraction(k, 2 * count)
            cases += 1
    return cases


if __name__ == "__main__":
    print(
        f"{check_pairwise()} pairwise address pairs, {check_walk_bias():,} expander walks, "
        f"{check_packing():,} packing cases, {check_noise_stability():,} noise-stability identities, "
        f"{check_hamming_balls():,} noisy Hamming balls, {check_private_decoders():,} private classifiers, "
        f"{check_rounding():,} accuracy thresholds"
    )
