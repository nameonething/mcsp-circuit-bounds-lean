"""Finite algebra for the fixed-degree tensor dichotomy and bias test."""

from collections import Counter
from itertools import combinations, product


def check_isolation():
    checks = 0
    for degree in range(2, 6):
        width = degree + 2
        indices = list(combinations(range(width), degree))
        for target in indices:
            for term in indices:
                contributions = Counter()
                for selection in product(range(2), repeat=degree):
                    block = [3 * i + (selection[target.index(i)] if i in target else 0)
                             for i in range(width)]
                    contributions[tuple(block[i] for i in term)] += 1
                surviving = {v for v, count in contributions.items() if count % 2}
                if term == target:
                    expected = {tuple(3 * i + b for i, b in zip(target, chosen))
                                for chosen in product(range(2), repeat=degree)}
                    assert surviving == expected
                else:
                    assert not surviving
                checks += 1
    return checks


def check_bias():
    n = 3
    size = 1 << n
    words = range(1 << size)
    signs = [[1 - 2 * ((word >> x) & 1) for x in range(size)] for word in words]
    biases = [sum(row) for row in signs]
    derivative_checks = annihilators = 0
    for word, sign in enumerate(signs):
        for x in range(size):
            assert sum(sign[x] * sign[x ^ y] for y in range(size)) == sign[x] * biases[word]
            derivative_checks += 1
        for other in words:
            if (word & other) == 0:
                assert size == biases[word] + biases[other] - biases[word ^ other]
                assert 3 * max(abs(biases[w]) for w in (word, other, word ^ other)) >= size
                annihilators += 1
    return len(words) ** 2, annihilators, derivative_checks


if __name__ == "__main__":
    print(f"{check_isolation():,} formal tensor-term isolation checks through degree five")
    pairs, annihilators, derivatives = check_bias()
    print(f"{pairs:,} pairs of three-bit functions, {annihilators:,} vanishing products")
    print(f"{derivatives:,} pointwise signed-derivative identities")
