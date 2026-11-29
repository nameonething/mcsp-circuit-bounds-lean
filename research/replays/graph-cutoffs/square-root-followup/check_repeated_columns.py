"""Verify signed bundles, arithmetic intervals and packed dense bases on small fields."""

from itertools import product
from math import isqrt
from random import Random


def is_prime(n):
    return all(n % d for d in range(2, isqrt(n) + 1))


def arithmetic(values, p):
    return all(any((v - step) % p in values and (v + step) % p in values
                   for step in range(1, p)) for v in values)


def sumsets(values, choices, p):
    return {tuple((a + b) % p for a, b in zip(x, y)) for x in values for y in choices}


def main():
    rng = Random(61472)
    intervals = bundles = basis_families = signed_classes = 0
    for p in range(5, 212, 2):
        if not is_prime(p):
            continue
        minimum = (p + 4) // 4
        for m in range(1, (p - 1) // 2 + 1):
            values = {i % p for i in range(-m, m + 1)}
            assert arithmetic(values, p) == (m >= minimum)
            intervals += 1
        for n in range(minimum, 5 * minimum + 1):
            groups = [minimum] * (n // minimum)
            groups[-1] += n % minimum
            assert sum(groups) == n and all(minimum <= g <= 2 * minimum - 1 for g in groups)
            bundles += 1
    for p in [5, 7, 11, 13]:
        m = (p + 4) // 4
        interval = {i % p for i in range(-m, m + 1)}
        universe = set(product(range(p), repeat=2))
        for _ in range(16):
            covered = {(0, 0)}
            for _ in range(p):
                while True:
                    first = (rng.randrange(1, p), rng.randrange(1, p))
                    second = (rng.randrange(1, p), rng.randrange(1, p))
                    if (first[0] * second[1] - first[1] * second[0]) % p:
                        break
                for g in (first, second):
                    choices = {tuple(t * z % p for z in g) for t in interval}
                    signed = {(0, 0)}
                    for _ in range(m):
                        orientation = rng.choice((-1, 1))
                        single = {tuple(t * orientation * z % p for z in g) for t in [-1, 0, 1]}
                        signed = sumsets(signed, single, p)
                    assert signed == choices
                    covered = sumsets(covered, signed, p)
                    signed_classes += 1
            assert covered == universe
            basis_families += 1
    print(f'{intervals} exact arithmetic-interval tests for primes through 211; {bundles} bundle partitions')
    print(f'{basis_families} dense basis families over four prime fields; {signed_classes} physical sign bundles')


if __name__ == '__main__':
    main()
