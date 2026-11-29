"""Check the fingerprint distributions, Fourier identities and hash moments exactly."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial
from random import Random
from parity_completion import BinaryField, QuadraticField, power


def sign(x):
    return 1 if x.bit_count() % 2 == 0 else -1


def bin_distribution(field, columns):
    d = len(columns[0][1])
    counts = Counter()
    root_count = [0]*(1 << d)
    for a in range(field.order):
        poly = [0]*d
        for y, values in columns:
            ay = power(field, a, y)
            for i in range(d):
                poly[i] ^= field.mul(values[i], ay)
        for mask in range(1 << d):
            value = 0
            for i in range(d):
                if (mask >> i) & 1:
                    value ^= poly[i]
            if value == 0:
                root_count[mask] += 1
        for b in range(field.order):
            syndrome = sum((field.mul(v,b) & 1) << i for i,v in enumerate(poly))
            counts[syndrome] += 1
    return counts, root_count


def distributions():
    rng = Random(909)
    field = QuadraticField(BinaryField(2))
    q = field.order
    identities = 0
    for d in (2,3,4,5):
        for _ in range(5):
            cols = [(y, [rng.randrange(4) for _ in range(d)]) for y in range(7)]
            sides = [bin_distribution(field, cols[i::2]) for i in range(2)]
            actual = Counter()
            for a,ca in sides[0][0].items():
                for b,cb in sides[1][0].items():
                    actual[a^b] += ca*cb
            assert sum(actual.values()) == q**4
            sum_squares = 0
            sum_absolute = 0
            for mask in range(1,1 << d):
                fourier = sum(sign(mask & y)*count for y,count in actual.items())
                root_product = sides[0][1][mask]*sides[1][1][mask]
                assert fourier == q*q*root_product
                bias = Fraction(fourier, q**4)
                sum_squares += bias*bias
                sum_absolute += abs(bias)
                identities += 1
            dist = [Fraction(actual[y],q**4) for y in range(1 << d)]
            total_variation = sum(abs(p-Fraction(1,1<<d)) for p in dist)/2
            assert 4*total_variation**2 <= sum_squares
            assert min(dist)*(1<<d) >= 1-sum_absolute
    print(identities, "exact nonzero Fourier coefficients agreed with the products of root counts.")


def hash_moments():
    f = BinaryField(3)
    weights = [1,0,2,3,0,1,2,1]
    norm = max(weights)
    t = 3
    averaged = 0
    for a,b,c in product(range(8), repeat=3):
        hit = [((a ^ f.mul(b,x) ^ f.mul(c,f.mul(x,x))) & 1)==0 for x in range(8)]
        us = [Fraction(w,norm)*h for w,h in zip(weights,hit)]
        elementary = sum(us[i]*us[j]*us[k] for i,j,k in combinations(range(8),3))*factorial(t)
        s = sum(us)
        if s>=t:
            assert elementary>=s*(s-1)*(s-2)
        averaged += elementary
    # Three-wise independence gives the exact scaled expected elementary symmetric sum.
    reference = sum(Fraction(weights[i]*weights[j]*weights[k],(2*norm)**3)
                    for i,j,k in combinations(range(8),3))*factorial(t)
    assert averaged/512 == reference
    print("All 512 quadratic hashes on the eight-element field matched the weighted third-moment identity.")


if __name__ == "__main__":
    distributions()
    hash_moments()
