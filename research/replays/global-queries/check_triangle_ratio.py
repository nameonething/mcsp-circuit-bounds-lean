"""Rigorous interval certificate for the local triangle-score inequality with ratio 0.952."""
from bisect import bisect_left
from fractions import Fraction
from math import factorial


GRID = 2048
UNIT = 10**10
TARGET = Fraction(119,125)


def alternating_atan_bounds(n):
    partial = Fraction()
    for j in range(12):
        partial += Fraction((-1)**j, (2*j+1) * n**(2*j+1))
    return partial, partial + Fraction(1, 25*n**25)


def pi_bounds():
    a, b = alternating_atan_bounds(5)
    c, d = alternating_atan_bounds(239)
    lower, upper = Fraction(31415926535, 10**10), Fraction(31415926536, 10**10)
    assert lower < 16*a-4*d <= 16*b-4*c < upper
    return lower, upper


def cos_bounds(j, pi_lo, pi_hi):
    if j == 0:
        return UNIT, UNIT
    if 2*j == GRID:
        return 0, 0
    lower_angle, upper_angle = pi_lo*j/GRID, pi_hi*j/GRID
    def taylor(x, degree):
        return sum((-1)**i * x**(2*i) / factorial(2*i) for i in range(degree+1))
    low = taylor(upper_angle, 9)*UNIT
    high = taylor(lower_angle, 10)*UNIT
    return low.numerator//low.denominator, -(-high.numerator//high.denominator)


def main():
    pi_lo, pi_hi = pi_bounds()
    positive = [cos_bounds(j, pi_lo, pi_hi) for j in range(GRID//2+1)]
    low = [p[0] for p in positive] + [-p[1] for p in reversed(positive[:-1])]
    high = [p[1] for p in positive] + [-p[0] for p in reversed(positive[:-1])]
    # Increasing keys at j/GRID; the first key above −z*UNIT² certifies arccos(z)≤πj/GRID.
    keys = [-a*UNIT for a in high[:GRID//2+1]]
    assert all(x < y for x, y in zip(keys, keys[1:]))
    best_n, best_d, best_cell = 3, 1, None
    for i in range(GRID//2):
        cos_t_lo = low[i+1]
        for j in range(GRID):
            dist = max(0, j-i-1, i-j-1)
            if 2*dist <= GRID:
                angle_sum_hi = 2*GRID-2*max(i,dist)
            else:
                z_lo = cos_t_lo * low[GRID-dist]
                angle_sum_hi = 2*bisect_left(keys, -z_lo)
            # z ≥ cos²(t)−1−cos(theta) follows from the SDP's two signed triangle inequalities.
            z_lo = cos_t_lo**2 - UNIT**2 - high[j]*UNIT
            if z_lo >= 0:
                angle_sum_hi = min(angle_sum_hi, 2*bisect_left(keys, -z_lo))
            # E ≥ (6L+2i+j−sumUpper)/(6L); SDP ≤ (11U−3 cosLower)/(12U).
            num = 2*UNIT*(6*GRID+2*i+j-angle_sum_hi)
            den = GRID*(11*UNIT-3*low[j+1])
            assert num*TARGET.denominator >= den*TARGET.numerator, (i, j, num, den)
            if num*best_d < best_n*den:
                best_n, best_d, best_cell = num, den, (i, j)
    print(f'{GRID**2//2:,} rational boxes; certified local ratio at least {TARGET}.')
    print(f'Weakest box {best_cell}, exact lower endpoint {Fraction(best_n, best_d)}.')


if __name__ == '__main__':
    main()
