"""Degree-32 coefficient and mask checks for the double-subdivision isolation proof.

Run `python -B check_signed_isolation.py` (Python 3.10+). The computations use
at most 32-dimensional binary matrices; no graph or length-2^32 table is built.
"""

from itertools import combinations


R = 32
Q = 1 << R
ORDER = Q - 1
W = Q // 8
N = W - 16
E = Q // 4 - 1
ROW = E // 3
PRIME_FACTORS = (3, 5, 17, 257, 65537)


def remainder(value, divisor):
    while value.bit_length() >= divisor.bit_length():
        value ^= divisor << (value.bit_length() - divisor.bit_length())
    return value


def gcd(left, right):
    while right:
        left, right = right, remainder(left, right)
    return left


def multiply(left, right, modulus):
    product = 0
    while right:
        bit = right & -right
        product ^= left << (bit.bit_length() - 1)
        right ^= bit
    return remainder(product, modulus)


def power(value, exponent, modulus):
    result = 1
    while exponent:
        if exponent & 1:
            result = multiply(result, value, modulus)
        value = multiply(value, value, modulus)
        exponent >>= 1
    return result


def frobenius(value, steps, modulus):
    for _ in range(steps):
        value = multiply(value, value, modulus)
    return value


def irreducible(modulus):
    # Rabin's criterion. Two is the only prime divisor of 32.
    half = frobenius(2, R // 2, modulus)
    return gcd(half ^ 2, modulus) == 1 and frobenius(half, R // 2, modulus) == 2


def reciprocal_candidate(bits):
    # The middle coefficient must be one, or (X+1) divides this palindromic polynomial.
    candidate = Q | (1 << (R // 2)) | 1
    for j in range(1, R // 2):
        if bits >> (j-1) & 1:
            candidate |= (1 << j) | (1 << (R-j))
    return candidate


def multiplicative_order(value, modulus):
    order = ORDER
    assert power(value, order, modulus) == 1
    for prime in PRIME_FACTORS:
        while order % prime == 0 and power(value, order // prime, modulus) == 1:
            order //= prime
    return order


def rank(columns):
    pivots = {}
    for value in columns:
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def trace(value, modulus):
    result = 0
    for _ in range(R):
        result ^= value
        value = multiply(value, value, modulus)
    assert result in (0, 1)
    return result


def physical_semilinears(modulus):
    # Since the basis includes 1, the multiplier of a physical permutation must be a basis word.
    basis = [1 << j for j in range(R)]
    basis_set = set(basis)
    images = basis[:]
    allowed = []
    for j in range(R):
        for s in basis:
            if {multiply(s, t, modulus) for t in images} == basis_set:
                allowed.append((s, j))
        images = [multiply(t, t, modulus) for t in images]
    return allowed


def trace_and_derivative_checks(modulus, p):
    # All masks have distinct trace coefficients beta. For each beta, the X^E coefficient
    # in Tr(beta P) is beta*p, because E is alone in its supported rotation orbit.
    traces = [trace(power(2, exponent, modulus), modulus) for exponent in range(2*R-1)]
    trace_columns = [sum(traces[j+k] << k for k in range(R)) for j in range(R)]
    assert rank(trace_columns) == R
    projection_rank = rank(multiply(p, 1 << j, modulus) for j in range(R))
    assert projection_rank == R

    def column(c):
        value = 0
        for j in range(R-2):
            leakage = multiply(p, c, modulus) >> (R-3)
            value |= leakage << (3*j)
            c = multiply(c, c, modulus)
        return value

    # The equations p*c^(2^j) in W for all j are checked on every possible field shift
    # via exact rank. Their nullspace consists of 0 and 1 for the selected p.
    derivative_rank = rank(column(1 << j) for j in range(R))
    assert column(1) == 0 and derivative_rank == R-1
    return derivative_rank, projection_rank


def check_basis(name, modulus, expect_reversal):
    assert irreducible(modulus)
    basis_w = [1 << j for j in range(R-3)]
    s = 1 << (R-1)
    order = multiplicative_order(2, modulus)
    maps = physical_semilinears(modulus)
    assert maps == ([(1, 0), (s, R//2)] if expect_reversal else [(1, 0)])
    if expect_reversal:
        assert order == 65537
        assert all(multiply(s, frobenius(1 << j, R//2, modulus), modulus) == 1 << (R-1-j)
                   for j in range(R))

    # Find and certify a generator of GF(4)^*. The criterion p*omega in W suffices
    # since p is already in W and {1,omega} is a binary basis of the subfield.
    omega = next(t for value in range(2, Q) if (t := power(value, ORDER//3, modulus)) != 1)
    assert multiply(omega, omega, modulus) == (1 ^ omega)
    factor = power(s, (1-E) % ORDER, modulus)
    s_to_e = power(s, E, modulus)

    def obstructions(p):
        first = multiply(p, omega, modulus) >> (R-3)
        if not expect_reversal:
            return first, 0
        image = multiply(factor, frobenius(p, R//2, modulus), modulus)
        independent_image = multiply(s, frobenius(multiply(p, s_to_e, modulus), R//2, modulus), modulus)
        assert image == independent_image
        return first, image >> (R-3)

    values = [obstructions(v) for v in basis_w]
    rank_t = rank(a for a, _ in values)
    rank_r = rank(b for _, b in values)
    rank_joint = rank(a | (b << 3) for a, b in values)
    assert 1 <= rank_t <= 3
    eligible = W - (W >> rank_t)
    if expect_reversal:
        assert 1 <= rank_r <= 3
        eligible -= (W >> rank_r) - (W >> rank_joint)
    assert eligible >= W//4

    def algebraic(p):
        trans, rev = obstructions(p)
        return bool(trans) and (not expect_reversal or bool(rev))

    excluded = set(range(4)) | set(range(N-4, W)) | set(range((ROW+1) & ~3, ((ROW+1) & ~3)+4))
    legal = eligible - sum(algebraic(p) for p in excluded)
    p = next(p for p in range(4, N-4) if p not in excluded and algebraic(p))
    assert p//4 != (ROW+1)//4 and p < N and 16 * (N//16) == N
    # Positive control for the translation obstruction. Three output bits on four inputs
    # leave a nonzero word in the kernel; omega then satisfies every conjugate condition.
    control = next(p for p in range(1, 16) if not obstructions(p)[0])
    assert all(multiply(control, frobenius(omega, j, modulus), modulus) < W for j in range(R-2))
    if expect_reversal:
        reverse_control = next(p for p in range(1, 16) if not obstructions(p)[1])
        assert multiply(factor, frobenius(reverse_control, R//2, modulus), modulus) < W
    dr, mr = trace_and_derivative_checks(modulus, p)
    print(f'{name}: modulus={modulus:#x}, theta_order={order}, semilinear_maps={maps}, omega={omega:#x}')
    print(f'  rank(translation, reversal, joint)=({rank_t}, {rank_r}, {rank_joint}), '
          f'algebraically_eligible={eligible}, legal_codes={legal}, first_code={p:#x}')
    print(f'  full_shift_constraint_rank={dr}, trace_pairing_rank={R}, trace_coefficient_rank={mr}')


def main():
    assert R == 32 and Q//12 < N < Q//8 and 6*N <= Q < 12*N
    assert E % 3 == 0 and E.bit_count() == R-2
    assert [ORDER ^ (1 << a) ^ (1 << b) for a, b in combinations(range(R), 2)
            if ORDER ^ (1 << a) ^ (1 << b) < 3*N] == [E]
    orbit = {((E << j) | (E >> (R-j))) & ORDER for j in range(R)}
    assert len(orbit) == R and {x for x in orbit if x < 3*N} == {E}
    for j in range(R-2):
        base = E ^ (1 << j)
        missing = [s for s in range(R) if not (base >> s) & 1]
        supersets = {base | sum(1 << s for s in subset)
                     for count in range(4) for subset in combinations(missing, count)}
        assert {x for x in supersets if x < 3*N} == {base, E}
    assert all(all(p % i for i in range(2, int(p**0.5)+1)) for p in PRIME_FACTORS)
    product = 1
    for p in PRIME_FACTORS:
        product *= p
    assert product == ORDER

    standard = next(Q | mask for mask in range(1, Q, 2) if irreducible(Q | mask))
    reciprocal = next(poly for mask in range(1 << (R//2-1)) if irreducible(poly := reciprocal_candidate(mask)))
    assert standard != reciprocal
    print(f'r={R}, Q={Q}, N={N}, row={ROW}, top_exponent={E}; no graph is allocated')
    check_basis('least binary modulus', standard, False)
    check_basis('reciprocal modulus', reciprocal, True)


if __name__ == '__main__':
    main()
