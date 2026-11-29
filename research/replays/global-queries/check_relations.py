"""Exact finite controls for the shifted p-squared lattice. Python 3, stdlib."""

from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random


def strip(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a


def plus(a, b):
    n = max(len(a), len(b))
    return strip([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                  for i in range(n)])


def scale(a, c):
    return strip([c * x for x in a])


def times(a, b):
    out = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return strip(out)


def val(a, x):
    t = 0
    for c in reversed(a):
        t = t * x + c
    return t


def relation(f, p, c0, c1, a):
    r0 = plus(plus(scale(c0, p*p), scale(times(c1, f), -p)),
              times(a, times(f, f)))
    r1 = plus(scale(c1, p), scale(times(a, f), -2))
    return r0, r1, a


def disc(p, g):
    r0, r1, a = g
    d = plus(times(r1, r1), scale(times(a, r0), -4))
    assert all(v % (p*p) == 0 for v in d)
    return [v // (p*p) for v in d]


def member(f, p, g):
    r0, r1, a = g
    value = plus(plus(r0, times(r1, f)), times(a, times(f, f)))
    slope = plus(r1, scale(times(a, f), 2))
    return all(v % (p*p) == 0 for v in value) and all(v % p == 0 for v in slope)


def determinant(matrix):
    a = [r.copy() for r in matrix]
    n = len(a)
    previous = sign = 1
    for k in range(n - 1):
        pivot_row = next((i for i in range(k, n) if a[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign *= -1
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                t = a[i][j]*pivot - a[i][k]*a[k][j]
                assert not t % previous
                a[i][j] = t // previous
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def lattice(h, q, f, p):
    widths = [2*h+q+1, h+q+1, q+1]
    matrices = []
    for j, width in enumerate(widths):
        for i in range(width):
            c = [[], [], []]
            c[j] = [0]*i + [1]
            g = relation(f, p, *c)
            assert member(f, p, g)
            matrices.append(sum((part + [0]*(n-len(part))
                                 for part, n in zip(g, widths)), []))
    return matrices, widths


def check_determinants(rng):
    count = 0
    for h, q, n in product(range(1, 6), range(4), [3, 4]):
        p = 11 if n == 3 else 17
        b = 2
        f = [rng.randrange(p) for _ in range(h+1)]
        basis, widths = lattice(h, q, f, p)
        weights = [b**i * n**j for j, width in enumerate(widths) for i in range(width)]
        volume = determinant([[c*w for c, w in zip(row, weights)] for row in basis])
        dimension = sum(widths)
        i_sum = sum(w*(w-1)//2 for w in widths)
        j_sum = sum(j*w for j, w in enumerate(widths))
        assert j_sum == h+3*q+3
        assert Fraction(volume, p**(2*dimension)) == Fraction(b**i_sum * n**j_sum, p**j_sum)
        count += 1
    return count


def check_cancellation(rng):
    count = good = bad = 0
    for _ in range(800):
        p = rng.choice([3, 5, 7])
        f = [rng.randrange(p) for _ in range(4)]
        a = [rng.randrange(p), 1]
        g = relation(f, p, [2, 7], [5, -1, 3], a)
        g = list(g)
        case = rng.randrange(3)
        if case == 1:
            g[0] = plus(g[0], [p])
        elif case == 2:
            g[0] = plus(g[0], [1])
        u = [rng.randrange(-3*p, 3*p), 1]
        ug = [times(u, part) for part in g]
        assert member(f, p, ug) == member(f, p, g)
        if member(f, p, g):
            assert disc(p, ug) == times(times(u, u), disc(p, g))
            good += 1
        else:
            bad += 1
        count += 1
    # A multiplier zero modulo p would break cancellation. Its leading
    # polynomial cannot occur for a short y-degree-two returned vector.
    g = list(relation([1, 3], 5, [], [], [1, 1]))
    g[0] = plus(g[0], [5])
    assert not member([1, 3], 5, g)
    assert member([1, 3], 5, [scale(v, 5) for v in g])
    return count, good, bad


def check_linear(rng):
    instances = points = modulo_p_zero = exact_zero = nonconstant = 0
    seen_poles = set()
    for index in range(400):
        p, width, limit = 17, 12, 13
        # This tests the algebra and the uniqueness y<p. The small numerical
        # box is deliberately wider than the asymptotic lattice block.
        f = [rng.randrange(-20, 20) for _ in range(3)]
        c = rng.randrange(-3, 4)
        if index % 2:
            a = [rng.randrange(-12, 13), rng.choice([-2, -1, 1, 2])]
            c0 = [rng.choice([-2, -1, 1, 2])]
        else:
            a = [rng.choice([-2, -1, 1, 2])]
            c0 = [rng.randrange(-4, 5), rng.choice([-2, -1, 1, 2])]
        if index == 0:
            # x=0, y=1, H=-p and A(0)=0.
            a, c0, c, f = [0, 1], [1], 1, [18, 1]
        if index == 1:
            # x=0, y=1, H=p and A(0)=p.
            a, c0, c, f = [17, 1], [-18], 1, [-16, 1]
        nonconstant += len(a) > 1
        r0, r1, lead = relation(f, p, c0, [c], a)
        d = disc(p, [r0, r1, lead])
        assert len(d) == 2 and d[1]
        direct = set()
        for x in range(width):
            y = val(f, x) % p
            if y < limit and val(r0, x) + val(r1, x)*y + val(lead, x)*y*y == 0:
                direct.add((x, y))
        # Reserve exact and modular poles, checking the original relation there.
        found = set()
        for x in range(width):
            av = val(lead, x)
            if av % p == 0:
                modulo_p_zero += bool(av)
                exact_zero += not av
                y = val(f, x) % p
                if y < limit and val(r0, x) + val(r1, x)*y + av*y*y == 0:
                    found.add((x, y))
                    seen_poles.add('modular' if av else 'exact')
        z_bound = isqrt(max(0, d[0], val(d, width-1)))
        for z in range(-z_bound, z_bound + 1):
            v = z*z-d[0]
            if v % d[1]:
                continue
            x = v//d[1]
            if not 0 <= x < width:
                continue
            av = val(lead, x)
            if av % p == 0:
                continue
            num = p*z-val(r1, x)
            if num % (2*av):
                continue
            y = num//(2*av)
            if 0 <= y < limit:
                assert y == val(f, x) % p and (x, y) not in found
                found.add((x, y))
        assert direct == found
        points += len(found)
        instances += 1
    assert points and nonconstant and modulo_p_zero and exact_zero
    assert seen_poles == {"exact", "modular"}
    return instances, points, nonconstant, exact_zero, modulo_p_zero, sorted(seen_poles)


def check_multiple_factor():
    p, n, b, h, q = 101, 10, 2, 3, 2
    f = [3, 2, -1, 1]
    fixed = relation(f, p, [1, -1, 0, 1], [1], [1])
    assert len(disc(p, fixed)) == 4
    multipliers = [[1], [1, 1], [1, -2, 1]]
    scaled_degrees = [len(t)-1 for t in multipliers]
    assert sum(scaled_degrees) == 3
    assert determinant([t + [0]*(3-len(t)) for t in multipliers]) == 1
    for u in multipliers:
        g = [times(u, v) for v in fixed]
        assert member(f, p, g)
        assert disc(p, g) == times(times(u, u), disc(p, fixed))
        assert len(g[2])-1 <= q
        assert b**(len(u)-1) <= sum(abs(c)*b**i for i,c in enumerate(u))
        assert len(g[0])-1 <= 2*h+q and len(g[1])-1 <= h+q
    # A leading polynomial of positive degree leaves fewer multiplier slots.
    with_variable_lead = relation(f, p, [1, -1, 1], [3], [-1, 1])
    for u in multipliers[:2]:
        assert len(times(u, with_variable_lead[2]))-1 <= q
    assert len(times(multipliers[2], with_variable_lead[2]))-1 > q
    assert n*n < p < 2*n*n


def exponent(h, q):
    r = lambda x: x*(x+1)//2
    i = r(2*h+q)+r(h+q)+r(q)
    j = h+3*q+3
    bounds = [Fraction(2*(j-k), 2*i-3*k-k*(k-1)) for k in range(q+2)]
    return min([Fraction(1,3)] + bounds)


def main():
    rng = Random(29112026)
    print("exact scaled basis determinants:", check_determinants(rng))
    print("primitive multiplier cancellations (total, in, out):", check_cancellation(rng))
    print("linear discriminants (instances, points, variable A, integer zeros, modular-only zeros, planted hit types):",
          check_linear(rng))
    check_multiple_factor()
    print("three independent multiples of an unresolved cubic discriminant and variable-leading cap: passed")
    assert exponent(3, 1) == Fraction(1,5) and exponent(4,1) == Fraction(8,57)
    assert exponent(3, 0) == Fraction(10,51) and exponent(4,0) == Fraction(12,89)
    for h in range(3, 9):
        prior_reciprocal = min(h-1+t+Fraction(h*(h-1), 2*t) for t in range(1,h+1))
        achieved = exponent(h, h//2)
        assert achieved > max(1/prior_reciprocal, exponent(h,0))
    for h in range(3, 13):
        beta, q = max((exponent(h,q), -q) for q in range(2*h + 1))
        assert beta > exponent(h,0)
        print(f"h={h:2d}  q={-q:2d}  beta={beta!s:9s}  circuit exponent={1-beta}")
    for h in (20, 100, 1000):
        q = (isqrt(5*h*h)-h)//2
        beta = exponent(h,q)
        assert beta * (2*q+3) < 2
        print(f"h={h:4d}  q={q:3d}  h*beta={float(h*beta):.8f}")


if __name__ == "__main__":
    main()
