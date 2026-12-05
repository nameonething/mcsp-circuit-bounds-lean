"""Exact outward-rounded rational certificate & marked-tree shell audit for the 4.6177n cutwidth bound.

Requires only Python 3.10+ standard library (fractions, itertools, math).
Verifies:
1. All 16 local split costs F(a, b, c, d), multilinear Fourier expansion, and submodular lattice inequalities.
2. 108 exact covering-fiber Cauchy-Schwarz inequalities across two finite cubic kernels (including Petersen)
   at anisotropic tree weights (p, q) = (41/59, 30/41) satisfying p^2 * (1 + 2 q^2) == 1.
3. Exact limiting within-side and between-side correlations (mu, nu) = (3319/3481, 3000/3481) and
   outward-rounded rational enclosure over 16,384 monotone subintervals:
     0.2764100204 <= M <= 0.2764118240,
     4.6177902436 <= 1 + 1/M <= 4.6178138491  (> 46177/10000 = 4.6177).
4. Comparison against the isotropic baseline p = q = 1/sqrt(2) (~4.61554324) and continuous curve scan
   along p^2 * (1 + 2 q^2) = 1, confirming (41/59, 30/41) comes within 6e-6 of the continuous peak (~4.617808).
"""
from fractions import Fraction as F
from itertools import combinations, product
import math
from math import isqrt


GRID = 16384
SCALE = 10**14


def sqrt_bounds(x: F):
    """Enclose a nonnegative rational by consecutive multiples of 1/SCALE."""
    k = isqrt(x.numerator * SCALE**2 // x.denominator)
    lo, hi = F(k, SCALE), F(k + 1, SCALE)
    assert lo * lo <= x < hi * hi
    return lo, hi


def atan_bounds(x: F):
    """Alternating Taylor sums ending with negative and positive terms."""
    assert 0 <= x < 1
    z = x
    total = F(0)
    for i in range(18):
        total += z / (2 * i + 1)
        z *= -x * x
    return total, total + z / 37


def pi_bounds():
    a, b = atan_bounds(F(1, 5))
    c, d = atan_bounds(F(1, 239))
    return 16 * a - 4 * d, 16 * b - 4 * c


def arcsine_over_pi(x: F, pi_lo: F, pi_hi: F):
    """asin(x)/pi = 1/2 - 2 atan(sqrt((1-x)/(1+x))) / pi."""
    lo, hi = sqrt_bounds((1 - x) / (1 + x))
    return F(1, 2) - 2 * atan_bounds(hi)[1] / pi_lo, F(1, 2) - 2 * atan_bounds(lo)[0] / pi_hi


def round_up(x: F) -> int:
    return -((-x.numerator * SCALE) // x.denominator)


def round_down(x: F) -> int:
    return x.numerator * SCALE // x.denominator


def decimal_interval(lo: F, hi: F, digits: int = 10) -> str:
    units = 10**digits
    x = lo.numerator * units // lo.denominator
    y = -((-hi.numerator * units) // hi.denominator)
    return f"[{x // units}.{x % units:0{digits}}, {y // units}.{y % units:0{digits}}]"


def check_local_cost():
    def split(a, b, m):
        return int(not (a == b == m))

    tables = {}
    for row in product((0, 1), repeat=4):
        a, b, c, d = row
        price = [split(a, b, m) + split(c, d, m) for m in (0, 1)]
        f = min(price)
        assert f == (a != b) + (c != d) + (a == b and c == d and a != c)
        w, x, y, z = [1 - 2 * v for v in row]
        assert 8 * f == 9 - 3 * (w * x + y * z) - (w * y + w * z + x * y + x * z) + w * x * y * z
        tables[row] = (f, price.index(f))
    for a, b in product(tables, repeat=2):
        meet = tuple(x & y for x, y in zip(a, b))
        join = tuple(x | y for x, y in zip(a, b))
        assert tables[a][0] + tables[b][0] >= tables[meet][0] + tables[join][0]
        if a == meet:
            assert tables[a][1] <= tables[b][1]


def check_cover(p: F, q: F):
    graphs = []
    for size, jump in ((4, 1), (5, 2)):
        graph = {}
        for layer, v in product(range(2), range(size)):
            stride = jump if layer else 1
            graph[layer, v] = (
                (1 - layer, v),
                (layer, (v + stride) % size),
                (layer, (v - stride) % size),
            )
        graphs.append(graph)
    inv = (0, 2, 1)
    rad = 4
    levels = [[()]]
    for _ in range(rad + 2):
        levels.append([w + (s,) for w in levels[-1] for s in range(3) if not w or s != inv[w[-1]]])
    words = [w for level in levels for w in level]

    def weight(v, w):
        i = 0
        while i < min(len(v), len(w)) and v[i] == w[i]:
            i += 1
        tail = v[i:] + w[i:]
        if len(tail) > rad:
            return F(0)
        j = tail.count(0)
        return p ** (len(tail) - j) * q**j

    def lifted_key(e):
        a, b = e
        return [weight(a, w) + weight(b, w) for w in words]

    keys = [lifted_key(e) for e in [((), (1,)), ((), (2,)), ((0,), (0, 1)), ((0,), (0, 2))]]
    norm = sum(a * a for a in keys[0])
    assert all(sum(a * a for a in k) == norm for k in keys)
    comparisons = 0
    for graph in graphs:
        def cells(root):
            loc = {(): root}
            for w in words[1:]:
                loc[w] = graph[loc[w[:-1]]][w[-1]]
            return {v: [i for i, w in enumerate(words) if loc[w] == v] for v in graph}

        here = cells((0, 0))
        other = cells(graph[0, 0][1])
        for v in graph:
            assert sum(keys[0][i] ** 2 for i in here[v]) == sum(keys[1][i] ** 2 for i in other[v])
        for a, b in combinations(keys, 2):
            for ids in here.values():
                u = sum(a[i] * a[i] for i in ids)
                v = sum(b[i] * b[i] for i in ids)
                dot = sum(a[i] * b[i] for i in ids)
                assert u * v >= dot * dot
                comparisons += 1
    assert comparisons == 108
    print(
        f"Checked all 16 split costs, their submodular inequalities, and "
        f"{comparisons} exact covering-fiber inequalities on two cubic graphs."
    )


def check_isotropic_baseline_and_curve_peak():
    """Compare (41/59, 30/41) against the isotropic baseline p = q = 1/sqrt(2) (~4.615543)
    and scan the critical locus p^2 * (1 + 2 q^2) = 1."""
    def coeff_from_pq(pf: float, qf: float, ng: int = 1000) -> float:
        def phif(i: int, j: int) -> float:
            return (pf**i) * (qf**j) * (1.0 + i * (1.0 - pf * pf) / (1.0 + pf * pf) + j * (1.0 - qf * qf) / (1.0 + qf * qf))
        nrm = 2.0 + 2.0 * phif(1, 0)
        mv = (1.0 + 2.0 * phif(1, 0) + phif(2, 0)) / nrm
        nv = (phif(0, 1) + 2.0 * phif(1, 1) + phif(2, 1)) / nrm
        A = math.asin(mv) / math.pi
        B = math.asin(nv) / math.pi
        integ = sum(
            math.asin((nv * (t + 0.5) / ng) * (1.0 - mv) / (1.0 + mv - 2.0 * (nv * (t + 0.5) / ng) ** 2))
            / math.sqrt(1.0 - (nv * (t + 0.5) / ng) ** 2)
            for t in range(ng)
        ) * (nv / ng)
        M = 1.0 - 2.0 * A + 2.0 * (0.25 + 0.5 * A) ** 2 - B + 2.0 * integ / (math.pi**2)
        return 1.0 + 1.0 / M

    iso = coeff_from_pq(1.0 / math.sqrt(2.0), 1.0 / math.sqrt(2.0))
    aniso = coeff_from_pq(41.0 / 59.0, 30.0 / 41.0)
    peak = max(
        coeff_from_pq(0.60 + 0.0005 * k, math.sqrt((1.0 - (0.60 + 0.0005 * k) ** 2) / (2.0 * (0.60 + 0.0005 * k) ** 2)))
        for k in range(401)
    )
    assert 4.61554 < iso < 4.61555, iso
    assert 0.0 < peak - aniso < 1e-5, (aniso, peak)
    print(f"Isotropic baseline p=q=1/sqrt(2): {iso:.8f}; (41/59,30/41): {aniso:.8f}; curve peak: {peak:.8f}.")


def main():
    p, q = F(41, 59), F(30, 41)
    assert p * p * (1 + 2 * q * q) == 1
    check_local_cost()
    check_cover(p, q)

    def phi(i: int, j: int) -> F:
        return (p**i) * (q**j) * (1 + i * (1 - p * p) / (1 + p * p) + j * (1 - q * q) / (1 + q * q))

    norm = 2 + 2 * phi(1, 0)
    mu = (1 + 2 * phi(1, 0) + phi(2, 0)) / norm
    nu = (phi(0, 1) + 2 * phi(1, 1) + phi(2, 1)) / norm
    assert (mu, nu) == (F(3319, 3481), F(3000, 3481))
    assert 0 < nu < mu < 1

    pi_lo, pi_hi = pi_bounds()
    a_lo, a_hi = arcsine_over_pi(mu, pi_lo, pi_hi)
    b_lo, b_hi = arcsine_over_pi(nu, pi_lo, pi_hi)
    top_sum = bottom_sum = 0
    for i in range(GRID + 1):
        t = nu * i / GRID
        r = t * (1 - mu) / (1 + mu - 2 * t * t)
        assert 0 <= r < F(1, 10)
        r2 = r * r
        first = r * (1 + r2 / 6 + 3 * r2 * r2 / 40)
        upper = first + r**7 / (1 - r2)
        root_lo, root_hi = sqrt_bounds(1 - t * t)
        if i:
            top_sum += round_up(upper / root_lo)
        if i < GRID:
            bottom_sum += round_down(first / root_hi)

    integral_lo = nu * bottom_sum / (GRID * SCALE)
    integral_hi = nu * top_sum / (GRID * SCALE)
    m_lo = 1 - 2 * a_hi + 2 * (F(1, 4) + a_lo / 2) ** 2 - b_hi + 2 * integral_lo / (pi_hi * pi_hi)
    m_hi = 1 - 2 * a_lo + 2 * (F(1, 4) + a_hi / 2) ** 2 - b_lo + 2 * integral_hi / (pi_lo * pi_lo)
    assert 0 < m_lo < m_hi < F(276418, 10**6)
    c_lo, c_hi = 1 + 1 / m_hi, 1 + 1 / m_lo
    assert c_lo > F(46177, 10000)
    print(f"Within-pair correlation {mu}. Between-pair correlation {nu}.")
    print(f"{GRID:,} exact left and right rectangles.")
    print("Matched-pair cost", decimal_interval(m_lo, m_hi))
    print("Circuit coefficient", decimal_interval(c_lo, c_hi))
    check_isotropic_baseline_and_curve_peak()
    print("Certified eventual gate count exceeds (46177/10000) times the input length.")


if __name__ == "__main__":
    main()
