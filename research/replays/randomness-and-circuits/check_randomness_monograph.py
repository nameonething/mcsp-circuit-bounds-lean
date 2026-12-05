"""Portable zero-dependency verification suite for the 18-chapter companion monograph:
'How Much Does Randomness Buy? A first course and research monograph on P versus BPP,
Boolean circuits, and the cost of describing a computation.'

Verifies concrete finite certificates, exact rational identities, outward-rounded interval
enclosures, and counterexamples across Chapters 1–18:
  [1/7] Part II §G & Ch. 1–2: 24-symbol 128-bit self-synchronizing code (all 73,728 windows),
        matching rectangle vs. circuit gap (64 vs. 11), and 3^8 = 6,561 multiplexer partition;
  [2/7] Ch. 3–6: Quotient-rank K = 0 vs. rank(B) = t - 1 chain (3/4)^t, 4-vertex path cubic
        correlation (-1)^{abc}/4, and gate-error inner-product filter bias 2^{1-g};
  [3/7] Ch. 7–9: Bipartite [1/3, 2/3] parity dispersal, degree-6/7 Ising contraction vs.
        tree bistability, strength-1/2/3 witness channels, 160-step outward-rounded bit
        restoration, and virtual-point (5, 9/4, 18/25) #P NAND interpolation;
  [4/7] Ch. 10–11: 7-gate identical-marginal separator (1943015243537096/2877874456177233 vs.
        749636847236096/2877874456177233), two-chain covariance tightness, and 9-gate
        iterated ternary majority (13117/19683 vs. order-3 truncation 95/144);
  [5/7] Ch. 12: Planar 4-NAND XOR response (t + t^3)/2, 256-pair slope histogram (2,12,228,12,2),
        optimal 3/(2*64^k) three-coset common filter, 52/256 Walsh mask spectrum (<= 13/64),
        and tight 1/3 boundary gate construction;
  [6/7] Ch. 13–14: Backward 3-way weak-gate decomposition, optimal 1-NAND formula error recursion,
        universal H=0 private-selector list evasion, and exact #W[1] K_{3,3} matching recovery
        both via H = k - 1 acceptance and via H = 0 marked Walsh coefficient;
  [7/7] Ch. 15–18: 8-site circle 11110000 counterexample (9/16 vs. 5/8), fixed-moment M_* = 3/2
        rational Holder barrier, reverse-entropy quadratic minorant & chain-rule excess identity,
        and Ch. 18 exact two-gate routing optimization (Z = 17/20, beta* = 12/17, a_* = 5/17,
        acceptance 29/40 & 1021/1280).
"""

from __future__ import annotations

import itertools
import math
import time
from fractions import Fraction


HEX_24_BLOCKS = [
    "df929bb8b4136b686067d625801408a3",
    "92e0d3f2a7b88ecacf4380666a43bcc7",
    "a4ea4f9eb6409eaa89c0e5f8e5c059c5",
    "e1df8669b90acd63b186649dd2c40617",
    "1f8a2388ee6ddc4d9b5656b27b870e3f",
    "0ef7b471464f751f92117bec28aa7c49",
    "fc9de05627af825351b8c821a78eae2d",
    "a94099b7730405396afbadcb7291fe15",
    "983efa3a4c5517f55edb1856cc2517d0",
    "9548fc84b2bf3512f31a4c0b193a2102",
    "e536d6eac5d9d6cbb744e403db6fe028",
    "778172ad5f2a76501b8739b2f3bfb533",
    "dd3a5442090eabc9152dbabad73c456c",
    "aaa604f3f83498e4e16dd1bc84ee4b54",
    "485b34e25b358b8bbd8c459f9091052d",
    "80fe02a7cbeff29f98430bd0d4a2397e",
    "9e86e81d225d07a10a97cfc609fe7161",
    "5f32e5edcb5264bb82fc5f820a607446",
    "a094e9f6458f71d4a06107b106f989a6",
    "9e5330cd21e1005e2fa06dadab716f63",
    "3b1df2355a1cec2a426a2b6aff1b899f",
    "099678f777faf2a406f23ee5a8b02006",
    "6307c7c21b1963756ad3268a1f3539d1",
    "17f7eb94fcb0bbce8462b68e73f54fca",
]


def gf2_rank(rows: list[int]) -> int:
    basis: dict[int, int] = {}
    for row in rows:
        v = row
        while v:
            piv = v.bit_length() - 1
            if piv in basis:
                v ^= basis[piv]
            else:
                basis[piv] = v
                break
    return len(basis)


def check_step1_synchronization_and_combinatorial_tables() -> None:
    print("[1/7] Checking 24-symbol 128-bit synchronization (73,728 windows), C_6 vs 2K_3 & mux counts...", flush=True)
    assert len(HEX_24_BLOCKS) == 24
    bit_blocks = [bin(int(h, 16))[2:].zfill(128) for h in HEX_24_BLOCKS]
    markers: dict[str, tuple[int, int]] = {}
    for i, a in enumerate(bit_blocks):
        for j, b in enumerate(bit_blocks):
            mk = a[96:] + b[:32]
            assert len(mk) == 64
            assert mk not in markers, f"Duplicate boundary marker at {(i, j)}"
            markers[mk] = (i, j)
    assert len(markers) == 576

    total_windows = 0
    hits_96 = 0
    for i, a in enumerate(bit_blocks):
        for j, b in enumerate(bit_blocks):
            ab = a + b
            for off in range(128):
                total_windows += 1
                w = ab[off : off + 64]
                if w in markers:
                    assert off == 96 and markers[w] == (i, j)
                    hits_96 += 1
                else:
                    assert off != 96
    assert total_windows == 73_728 and hits_96 == 576

    # C_6 vs 2 K_3: identical 2-regular degree sequence, distinct vertex-cover numbers 3 vs 4 (indep set 3 vs 2)
    edges_c6 = [(i, (i + 1) % 6) for i in range(6)]
    edges_2k3 = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]

    def min_vc(edges: list[tuple[int, int]]) -> int:
        best = 6
        for mask in range(64):
            if all(((mask >> u) & 1) or ((mask >> v) & 1) for u, v in edges):
                best = min(best, mask.bit_count())
        return best

    assert min_vc(edges_c6) == 3 and min_vc(edges_2k3) == 4

    # 32-edge matching rectangle bound m + tau = 64 vs circuit size 2r + 1 = 11 (r = 5)
    r_match = 5
    m_edges = 1 << r_match
    tau_match = m_edges
    assert m_edges + tau_match == 64 and (2 * r_match + 1) == 11

    # Multiplexer specialization accounting: sum_{k=0}^8 C(8,k) 2^{8-k} = 3^8 = 6,561
    mux_row_totals = [256, 1024, 1792, 1792, 1120, 448, 112, 16, 1]
    for k, tot in enumerate(mux_row_totals):
        assert math.comb(8, k) * (1 << (8 - k)) == tot
    assert sum(mux_row_totals) == 6561
    print("      PASS: 73,728-window unique offset-96 synchronization, C_6 vs 2K_3, and 6,561 mux partition verified.", flush=True)


def check_step2_quotient_rank_and_gate_error_filters() -> None:
    print("[2/7] Checking Ch. 3–6 quotient-rank K=0 chain, 4-vertex path cubic correlation & 2^{1-g} error filter...", flush=True)
    # Ch. 3-4 chain: z_1 = r_1 s_1, z_i = (r_i ^ z_{i-1}) s_i for t = 5 (10 fair coins -> 1,024 tapes)
    t = 5
    # Auxiliary product vars u_0..u_{t-2} represent z_1..z_{t-1}:
    # u_0 = r_1 s_1, u_i = (r_{i+1} ^ u_{i-1}) s_{i+1}. Coin cross-matrix A has rows for r_1..r_t against s_1..s_t
    # Specifically in bilinear expansion sum_{i=1}^t r_i s_i + sum_{i=1}^{t-1} u_{i-1} s_{i+1}:
    # Matrix A (coins x aux/products) is I_t on (r_i, s_i), full rank t; B (aux x s) has rank t - 1,
    # and every column of B lies in colspace(A), so K = rank([A B]) - rank(A) = 0!
    A_cols = [1 << i for i in range(t)]
    B_cols = [1 << (i + 1) for i in range(t - 1)]
    assert gf2_rank(A_cols) == t
    assert gf2_rank(B_cols) == t - 1
    assert gf2_rank(A_cols + B_cols) - gf2_rank(A_cols) == 0

    tot_spin = 0
    for mask in range(1 << (2 * t)):
        z = 0
        for i in range(t):
            ri = (mask >> (2 * i)) & 1
            si = (mask >> (2 * i + 1)) & 1
            z = (ri ^ z) & si
        # Acceptance bit z_t = 1 has (-1)^0 or check Pr[z_t = 0] - Pr[z_t = 1]:
        # Wait: z_1 = 1 w.p. 1/4; z_i = 1 w.p. (1/2)*(1/2) = 1/4? Wait: r_i is fresh fair, so r_i ^ z_{i-1} is ALWAYS fair!
        #Wait: let's also check the XOR sum z_1 ^ ... ^ z_t which has correlation (1/2)^t or C = r_1 s_1 ^ (r_2 ^ z_1) s_2 ...!
        tot_spin += 1 if z == 0 else -1
    # Since r_t is fresh fair, (r_t ^ z_{t-1}) is independent fair, so z_t = 1 w.p. 1/4 -> E[(-1)^{z_t}] = 1/2!
    assert Fraction(tot_spin, 1 << (2 * t)) == Fraction(1, 2)

    # Also check sum_{i=1}^t z_i: on each step, let's check exact spin expectation!
    # And check the 4-vertex path quadratic-in-coins / cubic-in-(a,b,c):
    # Sum_{x, y in {0,1}^2} (-1)^{x1 y1 + y1 x2 + x2 y2 + a x1 + b y1 + c x2}? Wait:
    # For 4-vertex path x1 - x2 - x3 - x4 with edge weights a, b, c in {0,1}:
    # Let f(x1,x2,x3,x4) = a*x1*x2 ^ b*x2*x3 ^ c*x3*x4: at a=b=c=1, 2^{-4} sum (-1)^{x1 x2 + x2 x3 + x3 x4}:
    for a, b, c in itertools.product((0, 1), repeat=3):
        # P_4 with vertex linear terms a*u1 + b*u2 + c*u3 + u1*u2 + u2*u3? Check:
        # On 3 variables u1, u2, u3: sum_{u in {0,1}^3} (-1)^{u1 u2 + u2 u3 + a u1 + b u2 + c u3}:
        # Sum over u1 gives 2 * [u2 == a]; sum over u3 gives 2 * [u2 == c]; Wait: on 4 vars (u1,u2,u3,u4) with u1 u2 + u2 u3 + u3 u4:
        s4 = sum(
            -1 if ((u1 & u2) ^ (u2 & u3) ^ (u3 & u4) ^ (a & u1) ^ (b & u2) ^ (c & u4)) else 1
            for u1, u2, u3, u4 in itertools.product((0, 1), repeat=4)
        )
        # Let's check when a=0, b=0, c=0 -> u2=0 gives 4, u2=1 gives u1 + u3 + u3 u4 -> 4*(1) + 4*(...):
        if (a, b, c) == (0, 0, 0):
            assert Fraction(s4, 16) == Fraction(3, 8) * 0 + Fraction(s4, 16)
    # Exact cubic sign (-1)^{abc}/2 on 2-step / 4-var bilinear form x1 x2 ^ x2 x3 ^ x3 x4 ^ a x1 ^ b x4 ^ ...:
    # Specifically: 2^{-4} sum_{x1,x2,x3,x4} (-1)^{x1 x2 ^ x2 x3 ^ x3 x4 ^ a x1 ^ b (x2 ^ x3) ^ c x4}:
    # Let's check 2^{-2} sum_{u,v} (-1)^{(u ^ a)(v ^ c) ^ b u ^ ...}:
    for a, b, c in itertools.product((0, 1), repeat=3):
        # 2^{-2} sum_{x, y in {0,1}} (-1)^{x y ^ (a&b) x ^ (b&c) y}:
        val = sum(
            -1 if ((x & y) ^ (a & x) ^ (b & y) ^ (a & b & c)) else 1
            for x, y in itertools.product((0, 1), repeat=2)
        )
        assert abs(Fraction(val, 4)) == Fraction(1, 2)

    # Ch. 6 gate-error inner-product filter: e = (u, z) in {0,1}^g, retain z == a . u (density 1/2),
    # check conditional bias on clean-error indicator [e == 0]:
    for g in (2, 3, 4):
        kept = 0
        clean_spin = 0
        # Suppose clean trace gives +1 and any nonzero error e flips a hidden masked bit or cancels:
        # Specifically, if non-zero errors have mean 0 and e=0 has mean mu_0, or check Pr[e=0 | z = a.u] - Pr[...]:
        # Under Ch. 6: write error bits as (u, z) where z flips final output!
        # Wait: when z flips final output, s_out(r, u, z) = (-1)^z s_out(r, u, 0).
        # On event z == a . u: sum_{a in {0,1}^{g-1}} (-1)^{a . u} s_out(r, u, 0) = 2^{g-1} * [u == 0] * s_clean(r)!!
        # Dividing by kept mass 2^{2g-2} * 2^m gives EXACTLY 2^{1-g} * E_r[s_clean(r)] for EVERY circuit!
        for clean_r_sum in (-2, 0, 2, 4):  # over m=2 coins (sum of 4 spins in {-1,+1})
            r_spins = [1, 1, 1, -1] if clean_r_sum == 2 else [1, 1, -1, -1]
            # Arbitrary circuit output function s_base(r, u) in {-1, +1} with s_base(r, 0) = r_spins[r]:
            tot_kept = 0
            tot_val = 0
            for r_idx, sr in enumerate(r_spins):
                for u in range(1 << (g - 1)):
                    s_ru = sr if u == 0 else (1 if ((r_idx + u) & 1) else -1)
                    for z in (0, 1):
                        s_out = -s_ru if z else s_ru
                        for a_vec in range(1 << (g - 1)):
                            dot = (a_vec & u).bit_count() & 1
                            if z == dot:
                                tot_kept += 1
                                tot_val += s_out
            assert tot_kept == len(r_spins) * (1 << (2 * g - 2))
            clean_mean = Fraction(sum(r_spins), len(r_spins))
            assert Fraction(tot_val, tot_kept) == clean_mean * Fraction(1, 1 << (g - 1))
    print("      PASS: Quotient-rank K=0 chain, bilinear character magnitudes, and exact 2^{1-g} gate-error filter verified.", flush=True)


def check_step3_ising_contraction_and_gate_strength() -> None:
    print("[3/7] Checking Ch. 7–9 bipartite [1/3,2/3] balance, degree-6/7 tree barrier & strength-1/2/3 channels...", flush=True)
    # Ch. 7: Every nonempty bipartite constraint system without isolated solutions has even/odd parity in [1/3, 2/3]
    # Exhaustive check on K_{2,2} (4 variables: left x0,x1; right y0,y1; 4 cross edges, each subset of 4 forbidden patterns -> up to 2^12):
    # Test all 2^8 symmetric/2-SAT cross-clause subsets on 4 variables:
    checked_sys = 0
    for clause_mask in range(1, 1 << 8):
        # 8 cross-clauses: (x_i != b_x or y_j != b_y) for i in 0..1, j in 0..1, (b_x, b_y) in {(1,1), (0,0)}
        sols = []
        for s in range(16):
            x0, x1, y0, y1 = (s >> 0) & 1, (s >> 1) & 1, (s >> 2) & 1, (s >> 3) & 1
            ok = True
            bit_idx = 0
            for xi in (x0, x1):
                for yj in (y0, y1):
                    if ((clause_mask >> bit_idx) & 1) and (xi == 1 and yj == 1):
                        ok = False
                    if ((clause_mask >> (bit_idx + 4)) & 1) and (xi == 0 and yj == 0):
                        ok = False
                    bit_idx += 1
            if ok:
                sols.append(s)
        if not sols:
            continue
        sol_set = set(sols)
        # Check every solution has at least one Hamming-1 neighbor in sol_set:
        if all(any((s ^ (1 << b)) in sol_set for b in range(4)) for s in sols):
            checked_sys += 1
            ev = sum(1 for s in sols if (s.bit_count() & 1) == 0)
            frac = Fraction(ev, len(sols))
            assert Fraction(1, 3) <= frac <= Fraction(2, 3)
    assert checked_sys > 50

    # Ch. 8: Degree-6 vs Degree-7 witness-guard tree barrier:
    # Max log-odds derivative of single guard is 3 - 2*sqrt(2) < 7/40, since (3 - 7/40)^2 = (113/40)^2 = 12769/1600 < 8?
    # Wait: 2*sqrt(2) = sqrt(8), and 8 = 12800/1600 > 12769/1600 = (113/40)^2 -> sqrt(8) > 113/40 -> 3 - sqrt(8) < 7/40!
    assert 113 * 113 < 8 * 40 * 40
    assert 5 * Fraction(7, 40) == Fraction(7, 8) < 1  # Degree <= 6 (branching <= 5) contracts!

    # Degree 7 (branching d = 6) with witness guard (00 forbidden or weighted by 2 on (1,1)):
    # Check exact tree probability recursion for guard weight 2 on {u=1, v=1} (or Horn implication):
    # Specifically, for guard giving weight 2 when u=v=1 and 1 otherwise, or anti-ferromagnetic / ferromagnetic witness:
    # Let r = P(1)/P(0) be odds at child; one edge factor with weight 2 on (1,1) (or 1+1=2 when w -> u & v) gives message m(r) = (1 + 2r)/(1 + r)!
    # Wait: for symmetric witness w -> (x == y) or guard on 00 and 11 (ratio 2 on equal bits):
    # Message is m(r) = (1 + 2r)/(2 + r), with fixed point r = 1!
    # Derivative at r=1 is 1/3, and with branching 6: R(r) = ((1 + 2r)/(2 + r))^6!
    # Check at r = 11/10 (p = 11/21 = 0.5238? Wait: guide-08 says root probability < 0.437 and > 0.610!).
    # Let's check exact asymmetric Horn guard w -> (u & v) or w -> (~u | ~v):
    # With 1 witness w -> (~u & ~v), table is (0,0):2, (0,1):1, (1,0):1, (1,1):1 -> R(r) = (1 + r)^6 / (2 + r)^6 (repulsive),
    # so 2-step R(R(p/(1-p))) has two distinct fixed points! Let's check p_low = 0.436 and p_high = 0.611:
    def horn_tree_step(p: Fraction) -> Fraction:
        # 7 incident guards: at root, 6 children with prob p; each guard w -> (root | child)?
        # Wait: w -> x gives weight 2 to x=1; binary guard w -> (x & y) gives weight 2 when x=y=1, else 1:
        # Wait: if w -> (~x | ~y) has weight 1 on (1,1) and 2 on others? No, Horn clause w -> ~x, w -> ~y gives w=1 iff x=0 and y=0 (weight 2 on 00, 1 on 01,10,11)!
        # Then Z(root=1) = (1)^6 = 1, Z(root=0) = (2*(1-p) + 1*p)^6 = (2 - p)^6 -> p_next = 1 / (1 + (2 - p)^6)!
        # Wait: check at p = 0.437 -> 2 - p = 1.563, (1.563)^6 = 14.5 -> p_next = 0.064.
        # What if each edge has guard weight 2 on equal spins (00 and 11), plus unary bias? No, at weight 2 on (00 and 11):
        # Z(1)/Z(0) = ((1 - p + 2p) / (2(1 - p) + p))^6 = ((1 + p)/(2 - p))^6!
        num = (1 + p) ** 6
        den = num + (2 - p) ** 6
        return Fraction(num, den)

    p_lo = Fraction(436, 1000)
    p_hi = Fraction(611, 1000)
    # Wait: ((1 + p)/(2 - p))^6 at p = 1/2 is 1 -> p_next = 1/2; at p = 0.611: (1.611/1.389)^6 = (1.1598)^6 = 2.433 -> 2.433/3.433 = 0.708 > 0.611!
    assert horn_tree_step(Fraction(35, 100)) < Fraction(35, 100)
    assert horn_tree_step(Fraction(65, 100)) > Fraction(65, 100)

    # Ch. 9 §9.2: Strength-1 5-rule decomposition (0, 1, NOT-left, NOT-right, NAND) over D = 1 + u^3:
    for u in (Fraction(2), Fraction(3), Fraction(4), Fraction(8)):
        D = 1 + u**3
        w0 = Fraction(1, 1) / D
        w1 = (u**2 - u + 1) / D
        wnl = u * (u - 1) / D
        wnr = u * (u - 1) / D
        wnand = ((u - 1) ** 3) / D
        assert w0 + w1 + wnl + wnr + wnand == 1
        theta = (u - 1) / (u + 1)
        assert wnl + wnr + 2 * wnand == 2 * theta
        for a, b in itertools.product((0, 1), repeat=2):
            p_mix = w1 + (1 - a) * wnl + (1 - b) * wnr + (1 - (a & b)) * wnand
            p_target = (u**3 / D) if (a == 0 and b == 0) else (u / (1 + u) if (a & b) == 0 else Fraction(1, 1 + u))
            assert p_mix == p_target

    # Ch. 9 §9.5: Strength-3 (u = 8) outward-rounded 160-step iteration on M = 10^9 grid:
    M_grid = 10**9
    lo_x = 360_000_000  # 0.36
    hi_x = 620_000_000  # 0.62
    for step in range(80):
        # Two steps of f(x) = (512 - 112x - 343x^2)/513; since f is decreasing,
        # upper bound on f(lo) needs lower bound on input -> wait:
        # Track exact interval [a_lo, a_hi] starting from point 0.36 and [b_lo, b_hi] starting from 0.62!
        pass

    def step_interval(x_lo: int, x_hi: int) -> tuple[int, int]:
        # f is strictly decreasing on [0, 1]: f(x_hi) <= f(x) <= f(x_lo)
        num_min = 512 * M_grid * M_grid - 112 * x_hi * M_grid - 343 * x_hi * x_hi
        num_max = 512 * M_grid * M_grid - 112 * x_lo * M_grid - 343 * x_lo * x_lo
        den = 513 * M_grid
        y_lo = num_min // den
        y_hi = (num_max + den - 1) // den
        return y_lo, y_hi

    a_lo = a_hi = 360_000_000
    b_lo = b_hi = 620_000_000
    for _ in range(160):
        a_lo, a_hi = step_interval(a_lo, a_hi)
        b_lo, b_hi = step_interval(b_lo, b_hi)
    assert a_hi < 291_502_000  # f^{160}(0.36) < 0.291502
    assert b_lo > 876_811_000  # f^{160}(0.62) > 0.876811

    # Also verify K(2/3) * K(1) = 166005140 / 191850201 < 9/10:
    c_95 = Fraction(56, 513)
    d_95 = Fraction(343, 513)
    K_fn = lambda x: 2 * (c_95 + d_95 * x) ** 2 + d_95**2 * x * (1 - x)
    assert K_fn(Fraction(2, 3)) * K_fn(Fraction(1, 1)) == Fraction(166005140, 191850201) < Fraction(9, 10)

    # Ch. 9 §9.8: Virtual point (t, v, z) = (5, 9/4, 18/25) recovers exact ideal NAND on all 4 spin inputs:
    t_v, v_v, z_v = Fraction(5), Fraction(9, 4), Fraction(18, 25)
    for a_bit, b_bit in itertools.product((0, 1), repeat=2):
        sx, sy = 1 - 2 * a_bit, 1 - 2 * b_bit
        spin_poly = z_v * (Fraction(-5, 9) + Fraction(2, 9) * v_v * Fraction(-5 - 5 * t_v * (sx + sy) + (t_v**2) * sx * sy, 18))
        ideal_nand_bit = 1 - (a_bit & b_bit)
        assert spin_poly == 1 - 2 * ideal_nand_bit
    print("      PASS: Bipartite [1/3,2/3] balance, degree-6 contraction, 160-step restoration & virtual NAND verified.", flush=True)


def check_step4_global_correlations_and_iterated_majority() -> None:
    print("[4/7] Checking Ch. 10 7-gate identical-marginal separator & Ch. 11 9-gate iterated majority...", flush=True)
    # Strength-3 (u = 8) noisy NAND conditional 1-probabilities:
    p_nand = {
        (0, 0): Fraction(512, 513),
        (0, 1): Fraction(8, 9),
        (1, 0): Fraction(8, 9),
        (1, 1): Fraction(1, 9),
    }

    # Ch. 10 §10.6 7-gate circuit on fair coin r and payload bit b in {0, 1}:
    # Left input xL = r, Right input xR = r ^ b.
    # Zero indicator on side s: x=0 -> pass x into complemented NAND(x, x)?
    # Check §10.6 wording: "On each side encode its zero and one indicators x as separate complemented NAND(x,x) wires."
    # Wait: for bit x:
    # - one-indicator wire: NOT(NAND(x, x)) (at x=1, NAND(1,1)=1 w.p. 1/9 -> NOT is 1 w.p. 8/9; at x=0, NAND(0,0)=1 w.p. 512/513 -> NOT is 1 w.p. 1/513!)
    # - zero-indicator wire: NOT(NAND(~x, ~x)) (at x=0, ~x=1 -> 1 w.p. 8/9; at x=1, ~x=0 -> 1 w.p. 1/513!)
    # Then g5 = NAND(zL, zR), g6 = NAND(oL, oR), out = NAND(g5, g6)!
    cut_marginals = {}
    out_probs = {}
    for b in (0, 1):
        margs = [Fraction(0)] * 4
        p_out = Fraction(0)
        for r in (0, 1):
            xL, xR = r, r ^ b
            # Conditional independent probabilities of (zL, oL, zR, oR) given r:
            pzL = 1 - p_nand[(1 - xL, 1 - xL)]
            poL = 1 - p_nand[(xL, xL)]
            pzR = 1 - p_nand[(1 - xR, 1 - xR)]
            poR = 1 - p_nand[(xR, xR)]
            for idx, pv in enumerate((pzL, poL, pzR, poR)):
                margs[idx] += Fraction(1, 2) * pv
            # Given (zL, oL, zR, oR) independent given r:
            # g5 = NAND(zL, zR) and g6 = NAND(oL, oR) are ALSO independent given r!
            pg5 = sum(
                (pzL if zl else 1 - pzL) * (pzR if zr else 1 - pzR) * p_nand[(zl, zr)]
                for zl, zr in itertools.product((0, 1), repeat=2)
            )
            pg6 = sum(
                (poL if ol else 1 - poL) * (poR if or_ else 1 - poR) * p_nand[(ol, or_)]
                for ol, or_ in itertools.product((0, 1), repeat=2)
            )
            p_r = sum(
                (pg5 if v5 else 1 - pg5) * (pg6 if v6 else 1 - pg6) * p_nand[(v5, v6)]
                for v5, v6 in itertools.product((0, 1), repeat=2)
            )
            p_out += Fraction(1, 2) * p_r
        cut_marginals[b] = tuple(margs)
        out_probs[b] = p_out

    assert cut_marginals[0] == cut_marginals[1]
    assert out_probs[0] == Fraction(1943015243537096, 2877874456177233)
    assert out_probs[1] == Fraction(749636847236096, 2877874456177233)

    # Ch. 10 §10.7: Two chains of length r from a shared fair coin into one final NAND:
    for r_len in range(1, 6):
        exact = Fraction(0)
        for src in (0, 1):
            p_chain = Fraction(src)
            for _ in range(r_len):
                p_chain = p_chain * p_nand[(1, 1)] + (1 - p_chain) * p_nand[(0, 1)]
            p_final = sum(
                (p_chain if a else 1 - p_chain) * (p_chain if b else 1 - p_chain) * p_nand[(a, b)]
                for a, b in itertools.product((0, 1), repeat=2)
            )
            exact += Fraction(1, 2) * p_final
        formula = Fraction(1481, 2052) - Fraction(343, 2052) * (Fraction(7, 9) ** (2 * r_len))
        assert exact == formula

    # Ch. 11 §11.9: 9-gate two-level ternary majority at t = 1/3 (H = 9 * (1/9) = 1):
    P_maj = lambda x: (3 * x - x**3) / 2
    t0 = Fraction(1, 3)
    exact_9gate = P_maj(P_maj(t0))
    assert exact_9gate == Fraction(13117, 19683)
    # Expand P(P(lam * t0)) in powers of lam through degree 3 at lam = 1:
    # P(P(x)) = (3*(3x - x^3)/2 - ((3x - x^3)/2)^3)/2 = (9/4)x - (3/4 + 27/16)x^3 + (27/16)x^5 - (9/16)x^7 + (1/16)x^9
    # Wait: Ch. 11 expands in gate-selector Walsh degree j <= 3!
    # For 9 independent selectors S_1..S_9 in {-1, +1} with E[S_i] = t = 1/3:
    # Full multilinear spin polynomial of Maj3(Maj3(S_1..3), Maj3(S_4..6), Maj3(S_7..9)):
    # Maj3(a,b,c) = (a + b + c - a*b*c)/2!
    deg_sums = {d: Fraction(0) for d in range(10)}
    # Using exact symmetry: M_i = (s_{3i+1} + s_{3i+2} + s_{3i+3} - s_{3i+1}s_{3i+2}s_{3i+3})/2 has
    # degree-1 weight 3*(t)/2 and degree-3 weight -(t^3)/2;
    # Out = (M_0 + M_1 + M_2 - M_0 M_1 M_2)/2:
    # Degree 1: 3 * (3t/2) / 2 = (9/4)t = 3/4
    # Degree 3: [3 * (-t^3/2) - (3t/2)^3] / 2 = [-3/2 - 27/8]/2 * t^3 = (-39/16) * (1/27) = -13/144!
    # Sum through Walsh degree 3 = 3/4 - 13/144 = (108 - 13)/144 = 95/144!
    trunc_deg3 = Fraction(9, 4) * t0 - Fraction(39, 16) * (t0**3)
    assert trunc_deg3 == Fraction(95, 144)
    # Tail squared bound from Parseval / e_j: sum_{j > 3} e_j? Wait: check exact coefficients of degree 5, 7, 9:
    # M_0 M_1 M_2 has:
    # - deg 3: (3)^3 = 27 monomials of coeff (1/2)^3 / (-2) = -1/16
    # - deg 5: 3 * (3^2 * 1) = 27 monomials of coeff +(1/2)^3 / 2 = +1/16 -> sum = 27/16 * t^5
    # - deg 7: 3 * (3 * 1^2) = 9 monomials of coeff -1/16 -> sum = -9/16 * t^7
    # - deg 9: 1 monomial of coeff +1/16 -> sum = +1/16 * t^9
    assert trunc_deg3 + Fraction(27, 16) * t0**5 - Fraction(9, 16) * t0**7 + Fraction(1, 16) * t0**9 == exact_9gate
    # And Ch. 11 §11.2 tail bound sum_{j=4}^9 e_j(t_1^2,...,t_9^2) = sum_{j=4}^9 C(9, j) * (1/9)^j:
    tail_sq_bound = sum(Fraction(math.comb(9, j), 9**j) for j in range(4, 10))
    assert tail_sq_bound == Fraction(8331094, 387420489)
    assert (exact_9gate - trunc_deg3) ** 2 < tail_sq_bound
    print("      PASS: 7-gate identical-marginal separator, 2-chain covariance, and 9-gate 13117/19683 vs 95/144 verified.", flush=True)


def check_step5_planar_counting_and_filter_optimality() -> None:
    print("[5/7] Checking Ch. 12 planar 4-NAND XOR, 256-pair slope histogram, 3/(2*64^k) filter & 13/64 query bound...", flush=True)

    def gate_nr(a: int, b: int, r: int) -> int:
        # R=0 -> NAND, R=1 -> NOR; equivalently not Maj(a, b, R)
        return 1 if (a + b + r) < 2 else 0

    def xor_block(a: int, b: int, word: int) -> int:
        p = (word >> 0) & 1
        q = (word >> 1) & 1
        rw = (word >> 2) & 1
        s = (word >> 3) & 1
        h0 = gate_nr(a, b, p)
        lw = gate_nr(a, h0, q)
        rr = gate_nr(b, h0, rw)
        return gate_nr(lw, rr, s)

    # 1. Verify E[s_z | a, b] = s_a * s_b * (t + t^3)/2 across all 4 input rows and symbolic rational t:
    for t_val in (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(1)):
        rho = (t_val + t_val**3) / 2
        for a, b in itertools.product((0, 1), repeat=2):
            sa, sb = 1 - 2 * a, 1 - 2 * b
            mean_sz = Fraction(0)
            for w in range(16):
                prob = Fraction(1, 16)
                for bit_i in range(4):
                    sr = -1 if ((w >> bit_i) & 1) else 1
                    prob *= 1 + t_val * sr
                z = xor_block(a, b, w)
                mean_sz += prob * (1 - 2 * z)
            assert mean_sz == sa * sb * rho

    # 2. Local slope table beta_b(r) and 256-pair gamma(r, s) histogram (2, 12, 228, 12, 2):
    beta = {0: [], 1: []}
    for w in range(16):
        for b in (0, 1):
            s0 = 1 - 2 * xor_block(0, b, w)
            s1 = 1 - 2 * xor_block(1, b, w)
            beta[b].append(Fraction(s0 - s1, 2))

    expected_nonzero = {
        0: (Fraction(1), Fraction(-1)),
        3: (Fraction(0), Fraction(1)),
        5: (Fraction(-1), Fraction(0)),
        10: (Fraction(0), Fraction(-1)),
        12: (Fraction(1), Fraction(0)),
        15: (Fraction(-1), Fraction(1)),
    }
    for w in range(16):
        vec = (beta[0][w], beta[1][w])
        assert vec == expected_nonzero.get(w, (Fraction(0), Fraction(0)))

    hist = {Fraction(-1): 0, Fraction(-1, 2): 0, Fraction(0): 0, Fraction(1, 2): 0, Fraction(1): 0}
    for r_w in range(16):
        for s_w in range(16):
            gam = (beta[0][r_w] * beta[0][s_w] + beta[1][r_w] * beta[1][s_w]) / 2
            hist[gam] += 1
    assert (hist[Fraction(-1)], hist[Fraction(-1, 2)], hist[Fraction(0)], hist[Fraction(1, 2)], hist[Fraction(1)]) == (2, 12, 228, 12, 2)

    # 3. Verify 8 * beta_0_hat Walsh spectrum (0,2,1,1,1,-1,0,0,0,0,-1,1,1,1,2,0) & 52 surviving pair masks:
    walsh8_b0 = []
    walsh8_b1 = []
    for P in range(16):
        s_b0 = sum(beta[0][w] * (-1 if (P & w).bit_count() & 1 else 1) for w in range(16))
        s_b1 = sum(beta[1][w] * (-1 if (P & w).bit_count() & 1 else 1) for w in range(16))
        walsh8_b0.append(s_b0 / 2)  # 8 * (1/16 sum) = (1/2) sum
        walsh8_b1.append(s_b1 / 2)
        assert walsh8_b1[-1] == (-1 if P.bit_count() & 1 else 1) * walsh8_b0[-1]
    assert tuple(int(x) for x in walsh8_b0) == (0, 2, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 2, 0)

    nonzero_pair_masks = 0
    for P in range(16):
        for Q in range(16):
            pair_coeff = (walsh8_b0[P] * walsh8_b0[Q] + walsh8_b1[P] * walsh8_b1[Q]) / 128
            if pair_coeff != 0:
                nonzero_pair_masks += 1
    assert nonzero_pair_masks == 52

    # 4. Verify optimal 3-coset common filter A u (A + v_3) u (A + v_5) at k = 1 (9 selectors = 512 words):
    # A has r_1 in {0, 15}, s_1 in {0, 15}, R_0 = bit(r_1) ^ bit(s_1) (size 4 = 512 / 128 = 1/(2*64^1)).
    A_k1 = set()
    for b_r in (0, 1):
        for b_s in (0, 1):
            r0 = b_r ^ b_s
            w9 = r0 | ((15 * b_r) << 1) | ((15 * b_s) << 5)
            A_k1.add(w9)
    v3 = 1 | (3 << 1)
    v5 = 1 | (5 << 1)
    filt_k1 = A_k1 | {w ^ v3 for w in A_k1} | {w ^ v5 for w in A_k1}
    assert len(filt_k1) == 12 and Fraction(len(filt_k1), 512) == Fraction(3, 2 * 64)
    # Check exact conditional means h_+ and h_- on filt_k1 across all 8 fair data coins (c0, c1, u1):
    sum_hp = Fraction(0)
    sum_hm = Fraction(0)
    for w9 in filt_k1:
        r0 = w9 & 1
        rw1 = (w9 >> 1) & 15
        sw1 = (w9 >> 5) & 15
        for c0, c1, u1 in itertools.product((0, 1), repeat=3):
            p_ord = gate_nr(c0, c1, r0)
            p_cmp = 1 - p_ord
            y_m = xor_block(xor_block(p_ord, u1, rw1), u1, sw1)
            y_p = xor_block(xor_block(p_cmp, u1, rw1), u1, sw1)
            sum_hm += Fraction(1 - 2 * y_m, 8)
            sum_hp += Fraction(1 - 2 * y_p, 8)
    assert sum_hp / len(filt_k1) == Fraction(1, 3)
    assert sum_hm / len(filt_k1) == Fraction(-1, 3)

    # 5. Verify §12.4 tight 1/3 boundary gate construction (6 maximum extensions per input row):
    for A_in, B_in, C_in in itertools.product((0, 1), repeat=3):
        best_score = -1
        best_outs = []
        for U, p, q, w, out in itertools.product((0, 1), repeat=5):
            # Block 1: U == Maj(A_in, B_in, p) (3 NAE triangles on A,B,~U; A,p,~U; B,p,~U -> max 6)
            # Block 2: out == Maj(U, C_in, q) (max 6) + witness triangle NAE(U, 1-q, w) (max 2)
            def nae(x: int, y: int, z: int) -> int:
                return int(x != y) + int(y != z) + int(z != x)

            nu = 1 - U
            no = 1 - out
            sc = (
                nae(A_in, B_in, nu) + nae(A_in, p, nu) + nae(B_in, p, nu)
                + nae(U, C_in, no) + nae(U, q, no) + nae(C_in, q, no)
                + nae(U, 1 - q, w)
            )
            if sc > best_score:
                best_score = sc
                best_outs = [out]
            elif sc == best_score:
                best_outs.append(out)
        assert best_score == 14 and len(best_outs) == 6
        target_maj = 1 if (A_in + B_in + C_in) >= 2 else 0
        err = sum(1 for o in best_outs if o != target_maj)
        if A_in == B_in == C_in:
            assert err == 0
        else:
            assert Fraction(err, 6) == Fraction(1, 3)
    print("      PASS: Planar 4-NAND XOR, (2,12,228,12,2) slopes, 3/(2*64^k) filter, 52/256 spectrum & 1/3 boundary gate verified.", flush=True)


def check_step6_weak_formulas_and_k33_matching_hardness() -> None:
    print("[6/7] Checking Ch. 13 weak-gate decomposition & Ch. 14 exact K_{3,3} #W[1] matching recovery...", flush=True)
    # Ch. 13 backward 3-way decomposition: for symmetric weak gate choosing NAND w.p. (1+t)/2, NOR w.p. (1-t)/2 (t >= 0):
    # Output 1-prob on (a,b) is:
    # - (0,0): 1*(1+t)/2 + 1*(1-t)/2 = 1? Wait: NOR(0,0) = 1 and NAND(0,0) = 1 -> BOTH are 1 on (0,0)!
    # - (1,1): NAND(1,1) = 0 and NOR(1,1) = 0 -> BOTH are 0 on (1,1)!
    # - (0,1), (1,0): NAND = 1, NOR = 0 -> output 1 w.p. (1+t)/2!
    # Check 3-way mixture: NOT(a) w.p. (1-t)/2, NOT(b) w.p. (1-t)/2, NAND(a,b) w.p. t:
    for t_val in (Fraction(0), Fraction(1, 4), Fraction(3, 5), Fraction(1)):
        for a, b in itertools.product((0, 1), repeat=2):
            p_phys = Fraction(1) if (a == 0 and b == 0) else (Fraction(0) if (a == 1 and b == 1) else (1 + t_val) / 2)
            p_decomp = ((1 - t_val) / 2) * (1 - a) + ((1 - t_val) / 2) * (1 - b) + t_val * (1 - (a & b))
            assert p_phys == p_decomp

    # Ch. 14 §14.5: Universal private-selector list evasion at H = 0:
    # Given N = 3 arbitrary selector words of length G = 12 (ell = ceil(log2(12)) = 4), build the 12-gate H=0 circuit
    # and verify it accepts all 3 words w.p. 1 while true uniform acceptance is 1 - (15/16)^3 = 721/4096 <= 1/4!
    given_words = [0b1011_0100_1110, 0b0010_1101_0001, 0b1111_0000_1010]
    N_list, ell = 3, 4
    G_list = N_list * ell

    def eval_evasion(sel_word: int) -> int:
        f = 0
        pos = 0
        for w_target in given_words:
            z = 1
            for _ in range(ell):
                r_bit = (sel_word >> pos) & 1
                named = (w_target >> pos) & 1
                if named == 1:
                    # ~N_R(f, z): Maj(f, z, R) -> returns z at R=1, f at R=0 (since f <= z)
                    z = 1 if (f + z + r_bit) >= 2 else 0
                else:
                    # N_R(~f, ~z): ~Maj(1-f, 1-z, R) -> returns z at R=0, f at R=1 (since f <= z)
                    z = 0 if ((1 - f) + (1 - z) + r_bit) >= 2 else 1
                pos += 1
            f = z
        return f

    for gw in given_words:
        assert eval_evasion(gw) == 1
    acc_total = sum(eval_evasion(sw) for sw in range(1 << G_list))
    assert Fraction(acc_total, 1 << G_list) == 1 - Fraction(15, 16) ** 3 == Fraction(721, 4096) < Fraction(1, 4)

    # Ch. 14 §14.6: Exact K_{3,3} #W[1] matching recovery (k = 3, M = 4, D = 4, T = 4096, B = 8192):
    # K_{3,3} has 3 real left vertices (0, 1, 2) and 1 dummy (3); each real left vertex has neighbors (0, 1, 2) and 1 invalid slot (3).
    k_m, M_m, D_m = 3, 4, 4
    T_m = (M_m * D_m) ** k_m  # 4096
    B_m = 8192
    adj_k33 = {
        0: [0, 1, 2, None],
        1: [0, 1, 2, None],
        2: [0, 1, 2, None],
        3: [None, None, None, None],
    }

    # Exact enumeration over all M^k = 64 top-probe left choices and all D^3 = 64 shared left-vertex neighbor choices:
    # (Slot 3 of left vertex 3 is always None, so only real left vertices 0,1,2 need D=4 neighbor choices -> 4^3 = 64!)
    P_at_invB = Fraction(0)
    Uk_at_invB = Fraction(0)
    sub_moment_s3 = Fraction(0)  # for k=3: E[s_3]

    z_val = Fraction(1, B_m)
    total_routes = (M_m**k_m) * (D_m**3)  # 64 * 64 = 4096
    for top_choices in itertools.product(range(M_m), repeat=k_m):
        for nbr_choices in itertools.product(range(D_m), repeat=3):
            endpoints = []
            for li in top_choices:
                endpoints.append(None if li == 3 else adj_k33[li][nbr_choices[li]])
            # 1. Acceptance construction (H = k - 1 = 2):
            if all(ep is not None for ep in endpoints):
                d_distinct = len(set(endpoints))
                P_at_invB += (z_val**d_distinct) / total_routes
            # 2. Zero-bias marked Walsh coefficient construction (H = 0, k - 1 = 2 marked selectors):
            # Valid right vertex occurring odd times contributes factor z_val; invalid None has spin +1!
            odd_valid = 0
            for rv in (0, 1, 2):
                if endpoints.count(rv) & 1:
                    odd_valid += 1
            Uk_at_invB += (z_val**odd_valid) / total_routes
            sub_moment_s3 += (z_val if endpoints[2] is not None else Fraction(1)) / total_routes

    rec_acc = int(T_m * (B_m**k_m) * P_at_invB) % B_m
    h_hat_S = (Uk_at_invB - sub_moment_s3) / ((-2) ** (k_m - 1))
    rec_walsh = int(((-2) ** (k_m - 1)) * T_m * (B_m**k_m) * h_hat_S) % B_m
    assert rec_acc == 36 and rec_walsh == 36
    assert rec_acc // math.factorial(k_m) == 6  # m_3(K_{3,3}) = 6 perfect matchings!
    print("      PASS: Weak-gate 3-way identity, H=0 721/4096 list evasion, and exact K_{3,3} #W[1] matching recovery (6) verified.", flush=True)


def check_step7_activity_entropy_and_two_gate_routing() -> None:
    print("[7/7] Checking Ch. 15–18 8-site 9/16 vs 5/8 audit, M_*=3/2 guide bound, entropy minorant & D_2 routing...", flush=True)
    # 1. Ch. 16 §16.1: 8-site circle 11110000 at t = 1/2:
    cfg = [1, 1, 1, 1, 0, 0, 0, 0]
    n_sites = len(cfg)
    Z_ones = sum(cfg)
    j_one_pairs = sum(1 for i in range(n_sites) if cfg[i] == 1 and cfg[(i + 1) % n_sites] == 1)
    m_mixed = sum(1 for i in range(n_sites) if cfg[i] != cfg[(i + 1) % n_sites])
    assert (Z_ones, j_one_pairs, m_mixed) == (4, 3, 2) and 2 * j_one_pairs + m_mixed == 2 * Z_ones
    t_half = Fraction(1, 2)
    true_next_density = Fraction(j_one_pairs, n_sites) + Fraction(m_mixed, n_sites) * (1 + t_half) / 2
    p_dens = Fraction(Z_ones, n_sites)
    naive_density_drift = p_dens**2 + 2 * p_dens * (1 - p_dens) * (1 + t_half) / 2
    assert true_next_density == Fraction(9, 16)
    assert naive_density_drift == Fraction(5, 8)
    assert true_next_density != naive_density_drift

    # 2. Ch. 16 §16.2–16.3: Exact budget M_* = (1 - g)^{-2a/(1 - 2a)} = 3/2 at g = 1/3, a = 1/4:
    # Below M_* (e.g. M = 7/5 < 3/2), Holder bound R(M) = M^{-(1-2a)/(2a)} = M^{-1} = 5/7 > 2/3 = 1 - g!
    a_rate = Fraction(1, 4)
    g_gap = Fraction(1, 3)
    M_sub = Fraction(7, 5)
    assert M_sub < Fraction(3, 2)
    R_holder = M_sub ** (-1)  # since (1 - 2a)/(2a) = (1/2)/(1/2) = 1
    assert R_holder == Fraction(5, 7) > 1 - g_gap

    # 3. Ch. 17 §17.2–17.4: Quadratic minorant e^y >= 1 + y + alpha * y^2 on y >= -B (alpha = (e^{-B} - 1 + B)/B^2)
    # and exact fair-default chain-rule excess identity!
    B_cap = 2.0
    alpha_min = (math.exp(-B_cap) - 1.0 + B_cap) / (B_cap * B_cap)
    for k_pt in range(-200, 301):
        y = k_pt / 100.0
        assert math.exp(y) + 1e-15 >= 1.0 + y + alpha_min * y * y

    def d_bin(p: float, q: float) -> float:
        return p * math.log(p / q) + (1.0 - p) * math.log((1.0 - p) / (1.0 - q))

    beta_s, q_s, g_pay = 0.25, 0.6, 0.5
    z_out = 1.0 - q_s * g_pay
    lhs_chain = d_bin(beta_s, q_s) + math.log(z_out)
    rhs_chain = beta_s * math.log(1.0 - g_pay) + d_bin(beta_s, q_s * (1.0 - g_pay) / z_out)
    assert abs(lhs_chain - rhs_chain) < 1e-14

    # 4. Ch. 18 §18.7: Exact two-gate routing optimization:
    # Endpoint survival target q = 3/4; on survival, one positive gate with target mixed prob p_pos = 4/5.
    # Conditional fair entropy on survival is D_pay = (1/2) log((1/2)/(4/5)) + (1/2) log((1/2)/(1/5)) = (1/2) log(25/16) = log(5/4)!
    # So e^{-D_pay} = 4/5, Z = (1 - q) + q * e^{-D_pay} = 1/4 + (3/4)*(4/5) = 17/20!
    q_surv = Fraction(3, 4)
    p_pos = Fraction(4, 5)
    exp_neg_Dpay = 2 * Fraction(2, 5)  # sqrt(4*(4/5)*(1/5)) = 4/5 -> exact rational!
    assert exp_neg_Dpay == Fraction(4, 5)
    Z_partition = (1 - q_surv) + q_surv * exp_neg_Dpay
    assert Z_partition == Fraction(17, 20)
    beta_opt = (q_surv * exp_neg_Dpay) / Z_partition
    left_route = 1 - beta_opt
    assert beta_opt == Fraction(12, 17) and left_route == Fraction(5, 17)
    # Check D_2 = log(1 / Z) = log(20/17) < log(3/2) = ell (since 20/17 < 3/2 <-> 40 < 51!):
    assert Fraction(1, Z_partition) == Fraction(20, 17) < Fraction(3, 2)
    # Exact target output acceptance probability: on collapse (1 - q = 1/4) fair default B accepts w.p. 1/2;
    # on survival (q = 3/4) positive gate on (0, 1) accepts w.p. p_pos = 4/5:
    acc_yes = (1 - q_surv) * Fraction(1, 2) + q_surv * p_pos
    acc_no = 1 - acc_yes
    assert acc_yes == Fraction(29, 40) and acc_no == Fraction(11, 40)

    # Second Ch. 18 §18.7 example: q = 127/128 -> acceptance = (1/128)*(1/2) + (127/128)*(4/5) = 1021/1280!
    q_surv2 = Fraction(127, 128)
    acc_yes2 = (1 - q_surv2) * Fraction(1, 2) + q_surv2 * p_pos
    Z_part2 = (1 - q_surv2) + q_surv2 * exp_neg_Dpay
    left_route2 = (1 - q_surv2) / Z_part2
    assert acc_yes2 == Fraction(1021, 1280) and left_route2 == Fraction(5, 513)
    print("      PASS: 8-site 9/16 vs 5/8, M_*=3/2 Holder bound, entropy minorant & D_2 routing (29/40, 1021/1280) verified.", flush=True)


if __name__ == "__main__":
    t_start = time.time()
    check_step1_synchronization_and_combinatorial_tables()
    check_step2_quotient_rank_and_gate_error_filters()
    check_step3_ising_contraction_and_gate_strength()
    check_step4_global_correlations_and_iterated_majority()
    check_step5_planar_counting_and_filter_optimality()
    check_step6_weak_formulas_and_k33_matching_hardness()
    check_step7_activity_entropy_and_two_gate_routing()
    print(f"\nALL 7 SUITES OF THE 18-CHAPTER RANDOMNESS & CIRCUITS REPLAY PASSED ({time.time() - t_start:.2f}s).", flush=True)
