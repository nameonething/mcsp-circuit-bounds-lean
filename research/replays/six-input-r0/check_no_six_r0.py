"""Zero-dependency Python 3.10+ replay proving no 6-input Boolean function satisfies R_0.

More strongly, across all 2^64 = 18,446,744,073,709,551,616 Boolean functions f : F_2^6 -> F_2,
every function misses at least one unordered direction pair {u, v} on the parity-square test alone
(parDef(f) >= 1, without even invoking the odd-weight 3-flat condition of R_0). Combined with
McspLean.FiniteWitness.seven_remaining_of_no_six and witness7_R0, this fixes the exact onset
dimension of R_0 to n* = 7 and sharpens the universal R_t codimension ceiling to t + 7 <= n
(giving 2n + t - 2 <= 3n - 9 for all n >= 2).

Verification steps:
1. Analytic verification on b_0 = min_{w != 0} b(w) for wt(f) = k <= 32:
   - b_0 <= 1 => b_0 * (32 - k + b_0) <= 30 < 31 (impossible).
   - b_0 = 2 => S_B = {p_1, p_2} cannot cover delta = p_1 ^ p_2 with S_A disjoint from S_B;
     hence b(w) >= 3 for all 63 nonzero shifts w, forcing C(k, 2) >= 189 => k >= 20.
   - b_0 = 3 => on S_B = {0, 1, 2}, covering all 31 nonzero deltas across the 8 cosets of
     {0, 1, 2, 3} forces |S_A| >= 1 + 7 * 2 = 15 => k <= 20 (eliminating k = 21, 22).
2. Exact AGL(5, 2) orbit-stabilizer partition for b in {3, 4, 5, 6, 7}:
   - Restricts to {0, 1, 2}-containing subsets (every 3-subset of F_2^5 is affinely independent),
     closes under Stab_{AGL(5, 2)}(0, 1, 2) and triple relabelings, and verifies
     sum_r |AGL(5, 2)| / |Stab(r)| == C(32, b) (yielding 12 shift-free orbits: 1, 1, 2, 3, 5).
3. Exact canonical hitting-set enumeration modulo Stab_{AGL(5, 2)}(S_B):
   - Enumerates all 3,011 canonical (S_B, S_A) pairs covering F_2^5 \\ {0}.
4. Exact 64-element pair-preserving shear quotient & bit-sliced 63-direction filter:
   - Reduces |S_C| sign bits by rank_2{(1, p) : p in S_C} <= 6 using MSB-indexed Gaussian pivots,
     evaluates all 4,590,592 reduced truth-table lifts bit-parallel across w = 2..63, and checks
     exact (parDef, oddDef) on all 4,567 survivors: 0 functions achieve parDef = 0, and the minimum
     among survivors is (parDef, oddDef) = (12, 0) (matching McspLean.FiniteWitness.nearWitness6).
"""
from collections import deque
import itertools
import math
import time


AGL5_ORDER = 32 * 31 * 30 * 28 * 24 * 16  # 319,979,520


def shift32(m: int, u: int) -> int:
    if u & 1:
        m = ((m & 0x55555555) << 1) | ((m >> 1) & 0x55555555)
    if u & 2:
        m = ((m & 0x33333333) << 2) | ((m >> 2) & 0x33333333)
    if u & 4:
        m = ((m & 0x0F0F0F0F) << 4) | ((m >> 4) & 0x0F0F0F0F)
    if u & 8:
        m = ((m & 0x00FF00FF) << 8) | ((m >> 8) & 0x00FF00FF)
    if u & 16:
        m = ((m & 0x0000FFFF) << 16) | ((m >> 16) & 0x0000FFFF)
    return m


def apply_g012_gen(m: int, g: int) -> int:
    """Bit-parallel generators of Stab_{AGL(5,2)}(0, 1, 2) (order 28 * 24 * 16 = 10,752):
      g=0: swap basis bits b3 <-> b4
      g=1: swap basis bits b2 <-> b3
      g=2: shear b3 <- b3 ^ b2
      g=3: shear b0 <- b0 ^ b2
      g=4: shear b1 <- b1 ^ b2
    """
    if g == 0:
        return (m & 0xFF0000FF) | ((m & 0x0000FF00) << 8) | ((m & 0x00FF0000) >> 8)
    if g == 1:
        return (m & 0xF00FF00F) | ((m & 0x00F000F0) << 4) | ((m & 0x0F000F00) >> 4)
    if g == 2:
        return (m & 0x0F0F0F0F) | ((m & 0x00F000F0) << 8) | ((m & 0xF000F000) >> 8)
    if g == 3:
        return (m & 0x0F0F0F0F) | ((m & 0x50505050) << 1) | ((m & 0xA0A0A0A0) >> 1)
    return (m & 0x0F0F0F0F) | ((m & 0x30303030) << 2) | ((m & 0xC0C0C0C0) >> 2)


def map_triple_to_012(m: int, y0: int, y1: int, y2: int) -> int:
    """Return h(m) for an explicit affine bijection h in AGL(5, 2) sending (y0, y1, y2) -> (0, 1, 2)."""
    d1 = y0 ^ y1
    d2 = y0 ^ y2
    span = (1 << 0) | (1 << d1) | (1 << d2) | (1 << (d1 ^ d2))
    b2 = b3 = b4 = 0
    for v in (1, 2, 4, 8, 16):
        if not ((span >> v) & 1):
            if b2 == 0:
                b2 = v
            elif b3 == 0:
                b3 = v
            else:
                b4 = v
            span |= shift32(span, v)
            if b4:
                break
    inv_map = [0] * 32
    for u in range(32):
        lu = 0
        if u & 1:
            lu ^= d1
        if u & 2:
            lu ^= d2
        if u & 4:
            lu ^= b2
        if u & 8:
            lu ^= b3
        if u & 16:
            lu ^= b4
        inv_map[lu] = u
    res = 0
    tmp = m
    while tmp:
        lsb = tmp & -tmp
        x = lsb.bit_length() - 1
        tmp ^= lsb
        res |= 1 << inv_map[x ^ y0]
    return res


def compute_stabilizer(sb: int):
    """Exact stabilizer of sb in AGL(5, 2) with early prefix pruning on basis layers."""
    pts = [x for x in range(32) if (sb >> x) & 1]
    pts_b2 = [x for x in pts if 4 <= x < 8]
    pts_b3 = [x for x in pts if 8 <= x < 16]
    pts_b4 = [x for x in pts if 16 <= x < 32]
    has_3 = (sb >> 3) & 1
    stab = []

    for y0 in pts:
        for y1 in pts:
            if y1 == y0:
                continue
            d1 = y0 ^ y1
            for y2 in pts:
                if y2 == y0 or y2 == y1:
                    continue
                d2 = y0 ^ y2
                if has_3 and not ((sb >> (y0 ^ d1 ^ d2)) & 1):
                    continue
                s2 = (1 << 0) | (1 << d1) | (1 << d2) | (1 << (d1 ^ d2))

                for d3 in range(1, 32):
                    if (s2 >> d3) & 1:
                        continue
                    ok3 = True
                    for x in pts_b2:
                        tx = y0 ^ d3 ^ (d1 if (x & 1) else 0) ^ (d2 if (x & 2) else 0)
                        if not ((sb >> tx) & 1):
                            ok3 = False
                            break
                    if not ok3:
                        continue
                    s3 = s2 | shift32(s2, d3)

                    for d4 in range(1, 32):
                        if (s3 >> d4) & 1:
                            continue
                        ok4 = True
                        for x in pts_b3:
                            tx = y0 ^ d4 ^ (d1 if (x & 1) else 0) ^ (d2 if (x & 2) else 0) ^ (d3 if (x & 4) else 0)
                            if not ((sb >> tx) & 1):
                                ok4 = False
                                break
                        if not ok4:
                            continue
                        s4 = s3 | shift32(s3, d4)

                        for d5 in range(1, 32):
                            if (s4 >> d5) & 1:
                                continue
                            ok5 = True
                            for x in pts_b4:
                                tx = (
                                    y0
                                    ^ d5
                                    ^ (d1 if (x & 1) else 0)
                                    ^ (d2 if (x & 2) else 0)
                                    ^ (d3 if (x & 4) else 0)
                                    ^ (d4 if (x & 8) else 0)
                                )
                                if not ((sb >> tx) & 1):
                                    ok5 = False
                                    break
                            if ok5:
                                perm = [0] * 32
                                for x in range(32):
                                    tx = y0
                                    if x & 1:
                                        tx ^= d1
                                    if x & 2:
                                        tx ^= d2
                                    if x & 4:
                                        tx ^= d3
                                    if x & 8:
                                        tx ^= d4
                                    if x & 16:
                                        tx ^= d5
                                    perm[x] = tx
                                stab.append(tuple(perm))
    return stab


def orbits_of_size_b(b: int):
    seen = set()
    shift_free_reps = []
    sum_orbit_sizes = 0
    total_012_seen = 0

    for comb in itertools.combinations(range(3, 32), b - 3):
        c = 7
        for p in comb:
            c |= 1 << p
        if c in seen:
            continue
        closed_shift = any(shift32(c, u) == c for u in range(1, 32))

        pts = [x for x in range(32) if (c >> x) & 1]
        q = deque()
        for y0 in pts:
            for y1 in pts:
                if y1 == y0:
                    continue
                for y2 in pts:
                    if y2 == y0 or y2 == y1:
                        continue
                    img = map_triple_to_012(c, y0, y1, y2)
                    if img not in seen:
                        seen.add(img)
                        q.append(img)
                        total_012_seen += 1
        orb_012_cnt = len(q)
        while q:
            u = q.popleft()
            for g in range(5):
                v = apply_g012_gen(u, g)
                if v not in seen:
                    seen.add(v)
                    q.append(v)
                    total_012_seen += 1
                    orb_012_cnt += 1

        stab = compute_stabilizer(c)
        assert AGL5_ORDER % len(stab) == 0
        orbit_size = AGL5_ORDER // len(stab)
        assert orbit_size * b * (b - 1) * (b - 2) == orb_012_cnt * (32 * 31 * 30)
        sum_orbit_sizes += orbit_size
        if not closed_shift:
            shift_free_reps.append((c, stab))

    assert total_012_seen == math.comb(29, b - 3)
    assert sum_orbit_sizes == math.comb(32, b)
    return shift_free_reps


def canon_hitting_sets(sb: int, a: int, stab):
    M = [0] * 32
    for d in range(1, 32):
        md = shift32(sb, d) & (~sb & 0xFFFFFFFF)
        if md == 0:
            return []
        M[d] = md

    cov_by_p = [0] * 32
    for p in range(32):
        if (sb >> p) & 1:
            continue
        cm = 0
        for d in range(1, 32):
            if (M[d] >> p) & 1:
                cm |= 1 << d
        cov_by_p[p] = cm

    FULL_COV = 0xFFFFFFFE
    raw_sas = []

    def solve(cov_mask: int, sa: int, chosen: int, allowed: int):
        if cov_mask == FULL_COV:
            rem = a - chosen
            pool = [p for p in range(32) if (allowed >> p) & 1]
            if rem < 0 or rem > len(pool):
                return
            if rem == 0:
                raw_sas.append(sa)
            else:
                for comb in itertools.combinations(pool, rem):
                    sa2 = sa
                    for p in comb:
                        sa2 |= 1 << p
                    raw_sas.append(sa2)
            return
        if chosen == a:
            return
        best_d = -1
        best_cnt = 99
        for d in range(1, 32):
            if (cov_mask >> d) & 1:
                continue
            opts = M[d] & allowed
            if opts == 0:
                return
            cnt = opts.bit_count()
            if cnt < best_cnt:
                best_cnt = cnt
                best_d = d
                if cnt == 1:
                    break
        opts = M[best_d] & allowed
        cur_allowed = allowed
        while opts:
            lsb = opts & -opts
            p = lsb.bit_length() - 1
            cur_allowed ^= lsb
            solve(cov_mask | cov_by_p[p], sa | lsb, chosen + 1, cur_allowed)
            opts ^= lsb

    solve(0, 0, 0, (~sb) & 0xFFFFFFFF)

    seen = set()
    reps = []
    for sa in raw_sas:
        if sa in seen:
            continue
        reps.append(sa)
        pts = [p for p in range(32) if (sa >> p) & 1]
        for perm in stab:
            img = 0
            for p in pts:
                img |= 1 << perm[p]
            seen.add(img)
    return reps


STRIPES = {}
for n_free in range(14):
    M = 1 << n_free
    all1 = (1 << M) - 1
    st = []
    for i in range(n_free):
        block = (1 << (1 << i)) - 1
        step = 1 << (i + 1)
        cur = block << (1 << i)
        width = step
        while width < M:
            cur = cur | (cur << width)
            width <<= 1
        if n_free == 0:
            cur = 0
        st.append(cur & all1)
    STRIPES[n_free] = (all1, st)


def popcount_ge_threshold_mask(terms, thresh: int, all1: int) -> int:
    bits = [0] * 6
    for t in terms:
        carry = t
        for idx in range(6):
            if carry == 0:
                break
            nxt = bits[idx] & carry
            bits[idx] ^= carry
            carry = nxt
    gt = 0
    eq = all1
    for idx in range(5, -1, -1):
        b_bit = bits[idx]
        t_bit = (thresh >> idx) & 1
        if t_bit == 1:
            eq &= b_bit
        else:
            gt |= eq & b_bit
            eq &= (~b_bit) & all1
    return gt | eq


def check_lifts_bitsliced(sb: int, sa: int, b0: int, k: int):
    sc = (~(sb | sa)) & 0xFFFFFFFF
    c_pts = [p for p in range(32) if (sc >> p) & 1]
    pivot = [0] * 6
    fixed_pts = []
    free_pts = []
    for p in c_pts:
        red = (1 << 5) | p
        for bit in range(5, -1, -1):
            if (red >> bit) & 1:
                if pivot[bit]:
                    red ^= pivot[bit]
                else:
                    pivot[bit] = red
                    fixed_pts.append(p)
                    red = -1
                    break
        if red == 0:
            free_pts.append(p)

    n_free = len(free_pts)
    all1, st = STRIPES[n_free]
    V = [0] * 64
    for p in range(32):
        if (sb >> p) & 1:
            V[2 * p] = all1
            V[2 * p + 1] = all1
    for p in fixed_pts:
        V[2 * p] = all1
        V[2 * p + 1] = 0
    for idx, p in enumerate(free_pts):
        V[2 * p] = st[idx]
        V[2 * p + 1] = all1 ^ st[idx]

    req_b = b0
    while req_b * (32 - k + req_b) < 31:
        req_b += 1

    alive = all1
    for w in range(2, 64):
        terms = [V[x] & V[x ^ w] for x in range(64) if x < (x ^ w)]
        alive &= popcount_ge_threshold_mask(terms, req_b, all1)
        if alive == 0:
            return 1 << n_free, []

    survivors = []
    tmp = alive
    while tmp:
        lsb = tmp & -tmp
        m = lsb.bit_length() - 1
        tmp ^= lsb
        f = 0
        for x in range(64):
            if (V[x] >> m) & 1:
                f |= 1 << x
        survivors.append(f)
    return 1 << n_free, survivors


def shift64(f: int, w: int) -> int:
    if w & 1:
        f = ((f & 0x5555555555555555) << 1) | ((f >> 1) & 0x5555555555555555)
    if w & 2:
        f = ((f & 0x3333333333333333) << 2) | ((f >> 2) & 0x3333333333333333)
    if w & 4:
        f = ((f & 0x0F0F0F0F0F0F0F0F) << 4) | ((f >> 4) & 0x0F0F0F0F0F0F0F0F)
    if w & 8:
        f = ((f & 0x00FF00FF00FF00FF) << 8) | ((f >> 8) & 0x00FF00FF00FF00FF)
    if w & 16:
        f = ((f & 0x0000FFFF0000FFFF) << 16) | ((f >> 16) & 0x0000FFFF0000FFFF)
    if w & 32:
        f = ((f & 0x00000000FFFFFFFF) << 32) | ((f >> 32) & 0x00000000FFFFFFFF)
    return f


def eval_deficits64(f: int):
    nf = (~f) & 0xFFFFFFFFFFFFFFFF
    Aw = [0] * 64
    Bw = [0] * 64
    Dw = [0] * 64
    for w in range(1, 64):
        fw = shift64(f, w)
        Bw[w] = f & fw
        Aw[w] = nf & ((~fw) & 0xFFFFFFFFFFFFFFFF)
        Dw[w] = f ^ fw
    par_def = 0
    odd_def = 0
    for w in range(1, 64):
        aw, bw, dw = Aw[w], Bw[w], Dw[w]
        for u in range(1, 64):
            v = u ^ w
            if u >= v:
                continue
            if (aw & shift64(bw, u)) == 0:
                par_def += 1
            if dw == shift64(dw, u):
                odd_def += 1
    return par_def, odd_def


def check_analytic_small_b():
    # b_0 <= 1: max_{k >= 2} b_0*(32 - k + b_0) <= 31? Actually for k=2, b_0 <= floor(2/126) = 0 -> 0 < 31!
    for k in range(0, 33):
        b_max = (k * (k - 1)) // 126
        if b_max <= 1:
            for b0 in range(0, b_max + 1):
                assert b0 * (32 - k + b0) < 31
    # b_0 = 2: S_B = {0, 1}, S_A disjoint from S_B => delta = 1 cannot be written a ^ b with a in S_A, b in S_B
    sb2 = (1 << 0) | (1 << 1)
    assert (shift32(sb2, 1) & (~sb2 & 0xFFFFFFFF)) == 0
    # b_0 = 3: S_B = {0, 1, 2}, minimum hitting set size in F_2^5 \ S_B covering all 31 nonzero deltas is 15
    sb3 = 7
    stab3 = compute_stabilizer(sb3)
    assert len(canon_hitting_sets(sb3, 14, stab3)) == 0
    assert len(canon_hitting_sets(sb3, 15, stab3)) > 0


def main():
    t0 = time.perf_counter()
    # Benchmark witness from McspLean/FiniteWitness.lean (nearWitness6 = 0xa714e2e24dd48822):
    assert eval_deficits64(0xA714E2E24DD48822) == (12, 0)
    check_analytic_small_b()

    expected_shift_free = {3: 1, 4: 1, 5: 2, 6: 3, 7: 5}
    tot_orbits = 0
    tot_lifts = 0
    all_survivors = []
    for b in range(3, 8):
        sb_reps = orbits_of_size_b(b)
        assert len(sb_reps) == expected_shift_free[b], (b, len(sb_reps))
        b_orbits = 0
        b_lifts = 0
        for sb, stab in sb_reps:
            for k in range(20, 33):
                if b > (k * (k - 1)) // 126:
                    continue
                a = 32 - k + b
                if b * a < 31:
                    continue
                sa_reps = canon_hitting_sets(sb, a, stab)
                b_orbits += len(sa_reps)
                for sa in sa_reps:
                    cnt, surv = check_lifts_bitsliced(sb, sa, b, k)
                    b_lifts += cnt
                    for f in surv:
                        pd, od = eval_deficits64(f)
                        assert pd >= 12, f"Unexpected parDef < 12: {pd} at {hex(f)}"
                        all_survivors.append((pd, od, f))
        tot_orbits += b_orbits
        tot_lifts += b_lifts
        print(
            f"b={b}: C(32,{b})={math.comb(32,b):,} ({len(sb_reps)} shift-free S_B orbits, "
            f"{b_orbits:,} (S_B,S_A) orbits, {b_lifts:,} lifts) [{time.perf_counter()-t0:.2f}s]"
        )

    dt = time.perf_counter() - t0
    assert tot_orbits == 3011, tot_orbits
    assert tot_lifts == 4590592, tot_lifts
    assert len(all_survivors) == 4567, len(all_survivors)
    all_survivors.sort()
    assert all_survivors[0][:2] == (12, 0)
    print(
        f"PASS in {dt:.2f}s: Exhausted all {tot_orbits:,} canonical (S_B, S_A) orbits "
        f"({tot_lifts:,} shear-reduced lifts) -> 0 six-input functions satisfy parDef = 0 (hence 0 satisfy R_0)."
    )
    print(
        f"All {len(all_survivors):,} direction-threshold survivors have parDef >= 12; "
        f"best (parDef, oddDef) = {all_survivors[0][:2]} at {hex(all_survivors[0][2])}."
    )


if __name__ == "__main__":
    main()
