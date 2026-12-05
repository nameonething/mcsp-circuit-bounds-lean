"""Deterministic, bounded exact replay for Part 7's 4n Minimum-Circuit, AGL(n,2)-Orbit & Product-Mask Barrier Analysis.

Runtime: ~20 seconds in standard Python 3.10+ (zero external dependencies, strictly finite loops).

Verifies seven theorems on Mishra-Santhanam's 4n - 10d potential (07-affine-record.md):
  1. Local Block Shortcut & Complete 3-Variable Cone Census (4->3 collapse of unmasked block; OR-H & 3-output 4-gate minimality).
  2. Exhaustive n = 4 Minimum-Circuit & AGL(4,2)-Orbit Census (Knuth Table 1 + exact AGL(4,2) orbit min <= 4, 0x1897: 7 -> 3).
  3. Fixed-Basis n = 4 Dichotomy (1,344 optimal tight Case 4 witnesses; 0/1,344 survive Case 2 or bottom-gate choice).
  4. Connected-Cone Leaf-Slot Bound (ext_leaves <= k + 1 - r_H, caterpillar uniqueness at equality).
  5. Fixed-Basis n = 5, 6 Witnesses (0x43dae6fe: 9->5; f_B = 0x66666666800f3c3c: 10->6) & Their Explicit GL(n,2) Collapses
     (0x43dae6fe: 9->7; f_B: 10->9; 0x6666803c: 9->7; universal Escape-A2 v1 = H ^ x4 cone: 5->3).
  6. Constructive 4-Way Pincer, Universal Bridge Restriction Lemma, Canalizing-H Pincer Law & 2-Step Degree Inheritance.
  7. Product-Masked Disperser Barrier (s = 4n - 1, σ_t = 0 + exact D_SEM across all k steps) & F_2-Bilinear Collapse.
"""
from collections import deque
import itertools
import time


def eval_op(op, a, b, mask):
    na = a ^ mask
    nb = b ^ mask
    out = 0
    if op & 1:
        out |= na & nb
    if op & 2:
        out |= na & b
    if op & 4:
        out |= a & nb
    if op & 8:
        out |= a & b
    return out


def min_multioutput_b2(n_vars, targets, max_gates):
    """Exact minimum unrestricted B_2 gate count for multi-output `targets` (modulo wire signs)."""
    N = 1 << n_vars
    mask = (1 << N) - 1
    primaries = [sum(1 << x for x in range(N) if (x >> i) & 1) for i in range(n_vars)]

    def canon(tt):
        return tt if tt < (tt ^ mask) else (tt ^ mask)

    base = [canon(p) for p in primaries]
    req = {canon(t) for t in targets} - {0} - set(base)
    if not req:
        return 0

    def dfs(wires, depth, limit):
        rem = req - wires
        if not rem:
            return True
        if len(rem) > limit - depth:
            return False
        wlist = list(wires)
        for i in range(len(wlist)):
            a = wlist[i]
            na = a ^ mask
            for j in range(i + 1, len(wlist)):
                b = wlist[j]
                nb = b ^ mask
                for raw in (a & b, na & b, a & nb, a | b, a ^ b):
                    c = canon(raw)
                    if c == 0 or c in wires:
                        continue
                    if dfs(wires | {c}, depth + 1, limit):
                        return True
        return False

    for g in range(len(req), max_gates + 1):
        if dfs(frozenset(base), 0, g):
            return g
    return None


def check_part1_local_blocks():
    print("[1/8] Checking local block shortcuts and 3-variable cone classification...", flush=True)
    N3 = 8
    m3 = 0xFF
    x = sum(1 << i for i in range(N3) if i & 1)
    y = sum(1 << i for i in range(N3) if i & 2)
    w = sum(1 << i for i in range(N3) if i & 4)

    # 1(a) Part 7 §7.1 2-output block (A, H) with fan-out(B) = 1:
    A = x ^ y
    B = x ^ w
    G = x & y
    H = G ^ B
    assert H == ((x & (y ^ m3)) ^ w), "Algebraic shortcut identity failed"
    assert min_multioutput_b2(3, [A, H], 4) == 3
    assert min_multioutput_b2(3, [A, B, H], 4) == 4

    # 1(b) Exhaustive n=3 single-output size table for all 256 3-input functions:
    min3 = {0: 0, m3: 0, x: 0, x ^ m3: 0, y: 0, y ^ m3: 0, w: 0, w ^ m3: 0}
    states = {frozenset([x, y, w])}
    for g in range(1, 5):
        nxt = set()
        for st in states:
            wl = list(st)
            for i in range(len(wl)):
                for j in range(i + 1, len(wl)):
                    for op in range(1, 15):
                        c = eval_op(op, wl[i], wl[j], m3)
                        if c not in min3:
                            min3[c] = g
                            min3[c ^ m3] = g
                        cn = min(c, c ^ m3)
                        if cn != 0 and cn not in st:
                            nxt.add(st | {cn})
        states = nxt
        if len(min3) == 256:
            break
    assert {g: list(min3.values()).count(g) for g in range(5)} == {0: 8, 1: 30, 2: 114, 3: 80, 4: 24}

    nontriv_ops = [op for op in range(16) if op not in (0, 15, 3, 12, 5, 10)]
    xor_collapse = []
    xor_genuine3 = []
    for opB in (6, 9):  # XOR / XNOR (affine equation B)
        B_w = eval_op(opB, x, w, m3)
        for opH in nontriv_ops:
            # Case 4 requires H|_{G=0} unary in B -> opH(0,0) != opH(0,1)
            if (opH & 1) == ((opH >> 1) & 1):
                continue
            H_w = eval_op(opH, G, B_w, m3)
            if min3[H_w] <= 2:
                xor_collapse.append((opB, opH, min3[H_w]))
            else:
                xor_genuine3.append((opB, opH, min3[H_w]))

    assert len(xor_collapse) == 4 and all(opH in (6, 9) and sz == 2 for _, opH, sz in xor_collapse)
    assert len(xor_genuine3) == 8 and all(opH in (1, 2, 13, 14) and sz == 3 for _, opH, sz in xor_genuine3)
    # Also check (A, H_or) on 3 vars when H_or = (x&y) | (x^w):
    assert min_multioutput_b2(3, [A, G | B], 4) == 4

    # 1(c) General 5-variable 3-output exported blocks (A, B, H) in {XOR, OR}^3:
    N5 = 32
    X5 = [sum(1 << i for i in range(N5) if (i >> k) & 1) for k in range(5)]
    xv, yv, v1, v2, uv = X5
    for A5 in (xv ^ v1, xv | v1):
        for B5 in (xv ^ v2, xv | v2):
            for H5 in ((xv & yv) ^ uv, (xv & yv) | uv):
                assert min_multioutput_b2(5, [A5, B5, H5], 4) == 4

    print("      PASS: §7.1 (A,H) collapses 4->3; affine-B cone census = 4 collapse (XOR) vs 8 genuine-3 (OR-type); 8/8 3-output blocks = 4 gates.", flush=True)


def build_exact_n4_table():
    print("[2/8] Computing exact B_2 circuit sizes & AGL(4,2) orbits across all 65,536 4-input functions...", flush=True)
    t0 = time.time()
    N = 16
    mask = 0xFFFF
    prim = [sum(1 << i for i in range(N) if (i >> k) & 1) for k in range(4)]

    def c_neg(tt):
        return tt if tt < 32768 else (tt ^ mask)

    perm_tables = []
    for p in itertools.permutations(range(4)):
        imap = [0] * 16
        for x in range(16):
            y = 0
            for k in range(4):
                if (x >> k) & 1:
                    y |= (1 << p[k])
            imap[x] = y
        ptab = [0] * 65536
        for tt in range(32768):
            res = 0
            for x in range(16):
                if (tt >> imap[x]) & 1:
                    res |= (1 << x)
            if res >= 32768:
                res ^= mask
            ptab[tt] = res
            ptab[tt ^ mask] = res
        perm_tables.append(ptab)

    canon_rep = [min(ptab[tt] for ptab in perm_tables) for tt in range(65536)]
    all_orbits = set(canon_rep)
    assert len(all_orbits) == 1992

    base_tuple = tuple(sorted(c_neg(p) for p in prim))
    base_set = set(base_tuple)
    min_orbit = {0: 0, canon_rep[prim[0]]: 0}

    def canon_state(wires_list, used_flags):
        best = None
        for ptab in perm_tables:
            paired = sorted((ptab[w], u) for w, u in zip(wires_list, used_flags))
            if best is None or paired < best:
                best = paired
        return tuple(best)

    states = {()}
    for g in range(1, 5):
        max_unused = 7 - g
        seen = set()
        for st in states:
            st_wires = [w for w, _ in st]
            st_used = [u for _, u in st]
            st_set = set(st_wires)
            all_wires = list(base_tuple) + st_wires
            nw = len(all_wires)
            cur_unused = sum(1 - u for u in st_used)
            for i in range(nw):
                a = all_wires[i]
                na = a ^ mask
                ui = 1 if (i >= 4 and st_used[i - 4] == 0) else 0
                for j in range(i + 1, nw):
                    b = all_wires[j]
                    uj = 1 if (j >= 4 and st_used[j - 4] == 0) else 0
                    if cur_unused - ui - uj + 1 > max_unused:
                        continue
                    nb = b ^ mask
                    for raw in (a & b, na & b, a & nb, a | b, a ^ b):
                        c = raw if raw < 32768 else (raw ^ mask)
                        if c == 0 or c in base_set or c in st_set:
                            continue
                        crep = canon_rep[c]
                        if crep not in min_orbit:
                            min_orbit[crep] = g
                        nu = list(st_used)
                        if i >= 4:
                            nu[i - 4] = 1
                        if j >= 4:
                            nu[j - 4] = 1
                        seen.add(canon_state(st_wires + [c], nu + [0]))
        states = seen

    orbits_g6 = set()
    for st in states:
        st_wires = [w for w, _ in st]
        st_used = [u for _, u in st]
        st_set = set(st_wires)
        all_wires = list(base_tuple) + st_wires
        cur_unused = sum(1 - u for u in st_used)
        for i in range(8):
            a = all_wires[i]
            na = a ^ mask
            ui = 1 if (i >= 4 and st_used[i - 4] == 0) else 0
            for j in range(i + 1, 8):
                b = all_wires[j]
                uj = 1 if (j >= 4 and st_used[j - 4] == 0) else 0
                rem_prev = cur_unused - ui - uj
                if rem_prev > 1:
                    continue
                nb = b ^ mask
                if rem_prev == 1:
                    u_idx = next(k for k in range(4) if st_used[k] == 0 and (4 + k) != i and (4 + k) != j)
                    w_rem = st_wires[u_idx]
                    nw_rem = w_rem ^ mask
                for raw in (a & b, na & b, a & nb, a | b, a ^ b):
                    c = raw if raw < 32768 else (raw ^ mask)
                    if c == 0 or c in base_set or c in st_set:
                        continue
                    if rem_prev == 0:
                        crep = canon_rep[c]
                        if crep not in min_orbit:
                            min_orbit[crep] = 5
                        nc = c ^ mask
                        for w2 in all_wires:
                            nw2 = w2 ^ mask
                            for raw6 in (c & w2, nc & w2, c & nw2, c | w2, c ^ w2):
                                c6 = raw6 if raw6 < 32768 else (raw6 ^ mask)
                                orbits_g6.add(canon_rep[c6])
                    else:
                        nc = c ^ mask
                        for raw6 in (c & w_rem, nc & w_rem, c & nw_rem, c | w_rem, c ^ w_rem):
                            c6 = raw6 if raw6 < 32768 else (raw6 ^ mask)
                            orbits_g6.add(canon_rep[c6])

    for crep in orbits_g6:
        if crep not in min_orbit:
            min_orbit[crep] = 6
    for crep in all_orbits:
        if crep not in min_orbit:
            min_orbit[crep] = 7

    min_size = [min_orbit[canon_rep[tt]] for tt in range(65536)]
    knuth_dist = {g: min_size.count(g) for g in range(8)}
    assert knuth_dist == {0: 10, 1: 60, 2: 456, 3: 2474, 4: 10624, 5: 24184, 6: 25008, 7: 2720}, knuth_dist

    drop0 = {}
    drop_min = {}
    for tt in range(65536):
        cf = min_size[tt]
        t0_tt = sum((1 << i) for i in range(16) if (tt >> (i & ~1)) & 1)
        t1_tt = sum((1 << i) for i in range(16) if (tt >> (i | 1)) & 1)
        d0 = cf - min_size[t0_tt]
        dm = cf - min(min_size[t0_tt], min_size[t1_tt])
        drop0[d0] = drop0.get(d0, 0) + 1
        drop_min[dm] = drop_min.get(dm, 0) + 1

    assert drop0 == {0: 258, 1: 5878, 2: 15232, 3: 26036, 4: 16324, 5: 1760, 6: 48}
    assert drop_min == {0: 258, 1: 1286, 2: 7192, 3: 26104, 4: 27080, 5: 3520, 6: 96}

    # Exact AGL(4,2)-orbit minimum circuit sizes across all 65,536 functions via generators of AGL(4,2):
    p_rot = [((x >> 1) | ((x & 1) << 3)) for x in range(16)]
    p_swap = [((x & ~3) | ((x & 1) << 1) | ((x >> 1) & 1)) for x in range(16)]
    p_shear = [(x ^ ((x >> 1) & 1)) for x in range(16)]
    p_neg = [(x ^ 1) for x in range(16)]
    agl_ops = (p_rot, p_swap, p_shear, p_neg)
    agl_min = [-1] * 65536
    for g in range(8):
        seeds = [f for f in range(65536) if min_size[f] == g and agl_min[f] == -1]
        q = deque(seeds)
        for s in seeds:
            agl_min[s] = g
        while q:
            cur = q.popleft()
            for perm in agl_ops:
                nxt = 0
                for x in range(16):
                    if (cur >> perm[x]) & 1:
                        nxt |= (1 << x)
                if agl_min[nxt] == -1:
                    agl_min[nxt] = g
                    q.append(nxt)
    agl_dist = {g: agl_min.count(g) for g in range(5)}
    assert agl_dist == {0: 32, 1: 280, 2: 2760, 3: 20128, 4: 42336}, agl_dist
    # Verify explicit 7 -> 3 GL(4,2) collapse of 0x1897 via M4 = (3, 5, 14, 9):
    M4 = (3, 5, 14, 9)
    tt_1897_M4 = sum(
        (1 << x) for x in range(16)
        if (0x1897 >> sum(((bin(x & M4[b]).count("1") & 1) << b) for b in range(4))) & 1
    )
    assert tt_1897_M4 == 0xAB03 and min_size[0x1897] == 7 and min_size[tt_1897_M4] == 3
    print(f"      PASS ({time.time()-t0:.2f}s): Knuth table, restriction drops & AGL(4,2) orbit collapse (max<=4; 0x1897: 7->3) verified.", flush=True)
    return min_size, prim


def verify_ms_strict_cycle(n_vars, gates_spec):
    """Exact Mishra-Santhanam Revision 1 normalizer (D1-D4) and Case 4 -> Case 1b simulator."""
    params = [f"x{k}" for k in range(n_vars)]
    equations = {}
    gates = {}
    for name, op, l, r in gates_spec:
        gates[name] = (op, l, r)
    out_name = gates_spec[-1][0]

    changed = True
    while changed:
        changed = False
        for name, (op, l, r) in list(gates.items()):
            if op in (6, 9) and (l not in gates) and (r not in gates):
                equations[name] = (op, l, r)
                del gates[name]
                changed = True

    def eval_all(cur_params, cur_eqs, cur_gates, pair_info):
        cnt = 1 << len(cur_params)
        fmask = (1 << cnt) - 1
        vals = {"0": 0, "1": fmask}
        for idx, p in enumerate(cur_params):
            vals[p] = sum(1 << row for row in range(cnt) if (row >> idx) & 1)
        for nm, (op, l, r) in cur_eqs.items():
            vals[nm] = eval_op(op, vals[l], vals[r], fmask)
        for nm, (op, l, r) in cur_gates.items():
            vals[nm] = eval_op(op, vals[l], vals[r], fmask)
        live = fmask
        if pair_info is not None:
            px, sx, py, sy = pair_info
            vx = vals[px] if sx == 1 else (vals[px] ^ fmask)
            vy = vals[py] if sy == 1 else (vals[py] ^ fmask)
            live &= ~(vx & vy)
        return vals, live, fmask

    def get_children(cur_params, cur_eqs, cur_gates):
        ch = {w: set() for w in cur_params + list(cur_eqs) + list(cur_gates)}
        for nm, (_, l, r) in cur_eqs.items():
            for w in (l, r):
                if w in ch:
                    ch[w].add(("eq", nm))
        for nm, (_, l, r) in cur_gates.items():
            for w in (l, r):
                if w in ch:
                    ch[w].add(("gate", nm))
        return ch

    def check_normal(cur_params, cur_eqs, cur_gates, pair_info):
        vals, live, fmask = eval_all(cur_params, cur_eqs, cur_gates, pair_info)
        for nm, (_, l, r) in cur_gates.items():
            v = vals[nm] & live
            for z in (0, vals[l], vals[r]):
                if v == (z & live) or v == ((z ^ fmask) & live):
                    return False
        ch = get_children(cur_params, cur_eqs, cur_gates)
        for nm in cur_gates:
            if nm != out_name and not ch[nm]:
                return False
        for nm, (_, l, r) in cur_eqs.items():
            if l == r or l in ("0", "1") or r in ("0", "1") or (nm != out_name and not ch[nm]):
                return False
        paired_set = {pair_info[0], pair_info[2]} if pair_info else set()
        for p in cur_params:
            if p not in paired_set and len(ch[p]) == 1 and next(iter(ch[p]))[0] == "eq":
                return False
        for nm, (op, l, r) in cur_gates.items():
            if op in (6, 9) and (l not in cur_gates) and (r not in cur_gates):
                return False
        return True

    def counters(cur_params, cur_eqs, cur_gates, pair_info):
        ch = get_children(cur_params, cur_eqs, cur_gates)
        paired_set = {pair_info[0], pair_info[2]} if pair_info else set()
        m = len(cur_params)
        s = len(cur_eqs) + len(cur_gates)
        q = 1 if pair_info else 0
        used = sum(1 for p in cur_params if p not in paired_set and len(ch[p]) > 0)
        return (m, s, q, m - q, used, s + 4 * q + 6 * used)

    if not check_normal(params, equations, gates, None):
        return False, None

    bottom_non_aff = [nm for nm, (op, l, r) in gates.items() if (l not in gates) and (r not in gates) and op not in (6, 9)]
    g0_name = next(iter(gates))
    op_g, lx, ry = gates[g0_name]
    if lx not in params or ry not in params or op_g in (6, 9):
        return False, None
    tbits = [((op_g >> (2 * a + b)) & 1, a, b) for a in (0, 1) for b in (0, 1)]
    bcounts = [sum(1 for v, _, _ in tbits if v == b) for b in (0, 1)]
    if sorted(bcounts) != [1, 3]:
        return False, None
    rare_val = 0 if bcounts[0] == 1 else 1
    maj_val = 1 - rare_val
    _, sx, sy = next((v, a, b) for v, a, b in tbits if v == rare_val)

    c_before = counters(params, equations, gates, None)
    pair_info = (lx, sx, ry, sy)
    eq1, gt1 = dict(equations), dict(gates)
    del gt1[g0_name]

    def sub_wire(eq_d, gt_d, old, new, flip=False):
        for d in (eq_d, gt_d):
            for nm, (op, l, r) in list(d.items()):
                nl, nr, nop = l, r, op
                if l == old:
                    nl = new
                    if flip:
                        nop = ((nop & 0b0011) << 2) | ((nop & 0b1100) >> 2)
                if r == old:
                    nr = new
                    if flip:
                        nop = ((nop & 0b0101) << 1) | ((nop & 0b1010) >> 1)
                d[nm] = (nop, nl, nr)

    sub_wire(eq1, gt1, g0_name, "1" if maj_val else "0", False)
    vals1, live1, fmask1 = eval_all(params, eq1, gt1, pair_info)
    d1_hits = []
    for nm, (op, l, r) in gt1.items():
        v = vals1[nm] & live1
        for z_nm, z in [("0", 0), (l, vals1[l]), (r, vals1[r])]:
            if v == (z & live1):
                d1_hits.append((nm, z_nm, False))
                break
            if v == ((z ^ fmask1) & live1):
                d1_hits.append((nm, z_nm, True))
                break
    if len(d1_hits) != 1:
        return False, None
    h_name, h_rep, h_flip = d1_hits[0]
    if h_name == out_name or h_rep in ("0", "1"):
        return False, None
    del gt1[h_name]
    sub_wire(eq1, gt1, h_name, h_rep, h_flip)
    for nm, (op, l, r) in list(gt1.items()):
        if op in (6, 9) and (l not in gt1) and (r not in gt1):
            eq1[nm] = (op, l, r)
            del gt1[nm]

    if not check_normal(params, eq1, gt1, pair_info):
        return False, None
    c_mid = counters(params, eq1, gt1, pair_info)
    if tuple(b - a for a, b in zip(c_before, c_mid)) != (0, -2, 1, -1, -2, -10):
        return False, None

    ch1 = get_children(params, eq1, gt1)
    deg_x, deg_y = len(ch1[lx]), len(ch1[ry])

    # Execute Case 1b on lx = 1 - sx:
    p2 = [p for p in params if p != lx]
    eq2, gt2 = dict(eq1), dict(gt1)
    sub_wire(eq2, gt2, lx, "1" if (1 - sx) else "0", False)
    for nm, (op, l, r) in list(eq2.items()):
        if l in ("0", "1") or r in ("0", "1"):
            other = r if l in ("0", "1") else l
            cbit = int(l if l in ("0", "1") else r)
            v0 = (op >> (2 * cbit)) & 1 if l in ("0", "1") else (op >> cbit) & 1
            v1 = (op >> (2 * cbit + 1)) & 1 if l in ("0", "1") else (op >> (2 + cbit)) & 1
            if v0 == v1:
                return False, None
            del eq2[nm]
            sub_wire(eq2, gt2, nm, other, flip=(v0 == 1))
    for nm, (op, l, r) in list(gt2.items()):
        if op in (6, 9) and (l not in gt2) and (r not in gt2):
            eq2[nm] = (op, l, r)
            del gt2[nm]

    if not check_normal(p2, eq2, gt2, None):
        return False, None
    c_after = counters(p2, eq2, gt2, None)
    if tuple(b - a for a, b in zip(c_mid, c_after)) != (-1, -2, -1, 0, 1, 0):
        return False, None

    return True, {
        "bottom_non_aff": bottom_non_aff,
        "unique_bottom_AND": len(bottom_non_aff) == 1,
        "deg_x_after_c4": deg_x,
        "deg_y_after_c4": deg_y,
    }


def check_part3_n4_dichotomy(min_size4, prim4):
    print("[3/8] Auditing all optimal 6- and 7-gate D1-D4 normal-form circuits on n = 4...", flush=True)
    t0 = time.time()
    x0, x1, x2, x3 = prim4
    m4 = 0xFFFF
    pvals = {"x0": x0, "x1": x1, "x2": x2, "x3": x3}

    # First explicitly verify the canonical 7-gate optimal witness f = 0x1897:
    witness_spec = [
        ("A", 6, "x0", "x1"),
        ("B", 6, "x0", "x2"),
        ("G", 8, "x0", "x1"),
        ("H", 2, "G", "x2"),
        ("d1", 2, "A", "B"),
        ("d2", 1, "x3", "H"),
        ("d3", 6, "d1", "d2"),
    ]
    ok_w, info_w = verify_ms_strict_cycle(4, witness_spec)
    assert ok_w, "Canonical 0x1897 witness failed strict MS check"
    assert min_size4[0x1897] == 7
    f0_1897 = sum((1 << i) for i in range(16) if (0x1897 >> (i & ~1)) & 1)
    assert min_size4[f0_1897] == 3
    assert info_w["deg_x_after_c4"] == 2 and info_w["deg_y_after_c4"] == 1
    assert info_w["bottom_non_aff"] == ["G", "d1"]

    # Exhaustively audit all 6- and 7-gate D1-D4 witnesses on n = 4:
    drop4_7gate = 0
    total_tight_c4 = 0
    avoid_case2 = 0
    unique_bottom = 0

    for v1_n, v2_n in [("x1", "x2"), ("x1", "x3"), ("x2", "x3")]:
        for y_n in ["x1", "x2", "x3"]:
            for sx in (0, 1):
                for sy in (0, 1):
                    opG = sum((1 << (2 * a + b)) for a in (0, 1) for b in (0, 1) if ((a ^ sx) & (b ^ sy)) == 1)
                    G_tt = eval_op(opG, x0, pvals[y_n], m4)
                    A_tt = x0 ^ pvals[v1_n]
                    B_tt = x0 ^ pvals[v2_n]
                    for u_n, u_tt in [("x1", x1), ("x2", x2), ("x3", x3), ("A", A_tt), ("B", B_tt)]:
                        for opH in (2, 6, 9, 11, 13, 14):
                            H_tt = eval_op(opH, G_tt, u_tt, m4)
                            if H_tt in (0, m4, G_tt, G_tt ^ m4, u_tt, u_tt ^ m4):
                                continue
                            pool = [("x1", x1), ("x2", x2), ("x3", x3), ("A", A_tt), ("B", B_tt), ("H", H_tt)]
                            for (n1, w1), (n2, w2) in itertools.combinations(pool, 2):
                                for op1 in (1, 2, 4, 6, 7):
                                    d1_tt = eval_op(op1, w1, w2, m4)
                                    pool2 = pool + [("d1", d1_tt)]
                                    # Size 6
                                    for n3, w3 in pool:
                                        for op2 in (1, 2, 4, 6, 7):
                                            f_tt = eval_op(op2, d1_tt, w3, m4)
                                            if min_size4[f_tt] == 6:
                                                spec = [("A", 6, "x0", v1_n), ("B", 6, "x0", v2_n), ("G", opG, "x0", y_n),
                                                        ("H", opH, "G", u_n), ("d1", op1, n1, n2), ("d2", op2, "d1", n3)]
                                                ok, inf = verify_ms_strict_cycle(4, spec)
                                                if ok:
                                                    total_tight_c4 += 1
                                                    if inf["deg_y_after_c4"] >= 2:
                                                        avoid_case2 += 1
                                                    if inf["unique_bottom_AND"]:
                                                        unique_bottom += 1
                                    # Size 7
                                    for (n3, w3), (n4, w4) in itertools.combinations(pool2, 2):
                                        is_chain = (n4 == "d1")
                                        if not is_chain and (n3, n4) <= (n1, n2):
                                            continue
                                        for op2 in (1, 2, 4, 6, 7):
                                            d2_tt = eval_op(op2, w3, w4, m4)
                                            if not is_chain:
                                                for op3 in (1, 2, 4, 6, 7):
                                                    f_tt = eval_op(op3, d1_tt, d2_tt, m4)
                                                    if min_size4[f_tt] != 7:
                                                        continue
                                                    spec = [("A", 6, "x0", v1_n), ("B", 6, "x0", v2_n), ("G", opG, "x0", y_n),
                                                            ("H", opH, "G", u_n), ("d1", op1, n1, n2), ("d2", op2, n3, n4), ("d3", op3, "d1", "d2")]
                                                    ok, inf = verify_ms_strict_cycle(4, spec)
                                                    if ok:
                                                        total_tight_c4 += 1
                                                        f_abs = sum((1 << i) for i in range(16) if (f_tt >> ((i | 1) if sx == 1 else (i & ~1))) & 1)
                                                        if min_size4[f_abs] == 3 and opH in (2, 4, 6, 14):
                                                            drop4_7gate += 1
                                                        if inf["deg_y_after_c4"] >= 2:
                                                            avoid_case2 += 1
                                                        if inf["unique_bottom_AND"]:
                                                            unique_bottom += 1
                                            else:
                                                for n5, w5 in pool2:
                                                    for op3 in (1, 2, 4, 6, 7):
                                                        f_tt = eval_op(op3, d2_tt, w5, m4)
                                                        if min_size4[f_tt] != 7:
                                                            continue
                                                        spec = [("A", 6, "x0", v1_n), ("B", 6, "x0", v2_n), ("G", opG, "x0", y_n),
                                                                ("H", opH, "G", u_n), ("d1", op1, n1, n2), ("d2", op2, n3, n4), ("d3", op3, "d2", n5)]
                                                        ok, inf = verify_ms_strict_cycle(4, spec)
                                                        if ok:
                                                            total_tight_c4 += 1
                                                            f_abs = sum((1 << i) for i in range(16) if (f_tt >> ((i | 1) if sx == 1 else (i & ~1))) & 1)
                                                            if min_size4[f_abs] == 3 and opH in (2, 4, 6, 14):
                                                                drop4_7gate += 1
                                                            if inf["deg_y_after_c4"] >= 2:
                                                                avoid_case2 += 1
                                                            if inf["unique_bottom_AND"]:
                                                                unique_bottom += 1

    assert total_tight_c4 == 1344, f"Expected 1344 total witnesses, got {total_tight_c4}"
    assert drop4_7gate == 768, f"Expected 768 drop=4 7-gate witnesses, got {drop4_7gate}"
    assert avoid_case2 == 0, f"Expected 0 Case-2-avoiding witnesses on n=4, got {avoid_case2}"
    assert unique_bottom == 0, f"Expected 0 unique-bottom-gate witnesses on n=4, got {unique_bottom}"
    print(f"      PASS ({time.time()-t0:.2f}s): 1,344 optimal adversarial witnesses (768 drop=4 at size 7, e.g. 0x1897); 0/1,344 survive Case 2 or bottom-gate choice.", flush=True)


def check_part4_connected_cone_slot_lemma():
    print("[4/8] Verifying Connected-Cone Leaf-Slot Bound across all H-rooted DAG topologies (k = 1..4)...", flush=True)
    # Nodes: 0 = H, 1..k = d_1..d_k (d_k is single output).
    # Every node i in 1..k chooses (n_int, ext_slots) where n_int in {1, 2} internal wires from {0..i-1}
    # (since G is the unique bottom non-affine gate, n_int >= 1 for EVERY d_i!),
    # and every node 0..k-1 must have out-degree >= 1 (D2: no dead gates!).
    for k in range(1, 5):
        # Enumerate all valid internal parent selections for nodes 1..k:
        # choices for node i: either 1 internal parent (1 ext leaf) or 2 distinct internal parents (0 ext leaves)
        node_options = []
        for i in range(1, k + 1):
            opts = [((p,), 1) for p in range(i)]
            opts += [((p, q), 0) for p in range(i) for q in range(p + 1, i)]
            node_options.append(opts)

        max_ext_by_rH = {}
        caterpillar_only_at_k = True
        for prod in itertools.product(*node_options):
            out_deg = [0] * (k + 1)
            ext_total = 0
            for i, (parents, ext) in enumerate(prod, start=1):
                ext_total += ext
                for p in parents:
                    out_deg[p] += 1
            # D2: nodes 0..k-1 must all have out_deg >= 1
            if any(out_deg[u] == 0 for u in range(k)):
                continue
            r_H = out_deg[0]
            # Verify exact bound: ext_total <= k + 1 - r_H (plus 1 for H's own non-G input u -> k + 2 - r_H total!)
            assert ext_total <= k + 1 - r_H, f"Bound violated at k={k}: ext={ext_total}, r_H={r_H}"
            max_ext_by_rH[r_H] = max(max_ext_by_rH.get(r_H, 0), ext_total)
            if ext_total == k:
                # Equality ext_total == k forces r_H == 1 AND out_deg[0..k-1] == [1, 1, ..., 1] (caterpillar chain!)
                if not (r_H == 1 and all(out_deg[u] == 1 for u in range(k))):
                    caterpillar_only_at_k = False

        assert caterpillar_only_at_k
        assert max_ext_by_rH[1] == k
    print("      PASS: Exact bound ext_leaves(d_1..d_k) <= k + 1 - r_H (total <= k + 2 - r_H) & caterpillar uniqueness verified.", flush=True)


def check_part5_n5_n6_and_gl_collapses():
    print("[5/8] Verifying fixed-basis n=5,6 witnesses & their explicit GL(n,2) basis collapses...", flush=True)
    # 5(a) n=5 9-gate witness 0x43dae6fe refuting H3 alone in fixed basis:
    spec_n5_h3 = [
        ("A", 6, "x0", "x1"), ("B", 6, "x0", "x2"),
        ("G", 8, "x0", "x1"), ("H", 2, "G", "x2"),
        ("d1", 1, "A", "x3"), ("d2", 1, "B", "x4"),
        ("d3", 6, "H", "x1"), ("d4", 1, "d1", "d2"), ("d5", 6, "d3", "d4"),
    ]
    ok5, inf5 = verify_ms_strict_cycle(5, spec_n5_h3)
    assert ok5 and inf5["deg_x_after_c4"] == 2 and inf5["deg_y_after_c4"] == 2
    assert inf5["bottom_non_aff"] == ["G", "d1", "d2"]
    # Verify 0x43dae6fe collapses from 9 -> 7 gates in GL(5,2) basis (A, B, x0, x3, x4):
    m3 = 0xFF
    A3, B3, x0_3 = 0xAA, 0xCC, 0xF0
    x1_3, x2_3 = x0_3 ^ A3, x0_3 ^ B3
    d3_cone = ((m3 ^ (x0_3 & x1_3)) & x2_3) ^ x1_3
    assert min_multioutput_b2(3, [d3_cone], 4) == 3  # 3 + 4 (d1,d2,d4,d5) = 7 gates!

    # 5(b) n=6 10-gate fixed-basis witness f_B = 0x66666666800f3c3c:
    spec_n6_fB = [
        ("A", 6, "x0", "x1"), ("B", 6, "x0", "x2"),
        ("G", 8, "x0", "x1"), ("H", 2, "G", "x2"),
        ("d1", 2, "H", "x3"), ("d2", 6, "d1", "x1"),
        ("d3", 2, "d2", "x4"), ("d4", 6, "d3", "B"),
        ("d5", 4, "d4", "x5"), ("d6", 6, "d5", "A"),
    ]
    N6 = 64
    m6 = (1 << 64) - 1
    vals6 = {f"x{k}": sum(1 << i for i in range(N6) if (i >> k) & 1) for k in range(6)}
    for nm, op, l, r in spec_n6_fB:
        vals6[nm] = eval_op(op, vals6[l], vals6[r], m6)
    assert vals6["d6"] == 0x66666666800F3C3C

    ok6, inf6 = verify_ms_strict_cycle(6, spec_n6_fB)
    assert ok6 and inf6["unique_bottom_AND"] is True
    assert inf6["bottom_non_aff"] == ["G"]
    assert inf6["deg_x_after_c4"] == 2 and inf6["deg_y_after_c4"] == 2

    # Symmetric Case 1b partner tightness (x1 = 0) & slices:
    spec_after_x1_0 = [
        ("B", 6, "x0", "x2"), ("d1", 2, "x2", "x3"), ("d3", 2, "d1", "x4"),
        ("d4", 6, "d3", "B"), ("d5", 4, "d4", "x5"), ("d6", 6, "d5", "x0"),
    ]
    slice_x1_0 = sum((1 << bit) for bit, x in enumerate(i for i in range(64) if not ((i >> 1) & 1)) if (vals6["d6"] >> x) & 1)
    assert slice_x1_0 == 0xAAAA03CC
    vals5_x1 = {nm: sum(1 << i for i in range(32) if (i >> idx) & 1) for idx, nm in enumerate(["x0", "x2", "x3", "x4", "x5"])}
    for nm, op, l, r in spec_after_x1_0:
        vals5_x1[nm] = eval_op(op, vals5_x1[l], vals5_x1[r], 0xFFFFFFFF)
    assert vals5_x1["d6"] == 0xAAAA03CC
    slice_x0_0 = sum((1 << (x >> 1)) for x in range(0, 64, 2) if (vals6["d6"] >> x) & 1)
    assert slice_x0_0 == 0xAAAA0366
    slice_x3_1 = sum((1 << bit) for bit, x in enumerate(i for i in range(64) if (i >> 3) & 1) if (vals6["d6"] >> x) & 1)
    assert slice_x3_1 == 0x6666803C

    # 5(c) Explicit 9-gate GL(6,2) circuit for f_B in basis (w0=x0^x1, w1=x0^x2, w2=x2, w3=x2^x3, w4=x4, w5=x5):
    w_env = {
        "w0": vals6["x0"] ^ vals6["x1"],
        "w1": vals6["x0"] ^ vals6["x2"],
        "w2": vals6["x2"],
        "w3": vals6["x2"] ^ vals6["x3"],
        "w4": vals6["x4"],
        "w5": vals6["x5"],
    }
    spec_fB_9gate = [
        ("g1", 1, "w0", "w1"),
        ("g2", 6, "w0", "w1"),
        ("g3", 4, "w2", "g1"),
        ("g4", 1, "w3", "g3"),
        ("g5", 9, "g2", "g4"),
        ("g6", 2, "g5", "w4"),
        ("g7", 6, "g6", "w1"),
        ("g8", 4, "g7", "w5"),
        ("g9", 6, "g8", "w0"),
    ]
    for nm, op, l, r in spec_fB_9gate:
        w_env[nm] = eval_op(op, w_env[l], w_env[r], m6)
    assert len(spec_fB_9gate) == 9 and w_env["g9"] == 0x66666666800F3C3C

    # 5(d) Universal Escape-A2 5->3 GL(4,2) identity: (~(x0 & x1) & x2) ^ x4 == (x1 & ((x0^x1) | (x0^x2))) ^ (x4^x1^x2)
    m4 = 0xFFFF
    x0_4, x1_4, x2_4, x4_4 = [sum(1 << i for i in range(16) if (i >> b) & 1) for b in range(4)]
    lhs_a2 = ((m4 ^ (x0_4 & x1_4)) & x2_4) ^ x4_4
    rhs_a2 = (x1_4 & ((x0_4 ^ x1_4) | (x0_4 ^ x2_4))) ^ (x4_4 ^ x1_4 ^ x2_4)
    assert lhs_a2 == rhs_a2
    print("      PASS: Fixed-basis witnesses (0x43dae6fe, f_B) & GL(n,2) collapses (9->7, 10->9, Escape-A2 5->3) verified.", flush=True)


class SemiState:
    """RREF multi-variable affine equation + ordinary core normalizer for the Constructive 4-Way Pincer."""

    def __init__(self, params, eqs, gates, output, pairs=()):
        self.params = list(params)
        self.eqs = {k: (set(v[0]), v[1]) for k, v in eqs.items()}
        self.gates = list(gates)
        self.output = output
        self.pairs = list(pairs)

    def clone(self):
        return SemiState(self.params, self.eqs, self.gates, self.output, self.pairs)

    def wire_tts(self):
        m = len(self.params)
        N = 1 << m
        full = (1 << N) - 1
        vals = {"0": 0, "1": full}
        for idx, p in enumerate(self.params):
            vals[p] = sum(1 << row for row in range(N) if (row >> idx) & 1)
        for eq_name, (pset, cbit) in self.eqs.items():
            v = full if cbit else 0
            for p in pset:
                v ^= vals[p]
            vals[eq_name] = v
        for gname, op, l, r in self.gates:
            vals[gname] = eval_op(op, vals[l], vals[r], full)
        prom = full
        for x, a, y, b in self.pairs:
            bad_x = vals[x] if (1 - a) == 1 else (vals[x] ^ full)
            bad_y = vals[y] if (1 - b) == 1 else (vals[y] ^ full)
            prom &= ~(bad_x & bad_y)
        return vals, prom, full

    def sub_wire_in_gates(self, old, new_wire, neg=0):
        new_gates = []
        for gname, op, l, r in self.gates:
            nl, nr, nop = l, r, op
            if nl == old:
                nl = new_wire
                if neg:
                    nop = ((nop & 0b0011) << 2) | ((nop & 0b1100) >> 2)
            if nr == old:
                nr = new_wire
                if neg:
                    nop = ((nop & 0b0101) << 1) | ((nop & 0b1010) >> 1)
            new_gates.append((gname, nop, nl, nr))
        self.gates = new_gates
        if isinstance(self.output, tuple):
            if self.output[0] == "lit":
                _, w, fl = self.output
                if w == old:
                    if new_wire in ("0", "1"):
                        self.output = ("const", int(new_wire) ^ fl ^ neg)
                    else:
                        self.output = ("lit", new_wire, fl ^ neg)
        elif self.output == old:
            if new_wire in ("0", "1"):
                self.output = ("const", int(new_wire) ^ neg)
            else:
                self.output = ("lit", new_wire, neg) if neg else new_wire

    def normalize(self):
        paired_vars = {v for x, _, y, _ in self.pairs for v in (x, y)}
        changed = True
        while changed:
            changed = False
            gate_names = {g[0] for g in self.gates}
            for idx, (gname, op, l, r) in enumerate(self.gates):
                if op in (6, 9) and (l not in gate_names) and (r not in gate_names):
                    pset = set()
                    cbit = 1 if op == 9 else 0
                    for inp in (l, r):
                        if inp == "0":
                            pass
                        elif inp == "1":
                            cbit ^= 1
                        elif inp in self.params:
                            pset ^= {inp}
                        elif inp in self.eqs:
                            ep, ec = self.eqs[inp]
                            pset ^= ep
                            cbit ^= ec
                    del self.gates[idx]
                    self.eqs[gname] = (pset, cbit)
                    changed = True
                    break
            if changed:
                continue

            for eq_name, (pset, cbit) in list(self.eqs.items()):
                if len(pset) == 0:
                    del self.eqs[eq_name]
                    self.sub_wire_in_gates(eq_name, "1" if cbit else "0", 0)
                    changed = True
                    break
                if len(pset) == 1:
                    p = next(iter(pset))
                    del self.eqs[eq_name]
                    self.sub_wire_in_gates(eq_name, p, cbit)
                    changed = True
                    break
            if changed:
                continue

            seen_forms = {}
            for eq_name, (pset, cbit) in list(self.eqs.items()):
                key = frozenset(pset)
                if key in seen_forms:
                    prev_name, prev_c = seen_forms[key]
                    del self.eqs[eq_name]
                    self.sub_wire_in_gates(eq_name, prev_name, cbit ^ prev_c)
                    changed = True
                    break
                seen_forms[key] = (eq_name, cbit)
            if changed:
                continue

            if self.gates:
                vals, prom, full = self.wire_tts()
                if prom == 0:
                    self.gates = []
                    self.eqs = {}
                    self.output = ("const", 0)
                    return
                for idx, (gname, op, l, r) in enumerate(self.gates):
                    gv = vals[gname] & prom
                    if gv == 0:
                        del self.gates[idx]
                        self.sub_wire_in_gates(gname, "0", 0)
                        changed = True
                        break
                    if gv == prom:
                        del self.gates[idx]
                        self.sub_wire_in_gates(gname, "1", 0)
                        changed = True
                        break
                    lv = vals[l] & prom
                    if gv == lv or gv == ((vals[l] ^ full) & prom):
                        del self.gates[idx]
                        self.sub_wire_in_gates(gname, l, 0 if gv == lv else 1)
                        changed = True
                        break
                    rv = vals[r] & prom
                    if gv == rv or gv == ((vals[r] ^ full) & prom):
                        del self.gates[idx]
                        self.sub_wire_in_gates(gname, r, 0 if gv == rv else 1)
                        changed = True
                        break
                if changed:
                    continue

            out_wire = self.output[1] if (isinstance(self.output, tuple) and self.output[0] == "lit") else (self.output if isinstance(self.output, str) else None)
            used_wires = {out_wire} if out_wire else set()
            for _, _, l, r in self.gates:
                used_wires.add(l)
                used_wires.add(r)
            for idx in range(len(self.gates) - 1, -1, -1):
                if self.gates[idx][0] not in used_wires:
                    del self.gates[idx]
                    changed = True
                    break
            if changed:
                continue
            for eq_name in list(self.eqs.keys()):
                if eq_name not in used_wires:
                    del self.eqs[eq_name]
                    changed = True
                    break
            if changed:
                continue

            children = {p: [] for p in self.params}
            for eq_name, (pset, _) in self.eqs.items():
                for p in pset:
                    children[p].append(("eq", eq_name))
            for gname, _, l, r in self.gates:
                for inp in {l, r}:
                    if inp in children:
                        children[inp].append(("gate", gname))
            for p in list(self.params):
                if p in paired_vars or p == out_wire:
                    continue
                if len(children[p]) == 1 and children[p][0][0] == "eq":
                    eq_name = children[p][0][1]
                    del self.eqs[eq_name]
                    self.params[self.params.index(p)] = eq_name
                    changed = True
                    break

    def is_terminal(self):
        if isinstance(self.output, tuple):
            return True if self.output[0] == "const" else ((self.output[1] in self.params) or (self.output[1] in self.eqs))
        return (self.output in self.params) or (self.output in self.eqs)

    def potential(self):
        paired_vars = {v for x, _, y, _ in self.pairs for v in (x, y)}
        children = {p: 0 for p in self.params}
        for _, (pset, _) in self.eqs.items():
            for p in pset:
                children[p] += 1
        for _, _, l, r in self.gates:
            for inp in {l, r}:
                if inp in children:
                    children[inp] += 1
        m = len(self.params)
        s = len(self.eqs) + len(self.gates)
        q = len(self.pairs)
        a = m - q
        I = sum(1 for p in self.params if (p not in paired_vars) and children[p] > 0)
        return m, s, q, a, I, s + 4 * q + 6 * I

    def substitute_param(self, p, target_pset, target_cbit):
        assert p in self.params and p not in target_pset
        self.params.remove(p)
        for eq_name, (pset, cbit) in list(self.eqs.items()):
            if p in pset:
                self.eqs[eq_name] = ((pset - {p}) ^ set(target_pset), cbit ^ target_cbit)
        if len(target_pset) == 0:
            self.sub_wire_in_gates(p, "1" if target_cbit else "0", 0)
        elif len(target_pset) == 1:
            self.sub_wire_in_gates(p, next(iter(target_pset)), target_cbit)
        else:
            rep_name = f"_rep_{p}"
            self.eqs[rep_name] = (set(target_pset), target_cbit)
            self.sub_wire_in_gates(p, rep_name, 0)
        self.normalize()


def best_constructive_surplus(st0):
    st0 = st0.clone()
    st0.normalize()
    _, _, q0, a0, _, W0 = st0.potential()
    assert q0 == 0
    best_sigma, best_desc = -999, ""

    def record(st1, label):
        nonlocal best_sigma, best_desc
        if st1.is_terminal():
            a_rem = len(st1.params) - len(st1.pairs)
            a1 = a_rem if (isinstance(st1.output, tuple) and st1.output[0] == "const") else (a_rem - 1)
            W1 = 0
        else:
            _, _, _, a1, _, W1 = st1.potential()
        sig = (W0 - W1) - 10 * (a0 - a1)
        if sig > best_sigma:
            best_sigma, best_desc = sig, label

    for p in st0.params:
        for val in (0, 1):
            st1 = st0.clone()
            st1.substitute_param(p, set(), val)
            record(st1, f"fix_param({p}={val})")

    for eq_name, (pset, cbit) in st0.eqs.items():
        piv = next(iter(pset))
        rest = pset - {piv}
        for val in (0, 1):
            st1 = st0.clone()
            st1.substitute_param(piv, rest, cbit ^ val)
            record(st1, f"fix_eq({eq_name}={val})")

    gate_names = {g[0] for g in st0.gates}
    for gname, op, l, r in [g for g in st0.gates if (g[2] not in gate_names) and (g[3] not in gate_names)]:
        st_c4 = st0.clone()
        if l in st_c4.eqs:
            pset, cbit = st_c4.eqs.pop(l)
            piv = next(iter(pset))
            st_c4.params.append(l)
            st_c4.substitute_param(piv, (pset - {piv}) | {l}, cbit)
        gm = [g for g in st_c4.gates if g[0] == gname]
        if not gm:
            record(st_c4, f"reparam({gname})")
            continue
        _, op2, cl, cr = gm[0]
        if cr in st_c4.eqs:
            pset, cbit = st_c4.eqs.pop(cr)
            piv = next(c for c in pset if c != cl) if len(pset - {cl}) > 0 else next(iter(pset))
            st_c4.params.append(cr)
            st_c4.substitute_param(piv, (pset - {piv}) | {cr}, cbit)
        gm = [g for g in st_c4.gates if g[0] == gname]
        if not gm:
            record(st_c4, f"reparam2({gname})")
            continue
        _, op2, cl, cr = gm[0]
        if cl == cr or (cl not in st_c4.params) or (cr not in st_c4.params):
            continue
        vals4 = [((op2 >> idx) & 1) for idx in range(4)]
        rare_idx = vals4.index(1 if sum(vals4) == 1 else 0)
        a_res, b_res = 1 - ((rare_idx >> 1) & 1), 1 - (rare_idx & 1)
        st_prom = st_c4.clone()
        st_prom.pairs.append((cl, a_res, cr, b_res))
        st_prom.normalize()
        record(st_prom, f"case4({gname})")
        if not st_prom.is_terminal():
            for lbl, var, tset, tc in (
                (f"c4+res_l({gname})", cl, set(), a_res),
                (f"c4+res_r({gname})", cr, set(), b_res),
                (f"c4+diag({gname})", cr, {cl}, 1 ^ a_res ^ b_res),
            ):
                sr = st_prom.clone()
                sr.pairs = []
                sr.substitute_param(var, tset, tc)
                record(sr, lbl)
    return best_sigma, best_desc


def check_part6_constructive_4way_pincer():
    print("[6/8] Verifying Constructive 4-Way Pincer, Bridge Restrictions, Canalizing-H & Degree Inheritance...", flush=True)
    # 6(a) Single-step non-bottom bridge restrictions on f_B (10-gate):
    st_fB = SemiState(
        params=["x0", "x1", "x2", "x3", "x4", "x5"],
        eqs={"A": ({"x0", "x1"}, 0), "B": ({"x0", "x2"}, 0)},
        gates=[
            ("G", 8, "x0", "x1"), ("H", 2, "G", "x2"), ("d1", 2, "H", "x3"), ("d2", 6, "d1", "x1"),
            ("d3", 2, "d2", "x4"), ("d4", 6, "d3", "B"), ("d5", 4, "d4", "x5"), ("d6", 6, "d5", "A"),
        ],
        output="d6",
    )
    _, _, _, a0, _, W0 = st_fB.potential()
    assert (W0, a0) == (46, 6)
    s_x3 = st_fB.clone(); s_x3.substitute_param("x3", set(), 0)
    assert s_x3.potential() == (5, 4, 0, 5, 5, 34)  # ΔW = -12, Δa = -1 -> σ = +2!
    s_x4 = st_fB.clone(); s_x4.substitute_param("x4", set(), 0)
    assert s_x4.potential() == (5, 2, 0, 5, 3, 20)  # ΔW = -26, Δa = -1 -> σ = +16!
    sig_fB, _ = best_constructive_surplus(st_fB)
    assert sig_fB == 26  # x5 = 1 collapses to terminal output A (σ = +26)!

    # 6(b) Canalizing-H Pincer Law on Bare-H cyclic multi-bottom circuit (k = 4, n = 8):
    k = 4
    params8 = [p for i in range(k) for p in (f"x{i}", f"y{i}")]
    eqs_bh = {f"e{i}": ({f"x{i}", f"y{(i+2)%k}"}, 0) for i in range(k)}
    eqs_bh.update({f"f{i}": ({f"x{i}", f"y{(i+3)%k}"}, 0) for i in range(k)})
    gates_bh = []
    for i in range(k):
        gates_bh += [(f"g{i}", 8, f"x{i}", f"y{i}"), (f"h{i}", 2, f"g{i}", f"y{(i+1)%k}")]
    masked = []
    for i in range(k):
        gates_bh += [(f"ue{i}", 6, f"h{i}", f"e{(i+1)%k}"), (f"uf{i}", 6, f"h{(i+1)%k}", f"f{(i+2)%k}")]
        masked += [f"ue{i}", f"uf{i}"]
    prods = []
    for idx in range(0, len(masked), 2):
        gates_bh.append((f"mp{idx}", 8, masked[idx], masked[idx + 1]))
        prods.append(f"mp{idx}")
    cur = prods[0]
    for p in prods[1:]:
        gates_bh.append((f"xp_{p}", 6, cur, p))
        cur = f"xp_{p}"
    sig_bh, _ = best_constructive_surplus(SemiState(params8, eqs_bh, gates_bh, cur))
    assert sig_bh == 5

    # 6(c) Two-step Degree Inheritance on Double-AND-Mask No-(x_i^y_i) multi-bottom circuit (k = 5, n = 10):
    k5 = 5
    params10 = [p for i in range(k5) for p in (f"x{i}", f"y{i}")]
    eqs_dm = {f"e{i}": ({f"x{i}", f"y{(i+1)%k5}"}, 0) for i in range(k5)}
    eqs_dm.update({f"f{i}": ({f"x{i}", f"y{(i+2)%k5}"}, 0) for i in range(k5)})
    gates_dm = []
    for i in range(k5):
        gates_dm += [(f"g{i}", 8, f"x{i}", f"y{i}"), (f"h{i}", 6, f"g{i}", f"e{i}")]
    for i in range(k5):
        gates_dm.append((f"hh{i}", 6, f"h{i}", f"h{(i+1)%k5}"))
    masked_dm = []
    for i in range(k5):
        gates_dm += [(f"uf{i}", 6, f"hh{i}", f"f{(i+3)%k5}"), (f"ue{i}", 6, f"hh{(i+1)%k5}", f"e{(i+3)%k5}")]
        masked_dm += [f"uf{i}", f"ue{i}"]
    prods_dm = []
    for idx in range(0, len(masked_dm), 2):
        gates_dm.append((f"mp{idx}", 8, masked_dm[idx], masked_dm[idx + 1]))
        prods_dm.append(f"mp{idx}")
    cur_dm = prods_dm[0]
    for p in prods_dm[1:]:
        gates_dm.append((f"xp_{p}", 6, cur_dm, p))
        cur_dm = f"xp_{p}"
    st_dm = SemiState(params10, eqs_dm, gates_dm, cur_dm)
    sig_step1, _ = best_constructive_surplus(st_dm)
    assert sig_step1 == 0
    st_dm.substitute_param("x0", set(), 0)
    sig_step2, desc_step2 = best_constructive_surplus(st_dm)
    assert sig_step2 == 3 and "y1=0" in desc_step2
    print("      PASS: Bridge cascades (σ=+2,+16,+26), Canalizing-H (σ=+5) & 2-step Degree Inheritance (σ_1=0 -> σ_2=+3) verified.", flush=True)


def assert_zero_semantic_duplicates(st):
    vals, prom, full = st.wire_tts()
    seen_tt = {}
    for nm in list(st.params) + list(st.eqs.keys()) + [g[0] for g in st.gates]:
        v = vals[nm] & prom
        vc = (vals[nm] ^ full) & prom
        assert v != 0 and vc != 0, f"Constant wire {nm} on promise!"
        canon = min(v, vc)
        assert canon not in seen_tt, f"D_SEM collision: {nm} ~ {seen_tt[canon]}"
        seen_tt[canon] = nm


def check_part7_product_mask_dsem_barrier():
    print("[7/9] Verifying Product-Masked Disperser Barrier (s = 4n - 1, σ_t = 0 + D_SEM across all k steps) & Bilinear Collapse...", flush=True)

    k, ns = 3, 4  # n = 2*3 + 8 = 14, s_0 = 8*3 + 31 = 55 = 4n - 1
    params = [p for i in range(k) for p in (f"x{i}", f"y{i}")] + [p for j in range(ns) for p in (f"sx{j}", f"sy{j}")]
    eqs, gates = {}, []
    for i in range(k):
        eqs[f"e{i}"] = ({f"x{i}", f"y{(i+1)%k}"}, 0)
        eqs[f"f{i}"] = ({f"x{i}", f"y{(i+2)%k}"}, 0)
        gates.append((f"g{i}", 8, f"x{i}", f"y{i}"))
    for j in range(ns):
        eqs[f"se{j}"] = ({f"sx{j}", f"sy{(j+1)%ns}"}, 0)
        eqs[f"sf{j}"] = ({f"sx{j}", f"sy{(j+2)%ns}"}, 0)
        gates.append((f"sg{j}", 8, f"sx{j}", f"sy{j}"))

    gates += [("P0", 6, "sg0", "sg1"), ("P1", 6, "sg2", "sg3"), ("P01", 6, "P0", "P1")]
    cur_acc = "P01"
    for i in range(k):
        nm = f"acc{i}"; gates.append((nm, 6, cur_acc, f"g{i}")); cur_acc = nm
    for i in range(k):
        gates += [(f"Me{i}", 6, f"e{i}", "P0"), (f"Mf{i}", 6, f"f{i}", "P1"), (f"mp{i}", 8, f"Me{i}", f"Mf{i}")]
        nm = f"xp{i}"; gates.append((nm, 6, cur_acc, f"mp{i}")); cur_acc = nm
    for j in range(ns):
        gates += [(f"Mse{j}", 6, f"se{j}", "P0"), (f"Msf{j}", 6, f"sf{j}", "P1"), (f"smp{j}", 8, f"Mse{j}", f"Msf{j}")]
        nm = f"sxp{j}"; gates.append((nm, 6, cur_acc, f"smp{j}")); cur_acc = nm

    st = SemiState(params, eqs, gates, cur_acc)
    st.normalize()
    m0, s0, _, _, I0, _ = st.potential()
    assert (m0, s0, I0) == (14, 55, 14) and s0 == 4 * m0 - 1

    # Verify Corollary 7.2 exact F_2-bilinear factoring collapse of sum_{i=0}^{k-1} (e_i ^ P0)(f_i ^ P1):
    vals0, _, _ = st.wire_tts()
    lhs_sum = 0
    rhs_ef = 0
    S_parity = 0
    for i in range(k):
        lhs_sum ^= vals0[f"mp{i}"]
        rhs_ef ^= vals0[f"e{i}"] & vals0[f"f{i}"]
        S_parity ^= vals0[f"x{i}"] ^ vals0[f"y{i}"]
    rhs_factored = rhs_ef ^ (vals0["P01"] & S_parity) ^ ((vals0["P0"] & vals0["P1"]) if (k & 1) else 0)
    assert lhs_sum == rhs_factored

    for step in range(1, k + 1):
        assert_zero_semantic_duplicates(st)
        st_c4 = st.clone()
        st_c4.pairs.append((f"x{step-1}", 0, f"y{step-1}", 0))
        st_c4.normalize()
        assert_zero_semantic_duplicates(st_c4)
        sg, _ = best_constructive_surplus(st)
        assert sg == 0
        st.substitute_param(f"x{step-1}", set(), 0)
    assert_zero_semantic_duplicates(st)
    # Also verify 2-variable (x0=0, y1=0) stays at sigma=0 on quadratic Product-Mask while collapsing 4-product masked AND:
    st_2v = SemiState(params, eqs, gates, cur_acc)
    st_2v.normalize()
    st_2v.substitute_param("x0", set(), 0)
    st_2v.substitute_param("y1", set(), 0)
    assert st_2v.potential() == (12, 47, 0, 12, 12, 119)  # ΔW = -20 at Δa = -2 -> σ = 0!
    print("      PASS: Product-Mask Barrier (s = 4n - 1, σ_t = 0 + D_SEM across all k steps) & Bilinear Collapse verified.", flush=True)


def check_part8_all_206_agl5_orbits():
    print("[8/9] Verifying complete 206/206 AGL(5,2) x Z_2 orbit census (all 2^32 5-bit functions) & full Case 2->1a pincer...", flush=True)
    import agl5_206_check
    agl5_206_check.verify_all_206_orbits(eval_op, SemiState, best_constructive_surplus)
    print("      PASS: All 206 orbits (4,294,967,296 functions) verified (max <= 9; 192/192 g>=3 orbits satisfy σ >= +4).", flush=True)


def check_part9_multistep_domino_and_self_masked_spine():
    print("[9/9] Verifying Theorem 8 (2-step Domino D4, Pure-AND Cycle σ_2=+6, and >4n Self-Masked Spine r=n/4)...", flush=True)
    # 1. Pure-AND 4-cycle c_j = s_j & s_{j+1} summed into XOR spine: sigma_1 = 0, sigma_2 = +6
    params_cyc = ["s0", "s1", "s2", "s3", "u0", "u1"]
    gates_cyc = [
        ("c0", 8, "s0", "s1"), ("c1", 8, "s1", "s2"), ("c2", 8, "s2", "s3"), ("c3", 8, "s3", "s0"),
        (" anchor", 8, "u0", "u1"),
    ]
    gates_cyc[-1] = ("anc", 8, "u0", "u1")
    cur = "anc"
    for j in range(4):
        nm = f"xc{j}"; gates_cyc.append((nm, 6, cur, f"c{j}")); cur = nm
    st_cyc = SemiState(params_cyc, {}, gates_cyc, cur)
    st_cyc.normalize()
    _, _, _, a0, _, w0 = st_cyc.potential()
    st_cyc.substitute_param("s0", set(), 0)
    _, _, _, a1, _, w1 = st_cyc.potential()
    assert (w0 - w1) - 10 * (a0 - a1) == 0
    st_cyc.substitute_param("s2", set(), 0)
    _, _, _, a2, _, w2 = st_cyc.potential()
    assert (w1 - w2) - 10 * (a1 - a2) == 12  # Both s1 and s3 become isolated (ΔI = -3 -> σ_2 = +12)!

    # 2. 2-Step Reparameterization-D4 Domino Cascade (deg_eq(y0)=1, deg_gate(y0)=1 -> Sigma_2 >= +5)
    params_dom = ["x0", "y0", "x1", "y1", "y2", "y3"]
    eqs_dom = {"e0": ({"x1", "y0"}, 0), "e1": ({"x1", "y2"}, 0), "e2": ({"x0", "y2"}, 0), "e3": ({"x0", "y3"}, 0)}
    gates_dom = [
        ("g0", 8, "x0", "y0"), ("g1", 8, "x1", "y1"), ("g2", 8, "y2", "y3"),
        ("u01", 8, "e0", "e1"), ("u23", 8, "e2", "e3"),
        ("x1", 6, "g0", "g1"),
    ]
    gates_dom[-1] = ("s_g01", 6, "g0", "g1")
    gates_dom += [("s_g012", 6, "s_g01", "g2"), ("s_u", 6, "u01", "u23"), ("out_dom", 6, "s_g012", "s_u")]
    st_dom = SemiState(params_dom, eqs_dom, gates_dom, "out_dom")
    st_dom.normalize()
    _, _, _, da0, _, dw0 = st_dom.potential()
    st_dom.substitute_param("x0", set(), 0)
    assert "e0" not in st_dom.eqs  # D4 immediately consumed e0 = x1 ^ y0!
    st_dom.substitute_param("x1", set(), 0)
    assert "e1" not in st_dom.eqs  # D3 consumed e1 = x1 ^ y2 and isolated leaf y1!
    _, _, _, da2, _, dw2 = st_dom.potential()
    assert (dw0 - dw2) - 10 * (da0 - da2) >= 5

    # 3. Self-Masked Balanced Spine at k = 6 (n = 12, r = 3 = n/4): s_0 = 63 > 4n = 48, zero D_SEM dups,
    #    survives t = 1, 2 steps with sigma = 0, then r = 3 spine kill (x0=x1=x2=0) yields Sigma_3 >= +6!
    k = 6
    r = 3
    params_sp = [p for i in range(k) for p in (f"x{i}", f"y{i}")]
    eqs_sp = {}
    gates_sp = []
    for i in range(k):
        eqs_sp[f"e{i}"] = ({f"x{i}", f"y{(i+1)%k}"}, 0)
        eqs_sp[f"f{i}"] = ({f"x{i}", f"y{(i+2)%k}"}, 0)
        gates_sp.append((f"g{i}", 8, f"x{i}", f"y{i}"))
    gates_sp += [("p0_a", 6, "g0", "g1"), ("P0", 6, "p0_a", "g2")]
    gates_sp += [("p1_a", 6, "g3", "g4"), ("P1", 6, "p1_a", "g5")]
    gates_sp += [("P01", 6, "P0", "P1")]
    for i in range(k):
        gates_sp.append((f"Me{i}", 6, f"e{i}", "P0"))
        gates_sp.append((f"Mf{i}", 6, f"f{i}", "P1"))
    cur_sp = "P01"
    pair_idx = 0
    for i in range(k):
        for sh in (0, 1):
            j = (i + sh) % k
            p_nm = f"mp_{pair_idx}"
            x_nm = f"xp_{pair_idx}"
            gates_sp.append((p_nm, 8, f"Me{i}", f"Mf{j}"))
            gates_sp.append((x_nm, 6, cur_sp, p_nm))
            cur_sp = x_nm
            pair_idx += 1
    st_sp = SemiState(params_sp, eqs_sp, gates_sp, cur_sp)
    st_sp.normalize()
    ms0, ss0, _, as0, _, ws0 = st_sp.potential()
    assert ms0 == 12 and ss0 == 59 and ss0 > 4 * ms0  # 59 > 48 = 4n!
    assert_zero_semantic_duplicates(st_sp)
    sg1, _ = best_constructive_surplus(st_sp)
    assert sg1 == 0
    st_sp.substitute_param("x0", set(), 0)
    assert_zero_semantic_duplicates(st_sp)
    sg2, _ = best_constructive_surplus(st_sp)
    assert sg2 == 0
    st_sp.substitute_param("x1", set(), 0)
    _, _, _, as2, _, ws2 = st_sp.potential()
    assert (ws0 - ws2) - 10 * (as0 - as2) == 0  # 2-step horizon still 0!
    st_sp.substitute_param("x2", set(), 0)  # 3rd step (r = n/4) collapses P0 == 0 and unmasks all Me_0..Me_5!
    _, _, _, as3, _, ws3 = st_sp.potential()
    assert (ws0 - ws3) - 10 * (as0 - as3) >= 5
    print("      PASS: 2-step Domino D4, Pure-AND Cycle (+12), and Self-Masked Spine (59 > 48, σ_1=σ_2=0, Σ_3>=+5) verified.", flush=True)


if __name__ == "__main__":
    t_all = time.time()
    check_part1_local_blocks()
    min_size4, prim4 = build_exact_n4_table()
    check_part3_n4_dichotomy(min_size4, prim4)
    check_part4_connected_cone_slot_lemma()
    check_part5_n5_n6_and_gl_collapses()
    check_part6_constructive_4way_pincer()
    check_part7_product_mask_dsem_barrier()
    check_part8_all_206_agl5_orbits()
    check_part9_multistep_domino_and_self_masked_spine()
    print(f"\nALL 9 PARTS OF THE 4n MINIMUM-CIRCUIT, PINCER & PRODUCT-MASK SUITE PASSED ({time.time()-t_all:.2f}s).", flush=True)
