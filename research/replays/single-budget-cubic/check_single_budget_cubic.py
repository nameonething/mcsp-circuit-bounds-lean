"""Reproducible verification for the Single-Budget Connected Cubic Cutoff Theorem.

Checks four main claims (standard Python 3.10+, zero external dependencies):
1. Minimal 6-vertex, 6-edge connected bipartite (triangle-free) subcubic witness (G_6, G'_6):
   - tau(G_6) = 2 (minimum rectangle cover 6 + 2 = 8)
   - tau(G'_6) = 3 (minimum rectangle cover 6 + 3 = 9)
   - T_{G'_6}(e, f, b, c) == T_{G_6}((f_0, e_1, e_2), (e_0, f_1, f_2), b, c) on all 256 inputs,
     proving C_{B_2}(T_{G_6}) == C_{B_2}(T_{G'_6}) while minimum rectangle covers differ.
2. Exact Q_3 - e zero-excess splice lemma:
   - Every boundary state (x, y) in {(0,0),(1,0),(0,1)} gives max independent set 4,
     and (x, y) = (1, 1) gives at most 3, proving Delta N = +8, Delta alpha = +4, Delta tau = +4.
3. Paired 3-CNF -> Connected Simple Triangle-Free Cubic Graphs (G_left, G_right) at the
   SINGLE SQUARE-ROOT BUDGET K(N) = N // 2 + isqrt(N):
   - Across all four (SAT/UNSAT) x (SAT/UNSAT) combinations:
     * Both graphs are simple, connected, 3-regular (cubic), and triangle-free, of identical (N, M).
     * tau(G_left) <= K(N) iff phi_0 is SAT; tau(G_right) <= K(N) iff phi_1 is SAT.
     * T_{G_right}(e, f, b, c) == T_{G_left}(swap_{e0<->f0}(e, f), b, c) on the ENTIRE padded
       power-of-two truth table (including invalid edge codes >= M).
4. End-to-end 2-to-1 tournament SAT self-reduction recovering a satisfying assignment of a
   3-variable 3-CNF using ONLY single-budget cutoff comparisons s(G_left) vs s(G_right).
"""
from heapq import heapify, heappop, heappush
import itertools
from math import ceil, isqrt


def independence(adj):
    """Exact maximum independent set size via minimum-degree binary variable elimination."""
    filled = [set(ns) for ns in adj]
    pending = [(len(ns), v) for v, ns in enumerate(adj)]
    heapify(pending)
    order, boundary = [], {}
    while pending:
        deg, v = heappop(pending)
        if v in boundary or deg != len(filled[v]):
            continue
        ns = sorted(filled[v])
        boundary[v] = ns
        order.append(v)
        for u in ns:
            filled[u].remove(v)
            filled[u].update(w for w in ns if w != u)
            heappush(pending, (len(filled[u]), u))
    pos = {v: i for i, v in enumerate(order)}
    waiting = [[] for _ in adj]
    ans = 0
    for v in order:
        ns = boundary[v]
        p_map = {u: i for i, u in enumerate([v] + ns)}
        emask = sum(1 << i for i, u in enumerate(ns) if u in adj[v])
        factors = [([p_map[u] for u in sc], tb) for sc, tb in waiting[v]]
        scores = []
        for mask in range(1 << len(ns)):
            best = -1
            for take in range(1 if emask & mask else 2):
                bits = (mask << 1) | take
                sc = take + sum(
                    tb[sum(((bits >> p) & 1) << j for j, p in enumerate(pl))]
                    for pl, tb in factors
                )
                best = max(best, sc)
            scores.append(best)
        if ns:
            waiting[min(ns, key=pos.get)].append((ns, scores))
        else:
            ans += scores[0]
    return ans


def tagged_entry(edges, e, f, b, c):
    """Repository tagged edge-incidence table entry with zero padding on invalid codes."""
    m = len(edges)
    if e >= m or f >= m:
        return False
    if e == f:
        return (not b) or c
    if c:
        return False
    return bool(set(edges[e]) & set(edges[f]))


def check_six_vertex_witness():
    G6 = ((0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5))
    G6_swap = ((0, 1), (0, 4), (0, 5), (1, 3), (2, 5), (3, 5))
    for name, edges, expected_tau in [("G_6", G6, 2), ("G'_6", G6_swap, 3)]:
        adj = [set() for _ in range(6)]
        for u, v in edges:
            assert u != v and v not in adj[u]
            adj[u].add(v)
            adj[v].add(u)
        assert all(1 <= len(ns) <= 3 for ns in adj)
        for u, v in edges:
            assert not (adj[u] & adj[v]), f"{name} is not triangle-free"
        seen, stack = {0}, [0]
        while stack:
            cur = stack.pop()
            for w in adj[cur] - seen:
                seen.add(w)
                stack.append(w)
        assert len(seen) == 6
        tau_val = 6 - independence(adj)
        assert tau_val == expected_tau, f"{name}: got tau={tau_val}, expected {expected_tau}"

    for mask in range(256):
        e = mask & 7
        f = (mask >> 3) & 7
        b = bool((mask >> 6) & 1)
        c = bool((mask >> 7) & 1)
        e_sw = (e & 6) | (f & 1)
        f_sw = (f & 6) | (e & 1)
        assert tagged_entry(G6, e_sw, f_sw, b, c) == tagged_entry(G6_swap, e, f, b, c)
    print("1. Six-vertex connected witness checked: rect(G_6)=8, rect(G'_6)=9, 0/256 wire-swap differences.")


def check_q3_splice_lemma():
    # Vertices 0..7 = {0,1}^3; open edge (0, 1) and check max independent set under boundaries on (0, 1)
    q3_edges = [
        (u, v) for u in range(8) for v in range(u + 1, 8)
        if (u ^ v).bit_count() == 1 and (u, v) != (0, 1)
    ]
    assert len(q3_edges) == 11
    for x_taken, y_taken in [(0, 0), (1, 0), (0, 1), (1, 1)]:
        best = 0
        for r in range(9):
            for S in itertools.combinations(range(8), r):
                if x_taken and 0 in S:
                    continue
                if y_taken and 1 in S:
                    continue
                Sset = set(S)
                if all(not (u in Sset and v in Sset) for u, v in q3_edges):
                    best = max(best, r)
        expected = 3 if (x_taken and y_taken) else 4
        assert best == expected, f"Q3-e boundary {(x_taken, y_taken)}: got {best}, expected {expected}"
    print("2. Q_3 - e zero-excess cubic splice lemma checked: boundaries (0,0),(1,0),(0,1)->4, (1,1)->3.")


class Builder:
    def __init__(self):
        self.n = 0
        self.edges = []

    def new_verts(self, k):
        s = self.n
        self.n += k
        return list(range(s, s + k))

    def add_edge(self, u, v):
        assert u != v
        self.edges.append((u, v))
        return len(self.edges) - 1


def make_k33_subdiv(B, port_vertex, parity, edge_slots):
    a0, a1, a2, b0, b1, b2, z = B.new_verts(7)
    raw = [(port_vertex, z), (z, a0), (z, b0)]
    for a in (a0, a1, a2):
        for b in (b0, b1, b2):
            if (a, b) != (a0, b0):
                raw.append((a, b))
    for sl, (u, v) in zip(edge_slots, raw, strict=True):
        sl[parity] = B.add_edge(u, v)


def split_3cnf_to_2cnf(clauses, n_vars):
    """Split width-3 clauses (a, b, c) into (a, z) and (~z, b, c)? Wait: after guarding with ~t,
    a 2-literal clause (a, b) becomes (~t, a, b) of width 3!
    For a 3-literal clause (a, b, c), connected-cubic.md replaces (~t, a, b, c) directly by
    (~t, a, z) and (~z, b, c) with private z! We support arbitrary clauses of width 1..3 directly."""
    fresh = n_vars
    guarded_clauses = []
    t_var = None  # allocated after splitting
    raw_split = []
    for cl in clauses:
        assert 1 <= len(cl) <= 3
        if len(cl) <= 2:
            raw_split.append(("guard", cl))
        else:
            fresh += 1
            z = fresh
            a, b, c = cl
            raw_split.append(("guard", (a, z)))
            raw_split.append(("plain", (-z, b, c)))
    t_var = fresh + 1
    guarded_clauses.append((t_var,))
    for kind, cl in raw_split:
        if kind == "guard":
            guarded_clauses.append((-t_var, *cl))
        else:
            guarded_clauses.append(cl)
    return guarded_clauses, t_var


def build_rooted_cubic_cnf(B, clauses, n_vars, parity, slot_alloc):
    """Build rooted connected simple triangle-free graph from 3-CNF:
    all vertices degree 3 EXCEPT root_u (deg 1) and bridge_port z_br (deg 2)."""
    guarded, total_vars = split_3cnf_to_2cnf(clauses, n_vars)
    occs = {v: [] for v in range(1, total_vars + 1)}
    for ci, cl in enumerate(guarded):
        for li, lit in enumerate(cl):
            occs[abs(lit)].append((ci, li, lit > 0))
    active_vars = [v for v in range(1, total_vars + 1) if occs[v]]

    var_rings = {}
    core_edges = []
    for v in active_vars:
        d = len(occs[v])
        if d == 1:
            ve, vo = B.new_verts(2)
            core_edges.append((ve, vo))
            var_rings[v] = [(ve, vo)]
        else:
            ring = B.new_verts(2 * d)
            for idx in range(2 * d):
                core_edges.append((ring[idx], ring[(idx + 1) % (2 * d)]))
            var_rings[v] = [(ring[2 * k], ring[2 * k + 1]) for k in range(d)]

    clause_verts = []
    used_occ = {v: 0 for v in active_vars}
    for cl in guarded:
        cvs = B.new_verts(len(cl))
        clause_verts.append(cvs)
        for i in range(len(cvs)):
            for j in range(i + 1, len(cvs)):
                core_edges.append((cvs[i], cvs[j]))
        for li, lit in enumerate(cl):
            v = abs(lit)
            k = used_occ[v]
            used_occ[v] += 1
            ve, vo = var_rings[v][k]
            core_edges.append((cvs[li], vo if lit > 0 else ve))

    root_u = clause_verts[0][0]
    local_verts = {w for e in core_edges for w in e}
    deg = {v: 0 for v in local_verts}
    for u, v in core_edges:
        deg[u] += 1
        deg[v] += 1
    assert deg[root_u] == 1 and all(1 <= d <= 3 for d in deg.values())

    sub_edges = []
    root_edge = None
    for u, v in core_edges:
        s1, s2 = B.new_verts(2)
        deg[s1] = 2
        deg[s2] = 2
        if u == root_u:
            root_edge = (root_u, s1)
            sub_edges.extend([(s1, s2), (s2, v)])
        elif v == root_u:
            root_edge = (root_u, s2)
            sub_edges.extend([(u, s1), (s1, s2)])
        else:
            sub_edges.extend([(u, s1), (s1, s2), (s2, v)])

    root_slot = slot_alloc("root", 1)[0]
    root_slot[parity] = B.add_edge(*root_edge)
    body_slots = slot_alloc("body", len(sub_edges))
    for sl, (u, v) in zip(body_slots, sub_edges, strict=True):
        sl[parity] = B.add_edge(u, v)

    all_deficient = [v for v in sorted(deg) if v != root_u for _ in range(3 - deg[v])]
    for idx, v in enumerate(all_deficient[:-1]):
        make_k33_subdiv(B, v, parity, slot_alloc(f"neut_{idx}", 11))

    v_last = all_deficient[-1]
    a0, a1, a2, b0, b1, b2, z_att, z_br = B.new_verts(8)
    b_edges = [(v_last, z_att), (z_att, a0), (z_att, b0), (z_br, a1), (z_br, b1)]
    for a in (a0, a1, a2):
        for b in (b0, b1, b2):
            if (a, b) not in ((a0, b0), (a1, b1)):
                b_edges.append((a, b))
    for sl, (u, w) in zip(slot_alloc("br_neut", len(b_edges)), b_edges, strict=True):
        sl[parity] = B.add_edge(u, w)

    # Compute exact theoretical baseline tau_unsat of this rooted gadget (before external cap on root_u):
    # P = sum_{v in active_vars} len(occs[v]), m_cl = len(guarded), r_core = len(core_edges).
    # Unsubdivided core has 2*P? Wait: if d == 1, var_ring has 2 verts; in general sum_v 2*d_v = 2*P,
    # plus sum |cl| = P clause vertices -> 3*P vertices!
    # Max indep of unsubdivided core WITHOUT root_u is P + (m_cl - 1) (setting t=0, z=0 for split clauses!),
    # and WITH root_u is P + m_cl iff source 3-CNF is SAT!
    # Double-subdividing r_core edges adds 2*r_core vertices and +r_core to max indep.
    # Each standard K33 neutralizer adds 7 vertices and +3 to max indep; the 8-vertex bridge neutralizer
    # adds 8 vertices and +3 to max indep.
    P = sum(len(occs[v]) for v in active_vars)
    m_cl = len(guarded)
    r_core = len(core_edges)
    n_std_neut = len(all_deficient) - 1
    v_count = 3 * P + 2 * r_core + 7 * n_std_neut + 8
    alpha_without_u = (P + m_cl - 1) + r_core + 3 * n_std_neut + 3
    return root_u, z_br, v_count, alpha_without_u


def add_cap_keep(B, target_u, parity, slots):
    make_k33_subdiv(B, target_u, parity, slots[:11])
    make_k33_subdiv(B, target_u, parity, slots[11:])
    # Adds 14 vertices, +6 to alpha


def add_cap_kill(B, target_u, parity, slots):
    make_k33_subdiv(B, target_u, parity, slots[:11])
    w, = B.new_verts(1)
    slots[11][parity] = B.add_edge(target_u, w)
    make_k33_subdiv(B, w, parity, slots[12:23])
    make_k33_subdiv(B, w, parity, slots[23:34])
    # Adds 22 vertices; WITHOUT target_u gives +10 to alpha, WITH target_u gives +9 to alpha


def splice_q3_chain(B, u_start, v_end, num_blocks, parity, slots):
    """Replace edge (u_start, v_end) with `num_blocks`串联 copies of Q_3 - (0, 1).
    Uses 12 * num_blocks + 1 edges total (11 internal per Q_3, plus num_blocks + 1 link edges)."""
    assert len(slots) == 12 * num_blocks + 1
    cur = u_start
    pos = 0
    for _ in range(num_blocks):
        verts = B.new_verts(8)
        slots[pos][parity] = B.add_edge(cur, verts[0])
        pos += 1
        for a in range(8):
            for b in range(a + 1, 8):
                if (a ^ b).bit_count() == 1 and (a, b) != (0, 1):
                    slots[pos][parity] = B.add_edge(verts[a], verts[b])
                    pos += 1
        cur = verts[1]
    slots[pos][parity] = B.add_edge(cur, v_end)


def pad_clauses_same_shape(phi0, phi1, n_vars):
    """Pad two 3-CNFs to equal clause-width histogram and equal active variable count using
    tautological clauses on fresh variables so both sides allocate identical slot counts."""
    # Make every clause width 3 by repeating last literal, and ensure variables 1..max_v all appear!
    c0 = [tuple(cl) + (cl[-1],) * (3 - len(cl)) for cl in phi0]
    c1 = [tuple(cl) + (cl[-1],) * (3 - len(cl)) for cl in phi1]
    target_len = max(len(c0), len(c1), 1)
    fresh_base = n_vars + 1
    # Ensure every variable 1..n_vars appears at least once in both via tautology (v, ~v, ~v)
    extra_vars = 1
    v_top = n_vars + extra_vars
    for v in range(1, v_top + 1):
        c0.append((v, -v, -v))
        c1.append((v, -v, -v))
    while len(c0) < len(c1):
        c0.append((v_top, -v_top, -v_top))
    while len(c1) < len(c0):
        c1.append((v_top, -v_top, -v_top))
    return c0, c1, v_top


def build_sqrt_budget_pair(phi0_raw, phi1_raw, n_vars, side, pad_to_sqrt=True):
    phi0, phi1, v_top = pad_clauses_same_shape(phi0_raw, phi1_raw, n_vars)
    B = Builder()
    pair_list = []
    named_blocks = {}

    def alloc(tag, k):
        if tag not in named_blocks:
            start = len(pair_list)
            for _ in range(k):
                pair_list.append([None, None])
            named_blocks[tag] = pair_list[start:start + k]
        return named_blocks[tag]

    u0, z0, vH0, aH0 = build_rooted_cubic_cnf(B, phi0, v_top, 0, lambda t, k: alloc(("h0", t), k))
    u1, z1, vH1, aH1 = build_rooted_cubic_cnf(B, phi1, v_top, 1, lambda t, k: alloc(("h0", t), k))
    assert (vH0, aH0) == (vH1, aH1)

    d0, zd0, vD0, aD0 = build_rooted_cubic_cnf(B, [(1, 1, 1)], 1, 0, lambda t, k: alloc(("d0", t), k))
    d1, zd1, vD1, aD1 = build_rooted_cubic_cnf(B, [(1, 1, 1)], 1, 1, lambda t, k: alloc(("d0", t), k))
    assert (vD0, aD0) == (vD1, aD1)

    kill_slots = alloc("kill", 34)
    keep_slots = alloc("keep", 22)
    if side == "left":
        add_cap_kill(B, u1, 0, kill_slots)
        add_cap_kill(B, d0, 1, kill_slots)
        add_cap_keep(B, u0, 1, keep_slots)
        add_cap_keep(B, d1, 0, keep_slots)
    else:
        add_cap_kill(B, u0, 1, kill_slots)
        add_cap_kill(B, d1, 0, kill_slots)
        add_cap_keep(B, u1, 0, keep_slots)
        add_cap_keep(B, d0, 1, keep_slots)

    # Unpadded totals:
    # Vertices: 2*vH0 + 2*vD0 + 2*14 (keep) + 2*22 (kill) + 4 (hub)
    N0 = 2 * vH0 + 2 * vD0 + 28 + 44 + 4
    # Alpha when active formula has SAT bit b in {0, 1}:
    # Active H + keep: (aH0 + b) + 6
    # Killed H + kill: aH0 + 10
    # Dummy_keep (SAT=1) + keep: (aD0 + 1) + 6
    # Dummy_kill (SAT=1) + kill: aD0 + 10
    # Hub {m0, m1, n0, n1}: +2
    alpha0_unsat = (aH0 + 6) + (aH0 + 10) + (aD0 + 7) + (aD0 + 10) + 2
    tau0_sat = N0 - (alpha0_unsat + 1)
    excess_sat = tau0_sat - (N0 // 2)
    assert excess_sat >= 16, f"expected excess >= 16, got {excess_sat}"

    num_q3 = ceil((excess_sat * excess_sat - N0) / 16) if pad_to_sqrt else 0
    num_q3 = max(0, num_q3)

    m0, m1, n0, n1 = B.new_verts(4)
    # Splice `num_q3` copies of Q_3 - e into (m0, n0) [even] and (m1, n1) [odd]!
    hub_links = alloc("hub_links", 3)
    hub_links[0][0] = B.add_edge(z0, m0)
    hub_links[0][1] = B.add_edge(z1, m1)
    hub_links[1][0] = B.add_edge(zd0, n0)
    hub_links[1][1] = B.add_edge(zd1, n1)
    hub_links[2][0] = B.add_edge(m1, n0)
    hub_links[2][1] = B.add_edge(m0, n1)

    q3_slots = alloc("q3_pad", 12 * num_q3 + 1)
    splice_q3_chain(B, m0, n0, num_q3, 0, q3_slots)
    splice_q3_chain(B, m1, n1, num_q3, 1, q3_slots)

    edges = []
    for ee, eo in pair_list:
        assert ee is not None and eo is not None
        edges.append(B.edges[ee])
        edges.append(B.edges[eo])

    N = B.n
    assert N == N0 + 16 * num_q3
    if pad_to_sqrt:
        assert isqrt(N) == excess_sat
    budget = N // 2 + isqrt(N) if pad_to_sqrt else tau0_sat
    return N, edges, budget


def verify_cubic_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(ns) == 3 for ns in adj)
    for u, v in edges:
        assert not (adj[u] & adj[v])
    seen, stack = {0}, [0]
    while stack:
        cur = stack.pop()
        for w in adj[cur] - seen:
            seen.add(w)
            stack.append(w)
    assert len(seen) == n
    return adj


def verify_full_padded_table_swap(eL, eR):
    """Bit-sliced O(P2) exact verification of ALL 4 * P2 * P2 padded truth-table entries."""
    assert len(eL) == len(eR) and len(eL) % 2 == 0
    M = len(eL)
    P2 = 1 << (M - 1).bit_length()
    v_inc_L = [set() for _ in range(max(max(e) for e in eL) + 1)]
    v_inc_R = [set() for _ in range(max(max(e) for e in eR) + 1)]
    for idx, (u, v) in enumerate(eL):
        v_inc_L[u].add(idx)
        v_inc_L[v].add(idx)
    for idx, (u, v) in enumerate(eR):
        v_inc_R[u].add(idx)
        v_inc_R[v].add(idx)

    rowL = [0] * P2
    rowR = [0] * P2
    for e in range(M):
        u, v = eL[e]
        m1 = 0
        for f in (v_inc_L[u] | v_inc_L[v]):
            if f != e:
                m1 |= 1 << f
        rowL[e] = m1
        u2, v2 = eR[e]
        m2 = 0
        for f in (v_inc_R[u2] | v_inc_R[v2]):
            if f != e:
                m2 |= 1 << f
        rowR[e] = m2

    even_mask = ((1 << P2) - 1) // 3          # 0b0101...01 (bits 0, 2, 4, ...)
    odd_mask = even_mask << 1                 # 0b1010...10 (bits 1, 3, 5, ...)
    for p in range(P2 // 2):
        exp_even_row = (rowL[2 * p] & even_mask) | ((rowL[2 * p + 1] & even_mask) << 1)
        exp_odd_row = (rowL[2 * p + 1] & odd_mask) | ((rowL[2 * p] & odd_mask) >> 1)
        assert rowR[2 * p] == exp_even_row, f"mismatch at even row {2 * p}"
        assert rowR[2 * p + 1] == exp_odd_row, f"mismatch at odd row {2 * p + 1}"
    return 4 * P2 * P2


def check_paired_sqrt_cubic():
    phi_sat = [(1, 2, 2), (-1, 2, 2)]       # SAT: x1=T, x2=T
    phi_unsat = [(1,), (-1,)]               # UNSAT: x1 and ~x1

    # First verify full padded power-of-two table swap + exact covers on unpadded & sqrt-padded!
    for pad_mode, label in [(False, "unpadded"), (True, "exact K(N)=N/2+isqrt(N)")]:
        for s0, c0 in [("SAT", phi_sat), ("UNSAT", phi_unsat)]:
            for s1, c1 in [("SAT", phi_sat), ("UNSAT", phi_unsat)]:
                NL, eL, KL = build_sqrt_budget_pair(c0, c1, 2, "left", pad_to_sqrt=pad_mode)
                NR, eR, KR = build_sqrt_budget_pair(c0, c1, 2, "right", pad_to_sqrt=pad_mode)
                assert (NL, len(eL), KL) == (NR, len(eR), KR)
                adjL = verify_cubic_graph(NL, eL)
                adjR = verify_cubic_graph(NR, eR)
                tauL = NL - independence(adjL)
                tauR = NR - independence(adjR)
                assert (tauL <= KL) == (s0 == "SAT"), f"{label}: tauL={tauL}, K={KL}, s0={s0}"
                assert (tauR <= KR) == (s1 == "SAT"), f"{label}: tauR={tauR}, K={KR}, s1={s1}"
                assert tauL == KL + (0 if s0 == "SAT" else 1)
                assert tauR == KR + (0 if s1 == "SAT" else 1)
                if not pad_mode and s0 == "SAT" and s1 == "UNSAT":
                    checked_entries = verify_full_padded_table_swap(eL, eR)
                elif pad_mode and s0 == "SAT" and s1 == "UNSAT":
                    # Also verify full padded table on the exact K(N) = N/2 + isqrt(N) instance!
                    checked_sqrt = verify_full_padded_table_swap(eL, eR)
                    sqrt_stats = (NL, len(eL), KL, tauL, tauR, checked_sqrt)
    NL, ML, KL, tL, tR, entries = sqrt_stats
    print(
        f"3. Exact K(N)=N/2+isqrt(N) connected cubic pairs checked across all 4 (SAT/UNSAT) states:\n"
        f"   N={NL} (isqrt={isqrt(NL)}), M={ML}, K(N)={KL}, mixed (SAT,UNSAT)->tau=({tL},{tR}), "
        f"verified {entries:,} padded truth-table entries with 0 mismatches."
    )


def simulate_tournament_self_reduction():
    """Simulate recovering a satisfying assignment of a 3-variable 3-CNF using ONLY
    an adversarial valid single-budget cutoff s(G)."""
    # Unique satisfying assignment: x1=False, x2=True, x3=False -> (-1,), (2,), (-3,), (1, 2, 3)
    formula = [(-1, -2, -3), (-1, 2, -3), (-1, 2, 3), (1, 2, -3), (1, 2, 3), (-1, -2, 3), (1, -2, -3)]
    # Wait: 7 out of 8 3-clauses leaves UNIQUE satisfying assignment:
    # Forbidden: (T,T,T), (T,F,T), (T,F,F), (F,F,T), (F,F,F), (T,T,F), (F,T,T)
    # Surviving: (x1=False, x2=True, x3=False)!

    def restrict_cnf(clauses, var, val):
        out = []
        for cl in clauses:
            lit_true = var if val else -var
            lit_false = -lit_true
            if lit_true in cl:
                continue
            rem = tuple(x for x in cl if x != lit_false)
            if not rem:
                # Contradiction: represent as (1,) and (-1,) on dummy var 1
                return [(1,), (-1,)]
            out.append(rem)
        return out if out else [(1, -1)]  # Tautology

    def adversarial_single_budget_cutoff(n, edges):
        """Simulates ANY valid cutoff s(G) at K(N) = N//2 + isqrt(N):
        Suppose C*(T_G) = 10_000 (identical on wire-swapped pairs!).
        Adversary tries to hide information: outputs 10_000 on YES, and 9_999 on NO."""
        adj = verify_cubic_graph(n, edges)
        tau_val = n - independence(adj)
        K = n // 2 + isqrt(n)
        # Adversarial non-constant YES/NO margins still must satisfy s(NO) < C* <= s(YES)!
        return 10_000 if tau_val <= K else 9_999

    assignment = {}
    cur_clauses = formula
    for var in (1, 2, 3):
        c_false = restrict_cnf(cur_clauses, var, False)
        c_true = restrict_cnf(cur_clauses, var, True)
        # Use unpadded or sqrt-padded? Use sqrt-padded on small or unpadded? Let's use sqrt-padded?
        # Wait: let's check speed of sqrt-padded: N ~ 20,000 takes ~1s in elimination; 6 calls = ~3s!
        # Let's run it on actual sqrt-padded K(N) = N/2 + isqrt(N) to verify the real theorem!
        nL, eL, _ = build_sqrt_budget_pair(c_false, c_true, 3, "left", pad_to_sqrt=True)
        nR, eR, _ = build_sqrt_budget_pair(c_false, c_true, 3, "right", pad_to_sqrt=True)
        sL = adversarial_single_budget_cutoff(nL, eL)
        sR = adversarial_single_budget_cutoff(nR, eR)
        chosen = True if sR > sL else False
        assignment[var] = chosen
        cur_clauses = c_true if chosen else c_false

    assert assignment == {1: False, 2: True, 3: False}, f"wrong assignment {assignment}"
    print(f"4. End-to-end single-budget K(N) tournament SAT self-reduction recovered {assignment}.")


if __name__ == "__main__":
    check_six_vertex_witness()
    check_q3_splice_lemma()
    check_paired_sqrt_cubic()
    simulate_tournament_self_reduction()
    print("ALL SINGLE-BUDGET CONNECTED CUBIC CUTOFF CHECKS PASSED.")
