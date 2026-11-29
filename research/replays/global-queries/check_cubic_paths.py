"""Path and four-mode controls. Optionally supply an original binary row file."""

from argparse import ArgumentParser
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random


WIDTH = 14
ROWS = 1 << WIDTH
FULL = (1 << ROWS) - 1
ONES = tuple(sum(1 << r for r in range(ROWS) if r & (1 << i)) for i in range(WIDTH))
PAIRS = tuple(combinations(range(WIDTH), 2))
PARITY = {6, 9}
CORNERS = {b: k for k in range(4) for b in (1 << k, 15 ^ (1 << k))}
OPS = sorted(PARITY | set(CORNERS))
NONLINEAR = sorted(CORNERS)


def op(f, a, b):
    return (f >> (a + 2*b)) & 1


def analyze(table, check_shears=False):
    for i, one in enumerate(ONES):
        low = FULL ^ one
        shifted = table >> (1 << i)
        assert low & shifted & ~table and low & table & ~shifted, ("unate", i)
    pdata = mdata = 0
    for i, j in PAIRS:
        low = FULL & ~ONES[i] & ~ONES[j]
        si, sj = 1 << i, 1 << j
        vals = [table, table >> si, table >> sj, table >> (si+sj)]
        masks = set()
        for mask in OPS:
            cases = low
            for k, v in enumerate(vals):
                cases &= v if mask & (1 << k) else ~v
            if cases:
                masks.add(mask)
        corners = {CORNERS[m] for m in masks if m in CORNERS}
        has_parity = bool(PARITY & masks)
        assert has_parity or len(corners) > 1, ("fixed corner", i, j, masks)
        if i < 12:
            assert has_parity or (len({c & 1 for c in corners}) == 2
                                  and len({c >> 1 for c in corners}) == 2), (i, j, masks)
        if check_shears:
            # Losing the retained variable in the sheared table is equivalent
            # to invariance under a simultaneous flip of the two physical bits.
            assert low & ((vals[0] ^ vals[3]) | (vals[1] ^ vals[2]))
        pdata += has_parity
        mdata += not has_parity
    return pdata, mdata


def connected(edges):
    seen = {0}
    for _ in range(16):
        seen |= {b for a,b in edges if a in seen} | {a for a,b in edges if b in seen}
    return len(seen) == 16


def controls(rng):
    base = {tuple(sorted((i, (i+1) % 16))) for i in range(16)}
    base.update((i, i+8) for i in range(8))
    yield sorted(base)
    for _ in range(5):
        for _ in range(35):
            e1, e2 = rng.sample(sorted(base), 2)
            a, b = e1
            c, d = e2
            if rng.randrange(2):
                c, d = d, c
            if len({a,b,c,d}) != 4:
                continue
            n1, n2 = tuple(sorted((a,c))), tuple(sorted((b,d)))
            if n1 in base or n2 in base:
                continue
            proposed = (base - {e1,e2}) | {n1,n2}
            if connected(proposed):
                base = proposed
        assert all(sum(u in e for e in base) == 3 for u in range(16))
        yield sorted(base)


def mode_slices(edges, labels):
    eq = {(u, u) for u in labels}
    adj = set()
    inc = set()
    for priv_idx, (a, b) in enumerate(edges, start=16):
        u, v, e = labels[a], labels[b], labels[priv_idx]
        adj.update(((u, v), (v, u)))
        inc.update(((u, e), (v, e)))
    tri = adj | inc | {(y, x) for x, y in inc}
    return tuple(sum(1 << (x + (y << 6)) for x, y in pairs)
                 for pairs in (eq, adj, inc, tri))


def exhaust_graphs(rng):
    graphs = list(controls(rng))
    assert len({tuple(e) for e in graphs}) == len(graphs)
    total = parity = varied = 0
    for edges in graphs:
        for labels in (list(range(40)), [(3*i+11) % 64 for i in range(40)],
                       rng.sample(range(64), 40)):
            modes = mode_slices(edges, labels)
            for perm in permutations(modes):
                table = sum(m << (4096*i) for i, m in enumerate(perm))
                p, v = analyze(table)
                parity += p
                varied += v
                total += 1
    return len(graphs), total, parity, varied


def chain_types(max_length=4):
    # A unary map is its two output bits, so identity=2, negation=1.
    last = {(0, frozenset({2}))}
    all_paths = set(last)
    for _ in range(max_length):
        extended = set()
        for count, unary in last:
            for gate in OPS:
                a = count + (gate in PARITY)
                if a > 1:
                    continue
                new = frozenset(op(gate, u & 1, b) + 2*op(gate, u >> 1, b)
                                for u, b in product(unary, range(2)))
                extended.add((a, new))
        all_paths |= extended
        last = extended
    return sorted(all_paths, key=lambda row: (row[0], sorted(row[1])))


def check_path_polarities():
    paths = chain_types()
    mergers = 0
    for (ax, xmaps), (ay, ymaps), merger in product(paths, paths, OPS):
        if ax + ay + (merger in PARITY) > 1:
            continue
        full = set()
        for ux, uy in product(xmaps, ymaps):
            table = sum(op(merger, (ux >> x) & 1, (uy >> y) & 1) << (x+2*y)
                        for x, y in product(range(2), repeat=2))
            if table in OPS:
                full.update((table, 15 ^ table))
        corners = {CORNERS[m] for m in full if m in CORNERS}
        if merger in PARITY:
            assert full <= PARITY
        else:
            assert not (full & PARITY)
            if not ax:
                assert len({v & 1 for v in corners}) <= 1
            if not ay:
                assert len({v >> 1 for v in corners}) <= 1
        mergers += 1
    return len(paths), mergers


def apply_chain(x, gates, guards):
    for g, b in zip(gates, guards):
        x = op(g, x, b)
    return x


def all_enabled(gates, guards):
    return int(all(op(g, 0, v) != op(g, 1, v) for g, v in zip(gates, guards)))


def check_terminal_derivatives(rng):
    nets = guards_tested = 0
    for a, b, c in product(range(4), repeat=3):
        xg, yg, cg = [[rng.choice(NONLINEAR) for _ in range(z)] for z in (a,b,c)]
        merge = rng.choice(sorted(PARITY))
        for bits in product((0, 1), repeat=a+b+c):
            xb, yb, cb = bits[:a], bits[a:a+b], bits[a+b:]
            expected_x = all_enabled(xg, xb) & all_enabled(cg, cb)
            expected_y = all_enabled(yg, yb) & all_enabled(cg, cb)
            vals = {}
            for x, y in product((0,1), repeat=2):
                u, v = apply_chain(x, xg, xb), apply_chain(y, yg, yb)
                vals[x, y] = apply_chain(op(merge, u, v), cg, cb)
            for z in (0,1):
                assert vals[0,z] ^ vals[1,z] == expected_x
                assert vals[z,0] ^ vals[z,1] == expected_y
            guards_tested += 1
        nets += 1
    return nets, guards_tested


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="14-input truth rows in increasing address order")
    args = parser.parse_args()
    rng = Random(142511)
    print("unary path types and one-affine merger patterns:", check_path_polarities())
    print("terminal-derivative circuits and guard assignments:", check_terminal_derivatives(rng))
    graph_count, tables, parity, varied = exhaust_graphs(rng)
    print("connected cubic controls:", graph_count)
    print("full 16,384-row four-mode control tables:", tables)
    print("pairs with a parity section / varying exceptional corner:", parity, varied)
    assert parity + varied == tables * 91
    if args.table:
        rows = "".join(args.table.read_text(encoding="ascii").split())
        if len(rows) != ROWS or set(rows) != {"0", "1"}:
            parser.error("expected exactly 16,384 binary truth values")
        print("supplied original table, full-section counts:",
              analyze(int(rows[::-1], 2), check_shears=True))


if __name__ == "__main__":
    main()
