[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `quadratic/`

- [`quadratic/check_quadratic_graphs.py`](#src-quadratic-check-quadratic-graphs-py)
- [`quadratic/check_reachable_leaf.py`](#src-quadratic-check-reachable-leaf-py)

<a id="src-quadratic-check-quadratic-graphs-py"></a>

<details>
<summary>quadratic/check_quadratic_graphs.py</summary>

<!-- master-source quadratic/check_quadratic_graphs.py 73d2753359792a62ef0dc290db86722f30232fc1020e86cef982b798cfb4811f -->
~~~~~~~python
"""Finite checks for quadratic-system elimination, the product grid, and plane-free graphs."""

from itertools import combinations
from math import comb
from random import Random


def basis(vectors):
    pivots = {}
    chosen = []
    for v in vectors:
        w = reduce_by(v, pivots)
        if w:
            pivots[w.bit_length() - 1] = w
            chosen.append(v)
    return pivots, chosen


def reduce_by(v, pivots):
    for i in sorted(pivots, reverse=True):
        if v & (1 << i):
            v ^= pivots[i]
    return v


def span(vectors):
    vals = [0]
    for v in vectors:
        vals.extend([x ^ v for x in vals])
    return vals


def complement(vectors, n):
    _, all_basis = basis(vectors + [1 << i for i in range(n)])
    return all_basis[len(vectors):]


def feature(x, n):
    out = 1 | (x << 1)
    for j, (u, v) in enumerate(combinations(range(n), 2)):
        out |= ((x >> u) & (x >> v) & 1) << (1 + n + j)
    return out


def is_affine(space):
    if not space:
        return True
    origin = min(space)
    return len(space) == 1 << len(basis(x ^ origin for x in space)[1])


def degree_at_most_two(table, n):
    c = list(table)
    for i in range(n):
        for x in range(1 << n):
            if x & (1 << i):
                c[x] ^= c[x ^ (1 << i)]
    return all(not val for x, val in enumerate(c) if x.bit_count() > 2)


def verify_system(table, n):
    """Input table stores all equation values as an integer at each point."""
    variety = {x for x, v in enumerate(table) if not v}
    if not variety:
        return False
    W = [w for w in range(1 << n) if all(
        table[x ^ w] ^ table[x] == table[w] ^ table[0] for x in range(1 << n))]
    wb = basis(W)[1]
    zs = span(complement(wb, n))
    r = len(zs).bit_length() - 1
    deriv = lambda w: table[w] ^ table[0]
    kernel = [w for w in W if not deriv(w)]
    kb = basis(kernel)[1]
    a = len(kb)
    image, im_basis = basis(deriv(w) for w in wb)
    section = dict(zip(span(im_basis), span([next(w for w in wb if deriv(w) == im) for im in im_basis])))
    residual = [reduce_by(table[z], image) for z in zs]
    e = len(basis(residual)[1])
    graph = [z ^ section[table[z] ^ residual[i]] ^ y for y in span(kb) for i, z in enumerate(zs)]
    assert len(set(graph)) == len(graph) and degree_at_most_two(graph, r + a)
    zero = {i for i, val in enumerate(residual) if not val}
    assert variety == {graph[(j << r) | i] for i in zero for j in range(1 << a)}

    # Construct a maximal polar-isotropic subspace, then check all affine cells.
    U = [0]
    for h in range(1, 1 << r):
        if h not in U and all(residual[h ^ u] ^ residual[h] ^ residual[u] ^ residual[0] == 0 for u in U):
            U += [u ^ h for u in U]
    t = len(U).bit_length() - 1
    assert t * (e + 1) >= r
    unseen = set(range(1 << r))
    while unseen:
        z = min(unseen)
        coset = {z ^ u for u in U}
        unseen -= coset
        cell = coset & zero
        assert is_affine(cell) and (not cell or len(cell) >= 1 << max(t - e, 0))

    # Starting from each zero, every maximally extended solution flat meets the parity bound.
    for z in zero:
        flat = {z}
        for h in range(1, 1 << r):
            if z ^ h not in flat and all(x ^ h in zero for x in flat):
                flat |= {x ^ h for x in flat}
        local_dim = len(flat).bit_length() - 1
        assert (e + 1) * local_dim + 2 * e >= r
        assert len(variety) <= 1 << ((e + 1) * (a + local_dim) + 2 * e)
    return True


def check_elimination():
    n = 3
    features = [feature(x, n) for x in range(1 << n)]
    poly = [[(coeff & f).bit_count() & 1 for f in features] for coeff in range(128)]
    checked = 0
    for p, q in combinations(range(len(poly)), 2):
        table = [v | (w << 1) for v, w in zip(poly[p], poly[q])]
        checked += verify_system(table, n)
    rng = Random(1729)
    for n in (4, 5, 6):
        features = [feature(x, n) for x in range(1 << n)]
        for p in (1, 2, 3, 4):
            for _ in range(45):
                forms = [rng.getrandbits(1 + n + comb(n, 2)) for _ in range(p)]
                table = [sum(((q & f).bit_count() & 1) << j for j, q in enumerate(forms)) for f in features]
                checked += verify_system(table, n)
    # Three nonlinear graph equations with separate linear output directions.
    tab = [sum((((x >> (3 + j)) ^ ((x >> a) & (x >> b))) & 1) << j
               for j, (a, b) in enumerate(combinations(range(3), 2))) for x in range(64)]
    assert verify_system(tab, 6)
    return checked + 1


def check_rank_count():
    for n in range(1, 5):
        m = 1 + n + comb(n, 2)
        features = [feature(x, n) for x in range(1 << n)]
        actual = 0
        for coeff in range(1 << m):
            q = [(coeff & f).bit_count() & 1 for f in features]
            rows = [sum((q[(1 << i) ^ (1 << j)] ^ q[1 << i] ^ q[1 << j] ^ q[0]) << j
                        for j in range(n)) for i in range(n)]
            actual += len(basis(rows)[1]) <= 2
        assert actual == (1 << (n + 1)) * (1 + ((1 << n) - 1) * ((1 << n) - 2) // 6)


def check_grid():
    groups = [[0, 1], [2, 3], [4]]
    v, g = 5, len(groups)
    edges = [sum(1 << i for i in (a, b)) for j in range(g) for k in range(j + 1, g)
             for a in groups[j] for b in groups[k]]
    witnesses = []
    for word in range(1 << (v + g)):
        x = word & ((1 << v) - 1)
        if any(any((x >> i) & 1 and sum((x >> j) & 1 for j in group if j < i) & 1 for i in group)
               for group in groups):
            continue
        parity, previous = 0, 0
        for j, group in enumerate(groups):
            active = sum((x >> i) & 1 for i in group) & 1
            current = (word >> (v + j)) & 1
            if previous & active or current ^ previous != (active & parity):
                break
            previous = current
            parity ^= active
        else:
            if previous and not parity:
                witnesses.append((word, x))
    assert set(edges) == {x for _, x in witnesses} and len(edges) == len(witnesses)
    for choose in range(1 << len(edges)):
        wanted = {s for j, s in enumerate(edges) if choose & (1 << j)}
        masks = [sum((s ^ (1 << i)) for s in edges if s not in wanted and (s & -s) == 1 << i)
                 for i in range(v)]
        surviving = {x for _, x in witnesses if all(not (x >> i & 1 and (x & mask).bit_count() & 1)
                                                     for i, mask in enumerate(masks))}
        assert surviving == wanted
    return len(edges)


def remainder(x, p):
    while x.bit_length() >= p.bit_length():
        x ^= p << (x.bit_length() - p.bit_length())
    return x


def make_graph(m):
    d = (3 * m).bit_length()
    q = 1 << d
    mod = next(p for p in range(q, 2 * q) if all(remainder(p, a)
               for deg in range(1, d // 2 + 1) for a in range(1 << deg, 2 << deg)))

    def mul(x, y):
        out = 0
        for j in range(d):
            if y & (1 << j):
                out ^= x << j
        return remainder(out, mod)

    pairs = list(combinations(range(1, q), 2))
    dots = [[(t & x).bit_count() & 1 for x in range(q)] for t in range(q)]
    covers = []
    for l, h in pairs:
        covers.append(sum((dots[l][a] * dots[h][b] ^ dots[l][b] * dots[h][a]) << i
                          for i, (a, b) in enumerate(pairs)))
    chosen = []
    unmatched = (1 << len(pairs)) - 1
    while unmatched:
        j = max(range(len(pairs)), key=lambda i: (unmatched & covers[i]).bit_count())
        assert 8 * (unmatched & covers[j]).bit_count() >= 3 * unmatched.bit_count()
        chosen.append(pairs[j])
        unmatched &= ~covers[j]
    assert len(chosen) <= 3 * d
    blocks = (m + d - 1) // d
    samples = 3 * (blocks - 1) + 1
    graph = []
    for x in range(1 << m):
        word = x
        at = m
        for t in range(samples):
            y = 0
            for j in reversed(range(blocks)):
                y = mul(y, t) ^ ((x >> (d * j)) & (q - 1))
            for l, h in chosen:
                word |= (dots[l][y] * dots[h][y]) << at
                at += 1
        graph.append(word)
    assert degree_at_most_two(graph, m)
    sums = {x ^ y for x, y in combinations(graph, 2)}
    assert len(sums) == comb(1 << m, 2)
    return d, samples, len(chosen), m + samples * len(chosen)


if __name__ == "__main__":
    checked = check_elimination()
    check_rank_count()
    grid = check_grid()
    print(f"Verified both entropy arguments on {checked} nonempty systems; all rank counts through n=4.")
    print(f"Verified every subset of the {grid}-point lifted grid.")
    for m in (4, 7, 9):
        d, u, inner, n = make_graph(m)
        print(f"Plane-free graph: m={m}, n={n}, field degree={d}, {u} evaluation sites, {inner} inner products.")
~~~~~~~

</details>

<a id="src-quadratic-check-reachable-leaf-py"></a>

<details>
<summary>quadratic/check_reachable_leaf.py</summary>

<!-- master-source quadratic/check_reachable_leaf.py 5b383e296e140c654667cbb3824793fabea9d28ac430cf4846d6d6987274baac -->
~~~~~~~python
"""Check the minimal read-once path and the weighted cover identities on actual truth tables."""

from itertools import combinations, product
from random import Random

from check_quadratic_graphs import basis, feature, is_affine


def tree(j):
    inputs = 2 * j
    gates = [("and", 2 * i, 2 * i + 1) for i in range(j)]
    output = inputs
    for i in range(1, j):
        gates.append(("or", output, inputs + i))
        output = inputs + len(gates) - 1
    return gates, output


def eval_tree(j, x):
    gates, out = tree(j)
    wires = [(x >> i) & 1 for i in range(2 * j)]
    for op, l, r in gates:
        wires.append((wires[l] & wires[r]) if op == "and" else (wires[l] | wires[r]))
    return wires[out]


def syndrome(x, p):
    return sum((((x >> (2 * i)) & 3) == 3) << i for i in range(p))


def check_tree(p):
    n = 2 * p
    table = [eval_tree(p, x) for x in range(1 << n)]
    assert all(bool(v) == bool(syndrome(x, p)) for x, v in enumerate(table))
    potentials = []
    for done in range(p):
        j = p - done
        gates, out = tree(j)
        fanout = [0] * (2 * j + len(gates))
        for op, l, r in gates:
            assert l != r
            fanout[l] += 1
            fanout[r] += 1
        assert fanout[:2 * j] == [1] * (2 * j)
        for i in range(j):
            w = 2 * j + i
            reads = [(op, (r if l == w else l)) for op, l, r in gates if w in (l, r)]
            if j == 1:
                assert w == out and not reads
            else:
                assert len(reads) == 1 and reads[0][0] == "or" and reads[0][1] >= 2 * j
        phi = 20 * len(gates) + 41 * 2 * j - 10 * sum(v <= 1 for v in fanout[:2 * j])
        assert phi == 102 * j - 20
        potentials.append(phi)
        residual = [eval_tree(j, y) for y in range(1 << (2 * j))]
        assert all(any(v != residual[y ^ a] for y, v in enumerate(residual))
                   for a in range(1, len(residual)))
        for x, value in enumerate(table):
            sx = syndrome(x, p)
            if not sx & ((1 << done) - 1):
                assert value == residual[x >> (2 * done)]
                if sx & (1 << done):
                    assert value
    assert all(x - y == 102 for x, y in zip(potentials, potentials[1:]))
    leaf = [x for x, v in enumerate(table) if not v]
    assert len(leaf) == 3 ** p
    assert set(syndrome(x, p) for x in range(1 << n)) == set(range(1 << p))
    rank = len(basis(feature(x, n) for x in leaf)[1])
    assert rank == 1 + n + n * (n - 1) // 2 - p
    for coeff in range(1 << p):
        q = [(coeff & syndrome(x, p)).bit_count() & 1 for x in range(1 << n)]
        rows = [sum((q[(1 << i) ^ (1 << j)] ^ q[1 << i] ^ q[1 << j] ^ q[0]) << j
                    for j in range(n)) for i in range(n)]
        assert len(basis(rows)[1]) == 2 * coeff.bit_count()
    for x in range(1 << n):
        # Three possible lines in each allowed local triple.
        lines = [[(0, 1), (0, 2), (1, 2)] for _ in range(p)]
        choices = [sum(((x >> (2 * i)) & 3) in line for line in lines[i]) for i in range(p)]
        multiplicity = 1
        for count in choices:
            multiplicity *= count
        assert multiplicity == (2 ** p if x in leaf else 0)
    return potentials


def aff(form, x):
    return (form & 1) ^ ((form >> 1) & x).bit_count() % 2


def rand_lits(rng, n, count):
    while True:
        v = [rng.randrange(1, 1 << n) for _ in range(count)]
        if len(basis(v)[1]) == count:
            return [(w << 1) | rng.getrandbits(1) for w in v]


def local(rng, n, kind):
    forms = rand_lits(rng, n, {"affine": 1, "triple": 2, "singleton": 2, "graph": 3}[kind])
    # Terms are lists of affine forms to set to zero. All nonzero weights in a given
    # identity equal 1/denominator, including for a signed affine form.
    if kind == "affine":
        a, = forms
        return lambda x: not aff(a, x), [[a]], 1, 1
    if kind == "triple":
        a, b = forms
        return lambda x: not (aff(a, x) & aff(b, x)), [[a], [b], [a ^ b ^ 1]], 2, 1
    if kind == "singleton":
        a, b = forms
        return lambda x: aff(a, x) & aff(b, x), [[a ^ 1, b ^ 1]], 1, 2
    a, b, c = forms
    return lambda x: aff(c, x) == aff(a, x) * aff(b, x), [[a, c], [a ^ 1, b ^ c]], 1, 2


def check_mixtures():
    rng = Random(424242)
    kinds = ("affine", "triple", "singleton", "graph")
    totals = [0, 0]
    for count in range(1, 5):
        for seq in product(kinds, repeat=count):
            n = 5
            tests = [local(rng, n, kind) for kind in seq]
            variety = {x for x in range(1 << n) if all(q[0](x) for q in tests)}
            denominator = 2 ** seq.count("triple")
            terms = list(product(*(q[1] for q in tests)))
            assert len(terms) == 3 ** seq.count("triple") * 2 ** seq.count("graph")
            min_dim = max(0, n - sum(q[3] for q in tests))
            volume = [0] * (1 << n)
            for cell in terms:
                flat = {x for x in range(1 << n) if not any(aff(f, x) for forms in cell for f in forms)}
                assert is_affine(flat) and (not flat or len(flat) >= 1 << min_dim)
                for x in flat:
                    volume[x] += 1
            assert all(w == denominator * (x in variety) for x, w in enumerate(volume))
            totals[0] += 1
            totals[1] += bool(variety)
    return totals


if __name__ == "__main__":
    for p in range(1, 6):
        print(f"p={p}: leaf size {3**p}, residual potentials {check_tree(p)}.")
    total, nonempty = check_mixtures()
    print(f"Verified affine-cover identities and flat dimensions on {total} signed systems ({nonempty} nonempty).")
~~~~~~~

</details>
