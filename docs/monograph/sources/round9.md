[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `round9/`

- [`round9/censuslean/Census.lean`](#src-round9-censuslean-census-lean)
- [`round9/extractor/check_residual_circuit.py`](#src-round9-extractor-check-residual-circuit-py)
- [`round9/extractor/check_width.py`](#src-round9-extractor-check-width-py)
- [`round9/layers/check_layers.py`](#src-round9-layers-check-layers-py)
- [`round9/layers/check_sidon.py`](#src-round9-layers-check-sidon-py)
- [`round9/lean/SpoiledLeafMass.lean`](#src-round9-lean-spoiledleafmass-lean)
- [`round9/ordinary/check_bilinear.py`](#src-round9-ordinary-check-bilinear-py)
- [`round9/ordinary/check_paired_tables.py`](#src-round9-ordinary-check-paired-tables-py)
- [`round9/pnp/check_pnp_pin.py`](#src-round9-pnp-check-pnp-pin-py)
- [`round9/records/check_census.py`](#src-round9-records-check-census-py)
- [`round9/records/check_demibit.py`](#src-round9-records-check-demibit-py)

<a id="src-round9-censuslean-census-lean"></a>

<details>
<summary>round9/censuslean/Census.lean</summary>

<!-- master-source round9/censuslean/Census.lean f0d879ba9a59d8f1a5436316cc92def827a35a85effb371cf655c9bec2c15573 -->
~~~~~~~lean
import Std

/-!
# Recovering a block of one-sided adaptive query transcripts

An oracle node records its actual answer and the continuation for each
reported answer. A positive answer must be certified. A negative answer may
be reported freely. A forced-negative query implements padding. The tree
abstracts witness checking, running time and the surrounding MCSP reduction.
-/

namespace BlockCensus

/-- A block may be empty and may revisit an address. -/
def total {α : Type} (block : List α) (score : α → Nat) : Nat :=
  (block.map score).sum

private theorem total_le {α : Type} (block : List α) (score cap : α → Nat)
    (bound : ∀ i ∈ block, score i ≤ cap i) :
    total block score ≤ total block cap := by
  induction block with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    have head := bound a (by simp)
    have tail := ih (fun i hi => bound i (by simp [hi]))
    exact Nat.add_le_add head tail

/-- If each claimed score is at most its true maximum, matching the total
    forces the claimed score to equal its maximum at every address. -/
theorem scores_exact {α : Type} (block : List α) (score cap : α → Nat)
    (bound : ∀ i ∈ block, score i ≤ cap i)
    (check : total block score = total block cap) :
    ∀ i ∈ block, score i = cap i := by
  induction block with
  | nil => simp
  | cons a rest ih =>
    have head := bound a (by simp)
    have restBound : ∀ i ∈ rest, score i ≤ cap i :=
      fun i hi => bound i (by simp [hi])
    have restSum := total_le rest score cap restBound
    change score a + total rest score = cap a + total rest cap at check
    have headEq : score a = cap a := by omega
    have restEq : total rest score = total rest cap := by omega
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact headEq
    · exact ih restBound restEq i h

def mark (b : Bool) : Nat := if b then 1 else 0

/-- A list of certified membership indicators with the full true count
    determines every positive and negative entry. -/
theorem positive_census {α : Type} (block : List α) (chosen actual : α → Bool)
    (valid : ∀ i ∈ block, chosen i = true → actual i = true)
    (check : total block (fun i => mark (chosen i)) =
      total block (fun i => mark (actual i))) :
    ∀ i ∈ block, chosen i = actual i := by
  have bound (i) (hi : i ∈ block) : mark (chosen i) ≤ mark (actual i) := by
    have h := valid i hi
    cases hc : chosen i <;> cases ha : actual i <;> simp_all [mark]
  have eqs := scores_exact block _ _ bound check
  intro i hi
  have h := eqs i hi
  cases hc : chosen i <;> cases ha : actual i <;> simp_all [mark]

inductive Transcript : Nat → Type where
  | stop : Transcript 0
  | bit {r : Nat} (answer : Bool) (tail : Transcript r) : Transcript (r + 1)

/-- The first query occupies the most significant position. -/
def score : {r : Nat} → Transcript r → Nat
  | 0, .stop => 0
  | r + 1, .bit b tail => (if b then 2 ^ r else 0) + score tail

theorem score_lt_pow {r : Nat} (t : Transcript r) : score t < 2 ^ r := by
  induction t with
  | stop => decide
  | bit b tail ih =>
    cases b <;> simp [score, Nat.pow_succ] <;> omega

inductive QueryTree : Nat → Type where
  | stop : QueryTree 0
  | ask {r : Nat} (positive : Bool) (next : Bool → QueryTree r) : QueryTree (r + 1)

def actual : {r : Nat} → QueryTree r → Transcript r
  | _, .stop => .stop
  | _, .ask positive next => .bit positive (actual (next positive))

def Feasible : {r : Nat} → QueryTree r → Transcript r → Prop
  | _, .stop, .stop => True
  | _, .ask positive next, .bit b tail =>
    (b = true → positive = true) ∧ Feasible (next b) tail

theorem actual_feasible {r : Nat} (tree : QueryTree r) :
    Feasible tree (actual tree) := by
  induction tree with
  | stop => trivial
  | ask positive next ih => exact ⟨fun h => h, ih positive⟩

/-- Every feasible departure from the actual transcript has a strictly
    smaller integer score, including when later queries depend on that departure. -/
theorem feasible_maximal {r : Nat} (tree : QueryTree r) :
    ∀ t, Feasible tree t → t = actual tree ∨ score t < score (actual tree) := by
  induction tree with
  | stop =>
    intro t _
    cases t
    exact Or.inl rfl
  | @ask r positive next ih =>
    have same (b : Bool) {u : Transcript r} (h : Feasible (next b) u) :
        Transcript.bit b u = .bit b (actual (next b)) ∨
        score (.bit b u) < score (.bit b (actual (next b))) := by
      rcases ih b u h with he | hl
      · exact Or.inl (congrArg (Transcript.bit b) he)
      · exact Or.inr (Nat.add_lt_add_left hl _)
    intro t valid
    cases t with
    | bit b tail =>
      obtain ⟨pos, rest⟩ := valid
      cases positive <;> cases b
      · exact same false rest
      · cases (pos rfl)
      · right
        have h := score_lt_pow tail
        simp [actual, score]
        omega
      · exact same true rest

/-- One verified total recovers every complete adaptive transcript on a block. -/
theorem checked_block_exact {α : Type} {r : Nat} (block : List α)
    (tree : α → QueryTree r) (claim : α → Transcript r)
    (valid : ∀ i ∈ block, Feasible (tree i) (claim i))
    (check : total block (fun i => score (claim i)) =
      total block (fun i => score (actual (tree i)))) :
    ∀ i ∈ block, claim i = actual (tree i) := by
  have bound (i) (hi : i ∈ block) : score (claim i) ≤ score (actual (tree i)) := by
    rcases feasible_maximal (tree i) (claim i) (valid i hi) with he | hl
    · exact Nat.le_of_eq (congrArg score he)
    · exact Nat.le_of_lt hl
  have eqs := scores_exact block _ _ bound check
  intro i hi
  rcases feasible_maximal (tree i) (claim i) (valid i hi) with he | hl
  · exact he
  · exact False.elim ((Nat.ne_of_lt hl) (eqs i hi))

#print axioms scores_exact
#print axioms positive_census
#print axioms actual_feasible
#print axioms feasible_maximal
#print axioms checked_block_exact

end BlockCensus
~~~~~~~

</details>

<a id="src-round9-extractor-check-residual-circuit-py"></a>

<details>
<summary>round9/extractor/check_residual_circuit.py</summary>

<!-- master-source round9/extractor/check_residual_circuit.py 7f6ac814bda7d4a429ea1604335f291d0cc69dda040c7a681ede748d752e325d -->
~~~~~~~python
"""Check projection and layout bounds on finite affine-input B2 circuit cones."""

from collections import defaultdict
from itertools import product
from random import Random

from check_width import Scopes, basis, signature


def rank(scopes):
    return len(basis(v for scope in scopes for v in scope))


def cut_widths(scopes):
    total = rank(scopes)
    return [rank(scopes[:i]) + rank(scopes[i:]) - total for i in range(len(scopes) + 1)]


def centroid_order(adj, nodes):
    if len(nodes) <= 1:
        return sorted(nodes)
    for center in sorted(nodes):
        pending = set(nodes) - {center}
        components = []
        while pending:
            seed = min(pending)
            pending.remove(seed)
            part = {seed}
            todo = [seed]
            while todo:
                new = adj[todo.pop()] & pending
                pending.difference_update(new)
                part.update(new)
                todo.extend(new)
            components.append(part)
        if all(2 * len(part) <= len(nodes) for part in components):
            return [v for part in components for v in centroid_order(adj, part)] + [center]
    raise AssertionError("tree has no centroid")


def trim(primaries, operations, output):
    if output is None:
        return [], [], None
    num_primaries = len(primaries)
    required = {output}
    for j in reversed(range(len(operations))):
        if num_primaries + j in required:
            required.update(operations[j][:2])
    ids = sorted(required)
    to_id = {old: new for new, old in enumerate(ids)}
    used = [primaries[i] for i in ids if i < num_primaries]
    gates = [(to_id[a], to_id[b], op) for j, (a, b, op) in enumerate(operations)
             if num_primaries + j in required]
    return used, gates, to_id[output]


def layout(t, gates):
    count = t + len(gates)
    tree = [set() for _ in range(count)]
    arc = [(v, t + j) for j, (a, b, _) in enumerate(gates) for v in (a, b)]
    chosen = {}
    for a, b in arc:
        if a not in chosen:
            chosen[a] = b
            tree[a].add(b)
            tree[b].add(a)
    assert len(chosen) == max(0, count - 1)
    ordered = centroid_order(tree, set(range(count)))
    for cut in range(count + 1):
        left = set(ordered[:cut])
        cross = sum((a in left) != (b in left) for a, b in chosen.items())
        assert cross <= 3 * count.bit_length()
    return ordered


def graph_check(n, history, primaries, gates, output, flip, want):
    t = len(primaries)
    form = [a for a, _ in primaries] + [1 << (n + j) for j in range(len(gates))]
    flip_wire = [u for _, u in primaries] + [0] * len(gates)
    scopes = [(v,) for v in form[:t]]
    checks = [(scope, 3) for scope in scopes]
    formal = [(1 << i,) for i in range(t)]
    for j, (a, b, op) in enumerate(gates):
        v = t + j
        scope = (form[a], form[b], form[v])
        ok = 0
        for z in range(8):
            index = ((z & 1) ^ flip_wire[a]) | ((((z >> 1) & 1) ^ flip_wire[b]) << 1)
            bit = z >> 2
            if bit == ((op >> index) & 1) and (v != output or (bit ^ flip) == want):
                ok |= 1 << z
        checks.append((scope, ok))
        formal.append((1 << a, 1 << b, 1 << v))
    if output is None:
        assert not checks
        return history + [((), int(flip == want))], [], []
    if output < t:
        checks[output] = (checks[output][0], 1 << (want ^ flip ^ flip_wire[output]))
    ordered = layout(t, gates)
    actual = [checks[i] for i in ordered]
    return history + actual, [f for f, _ in actual], [formal[i] for i in ordered]


def accepted(z, checks):
    return all(mask & (1 << signature(z, forms)) for forms, mask in checks)


def check_fixture(n, history, primaries, gates, output, flip, check_rectangles):
    primaries, gates, output = trim(primaries, gates, output)
    t, g = len(primaries), len(gates)
    past = [s for s, _ in history]
    named = [(v,) for v, _ in primaries]
    r, wp = rank(named), max(cut_widths(past))
    shared = rank(past) + r - rank(past + named)
    all_rects = good = 0
    for want in (0, 1):
        checks, actual, formal = graph_check(n, history, primaries, gates, output, flip, want)
        widths = cut_widths([s for s, _ in checks])
        assert max(widths) <= shared + max(wp, g + 1 - r + 3 * (t + g).bit_length())
        assert all(a <= b + t - r for a, b in zip(cut_widths(actual), cut_widths(formal)))
        if t + g:
            assert max(cut_widths(formal)) <= g - t + 1 + 3 * (t + g).bit_length()

        expected = []
        for x in range(1 << n):
            if not accepted(x, history):
                continue
            values = [((x & v).bit_count() & 1) ^ offset for v, offset in primaries]
            for a, b, op in gates:
                values.append((op >> (values[a] + 2 * values[b])) & 1)
            value = values[output] ^ flip if output is not None else flip
            if value == want:
                expected.append(x | sum(v << (n + j) for j, v in enumerate(values[t:])))
        actual_graph = [z for z in range(1 << (n + g)) if accepted(z, checks)]
        assert sorted(expected) == actual_graph
        assert len({z % (1 << n) for z in actual_graph}) == len(actual_graph)
        if not check_rectangles or not actual_graph:
            continue
        graph = Scopes(n + g, checks, actual_graph)
        for cut in range(graph.q + 1):
            _, left, right, state, _ = graph.cut(range(cut))
            groups = defaultdict(dict)
            for z in actual_graph:
                groups[state[z]][left[z], right[z]] = z % (1 << n)
            for pairs in groups.values():
                a0, b0 = next(iter(pairs))
                a_opts, b_opts = map(set, zip(*pairs))
                assert len(set(pairs.values())) == len(a_opts) * len(b_opts)
                for a, b in product(a_opts, b_opts):
                    assert pairs[a, b] == pairs[a, b0] ^ pairs[a0, b] ^ pairs[a0, b0]
                all_rects += 1
                good += min(len(a_opts), len(b_opts)) >= 2
    return all_rects, good, g


def main():
    rng = Random(56893)
    rectangles = nontrivial = max_g = 0
    for j in range(201):
        n = rng.randint(3, 5)
        t = rng.randint(1, 5)
        primaries = [(rng.randrange(1 << n), rng.randrange(2)) for _ in range(t)]
        gates = [(rng.randrange(t + i), rng.randrange(t + i), rng.randrange(16))
                 for i in range(rng.randrange(8))]
        history = []
        for _ in range(rng.randrange(4)):
            d = rng.randint(1, 3)
            forms = tuple(rng.randrange(1 << n) for _ in range(d))
            mask = rng.randrange(1 << (1 << d))
            history.append((forms, mask))
        output = None if j % 25 == 0 else (rng.randrange(t) if j % 25 == 1 else t + len(gates) - 1)
        a, b, h = check_fixture(n, history, primaries, gates, output, rng.randrange(2), j < 65)
        rectangles += a
        nontrivial += b
        max_g = max(h, max_g)
    assert nontrivial > 50 and max_g >= 5
    print(f"Both output fibers agree with exhaustive augmented assignments in 201 circuits "
          f"(up to {max_g} live gates).")
    print(f"Checked centroid and affine-gluing bounds, plus {rectangles} projected cut rectangles, "
          f"{nontrivial} with both sides nontrivial.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round9-extractor-check-width-py"></a>

<details>
<summary>round9/extractor/check_width.py</summary>

<!-- master-source round9/extractor/check_width.py 6f65531b78b16d33d8891b3198316c667e809fa55a6416155081f822129d7332 -->
~~~~~~~python
"""Exhaustively verify small affine-scope decompositions and the weighted leaf count."""

from collections import defaultdict
from functools import reduce
from itertools import product
from math import prod, sqrt
from operator import xor
from random import Random


def basis(vectors):
    pivots = {}
    for v in sorted(vectors):
        for i in sorted(pivots, reverse=True):
            if v & (1 << i):
                v ^= pivots[i]
        if v:
            pivots[v.bit_length() - 1] = v
    return tuple(pivots[i] for i in sorted(pivots))


def span(gens):
    s = {0}
    for v in gens:
        s.update(x ^ v for x in tuple(s))
    return s


def signature(x, forms):
    return sum(((x & h).bit_count() & 1) << j for j, h in enumerate(forms))


def rectangle(xs, projections):
    """Check the actual points, including affine gluing of every Cartesian tuple."""
    look = {tuple(p[x] for p in projections): x for x in xs}
    assert len(look) == len(xs)
    anchor = next(iter(look))
    options = [set(t[j] for t in look) for j in range(len(anchor))]
    assert len(xs) == prod(map(len, options))
    ref = look[anchor]
    directions = [
        {v: ref ^ look[anchor[:j] + (v,) + anchor[j + 1:]] for v in vals}
        for j, vals in enumerate(options)
    ]
    for t, x in look.items():
        assert ref ^ reduce(xor, (directions[i][v] for i, v in enumerate(t)), 0) == x
    return tuple(map(len, options))


class Scopes:
    def __init__(self, n, checks, variety=None):
        self.n = n
        self.checks = list(checks)
        used = basis(h for forms, _ in checks for h in forms)
        for j in range(n):
            enlarged = basis(used + (1 << j,))
            if len(enlarged) != len(used):
                self.checks.append(((1 << j,), 3))
                used = enlarged
        self.q = len(self.checks)
        self.d = max(len(forms) for forms, _ in self.checks)
        self.all = frozenset(range(self.q))
        if variety is None:
            self.V = [x for x in range(1 << n) if all(allowed & (1 << signature(x, forms))
                      for forms, allowed in self.checks)]
        else:
            self.V = variety
            assert all(allowed & (1 << signature(x, forms)) for x in self.V for forms, allowed in self.checks)
        self.cache = {}
        self.proj_cache = {}

    def projections(self, forms):
        if forms not in self.proj_cache:
            self.proj_cache[forms] = {x: signature(x, forms) for x in self.V}
        return self.proj_cache[forms]

    def cut(self, part):
        part = frozenset(part)
        if part not in self.cache:
            u = basis(h for j in part for h in self.checks[j][0])
            v = basis(h for j in self.all - part for h in self.checks[j][0])
            # Enumerate only the smaller side of the intersection for the product fixture.
            small, large = sorted((u, v), key=len)
            lspan = set(span(large)) if len(large) <= 12 else None
            in_large = lambda x: x in lspan if lspan is not None else len(basis(large + (x,))) == len(large)
            sep = basis(x for x in span(small) if in_large(x))
            pu, pv, ps = (self.projections(f) for f in (u, v, sep))
            grouped = defaultdict(list)
            for x in self.V:
                grouped[ps[x]].append(x)
            counts = {s: rectangle(xs, (pu, pv)) for s, xs in grouped.items()}
            self.cache[part] = (len(sep), pu, pv, ps, counts)
        return self.cache[part]

    def path(self, M):
        cuts = [self.cut(range(i)) for i in range(self.q + 1)]
        size = len(self.V)
        w = max(c[0] for c in cuts)
        if size <= 1:
            return w, 0
        B = max(1, sqrt(size / (1 << w)))
        B = min(B, size - 0.5)
        stop = defaultdict(list)
        seen = set()
        for i, (forms, _) in enumerate(self.checks):
            _, left, _, prev, ac = cuts[i]
            _, _, right, new, bc = cuts[i + 1]
            local = self.projections(forms)
            transitions = defaultdict(list)
            for x in self.V:
                transitions[prev[x], local[x]].append(x)
            assert len(transitions) <= 1 << (w + self.d)
            for (s, term), xs in transitions.items():
                t = new[xs[0]]
                assert all(new[x] == t for x in xs)
                assert rectangle(xs, (left, right)) == (ac[s][0], bc[t][1])
                assert ac[s][1] >= bc[t][1]
                if ac[s][1] > B >= bc[t][1]:
                    assert seen.isdisjoint(xs)
                    seen.update(xs)
                    stop[i, s, term] = (len(xs), ac[s][0], bc[t][1])
        assert seen == set(self.V)
        bad = sum(num for num, a, b in stop.values() if min(a, b) < M)
        assert bad <= self.q * (1 << (w + self.d)) * M * B + size * self.q * (1 << self.d) * M / B + 1e-9
        if all(min(c) < M for _, _, _, _, counts in cuts for c in counts.values()):
            assert size <= self.q * (1 << (w + self.d)) * (M - 1) ** 2
        return w, size - bad

    def tree(self, M):
        # Store only internal nodes, including the degree-two root.
        tree = {}

        def build(items):
            if len(items) == 1:
                return items
            j = len(items) // 2
            tree[items] = (build(items[:j]), build(items[j:]))
            return items

        root = build(tuple(range(self.q)))
        cuts = {p: self.cut(p) for kids in tree.values() for p in kids}
        w = max((c[0] for c in cuts.values()), default=0)
        cuts[root] = self.cut(root)
        size = len(self.V)
        if not size or self.q < 2:
            return w, 0
        D = (self.q - 2) * 2 ** (2 * w) * (M - 1) ** 3 + self.q * 2 ** self.d * (M - 1)
        no_good = sum(all(min(c[4][c[3][x]]) < M for c in cuts.values()) for x in self.V)
        assert no_good <= D
        # At tiny sample sizes the theorem's sufficient threshold can be vacuous.
        # Check the actual stopping cells whenever the leaf-size guard is met.
        B = sqrt(M * size)
        if not 2 ** self.d <= B < size:
            return w, 0
        groups = defaultdict(list)
        reached = defaultdict(set)
        for x in self.V:
            p = root
            while p in tree:
                left, right = tree[p]
                reached[p].add(x)
                large = [kid for kid in (left, right) if cuts[kid][4][cuts[kid][3][x]][0] > B]
                if large:
                    p = large[0]
                else:
                    groups[p, cuts[left][3][x], cuts[right][3][x]].append(x)
                    break
            else:
                raise AssertionError("reached a terminal atom above its cardinality")
        for p, active in reached.items():
            ext = cuts[p][2]
            ext_seen = {ext[x] for x in active}
            assert active == {x for x in self.V if ext[x] in ext_seen}
        bad = 0
        for (p, sl, sr), xs in groups.items():
            left, right = tree[p]
            a, b, out = rectangle(xs, (cuts[left][1], cuts[right][1], cuts[p][2]))
            assert a == cuts[left][4][sl][0] and b == cuts[right][4][sr][0]
            if not ((a >= M and b * out >= M) or (b >= M and a * out >= M)):
                bad += len(xs)
        assert sum(map(len, groups.values())) == size
        assert bad <= size * self.q * (1 << (2 * w)) * M ** 2 / B + self.q * (1 << (2 * w)) * B * M
        return w, size - bad


def tests(rng, n):
    out = []
    for _ in range(rng.randint(1, n + 2)):
        d = rng.randrange(1, 4)
        while True:
            forms = tuple(rng.sample(range(1, 1 << n), d))
            if len(basis(forms)) == d:
                break
        if d == 1:
            mask = rng.choice((1, 2))
        elif d == 2:
            singleton = 1 << rng.randrange(4)
            mask = rng.choice((singleton, 15 ^ singleton))
        else:
            g = rng.randrange(8)
            mask = sum(1 << x for x in range(8) if (((x ^ g) & 3) == 3) == bool((x ^ g) & 4))
        out.append((forms, mask))
    return out


def cap_blocks(D):
    checks = []
    graph = []
    for v in range(8):
        a, b, c = (v >> j & 1 for j in range(3))
        graph.append(v | ((a * b) << 3) | ((a * c) << 4) | ((b * c) << 5) | ((a * b * c) << 6))
    assert len(basis([1 | (v << 1) for v in graph])) == 8
    for i in range(D):
        for a, b, c in ((0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 2, 6)):
            forms = tuple(1 << (j + 7 * i) for j in (a, b, c))
            checks.append((forms, sum(1 << x for x in range(8) if ((x & 3) == 3) == bool(x & 4))))
    points = [sum(v << (7 * j) for j, v in enumerate(t)) for t in product(graph, repeat=D)]
    return Scopes(7 * D, checks, points)


def check_leaf_count():
    pairs = [(102, 102), (60, 162), (162, 60), (50, 193), (152, 91), (91, 132),
             (132, 91), (91, 122), (81, 132), (111, 101), (101, 111)]
    maxima = []
    for potential in range(2201):
        def child(d):
            return maxima[potential - d] if d <= potential else 1
        cur = max(child(a) + child(b) for a, b in pairs)
        assert cur ** 102 <= 3 ** 102 * 2 ** potential
        maxima.append(cur)
    return maxima[-1]


if __name__ == "__main__":
    rng = Random(60343)
    count = cells = 0
    for n in range(3, 8):
        for _ in range(60):
            g = Scopes(n, tests(rng, n))
            for M in (2, 3, 4):
                g.path(M)
                g.tree(M)
                count += 1
            cells += int(bool(g.V))
    print(f"Checked {count} separator thresholds on 300 systems, including {cells} nonempty systems.")
    for D in (1, 2, 3):
        g = cap_blocks(D)
        print(f"{D} cap blocks, {len(g.V)} solutions, (width, points in large components) "
              f"path {g.path(2)}, tree {g.tree(2)}.")
    print(f"Checked 2,201 exact potential recurrences; maximum at 2200 is {check_leaf_count()}.")
~~~~~~~

</details>

<a id="src-round9-layers-check-layers-py"></a>

<details>
<summary>round9/layers/check_layers.py</summary>

<!-- master-source round9/layers/check_layers.py 9a32e415952ab1ce3765a8f946963fe2b9aaf50f1374d0a62dc123f9c5b85fbf -->
~~~~~~~python
"""Finite checks for the section packing, affine compression and joint ROM proof."""

from itertools import product
from math import prod
from random import Random


def width(cardinality):
    return (cardinality - 1).bit_length()


def mixed_code(radices, digits):
    code = 0
    for radix, digit in zip(reversed(radices), reversed(digits), strict=True):
        assert 0 <= digit < radix
        code = radix * code + digit
    return code


def decode_digit(code, radices, which):
    return code // prod(radices[:which]) % radices[which]


def memory_layout(radices, digits, group_size, word_bits, directory_stride):
    groups = [radices[i:i + group_size] for i in range(0, len(radices), group_size)]
    widths = [width(prod(group)) for group in groups]
    max_width = max(widths)
    offsets, stream, pos = [], 0, 0
    for g, group in enumerate(groups):
        offsets.append(pos)
        digits_at_g = digits[g * group_size:(g + 1) * group_size]
        stream |= mixed_code(group, digits_at_g) << pos
        pos += widths[g]
    directory = offsets[::directory_stride]
    rows = [
        (stream >> start) & ((1 << (word_bits + max_width)) - 1)
        for start in range(0, pos, word_bits)
    ]
    recovered, crosses = [], 0
    for i in range(len(radices)):
        group, local = divmod(i, group_size)
        block, within = divmod(group, directory_stride)
        start = directory[block]
        for k in range(within):
            start += width(prod(groups[block * directory_stride + k]))
        assert start == offsets[group]
        bits = widths[group]
        if bits:
            row, shift = divmod(start, word_bits)
            packet = (rows[row] >> shift) & ((1 << bits) - 1)
            crosses += shift + bits > word_bits
        else:
            packet = 0
        recovered.append(decode_digit(packet, groups[group], local))
    assert recovered == list(digits)
    assert pos >= width(prod(radices)) and pos < width(prod(radices)) + len(groups)
    return crosses


class Circuit:
    """Binary gates with ordered operands; store the two constants as public wires."""

    def __init__(self, inputs):
        self.inputs = inputs
        self.zero, self.one = inputs, inputs + 1
        self.gates = []

    def gate(self, op, left, right):
        self.gates.append((op, left, right))
        return self.inputs + 1 + len(self.gates)

    def disjoin(self, wires):
        if not wires:
            return self.zero
        wire = wires[0]
        for term in wires[1:]:
            wire = self.gate(0b1110, wire, term)
        return wire

    def minterms(self, first, count):
        terms = [self.one]
        for bit in range(first, first + count):
            complement = self.gate(0b0011, bit, bit)
            low = [self.gate(0b1000, term, complement) for term in terms]
            high = [self.gate(0b1000, term, bit) for term in terms]
            terms = low + high
        return terms

    def evaluate(self, address, outputs):
        values = [(address >> i) & 1 for i in range(self.inputs)] + [0, 1]
        for op, left, right in self.gates:
            values.append((op >> (2 * values[left] + values[right])) & 1)
        return sum(values[wire] << i for i, wire in enumerate(outputs))


def build_rom(words, outputs, low_bits, group_bits):
    p = (len(words) - 1).bit_length()
    assert len(words) == 1 << p and 0 <= low_bits <= p
    circuit = Circuit(p)
    lows = circuit.minterms(0, low_bits)
    highs = circuit.minterms(low_bits, p - low_bits)
    pools = []
    for start in range(0, len(lows), group_bits):
        group = lows[start:start + group_bits]
        subsets = [circuit.zero]
        for term in group:
            old = len(subsets)
            subsets.append(term)
            for mask in range(1, old):
                subsets.append(circuit.gate(0b1110, subsets[mask], term))
        pools.append((start, len(group), subsets))
    out_wires = []
    for bit in range(outputs):
        high_wires = []
        for h, high in enumerate(highs):
            base = h << low_bits
            parts = []
            for start, size, subsets in pools:
                mask = sum(((words[base + start + j] >> bit) & 1) << j for j in range(size))
                if mask:
                    parts.append(subsets[mask])
            if parts:
                high_wires.append(circuit.gate(0b1000, high, circuit.disjoin(parts)))
        out_wires.append(circuit.disjoin(high_wires))
    count_bound = (p + 2 * (len(lows) + len(highs))
                   + len(pools) * (1 << group_bits)
                   + outputs * len(highs) * (len(pools) + 1))
    assert len(circuit.gates) <= count_bound
    assert [circuit.evaluate(i, out_wires) for i in range(len(words))] == words
    return len(circuit.gates)


def linear_image(columns, offset):
    """Find independent listed columns by testing membership in the current span."""
    chosen, span = [], {0}
    for column in columns:
        if column not in span:
            chosen.append(column)
            span |= {a ^ column for a in span}
    encoded = {offset ^ a for a in span}
    multiplicities = {}
    for mask in range(1 << len(columns)):
        value = offset
        for i, column in enumerate(columns):
            if mask & (1 << i):
                value ^= column
        multiplicities[value] = multiplicities.get(value, 0) + 1
    assert set(multiplicities) == encoded
    assert len(encoded) == 1 << len(chosen)
    assert set(multiplicities.values()) == {1 << (len(columns) - len(chosen))}
    return len(chosen), encoded


def run():
    rng = Random(107)
    packing, crossings = 0, 0
    for radices in product(range(1, 4), repeat=4):
        for digits in product(*(range(radix) for radix in radices)):
            for group_size, word_bits, stride in ((1, 3, 2), (2, 2, 1), (3, 3, 2), (4, 2, 2)):
                crossings += memory_layout(radices, digits, group_size, word_bits, stride)
                packing += 1
    for _ in range(120):
        radices = [rng.randrange(1, 19) for _ in range(rng.randrange(5, 91))]
        digits = [rng.randrange(radix) for radix in radices]
        crossings += memory_layout(radices, digits, rng.randrange(2, 9), rng.randrange(3, 13), 4)
        packing += 1
    assert crossings > 0

    roms, addresses, largest_circuit = 0, 0, 0
    for words in product(range(4), repeat=4):
        for j, b in ((0, 1), (1, 2), (2, 3)):
            gates = build_rom(list(words), 2, j, b)
            roms += 1
            addresses += len(words)
            largest_circuit = max(largest_circuit, gates)
    for p in range(3, 8):
        for m in (1, 5, 9, 17):
            for j, b in ((1, 2), (p - 2, 3), (p, 5)):
                words = [rng.getrandbits(m) for _ in range(1 << p)]
                gates = build_rom(words, m, j, b)
                roms += 1
                addresses += len(words)
                largest_circuit = max(largest_circuit, gates)

    affine = 0
    for columns in product(range(8), repeat=3):
        for offset in range(8):
            linear_image(columns, offset)
            affine += 1
    ranks, alphabets = zip(*(linear_image(c, b) for c, b in
                              [((0, 0, 0), 3), ((5, 5), 1), ((1, 2, 3), 2), ((1, 2, 4), 7)]))
    assert ranks == (0, 1, 2, 3)
    assert len(set(product(*alphabets))) == 1 << sum(ranks)
    print(f"{packing} packing configurations, {crossings} decoded positions spanning a word boundary")
    print(f"{roms} synthesized ROMs, {addresses} full word comparisons, largest {largest_circuit} gates")
    print(f"{affine} affine maps with exact fiber counts, {1 << sum(ranks)} distinct four-layer tables")


if __name__ == "__main__":
    run()
~~~~~~~

</details>

<a id="src-round9-layers-check-sidon-py"></a>

<details>
<summary>round9/layers/check_sidon.py</summary>

<!-- master-source round9/layers/check_sidon.py 073960f325d65bd08c944d92c35915ea41ecc0770b1bd4755bbbdf06fe445087 -->
~~~~~~~python
"""Check the mixed incidence probability bound on small rank-two graph varieties."""

from itertools import combinations


def graph(m):
    pairs = list(combinations(range(m), 2))
    points = []
    for x in range(1 << m):
        y = sum((((x >> i) & 1) * ((x >> j) & 1)) << k
                for k, (i, j) in enumerate(pairs))
        points.append(x | (y << m))
    return points, 1 << (m + len(pairs))


def check(m, sizes):
    points, ambient = graph(m)
    diffs = [0] * ambient
    for s in points:
        for t in points:
            diffs[s ^ t] += 1
    assert diffs[0] == len(points) and max(diffs[1:]) == 2
    for k in sizes:
        count, max_hits = 0, 0
        for tail in combinations(range(1, ambient), k - 1):
            # Translating both sources by the same word preserves all XORs.
            # It therefore suffices to choose the first support containing zero.
            multiplicity = [0] * ambient
            for a in (0,) + tail:
                for s in points:
                    multiplicity[a ^ s] += 1
            # For fixed A the K largest multiplicities give the worst second support.
            hits = sum(sorted(multiplicity, reverse=True)[:k])
            assert hits * hits <= hits * k + 2 * k**3
            count += 1
            max_hits = max(max_hits, hits)
        print(f"{ambient} addresses, {len(points)} graph points, K={k}: "
              f"{count} anchored supports, maximum {max_hits}/{k*k}")


if __name__ == "__main__":
    check(2, (2, 4, 8))
    check(3, (2, 4))
~~~~~~~

</details>

<a id="src-round9-lean-spoiledleafmass-lean"></a>

<details>
<summary>round9/lean/SpoiledLeafMass.lean</summary>

<!-- master-source round9/lean/SpoiledLeafMass.lean 4ca9ce3e1cbaa22e67e5de5b07e94b44934eb14c43abed43ebf4d0d215b4b227 -->
~~~~~~~lean
import Init.Data.List.Perm
import Init.Data.List.FinRange

/-! A Hamming-mass inequality for balanced leaves on which a predictor is constant. -/

namespace SpoiledLeafMass

structure Cell (α : Type u) where
  rows : List α
  selected : Bool

def selectedMass (cells : List (Cell α)) : Nat :=
  (cells.map (fun c => if c.selected then c.rows.length else 0)).sum

def hamming (rows : List α) (f h : α → Bool) : Nat :=
  rows.countP (fun x => f x != h x)

/-- Each target color occupies the required fraction and the predictor is constant. -/
def Evidence (a b : Nat) (f h : α → Bool) (c : Cell α) : Prop :=
  c.selected = true →
    (∀ color : Bool, a * c.rows.length ≤ b * c.rows.countP (fun x => h x == color)) ∧
    ∃ v : Bool, ∀ x ∈ c.rows, f x = v

private theorem cell_bound (a b : Nat) (f h : α → Bool) (c : Cell α)
    (ev : Evidence a b f h c) :
    a * (if c.selected then c.rows.length else 0) ≤ b * hamming c.rows f h := by
  cases hc : c.selected with
  | false => simp
  | true =>
    obtain ⟨balanced, v, constantOn⟩ := ev hc
    have count : c.rows.countP (fun x => h x == !v) = hamming c.rows f h := by
      apply List.countP_congr
      intro x hx
      rw [constantOn x hx]
      cases v <;> cases h x <;> decide
    simpa only [hc, ite_true, count] using balanced (!v)

private theorem aggregate (a b : Nat) (f h : α → Bool) (cells : List (Cell α))
    (ev : ∀ c ∈ cells, Evidence a b f h c) :
    a * selectedMass cells ≤ b * hamming (cells.map Cell.rows).flatten f h := by
  induction cells with
  | nil => simp [selectedMass, hamming]
  | cons c cs ih =>
    have head := cell_bound a b f h c (ev c (List.mem_cons_self ..))
    have tail := ih (fun d hd => ev d (List.mem_cons_of_mem c hd))
    simpa only [selectedMass, hamming, List.map_cons, List.sum_cons, List.flatten_cons,
      List.countP_append, Nat.mul_add] using Nat.add_le_add head tail

/-- A permutation cover counts each occurrence in the reference rows exactly once. -/
theorem partition_mass_le_hamming (a b : Nat) (rows : List α) (f h : α → Bool)
    (cells : List (Cell α)) (cover : (cells.map Cell.rows).flatten.Perm rows)
    (ev : ∀ c ∈ cells, Evidence a b f h c) :
    a * selectedMass cells ≤ b * hamming rows f h := by
  have eq := cover.countP_eq (fun x => f x != h x)
  simpa only [hamming, eq] using aggregate a b f h cells ev

inductive SplitTree (α : Type u) where
  | leaf (selected : Bool)
  | split (query : α → Bool) (yes no : SplitTree α)

def cellsOf : SplitTree α → List α → List (Cell α)
  | .leaf selected, rows => [⟨rows, selected⟩]
  | .split query yes no, rows =>
    cellsOf yes (rows.filter query) ++ cellsOf no (rows.filter (fun x => !query x))

/-- Splitting on actual Boolean queries constructs the disjoint cover. -/
theorem split_tree_covers (tree : SplitTree α) (rows : List α) :
    ((cellsOf tree rows).map Cell.rows).flatten.Perm rows := by
  induction tree generalizing rows with
  | leaf selected => simp [cellsOf]
  | split query yes no hy hn =>
    simp only [cellsOf, List.map_append, List.flatten_append]
    exact ((hy _).append (hn _)).trans (List.filter_append_perm query rows)

/-- All 2^n addresses are present, identified with the integers from 0 through 2^n−1. -/
theorem finite_truth_table_spoiled_mass (n : Nat) (tree : SplitTree (Fin (2 ^ n)))
    (f h : Fin (2 ^ n) → Bool)
    (ev : ∀ c ∈ cellsOf tree (List.finRange (2 ^ n)), Evidence 3 10 f h c) :
    3 * selectedMass (cellsOf tree (List.finRange (2 ^ n))) ≤
      10 * hamming (List.finRange (2 ^ n)) f h :=
  partition_mass_le_hamming 3 10 _ f h _ (split_tree_covers tree _) ev

/-- One selected ten-row cell on four bits attains the factor 10/3 exactly. -/
theorem sharpness_example :
    let rows := List.finRange 16
    let chosen := fun x : Fin 16 => decide (x.val < 10)
    let h := fun x : Fin 16 => decide (x.val < 3)
    let tree := SplitTree.split chosen (.leaf true) (.leaf false)
    selectedMass (cellsOf tree rows) = 10 ∧ hamming rows (fun _ => false) h = 3 ∧
      (rows.filter chosen).countP h = 3 ∧
      (rows.filter chosen).countP (fun x => !(h x)) = 7 := by decide

#print axioms partition_mass_le_hamming
#print axioms split_tree_covers
#print axioms finite_truth_table_spoiled_mass
#print axioms sharpness_example

end SpoiledLeafMass
~~~~~~~

</details>

<a id="src-round9-ordinary-check-bilinear-py"></a>

<details>
<summary>round9/ordinary/check_bilinear.py</summary>

<!-- master-source round9/ordinary/check_bilinear.py 66cc9bd5c813c7fd5725d1fa67dcb153e947209806689d17aa32f1ff2d31cfd0 -->
~~~~~~~python
"""Compare the graph formula with the earlier unrestricted one-excess circuit search."""

import importlib.util
from collections import Counter
from itertools import permutations
from pathlib import Path


def load_circuit_search():
    root = Path(__file__).resolve().parents[2]
    source = root / "round5" / "excess" / "check_one_excess.py"
    spec = importlib.util.spec_from_file_location("one_excess", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.minimum_through_one_excess


def edge_rows(rows, cols, mask):
    return tuple(tuple((mask >> (u * cols + v)) & 1 for v in range(cols))
                 for u in range(rows))


def connected(matrix):
    rows, cols = len(matrix), len(matrix[0])
    seen = {0}
    todo = [0]
    while todo:
        i = todo.pop()
        neigh = ([rows + v for v in range(cols) if matrix[i][v]]
                 if i < rows else [u for u in range(rows) if matrix[u][i - rows]])
        for j in neigh:
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return len(seen) == rows + cols


def canonical(matrix):
    """Use independent row/column permutations. Sorting rows minimizes their order."""
    return min(tuple(sorted(tuple(row[v] for v in perm) for row in matrix))
               for perm in permutations(range(len(matrix[0]))))


def predicted(matrix):
    p = len(matrix) + len(matrix[0])
    unique_rows = tuple(dict.fromkeys(matrix))
    unique_cols = tuple(dict.fromkeys(zip(*unique_rows)))
    reduced = tuple(zip(*unique_cols))
    degrees = sorted([sum(row) for row in reduced] + [sum(col) for col in unique_cols])
    if degrees == [1, 1]:
        return p - 1
    if degrees in ([1, 1, 2, 2], [1, 1, 2, 2, 2]):
        return p
    return None


def bilinear_table(matrix):
    rows, cols = len(matrix), len(matrix[0])
    edges = [(u, rows + v) for u in range(rows) for v in range(cols) if matrix[u][v]]
    value = 0
    for assignment in range(1 << (rows + cols)):
        out = sum(((assignment >> u) & 1) * ((assignment >> v) & 1)
                  for u, v in edges) & 1
        value |= out << assignment
    return value


def main():
    minimum = load_circuit_search()
    representatives = set()
    counts = Counter()
    for rows in range(1, 4):
        for cols in range(1, 4):
            p = rows + cols
            for mask in range(1, 1 << (rows * cols)):
                matrix = edge_rows(rows, cols, mask)
                if not connected(matrix):
                    continue
                form = canonical(matrix)
                expected = predicted(form)
                counts["p-1" if expected == p-1 else "p" if expected == p else "above"] += 1
                if form in representatives:
                    continue
                representatives.add(form)
                actual = minimum(p, bilinear_table(form))
                assert actual == expected, (form, expected, actual)
    print(f"{sum(counts.values())} connected labeled matrices, {len(representatives)} classes "
          "under separate row and column permutations.")
    print(f"All agreed with unrestricted truth-table minimization through p gates "
          f"({counts['p-1']} at p-1, {counts['p']} at p, {counts['above']} exceeding p).")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round9-ordinary-check-paired-tables-py"></a>

<details>
<summary>round9/ordinary/check_paired_tables.py</summary>

<!-- master-source round9/ordinary/check_paired_tables.py e37a0f858c4ae7c71c6130569fcf32ba8f206352b1b3855bfbdbf927788e0933 -->
~~~~~~~python
"""Exercise the rooted edge-parity coupling of two ordinary tagged truth tables."""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
from random import Random


@dataclass(frozen=True)
class Incidence:
    rows: int
    cols: int
    edges: tuple[tuple[int, int], ...]

    def transpose(self):
        return Incidence(self.cols, self.rows, tuple((v, u) for u, v in self.edges))

    def anchor(self):
        return Incidence(self.rows + 1, self.cols,
                         tuple((self.rows, v) for v in range(self.cols)) + self.edges)

    def cover(self):
        """Exact branching on one uncovered element, in the incidence orientation."""
        supports = tuple(sum(1 << u for u, v in self.edges if v == col)
                         for col in range(self.cols))
        choices = [tuple(sorted({s for s in supports if s & (1 << u)},
                                key=int.bit_count, reverse=True))
                   for u in range(self.rows)]
        assert all(choices)

        @lru_cache(None)
        def minimum(remaining):
            if not remaining:
                return 0
            pivot = min((u for u in range(self.rows) if remaining & (1 << u)),
                        key=lambda u: len(choices[u]))
            return 1 + min(minimum(remaining & ~set_rows) for set_rows in choices[pivot])

        return minimum((1 << self.rows) - 1)


def union(parts):
    rows = cols = 0
    edges = []
    for part in parts:
        edges.extend((u + rows, v + cols) for u, v in part.edges)
        rows += part.rows
        cols += part.cols
    return Incidence(rows, cols, tuple(edges))


def padded_pair(a, a_cut, b, b_cut):
    first = union([a] * (2 * b_cut)).anchor()
    second = union([b] * (2 * a_cut)).anchor()
    core = union([first, second.transpose()])
    minimum_side = len(core.edges) + core.rows + core.cols + 2
    side = 1 << (minimum_side - 1).bit_length()
    rows, cols = side - core.rows, side - core.cols
    star = Incidence(rows, cols, tuple((0, j) for j in range(cols)) +
                     tuple((i, 0) for i in range(1, rows)))
    square = union([core, star])
    assert square.rows == square.cols == side
    assert side <= len(square.edges) < 3 * side
    return square


def print_tagged(graph, raw, masks):
    """Return both complete word lists, with their common binary header."""
    count = 1 << (max(graph.rows, len(graph.edges)) - 1).bit_length()
    assert len(raw) == graph.rows and len(masks) == graph.cols
    inc = [raw[u] ^ masks[v] for u, v in graph.edges]
    return (tuple(raw) + (0,) * (count - len(raw)),
            tuple(inc) + (0,) * (count - len(inc)))


def check_coupling(square, words):
    n = square.rows
    assert n == square.cols and n.bit_count() == 1 and len(words) == 2 * n + 1
    first_raw, first_masks = words[:n] + (words[-1],), words[n:2*n]
    second_raw = tuple(v ^ words[-1] for v in first_masks) + (words[-1],)
    second_masks = tuple(u ^ words[-1] for u in first_raw[:-1])
    new_keys = second_raw[:-1] + second_masks + (second_raw[-1],)
    inverses = (tuple(u ^ second_raw[-1] for u in second_masks)
                + tuple(v ^ second_raw[-1] for v in second_raw[:-1])
                + (second_raw[-1],))
    assert words == inverses
    first = print_tagged(square.anchor(), first_raw, first_masks)
    second = print_tagged(square.transpose().anchor(), second_raw, second_masks)
    count = len(first[0])
    high_bits = (count // n).bit_length() - 1
    assert high_bits in (1, 2)
    for tag in range(2):
        for j in range(count):
            high = j // n
            # XNOR for one high bit, NOR then XOR for two high bits.
            new_tag = (not (tag ^ high)) if high_bits == 1 else (
                tag ^ (not ((high >> 1) | (high & 1))))
            assert new_tag == (tag ^ (j < n))
            assert second[tag][j] == first[new_tag][j]
    return new_keys, 2 * count


def matching_padding(square):
    n = square.rows
    surplus = len(square.edges) - n
    assert surplus > 0
    limit = max(n, surplus + 2)
    bigger = 1 << (limit - 1).bit_length()
    added = bigger - n
    matching = Incidence(added, added, tuple((i, i) for i in range(added)))
    padded = union([square, matching])
    assert bigger < len(padded.edges) <= 2 * bigger - 2
    valid_headers = (bigger + 1) + (bigger + len(padded.edges))
    assert valid_headers < 4*bigger
    return padded


def check_signed_permutation(square, words):
    n = square.rows
    assert n == square.cols and n.bit_count() == 1 and n <= len(square.edges) <= 2*n

    def ordered(side):
        stars = tuple((n, j) for j in range(n))
        return Incidence(n+1, n, side.edges[:n] + stars + side.edges[n:])

    u, v, anchor = words[:n], words[n:2*n], words[-1]
    first = print_tagged(ordered(square), u + (anchor,), v)
    second = print_tagged(ordered(square.transpose()),
                          tuple(k ^ anchor for k in v) + (anchor,),
                          tuple(k ^ anchor for k in u))
    count = len(first[0])
    for b in range(2):
        for j in range(count):
            transformed_b = int(not (j & n))
            transformed_j = (j & ~n) | ((1-b) * n)
            assert first[transformed_b][transformed_j] == second[b][j]
    return 2 * count


def spanning(rows, cols):
    for mask in range(1, 1 << (rows * cols)):
        edges = tuple((i, j) for i in range(rows) for j in range(cols)
                      if mask & (1 << (cols * i + j)))
        if len({i for i, j in edges}) == rows and len({j for i, j in edges}) == cols:
            yield Incidence(rows, cols, edges)


def check_tightness():
    graph = Incidence(2, 2, ((0, 0), (0, 1), (1, 0)))
    first = print_tagged(graph.anchor(), (0, 0, 0), (1, 0))
    second = print_tagged(graph.transpose().anchor(), (1, 0, 0), (0, 0))
    first_word = sum(bit << i for i, bit in enumerate(first[0] + first[1]))
    second_word = sum(bit << i for i, bit in enumerate(second[0] + second[1]))
    assert (first_word, second_word) == (0x1500, 0x1401)
    for row in range(16):
        j0, j1, j2, b = [(row >> i) & 1 for i in range(4)]
        assert (first_word >> row) & 1 == (b and not j0 and not (j1 and j2))
        assert (second_word >> row) & 1 == (not j0 and ((1-b) + j1 + j2) == 1)

    # Enumerate normalized B2 straight-line programs with up to three gates.
    # Both inputs and each gate may feed arbitrarily many later gates.
    mask = 255
    initial = frozenset((0, 0xaa, 0xcc, 0xf0))
    states = {initial}
    attainable = set(initial)
    for _ in range(3):
        following = set()
        for state in states:
            for a, b in combinations(state, 2):
                for val in (a & b, a & (mask ^ b), (mask ^ a) & b, a | b, a ^ b):
                    normalized = val ^ mask if val & 1 else val
                    if normalized not in state:
                        following.add(state | {normalized})
                        attainable.add(normalized)
        states = following
    exact_one = sum(1 << r for r in range(8) if r.bit_count() == 1)
    assert exact_one not in attainable
    for row in range(8):
        x, y, z = [(row >> i) & 1 for i in range(3)]
        assert ((exact_one >> row) & 1) == ((x ^ y ^ z) and not (x and y))
    return len(attainable)


def forest_of(graph):
    parents = list(range(graph.rows + graph.cols))

    def root(v):
        while v != parents[v]:
            v = parents[v]
        return v

    edges = []
    for u, v in graph.edges:
        a, b = root(u), root(graph.rows + v)
        if a != b:
            parents[a] = b
            edges.append((u, v))
    return Incidence(graph.rows, graph.cols, tuple(edges))


def main():
    small = list(spanning(2, 2))
    examples = small + [next(spanning(2, 3)), next(spanning(3, 2))]
    pairs = 0
    rng = Random(14563)
    for i, first in enumerate(examples):
        for j, second in enumerate(examples):
            a_cut, b_cut = 1 + (i & 1), 1 + (j & 1)
            square = padded_pair(first, a_cut, second, b_cut)
            assert square.anchor().cover() == 2 * b_cut * first.cover() + 2
            assert square.transpose().anchor().cover() == 2 * a_cut * second.cover() + 2
            check_coupling(square, tuple(rng.getrandbits(8) for _ in range(2*square.rows + 1)))
            padded = matching_padding(square)
            extra = padded.rows - square.rows
            assert padded.anchor().cover() == square.anchor().cover() + extra
            assert padded.transpose().anchor().cover() == square.transpose().anchor().cover() + extra
            check_signed_permutation(padded, tuple(rng.getrandbits(8)
                                                    for _ in range(2*padded.rows + 1)))
            pairs += 1
    keys = bit_rows = signed_rows = 0
    for square in list(spanning(1, 1)) + small:
        n = square.rows
        transformed = set()
        for words in product(range(4), repeat=2*n+1):
            new, rows = check_coupling(square, words)
            signed_rows += 2 * check_signed_permutation(square, words)
            transformed.add(new)
            keys += 1
            bit_rows += 2 * rows
        assert len(transformed) == 4**(2*n+1)
    print(f"{pairs} padded ordered graph pairs passed exact cover checks and 8-bit coupling.")
    print(f"{keys} assignments of all 2-bit words, {bit_rows} scalar rows, all passed.")
    print(f"Signed-permutation equality also passed on {signed_rows} scalar rows.")
    print("All rebased key arrays distinct within each exhaustive graph.")
    attained = check_tightness()
    print(f"Sharp masks 0x1500 and 0x1401 verified; EXACT1 misses all {attained} "
          "normalized three-input outputs through three gates.")
    sparse = 0
    for n in range(1, 4):
        for graph in spanning(n, n):
            if len(graph.edges) <= 2 * n:
                forest = forest_of(graph)
                assert graph.cover() <= forest.cover() <= 2 * graph.cover()
                assert graph.transpose().cover() <= forest.transpose().cover() <= 2 * graph.transpose().cover()
                sparse += 1
    print(f"Spanning-forest factor-two guarantee checked in both orientations of {sparse} matrices.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round9-pnp-check-pnp-pin-py"></a>

<details>
<summary>round9/pnp/check_pnp_pin.py</summary>

<!-- master-source round9/pnp/check_pnp_pin.py 75dfb266b27cb68d1860c8c1c36edd6782c2e779f7d0ba8be8c3a3d8285ccae4 -->
~~~~~~~python
"""Verify both published inventories against canonical, unmodified Git blobs."""

from argparse import ArgumentParser
from hashlib import sha256
import json
import subprocess


REVISIONS = (
    "4848bcdd9c48362e5e1becac581828f7f8bee7b4",
    "0ed883384ef2ab415f9c2c74daaa666a9198aab4",
)


def check(repo, commit):
    cmd = ["git", "-C", repo]
    proof = json.loads(subprocess.check_output(
        cmd + ["show", commit + ":verification/check-stamp.json"]
    ))["proof_inputs_sha256"]
    release = json.loads(subprocess.check_output(
        cmd + ["show", commit + ":docs/verification.json"]
    ))["files_sha256"]
    paths = sorted(proof.keys() | release.keys())
    queries = "".join(f"{commit}:{path}\n" for path in paths).encode()
    body = subprocess.check_output(cmd + ["cat-file", "--batch"], input=queries)
    position, hashes = 0, {}
    for path in paths:
        end = body.index(b"\n", position)
        _, kind, size = body[position:end].split()
        assert kind == b"blob", path
        position = end + 1
        end = position + int(size)
        hashes[path] = sha256(body[position:end]).hexdigest()
        assert body[end:end + 1] == b"\n"
        position = end + 1
    assert position == len(body)
    assert all(hashes[name] == value for name, value in proof.items())
    mismatches = {path: (release[path], hashes[path])
                  for path in release if hashes[path] != release[path]}
    print(f"{commit[:8]}: proof hashes {len(proof)}/{len(proof)}, "
          f"release hashes {len(release)-len(mismatches)}/{len(release)}")
    return mismatches


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("repo", help="Local joshlf/pnp clone containing both commits")
    repo_path = parser.parse_args().repo
    old, new = (check(repo_path, rev) for rev in REVISIONS)
    assert old == new and len(new) == 26
    assert sum(p.startswith("docs/") for p in new) == 4
    assert sum(p.startswith("source/") for p in new) == 22
    print("All 26 release-inventory discrepancies agree across the two commits.")
~~~~~~~

</details>

<a id="src-round9-records-check-census-py"></a>

<details>
<summary>round9/records/check_census.py</summary>

<!-- master-source round9/records/check_census.py 67be9c7ec00bf3dea14ddb9138df9367a6119c997706d7105cacefab0254a85d -->
~~~~~~~python
from itertools import product

subset_pairs = 0
for positives in range(256):
    chosen = positives
    while True:
        assert (chosen.bit_count() == positives.bit_count()) == (chosen == positives)
        subset_pairs += 1
        if not chosen:
            break
        chosen = (chosen - 1) & positives

def oracle(node, first):
    return (node >> (1 + first)) & 1

def true_score(node):
    first = node & 1
    return 2 * first + oracle(node, first)

def feasible(node, transcript):
    first, second = divmod(transcript, 2)
    return first <= (node & 1) and second <= oracle(node, first)

assignments = accepted = feasible_pairs = 0
for types in product(range(8), repeat=2):
    actual = tuple(map(true_score, types))
    for transcripts in product(range(4), repeat=2):
        assignments += 1
        if all(feasible(node, tr) for node, tr in zip(types, transcripts)):
            feasible_pairs += 1
            matches = sum(transcripts) == sum(actual)
            assert matches == (transcripts == actual)
            accepted += matches
assert (subset_pairs, assignments, feasible_pairs, accepted) == (6561, 1024, 324, 64)
print(subset_pairs, assignments, feasible_pairs, accepted)
~~~~~~~

</details>

<a id="src-round9-records-check-demibit-py"></a>

<details>
<summary>round9/records/check_demibit.py</summary>

<!-- master-source round9/records/check_demibit.py 941ea944d628effc5e9a6eb896eb00b9ad25d43f0428c5880f4d68d990727d40 -->
~~~~~~~python
from itertools import product

maps = decisions = 0
for values in product(range(8), repeat=4):
    image = set(values)
    first = max((0, 4), key=lambda a: sum(i not in image for i in range(a, a + 4)))
    marked = [{z for z in range(2) if first + 2 * j + z in image} for j in range(2)]
    counts = [len(s) for s in marked]
    assert sum(1 for i in range(first, first + 4) if i not in image) >= 2
    for y in range(8):
        accept = False
        if first <= y < first + 4:
            block, pos = divmod(y - first, 2)
            for mask in range(4):
                witnesses = all(
                    not ((mask >> z) & 1)
                    or any(value == first + 2 * block + z for value in values)
                    for z in range(2)
                )
                if not ((mask >> pos) & 1) and mask.bit_count() == counts[block] and witnesses:
                    accept = True
        assert accept == (first <= y < first + 4 and y not in image)
        decisions += 1
    maps += 1
assert (maps, decisions) == (4096, 32768)
print(maps, decisions)
~~~~~~~

</details>
