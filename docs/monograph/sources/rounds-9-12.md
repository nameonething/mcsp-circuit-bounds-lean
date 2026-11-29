[Contents](../README.md) · [Verification ledger](../verification.md) · [All source pages](../README.md#embedded-sources-and-certificates)

# Embedded sources: Rounds 9 to 12

**`round9/`**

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

**`round10/`**

- [`round10/VeroneseTransfer.lean`](#src-round10-veronesetransfer-lean)
- [`round10/extractor/check_block_combiners.py`](#src-round10-extractor-check-block-combiners-py)
- [`round10/extractor/check_field_curves.py`](#src-round10-extractor-check-field-curves-py)
- [`round10/extractor/check_sidon_patch.py`](#src-round10-extractor-check-sidon-patch-py)
- [`round10/ordinary/check_dual_swap.py`](#src-round10-ordinary-check-dual-swap-py)
- [`round10/records/check_isolation_and_coins.py`](#src-round10-records-check-isolation-and-coins-py)
- [`round10/weighted_swap.py`](#src-round10-weighted-swap-py)

**`round11/`**

- [`round11/extractor/check_and_interpolation.py`](#src-round11-extractor-check-and-interpolation-py)
- [`round11/extractor/check_fractional_cover.py`](#src-round11-extractor-check-fractional-cover-py)
- [`round11/geometry/FractionalAffine.lean`](#src-round11-geometry-fractionalaffine-lean)
- [`round11/geometry/check_affine_threshold.py`](#src-round11-geometry-check-affine-threshold-py)
- [`round11/ordinary/GuardProjection.lean`](#src-round11-ordinary-guardprojection-lean)
- [`round11/ordinary/check_certified_rows.py`](#src-round11-ordinary-check-certified-rows-py)
- [`round11/ordinary/check_hybrid_assignment.py`](#src-round11-ordinary-check-hybrid-assignment-py)
- [`round11/ordinary/check_pooled_lookup.py`](#src-round11-ordinary-check-pooled-lookup-py)
- [`round11/ordinary/check_share_exposure.py`](#src-round11-ordinary-check-share-exposure-py)
- [`round11/records/MaskInfluence.lean`](#src-round11-records-maskinfluence-lean)
- [`round11/records/check_image_completions.py`](#src-round11-records-check-image-completions-py)
- [`round11/records/check_seed_dependent.py`](#src-round11-records-check-seed-dependent-py)

**`round12/`**

- [`round12/extractor/check_implicit_seed.py`](#src-round12-extractor-check-implicit-seed-py)
- [`round12/ordinary/check_canonical_columns.py`](#src-round12-ordinary-check-canonical-columns-py)
- [`round12/records/check_global_seed.py`](#src-round12-records-check-global-seed-py)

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

<a id="src-round10-veronesetransfer-lean"></a>

<details>
<summary>round10/VeroneseTransfer.lean</summary>

<!-- master-source round10/VeroneseTransfer.lean c4dc393b4c77f10d9787840cc621a7f019b9393c304b425adf443d528af291ca -->
~~~~~~~lean
import Std

/-! A finite lifting theorem for zero sets of Boolean quadratic equations. -/
namespace VeroneseTransfer

/-- Each new coordinate j contributes its products with coordinates i < j. -/
inductive Slot : Nat → Type
  | old {p : Nat} : Slot p → Slot (p+1)
  | last {p : Nat} : Fin p → Slot (p+1)

def ends : {p : Nat} → Slot p → Fin p × Fin p
  | _+1, .old a => ((ends a).1.castSucc, (ends a).2.castSucc)
  | p+1, .last i => (i.castSucc, Fin.last p)

theorem ends_lt {p} (a : Slot p) : (ends a).1.val < (ends a).2.val := by
  induction a with
  | old a ih => exact ih
  | last i => exact i.isLt

theorem all_pairs {p} (i j : Fin p) (h : i.val < j.val) :
    ∃ a : Slot p, ends a = (i,j) := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih =>
    have hj := j.isLt
    let i' : Fin p := ⟨i.val, by omega⟩
    by_cases last : j.val = p
    · refine ⟨Slot.last i', Prod.ext (Fin.ext rfl) (Fin.ext ?_)⟩
      exact last.symm
    · let j' : Fin p := ⟨j.val, by omega⟩
      obtain ⟨a,ha⟩ := ih i' j' h
      refine ⟨Slot.old a, ?_⟩
      simp only [ends, ha]
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)

def slots : (p : Nat) → List (Slot p)
  | 0 => []
  | p+1 => (slots p).map Slot.old ++ (List.finRange p).map Slot.last

theorem mem_slots {p : Nat} (a : Slot p) : a ∈ slots p := by
  induction a with
  | old a ih => simp [slots, List.mem_map, ih]
  | last i => simp [slots, List.mem_map]

def pairCount : Nat → Nat
  | 0 => 0
  | p+1 => pairCount p + p

theorem slots_length (p : Nat) : (slots p).length = pairCount p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [slots,pairCount,ih]

theorem twice_pairCount (p : Nat) : 2 * pairCount p + p = p*p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [pairCount, Nat.mul_add, Nat.succ_mul, Nat.mul_succ]
    omega

abbrev Bits (p : Nat) := Fin p → Bool
abbrev Lifted (p : Nat) := Bits p × (Slot p → Bool)
abbrev Wire (p : Nat) := Sum (Fin p) (Slot p)

def monomial {p} (x : Bits p) (a : Slot p) : Bool := x (ends a).1 && x (ends a).2
def lift {p} (x : Bits p) : Lifted p := (x, monomial x)

def onLifted {p} (z : Lifted p) : Wire p → Bool
  | .inl i => z.1 i
  | .inr a => z.2 a

def onOriginal {p} (x : Bits p) : Wire p → Bool
  | .inl i => x i
  | .inr a => monomial x a

/-- A list of squarefree monomials downstairs, or a list of wires upstairs. -/
structure Form (p : Nat) where
  bias : Bool
  terms : List (Wire p)

def eval {p} (q : Form p) (value : Wire p → Bool) : Bool :=
  q.terms.foldr (fun i acc => Bool.xor (value i) acc) q.bias

theorem linearization {p} (q : Form p) (x : Bits p) :
    eval q (onLifted (lift x)) = eval q (onOriginal x) := by
  have h : onLifted (lift x) = onOriginal x := by
    funext a
    cases a <;> rfl
  rw [h]

structure RankTwo (p : Nat) where
  a : Form p
  b : Form p
  c : Form p

def zero {p} : Form p := ⟨false, []⟩
def wire {p} (i : Wire p) : Form p := ⟨false, [i]⟩
def rankEval {p} (e : RankTwo p) (z : Lifted p) : Bool :=
  Bool.xor (eval e.a (onLifted z) && eval e.b (onLifted z)) (eval e.c (onLifted z))

def productEq {p} (a : Slot p) : RankTwo p :=
  ⟨wire (.inl (ends a).1), wire (.inl (ends a).2), wire (.inr a)⟩
def affineEq {p} (q : Form p) : RankTwo p := ⟨zero,zero,q⟩

theorem productEq_iff {p} (a : Slot p) (z : Lifted p) :
    rankEval (productEq a) z = false ↔ z.2 a = monomial z.1 a := by
  have truth (u v : Bool) : (Bool.xor u v = false ↔ v = u) := by
    cases u <;> cases v <;> decide
  simpa [rankEval,productEq,eval,wire,onLifted,monomial] using
    truth (z.1 (ends a).1 && z.1 (ends a).2) (z.2 a)

theorem affineEq_eval {p} (q : Form p) (z : Lifted p) :
    rankEval (affineEq q) z = eval q (onLifted z) := by
  simp [rankEval, affineEq, zero, eval]

def liftedEquations {p} (qs : List (Form p)) : List (RankTwo p) :=
  (slots p).map productEq ++ qs.map affineEq

theorem liftedEquations_length {p} (qs : List (Form p)) :
    (liftedEquations qs).length = pairCount p + qs.length := by
  simp [liftedEquations, slots_length]

def originalZero {p} (qs : List (Form p)) (x : Bits p) : Prop :=
  ∀ q ∈ qs, eval q (onOriginal x) = false

def liftedZero {p} (qs : List (Form p)) (z : Lifted p) : Prop :=
  ∀ q ∈ liftedEquations qs, rankEval q z = false

theorem reflection {p} (qs : List (Form p)) (z : Lifted p) :
    liftedZero qs z ↔ z = lift z.1 ∧ originalZero qs z.1 := by
  constructor
  · intro hz
    have hg : z.2 = monomial z.1 := by
      funext a
      apply (productEq_iff a z).1
      apply hz
      exact List.mem_append_left _ (List.mem_map.mpr ⟨a, mem_slots a, rfl⟩)
    have hid : z = lift z.1 := Prod.ext rfl hg
    refine ⟨hid, ?_⟩
    intro q hq
    have h := hz (affineEq q) (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
    rw [affineEq_eval] at h
    calc
      eval q (onOriginal z.1) = eval q (onLifted (lift z.1)) := (linearization q z.1).symm
      _ = eval q (onLifted z) := congrArg (fun w => eval q (onLifted w)) hid.symm
      _ = false := h
  · rintro ⟨hid,h0⟩ e he
    change e ∈ (slots p).map productEq ++ qs.map affineEq at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_map.mp he with ⟨a,_,rfl⟩
      apply (productEq_iff a z).2
      exact congrArg (fun w : Lifted p => w.2 a) hid
    · rcases List.mem_map.mp he with ⟨q,hq,rfl⟩
      calc
        rankEval (affineEq q) z = eval q (onLifted z) := affineEq_eval q z
        _ = eval q (onLifted (lift z.1)) := congrArg (fun w => eval q (onLifted w)) hid
        _ = eval q (onOriginal z.1) := linearization q z.1
        _ = false := h0 q hq

theorem colored_zero_iff {p} (qs : List (Form p)) (h : Lifted p → Bool) (b : Bool) :
    (∃ z, liftedZero qs z ∧ h z = b) ↔
      ∃ x, originalZero qs x ∧ h (lift x) = b := by
  constructor
  · rintro ⟨z,hz,hb⟩
    obtain ⟨hid,hq⟩ := (reflection qs z).1 hz
    exact ⟨z.1,hq,(congrArg h hid).symm.trans hb⟩
  · rintro ⟨x,hx,hb⟩
    exact ⟨lift x, (reflection qs (lift x)).2 ⟨rfl,hx⟩, hb⟩

def up {p} (qs : List (Form p)) (h : Lifted p → Bool) (b : Bool)
    (x : {x // originalZero qs x ∧ h (lift x) = b}) :
    {z // liftedZero qs z ∧ h z = b} :=
  ⟨lift x.val, (reflection qs (lift x.val)).2 ⟨rfl,x.property.1⟩, x.property.2⟩

def down {p} (qs : List (Form p)) (h : Lifted p → Bool) (b : Bool)
    (z : {z // liftedZero qs z ∧ h z = b}) :
    {x // originalZero qs x ∧ h (lift x) = b} := by
  obtain ⟨hid,hq⟩ := (reflection qs z.val).1 z.property.1
  exact ⟨z.val.1, hq, (congrArg h hid).symm.trans z.property.2⟩

theorem color_bijection {p} (qs : List (Form p)) (h : Lifted p → Bool) (b : Bool) :
    (∀ x, down qs h b (up qs h b x) = x) ∧
    (∀ z, up qs h b (down qs h b z) = z) := by
  constructor
  · intro x
    apply Subtype.ext
    rfl
  · intro z
    apply Subtype.ext
    exact ((reflection qs z.val).1 z.property.1).1.symm

theorem equation_budget {p} (qs : List (Form p)) (hp : 1 ≤ p)
    (hq : qs.length ≤ p + pairCount p + 1) :
    (liftedEquations qs).length ≤ 2 * (p + pairCount p) := by
  rw [liftedEquations_length]
  omega

#print axioms twice_pairCount
#print axioms liftedEquations_length
#print axioms reflection
#print axioms colored_zero_iff
#print axioms color_bijection
#print axioms equation_budget

end VeroneseTransfer
~~~~~~~

</details>

<a id="src-round10-extractor-check-block-combiners-py"></a>

<details>
<summary>round10/extractor/check_block_combiners.py</summary>

<!-- master-source round10/extractor/check_block_combiners.py 67707f21dede660c5c7a5669df43fd06a6cf70c0584f5e0d065f30cbd02228e8 -->
~~~~~~~python
"""Check shattered rank-two grids, adaptive transcript rectangles and the edit bound."""

from collections import defaultdict
from itertools import product
from math import prod


def grid(width):
    u = width // 2
    return tuple((1 << i) | (1 << j) for i in range(u) for j in range(u, width))


def equations(width, selected):
    u = width // 2
    checks = []
    for start, stop in ((0, u), (u, width)):
        prefix = 0
        for i in range(start, stop):
            if prefix:
                checks.append((1 << i, prefix, 0, 0))
            prefix |= 1 << i
        checks.append((0, 0, prefix, 1))
    for i in range(u):
        banned = sum(1 << j for j in range(u, width) if ((1 << i) | (1 << j)) not in selected)
        if banned:
            checks.append((1 << i, banned, 0, 0))
    assert len(checks) <= width + u
    return checks


def satisfies(x, checks):
    return all(((((a & x).bit_count() & (b & x).bit_count()) ^
                 (c & x).bit_count() ^ d) & 1) == 0 for a, b, c, d in checks)


def local_cases():
    total = 0
    for width in (2, 3, 4, 5, 6):
        block = grid(width)
        for mask in range(1 << len(block)):
            selected = {x for i, x in enumerate(block) if (mask >> i) & 1}
            checks = equations(width, selected)
            assert selected == {x for x in range(1 << width) if satisfies(x, checks)}
            total += 1
    return total


def transcript(word):
    first = ((word[0] * 5) >> 2) & 1
    other = word[1] if first else word[2]
    second = ((other >> 1) & 1) ^ (other & 1)
    return first, second


def tiles(rect, s):
    size = prod(map(len, rect))
    assert size >= s
    if size < 3 * s:
        return [rect]
    i = next(i for i, local in enumerate(rect) if len(local) >= 2)
    cut = len(rect[i]) // 2
    return (tiles(rect[:i] + [rect[i][:cut]] + rect[i + 1:], s) +
            tiles(rect[:i] + [rect[i][cut:]] + rect[i + 1:], s))


def aggregate_check():
    alphabet = range(16)
    base = grid(4)
    shifted = [tuple(sorted(x ^ a for x in base)) for a in alphabet]
    distinct = sorted(set(shifted))
    assert len(distinct) == 4
    s, capacity = 8, 4
    errors, impacted, transcript_cells = set(), 0, 0
    for parts in product(distinct, repeat=3):
        groups = defaultdict(set)
        for word in product(*parts):
            groups[transcript(word)].add(word)
        assert max(map(len, groups.values())) * capacity >= len(base) ** 3
        for label, members in groups.items():
            box = [sorted({row[i] for row in members}) for i in range(3)]
            assert set(product(*box)) == members
            transcript_cells += 1
            if len(members) < s:
                continue
            covered = set()
            for part in tiles(box, s):
                rows = set(product(*part))
                assert s <= len(rows) < 3 * s and not rows & covered
                errors.add(min(rows))
                covered.update(rows)
                impacted += 1
            assert covered == members
    # Define the target as the protocol prediction flipped exactly on these witnesses.
    # Every actual large tile has both colors, including at least one protocol error.
    assert len(errors) == impacted
    target = lambda row: (sum(transcript(row)) % 2) ^ (row in errors)
    for parts in product(distinct, repeat=3):
        groups = defaultdict(list)
        for word in product(*parts):
            groups[transcript(word)].append(word)
        for group in groups.values():
            if len(group) >= s:
                box = [sorted({row[i] for row in group}) for i in range(3)]
                for part in tiles(box, s):
                    assert {target(row) for row in product(*part)} == {0, 1}
    numerator = len(base) ** 3
    sum_errors = sum(sum(row in errors for row in product(*parts))
                     for parts in product(shifted, repeat=3))
    assert sum_errors == len(errors) * numerator
    assert len(errors) * (3 * s - 1) * numerator >= 16 ** 3 * (numerator - capacity * (s - 1))
    return transcript_cells, impacted, len(errors)


if __name__ == "__main__":
    print(f"Verified every row for {local_cases()} local subset selectors across widths 2 to 6.")
    cells, chunks, edits = aggregate_check()
    print(f"Checked {cells} adaptive transcript cells, {chunks} large balanced tiles, "
          f"{edits} actual edits and all 4096 shifts of the 64-point product grid.")
~~~~~~~

</details>

<a id="src-round10-extractor-check-field-curves-py"></a>

<details>
<summary>round10/extractor/check_field_curves.py</summary>

<!-- master-source round10/extractor/check_field_curves.py 18f6b1fcb98da149038eb8514014da192737343264f47faaa2ac4f4c2792adfe -->
~~~~~~~python
"""Finite audits for the one-bit multiplicative-character field-curve criterion."""

from itertools import combinations, product
from random import Random


def remainder(a, p):
    while a.bit_length() >= p.bit_length():
        a ^= p << (a.bit_length() - p.bit_length())
    return a


class Field:
    def __init__(self, m):
        self.m, self.q = m, 1 << m
        self.p = next(p for p in range(self.q + 1, 2 * self.q, 2)
                      if all(remainder(p, d) for d in range(2, 1 << (m // 2 + 1))))
        for base in range(2, self.q):
            values, x = [], 1
            while not values or x != 1:
                values.append(x)
                y = 0
                for i in range(m):
                    if (base >> i) & 1:
                        y ^= x << i
                x = remainder(y, self.p)
            if len(values) == self.q - 1:
                self.exp = values
                self.log = {v: i for i, v in enumerate(values)}
                break
        assert len(self.log) == self.q - 1

    def mul(self, x, y):
        return self.exp[(self.log[x] + self.log[y]) % (self.q - 1)] if x and y else 0

    def power(self, x, e):
        if not e:
            return 1
        return self.exp[(e * self.log[x]) % (self.q - 1)] if x else 0


def exponents(d, prime, t):
    used, result = set(), []
    for e in range(1, 2 * d * d * t + 1):
        multiples = {e * j for j in range(1, d + 1)}
        if e % prime and multiples.isdisjoint(used):
            result.append(e)
            used.update(multiples)
            if len(result) == t:
                return result
    raise AssertionError("linear exponent bound")


def verify_sum(f, prime, degree, values):
    counts = [0] * prime
    for x in values:
        if x:
            counts[f.log[x] % prime] += 1
    zeros = values.count(0)
    assert degree % prime
    for count in counts:
        # The character error is squared to test it using only integers.
        assert (prime * count - (f.q - zeros)) ** 2 <= (prime - 1) ** 2 * (degree - 1) ** 2 * f.q
    return sum(counts[:prime // 2])


def exhaustive_small_curves():
    f = Field(4)
    elems = list(range(f.q))
    counts, second = [], []
    for a, b, c, d in product(elems, repeat=4):
        if a or c:
            values = [(f.mul(a, x) ^ b) ^ f.power(f.mul(c, x) ^ d, 2) for x in elems]
            counts.append(verify_sum(f, 3, 2 if c else 1, values))
    for a, b, c in product(elems, repeat=3):
        if a or b:
            values = [f.mul(a, f.power(x, 2)) ^ f.mul(b, x) ^ c for x in elems]
            second.append(verify_sum(f, 3, 2 if a else 1, values))
    print(f"F16: {len(counts)} nonconstant affine two-block curves and {len(second)} "
          f"nonconstant degree-at-most-two polynomials. One counts {min(counts)}..{max(counts)} "
          f"and {min(second)}..{max(second)}, respectively.")


def audit_bch():
    f = Field(10)
    exponent = exponents(7, 11, 4)
    assert exponent == [1, 8, 9, 13]
    powers = [[f.power(x, d) for d in (1, 3, 5, 7)] for x in range(f.q)]
    rng = Random(41701)
    ones = []
    for trial in range(36):
        a = [[int(i == j) for j in range(4)] for i in range(4)]
        shift = [rng.randrange(f.q) if trial else 0 for _ in range(4)]
        for _ in range(15 if trial else 0):
            i, j = rng.sample(range(4), 2)
            scale = rng.randrange(1, f.q)
            a[i] = [x ^ f.mul(scale, y) for x, y in zip(a[i], a[j])]
        degrees = [max(d for d, coeff in zip((1, 3, 5, 7), row) if coeff) for row in a]
        degree = max(d * e for d, e in zip(degrees, exponent))
        out = []
        for inputs in powers:
            value = 0
            for shift_i, row, e in zip(shift, a, exponent):
                z = shift_i
                for coeff, x in zip(row, inputs):
                    z ^= f.mul(coeff, x)
                value ^= f.power(z, e)
            out.append(value)
        ones.append(verify_sum(f, 11, degree, out))
    print(f"F1024: all parameter values under 36 specified affine embeddings of the BCH curve; "
          f"ones {min(ones)}..{max(ones)} of 1024; exponents {exponent}.")

    # For this sparse curve a smaller character order suffices. All scaled possible
    # degrees are distinct and a term of degree divisible by three cannot win.
    f = Field(16)
    exponent = [5, 8, 10, 11]
    scaled = [e * d for e in exponent for d in (1, 3, 5, 7)]
    assert len(set(scaled)) == len(scaled) and 3 * max(exponent) < 7 * min(exponent)
    values = []
    for x in range(f.q):
        val = 0
        for e, d in zip(exponent, (1, 3, 5, 7)):
            val ^= f.power(x, d * e)
        values.append(val)
    ones16 = verify_sum(f, 3, 77, values)
    guaranteed = (f.q - 77 - 2 * 76 * 256 + 2) // 3
    assert min(ones16, f.q - ones16) >= guaranteed
    print(f"F65536: BCH power bit has {ones16} ones. The degree bound alone guarantees "
          f"at least {guaranteed} of each color on every invertible affine placement in four blocks.")


def graph_fixture():
    f = Field(4)
    index = f.m
    payload = [1 << j for j in range(f.m)]
    tests = []

    def square(word):
        out = [0] * f.m
        for j, form in enumerate(word):
            coeff = f.power(1 << j, 2)
            for i in range(f.m):
                if (coeff >> i) & 1:
                    out[i] ^= form
        return out

    def product_word(left, right):
        nonlocal index
        out = [0] * f.m
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                tests.append((a, b, 0, index))
                coeff = f.mul(1 << i, 1 << j)
                for v in range(f.m):
                    if coeff >> v & 1:
                        out[v] ^= 1 << index
                index += 1
        return out

    fourth = square(square(payload))
    third = product_word(payload, square(payload))
    fifth = product_word(payload, fourth)
    seventh = product_word(third, fourth)
    start_visible = index
    for mask in payload + third + fifth + seventh:
        tests.append((0, 0, mask, index))
        index += 1
    assert len(tests) == index - f.m

    def required(z, a, b, c):
        return (((z & a).bit_count() & (z & b).bit_count()) ^ (z & c).bit_count()) & 1

    words = []
    for x in range(f.q):
        z = x
        for a, b, c, i in tests:
            z |= required(z, a, b, c) << i
        visible = z >> start_visible
        assert visible == sum(f.power(x, d) << (f.m * i) for i, d in enumerate((1, 3, 5, 7)))
        assert all(required(z, a, b, c) == (z >> i & 1) for a, b, c, i in tests)
        for j in range(f.m, index):
            bad = z ^ (1 << j)
            a, b, c, i = tests[j - f.m]
            assert required(bad, a, b, c) != (bad >> i & 1)
        words.append(visible)
    seen = [set(), set()]
    for count in range(5):
        for sample in combinations(words, count):
            val = 0
            for x in sample:
                val ^= x
            assert val not in seen[count % 2]
            seen[count % 2].add(val)
    print(f"F16 BCH lift: {index} binary variables, {len(tests)} one-product equations, "
          f"{len(words)} unique lifts. Checked {sum(map(len, seen))} subset sums by parity.")


if __name__ == "__main__":
    for d in range(1, 11):
        for t in range(1, 41):
            exponents(d, 17, t)
    exhaustive_small_curves()
    audit_bch()
    graph_fixture()
~~~~~~~

</details>

<a id="src-round10-extractor-check-sidon-patch-py"></a>

<details>
<summary>round10/extractor/check_sidon_patch.py</summary>

<!-- master-source round10/extractor/check_sidon_patch.py 50c85ab499f9886ebd8a1d855b968eda83babde24c4c6a09caba7b82b75458ea -->
~~~~~~~python
"""Finite checks of the Sidon patch, quadratic linearization, and the parity obstruction."""

from itertools import combinations

from check_field_curves import Field, exponents


def lift(x, p):
    z = x
    k = p
    for j in range(p):
        for i in range(j):
            z |= ((x >> i) & (x >> j) & 1) << k
            k += 1
    return z


def xor_check():
    for p in range(1, 8):
        points = [lift(x, p) for x in range(1 << p)]
        diffs = [a ^ b for a, b in combinations(points, 2)]
        assert 0 not in diffs and len(set(diffs)) == len(diffs)
    ambient = range(8)
    shell = {lift(x, 2) for x in range(4)}
    sets = [tuple(x for x in ambient if (mask >> x) & 1) for mask in range(1, 256)]
    shift_counts = [tuple(sum((x ^ y) in shell for x in a) for y in ambient) for a in sets]
    for a, hits in zip(sets, shift_counts):
        for b in sets:
            count = sum(hits[y] for y in b)
            # Strengthened Jensen bound retaining the off-diagonal factor.
            assert count ** 2 <= len(a) * len(b) ** 2 + 2 * len(a) * (len(a) - 1) * len(b)
    print("All unordered shell differences are distinct for p=1..7. "
          "Exhausted 65,025 pairs of nonempty subsets in the eight-point ambient space.")


def linearize_check():
    p = 3
    N = p + p * (p - 1) // 2
    points = [lift(x, p) for x in range(1 << p)]
    shell = sum(1 << z for z in points)
    all_rows = (1 << (1 << p)) - 1
    systems = {all_rows: shell}
    single_quadratics = []
    pairs = [(i, j) for j in range(p) for i in range(j)]

    def ordinary(x, c, mask):
        result = c ^ ((x & mask & ((1 << p) - 1)).bit_count() & 1)
        for j, (a, b) in enumerate(pairs):
            result ^= ((mask >> (p + j)) & (x >> a) & (x >> b)) & 1
        return result

    for mask in range(1 << N):
        for constant in (0, 1):
            u = sum(1 << x for x in range(1 << p) if ordinary(x, constant, mask) == 0)
            v = sum(1 << z for z in range(1 << N) if (z & mask).bit_count() % 2 == constant)
            single_quadratics.append((u, v))
    for u, v in single_quadratics:
        extra = {}
        for a, b in systems.items():
            c, d = a & u, b & v
            assert d == sum(1 << z for x, z in enumerate(points) if (c >> x) & 1)
            extra[c] = d
        systems.update(extra)
    assert all(sum((a >> x) & 1 for x in range(1 << p)) == b.bit_count()
               for a, b in systems.items())
    print(f"All {len(single_quadratics)} three-bit quadratics and {len(systems)} common-zero "
          f"sets agree with lifted affine restrictions on the entire {1 << N}-point ambient cube.")


def parity_check():
    f = Field(4)
    t, d, prime = 4, 2, 3
    es = exponents(d, prime, t)
    words = []
    for select in range(1 << t):
        if select.bit_count() % 2 == 0:
            x, aggregate = 0, 0
            for i, e in enumerate(es):
                a = (select >> i) & 1
                x |= a << (i * f.m)
                aggregate ^= f.power(a, e)
            assert aggregate == 0
            words.append(lift(x, t * f.m))
    assert len(set(words)) == (1 << (t - 1))
    diffs = [a ^ b for a, b in combinations(words, 2)]
    assert len(set(diffs)) == len(diffs)
    print(f"All {len(words)} rows in the four-block parity obstruction are color zero and "
          "remain Sidon after lifting.")


if __name__ == "__main__":
    xor_check()
    linearize_check()
    parity_check()
~~~~~~~

</details>

<a id="src-round10-ordinary-check-dual-swap-py"></a>

<details>
<summary>round10/ordinary/check_dual_swap.py</summary>

<!-- master-source round10/ordinary/check_dual_swap.py 866480246d296570ad4cc2337350a919947d6fbe6a69670f9df93397610fba96 -->
~~~~~~~python
"""Finite checks for the two independent instances in one swap orbit."""

from collections import defaultdict
from itertools import combinations, product


def mask(triple):
    return sum(1 << v for v in triple)


def proper(color, edges):
    return all((color & edge) not in (0, edge) for edge in edges)


def fano_lines():
    return tuple(sorted({tuple(sorted((a-1, b-1, (a ^ b)-1)))
                         for a, b in combinations(range(1, 8), 2)}))


def critical_and_solutions(triples, variables):
    universe = tuple(range(1 << variables))
    edge_masks = tuple(map(mask, triples))
    witnesses = tuple(frozenset(c for c in universe if not proper(c, [t])) for t in edge_masks)
    keep = list(range(len(triples)))
    assert len(set.union(set(), *(witnesses[e] for e in keep))) == len(universe)
    for e in tuple(keep):
        others = [j for j in keep if j != e]
        if len(set.union(set(), *(witnesses[j] for j in others))) == len(universe):
            keep = others
    boundary = keep[0]
    gadget = [triples[e] for e in keep if e != boundary]
    solutions = [c for c in universe if proper(c, tuple(map(mask, gadget)))]
    patterns = {tuple((c >> v) & 1 for v in triples[boundary]) for c in solutions}
    assert patterns == {(0, 0, 0), (1, 1, 1)}
    for e in keep:
        assert set(universe) - set.union(set(), *(witnesses[j] for j in keep if j != e))
    return gadget, triples[boundary], solutions


def k6_triangles():
    names = {pair: i for i, pair in enumerate(combinations(range(6), 2))}
    return tuple((names[a, b], names[a, c], names[b, c]) for a, b, c in combinations(range(6), 3))


def check_local(triples):
    words = list(map(mask, triples))
    pairs_seen = 0
    for vertices in combinations(range(15), 13):
        address = {v: i for i, v in enumerate(vertices)}
        local = [mask(tuple(address[v] for v in t)) for t in triples if all(v in address for v in t)]
        sol = [c for c in range(1 << 13) if proper(c, local)]
        for x, y in combinations(range(13), 2):
            assert {((c >> x) ^ (c >> y)) & 1 for c in sol} == {0, 1}
            pairs_seen += 1
    slack = 10**3
    for selected in range(1 << 15):
        count = sum((t & selected) == t for t in words)
        if count >= 2:
            slack = min(slack, selected.bit_count() ** 2 // 4 - 2 * count)
    assert slack == 1
    return pairs_seen, slack


def pack(triples, start):
    blocks = []
    for triple in triples:
        for sign in (1, -1):
            a, b, c = start, start + 1, start + 2
            start += 3
            blocks.append((tuple(sign*v for v in triple), (a, b, c), (-b, -c, -a)))
    return blocks, start


def transpose(block):
    return tuple(zip(*block))


def groups(blocks):
    signs = defaultdict(set)
    by_triple = defaultdict(list)
    for block in blocks:
        for clause in block:
            for lit in clause:
                signs[abs(lit)].add(lit > 0)
            key = tuple(sorted(map(abs, clause)))
            assert len(set(key)) == 3
            by_triple[key].append(clause)
    assert all(len(s) == 2 for s in signs.values())
    extracted = set()
    for key, clauses in by_triple.items():
        def allowed(bits):
            assignment = dict(zip(key, bits))
            return all(any(assignment[abs(lit)] == (lit > 0) for lit in clause) for clause in clauses)
        restrictions = {b for b in product((0, 1), repeat=3) if allowed(b)}
        assert len(restrictions) in (6, 7)
        if (0, 0, 0) not in restrictions and (1, 1, 1) not in restrictions:
            extracted.add(key)
    return extracted


def check_packs(first, second):
    blocks, next_name = pack(first, 100)
    transposed, _ = pack(second, next_name)
    row = blocks + [transpose(b) for b in transposed]
    col = [transpose(b) for b in row]
    for orientation, expected, direct in ((row, first, blocks), (col, second, transposed)):
        extracted = groups(orientation)
        private_triples = {tuple(b[1]) for b in direct}
        assert extracted == private_triples | {tuple(sorted(t)) for t in expected}
    # Every valid (block, row, slot, name, sign) is an occurrence in both
    # orientations after transposition, including the masks on removed clauses.
    checked = 0
    for u, b in enumerate(row):
        for i in range(3):
            for j in range(3):
                assert row[u][i][j] == col[u][j][i]
                checked += 1
    for b in transposed + blocks:
        assert all(any(lit < 0 for lit in clause) for clause in transpose(b))
        # Exactly one of the three positive private literals is made true.
        assert all(any((lit > 0) == (abs(lit) == b[1][0]) for lit in clause)
                   for clause in b[1:])
    return checked


def check_chains(source, gadget, boundary, extensions):
    logical_count = max(max(t) for t in source) + 1
    next_name = logical_count

    def fresh():
        nonlocal next_name
        next_name += 1
        return next_name - 1

    edges, occurrences, attachments, pieces = [], [], [], []
    for clause in source:
        copy = tuple(fresh() for _ in clause)
        edges.append(copy)
        occurrences.append((clause, copy))
        for hub, occurrence in zip(clause, copy):
            left = hub
            for i in range(14):
                right = occurrence if i == 13 else fresh()
                names = {boundary[0]: left, boundary[1]: right}
                for index in range(15):
                    if index not in names:
                        names[index] = fresh()
                pieces.append((hub, names))
                edges.extend(tuple(names[v] for v in t) for t in gadget)
                left = right
    before = len(edges)
    # Both inputs used here are connected.
    for _ in range(before):
        x, y = fresh(), fresh()
        edges.append((0, x, y))
        attachments.append((x, y))
    assert len(edges) == 2 * before
    pairs = set()
    for t in edges:
        assert len(set(t)) == 3
        for pair in combinations(sorted(t), 2):
            assert pair not in pairs
            pairs.add(pair)
    used = {v for t in edges for v in t}
    assert len(used)**2 // 4 > 2*len(edges)
    # Contract exactly the two terminals forced equal by each copied gadget.
    parents = list(range(next_name))

    def root(v):
        while v != parents[v]:
            v = parents[v]
        return v

    for hub, names in pieces:
        lo, hi = root(names[boundary[0]]), root(names[boundary[1]])
        parents[hi] = lo
    for logical, copies in occurrences:
        assert tuple(map(root, copies)) == tuple(map(root, logical))
    assert len({root(v) for v in range(logical_count)}) == logical_count
    valid = 0
    for small in range(1 << logical_count):
        if not proper(small, list(map(mask, source))):
            continue
        valid += 1
        colors = {i: (small >> i) & 1 for i in range(logical_count)}
        for hub, names in pieces:
            ext = next(c for c in extensions if ((c >> boundary[0]) & 1) == colors[hub])
            for i, v in names.items():
                state = (ext >> i) & 1
                assert colors.get(v, state) == state
                colors[v] = state
        for a, b in attachments:
            colors[a], colors[b] = 0, 1
        assert all(len({colors[v] for v in t}) == 2 for t in edges)
    return len(edges), valid


def check_canonical(first, second, private_anchors=False):
    logical = sorted({v for t in first + second for v in t})
    renaming = {v: i+6 for i, v in enumerate(logical)}
    next_name = max(renaming.values()) + 1
    parts, positive_sources = [], []
    for source in (first, second):
        active = []
        part = []
        for t in source:
            triple = tuple(sorted(renaming[v] for v in t))
            active.append(triple)
            for sign in (1, -1):
                p = tuple(range(next_name, next_name + 3))
                q = tuple(range(next_name + 3, next_name + 6))
                next_name += 6
                part.append((tuple(sign*v for v in triple), p, q))
        positive_sources.append(set(active))
        parts.append(part)
    headers = []
    for v in range(6, next_name):
        first_header = ((1, -2, 3), (-2, 4, -5), (3, -5, -v))
        second_header = tuple(tuple(-lit if abs(lit) < 6 else lit for lit in row)
                              for row in first_header)
        for block in (first_header, second_header):
            assert block == transpose(block)
            assert all(any(-5 <= lit < 0 for lit in row) for row in block)
            headers.append(block)
    r = headers + parts[0] + [transpose(m) for m in parts[1]]
    highest = next_name - 1
    if private_anchors:
        # Give data name v the sixth identifier in its own header group.
        def renamed_block(block, anchor_base=None):
            def renamed(lit):
                var = abs(lit)
                target = anchor_base + var if var <= 5 else 6 * (var - 5)
                return target if lit > 0 else -target
            return tuple(tuple(renamed(lit) for lit in row) for row in block)
        r = [renamed_block(block, 6*(i//2)) for i, block in enumerate(headers)] + [
            renamed_block(block) for block in r[len(headers):]]
        highest = 6*(next_name - 6)
        positive_sources = [{tuple(6*(v-5) for v in t) for t in active}
                            for active in positive_sources]
    s = [transpose(m) for m in r]
    for orientation, active in zip((r, s), positive_sources):
        order = tuple(dict.fromkeys(abs(lit) for m in orientation for row in m for lit in row))
        assert order == tuple(range(1, highest + 1))
        assert all(list(row) == sorted(row, key=abs) for m in orientation for row in m)
        assert groups(orientation) == active
        if private_anchors:
            assert len({row for block in orientation for row in block}) == 3 * len(orientation)
    return len(r), highest


def main():
    fano = fano_lines()
    fg, ft, fs = critical_and_solutions(fano, 7)
    assert (len(fg), len(fs)) == (6, 10)
    triangles = k6_triangles()
    gadget, terminals, extensions = critical_and_solutions(triangles, 15)
    pairs, slack = check_local(triangles)
    assert not any(proper(c, tuple(map(mask, triangles))) for c in range(1 << 15))
    for a,b,c,f in product((0,1), repeat=4):
        assert (len({a,b,c,f}) > 1) == any(len({a,b,z})>1 and len({1-z,c,f})>1 for z in (0,1))
    yes = [(21,22,23)]
    no = [tuple(1 + v for v in t) for t in triangles]
    checked = check_packs(yes, no) + check_packs(no, yes)
    one = check_chains(((0, 1, 2),), gadget, terminals, extensions)
    seven = check_chains(fano, gadget, terminals, extensions)
    assert one[1] == 6 and seven[1] == 0
    normalized = check_canonical(yes, no)
    assert normalized == check_canonical(no, yes)
    distinct = check_canonical(yes, no, True)
    assert distinct == check_canonical(no, yes, True)
    print(f"Fano equality gadget: {len(fg)} triples, terminals {ft}, {len(fs)} extensions.")
    print(f"K6 equality gadget: {len(gadget)} triples, terminals {terminals}, "
          f"{len(extensions)} extensions, exactly the two constant terminal tuples.")
    print(f"{pairs} maximal-local-set/pair checks through width 13, minimum density slack {slack}.")
    print(f"{checked} signed incidence entries across both mixed SAT directions; all filters consistent.")
    print(f"Explicit 14-piece chains: {one[0]} triples / {one[1]} extendible source colorings; "
          f"{seven[0]} triples / {seven[1]} extendible source colorings.")
    print(f"Canonical version: {normalized[0]} blocks, {normalized[1]} names per instance, "
          "first-occurrence order, literal sort and extracted triples verified in both directions.")
    print(f"Duplicate-free canonical version: {3*distinct[0]} different clauses, "
          f"{distinct[1]} names per instance.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round10-records-check-isolation-and-coins-py"></a>

<details>
<summary>round10/records/check_isolation_and_coins.py</summary>

<!-- master-source round10/records/check_isolation_and_coins.py 501fe73a205dac845ededcf721419748f52fe62d91199ee53eea17c93f8b58cf -->
~~~~~~~python
from collections import Counter
from fractions import Fraction
from itertools import product


def check_affine_isolation():
    m = 3
    universe = 1 << m
    full = (1 << universe) - 1
    rows = []
    for linear_part, offset in product(range(universe), range(2)):
        zero_set = sum(
            1 << x for x in range(universe)
            if ((linear_part & x).bit_count() % 2) == offset
        )
        rows.append(zero_set)
    hashes = [Counter({full: 1})]
    for _ in range(m + 1):
        next_counts = Counter()
        for mask, multiplicity in hashes[-1].items():
            for row in rows:
                next_counts[mask & row] += multiplicity
        hashes.append(next_counts)
    worst = Fraction(1)
    for witnesses in range(1, full + 1):
        j = (2 * witnesses.bit_count() - 1).bit_length()
        all_hashes = len(rows) ** j
        assert sum(hashes[j].values()) == all_hashes
        counts = Counter()
        for mask, multiplicity in hashes[j].items():
            counts[(mask & witnesses).bit_count()] += multiplicity
        single = Fraction(counts[1], all_hashes)
        nonempty = sum(v for n, v in counts.items() if n >= 1)
        repeated = sum(v for n, v in counts.items() if n >= 2)
        assert Fraction(nonempty - repeated, all_hashes) == single
        assert single >= Fraction(3, 16)
        worst = min(worst, single)
    return full, worst


def check_adaptive_identity():
    cases = 0
    for first, after0, after1 in product(range(2), repeat=3):
        last = (after0, after1)
        actual = 2 * first + last[first]
        feasible = [u for u in range(4)
                    if u // 2 <= first and u % 2 <= last[u // 2]]
        assert max(feasible) == actual
        for labels in range(16):
            accepting = [u for u in feasible if labels >> u & 1]
            difference = sum(1 - int(any(v > u for v in feasible))
                             for u in accepting)
            assert difference == (labels >> actual & 1)
            cases += 1
    return cases


def check_common_coins():
    patterns = [p for p in range(16) if p.bit_count() != 2]
    triples = list(product(range(4), repeat=3))
    wrong_masks = {p: p if p.bit_count() < 2 else p ^ 15 for p in patterns}
    triple_errors = {
        p: [int(sum(wrong_masks[p] >> t & 1 for t in ts) >= 2) for ts in triples]
        for p in patterns
    }
    matrices = no_single = 0
    for table in product(patterns, repeat=4):
        errors = [sum(es) for es in zip(*(triple_errors[p] for p in table))]
        assert sum(errors) <= len(triples) * 4 * Fraction(5, 32)
        assert min(errors) == 0
        covered = 0
        for p in table:
            covered |= wrong_masks[p]
        no_single += covered == 15
        matrices += 1
    return matrices, no_single


if __name__ == "__main__":
    count, probability = check_affine_isolation()
    print("nonempty witness sets, minimum isolation probability", count, probability)
    print("adaptive tree and labeling pairs", check_adaptive_identity())
    print("biased matrices, matrices requiring more than one tape", *check_common_coins())
~~~~~~~

</details>

<a id="src-round10-weighted-swap-py"></a>

<details>
<summary>round10/weighted_swap.py</summary>

<!-- master-source round10/weighted_swap.py e1dff137d938077731164ee7243563c10c11dc878fac2459599d192f3e5a5c80 -->
~~~~~~~python
from collections import Counter
from itertools import combinations, product
from math import comb


def mask(vertices):
    return sum(1 << (v - 1) for v in vertices)


def max_cut(triples, n):
    masks = [mask(t) for t in triples]
    return max(2 * sum(0 < (color & t) < t for t in masks)
               for color in range(1 << n))


def certificate_words(points, facts, triples):
    internal = [t for t in triples if set(t) <= set(points)]
    words = []
    for tail in product((0, 1), repeat=len(points) - 1):
        bits = (0,) + tail
        color = dict(zip(points, bits))
        if any((color[i] ^ color[j]) != parity for i, j, parity in facts):
            continue
        if all(len({color[i] for i in t}) == 2 for t in internal):
            words.append("".join(map(str, bits)))
    return sorted(words)


def density_slack(triples):
    v = len({i for t in triples for i in t})
    multiplicities = Counter(pair for t in triples for pair in combinations(t, 2))
    return max(multiplicities.values()) * (v * v // 4) - 2 * len(triples)


progressions = [(a, a + s, a + 2 * s)
                for a in range(1, 10) for s in range(1, (9 - a) // 2 + 1)]
edge_id = {edge: i for i, edge in enumerate(combinations(range(6), 2), 1)}
triangles = [(edge_id[a, b], edge_id[a, c], edge_id[b, c])
             for a, b, c in combinations(range(6), 3)]

assert (len(progressions), max_cut(progressions, 9)) == (16, 30)
assert (len(triangles), max_cut(triangles, 15)) == (20, 36)
assert certificate_words((1, 3, 4, 5, 6, 7, 9), (), progressions) == [
    "0011001", "0110011"]
assert certificate_words((1, 2, 3, 4, 5), [(1, 4, 1)], progressions) == [
    "00110", "01011"]
assert certificate_words((2, 5, 6, 7, 8, 9), [(6, 9, 1)], progressions) == [
    "010011", "011010"]

assert sum(comb(16, j) for j in range(2, 17)) == 65_519
assert min(density_slack(family) for size in range(2, 17)
           for family in combinations(progressions, size)) == 2
assert sum(comb(15, j) for j in range(2, 14)) == 32_736
triangle_masks = [mask(t) for t in triangles]
slacks = []
for vertices in range(1 << 15):
    count = sum((vertices & t) == t for t in triangle_masks)
    if count >= 2:
        slacks.append(vertices.bit_count() ** 2 // 4 - 2 * count)
assert min(slacks) == 1


def packed_support(triples, n, columns, conflict):
    blocks = []
    last_name = n
    for triple in triples:
        for sign in (1, -1):
            a, b, c = range(last_name + 1, last_name + 4)
            last_name += 3
            block = [tuple(sign * x for x in triple), (a, b, c), (-b, -c, -a)]
            blocks.append(list(zip(*block)) if columns else block)
    name_slots = 1 << (last_name - 1).bit_length()
    block_slots = 1 << (len(blocks) - 1).bit_length()
    ones = set()
    for i, block in enumerate(blocks):
        for r, clause in enumerate(block):
            if columns:
                assert any(lit < 0 for lit in clause)  # All-false witness.
            for j, literal in enumerate(clause):
                row, slot = (j, r) if columns else (r, j)
                entry = ((i * 4 + row) * 4 + slot) * name_slots + abs(literal) - 1
                address = 2 * entry + int(literal < 0)
                for controls in range(32):
                    pure, fresh = controls & 1, controls & 16
                    if not pure and not (fresh and conflict):
                        ones.add(32 * address + controls)
    return 32 * block_slots * 4 * 4 * name_slots * 2, ones


for triples, n, row_conflict, expected in [
    (progressions, 9, True, (4_194_304, 2_304, 4_608, 2_304)),
    (triangles, 15, False, (16_777_216, 5_760, 5_760, 0)),
]:
    size, row = packed_support(triples, n, columns=False, conflict=row_conflict)
    other_size, col = packed_support(triples, n, columns=True, conflict=False)
    assert size == other_size
    difference = row ^ col
    assert (size, len(row), len(col), len(difference)) == expected
    assert all(address & 16 for address in difference)
print("Verified cut weights, local certificates, density bounds, and packed supports.")
~~~~~~~

</details>

<a id="src-round11-extractor-check-and-interpolation-py"></a>

<details>
<summary>round11/extractor/check_and_interpolation.py</summary>

<!-- master-source round11/extractor/check_and_interpolation.py c1ec7f747ab67e12f91e9ff6db1b476c973e9f9a9b5800a8adc307e8f41b2054 -->
~~~~~~~python
"""Enumerate the rank-two interpolation certificates of small XOR/AND circuits."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from random import Random


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def evaluate(mask, word):
    return (mask & word).bit_count() & 1


def expand(mask, replacements):
    result = 0
    for i in indices(mask):
        result ^= replacements[i]
    return result


def truth_table(n, gates, output):
    result = 0
    for x in range(1 << n):
        word = 1 | x << 1
        for i, (a, b) in enumerate(gates):
            new_bit = evaluate(a, word) & evaluate(b, word)
            word |= new_bit << (1 + n + i)
        result |= evaluate(output, word) << x
    return result


def compile_choices(n, gates, output, marked, choices, color):
    replacements = [1 << i for i in range(n + 1)]
    equations = []
    fixed = []
    for i, ((a, b), choice) in enumerate(zip(gates[:-1], choices)):
        u, v = expand(a, replacements), expand(b, replacements)
        if i in marked:
            fixed.append(u ^ choice)
            replacements.append(v if choice else 0)
        else:
            left, right = choice & 1, choice >> 1
            equations.append((u ^ (1 ^ left), v ^ (1 ^ right), 0))
            interpolant = (v if not left else 0) ^ (u if not right else 0)
            interpolant ^= int(not left and not right)
            replacements.append(interpolant)
    for i in range(0, len(fixed) - 1, 2):
        equations.append((fixed[i] ^ 1, fixed[i + 1] ^ 1, 1))
    if len(fixed) & 1:
        equations.append((0, 0, fixed[-1]))

    last_bit = 1 << len(replacements)
    assert output & last_bit
    u, v = (expand(mask, replacements) for mask in gates[-1])
    equations.append((u, v, expand(output ^ last_bit, replacements) ^ color))
    return equations


@lru_cache(maxsize=None)
def affine_rows(n, mask):
    return sum(evaluate(mask, (x << 1) | 1) << x for x in range(1 << n))


def zero_set(n, equations):
    full = (1 << (1 << n)) - 1
    kept = full
    for a, b, c in equations:
        violated = (affine_rows(n, a) & affine_rows(n, b)) ^ affine_rows(n, c)
        kept &= full ^ violated
    return kept


def check_case(n, gates, output, marked):
    table = truth_table(n, gates, output)
    full = (1 << (1 << n)) - 1
    m = len(gates)
    j = len(marked)
    soft = m - 1 - j
    tested = 0
    coverage = [0] * (1 << n)
    largest = 0
    target = sum((x.bit_count() & 1) << x for x in range(1 << n))
    errors = 0
    for choices in product(*(range(2 if i in marked else 4) for i in range(m - 1))):
        for color in (0, 1):
            eqs = compile_choices(n, gates, output, marked, choices, color)
            assert len(eqs) == m - j // 2
            kept = zero_set(n, eqs)
            assert kept & (table if not color else full ^ table) == 0
            for x in indices(kept):
                coverage[x] += 1
            errors += (kept & (target ^ table)).bit_count()
            largest = max(largest, kept.bit_count())
            tested += 1

    assert tested == 2 ** (1 + j) * 4 ** soft
    assert set(coverage) == {3 ** soft}
    assert Fraction(coverage[0], tested) == Fraction(1, 2 ** (1 + j)) * Fraction(3, 4) ** soft
    assert largest * tested >= (1 << n) * coverage[0]
    assert errors == (target ^ table).bit_count() * coverage[0]
    return tested


def main():
    rng = Random(305005)
    checked = 0
    certificates = 0
    for n in (3, 4, 5):
        for m in range(1, 7):
            for trial in range(4):
                gates = []
                for i in range(m):
                    bound = 1 << (1 + n + i)
                    a, b = (rng.randrange(bound) for _ in range(2))
                    if trial == 0 and i % 3 == 1:
                        b = a
                    if trial == 1 and i % 3 == 1:
                        a = 0
                    gates.append((a, b))
                output = (1 << (n + m)) | rng.randrange(1 << (n + m))
                order = list(range(m - 1))
                rng.shuffle(order)
                for j in range(m):
                    certificates += check_case(n, gates, output, set(order[:j]))
                    checked += 1
                for budget in range((m + 2) // 2, m + 1):
                    j = max(0, 2 * (m - budget))
                    assert 0 <= j <= m - 1 and m - j // 2 <= budget
    print(f"{checked} circuit/marked-set cases, {certificates} certificates")
    print("Every original input has exact coverage; all compiled sets are monochromatic.")
    print("Packed equalities, expected errors, maximum volume and budget arithmetic passed.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round11-extractor-check-fractional-cover-py"></a>

<details>
<summary>round11/extractor/check_fractional_cover.py</summary>

<!-- master-source round11/extractor/check_fractional_cover.py e5959224ca77b86ddf0fcb63b50d65239197a3c7166b4773169db7375a8fedda -->
~~~~~~~python
"""Check exact fractional affine covers of rank-two Boolean zero sets."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random


def parity(value):
    return value.bit_count() & 1


@lru_cache(maxsize=None)
def test_data(n, forms):
    """An affine mask uses its low bit for the constant."""
    bins = [0] * 8
    valid = 0
    for x in range(1 << n):
        assignment = (x << 1) | 1
        a, b, c = [parity(mask & assignment) for mask in forms]
        allowed = a * b == c
        assert allowed == ((1 ^ a) * c == 0 and a * (b ^ c) == 0)
        bins[a | (b << 1) | (c << 2)] |= 1 << x
        if allowed:
            valid |= 1 << x
    return valid, tuple(bins)


def points(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@lru_cache(maxsize=None)
def dimension(cell):
    if cell == 0:
        raise ValueError("the empty set is not an affine cell")
    rows = list(points(cell))
    anchor = rows[0]
    linear = {x ^ anchor for x in rows}
    assert all(x ^ y in linear for x in linear for y in linear)
    size = len(rows)
    assert size & (size - 1) == 0
    return size.bit_length() - 1


def check_system(n, equations, shapes):
    full = (1 << (1 << n)) - 1
    target = full
    cells = {full: Fraction(1)}
    for forms in equations:
        valid, bins = test_data(n, forms)
        target &= valid
        next_cells = {}
        for cell, weight in cells.items():
            kept = cell & valid
            if not kept:
                continue
            parts = [group & kept for group in bins if group & kept]
            if kept == cell or len(parts) <= 2:
                children = [kept]
                factor = Fraction(1)
                shapes.add("affine")
            else:
                assert len(parts) in (3, 4)
                codimension = len(parts) - 2
                children = [a | b for a, b in combinations(parts, 2)]
                assert all(dimension(ch) == dimension(cell) - codimension
                           for ch in children)
                factor = Fraction(1, len(parts) - 1)
                shapes.add(len(parts))
            assert sum(factor * Fraction(3, 2) ** dimension(child)
                       for child in children) <= Fraction(3, 2) ** dimension(cell)
            for child in children:
                next_cells[child] = next_cells.get(child, 0) + weight * factor
        cells = next_cells

    point_mass = [Fraction(0)] * (1 << n)
    by_dimension = [Fraction(0)] * (n + 1)
    for cell, weight in cells.items():
        for x in points(cell):
            point_mass[x] += weight
        by_dimension[dimension(cell)] += weight * cell.bit_count()
    assert point_mass == [(target >> x) & 1 for x in range(1 << n)]
    assert sum(by_dimension) == target.bit_count()
    assert sum(w * Fraction(3, 2) ** dimension(cell)
               for cell, w in cells.items()) <= Fraction(3, 2) ** n
    for k in range(1, n + 2):
        assert sum(by_dimension[:k]) <= Fraction(3, 2) ** n * Fraction(4, 3) ** (k - 1)
    return target != 0


def main():
    n = 3
    representatives = {}
    for forms in product(range(1 << (n + 1)), repeat=3):
        valid, _ = test_data(n, forms)
        representatives.setdefault(valid, forms)
    assert len(representatives) == 128
    single = list(representatives.values())
    shapes = set()
    systems = 0
    nonempty = 0
    for length in (0, 1, 2):
        for equations in combinations(single, length):
            nonempty += check_system(n, equations, shapes)
            systems += 1

    rng = Random(305004)
    for arity in (4, 5, 6):
        for trial in range(48):
            equations = [tuple(rng.randrange(1 << (arity + 1)) for _ in range(3))
                         for _ in range(1 + trial % 6)]
            nonempty += check_system(arity, equations, shapes)
            systems += 1
    assert shapes == {"affine", 3, 4}
    print(f"4096 affine triples on 3 inputs, {len(single)} distinct zero sets")
    print(f"{systems} exact covers checked, {nonempty} nonempty")
    print("All affine, three-point and four-point split rules and all mass bounds passed.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round11-geometry-fractionalaffine-lean"></a>

<details>
<summary>round11/geometry/FractionalAffine.lean</summary>

<!-- master-source round11/geometry/FractionalAffine.lean 41ea9554c82bbf26ef6aaca01a183601c4c8179722ddedc843165ff04832ff73 -->
~~~~~~~lean
import Std

/-!
Finite identities used by the affine cover argument. A list of affine equations
describes an affine flat, possibly empty. The unpruned three-way expansion below
counts exactly how many such flats cover each point. The last theorems give the
integer-scaled point and color bounds for any cover with a potential certificate.
-/
namespace FractionalAffine

abbrev Bits (n : Nat) := Fin n → Bool

inductive Aff (n : Nat) where
  | const (c : Bool)
  | var (i : Fin n)
  | add (a b : Aff n)

def Aff.eval {n} (x : Bits n) : Aff n → Bool
  | .const c => c
  | .var i => x i
  | .add a b => xor (a.eval x) (b.eval x)

structure ProductEq (n : Nat) where
  a : Aff n
  b : Aff n

def ProductEq.holds {n} (p : ProductEq n) (x : Bits n) : Bool :=
  !(p.a.eval x && p.b.eval x)

def clauses {n} (a b c : Aff n) : List (ProductEq n) :=
  [⟨.add (.const true) a, c⟩, ⟨a,.add b c⟩]

theorem clauses_agree {n} (a b c : Aff n) (x : Bits n) :
    (clauses a b c).all (fun e => e.holds x) =
      ((a.eval x && b.eval x) == c.eval x) := by
  simp only [clauses, List.all_cons, List.all_nil, ProductEq.holds, Aff.eval]
  cases a.eval x <;> cases b.eval x <;> cases c.eval x <;> rfl

abbrev Flat (n : Nat) := List (Aff n)

def pointOn {n} (x : Bits n) (f : Flat n) : Bool := f.all fun a => !(a.eval x)

def mass {n} (x : Bits n) (fs : List (Flat n)) : Nat :=
  (fs.map fun f => (pointOn x f).toNat).sum

theorem mass_append {n} (x : Bits n) (fs gs : List (Flat n)) :
    mass x (fs ++ gs) = mass x fs + mass x gs := by
  simp [mass, List.sum_append]

theorem mass_cut {n} (x : Bits n) (l : Aff n) (fs : List (Flat n)) :
    mass x (fs.map (l :: ·)) = if l.eval x then 0 else mass x fs := by
  induction fs with
  | nil => simp [mass]
  | cons f fs ih =>
    cases h : l.eval x <;> simp_all [mass, pointOn]

def flats {n} : List (ProductEq n) → List (Flat n)
  | [] => [[]]
  | p :: ps =>
    let rest := flats ps
    let other := Aff.add (.const true) (.add p.a p.b)
    rest.map (p.a :: ·) ++ rest.map (p.b :: ·) ++ rest.map (other :: ·)

private theorem choice_count (a b ok : Bool) (w : Nat) :
    let z := if ok then w else 0
    (if a then 0 else z) + (if b then 0 else z) +
      (if xor true (xor a b) then 0 else z) =
        if (!(a && b) && ok) then w*2 else 0 := by
  cases a <;> cases b <;> cases ok <;> simp [Nat.mul_two]

theorem exact_multiplicity {n} (x : Bits n) (ps : List (ProductEq n)) :
    mass x (flats ps) =
      if ps.all (fun p => p.holds x) then 2^ps.length else 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [flats, mass_append, mass_cut, List.length_cons, List.all_cons,
      ProductEq.holds, Aff.eval, ih, Nat.pow_succ]
    exact choice_count _ _ (ps.all (fun e => e.holds x)) _

/-- The affine involution exchanging two zeros, stated in terms of translation
by their difference t. The caller supplies the involution and derivative laws. -/
theorem swap_zeros {α : Type} (shift : α → α) (q b : α → Bool)
    (shift_twice : ∀ x, shift (shift x) = x)
    (same : ∀ x, b (shift x) = b x)
    (derivative : ∀ x, q (shift x) = xor (q x) (b x)) :
    let swap := fun x => if b x then x else shift x
    (∀ x, swap (swap x) = x) ∧ (∀ x, q (swap x) = q x) ∧
    (∀ x, b x = false → swap x = shift x) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases h : b x <;> simp [h, same, shift_twice]
  · intro x
    cases h : b x <;> simp [h, derivative]
  · intro x hx
    simp [hx]

/-- Put a = u/v in the potential and j = k−1. Clearing denominators
converts the short-flat bound into a natural-number inequality. -/
theorem short_flat (d j n u v : Nat) (hd : d ≤ j) (hn : d ≤ n) (ratio : u ≤ 2*v) :
    (2^d * v^n) * u^j ≤ (v^(n-d) * u^d) * (2*v)^j := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := Nat.pow_le_pow_left ratio s
  simp only [Nat.add_sub_cancel_left, Nat.pow_add, Nat.mul_pow]
  calc
    2^d*(v^d*v^t)*(u^d*u^s) ≤ 2^d*(v^d*v^t)*(u^d*((2*v)^s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = _ := by simp only [Nat.mul_pow]; ac_rfl

structure Cell where
  points : Nat
  color : Nat
  potential : Nat

/-- The parameters P/Q describe a color fraction. Each large cell meets
that fraction. K times the points on each remaining cell fit B times its
potential. The expression is linear in the masses, so integer weights can
be incorporated into every field of a cell. -/
theorem weighted_color (cells : List Cell) (P Q K B : Nat)
    (localBound : ∀ t ∈ cells,
      P*t.points ≤ Q*t.color ∨ K*t.points ≤ B*t.potential) :
    P*K*(cells.map Cell.points).sum ≤ Q*K*(cells.map Cell.color).sum +
      P*B*(cells.map Cell.potential).sum := by
  induction cells with
  | nil => simp
  | cons t cells ih =>
    have tail := ih (fun a ha => localBound a (List.mem_cons_of_mem t ha))
    have head : P*K*t.points ≤ Q*K*t.color + P*B*t.potential := by
      rcases localBound t (by simp) with h | h
      · have hh := Nat.mul_le_mul_right K h
        calc
          P*K*t.points = P*t.points*K := by ac_rfl
          _ ≤ Q*t.color*K := hh
          _ ≤ Q*K*t.color + P*B*t.potential := by
            rw [Nat.mul_right_comm Q t.color K]
            omega
      · have hh := Nat.mul_le_mul_left P h
        calc
          P*K*t.points = P*(K*t.points) := Nat.mul_assoc .. 
          _ ≤ P*(B*t.potential) := hh
          _ ≤ Q*K*t.color + P*B*t.potential := by
            rw [← Nat.mul_assoc]
            omega
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

#print axioms clauses_agree
#print axioms exact_multiplicity
#print axioms swap_zeros
#print axioms short_flat
#print axioms weighted_color

end FractionalAffine
~~~~~~~

</details>

<a id="src-round11-geometry-check-affine-threshold-py"></a>

<details>
<summary>round11/geometry/check_affine_threshold.py</summary>

<!-- master-source round11/geometry/check_affine_threshold.py fb40c22bd92266d8607062e5d95244c71e49b51a1c5e8306325fcf79c3d67b53 -->
~~~~~~~python
"""Exact finite checks for bounded-rank quadrics and the random affine-map counts."""
from itertools import combinations, product


def parity(n):
    return n.bit_count() & 1


def members(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def mask_of(points):
    return sum(1 << i for i in set(points))


def translate(mask, a):
    return mask_of(x ^ a for x in members(mask))


def linear_spaces(n):
    spaces = {1}
    for axis in range(n):
        v = 1 << axis
        extended = set()
        for space in spaces:
            out = set(range(v))
            while out:
                coset = translate(space, min(out))
                out.difference_update(members(coset))
                extended.add(space | translate(coset, v))
        spaces.update(extended)
    return spaces


def all_flats(n):
    return {
        translate(space, a)
        for space in linear_spaces(n)
        for a in range(1 << n)
    }


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)


def polar_value(q, x, y):
    return ((q >> (x ^ y)) ^ (q >> x) ^ (q >> y) ^ q) & 1


def check_quadric(n, q, flats):
    full = (1 << (1 << n)) - 1
    zeros = full ^ q
    if not zeros:
        return
    rank = binary_rank(
        [sum(polar_value(q, 1 << i, 1 << j) << j for j in range(n))
         for i in range(n)]
    )
    assert rank % 2 == 0
    j = rank // 2
    s = zeros.bit_count()
    if j == 0:
        assert s in (1 << n, 1 << (n-1))
        maximum = s
    elif s == 1 << (n-1):
        maximum = 1 << (n-j-1)
    else:
        offset = 1 << (n-j-1)
        assert abs(s-(1 << (n-1))) == offset
        maximum = 1 << (n-j if s > 1 << (n-1) else n-j-1)
    contained = [f for f in flats if f & zeros == f]
    assert max(f.bit_count() for f in contained) == maximum
    biggest = [f for f in contained if f.bit_count() == maximum]
    degrees = {sum(f >> x & 1 for f in biggest) for x in members(zeros)}
    assert len(degrees) == 1
    assert len(biggest)*maximum == s*next(iter(degrees))
    # Verify the point-transitive affine involutions at all pairs of zeros.
    for p, z in combinations(members(zeros), 2):
        d = p ^ z
        perm = [x if polar_value(q, x ^ p, d) else x ^ d for x in range(1 << n)]
        assert perm[p] == z and perm[z] == p
        assert all(perm[perm[x]] == x and (q >> x ^ q >> perm[x]) & 1 == 0
                   for x in range(1 << n))


def check_normal_forms():
    checked = 0
    for n in range(1, 5):
        flats = all_flats(n)
        monomials = [0] + [1 << i for i in range(n)]
        monomials += [(1 << i) | (1 << j) for i,j in combinations(range(n), 2)]
        tables = [0]
        for monomial in monomials:
            phase = mask_of(x for x in range(1 << n) if x & monomial == monomial)
            tables += [q ^ phase for q in tables]
        for q in tables:
            check_quadric(n, q, flats)
        checked += len(tables)
    # The independent radical bit for polar rank four needs at least five inputs.
    flats = all_flats(5)
    for c, z in product(range(2), repeat=2):
        q = mask_of(x for x in range(32)
                    if ((x & 3 == 3) ^ (x & 12 == 12) ^ (z and x >> 4) ^ c))
        check_quadric(5, q, flats)
        checked += 1
    return checked


def check_probabilities():
    n = 4
    flats = all_flats(n)
    forms = [mask_of(x for x in range(1 << n) if parity(a & x) ^ c)
             for a in range(1 << n) for c in range(2)]
    equations = [a & b for a, b in product(forms, repeat=2)]
    count = len(equations)
    for flat in flats:
        # D=2^(k+1), with |F|=2^k.
        d = 2*flat.bit_count()
        assert sum(not (q & flat) for q in equations)*d*d == count*(3*d-3)
    for x,y in combinations(range(1 << n), 2):
        points = (1 << x) | (1 << y)
        assert sum(not (q & points) for q in equations)*16 == count*9
    spaces = sorted(s for s in linear_spaces(n) if s.bit_count() == 4)
    pairs = list(product(spaces, repeat=2))
    maps = list(product(range(1 << n), repeat=2))
    hits = [0]*len(pairs)
    for a,b in maps:
        images = {u: {parity(a & x) | (parity(b & x) << 1) for x in members(u)}
                  for u in spaces}
        for i,(u,w) in enumerate(pairs):
            left, right = images[u], images[w]
            structural = left == {0} or right == {0} or len(left | right) <= 2
            orthogonal = all(s == t or not s or not t for s in left for t in right)
            assert structural == orthogonal
            hits[i] += int(orthogonal)
    for observed,(u,w) in zip(hits, pairs):
        space_size = len({x ^ y for x in members(u) for y in members(w)})
        assert observed*space_size <= 5*len(maps)
    return len(flats), len(pairs), count


if __name__ == "__main__":
    checked = check_normal_forms()
    flats, pairs, equations = check_probabilities()
    print(f"{checked} quadrics verified against the size, maximum-flat and incidence formulas.")
    print(f"{equations} ordered affine product equations on all {flats} four-bit flats.")
    print(f"Cross-polar estimate verified on {pairs} ordered two-space pairs and all 256 linear maps.")
~~~~~~~

</details>

<a id="src-round11-ordinary-guardprojection-lean"></a>

<details>
<summary>round11/ordinary/GuardProjection.lean</summary>

<!-- master-source round11/ordinary/GuardProjection.lean a2c34bd17942dead0034cf91ac4c6f72e3b25a50c39d8ce22d8b85332c6d5c19 -->
~~~~~~~lean
import Std

/-! Correctness of the two-tag ordinary table and its exhaustive proof decoder. -/
namespace GuardProjection

def table {α β : Type} (labels : α → Option Bool) (guard : α → β → Bool)
    (x : α) (w : β) (t : Bool) : Bool := guard x w && (labels x == some t)

/-- An extension on certified rows, a verifier, one equality, and one AND
gate suffice for all entries, including invalid witnesses and holes. -/
theorem small_extension {α β} (f : α → Option Bool) (g : α → β → Bool)
    (ext : α → Bool) (agree : ∀ x w, g x w = true → f x = some (ext x))
    (x w t) :
    table f g x w t = (g x w && (ext x == t)) := by
  cases h : g x w with
  | false => simp [table, h]
  | true => rw [table, h, agree x w h]; cases ext x <;> cases t <;> rfl

def covered {α β} (ws : List β) (g : α → β → Bool) (x : α) : Bool :=
  ws.any (g x)

def present {α β} (ws : List β) (T : α → β → Bool → Bool) (x : α) (t : Bool) : Bool :=
  ws.any fun w => T x w t

theorem tag_present {α β} (ws : List β) (f : α → Option Bool) (g : α → β → Bool)
    (x t) :
    present ws (table f g) x t = (covered ws g x && (f x == some t)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [present, covered, table, List.any_cons] at *
    rw [ih]
    cases g x w <;> cases ws.any (g x) <;> cases f x == some t <;> rfl

/-- Only the printed table and the proof-address range occur in this decoder. -/
def decode {α β} (ws : List β) (T : α → β → Bool → Bool) (d : Bool) (x : α) : Bool :=
  if present ws T x true then true else if present ws T x false then false else d

theorem decode_label {α β} (ws : List β) (f : α → Option Bool) (g : α → β → Bool)
    (x : α) (y d : Bool) (care : f x = some y) :
    decode ws (table f g) d x = if covered ws g x then y else d := by
  simp only [decode, tag_present, care]
  cases covered ws g x <;> cases y <;> rfl

def score {α} (rows : List (α × Bool)) (predict : α → Bool) : Nat :=
  (rows.map fun r => (predict r.1 == r.2).toNat).sum

def countCovered {α} (rows : List (α × Bool)) (c : α → Bool) : Nat :=
  (rows.map fun r => (c r.1).toNat).sum

/-- Repeated rows represent arbitrary rational weights after normalizing
by the list length. Agreement counts are taken with multiplicity. -/
theorem sum_scores {α β} (ws : List β) (f : α → Option Bool) (g : α → β → Bool)
    (rows : List (α × Bool)) (care : ∀ r ∈ rows, f r.1 = some r.2) :
    score rows (decode ws (table f g) false) + score rows (decode ws (table f g) true) =
      rows.length + countCovered rows (covered ws g) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have tail := ih (fun a ha => care a (List.mem_cons_of_mem r ha))
    have val := care r (by simp)
    have head :
        ((decode ws (table f g) false r.1 == r.2).toNat +
         (decode ws (table f g) true r.1 == r.2).toNat) =
          1 + (covered ws g r.1).toNat := by
      rw [decode_label ws f g r.1 r.2 false val, decode_label ws f g r.1 r.2 true val]
      cases covered ws g r.1 <;> cases r.2 <;> rfl
    simp only [score, countCovered, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem better_default {α β} (ws : List β) (f : α → Option Bool) (g : α → β → Bool)
    (rows : List (α × Bool)) (care : ∀ r ∈ rows, f r.1 = some r.2) :
    ∃ d, rows.length + countCovered rows (covered ws g) ≤ 2*score rows (decode ws (table f g) d) := by
  have total := sum_scores ws f g rows care
  by_cases h : score rows (decode ws (table f g) false) ≤ score rows (decode ws (table f g) true)
  · exact ⟨true, by omega⟩
  · exact ⟨false, by omega⟩

#print axioms small_extension
#print axioms tag_present
#print axioms better_default

end GuardProjection
~~~~~~~

</details>

<a id="src-round11-ordinary-check-certified-rows-py"></a>

<details>
<summary>round11/ordinary/check_certified_rows.py</summary>

<!-- master-source round11/ordinary/check_certified_rows.py c908bcd096dd74b71dc262c501483ae3a654831554624663e4c20e106e862e62 -->
~~~~~~~python
"""Finite checks for proof-indexed scalar tables and graphic-rank coverage."""

from fractions import Fraction
from itertools import combinations, product


def components(n, edges):
    parents = list(range(n))

    def root(u):
        while u != parents[u]:
            u = parents[u]
        return u

    for a, b in edges:
        parents[root(b)] = root(a)
    return tuple(root(u) for u in range(n))


def rank(n, edges):
    return n - len(set(components(n, edges)))


def subsets(items):
    return [list(vals) for i in range(len(items) + 1) for vals in combinations(items, i)]


def check_labels():
    cases = 0
    for labels in product((-1, 0, 1), repeat=4):
        care = [i for i, b in enumerate(labels) if b != -1]
        if not care:
            continue
        for v in range(256):  # A verifier truth table on two data bits and one proof bit.
            active = lambda x, w: (v >> (2*x + w)) & 1
            covered = [x for x in range(4) if active(x, 0) or active(x, 1)]
            if any(x not in care for x in covered):
                continue
            table = {(x,w,b) for x in care for w in range(2) for b in (0, 1)
                     if active(x, w) and labels[x] == b}
            for blank in (0, 1):
                completion = [blank if a == -1 else a for a in labels]
                assert table == {(x,w,b) for x in range(4) for w in range(2) for b in (0, 1)
                                 if active(x, w) and completion[x] == b}
            possible = [{b for w in range(2) for b in (0, 1) if (x,w,b) in table}
                        for x in range(4)]
            correct = [sum((next(iter(possible[x])) if possible[x] else default) == labels[x]
                           for x in care) for default in (0, 1)]
            assert sum(correct) == len(care) + len(covered)
            cases += 1
    return cases


def fiber(n, edges, projections):
    observed = {}
    for e, accepted in zip(edges, projections):
        parities = {((c >> 1) ^ c) & 1 for c in range(4) if accepted & (1 << c)}
        if len(parities) == 2:
            return 0
        if parities:
            observed[e] = parities.pop()
    # Solve the affine equations by propagating colors around each component.
    color = {}
    for vertex in range(n):
        if vertex in color:
            continue
        color[vertex] = 0
        todo = [vertex]
        while todo:
            u = todo.pop()
            for (a, b), value in observed.items():
                if u != a and u != b:
                    continue
                target = a if u == b else b
                new = color[u] ^ value
                if target in color and color[target] != new:
                    return 0
                if target not in color:
                    color[target] = new
                    todo.append(target)
    return 1 << (n - rank(n, observed))


def parity_masks(key, edges):
    return tuple(0b0110 if ((key >> a) ^ (key >> b)) & 1 else 0b1001 for a, b in edges)


def check_fibers():
    n = 3
    edges = list(combinations(range(n), 2))
    dimensions = [parity_masks(key, edges) for key in range(1 << n)]
    cases = 0
    for projected in product(range(16), repeat=len(edges)):
        actual = sum(all((part & valid) == part for part, valid in zip(projected, whole))
                     for whole in dimensions)
        assert actual == fiber(n, edges, projected)
        cases += 1
    return cases


def integral_profile(minima, layers):
    dp = {0: 0}
    for _ in range(layers):
        nxt = {}
        for count, cost in dp.items():
            for k, extra in enumerate(minima):
                merged = count + k
                nxt[merged] = min(nxt.get(merged, cost + extra), cost + extra)
        dp = nxt
    return dp


def fractional_optimum(minima, count, layers):
    x = Fraction(count, layers)
    candidates = []
    for a, r0 in enumerate(minima):
        if a == x:
            candidates.append((Fraction(r0), layers*r0))
        for b in range(a + 1, len(minima)):
            if not a <= x <= b:
                continue
            fraction = (x-a)/(b-a)
            r1 = minima[b]
            upper_layers = -(-fraction.numerator * layers // fraction.denominator)
            candidates.append(((1-fraction)*r0 + fraction*r1,
                               (layers-upper_layers)*r0 + upper_layers*r1))
    return min(candidates)


def check_profiles():
    n = 4
    complete = tuple(combinations(range(n), 2))
    total = tests = clique_tests = 0
    for edges in subsets(complete)[1:]:
        m = len(edges)
        minima = [n+1] * (m+1)
        for sub in subsets(edges):
            r = rank(n, sub)
            minima[len(sub)] = min(minima[len(sub)], r)
        edge_set = set(edges)
        for k in range(2, n+1):
            demand = k*(k-1)//2
            clique = any(all(pair in edge_set for pair in combinations(choice, 2))
                         for choice in combinations(range(n), k))
            assert clique == (demand <= m and minima[demand] <= k-1)
            clique_tests += 1
        slopes = {Fraction(i, j) for i in range(n+1) for j in range(1, m+1)}
        lines = [(s, min(r - s*a for a, r in enumerate(minima))) for s in slopes]
        for l in range(1, 5):
            integer = integral_profile(minima, l)
            for t in range(m*l + 1):
                lower, rounded = fractional_optimum(minima, t, l)
                x = Fraction(t, l)
                assert lower == max(s*x + b for s, b in lines)
                assert l*lower <= integer[t] <= rounded <= l*lower + n
                tests += 1
        total += 1
    return total, tests, clique_tests


def check_storage():
    n = 3
    edges = list(combinations(range(n), 2))
    cases = 0
    for selected in product(subsets(edges), repeat=2):
        root_maps = [components(n, es) for es in selected]
        for keys in product(range(1 << n), repeat=2):
            bank = {}
            for r, roots in enumerate(root_maps):
                for u, root in enumerate(roots):
                    if u != root:
                        bank[r,u] = ((keys[r] >> root) ^ (keys[r] >> u)) & 1
            assert len(bank) == sum(rank(n, es) for es in selected)
            for r, es in enumerate(selected):
                for e, valid in zip(edges, parity_masks(keys[r], edges)):
                    a, b = e
                    p = bank.get((r,a), 0) ^ bank.get((r,b), 0)
                    accepted = (0b0110 if p else 0b1001) if e in es else 0
                    assert accepted == (valid if e in es else 0)
            cases += 1
    return cases


if __name__ == "__main__":
    print(f"{check_labels()} partial-label/proof sets passed the compiler and accuracy identity.")
    print(f"{check_fibers()} triangle guard projections passed the exact key-fiber count.")
    graphs, profiles, cliques = check_profiles()
    print(f"{profiles} finite-layer profiles and {cliques} clique tests across {graphs} graphs passed.")
    print(f"{check_storage()} two-layer key/forest selections passed the packed-memory reconstruction.")
~~~~~~~

</details>

<a id="src-round11-ordinary-check-hybrid-assignment-py"></a>

<details>
<summary>round11/ordinary/check_hybrid_assignment.py</summary>

<!-- master-source round11/ordinary/check_hybrid_assignment.py 2207f95f6ea617def5571ce4d9aee9d693661e094e21569b60bc53e23d8d0181 -->
~~~~~~~python
"""Exact finite checks for HybridAssignmentExtraction.md. Uses the standard library."""

from fractions import Fraction
from itertools import product
from random import Random


DESIGN = ((0, 1), (1, 2), (2, 3), (3, 0))
OWNERS = ((0, 1, 2, 1), (2, 3, 4, 4), (0, 3, 1, 0))
SEEDS = range(16)
WORDS = range(16)
EPS = Fraction(1, 16)


def project(word, positions):
    return sum(((word >> p) & 1) << j for j, p in enumerate(positions))


def bit(word, pos):
    return (word >> pos) & 1


def mask_word(z, keys, owners):
    return sum(bit(keys[owner], project(z, DESIGN[p])) << p for p, owner in enumerate(owners))


# The sharing of b is (u, b XOR u, b, v) for independent random bits u,v.
SHARES = tuple((u | ((b ^ u) << 1) | (b << 2) | (v << 3), b)
               for b, u, v in product(range(2), repeat=3))


def authorized(parties, owners):
    return owners[2] in parties or (owners[0] in parties and owners[1] in parties)


def check_cube_lemma():
    nwords = 8
    masks = range(nwords)
    checked = 0
    for truth_table in range(1 << nwords):
        g = [bit(truth_table, s) for s in masks]
        osc = [max(abs(g[s] - g[s ^ (1 << p)]) for s in masks) for p in range(3)]
        for fixed in masks:
            for s in masks:
                face = [g[t] for t in masks if not ((s ^ t) & fixed)]
                lhs = abs(g[s] - Fraction(sum(face), len(face)))
                rhs = Fraction(sum(osc[p] for p in range(3) if not bit(fixed, p)), 2)
                assert lhs <= rhs
                checked += 1
    return checked


def build_reader(rng, pads, mode):
    reader = [[rng.randrange(2) for xi in WORDS] for z in SEEDS]
    if mode == 'guard':
        reader = [[0 for xi in WORDS] for z in SEEDS]
    for z, pad in enumerate(pads):
        for s, label in SHARES:
            if mode == 'perfect':
                reader[z][s ^ pad] = label
            elif mode == 'noisy':
                reader[z][s ^ pad] = label ^ (rng.randrange(4) == 0)
            elif mode == 'guard':
                reader[z][s ^ pad] = int(rng.randrange(4) == 0)
            elif mode == 'constant':
                reader[z] = [1] * 16
    return reader


def check_bit_prediction(keys, owners, reader, p, s, diff):
    target = DESIGN[p]
    outside = tuple(q for q in range(4) if q not in target)
    total_hits = 0
    max_slice_hits = 0
    for fixed in range(4):
        zs = [z for z in SEEDS if project(z, outside) == fixed]
        luts = {}
        for l in range(4):
            if l == p:
                continue
            overlap = tuple(q for q in DESIGN[l] if q in target)
            assert len(overlap) <= 1
            lut = {}
            for z in zs:
                local_bits = project(z, overlap)
                true_pad_bit = bit(keys[owners[l]], project(z, DESIGN[l]))
                assert lut.get(local_bits, true_pad_bit) == true_pad_bit
                lut[local_bits] = true_pad_bit
            luts[l] = (overlap, lut)
        for tie in range(2):
            hits = 0
            for z in zs:
                others = sum(lut[project(z, overlap)] << l for l, (overlap, lut) in luts.items())
                got0 = reader[z][s ^ others]
                got1 = reader[z][s ^ others ^ (1 << p)]
                prediction = tie if got0 == got1 else got1
                hits += prediction == bit(keys[owners[p]], project(z, target))
            total_hits += hits
            max_slice_hits = max(max_slice_hits, hits)
    assert total_hits == len(SEEDS) + diff
    assert Fraction(max_slice_hits, 4) >= Fraction(1, 2) + Fraction(diff, 2 * len(SEEDS))


def run_instances():
    rng = Random(46598214)
    n_edges = n_guards = n_formulas = n_lists = 0
    modes = ('perfect', 'noisy', 'random', 'guard', 'constant')
    for round_index in range(42):
        keys = [rng.randrange(16) for _ in range(5)]
        list_modes = (modes[round_index % len(modes)], modes[(round_index + 1) % len(modes)])
        flags = set()
        profiles = []
        for mode in list_modes:
            for owners in OWNERS:
                pads = [mask_word(z, keys, owners) for z in SEEDS]
                reader = build_reader(rng, pads, mode)
                counts = [sum(reader[z][s ^ pads[z]] for z in SEEDS) for s in WORDS]
                local = set()
                for p, owner in enumerate(owners):
                    diff, s = max((counts[s] - counts[s ^ (1 << p)], s) for s in WORDS)
                    if Fraction(diff, len(SEEDS)) > 2 * EPS:
                        local.add(owner)
                        check_bit_prediction(keys, owners, reader, p, s, diff)
                        n_edges += 1
                flags.update(local)
                if mode == 'guard':
                    unsupported = set(WORDS) - {s for s, b in SHARES}
                    assert all(counts[s] == 0 for s in unsupported)
                    if Fraction(max(counts), len(SEEDS)) > 2 * EPS:
                        assert set(owners[:3]) <= local
                        n_guards += 1
                profiles.append((mode, owners, counts))

        for list_index, mode in enumerate(list_modes):
            total_success = Fraction(0)
            total_authorized = 0
            for _, owners, counts in profiles[3 * list_index: 3 * (list_index + 1)]:
                n_formulas += 1
                inside = sum((owner in flags) << p for p, owner in enumerate(owners))
                n_outside = 4 - inside.bit_count()
                def mean_on_face(s):
                    vals = [counts[t] for t in WORDS if not ((s ^ t) & inside)]
                    return Fraction(sum(vals), len(vals) * len(SEEDS))
                for s in WORDS:
                    assert abs(Fraction(counts[s], len(SEEDS)) - mean_on_face(s)) <= n_outside * EPS
                successes = [counts[s] if b else len(SEEDS) - counts[s] for s, b in SHARES]
                success = Fraction(sum(successes), len(SHARES) * len(SEEDS))
                if not authorized(flags, owners):
                    randomized = [mean_on_face(s) if b else 1 - mean_on_face(s) for s, b in SHARES]
                    assert sum(randomized) / len(randomized) == Fraction(1, 2)
                    assert success <= Fraction(1, 2) + n_outside * EPS
                if mode == 'perfect':
                    assert success == 1 and authorized(flags, owners)
                total_success += success
                total_authorized += authorized(flags, owners)
            gamma = total_success / len(OWNERS) - Fraction(1, 2)
            eps0 = 2 * 4 * EPS
            assert Fraction(total_authorized, len(OWNERS)) >= (2 * gamma - eps0) / (1 - eps0)
            n_lists += 1
    return n_edges, n_guards, n_formulas, n_lists


if __name__ == '__main__':
    print(f'{check_cube_lemma()} exhaustive three-cube face inequalities passed.')
    edges, guards, formulas, lists = run_instances()
    print(f'{edges} bounded-overlap edge predictors passed the exact success identity.')
    print(f'{guards} nonempty guard maxima exposed all three parity coordinates.')
    print(f'{formulas} formula accuracy inequalities and {lists} reader scores passed.')
~~~~~~~

</details>

<a id="src-round11-ordinary-check-pooled-lookup-py"></a>

<details>
<summary>round11/ordinary/check_pooled_lookup.py</summary>

<!-- master-source round11/ordinary/check_pooled_lookup.py cc8a1d401834a742cd09fb997804abbbad84d64004895fe3336f18e3224fa00c -->
~~~~~~~python
"""Verify the finite address and share identities of the pooled completion."""
from itertools import combinations, product


def dyadic(length):
    blocks = []
    start = 0
    for bits in reversed(range(length.bit_length())):
        if (length >> bits) & 1:
            assert start % (1 << bits) == 0
            blocks.append((start, bits))
            start += 1 << bits
    assert start == length
    return blocks


def packed_reads(memory, addresses):
    result = []
    blocks = dyadic(len(memory))
    for addr in addresses:
        if addr is None:
            result.append(0)
            continue
        values = [memory[base+(addr & ((1 << b)-1))]
                  for base,b in blocks if addr >> b == base >> b]
        assert len(values) == 1
        result.append(values[0])
    return result


def indices(size, seed):
    # Deliberately include the padded part of the local key's address cube.
    modulus = 1 << (size-1).bit_length()
    return (seed % modulus, (3*seed+1) % modulus)


def mask(key, seed):
    a,b = indices(len(key), seed)
    return (key[a] if a < len(key) else 0) ^ (key[b] if b < len(key) else 0)


def verify_memory():
    tests = 0
    for length in range(1, 258):
        # Binary address planes distinguish every data position.
        addresses = list(reversed(range(length))) + [None, 0, length-1]
        for bit in range(length.bit_length()):
            memory = [a >> bit & 1 for a in range(length)]
            assert packed_reads(memory, addresses) == [0 if a is None else memory[a] for a in addresses]
            tests += 1
    return tests


def verify_shares():
    tests = 0
    sizes = (2, 3, 4)
    for key_tape in range(1 << sum(sizes)):
        pos = 0
        keys = []
        for size in sizes:
            keys.append([(key_tape >> (pos+j)) & 1 for j in range(size)])
            pos += size
        for selector in range(1, 8):
            chosen = [i for i in range(3) if (selector >> i) & 1]
            offsets, memory = {}, []
            for i in chosen:
                offsets[i] = len(memory)
                memory.extend(keys[i])
            for i,j in combinations(range(3), 2):
                for rule in ("and","or"):
                    available = [p for p in (i,j) if p in chosen]
                    if (rule == "and" and len(available) != 2) or not available:
                        continue
                    owned = available if rule == "and" else available[:1]
                    for seed in range(4):
                        seeds = {i:seed, j:(seed+1)%4}
                        requests = []
                        for p in owned:
                            for a in indices(sizes[p], seeds[p]):
                                requests.append(offsets[p]+a if a < sizes[p] else None)
                        bits = packed_reads(memory, requests)
                        for b,t in product(range(2), repeat=2):
                            shares = (t, t ^ b) if rule == "and" else (b,b)
                            cipher = {p: s ^ mask(keys[p], seeds[p]) for p,s in zip((i,j), shares)}
                            recovered = 0
                            for ix,p in enumerate(owned):
                                recovered ^= cipher[p] ^ bits[2*ix] ^ bits[2*ix+1]
                            assert recovered == b
                            tests += 1
    return tests


if __name__ == "__main__":
    print(f"{verify_memory()} distinct memory-length/address-plane tests passed.")
    print(f"{verify_shares()} packed multi-read secret reconstructions passed.")
~~~~~~~

</details>

<a id="src-round11-ordinary-check-share-exposure-py"></a>

<details>
<summary>round11/ordinary/check_share_exposure.py</summary>

<!-- master-source round11/ordinary/check_share_exposure.py 5d7e1eaeaefd6c3d953f3b65a3bd9c694f6c92430f7726a91d7c12ae7eb044bc -->
~~~~~~~python
"""Check affine exposure/mandatory parties and the bounded-overlap recovery step."""

from collections import defaultdict
from random import Random


def dot(a, b):
    return (a & b).bit_count() & 1


def check_access():
    checked = nonlinear = 0
    for support_mask in range(1, 256):
        shares = [s for s in range(8) if support_mask & (1 << s)]
        checks = [a for a in range(8) if len({dot(s,a) for s in shares}) == 1]
        exposed = 0
        for alpha in checks:
            exposed |= alpha
        for recon in range(1, 8):
            if len({dot(s,recon) for s in shares}) != 2:
                continue
            authorized = []
            privacy = True
            for party_set in range(8):
                bins = defaultdict(list)
                for s in shares:
                    bins[s & party_set].append(dot(s,recon))
                if all(len(set(values)) == 1 for values in bins.values()):
                    # Lemma 4.5 requires linear reconstruction for every authorized set.
                    if not any(not (v & ~party_set) and all(dot(s,v) == dot(s,recon) for s in shares)
                               for v in range(8)):
                        privacy = False
                        break
                    authorized.append(party_set)
                else:
                    # Condition on uniformly random secret and within-label shares.
                    totals = [sum(dot(s,recon) == b for s in shares) for b in (0, 1)]
                    if any(values.count(0)*totals[1] != values.count(1)*totals[0]
                           for values in bins.values()):
                        privacy = False
                        break
            if not privacy:
                continue
            mandatory = 7
            for parties in authorized:
                mandatory &= parties
            assert exposed | mandatory in authorized
            for parties in authorized:
                for v in range(8):
                    if not (v & ~parties) and all(dot(s,v) == dot(s,recon) for s in shares):
                        assert not ((v ^ recon) & ~exposed)
            checked += 1
            if len(shares) * len(checks) != 8:
                nonlinear += 1
    return checked, nonlinear


DESIGN = ((0,1), (1,2), (2,3))


def projection(seed, coords):
    return sum(((seed >> pos) & 1) << k for k, pos in enumerate(coords))


def check_recovery():
    rng = Random(61923)
    checked = 0
    for _ in range(128):
        masks = [rng.randrange(16) for __ in DESIGN]
        # s0 XOR s1 XOR s2 = 0. Secret s2 is reconstructed by parties 0 and 1 jointly.
        shares = (0, 3, 5, 6)
        accepted = {}
        for z in range(16):
            pad = sum(((masks[i] >> projection(z, coords)) & 1) << i for i, coords in enumerate(DESIGN))
            honest = [s ^ pad for s in shares]
            accepted[z] = [xi for xi in honest if rng.randrange(6) == 0]
        honest_mass_count = sum(map(len, accepted.values()))
        for i, target in enumerate(DESIGN):
            outside = tuple(x for x in range(4) if x not in target)
            slices = [[z for z in range(16) if projection(z, outside) == fixed]
                      for fixed in range(4)]
            saved = max(slices, key=lambda sl: sum(bool(accepted[z]) for z in sl))
            hits = sum(bool(accepted[z]) for z in saved)
            assert hits * 16 >= honest_mass_count
            restricted = {}
            for j, coords in enumerate(DESIGN):
                if i == j:
                    continue
                overlap = tuple(k for k in coords if k in target)
                assert len(overlap) <= 1
                lut = {}
                for z in saved:
                    a = projection(z, overlap)
                    bit = (masks[j] >> projection(z, coords)) & 1
                    assert lut.get(a, bit) == bit
                    lut[a] = bit
                assert len(lut) <= 2
                restricted[j] = (overlap, lut)
            extracted = {}
            for z in saved:
                if not accepted[z]:
                    continue
                y = dot(7, accepted[z][0])
                for overlap, lut in restricted.values():
                    y ^= lut[projection(z, overlap)]
                x = projection(z, target)
                assert y == (masks[i] >> x) & 1
                extracted[x] = y
            scores = [sum(extracted.get(x, b) == (masks[i] >> x) & 1 for x in range(4)) for b in (0,1)]
            assert sum(scores) == 4 + hits
            checked += 1
    return checked


if __name__ == "__main__":
    schemes, nonaffine = check_access()
    print(f"{schemes} finite perfect-privacy/linear-reconstruction specifications passed; "
          f"{nonaffine} had non-affine support.")
    print(f"{check_recovery()} bounded-overlap mask extractions passed from partially observed fibers.")
~~~~~~~

</details>

<a id="src-round11-records-maskinfluence-lean"></a>

<details>
<summary>round11/records/MaskInfluence.lean</summary>

<!-- master-source round11/records/MaskInfluence.lean 49fffe0d131d516db2f405fdbafb920b360aca4c92f0c898738add3319381897 -->
~~~~~~~lean
import Std

/-! Finite arithmetic of the endpoint-recovery argument for encrypted records. -/
namespace MaskInfluence

def endpoint (x : Int) : List Int → Int
  | [] => x
  | y :: ys => endpoint y ys

def deltas (x : Int) : List Int → List Int
  | [] => []
  | y :: ys => (y-x) :: deltas y ys

theorem telescopes (x : Int) (ys : List Int) :
    (deltas x ys).sum = endpoint x ys - x := by
  induction ys generalizing x with
  | nil => simp [deltas, endpoint]
  | cons y ys ih =>
    simp only [deltas, endpoint, List.sum_cons, ih]
    omega

theorem some_step (ys : List Int) (x threshold : Int)
    (gap : (ys.length : Int)*threshold < endpoint x ys - x) :
    ∃ d ∈ deltas x ys, threshold < d := by
  induction ys generalizing x with
  | nil => simp [endpoint] at gap
  | cons y ys ih =>
    by_cases h : threshold < y-x
    · exact ⟨y-x, List.mem_cons_self, h⟩
    · simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul,
        Int.one_mul, endpoint] at gap
      obtain ⟨d, hd, high⟩ := ih y (by omega)
      exact ⟨d,List.mem_cons_of_mem _ hd,high⟩

structure Sample where
  pad : Bool
  zero : Bool
  one : Bool

def Sample.out (r : Sample) (c : Bool) : Bool := if c then r.one else r.zero
def success (r : Sample) (c : Bool) : Nat := (xor c (r.out c) == r.pad).toNat
def unflipped (r : Sample) : Nat := (r.out r.pad).toNat
def flipped (r : Sample) : Nat := (r.out (!r.pad)).toNat

theorem one_record (r : Sample) :
    success r false + success r true + unflipped r = 1 + flipped r := by
  obtain ⟨p, a, b⟩ := r
  cases p <;> cases a <;> cases b <;> rfl

theorem all_records (rs : List Sample) :
    (rs.map (success · false)).sum + (rs.map (success · true)).sum +
        (rs.map unflipped).sum = rs.length + (rs.map flipped).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h := one_record r
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem choose_ciphertext (rs : List Sample) :
    ∃ c : Bool, rs.length + (rs.map flipped).sum ≤
      2*(rs.map (success · c)).sum + (rs.map unflipped).sum := by
  have h := all_records rs
  by_cases best : (rs.map (success · false)).sum ≤ (rs.map (success · true)).sum
  · exact ⟨true, by omega⟩
  · exact ⟨false, by omega⟩

#print axioms telescopes
#print axioms some_step
#print axioms choose_ciphertext

end MaskInfluence
~~~~~~~

</details>

<a id="src-round11-records-check-image-completions-py"></a>

<details>
<summary>round11/records/check_image_completions.py</summary>

<!-- master-source round11/records/check_image_completions.py 9900a01004b80607e84d4209929f83c67d856ec5c8a2633cc5781586fffc3449 -->
~~~~~~~python
from itertools import combinations, product


def rules(arity):
    width = 1 << arity
    return [mask for mask in range(1 << width)
            if not (mask & 1) and mask >> (width - 1) & 1]


def bit(mask, i):
    return (mask >> i) & 1


def contexts(mask, arity):
    result = {}
    for v in range(arity):
        for p in range(1 << arity):
            if not bit(p, v) and bit(mask, p) != bit(mask, p | 1 << v):
                result[v] = p
                break
    return result


def check_ternary_rules():
    cases = 0
    for mask in rules(3):
        for v, p in contexts(mask, 3).items():
            sign = bit(mask, p)
            for bases, target, reads in product(range(8), range(2), range(1, 5)):
                zero_pads = bases if reads % 2 else 0
                varied_pad = target ^ ((reads - 1) % 2 and bit(bases, v))
                actual_pads = (zero_pads & ~(1 << v)) | (varied_pad << v)
                ct = (p ^ zero_pads) & ~(1 << v)
                ct |= (((reads - 1) % 2) * bit(bases, v)) << v
                answer = bit(mask, actual_pads ^ ct)
                assert answer ^ sign == target
                cases += 1
    return cases


def check_covers():
    edges = list(combinations(range(4), 2))
    available = [None, *rules(2)]
    support = {m: contexts(m, 2) for m in rules(2)}
    cases = 0
    for assignment in product(available, repeat=len(edges)):
        vertices = {e[i] for e, m in zip(edges, assignment) if m is not None
                    for i in support[m]}
        assert all(any(v in vertices for v in e)
                   for e, m in zip(edges, assignment) if m is not None)
        cases += 1
    return cases


def check_star():
    # Vertices 0,1,2 each form an edge with the largest vertex, anchor 3.
    reads = 0
    for key in range(256):
        for v, u, p in product(range(3), range(2), range(1, 5)):
            baseline = bit(key, 2 * v)
            pad = bit(key, 2 * v + u) ^ (((p - 1) % 2) * baseline)
            ciphertext = ((p - 1) % 2) * baseline
            native_answer = pad ^ ciphertext
            assert native_answer == bit(key, 2 * v + u)
            reads += 1
    return reads


def check_mask():
    cases = 0
    for mapping in product(range(8), repeat=4):
        image = set(mapping)
        for default, y in product(range(2), range(8)):
            unanimous = 1 ^ default
            # A valid consistency proof gives the unanimous bit on nonimages.
            observed = default if y in image else unanimous
            assert (observed != default) == (y not in image)
            zero_probe = default if y in image else 0
            one_probe = default if y in image else 1
            assert (zero_probe ^ one_probe) == (y not in image)
            cases += 1
    return cases


if __name__ == "__main__":
    print("three-input rules, raw-bit inversions", len(rules(3)), check_ternary_rules())
    print("graph and rule assignments", check_covers())
    print("star diagnostic reads", check_star())
    print("masked range decisions", check_mask())
~~~~~~~

</details>

<a id="src-round11-records-check-seed-dependent-py"></a>

<details>
<summary>round11/records/check_seed_dependent.py</summary>

<!-- master-source round11/records/check_seed_dependent.py 2d025e6398aa64f07ed8398b6a4219b86c45a70d1e4f48d99a540af4b13952b9 -->
~~~~~~~python
"""Check the telescope, the public-ciphertext predictor, and its coin fixing.

An entry may depend arbitrarily on every seed, ciphertext and public tape.
Only the accuracy used to invoke the conclusion is tested at unanimous pads.
"""

from itertools import product
from math import prod
from random import Random


def row_index(seeds, ciphertext, tape, choices, tapes):
    index = 0
    for seed in seeds:
        index = choices * index + seed
    return (index * (1 << len(seeds)) + ciphertext) * tapes + tape


class Probes:
    def __init__(self, pads, tapes):
        self.arity = len(pads)
        self.choices = len(pads[0])
        self.tapes = tapes
        all_seeds = list(product(range(self.choices), repeat=self.arity))
        self.samples = len(all_seeds) * tapes
        # Entries along the path 000 -> 001 -> 011 -> 111.
        self.path_masks = [0] * (self.arity + 1)
        self.contexts = []
        for i in range(self.arity):
            self.contexts.append({})
        for seeds in all_seeds:
            pad_word = sum(pads[i][seed] << i for i, seed in enumerate(seeds))
            for tape in range(tapes):
                for j in range(self.arity + 1):
                    plaintext = (1 << j) - 1
                    ciphertext = plaintext ^ pad_word
                    index = row_index(seeds, ciphertext, tape, self.choices, tapes)
                    self.path_masks[j] |= 1 << index
                for i in range(self.arity):
                    others = seeds[:i] + seeds[i + 1:]
                    # Other plaintexts are fixed: one below position i, zero above it.
                    other_ciphertexts = (pad_word ^ ((1 << i) - 1)) & ~(1 << i)
                    for public_bit in (0, 1):
                        ciphertext = other_ciphertexts | (public_bit << i)
                        index = row_index(seeds, ciphertext, tape, self.choices, tapes)
                        context = others, public_bit, tape
                        zero_rows, one_rows = self.contexts[i].get(context, (0, 0))
                        # pad_i is predicted by public_bit XOR the table's answer.
                        wanted_answer = pads[i][seeds[i]] ^ public_bit
                        if wanted_answer:
                            one_rows |= 1 << index
                        else:
                            zero_rows |= 1 << index
                        self.contexts[i][context] = zero_rows, one_rows

    def audit(self, table):
        successes = [(table & mask).bit_count() for mask in self.path_masks]
        derivatives = [right - left for left, right in zip(successes, successes[1:])]
        assert sum(derivatives) == successes[-1] - successes[0]
        chosen = max(range(self.arity), key=derivatives.__getitem__)
        derivative = derivatives[chosen]
        correct = [
            ((~table) & zero_rows).bit_count() + (table & one_rows).bit_count()
            for zero_rows, one_rows in self.contexts[chosen].values()
        ]
        assert sum(correct) == self.samples + derivative
        assert max(correct) * len(correct) >= sum(correct)
        # Check joint success on the two unanimous cases with an unbiased message.
        unanimous = self.samples - successes[0] + successes[-1]
        accurate = 4 * unanimous >= 3 * (2 * self.samples)
        if accurate:
            assert 2 * self.arity * derivative >= self.samples
            assert 4 * self.arity * max(correct) >= (2 * self.arity + 1) * self.choices
        return accurate, chosen, max(correct)


def exhaustive_two_endpoints():
    cases = accurate = 0
    winners = [0, 0]
    small_pads = list(product(range(2), repeat=2))
    for pads in product(small_pads, repeat=2):
        probes = Probes(pads, tapes=1)
        for table in range(1 << 16):
            passes, winner, _ = probes.audit(table)
            cases += 1
            if passes:
                accurate += 1
                winners[winner] += 1
    assert cases == 1_048_576 and accurate == 151_552
    assert all(winners)
    return cases, accurate, winners


def sampled_three_endpoints():
    rng = Random(107_291)
    trials = 500
    winners = [0, 0, 0]
    imperfect = 0
    for _ in range(trials):
        pads = [tuple(rng.randrange(2) for _ in range(4)) for _ in range(3)]
        probes = Probes(pads, tapes=2)
        row_count = prod(len(pad) for pad in pads) * 8 * probes.tapes
        table = rng.getrandbits(row_count)
        # Guarantee exactly 3/4 accuracy for the two unanimous messages together.
        # Divide all errors randomly across both labels, with no per-label promise.
        unanimous = probes.path_masks[0] | probes.path_masks[-1]
        positions = [j for j in range(row_count) if unanimous >> j & 1]
        table = (table & ~unanimous) | probes.path_masks[-1]
        for j in rng.sample(positions, len(positions) // 4):
            table ^= 1 << j
        passes, winner, best = probes.audit(table)
        assert passes
        winners[winner] += 1
        imperfect += best < probes.choices
    assert all(winners)
    return trials, winners, imperfect


def imperfect_fixing_examples():
    # The chosen endpoint reveals every bit except on exactly one seed.
    # No choice of other seeds, public ciphertext or tape repairs that seed.
    pads = [(0, 1, 1, 0), (1, 0, 1, 1), (1, 0, 0, 0)]
    probes = Probes(pads, tapes=2)
    for designated in range(3):
        table = 0
        for seeds, ciphertext, tape in product(product(range(4), repeat=3), range(8), range(2)):
            seed = seeds[designated]
            truth = ((ciphertext >> designated) & 1) ^ pads[designated][seed]
            answer = truth ^ (seed == 0)
            j = row_index(seeds, ciphertext, tape, choices=4, tapes=2)
            table |= answer << j
        assert probes.audit(table) == (True, designated, 3)
    return 3


if __name__ == "__main__":
    cases, accurate, winners = exhaustive_two_endpoints()
    print("two endpoints: tables/pads, accurate pairs, winners", cases, accurate, winners)
    trials, winners, imperfect = sampled_three_endpoints()
    print("three endpoints: trials, winners, imperfect best fixing", trials, winners, imperfect)
    print("chosen-slot examples with best fixing exactly 3/4", imperfect_fixing_examples())
~~~~~~~

</details>

<a id="src-round12-extractor-check-implicit-seed-py"></a>

<details>
<summary>round12/extractor/check_implicit_seed.py</summary>

<!-- master-source round12/extractor/check_implicit_seed.py c4eb70682bb694969f581a4bd9f3403a46ce319841d6597d7eff1d1b7fb19733 -->
~~~~~~~python
"""Run: python -B check_implicit_seed.py (standard library only)."""

from collections import Counter
from itertools import combinations, product
from math import comb


def field(m):
    return (1 << m) | (1 << (m // 2)) | 1


def mul(a, b, modulus):
    top = 1 << (modulus.bit_length() - 1)
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & top:
            a ^= modulus
    return out


def power(a, e, modulus):
    out = 1
    while e:
        if e & 1:
            out = mul(out, a, modulus)
        a = mul(a, a, modulus)
        e >>= 1
    return out


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a


def check_fields():
    for m in (2, 6, 18, 54):
        modulus = field(m)
        assert power(2, 1 << m, modulus) == 2
        for p in (2, 3):
            if m % p == 0:
                assert gcd(power(2, 1 << (m // p), modulus) ^ 2, modulus) == 1


def parity(a, b):
    return (a & b).bit_count() & 1


def sketch(x, n, d, alpha, modulus):
    e = [1] + [0] * d
    gamma = alpha
    for i in range(n):
        if (x >> i) & 1:
            for j in range(d, 0, -1):
                e[j] ^= mul(gamma, e[j - 1], modulus)
        gamma = mul(gamma, gamma, modulus)
    out = 0
    for value in e:
        out ^= value
    return out


def rank2_varieties(n):
    full = (1 << (1 << n)) - 1
    affine = [sum(parity(mask, (x << 1) | 1) << x for x in range(1 << n))
              for mask in range(1 << (n + 1))]
    tests = {full ^ ((a & b) ^ c) for a, b, c in product(affine, repeat=3)}
    sets = {full}
    for test in sorted(tests):
        sets |= {v & test for v in sets}
    return tests, sets


def run_tiny():
    n, m, d = 3, 6, 3
    q, modulus = 1 << m, field(m)
    table_freq = Counter()
    coefficient_freq = Counter()
    evaluations = 0
    for alpha in range(q):
        powers = [power(alpha, exponent, modulus) for exponent in range(1 << n)]
        for degree in range(d + 1):
            for x in range(1 << n):
                direct = 0
                for mask, value in enumerate(powers):
                    if mask & x == mask and mask.bit_count() <= degree:
                        direct ^= value
                assert sketch(x, n, degree, alpha, modulus) == direct
                evaluations += 1
        row_sketches = [sketch(x, n, d, alpha, modulus) for x in range(1 << n)]
        for beta in range(q):
            table = sum(parity(beta, row) << i for i, row in enumerate(row_sketches))
            coeff = sum(parity(beta, value) << i for i, value in enumerate(powers))
            table_freq[table] += 1
            coefficient_freq[coeff] += 1
    max_bias = 0
    for char in range(1, 1 << (1 << n)):
        numerator = sum((1 - 2 * parity(c, char)) * t for c, t in coefficient_freq.items())
        assert abs(numerator) <= q * ((1 << n) - 1)
        max_bias = max(max_bias, abs(numerator))
    tests, varieties = rank2_varieties(n)
    assert len(tests) == 128 and len(varieties) == 248
    all_large = [v for v in varieties if v.bit_count() >= 5]
    passing = 0
    for table, count in table_freq.items():
        good = all(16 * min((v & table).bit_count(), (v & ~table).bit_count())
                   >= v.bit_count() for v in all_large)
        assert good == (table.bit_count() == 4)
        passing += good * count
    assert 0 < passing < q * q
    print(f"{evaluations} dynamic programs matched explicit monomial evaluation.")
    print(f"All 255 coefficient characters checked; maximum bias {max_bias}/{q*q}.")
    print(f"{len(tests)} single zero sets, {len(varieties)} varieties, {len(all_large)} of size >=5.")
    print(f"{passing}/{q*q} tiny keys met the minority bound on all large varieties.")


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def check_rank():
    checked = 0
    n = 4
    for k in (1, 2, 3, 4):
        d = (k + 1) // 2
        monomials = [u for u in range(1 << n) if u.bit_count() <= d]
        rows = [sum(int((x & u) == u) << j for j, u in enumerate(monomials))
                for x in range(1 << n)]
        bound = sum(comb(k, j) for j in range(d + 1))
        minimum = min(rank(a) for a in combinations(rows, 1 << k))
        assert minimum == bound
        checked += comb(1 << n, 1 << k)
    print(f"Sharp sampled-degree Hilbert bound on all {checked} four-input power-size subsets.")


def concrete_parameters(n):
    K = (102 * n + 50 + 49) // 50
    L = 3 * (n + 1) * K
    r = 16 * (L + 2)
    s = 8 * r
    k = (s // 2).bit_length() - 1
    d = (k + 1) // 2
    m = 2
    while m < r + n:
        m *= 3
    assert s <= 1 << n and sum(comb(k, i) for i in range(d + 1)) >= r
    assert m < 3 * (n + r) and L + 3 - 3 * r // 16 == -2 * L - 3
    print(f"n={n}, K={K}, s={s}, d={d}, {2*m} key bits, failure <=2^(-{2*L+3}).")


if __name__ == "__main__":
    check_fields()
    run_tiny()
    check_rank()
    concrete_parameters(24)
~~~~~~~

</details>

<a id="src-round12-ordinary-check-canonical-columns-py"></a>

<details>
<summary>round12/ordinary/check_canonical_columns.py</summary>

<!-- master-source round12/ordinary/check_canonical_columns.py aab1b559a7856e167c3212b0d13d806361abfdf69abca69d1516fb6b86cdba96 -->
~~~~~~~python
"""Finite replays for the ordinary-table and hidden-wiring results. Standard library only."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def check_rom(words, b, low_bits, group_size):
    # Every integer is one wire, represented by its truth-table bit mask.
    high_count = 1 << (b - low_bits)
    low_count = 1 << low_bits
    low_mins = [sum(1 << x for x in range(1 << b) if x % low_count == z) for z in range(low_count)]
    high_mins = [sum(1 << x for x in range(1 << b) if x // low_count == y) for y in range(high_count)]
    blocks = []
    for start in range(0, low_count, group_size):
        end = min(start + group_size, low_count)
        dictionary = [0]
        for pos in range(start, end):
            dictionary += [entry | low_mins[pos] for entry in dictionary]
        blocks.append((start, end, dictionary))
    for word in words:
        output = 0
        for y, selected in enumerate(high_mins):
            subtable = 0
            for start, end, dictionary in blocks:
                offset = y * low_count + start
                digit = (word >> offset) & ((1 << (end-start))-1)
                subtable |= dictionary[digit]
            output |= subtable & selected
        assert output == word


def all_affine_maps():
    return [[c ^ (a if i & 1 else 0) ^ (b if i & 2 else 0) for i in range(4)]
            for a, b, c in product(range(8), repeat=3)]


def check_affine_cover():
    maps = all_affine_maps()
    for i in range(4):
        for j in range(i):
            assert set(Counter((h[i], h[j]) for h in maps).values()) == {8}
    checked = 0
    for mask in range(256):
        size = mask.bit_count()
        if size < 4:
            continue
        missing = sum(not any((mask >> cell) & 1 for cell in h) for h in maps)
        assert Fraction(missing, len(maps)) <= Fraction(8, 4 * size)
        checked += 1
    return checked


def check_group():
    p, modulus, g = 5, 11, 3
    assert len({pow(g, a, modulus) for a in range(p)}) == p
    cases = 0
    for a, b, c in product(range(p), repeat=3):
        counts = Counter()
        for x, y in product(range(p), repeat=2):
            first = (pow(g, x, modulus) * pow(pow(g, a, modulus), y, modulus)) % modulus
            second = (pow(pow(g, b, modulus), x, modulus) * pow(pow(g, c, modulus), y, modulus)) % modulus
            counts[first, second] += 1
            if c == a * b % p:
                t = (x + a*y) % p
                assert (first, second) == (pow(g, t, modulus), pow(pow(g, b, modulus), t, modulus))
        assert len(counts) == (p if c == a * b % p else p * p)
        assert len(set(counts.values())) == 1
        cases += 1
    return cases


def binary_rank(rows):
    pivots = {}
    for w in rows:
        while w:
            k = w.bit_length() - 1
            if k not in pivots:
                pivots[k] = w
                break
            w ^= pivots[k]
    return len(pivots)


def check_rank():
    for rows in product(range(8), repeat=3):
        cols = [sum(((row & key).bit_count() % 2) << j for j, row in enumerate(rows)) for key in range(8)]
        tables = Counter(product(cols, repeat=2))
        assert len(tables) == 1 << (2 * binary_rank(rows))
        assert len(set(tables.values())) == 1
    return 512


def check_lists(rng):
    checked = 0
    options = (set(), {0}, {1})
    for table in product(range(2), repeat=4):
        col = Fraction(sum(c*c for c in Counter(table).values()), 16)
        for l0 in product(options, repeat=2):
            for l1 in product(options, repeat=2):
                p = Fraction(sum(t in l0[i & 1] and t in l1[i >> 1] for i, t in enumerate(table)), 4)
                assert col >= p ** 3
                checked += 1
    triangle = ((0,1), (1,2), (2,0))
    for _ in range(400):
        table = [rng.randrange(4) for _ in range(8)]
        cols = Fraction(sum(c*c for c in Counter(table).values()), 64)
        lists = [[{x for x in range(4) if rng.randrange(2)} for _ in range(4)] for _ in range(3)]
        sizes = [max(1, max(map(len, item))) for item in lists]
        def value(tape, coords):
            return ((tape >> coords[0]) & 1) | (((tape >> coords[1]) & 1) << 1)
        p = Fraction(sum(all(t in lists[j][value(i, pos)] for j, pos in enumerate(triangle))
                         for i, t in enumerate(table)), 8)
        assert cols * sizes[0] * sizes[1] * sizes[2] >= p ** 4
        # The first two views share one linear coordinate. Their private bits are independent.
        p2 = Fraction(sum(t in lists[0][value(i, triangle[0])] and t in lists[1][value(i, triangle[1])]
                          for i, t in enumerate(table)), 8)
        assert 2 * cols * sizes[0] * sizes[1] >= p2 ** 3
        checked += 2
    return checked


if __name__ == '__main__':
    rng = Random(73292)
    for pair in product(range(16), repeat=2):
        check_rom(pair, 2, 1, 1)
    for _ in range(128):
        check_rom([rng.getrandbits(32) for _ in range(7)], 5, 3, 3)
    print('384 shared-address multi-output ROMs matched all outputs.')
    print(f'{check_affine_cover()} affine preimage hitting bounds passed, with pairwise independence checked.')
    print(f'{check_group()} discrete-log matrix triples passed complete column and decoder checks.')
    print(f'{check_rank()} binary matrices passed the two-layer rank and uniformity counts.')
    print(f'{check_lists(rng)} disjoint, overlapping, or common-linear-view collision bounds passed.')
~~~~~~~

</details>

<a id="src-round12-records-check-global-seed-py"></a>

<details>
<summary>round12/records/check_global_seed.py</summary>

<!-- master-source round12/records/check_global_seed.py 56a62ac1c645dbb244ab1cd2d5251ec3c4ab9e58379e2d2decbc2e4857583a1d -->
~~~~~~~python
from itertools import combinations, product

dictionary = range(4)
easy_sets = [frozenset(pair) for pair in combinations(dictionary, 2)]
tuples = list(product(dictionary, repeat=4))
events = {easy: {i for i, words in enumerate(tuples) if set(words) <= easy}
          for easy in easy_sets}
families = tests = max_bad = 0
for easy in product(easy_sets, repeat=3):
    for source_mask in range(8):
        no_inputs = [x for x in range(3) if source_mask >> x & 1]
        failed = set().union(*(events[easy[x]] for x in no_inputs))
        for i, words in enumerate(tuples):
            witness_exists = any(all(word in easy[x] for word in words)
                                 for x in no_inputs)
            assert witness_exists == (i in failed)
        # Each NO input obstructs (2/4)^4 of the 256 choices.
        assert 16 * len(failed) <= len(no_inputs) * len(tuples)
        max_bad = max(max_bad, len(failed))
        families += 1
        tests += len(tuples)
print("families, tuple tests, maximum globally bad tuples out of 256")
print(families, tests, max_bad)
~~~~~~~

</details>
