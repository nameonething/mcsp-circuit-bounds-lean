[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `round11/`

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
