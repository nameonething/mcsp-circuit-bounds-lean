[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `round10/`

- [`round10/VeroneseTransfer.lean`](#src-round10-veronesetransfer-lean)
- [`round10/extractor/check_block_combiners.py`](#src-round10-extractor-check-block-combiners-py)
- [`round10/extractor/check_field_curves.py`](#src-round10-extractor-check-field-curves-py)
- [`round10/extractor/check_sidon_patch.py`](#src-round10-extractor-check-sidon-patch-py)
- [`round10/ordinary/check_dual_swap.py`](#src-round10-ordinary-check-dual-swap-py)
- [`round10/records/check_isolation_and_coins.py`](#src-round10-records-check-isolation-and-coins-py)
- [`round10/weighted_swap.py`](#src-round10-weighted-swap-py)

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
