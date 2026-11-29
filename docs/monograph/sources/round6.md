[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `round6/`

- [`round6/algebra/CutoffAlgebra.audit.txt`](#src-round6-algebra-cutoffalgebra-audit-txt)
- [`round6/algebra/CutoffAlgebra.lean`](#src-round6-algebra-cutoffalgebra-lean)
- [`round6/canonical/canonical_orbit.py`](#src-round6-canonical-canonical-orbit-py)
- [`round6/canonical/check_canonical_orbit.py`](#src-round6-canonical-check-canonical-orbit-py)

<a id="src-round6-algebra-cutoffalgebra-audit-txt"></a>

<details>
<summary>round6/algebra/CutoffAlgebra.audit.txt</summary>

<!-- master-source round6/algebra/CutoffAlgebra.audit.txt 3b3f13dc28885100ca0a7812eb6d312f3e9ab18d0e707ed6cda89862804e9ec3 -->
~~~~~~~text
﻿Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
lake env lean ../../round6/algebra/CutoffAlgebra.lean
'CutoffAlgebra.powTwo_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.factor_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.supportProduct_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.localBlock_invariant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.envelope_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.Coefficients.eval_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.Coefficients.completed_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.weightedSum_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.packed_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.native_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.canonical_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.exponent_lt' depends on axioms: [propext, Quot.sound]
'CutoffAlgebra.exponent_injective_at_width' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.different_supports_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.choice_exists' depends on axioms: [propext, Quot.sound]
'CutoffAlgebra.exponent_positive' depends on axioms: [propext, Quot.sound]
'CutoffAlgebra.exponents_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.expanded_supports_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.supportProduct_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit status 0
~~~~~~~

</details>

<a id="src-round6-algebra-cutoffalgebra-lean"></a>

<details>
<summary>round6/algebra/CutoffAlgebra.lean</summary>

<!-- master-source round6/algebra/CutoffAlgebra.lean 777374096d4ae55f6a96c1e912a256336c7ffa7b560efaafedadf4338ed8ebe9 -->
~~~~~~~lean
import Std

/-!
Algebraic identities for the native and canonical signed-orbit cutoffs.
The coefficient ring, its operations, the commutative ring laws and the
characteristic-two assumption are parameters. No field inverse is needed.
-/

namespace CutoffAlgebra

open Lean.Grind

variable {R : Type u} [CommRing R] [IsCharP R 2]

/-- Invariance under translation by the multiplicative identity. -/
def Invariant (F : R → R) : Prop := ∀ x, F (x + 1) = F x

/-- Frobenius additivity, using repeated squaring with ordinary natural powers. -/
theorem powTwo_add (j : Nat) (x y : R) :
    (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  induction j with
  | zero => simp only [Nat.pow_zero, Semiring.pow_one]
  | succ j ih =>
    have split : (2 : Nat) ^ (j + 1) = 2 ^ j + 2 ^ j := by
      rw [Nat.pow_succ]
      omega
    simp only [split, Semiring.pow_add, ih]
    grind

theorem powTwo_shift (j : Nat) (x : R) :
    (x + 1) ^ (2 ^ j) = x ^ (2 ^ j) + 1 := by
  rw [powTwo_add, Semiring.one_pow]

private theorem fourPower (j : Nat) : 4 ^ j = 2 ^ (2 * j) := by
  rw [Nat.pow_mul]

private theorem twiceFourPower (j : Nat) : 2 * 4 ^ j = 2 ^ (2 * j + 1) := by
  rw [Nat.pow_succ, ← fourPower, Nat.mul_comm]

/-- A selected base-four position contributes either its low or its high monomial. -/
def factor (j : Nat) (x : R) : R := x ^ (4 ^ j) + x ^ (2 * 4 ^ j)

theorem factor_invariant (j : Nat) : Invariant (factor (R := R) j) := by
  intro x
  unfold factor
  rw [twiceFourPower j, fourPower j, powTwo_shift, powTwo_shift]
  grind

/-- The product over the selected base-four positions, including the empty product. -/
def supportProduct : List Nat → R → R
  | [], _ => 1
  | j :: rest, x => factor j x * supportProduct rest x

theorem supportProduct_invariant (positions : List Nat) :
    Invariant (supportProduct (R := R) positions) := by
  induction positions with
  | nil => intro x; rfl
  | cons j rest ih =>
    intro x
    simp only [supportProduct, factor_invariant j x, ih x]

/-- Translation of the local polynomial on its first three field words and an
arbitrary choice of the correction word at coefficient 4. -/
def localBlock (a b c e x : R) : R := a + b*x + c*x^2 + e*x^4

theorem localBlock_shift (a b c e x : R) :
    localBlock a b c e (x + 1) = localBlock a b c e x + (b + c + e) := by
  simp only [localBlock]
  grind

theorem localBlock_invariant_iff (a b c e : R) :
    Invariant (localBlock a b c e) ↔ e = b + c := by
  constructor
  · intro h
    have h0 := h 0
    rw [localBlock_shift] at h0
    grind
  · intro h x
    rw [localBlock_shift, h]
    grind

def correctedBlock (a b c : R) : R → R := localBlock a b c (b + c)

theorem correctedBlock_invariant (a b c : R) :
    Invariant (correctedBlock a b c) :=
  (localBlock_invariant_iff a b c (b + c)).2 rfl

/-- The same block with its first coefficient toggled by the pin difference. -/
theorem correctedBlock_pin (a b c r x : R) :
    correctedBlock (a + r) b c x = correctedBlock a b c x + r := by
  simp only [correctedBlock, localBlock]
  grind

/-- Q is arbitrary, and the exponent on the envelope is a power of two. -/
def envelope (Q : R → R) (p : Nat) (x : R) : R :=
  Q x + x ^ (2 ^ p) * (Q x + Q (x + 1))

theorem envelope_invariant (Q : R → R) (p : Nat) :
    Invariant (envelope Q p) := by
  intro x
  have twice : x + 1 + 1 = x := by grind
  simp only [envelope, twice, powTwo_shift]
  grind

/-- A tree of height h holds the 2^h consecutive coefficients of a polynomial.
The left subtree holds the low half and the right subtree the high half. -/
inductive Coefficients (R : Type u) : Nat → Type u where
  | leaf : R → Coefficients R 0
  | join {h : Nat} : Coefficients R h → Coefficients R h → Coefficients R (h + 1)

namespace Coefficients

def eval {h : Nat} : Coefficients R h → R → R
  | .leaf c, _ => c
  | @join _ k lo hi, x => lo.eval x + x ^ (2 ^ k) * hi.eval x

def add {h : Nat} : Coefficients R h → Coefficients R h → Coefficients R h
  | .leaf a, .leaf b => .leaf (a + b)
  | .join l₁ h₁, .join l₂ h₂ => .join (add l₁ l₂) (add h₁ h₂)

theorem eval_add {h : Nat} (a b : Coefficients R h) (x : R) :
    (a.add b).eval x = a.eval x + b.eval x := by
  induction a with
  | leaf a => cases b; rfl
  | join lo hi hl hr =>
    cases b with
    | join lo' hi' =>
      simp only [add, eval, hl, hr]
      grind

/-- Recursive coefficient transform for X -> X+1. After transforming both
halves, add the high half entrywise to the low half. -/
def translate {h : Nat} : Coefficients R h → Coefficients R h
  | .leaf c => .leaf c
  | .join lo hi =>
    let high := translate hi
    .join ((translate lo).add high) high

theorem eval_translate {h : Nat} (a : Coefficients R h) (x : R) :
    a.translate.eval x = a.eval (x + 1) := by
  induction a with
  | leaf c => rfl
  | join lo hi hl hr =>
    simp only [translate, eval, eval_add, hl, hr, powTwo_shift]
    grind

/-- Complete a low coefficient block by the high block Q + translate(Q). -/
def completed {h : Nat} (a : Coefficients R h) : Coefficients R (h + 1) :=
  .join a (a.add a.translate)

theorem eval_completed {h : Nat} (a : Coefficients R h) (x : R) :
    a.completed.eval x = envelope a.eval h x := by
  simp only [completed, eval, eval_add, eval_translate, envelope]

theorem completed_invariant {h : Nat} (a : Coefficients R h) : Invariant a.completed.eval := by
  intro x
  rw [eval_completed, eval_completed, envelope_invariant a.eval h x]

end Coefficients

/-- A product may be weighted by a constant clause word or by the invariant
local coefficient polynomial of a canonical clause block. -/
structure Term (R : Type u) [CommRing R] where
  weight : R → R
  positions : List Nat
  weight_invariant : Invariant weight

def Term.constant (a : R) (positions : List Nat) : Term R :=
  ⟨fun _ => a, positions, fun _ => rfl⟩

def Term.corrected (a b c : R) (positions : List Nat) : Term R :=
  ⟨correctedBlock a b c, positions, correctedBlock_invariant a b c⟩

/-- Block stride is \(2^{blockLog}\). The native construction takes blockLog = 0. -/
def weightedSum (blockLog : Nat) : List (Term R) → R → R
  | [], _ => 0
  | t :: rest, x =>
    t.weight x * supportProduct t.positions (x ^ (2 ^ blockLog)) +
    weightedSum blockLog rest x

theorem weightedSum_invariant (blockLog : Nat) (terms : List (Term R)) :
    Invariant (weightedSum blockLog terms) := by
  induction terms with
  | nil => intro x; rfl
  | cons t rest ih =>
    intro x
    simp only [weightedSum, t.weight_invariant x, powTwo_shift,
      supportProduct_invariant t.positions (x ^ (2 ^ blockLog)), ih x]

/-- Append the switch monomial with coefficient r. -/
def packed (base : R → R) (blockLog switchLog : Nat) (ts : List (Term R)) (r x : R) : R :=
  base x + weightedSum blockLog ts x + r * x ^ (2 ^ switchLog)

theorem packed_shift (base : R → R) (hbase : Invariant base)
    (blockLog switchLog : Nat) (ts : List (Term R)) (r x : R) :
    packed base blockLog switchLog ts r (x + 1) =
      packed base blockLog switchLog ts r x + r := by
  simp only [packed, hbase x, weightedSum_invariant blockLog ts x, powTwo_shift]
  grind

/-- In the native pair the two pins differ by r. Its switch exponent is 4^d. -/
theorem native_pair (pin r x : R) (d : Nat) (ts : List (Term R)) :
    packed (fun _ => pin + r) 0 (2*d) ts r x =
      packed (fun _ => pin) 0 (2*d) ts r (x + 1) := by
  rw [packed_shift (fun _ => pin) (fun _ => rfl)]
  simp only [packed]
  grind

/-- The canonical base contains the naming envelope and the corrected pin block. -/
def canonicalBase (Q : R → R) (p : Nat) (a b c x : R) : R :=
  envelope Q p x + correctedBlock a b c x

theorem canonicalBase_invariant (Q : R → R) (p : Nat) (a b c : R) :
    Invariant (canonicalBase Q p a b c) := by
  intro x
  simp only [canonicalBase, envelope_invariant Q p x, correctedBlock_invariant a b c x]

/-- Equality of the canonical fields at translated arguments. Its switch exponent
may be any power of two, in particular the block stride times 4^d. -/
theorem canonical_pair (Q : R → R) (p blockLog switchLog : Nat)
    (ts : List (Term R)) (a b c r x : R) :
    packed (canonicalBase Q p (a + r) b c) blockLog switchLog ts r x =
      packed (canonicalBase Q p a b c) blockLog switchLog ts r (x + 1) := by
  rw [packed_shift _ (canonicalBase_invariant Q p a b c)]
  simp only [packed, canonicalBase, correctedBlock_pin]
  grind

/-! Ordinary integer exponents, independent of field evaluation. A digit word of
fixed width records the monomial chosen in each factor, least significant first. -/

inductive Digit where
  | absent | low | high
deriving DecidableEq

def Digit.value : Digit → Nat
  | .absent => 0
  | .low => 1
  | .high => 2

def Digit.selected : Digit → Bool
  | .absent => false
  | .low | .high => true

def exponent : List Digit → Nat
  | [] => 0
  | d :: ds => d.value + 4 * exponent ds

theorem exponent_lt (ds : List Digit) : exponent ds < 4 ^ ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    simp only [exponent, List.length_cons, Nat.pow_succ]
    cases d <;> simp only [Digit.value] <;> omega

theorem exponent_injective_at_width (a b : List Digit) (hwidth : a.length = b.length)
    (hvalue : exponent a = exponent b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons v vs => simp at hwidth
  | cons u us ih =>
    cases b with
    | nil => simp at hwidth
    | cons v vs =>
      simp only [exponent] at hvalue
      have huv : u = v := by
        cases u <;> cases v <;> simp_all only [Digit.value] <;> omega
      subst v
      have htail : exponent us = exponent vs := by omega
      have hlen : us.length = vs.length := by simpa using hwidth
      rw [ih vs hlen htail]

theorem different_supports_disjoint (a b : List Digit) (hwidth : a.length = b.length)
    (hs : a.map Digit.selected ≠ b.map Digit.selected) : exponent a ≠ exponent b :=
  fun h => hs (congrArg (List.map Digit.selected) (exponent_injective_at_width a b hwidth h))

/-- Every selected position contributes a choice of digits 1 and 2. -/
def digitChoices : List Bool → List (List Digit)
  | [] => [[]]
  | false :: bs => (digitChoices bs).map (Digit.absent :: ·)
  | true :: bs =>
    (digitChoices bs).map (Digit.low :: ·) ++ (digitChoices bs).map (Digit.high :: ·)

theorem digitChoices_selected {ds : List Digit} {mask : List Bool}
    (h : ds ∈ digitChoices mask) : ds.map Digit.selected = mask := by
  induction mask generalizing ds with
  | nil =>
    simp only [digitChoices, List.mem_cons, List.not_mem_nil, or_false] at h
    subst ds
    rfl
  | cons bit mask ih =>
    cases bit with
    | false =>
      obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp h
      simp only [List.map_cons, Digit.selected, ih hz]
    | true =>
      rcases List.mem_append.mp h with hl | hr
      · obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hl
        simp only [List.map_cons, Digit.selected, ih hz]
      · obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hr
        simp only [List.map_cons, Digit.selected, ih hz]

theorem choice_exists (mask : List Bool) : ∃ ds, ds ∈ digitChoices mask := by
  induction mask with
  | nil => exact ⟨[], by simp [digitChoices]⟩
  | cons b mask ih =>
    obtain ⟨ds, h⟩ := ih
    cases b with
    | false => exact ⟨_, List.mem_map.mpr ⟨ds, h, rfl⟩⟩
    | true => exact ⟨_, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨ds, h, rfl⟩))⟩

theorem exponent_positive (ds : List Digit) (h : true ∈ ds.map Digit.selected) : 0 < exponent ds := by
  induction ds with
  | nil => simp at h
  | cons d ds ih =>
    cases d with
    | absent =>
      have htail : true ∈ ds.map Digit.selected := by simpa [Digit.selected] using h
      have hpos := ih htail
      simp only [exponent, Digit.value]
      omega
    | low => simp only [exponent, Digit.value]; omega
    | high => simp only [exponent, Digit.value]; omega

private theorem consMap_nodup (d : Digit) {ws : List (List Digit)} (h : ws.Nodup) :
    (ws.map (d :: ·)).Nodup :=
  List.pairwise_map.mpr (h.imp (fun hne heq => hne (List.cons.inj heq).2))

private theorem digitChoices_nodup (mask : List Bool) : (digitChoices mask).Nodup := by
  induction mask with
  | nil => simp [digitChoices]
  | cons bit mask ih =>
    cases bit with
    | false => exact consMap_nodup .absent ih
    | true =>
      refine List.nodup_append.mpr ⟨consMap_nodup .low ih, consMap_nodup .high ih, ?_⟩
      intro u hu v hv huv
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      cases huv

/-- The monomials in one product all occur with coefficient one before weighting. -/
theorem exponents_nodup (mask : List Bool) : ((digitChoices mask).map exponent).Nodup := by
  apply List.pairwise_map.mpr
  apply (digitChoices_nodup mask).imp_of_mem
  intro a b ha hb hab heq
  apply hab
  apply exponent_injective_at_width a b _ heq
  simpa using congrArg List.length ((digitChoices_selected ha).trans (digitChoices_selected hb).symm)

/-- Distinct masks of common width have disjoint formal monomial support. -/
theorem expanded_supports_disjoint {u v : List Bool} (hwidth : u.length = v.length)
    (hne : u ≠ v) {e : Nat} (hu : e ∈ (digitChoices u).map exponent) :
    e ∉ (digitChoices v).map exponent := by
  intro hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  obtain ⟨b, hb, heq⟩ := List.mem_map.mp hv
  have hva := digitChoices_selected ha
  have hvb := digitChoices_selected hb
  have hab : a.length = b.length := by
    simpa using (congrArg List.length hva).trans (hwidth.trans (congrArg List.length hvb).symm)
  have hab' := exponent_injective_at_width a b hab heq.symm
  exact hne (hva.symm.trans ((congrArg (List.map Digit.selected) hab').trans hvb))

/-- Read a selection mask in least-significant first order. -/
def selectedPositions (start : Nat) : List Bool → List Nat
  | [] => []
  | false :: bs => selectedPositions (start + 1) bs
  | true :: bs => start :: selectedPositions (start + 1) bs

/-- Evaluate the formal monomial sum after shifting its base-four positions. -/
def digitSum (start : Nat) : List (List Digit) → R → R
  | [], _ => 0
  | word :: rest, x => x ^ (4 ^ start * exponent word) + digitSum start rest x

private theorem digitSum_append (start : Nat) (u v : List (List Digit)) (x : R) :
    digitSum start (u ++ v) x = digitSum start u x + digitSum start v x := by
  induction u with
  | nil => simp only [List.nil_append, digitSum]; grind
  | cons a u ih => simp only [List.cons_append, digitSum, ih]; grind

private theorem digitSum_prepend (start : Nat) (d : Digit) (ws : List (List Digit)) (x : R) :
    digitSum start (ws.map (d :: ·)) x =
      x ^ (4 ^ start * d.value) * digitSum (start + 1) ws x := by
  induction ws with
  | nil => simp only [List.map_nil, digitSum]; grind
  | cons w ws ih =>
    have split : 4 ^ start * exponent (d :: w) =
        4 ^ start * d.value + 4 ^ (start + 1) * exponent w := by
      simp only [exponent, Nat.mul_add, Nat.pow_succ, Nat.mul_assoc]
    simp only [List.map_cons, digitSum, split, Semiring.pow_add, ih]
    grind

/-- Evaluating the actual selected product equals evaluation of its base-four expansion. -/
theorem supportProduct_expansion (start : Nat) (mask : List Bool) (x : R) :
    supportProduct (selectedPositions start mask) x = digitSum start (digitChoices mask) x := by
  induction mask generalizing start with
  | nil =>
    simp only [selectedPositions, supportProduct, digitChoices, digitSum, exponent, Nat.mul_zero,
      Semiring.pow_zero, AddCommMonoid.add_zero]
  | cons bit mask ih =>
    cases bit with
    | false =>
      simp only [selectedPositions, digitChoices, digitSum_prepend, Digit.value, Nat.mul_zero,
        Semiring.pow_zero, Semiring.one_mul, ih]
    | true =>
      simp only [selectedPositions, supportProduct, digitChoices, digitSum_append, digitSum_prepend,
        Digit.value, Nat.mul_one, ih, factor]
      rw [Nat.mul_comm (4 ^ start) 2]
      grind

#print axioms powTwo_add
#print axioms factor_invariant
#print axioms supportProduct_invariant
#print axioms localBlock_invariant_iff
#print axioms envelope_invariant
#print axioms Coefficients.eval_translate
#print axioms Coefficients.completed_invariant
#print axioms weightedSum_invariant
#print axioms packed_shift
#print axioms native_pair
#print axioms canonical_pair
#print axioms exponent_lt
#print axioms exponent_injective_at_width
#print axioms different_supports_disjoint
#print axioms choice_exists
#print axioms exponent_positive
#print axioms exponents_nodup
#print axioms expanded_supports_disjoint
#print axioms supportProduct_expansion

end CutoffAlgebra
~~~~~~~

</details>

<a id="src-round6-canonical-canonical-orbit-py"></a>

<details>
<summary>round6/canonical/canonical_orbit.py</summary>

<!-- master-source round6/canonical/canonical_orbit.py af4bfce20284b504916a1b8e1fd625e99849c8f4e88f1924c8f967ca83c9f9fb -->
~~~~~~~python
"""Construct two canonical 3-CNFs whose native RS-Hadamard targets differ by one input flip."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json


@dataclass(frozen=True)
class Layout:
    B: int

    @property
    def L(self):
        return 3 * self.B

    @property
    def w(self):
        return self.L - 1

    @property
    def h(self):
        return self.L + 3

    @property
    def M(self):
        return 1 << self.w

    @property
    def P(self):
        return 2 * self.M

    @property
    def names(self):
        # First two literals per clause, excluding the one intersecting the last word.
        return tuple(i for i in range(self.B - 1) if i % 3 != 2)

    @property
    def guards(self):
        return tuple(divmod(i * self.L + bit, self.h)
                     for i in range(2, self.B + 1, 3) for bit in (0, self.w))


def controlled_core(left, right):
    """Use real even labels for selector, false wire, source variables and split variables."""
    core = [(-2, -2, -2)]
    fresh = 4
    for formula, guard in ((left, -4), (right, 4)):
        formula = [tuple(c) for c in formula]
        if any(len(c) > 3 or any(type(x) is not int or x == 0 for x in c) for c in formula):
            raise ValueError("Expected clauses of at most three nonzero signed integers.")
        labels = {}
        for name in sorted({abs(lit) for clause in formula for lit in clause}):
            fresh += 2
            labels[name] = fresh
        for clause in formula:
            guarded = (guard, *(labels[abs(lit)] * (1 if lit > 0 else -1) for lit in clause))
            if len(guarded) <= 3:
                core.append(guarded + (guarded[-1],) * (3 - len(guarded)))
            else:
                fresh += 2
                core.extend(((guarded[0], guarded[1], fresh), (-fresh, guarded[2], guarded[3])))
    return tuple(core), fresh


def select_layout(count, largest_label):
    switch = 1 << (2 * count.bit_length())
    B = 8
    while True:
        layout = Layout(B)
        if layout.M >= largest_label and B * (switch + 1) <= layout.P // 8:
            return layout, switch
        B *= 4


def pack_literals(literals, layout):
    return sum(((abs(lit) - 1) | ((lit < 0) << layout.w)) << (i * layout.L)
               for i, lit in enumerate(literals))


def split_words(value, layout):
    mask = (1 << layout.h) - 1
    return [(value >> (i * layout.h)) & mask for i in range(layout.B)]


def unpack_block(words, layout):
    packed = sum(word << (j * layout.h) for j, word in enumerate(words))
    literals = []
    for i in range(layout.B + 1):
        raw = packed >> (i * layout.L)
        name = (raw & (layout.M - 1)) + 1
        literals.append(-name if (raw >> layout.w) & 1 else name)
    return list(zip(literals[::3], literals[1::3], literals[2::3]))


def subset_transform(words):
    """In-place coefficient transformation for X -> X+1 for a power-of-two length."""
    assert len(words) > 0 and len(words) & (len(words) - 1) == 0
    stride = 1
    while stride < len(words):
        for start in range(0, len(words), 2 * stride):
            for i in range(start, start + stride):
                words[i] ^= words[i + stride]
        stride *= 2


def naming_block(labels, layout):
    if len(labels) > len(layout.names) or any(not 1 <= label <= layout.M for label in labels):
        raise ValueError("Too many names or a name outside the chosen arity.")
    raw = sum((label - 1) << (slot * layout.L) for slot, label in zip(layout.names, labels))
    block = split_words(raw, layout)
    transformed = block.copy()
    subset_transform(transformed)
    for j, lane in layout.guards:
        block[-1] |= transformed[j] & (1 << lane)
    return block


def clause_block(clause, layout):
    words = split_words(pack_literals(clause, layout), layout)
    words[4] = words[1] ^ words[2]
    return words


def support(index):
    result = [0]
    power = 1
    while index:
        if index & 1:
            result = [i + delta for i in result for delta in (power, 2 * power)]
        power *= 4
        index >>= 1
    return result


@dataclass(frozen=True)
class CanonicalPair:
    layout: Layout
    core: tuple
    switch: int  # Index in units of B coefficients.

    def core_blocks(self, side):
        if side not in (0, 1):
            raise ValueError("Select side 0 or 1.")
        layout = self.layout
        pin = (4 if side == 0 else -4, 2, 2)
        blocks = {0: clause_block(pin, layout)}
        blocks[self.switch] = [1 << layout.w, *([0] * (layout.B - 1))]
        for i, clause in enumerate(self.core, 1):
            block = clause_block(clause, layout)
            for j in support(i):
                assert 0 < j < self.switch and j not in blocks
                blocks[j] = block
        return blocks

    def dense_coefficients(self, side):
        """Polynomial-size reference materializer. Use the compact recipe for large arities."""
        layout = self.layout
        low = [0] * layout.P
        per_block = len(layout.names)
        for index, first in enumerate(range(1, layout.M + 1, per_block)):
            start = layout.P // 8 + index * layout.B
            assert start + layout.B <= layout.P
            low[start:start + layout.B] = naming_block(range(first, min(first + per_block, layout.M + 1)), layout)
        high = low.copy()
        subset_transform(high)
        for i in range(layout.P):
            high[i] ^= low[i]
        for index, block in self.core_blocks(side).items():
            start = index * layout.B
            low[start:start + layout.B] = block
        return low + high

    def clauses(self, side):
        layout = self.layout
        words = self.dense_coefficients(side)
        printed = 0
        for j in range(0, len(words), layout.B):
            for clause in unpack_block(words[j:j + layout.B], layout):
                yield clause
                printed += 1
        assert printed <= 2 * layout.M
        for _ in range(printed, 2 * layout.M):
            yield (1, 1, 1)


def construct(left, right):
    core, largest_label = controlled_core(left, right)
    layout, switch = select_layout(len(core), largest_label)
    return CanonicalPair(layout, core, switch)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", help="JSON list of clauses")
    parser.add_argument("right", help="JSON list of clauses")
    parser.add_argument("--emit-side", type=int, choices=(0, 1), help="Print each of 2M clauses as one JSON array.")
    args = parser.parse_args()
    pair = construct(json.loads(args.left), json.loads(args.right))
    if args.emit_side is None:
        layout = pair.layout
        print(json.dumps(dict(variables=layout.M, clauses=2 * layout.M, w=layout.w, h=layout.h,
                              core_clauses=len(pair.core), switch_coefficient=layout.B * pair.switch)))
    else:
        for clause in pair.clauses(args.emit_side):
            print(json.dumps(clause))
~~~~~~~

</details>

<a id="src-round6-canonical-check-canonical-orbit-py"></a>

<details>
<summary>round6/canonical/check_canonical_orbit.py</summary>

<!-- master-source round6/canonical/check_canonical_orbit.py a0a543e85f07078b7907805d4a6a024b93148f0016006d37464f621780660b6f -->
~~~~~~~python
"""Replay canonical-pair components. Add --full for all coefficients and names at w=23."""

from __future__ import annotations

import argparse
from itertools import product
from random import Random

import canonical_orbit as orbit


def direct_translation(words):
    # Lucas' theorem in characteristic two, implemented independently of the butterfly.
    result = [0] * len(words)
    for k, value in enumerate(words):
        j = k
        while True:
            result[j] ^= value
            if j == 0:
                break
            j = (j - 1) & k
    return result


def is_guarded(words, layout):
    return all(row[2] > 0 and row[2] % 2 == 1 for row in orbit.unpack_block(words, layout))


def satisfies(clauses):
    labels = sorted({abs(x) for c in clauses for x in c})
    for values in product((False, True), repeat=len(labels)):
        assignment = dict(zip(labels, values))
        if all(any(assignment[abs(x)] == (x > 0) for x in c) for c in clauses):
            return True
    return False


def direct_h(w):
    length = 6 * (1 << w) * (w + 1)
    h = 2
    while (1 << h) < 2 * ((length + h - 1) // h):
        h += 1
    return h


def check_small():
    rng = Random(719409)
    guard_blocks = 0
    for B in (8, 32, 128):
        layout = orbit.Layout(B)
        assert len(set(lane for _, lane in layout.guards)) == len(layout.guards)
        assert layout.h == direct_h(layout.w)
        assert layout.B * layout.h == (layout.B + 1) * layout.L
        assert len(layout.names) == (2 * B - 1) // 3
        assert (7 * layout.P // (8 * B)) * len(layout.names) >= layout.M
        for trial in range(40):
            names = [rng.randrange(1, layout.M + 1) for _ in layout.names]
            # Exercise each source-ID bit at the first width by passing standard basis inputs.
            if trial < layout.w and B == 8:
                names = [1 + (1 << trial)] * len(names)
            q = orbit.naming_block(names, layout)
            flat = [lit for clause in orbit.unpack_block(q, layout) for lit in clause]
            assert [flat[i] for i in layout.names] == names
            assert is_guarded(q, layout) and is_guarded(direct_translation(q), layout)
            clause = tuple(rng.randrange(1, layout.M + 1) * rng.choice((-1, 1)) for _ in range(3))
            unit = orbit.clause_block(clause, layout)
            rows = orbit.unpack_block(unit, layout)
            assert rows[0] == clause and all(1 in c for c in rows[1:])
            assert direct_translation(unit) == unit
            guard_blocks += 1
        # Assemble the invariant envelope on a manageable grid of genuine-width blocks.
        q = []
        for b in range(8):
            names = [rng.randrange(1, layout.M + 1) for _ in layout.names]
            q.extend(orbit.naming_block(names, layout) if b else [0] * B)
        translated = direct_translation(q)
        high = [x ^ y for x, y in zip(q, translated)]
        envelope = q + high
        assert direct_translation(envelope) == envelope
        assert all(is_guarded(envelope[i:i + B], layout) for i in range(0, len(envelope), B))

    samples = [[], [[]], [(799999,)], [(9,), (-9,)], [(1, 2, 3), (-1,), (-2,), (-3,)]]
    cases = list(product(samples[:4], repeat=2)) + [(samples[4], [(-7, 5, 1)]), ([(1,)], samples[4])]
    for left, right in cases:
        pair = orbit.construct(left, right)
        layout = pair.layout
        assert (layout.B, layout.w, layout.h, layout.M) == (8, 23, 27, 8388608)
        transformed = []
        for side, formula in enumerate((left, right)):
            sparse = pair.core_blocks(side)
            words = [0] * (layout.B * (pair.switch + 1))
            nonpadding = set()
            for i, unit in sparse.items():
                words[i * layout.B:(i + 1) * layout.B] = unit
                rows = orbit.unpack_block(unit, layout)
                assert all(1 in c for c in rows[1:])
                if i == pair.switch:
                    assert rows[0] == (-1, 1, 1)
                else:
                    nonpadding.add(rows[0])
            assert nonpadding == set(pair.core) | {(4 if side == 0 else -4, 2, 2)}
            assert all(abs(x) % 2 == 0 for c in nonpadding for x in c)
            assert satisfies(formula) == satisfies(nonpadding)
            transformed.append(words)
        assert direct_translation(transformed[0]) == transformed[1]
        assert direct_translation(transformed[1]) == transformed[0]
    print(f'{guard_blocks} named block/translated guard and invariant clause fixtures, '
          f'3 full small envelopes, {len(cases)} paired source SAT decisions passed.')


def check_full():
    import numpy as np

    pair = orbit.construct([(1,)], [[]])
    layout = pair.layout
    B, L, h, M, P = layout.B, layout.L, layout.h, layout.M, layout.P
    assert (B, L, h, M) == (8, 24, 27, 8388608)
    field_mask = (1 << h) - 1
    words = np.zeros(2 * P, dtype=np.uint32)
    low, high = words[:P], words[P:]
    blocks = low.reshape(-1, B)
    slots = layout.names
    first_block = P // (8 * B)
    named_count = (M + len(slots) - 1) // len(slots)
    assert first_block + named_count <= len(blocks)

    def transform(array):
        step = 1
        while step < len(array):
            pairs = array.reshape(-1, 2 * step)
            np.bitwise_xor(pairs[:, :step], pairs[:, step:], out=pairs[:, :step])
            step *= 2

    def check_guards(array):
        rows = array.reshape(-1, B)
        for j, lane in layout.guards:
            assert int(np.bitwise_or.reduce(rows[:, j])) & (1 << lane) == 0

    batch = 1 << 14
    for start in range(0, named_count, batch):
        stop = min(start + batch, named_count)
        out = blocks[first_block + start:first_block + stop]
        base = np.arange(start, stop, dtype=np.uint32) * len(slots)
        for i, literal in enumerate(slots):
            j, offset = divmod(literal * L, h)
            ids = base + i
            ids[ids >= M] = 0
            out[:, j] |= (ids << offset) & field_mask
            if offset + L > h:
                out[:, j + 1] |= ids >> (h - offset)
        for j, lane in layout.guards:
            parity = np.zeros(stop - start, dtype=np.uint32)
            for k in range(B):
                if k & j == j:
                    parity ^= out[:, k] & (1 << lane)
            out[:, -1] |= parity

        # Read back all M names, including their sign lanes, from the serialized bits.
        for i, literal in enumerate(slots):
            j, offset = divmod(literal * L, h)
            value = out[:, j] >> offset
            if offset + L > h:
                value |= (out[:, j + 1] & ((1 << (offset + L - h)) - 1)) << (h - offset)
            value &= (1 << L) - 1
            expected = base + i
            expected[expected >= M] = 0
            assert np.array_equal(value, expected)
        for index in (start, stop - 1):
            first = index * len(slots) + 1
            labels = range(first, min(first + len(slots), M + 1))
            assert list(blocks[first_block + index]) == orbit.naming_block(labels, layout)

    assert not np.any(low[:P // 8])
    high[:] = low
    transform(high)
    high ^= low
    check_guards(low)
    check_guards(high)

    # Compare translations of two independently patched copies of the physical vector.
    other = words.copy()
    for side, vector in enumerate((words, other)):
        for j, block in pair.core_blocks(side).items():
            vector[j * B:(j + 1) * B] = block
    transform(words)
    for start in range(0, len(words), 1 << 19):
        assert np.array_equal(words[start:start + (1 << 19)], other[start:start + (1 << 19)])

    native_coeffs = (6 * M * L + h - 1) // h
    tail = 2 * M - (len(words) // B) * ((B + 1) // 3)
    assert tail > 0 and native_coeffs > len(words)
    print(f'Full w={layout.w} mixed fixture passed. {M:,} distinct positive names read back; '
          f'{2*M:,} clauses including {tail:,} all-one tail clauses; '
          f'all {len(words):,} stored coefficients verified under X -> X+1; '
          f'{native_coeffs-len(words):,} zero high coefficients implicit.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='Check all w=23 coefficients; requires NumPy and ~280 MiB.')
    args = parser.parse_args()
    check_small()
    if args.full:
        check_full()
~~~~~~~

</details>
