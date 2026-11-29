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
