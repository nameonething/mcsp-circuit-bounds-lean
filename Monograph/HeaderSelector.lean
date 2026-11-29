import Monograph.OrbitSelector

/-!
# Additive losses in the cutoff selector and a common public header

The selector tolerates a bidirectional additive cost loss d if the NO guarantee
excludes circuits through the proposed cutoff plus d. Replacing one primary by
its XOR with a different primary costs at most one full-basis gate. That change
synchronizes a translated pair even after adjoining an arbitrary common header.
-/

namespace McspLean.HeaderSelector

open Partial Repair OrbitSelector

def TransfersWithin {m n : Nat} (d : Nat) (f : Table m) (g : Table n) : Prop :=
  ∀ s, Circuit.SizeLe f s → Circuit.SizeLe g (s + d)

def BothWithin {m n : Nat} (d : Nat) (f : Table m) (g : Table n) : Prop :=
  TransfersWithin d f g ∧ TransfersWithin d g f

private theorem weaken {n s t : Nat} {f : Table n} (h : s ≤ t)
    (hf : Circuit.SizeLe f s) : Circuit.SizeLe f t := by
  obtain ⟨k, hk, c, hc⟩ := hf
  exact ⟨k, Nat.le_trans hk h, c, hc⟩

/-- A YES at s and a NO beyond t+d force the YES cutoff to be strictly larger. -/
theorem strict_gap_cutoff {m n d s t : Nat} {f : Table m} {g : Table n}
    (transfer : TransfersWithin d f g) (yes : Circuit.SizeLe f s)
    (no : ¬Circuit.SizeLe g (t+d)) : t < s := by
  have impossible : ¬s ≤ t := fun h =>
    no (weaken (Nat.add_le_add_right h d) (transfer s yes))
  omega

/-- The source predicate is decidable, as for a finite CNF satisfiability test.
No calls to that predicate are needed by the cutoff comparison itself. -/
theorem chooseLarger_gap_correct {α : Type u} (P : α → Prop) [DecidablePred P]
    (a b : α) {m n d s t : Nat} {f : Table m} {g : Table n}
    (transfer : BothWithin d f g)
    (yesLeft : P a → Circuit.SizeLe f s) (yesRight : P b → Circuit.SizeLe g t)
    (noLeft : ¬P a → ¬Circuit.SizeLe f (s+d))
    (noRight : ¬P b → ¬Circuit.SizeLe g (t+d)) :
    P (chooseLarger a b s t) ↔ P a ∨ P b := by
  by_cases h : s < t
  · simp only [chooseLarger, h, ↓reduceIte]
    refine ⟨Or.inr, ?_⟩
    rintro (ha | hb)
    · by_cases hb : P b
      · exact hb
      · have bad := strict_gap_cutoff transfer.1 (yesLeft ha) (noRight hb)
        omega
    · exact hb
  · simp only [chooseLarger, h, ↓reduceIte]
    refine ⟨Or.inl, ?_⟩
    rintro (ha | hb)
    · exact ha
    · by_cases ha : P a
      · exact ha
      · exact False.elim (h (strict_gap_cutoff transfer.2 (yesRight hb) (noLeft ha)))

/-- Add the control bit to the indicated target coordinate over the binary field. -/
def shear {n : Nat} (target control : Fin n) (x : Input n) : Input n :=
  fun j => if j = target then x target ^^ x control else x j

theorem shear_twice {n : Nat} (a b : Fin n) (hab : a ≠ b) (x : Input n) :
    shear a b (shear a b x) = x := by
  funext j
  by_cases h : j = a
  · subst j
    cases ha : x a <;> cases hb : x b <;> simp [shear, hab.symm, ha, hb]
  · simp [shear, h]

/-- Realize the substitution on a named primary by inserting one XOR gate. -/
theorem sizeLe_shear {n s : Nat} (a b : Fin n) (hab : a ≠ b)
    {f : Table n} (hf : Circuit.SizeLe f s) :
    Circuit.SizeLe (fun x => f (shear a b x)) (s+1) := by
  let last := Fin.last n
  let mask : Fin n → Bool := fun j => (j == a) ^^ (j == b)
  have hpos : 1 ≤ popcount mask := by
    by_cases hzero : popcount mask = 0
    · have impossible := (popcount_eq_zero_iff mask).mp hzero a
      simp [mask, hab] at impossible
    · omega
  have hcost : popcount mask ≤ 2 := by
    have bound := popcount_xor_le (fun j => j == a) (fun j => j == b)
    simpa [mask, popcount_single] using bound
  let source (j : Fin n) := if j = a then last else skipIdx last j
  let σ : Projection (n+1) n := fun j => .wire (source j) false
  obtain ⟨k, hk, c, hc⟩ := sizeLe_project σ hf
  refine ⟨(popcount mask-1)+k, by omega,
    c.inlinePrimaryParity last mask false hpos, fun x => ?_⟩
  rw [Circuit.eval_inlinePrimaryParity, hc]
  apply congrArg f
  funext j
  change substMap last mask false x (source j) =
    if j = a then x a ^^ x b else x j
  by_cases h : j = a
  · subst j
    simp only [source, ite_true, substMap_p, mask, xorMask_xor_mask,
      xorMask_single, Bool.false_xor]
  · simp [source, h, substMap_skip]

def flipAt {n : Nat} (a : Fin n) (x : Input n) : Input n :=
  fun j => if j = a then !(x a) else x j

/-- The header and payload can even use the value of the branch coordinate. -/
def withHeader {n : Nat} (control : Fin n) (header payload : Table n) : Table n :=
  fun x => if x control then payload x else header x

theorem withHeader_shear {n : Nat} (a b : Fin n) (hab : a ≠ b)
    (header f g : Table n) (translated : ∀ x, g x = f (flipAt a x)) (x : Input n) :
    withHeader b header g x = withHeader b header f (shear a b x) := by
  have hb : shear a b x b = x b := by simp [shear, hab.symm]
  cases branch : x b
  · have same : shear a b x = x := by
      funext j
      by_cases h : j = a <;> simp [shear, h, branch]
    simp [withHeader, same, branch]
  · have same : shear a b x = flipAt a x := by
      funext j
      by_cases h : j = a <;> simp [shear, flipAt, h, branch]
    simp [withHeader, hb, branch, same, translated]

/-- A shared public header changes the exact signed-orbit statement to a
bidirectional transfer with one gate of additive loss. -/
theorem public_header_one_gate {n : Nat} (a b : Fin n) (hab : a ≠ b)
    (header f g : Table n) (translated : ∀ x, g x = f (flipAt a x)) :
    BothWithin 1 (withHeader b header f) (withHeader b header g) := by
  have forward := withHeader_shear a b hab header f g translated
  have backward (x : Input n) :
      withHeader b header f x = withHeader b header g (shear a b x) := by
    rw [forward, shear_twice a b hab]
  constructor
  · intro s hs
    rw [funext forward]
    exact sizeLe_shear a b hab hs
  · intro s hs
    rw [funext backward]
    exact sizeLe_shear a b hab hs

#print axioms strict_gap_cutoff
#print axioms chooseLarger_gap_correct
#print axioms shear_twice
#print axioms sizeLe_shear
#print axioms withHeader_shear
#print axioms public_header_one_gate

end McspLean.HeaderSelector
