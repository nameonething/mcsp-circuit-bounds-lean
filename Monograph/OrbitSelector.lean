import McspLean.LiteralRepair

/-!
# Selecting between two instances with equal signed-input circuit complexity

Two truth tables with signed projections to each other have identical ordinary
scalar MCSP answers at every threshold. If two source decisions are correctly
represented by such tables with possibly different thresholds, the YES threshold
is strictly larger on every mixed pair. Choosing the larger threshold, and the
left member in a tie, therefore selects a YES member whenever one is present.
-/

namespace McspLean.OrbitSelector

open Partial Repair

abbrev SameCutoffs {m n : Nat} (f : Table m) (g : Table n) : Prop :=
  ∀ s : Nat, Circuit.SizeLe f s ↔ Circuit.SizeLe g s

/-- Mutual signed projections suffice even for tables of different arities. -/
theorem sameCutoffs_of_projections {m n : Nat} {f : Table m} {g : Table n}
    (σ : Projection n m) (τ : Projection m n)
    (hfg : ∀ x, g x = f (project σ x))
    (hgf : ∀ x, f x = g (project τ x)) :
    SameCutoffs f g := by
  intro s
  constructor
  · intro hf
    rw [funext hfg]
    exact sizeLe_project σ hf
  · intro hg
    rw [funext hgf]
    exact sizeLe_project τ hg

/-- Any reversible signed change of inputs preserves every cost threshold. -/
theorem sameCutoffs_of_signedOrbit {m n : Nat} {f : Table m} {g : Table n}
    (σ : Projection n m) (τ : Projection m n)
    (hinv : ∀ x, project σ (project τ x) = x)
    (hfg : ∀ x, g x = f (project σ x)) : SameCutoffs f g := by
  apply sameCutoffs_of_projections σ τ hfg
  intro x
  rw [hfg (project τ x), hinv x]

/-- Complement the selected primary inputs, with the remaining coordinates fixed. -/
def flipProjection {n : Nat} (mask : Fin n → Bool) : Projection n n :=
  fun i => .wire i (mask i)

theorem flip_twice {n : Nat} (mask : Fin n → Bool) (x : Input n) :
    project (flipProjection mask) (project (flipProjection mask) x) = x := by
  funext i
  change Op2.applyNeg (mask i) (Op2.applyNeg (mask i) (x i)) = x i
  cases h : mask i <;> simp [Op2.applyNeg]

theorem sameCutoffs_of_flip {n : Nat} {f g : Table n} (mask : Fin n → Bool)
    (hfg : ∀ x, g x = f (project (flipProjection mask) x)) : SameCutoffs f g :=
  sameCutoffs_of_signedOrbit _ _ (flip_twice mask) hfg

private theorem sizeLe_mono {n s t : Nat} {f : Table n} (hst : s ≤ t)
    (hf : Circuit.SizeLe f s) : Circuit.SizeLe f t := by
  obtain ⟨g, hgs, c, hc⟩ := hf
  exact ⟨g, Nat.le_trans hgs hst, c, hc⟩

/-- For a mixed pair, a correct cutoff must assign the YES member strictly more. -/
theorem strict_yes_cutoff {m n s t : Nat} {f : Table m} {g : Table n}
    {P Q : Prop} (orbit : SameCutoffs f g)
    (left : P ↔ Circuit.SizeLe f s) (right : Q ↔ Circuit.SizeLe g t)
    (hp : P) (hq : ¬Q) : t < s := by
  have impossible : ¬s ≤ t := fun hst =>
    hq (right.mpr ((orbit t).mp (sizeLe_mono hst (left.mp hp))))
  omega

/-- Ties are resolved in favor of the left member. -/
def chooseLarger {α : Type u} (a b : α) (s t : Nat) : α :=
  if s < t then b else a

/-- The chosen source is positive exactly when either source is positive. -/
theorem chooseLarger_correct {α : Type u} (P : α → Prop) (a b : α)
    {m n s t : Nat} {f : Table m} {g : Table n}
    (orbit : SameCutoffs f g) (left : P a ↔ Circuit.SizeLe f s)
    (right : P b ↔ Circuit.SizeLe g t) :
    P (chooseLarger a b s t) ↔ P a ∨ P b := by
  by_cases h : s < t
  · simp only [chooseLarger, h, ↓reduceIte]
    refine ⟨Or.inr, ?_⟩
    rintro (ha | hb)
    · exact right.mpr ((orbit t).mp (sizeLe_mono (Nat.le_of_lt h) (left.mp ha)))
    · exact hb
  · simp only [chooseLarger, h, ↓reduceIte]
    refine ⟨Or.inl, ?_⟩
    rintro (ha | hb)
    · exact ha
    · have hts : t ≤ s := by omega
      exact left.mpr ((orbit s).mpr (sizeLe_mono hts (right.mp hb)))

#print axioms sameCutoffs_of_projections
#print axioms sameCutoffs_of_signedOrbit
#print axioms flip_twice
#print axioms sameCutoffs_of_flip
#print axioms strict_yes_cutoff
#print axioms chooseLarger_correct

end McspLean.OrbitSelector
