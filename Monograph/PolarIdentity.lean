import McspLean.WeightedQuadElim

namespace McspLean.RankTwo

def addPoint {n : Nat} (x u : Fin n → Bool) : Fin n → Bool := fun i => x i ^^ u i

private theorem affTranslate {n : Nat} (a : AffForm n) (x u : Fin n → Bool) :
    a.eval (addPoint x u) = (a.eval x ^^ xorMask a.mask u) := by
  unfold addPoint AffForm.eval
  rw [xorMask_xor_input]
  cases a.bias <;> cases xorMask a.mask x <;> cases xorMask a.mask u <;> rfl

private theorem boolMixedDifference :
    ∀ a b c au bu cu av bv cv : Bool,
      (((((a && b) ^^ c) ^^ (((a ^^ au) && (b ^^ bu)) ^^ (c ^^ cu))) ^^
        (((a ^^ av) && (b ^^ bv)) ^^ (c ^^ cv))) ^^
        ((((a ^^ au) ^^ av) && ((b ^^ bu) ^^ bv)) ^^ ((c ^^ cu) ^^ cv))) =
          ((au && bv) ^^ (av && bu)) := by decide

/-- Every second difference has the two-factor alternating form, independent of base point. -/
theorem polarIdentity {n : Nat} {p : QuadPoly n} (hp : p.RankAtMostTwo) :
    ∃ A B : Fin n → Bool, ∀ x u v,
      (((p.eval x ^^ p.eval (addPoint x u)) ^^ p.eval (addPoint x v)) ^^
        p.eval (addPoint (addPoint x u) v)) =
      ((xorMask A u && xorMask B v) ^^ (xorMask A v && xorMask B u)) := by
  obtain ⟨a, b, c, h⟩ := hp
  refine ⟨a.mask, b.mask, fun x u v => ?_⟩
  simp only [h, affTranslate]
  exact boolMixedDifference _ _ _ _ _ _ _ _ _

end McspLean.RankTwo

#print axioms McspLean.RankTwo.polarIdentity
