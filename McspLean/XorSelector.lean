import McspLean.LiteralRepair
import McspLean.ParamSpaceElim
import McspLean.LocalReductionBarrier

/-!
# Exact single-output complexity of translating the data by a selector

Replacing an essential primary by the XOR of that primary and a fresh bit adds
exactly one unrestricted binary gate. The iterated rule includes independent
translation bits on distinct payload coordinates.
-/

namespace McspLean.XorSelector

abbrev Table (q : Nat) := (Fin q → Bool) → Bool

def Essential {q : Nat} (f : Table q) (i : Fin q) : Prop :=
  ∃ x, f x ≠ f (flipCoord x i)

def splitXor {q : Nat} (f : Table q) (i : Fin q) : Table (q+1) :=
  fun v => f (fun j => if j=i then v i.castSucc ^^ v (Fin.last q) else v j.castSucc)

theorem split_fixed_false {q : Nat} (f : Table q) (i : Fin q) (x : Fin q → Bool) :
    splitXor f i (Circuit.snoc x false) = f x := by
  unfold splitXor
  apply congrArg f
  funext j
  by_cases h : j=i
  · subst j; simp [Circuit.snoc, Fin.last, i.isLt]
  · simp [h, Circuit.snoc, j.isLt]

theorem split_fixed_true {q : Nat} (f : Table q) (i : Fin q) (x : Fin q → Bool) :
    splitXor f i (Circuit.snoc x true) = f (flipCoord x i) := by
  unfold splitXor
  apply congrArg f
  funext j
  by_cases h : j=i
  · subst j; simp [Circuit.snoc, Fin.last, i.isLt, flipCoord, setCoord]
  · simp [h, Circuit.snoc, j.isLt, flipCoord, setCoord]

private theorem snoc_set_last {q : Nat} (x : Fin q → Bool) (a b : Bool) :
    setCoord (Circuit.snoc x a) (Fin.last q) b = Circuit.snoc x b := by
  funext j
  by_cases hj : j=Fin.last q
  · subst j; simp [setCoord, Circuit.snoc, Fin.last]
  · have hlt : j.val<q := by
      by_cases hlt : j.val<q
      · exact hlt
      · exact False.elim (hj (Fin.ext (by change j.val=q; omega)))
    simp [setCoord, Circuit.snoc, hj, hlt]

/-- For every fixed value with a nonconstant cofactor, an essential last
input forces the loss of a gate upon restriction. -/
theorem charged_cofactor {q s : Nat} (F : Table (q+1)) (v : Bool)
    (essential : ∃ x, F (Circuit.snoc x false) ≠ F (Circuit.snoc x true))
    (nonconstant : NonConstant (fun x => F (Circuit.snoc x v)))
    (h : Circuit.SizeLe F s) :
    ∃ t, t+1≤s ∧ Circuit.SizeLe (fun x => F (Circuit.snoc x v)) t := by
  obtain ⟨a,b,hab⟩ := nonconstant
  have hq : 0<q := by
    by_cases hh : q=0
    · subst q
      have he : a=b := funext (fun i => Fin.elim0 i)
      exact False.elim (hab (congrArg (fun u => F (Circuit.snoc u v)) he))
    · omega
  obtain ⟨g,hg,c,hc⟩ := h
  let tag := Fin.last q
  have noout : ∀ neg, c.out ≠ OutRef.wire ⟨tag.val, by omega⟩ neg := by
    intro neg he
    have hv (x : Fin q → Bool) : F (Circuit.snoc x v) = Op2.applyNeg neg v := by
      rw [← hc, Circuit.eval, he]
      change Op2.applyNeg neg (c.evalWire (Circuit.snoc x v) ⟨tag.val,by omega⟩) = _
      rw [Circuit.evalWire_input c _ tag]
      simp [tag, Circuit.snoc, Fin.last]
    exact hab ((hv a).trans (hv b).symm)
  have used : 0<c.fanout ⟨tag.val, by omega⟩ := by
    by_cases hz : c.fanout ⟨tag.val, by omega⟩=0
    · obtain ⟨x, hx⟩ := essential
      have he := c.eval_setCoord_of_dead_input tag hz noout (Circuit.snoc x false) true
      rw [snoc_set_last, hc, hc] at he
      exact False.elim (hx he.symm)
    · omega
  obtain ⟨k, hk⟩ := (Circuit.fanout_pos_iff _ _).mp used
  let d := c.restrictLast hq v
  have hdeg : (d.gates k).op.isDegenerate = true := by
    rw [Circuit.gates_restrictLast]
    unfold Circuit.restrictGateLast
    change (c.gates k).lhs.val=q ∨ (c.gates k).rhs.val=q at hk
    generalize c.gates k=gt at hk ⊢
    rcases hk with hl | hr
    · by_cases hr' : gt.rhs.val=q
      · simp only [hl, hr', ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ _
      · by_cases hr₂ : gt.rhs.val<q <;> simp only [hl, hr', hr₂, ↓reduceDIte] <;>
          exact Op2.isDegenerate_fixLeftOp _ _
    · by_cases hl' : gt.lhs.val=q
      · simp only [hl', hr, ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ _
      · by_cases hl₂ : gt.lhs.val<q <;> simp only [hl', hl₂, hr, ↓reduceDIte] <;>
          exact Op2.isDegenerate_fixRightOp _ _
  obtain ⟨d', _, he, _⟩ := Circuit.elimDegenerate_at hq d k hdeg 0 []
    (by simp [Circuit.ClosedDeadBelow]) (Nat.zero_le _)
  refine ⟨g-1, by have := k.isLt; omega, g-1, Nat.le_refl _, d', fun x => ?_⟩
  rw [he, Circuit.eval_restrictLast, hc]

/-- Insert the two-input XOR at the front of an arbitrary circuit for f. -/
theorem split_sizeLe {q s : Nat} (f : Table q) (i : Fin q) (h : Circuit.SizeLe f s) :
    Circuit.SizeLe (splitXor f i) (s+1) := by
  let last := Fin.last (q+1)
  let a := i.castSucc
  let b := Fin.last q
  let mask : Fin (q+1) → Bool := fun j => (j == a) ^^ (j == b)
  have hab : a≠b := by intro he; have hval := congrArg Fin.val he; dsimp [a,b,Fin.last] at hval; omega
  have hp : 1≤popcount mask := by
    by_cases hz : popcount mask=0
    · have hv := (popcount_eq_zero_iff mask).mp hz a
      simp [mask, hab] at hv
    · omega
  have hcost : popcount mask ≤ 2 := by
    have hc := popcount_xor_le (fun j => j==a) (fun j => j==b)
    simpa [mask, popcount_single] using hc
  let source (j : Fin q) := if j=i then last else skipIdx last j.castSucc
  let ρ : Repair.Projection ((q+1)+1) q := fun j => .wire ⟨(source j).val, by omega⟩ false
  obtain ⟨g, hg, c, hc⟩ := Repair.sizeLe_project ρ h
  refine ⟨(popcount mask-1)+g, by omega, c.inlinePrimaryParity last mask false hp, fun x => ?_⟩
  rw [Circuit.eval_inlinePrimaryParity, hc]
  apply congrArg f
  funext j
  change substMap last mask false x (source j) =
    if j=i then x i.castSucc ^^ x (Fin.last q) else x j.castSucc
  by_cases hj : j=i
  · subst j
    simp only [source, ite_true, substMap_p, mask, xorMask_xor_mask, xorMask_single, Bool.false_xor]
    rfl
  · simp [source, hj, substMap_skip]

/-- Every unrestricted circuit for the split table yields a circuit with at
least one fewer gate for the original table, if that coordinate matters. -/
theorem split_costs_gate {q s : Nat} (f : Table q) (i : Fin q) (hi : Essential f i)
    (h : Circuit.SizeLe (splitXor f i) s) :
    ∃ t, t+1≤s ∧ Circuit.SizeLe f t := by
  obtain ⟨x, hx⟩ := hi
  have he : ∃ y, splitXor f i (Circuit.snoc y false) ≠ splitXor f i (Circuit.snoc y true) :=
    ⟨x, by simpa only [split_fixed_false,split_fixed_true] using hx⟩
  have hnc : NonConstant (fun y => splitXor f i (Circuit.snoc y false)) :=
    ⟨x, flipCoord x i, by simpa only [split_fixed_false] using hx⟩
  simpa only [split_fixed_false] using charged_cofactor _ false he hnc h

private theorem split_preserves {q : Nat} (f : Table q) (i j : Fin q) (hj : Essential f j) :
    Essential (splitXor f i) j.castSucc := by
  obtain ⟨x, hx⟩ := hj
  refine ⟨Circuit.snoc x false, ?_⟩
  have he : flipCoord (Circuit.snoc x false) j.castSucc = Circuit.snoc (flipCoord x j) false := by
    funext k
    by_cases hk : k.val<q
    · by_cases h : k=j.castSucc
      · subst k; simp [flipCoord, setCoord, Circuit.snoc, j.isLt]
      · have hne : (⟨k.val,hk⟩ : Fin q) ≠ j := fun hh =>
          h (Fin.ext (show k.val=j.val from congrArg (fun t : Fin q => t.val) hh))
        simp [flipCoord, setCoord, Circuit.snoc, hk, h, hne]
    · have hn : k≠j.castSucc := by intro hh; subst k; exact hk j.isLt
      simp [flipCoord, setCoord, Circuit.snoc, hk, hn]
  simpa only [he, split_fixed_false] using hx

/-- Append one translation bit at a time. The choice sequence specifies
which original payload coordinate receives each bit. -/
def translations {q : Nat} (f : Table q) (select : Nat → Fin q) : (r : Nat) → Table (q+r)
  | 0 => f
  | r+1 => splitXor (translations f select r) ⟨(select r).val, by
      change (select r).val<q+r; omega⟩

private theorem translations_preserve {q : Nat} (f : Table q) (select : Nat → Fin q)
    (i : Fin q) (h : Essential f i) (r : Nat) :
    Essential (translations f select r) ⟨i.val, by omega⟩ := by
  induction r with
  | zero => exact h
  | succ r ih => exact split_preserves _ _ _ ih

/-- Exact gate budget for any number of translations of essential coordinates. -/
theorem translations_exact {q s r : Nat} (f : Table q) (select : Nat → Fin q)
    (hess : ∀ i, Essential f (select i)) :
    Circuit.SizeLe (translations f select r) s ↔
      ∃ t, t+r≤s ∧ Circuit.SizeLe f t := by
  induction r generalizing s with
  | zero =>
    constructor
    · intro h; exact ⟨s, by omega, h⟩
    · rintro ⟨t, ht, g, hg, c, hc⟩; exact ⟨g, by omega, c, hc⟩
  | succ r ih =>
    constructor
    · intro h
      obtain ⟨u,hu,hr⟩ := split_costs_gate _ _ (translations_preserve f select _ (hess r) r) h
      obtain ⟨t,ht,hh⟩ := ih.mp hr
      exact ⟨t, by omega, hh⟩
    · rintro ⟨t,ht,hh⟩
      have hprev := (ih (s := t+r)).mpr ⟨t, by omega, hh⟩
      obtain ⟨g,hg,c,hc⟩ := split_sizeLe _ (⟨(select r).val,by omega⟩ : Fin (q+r)) hprev
      exact ⟨g,by omega,c,hc⟩

end McspLean.XorSelector
