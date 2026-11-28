import McspLean.B2Circuit

/-!
# Exact AND-Padding Identity (Theorem I-v7A)

Proves unconditionally that for every non-constant Boolean function `f` on `q` inputs,
`F(x, z) = f(x) ∧ z` has exact $B_2$ circuit complexity `C(F) = C(f) + 1`:
- `andPad_sizeLe`: `SizeLe f s → SizeLe (andPad f) (s + 1)`
- `andPad_sizeGe`: `NonConstant f → SizeGe f s → SizeGe (andPad f) (s + 1)`
-/

namespace McspLean

/-- Append one fresh AND-padding variable `z` at coordinate `q`. -/
def andPad {q : Nat} (f : (Fin q → Bool) → Bool) : (Fin (q + 1) → Bool) → Bool :=
  fun x => f (fun i => x ⟨i.val, by omega⟩) && x ⟨q, by omega⟩

/-- A Boolean function is non-constant if it takes two different values. -/
def NonConstant {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ x0 x1 : Fin n → Bool, f x0 ≠ f x1

namespace Circuit

/-- Shift wire indices in `Fin (q + k)` to leave coordinate `q` unused. -/
def liftWire {q k : Nat} (w : Fin (q + k)) : Fin ((q + 1) + k) :=
  if h : w.val < q then ⟨w.val, by omega⟩ else ⟨w.val + 1, by omega⟩

def liftInput {q g : Nat} (c : Circuit q g) : Circuit (q + 1) g where
  gates := fun k =>
    let gt := c.gates k
    ⟨gt.op, liftWire gt.lhs, liftWire gt.rhs⟩
  out :=
    match c.out with
    | OutRef.const b    => OutRef.const b
    | OutRef.wire w neg => OutRef.wire (liftWire w) neg

theorem gates_liftInput {q g : Nat} (c : Circuit q g) (k : Fin g) :
    c.liftInput.gates k =
      let gt := c.gates k
      ⟨gt.op, liftWire gt.lhs, liftWire gt.rhs⟩ := rfl

theorem evalWire_liftInput {q g : Nat} (c : Circuit q g) (x : Fin (q + 1) → Bool) :
    ∀ (w : Fin (q + g)),
      c.liftInput.evalWire x (liftWire w) = c.evalWire (fun i => x ⟨i.val, by omega⟩) w := by
  have hmain : ∀ m (w : Fin (q + g)), w.val = m →
      c.liftInput.evalWire x (liftWire w) = c.evalWire (fun i => x ⟨i.val, by omega⟩) w := by
    intro m
    refine Nat.strongRecOn m (fun m ih w hw => ?_)
    by_cases hlt : w.val < q
    · unfold liftWire
      simp only [hlt, ↓reduceDIte]
      rw [evalWire]; simp only [show w.val < q + 1 by omega, ↓reduceDIte]
      rw [evalWire]; simp only [hlt, ↓reduceDIte]
    · let k : Fin g := ⟨w.val - q, by omega⟩
      have hkm : q + k.val = m := by dsimp [k]; omega
      have hw_eq : w = ⟨q + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hlw : liftWire w = ⟨(q + 1) + k.val, by omega⟩ := by
        unfold liftWire; simp only [hlt, ↓reduceDIte]
        exact Fin.ext (by dsimp [k]; omega)
      rw [hlw, evalWire_gate, gates_liftInput]
      conv => rhs; rw [hw_eq, evalWire_gate]
      simp only [castWire]
      let gt := c.gates k
      have hl_lt : gt.lhs.val < q + k.val := gt.lhs.isLt
      have hr_lt : gt.rhs.val < q + k.val := gt.rhs.isLt
      have ihl := ih gt.lhs.val (by omega) ⟨gt.lhs.val, by omega⟩ rfl
      have ihr := ih gt.rhs.val (by omega) ⟨gt.rhs.val, by omega⟩ rfl
      have hl_eq : (⟨(liftWire gt.lhs).val, by have := (liftWire gt.lhs).isLt; omega⟩ : Fin ((q + 1) + g)) =
                   liftWire (⟨gt.lhs.val, by omega⟩ : Fin (q + g)) := by
        unfold liftWire; by_cases h1 : gt.lhs.val < q <;> simp [h1]
      have hr_eq : (⟨(liftWire gt.rhs).val, by have := (liftWire gt.rhs).isLt; omega⟩ : Fin ((q + 1) + g)) =
                   liftWire (⟨gt.rhs.val, by omega⟩ : Fin (q + g)) := by
        unfold liftWire; by_cases h1 : gt.rhs.val < q <;> simp [h1]
      rw [hl_eq, hr_eq, ihl, ihr]
  exact fun w => hmain w.val w rfl

/-- Helper circuit adding one final AND gate with coordinate `q`. -/
def appendAndLast {q g : Nat} (c : Circuit q g) (w : Fin (q + g)) (neg : Bool) :
    Circuit (q + 1) (g + 1) where
  gates := fun k =>
    if hk : k.val < g then
      let gt := c.gates ⟨k.val, hk⟩
      ⟨gt.op, liftWire gt.lhs, liftWire gt.rhs⟩
    else
      ⟨Op2.andOp.absorbLeft neg,
       ⟨(liftWire w).val, by have := (liftWire w).isLt; omega⟩,
       ⟨q, by omega⟩⟩
  out := OutRef.wire ⟨(q + 1) + g, by omega⟩ false

theorem gates_appendAndLast_lt {q g : Nat} (c : Circuit q g) (w : Fin (q + g)) (neg : Bool)
    (k : Fin (g + 1)) (hk : k.val < g) :
    (c.appendAndLast w neg).gates k =
      let gt := c.gates ⟨k.val, hk⟩
      ⟨gt.op, liftWire gt.lhs, liftWire gt.rhs⟩ := by
  simp [appendAndLast, hk]

theorem gates_appendAndLast_last {q g : Nat} (c : Circuit q g) (w : Fin (q + g)) (neg : Bool) :
    (c.appendAndLast w neg).gates ⟨g, by omega⟩ =
      ⟨Op2.andOp.absorbLeft neg,
       ⟨(liftWire w).val, by have := (liftWire w).isLt; omega⟩,
       ⟨q, by omega⟩⟩ := by
  simp [appendAndLast]

theorem out_appendAndLast {q g : Nat} (c : Circuit q g) (w : Fin (q + g)) (neg : Bool) :
    (c.appendAndLast w neg).out = OutRef.wire ⟨(q + 1) + g, by omega⟩ false := rfl

/-- Upper bound: `C(f ∧ z) ≤ C(f) + 1`. -/
theorem andPad_sizeLe {q s : Nat} (f : (Fin q → Bool) → Bool) (h : SizeLe f s) :
    SizeLe (andPad f) (s + 1) := by
  rcases h with ⟨g, hgs, c, hcomp⟩
  cases hout : c.out with
  | const b =>
    cases b with
    | false =>
      refine ⟨0, by omega, ⟨fun k => Fin.elim0 k, OutRef.const false⟩, fun x => ?_⟩
      have hfx : f (fun i => x ⟨i.val, by omega⟩) = false := by
        have := hcomp (fun i => x ⟨i.val, by omega⟩)
        simp only [eval, hout] at this
        exact this.symm
      simp [eval, andPad, hfx]
    | true =>
      refine ⟨0, by omega, ⟨fun k => Fin.elim0 k, OutRef.wire ⟨q, by omega⟩ false⟩, fun x => ?_⟩
      have hfx : f (fun i => x ⟨i.val, by omega⟩) = true := by
        have := hcomp (fun i => x ⟨i.val, by omega⟩)
        simp only [eval, hout] at this
        exact this.symm
      unfold eval
      simp only [Op2.applyNeg_false, andPad, hfx, Bool.true_and]
      exact evalWire_input _ x ⟨q, by omega⟩
  | wire w neg =>
    have hprefix : ∀ (x : Fin (q + 1) → Bool) m (u : Fin ((q + 1) + g)), u.val = m →
        (c.appendAndLast w neg).evalWire x ⟨u.val, by omega⟩ = c.liftInput.evalWire x u := by
      intro x m
      refine Nat.strongRecOn m (fun m ih u hu => ?_)
      by_cases hlt : u.val < q + 1
      · rw [evalWire]; simp only [hlt, ↓reduceDIte]
        rw [evalWire]; simp only [hlt, ↓reduceDIte]
      · let k : Fin g := ⟨u.val - (q + 1), by omega⟩
        have hkm : (q + 1) + k.val = m := by dsimp [k]; omega
        have hu_eq : u = ⟨(q + 1) + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        have hu_eq' : (⟨u.val, by omega⟩ : Fin ((q + 1) + (g + 1))) =
                      ⟨(q + 1) + (⟨k.val, by omega⟩ : Fin (g + 1)).val, by omega⟩ :=
          Fin.ext (by dsimp [k]; omega)
        rw [hu_eq', evalWire_gate, gates_appendAndLast_lt c w neg ⟨k.val, by omega⟩ k.isLt]
        conv => rhs; rw [hu_eq, evalWire_gate, gates_liftInput]
        simp only [castWire]
        let gt := c.gates k
        have hl_lt : (liftWire gt.lhs).val < (q + 1) + k.val := (liftWire gt.lhs).isLt
        have hr_lt : (liftWire gt.rhs).val < (q + 1) + k.val := (liftWire gt.rhs).isLt
        rw [ih (liftWire gt.lhs).val (by omega) ⟨(liftWire gt.lhs).val, by omega⟩ rfl,
            ih (liftWire gt.rhs).val (by omega) ⟨(liftWire gt.rhs).val, by omega⟩ rfl]
    refine ⟨g + 1, by omega, c.appendAndLast w neg, fun x => ?_⟩
    unfold eval
    rw [out_appendAndLast]
    simp only [Op2.applyNeg_false]
    have hlast : (⟨(q + 1) + g, by omega⟩ : Fin ((q + 1) + (g + 1))) =
                 ⟨(q + 1) + (⟨g, by omega⟩ : Fin (g + 1)).val, by omega⟩ := rfl
    rw [hlast, evalWire_gate, gates_appendAndLast_last]
    simp only [castWire, Op2.eval_absorbLeft, Op2.eval_andOp]
    rw [hprefix x (liftWire w).val (liftWire w) rfl, evalWire_liftInput,
        evalWire_input (i := ⟨q, by omega⟩)]
    have hfx := hcomp (fun i => x ⟨i.val, by omega⟩)
    simp only [eval, hout] at hfx
    simp only [andPad, hfx]

/-- Restrict a single gate `gt` by fixing coordinate `q` to `val`. -/
def restrictGateLast {q k : Nat} (hq : 0 < q) (val : Bool) (gt : Gate (q + 1) k) : Gate q k :=
  have hl_lt : gt.lhs.val < (q + 1) + k := gt.lhs.isLt
  have hr_lt : gt.rhs.val < (q + 1) + k := gt.rhs.isLt
  let (op1, l1) : Op2 × Fin (q + k) :=
    if hl : gt.lhs.val = q then (gt.op.fixLeftOp val, ⟨0, by omega⟩)
    else if hl2 : gt.lhs.val < q then (gt.op, ⟨gt.lhs.val, by omega⟩)
    else (gt.op, ⟨gt.lhs.val - 1, by omega⟩)
  let (op2, r2) : Op2 × Fin (q + k) :=
    if hr : gt.rhs.val = q then (op1.fixRightOp val, ⟨0, by omega⟩)
    else if hr2 : gt.rhs.val < q then (op1, ⟨gt.rhs.val, by omega⟩)
    else (op1, ⟨gt.rhs.val - 1, by omega⟩)
  ⟨op2, l1, r2⟩

/-- Restrict the last primary input `x_q` of `c : Circuit (q + 1) g` to constant `val : Bool`,
    preserving the exact gate count `g`. -/
def restrictLast {q g : Nat} (hq : 0 < q) (c : Circuit (q + 1) g) (val : Bool) : Circuit q g where
  gates := fun k => restrictGateLast hq val (c.gates k)
  out :=
    match c.out with
    | OutRef.const b => OutRef.const b
    | OutRef.wire w neg =>
      if hw : w.val = q then OutRef.const (Op2.applyNeg neg val)
      else if hw2 : w.val < q then OutRef.wire ⟨w.val, by omega⟩ neg
      else OutRef.wire ⟨w.val - 1, by omega⟩ neg

theorem gates_restrictLast {q g : Nat} (hq : 0 < q) (c : Circuit (q + 1) g) (val : Bool) (k : Fin g) :
    (c.restrictLast hq val).gates k = restrictGateLast hq val (c.gates k) := rfl

theorem out_restrictLast {q g : Nat} (hq : 0 < q) (c : Circuit (q + 1) g) (val : Bool) :
    (c.restrictLast hq val).out =
      match c.out with
      | OutRef.const b => OutRef.const b
      | OutRef.wire w neg =>
        if hw : w.val = q then OutRef.const (Op2.applyNeg neg val)
        else if hw2 : w.val < q then OutRef.wire ⟨w.val, by omega⟩ neg
        else OutRef.wire ⟨w.val - 1, by omega⟩ neg := rfl

/-- Append `val` as coordinate `q` of `x : Fin q → Bool`. -/
def snoc {q : Nat} (x : Fin q → Bool) (val : Bool) : Fin (q + 1) → Bool :=
  fun i => if h : i.val < q then x ⟨i.val, h⟩ else val

theorem evalWire_restrictLast {q g : Nat} (hq : 0 < q) (c : Circuit (q + 1) g)
    (val : Bool) (x : Fin q → Bool) :
    ∀ (w : Fin (q + g)),
      (c.restrictLast hq val).evalWire x w =
        if w.val < q then c.evalWire (snoc x val) ⟨w.val, by omega⟩
        else c.evalWire (snoc x val) ⟨w.val + 1, by omega⟩ := by
  have hmain : ∀ m (w : Fin (q + g)), w.val = m →
      (c.restrictLast hq val).evalWire x w =
        if w.val < q then c.evalWire (snoc x val) ⟨w.val, by omega⟩
        else c.evalWire (snoc x val) ⟨w.val + 1, by omega⟩ := by
    intro m
    refine Nat.strongRecOn m (fun m ih w hm => ?_)
    by_cases hlt : w.val < q
    · simp only [hlt, ↓reduceIte]
      rw [evalWire]; simp only [hlt, ↓reduceDIte]
      rw [evalWire]; simp only [show w.val < q + 1 by omega, ↓reduceDIte, snoc, hlt]
    · let k : Fin g := ⟨w.val - q, by omega⟩
      have hkm : q + k.val = m := by dsimp [k]; omega
      have hw_eq : w = ⟨q + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hw_eq, evalWire_gate]
      simp only [show ¬ ((⟨q + k.val, by omega⟩ : Fin (q + g)).val < q) by simp, ↓reduceIte]
      have hrhs : (⟨q + k.val + 1, by omega⟩ : Fin ((q + 1) + g)) = ⟨(q + 1) + k.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hrhs, evalWire_gate, gates_restrictLast]
      simp only [castWire]
      generalize c.gates k = gt
      have eval_nonq : ∀ (u : Fin ((q + 1) + k.val)) (hu : u.val ≠ q),
          (c.restrictLast hq val).evalWire x
            (if hu2 : u.val < q then ⟨u.val, by omega⟩
             else ⟨u.val - 1, by have := u.isLt; omega⟩) =
            c.evalWire (snoc x val) ⟨u.val, by have := u.isLt; omega⟩ := by
        intro u hu
        have hu_lt : u.val < (q + 1) + k.val := u.isLt
        by_cases hu2 : u.val < q
        · simp only [hu2, ↓reduceDIte]
          have hiu := ih u.val (by omega) ⟨u.val, by omega⟩ rfl
          simp only [hu2, ↓reduceIte] at hiu; exact hiu
        · simp only [hu2, ↓reduceDIte]
          have hiu := ih (u.val - 1) (by omega) ⟨u.val - 1, by omega⟩ rfl
          simp only [show ¬ (u.val - 1 < q) by omega, ↓reduceIte] at hiu
          rw [hiu]; congr 1; exact Fin.ext (by simp; omega)
      have eval_eqq : c.evalWire (snoc x val) ⟨q, by omega⟩ = val := by
        rw [evalWire_input (i := ⟨q, by omega⟩)]
        simp [snoc]
      unfold restrictGateLast
      by_cases hl : gt.lhs.val = q <;> by_cases hr : gt.rhs.val = q
      · simp only [hl, hr, ↓reduceDIte, Op2.eval_fixRightOp, Op2.eval_fixLeftOp]
        rw [eval_eqq]
      · have hR := eval_nonq gt.rhs hr
        by_cases hr2 : gt.rhs.val < q <;>
          simp only [hl, hr, hr2, ↓reduceDIte, Op2.eval_fixLeftOp] at hR ⊢ <;>
          rw [eval_eqq, hR]
      · have hL := eval_nonq gt.lhs hl
        by_cases hl2 : gt.lhs.val < q <;>
          simp only [hl, hl2, hr, ↓reduceDIte, Op2.eval_fixRightOp] at hL ⊢ <;>
          rw [hL, eval_eqq]
      · have hL := eval_nonq gt.lhs hl
        have hR := eval_nonq gt.rhs hr
        by_cases hl2 : gt.lhs.val < q <;> by_cases hr2 : gt.rhs.val < q <;>
          simp only [hl, hl2, hr, hr2, ↓reduceDIte] at hL hR ⊢ <;>
          rw [hL, hR]
  exact fun w => hmain w.val w rfl

theorem eval_restrictLast {q g : Nat} (hq : 0 < q) (c : Circuit (q + 1) g)
    (val : Bool) (x : Fin q → Bool) :
    (c.restrictLast hq val).eval x = c.eval (snoc x val) := by
  have hw := evalWire_restrictLast hq c val x
  unfold eval
  rw [out_restrictLast]
  cases hout : c.out with
  | const b => rfl
  | wire w neg =>
    by_cases hwk : w.val = q
    · simp only [hwk, ↓reduceDIte]
      have hcw : c.evalWire (snoc x val) w = c.evalWire (snoc x val) ⟨q, by omega⟩ :=
        congrArg (c.evalWire (snoc x val)) (Fin.ext hwk)
      rw [hcw, evalWire_input (i := ⟨q, by omega⟩)]
      simp [snoc]
    · by_cases hw2 : w.val < q
      · simp only [hwk, hw2, ↓reduceDIte]
        rw [hw ⟨w.val, by omega⟩]
        simp only [hw2, ↓reduceIte]
      · simp only [hwk, hw2, ↓reduceDIte]
        rw [hw ⟨w.val - 1, by omega⟩]
        simp only [show ¬ (w.val - 1 < q) by omega, ↓reduceIte]
        have : (⟨w.val - 1 + 1, by omega⟩ : Fin ((q + 1) + g)) = w := Fin.ext (by simp; omega)
        rw [this]

/-- Lower bound (`Theorem I-v7A`): if `f` is non-constant and `C(f) ≥ s`, then `C(f ∧ z) ≥ s + 1`. -/
theorem andPad_sizeGe {q s : Nat} (f : (Fin q → Bool) → Bool)
    (hnc : NonConstant f) (hge : SizeGe f s) : SizeGe (andPad f) (s + 1) := by
  have hq : 0 < q := by
    rcases hnc with ⟨x0, x1, hne⟩
    exact Classical.byContradiction (fun hq0 => by
      have hqeq : q = 0 := by omega
      subst hqeq
      apply hne; congr; funext i; exact Fin.elim0 i)
  intro g c hcomp
  have hx1 : ∃ x1 : Fin q → Bool, f x1 = true := by
    rcases hnc with ⟨a, b, hne⟩
    cases ha : f a <;> cases hb : f b
    · simp [ha, hb] at hne
    · exact ⟨b, hb⟩
    · exact ⟨a, ha⟩
    · simp [ha, hb] at hne
  have hsome_gate : ∃ k : Fin g, (c.gates k).lhs.val = q ∨ (c.gates k).rhs.val = q := by
    exact Classical.byContradiction (fun hnone => by
      have hno : ∀ k : Fin g, (c.gates k).lhs.val ≠ q ∧ (c.gates k).rhs.val ≠ q := by
        intro k
        exact ⟨fun h => hnone ⟨k, Or.inl h⟩, fun h => hnone ⟨k, Or.inr h⟩⟩
      have hindep : ∀ (x : Fin q → Bool) m (w : Fin ((q + 1) + g)), w.val = m → w.val ≠ q →
          c.evalWire (snoc x false) w = c.evalWire (snoc x true) w := by
        intro x m
        refine Nat.strongRecOn m (fun m ih w hm hw => ?_)
        by_cases hlt : w.val < q + 1
        · rw [evalWire]; simp only [hlt, ↓reduceDIte]
          rw [evalWire]; simp only [hlt, ↓reduceDIte]
          simp [snoc, show w.val < q by omega]
        · let k : Fin g := ⟨w.val - (q + 1), by omega⟩
          have hkm : (q + 1) + k.val = m := by dsimp [k]; omega
          have hw_eq : w = ⟨(q + 1) + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hw_eq, evalWire_gate, evalWire_gate]
          simp only [castWire]
          have ⟨hl, hr⟩ := hno k
          have hl_lt : (c.gates k).lhs.val < (q + 1) + k.val := (c.gates k).lhs.isLt
          have hr_lt : (c.gates k).rhs.val < (q + 1) + k.val := (c.gates k).rhs.isLt
          rw [ih (c.gates k).lhs.val (by omega) ⟨(c.gates k).lhs.val, by omega⟩ rfl hl,
              ih (c.gates k).rhs.val (by omega) ⟨(c.gates k).rhs.val, by omega⟩ rfl hr]
      rcases hx1 with ⟨x1, hfx1⟩
      have hdiff : c.eval (snoc x1 false) ≠ c.eval (snoc x1 true) := by
        rw [hcomp, hcomp]; simp [andPad, snoc, hfx1]
      cases hout : c.out with
      | const b => simp [eval, hout] at hdiff
      | wire w neg =>
        by_cases hw : w.val = q
        · rcases hnc with ⟨a, b, hab⟩
          have eval_snoc_true : ∀ u : Fin q → Bool, c.eval (snoc u true) = Op2.applyNeg neg true := by
            intro u
            simp only [eval, hout]
            have hcw : c.evalWire (snoc u true) w = c.evalWire (snoc u true) ⟨q, by omega⟩ :=
              congrArg (c.evalWire (snoc u true)) (Fin.ext hw)
            rw [hcw, evalWire_input (i := ⟨q, by omega⟩)]; simp [snoc]
          have f_eq : ∀ u : Fin q → Bool, f u = Op2.applyNeg neg true := by
            intro u
            have hcu := hcomp (snoc u true)
            simp only [andPad, snoc, Nat.lt_irrefl, ↓reduceDIte, Bool.and_true] at hcu
            have : (fun i : Fin q => if h : i.val < q then u ⟨i.val, h⟩ else true) = u := by
              funext i; simp [i.isLt]
            rw [this] at hcu
            exact hcu.symm.trans (eval_snoc_true u)
          exact hab ((f_eq a).trans (f_eq b).symm)
        · exact hdiff (by simp only [eval, hout]; rw [hindep x1 w.val w rfl hw]))
  rcases hsome_gate with ⟨k, hk⟩
  let c1 := c.restrictLast hq true
  have hc1_comp : c1.Computes f := by
    intro x
    rw [eval_restrictLast, hcomp]
    simp only [andPad, snoc, Nat.lt_irrefl, ↓reduceDIte, Bool.and_true]
    have : (fun i : Fin q => if h : i.val < q then x ⟨i.val, h⟩ else true) = x := by
      funext i; simp [i.isLt]
    rw [this]
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k)
  have hfixL : ∀ (op : Op2) (b : Bool), (op.fixLeftOp b).isDegenerate = true := by
    intro op b; rcases op with ⟨a1, a2, a3, a4⟩
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases b <;> decide
  have hfixR : ∀ (op : Op2) (b : Bool), (op.fixRightOp b).isDegenerate = true := by
    intro op b; rcases op with ⟨a1, a2, a3, a4⟩
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases b <;> decide
  have hdeg : (c1.gates k).op.isDegenerate = true := by
    rw [gates_restrictLast]
    unfold restrictGateLast
    generalize c.gates k = gt at hk ⊢
    rcases hk with hl | hr
    · by_cases hr' : gt.rhs.val = q
      · simp only [hl, hr', ↓reduceDIte]; exact hfixR _ _
      · by_cases hr2 : gt.rhs.val < q <;> simp only [hl, hr', hr2, ↓reduceDIte] <;> exact hfixL _ _
    · by_cases hl' : gt.lhs.val = q
      · simp only [hl', hr, ↓reduceDIte]; exact hfixR _ _
      · by_cases hl2 : gt.lhs.val < q <;> simp only [hl', hl2, hr, ↓reduceDIte] <;> exact hfixR _ _
  rcases Op2.degenerate_classification (c1.gates k).op hdeg with
    ⟨rc, hrc⟩ | ⟨rneg, hrl⟩ | ⟨rneg, hrr⟩
  · let c2 := c1.elimGateConst hq k rc
    have hc2 : c2.Computes f := fun x => by
      rw [eval_elimGateConst hq c1 k rc x (by rw [evalWire_gate]; exact hrc _ _), hc1_comp]
    have hle := hge (g - 1) c2 hc2
    omega
  · let c2 := c1.elimGateWire k (c1.gates k).lhs rneg
    have hc2 : c2.Computes f := fun x => by
      rw [eval_elimGateWire c1 k (c1.gates k).lhs rneg x (by rw [evalWire_gate]; exact hrl _ _), hc1_comp]
    have hle := hge (g - 1) c2 hc2
    omega
  · let c2 := c1.elimGateWire k (c1.gates k).rhs rneg
    have hc2 : c2.Computes f := fun x => by
      rw [eval_elimGateWire c1 k (c1.gates k).rhs rneg x (by rw [evalWire_gate]; exact hrr _ _), hc1_comp]
    have hle := hge (g - 1) c2 hc2
    omega

end Circuit
end McspLean
