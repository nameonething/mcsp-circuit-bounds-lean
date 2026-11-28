import McspLean.B2Circuit
import McspLean.AffinePairTest
import McspLean.AffineMaps

/-!
# Structural Theorems & Barriers on Levin's 50-Year MCSP NP-Completeness Question

Zero-dependency Lean 4 formalization of:
1. **Exact Point-Toggle & Hamming-Lipschitz Bounds** (`sizeLe_toggle`, `sizeLe_hamming`,
   `circuit_lipschitz_gap`): flipping a single truth-table row costs at most `q` $B_2$ gates,
   hence `|C(f) - C(g)| ≤ q · d_H(f, g)`.
2. **Clause-Presence Table Counterexample (v17 §4)** (`badClauseTable_unsat`,
   `badClauseTable_block_balanced`, `badClauseTable_sizeLe_one`, `badClauseTable_sizeGe_one`,
   `clause_table_soundness_refuted`): for every `k ≥ 1`, `f(a,b,c,σ) = σ₀ ⊕ b₀` is an
   UNSAT, block-balanced 3-SAT clause table of exact $B_2$ complexity `1`.
3. **Unconditional Constant-Gap One-Clause Sensitivity Theorem (v17 §4)**
   (`constant_gap_one_clause_sensitivity`, `fixed_threshold_gap_sensitivity_corollary`):
   for any constant-gap `p/r > 1` reduction from `d`-CNF SAT to MCSP, inserting all `2^d`
   sign clauses on a fixed `d`-tuple forces some single-clause insertion to satisfy
   `(p - r) * s₀ < r * q * h + (r + 2^d * (p - r)) * b`.
4. **Uniform-Parameter Karp Reduction Barrier** (`trivUnsat3CNF_unsat`, `restrictMany_sizeLe`,
   `uniform_param_karp_forces_explicit_lower_bound`): any deterministic many-one reduction
   from 3-SAT to total $B_2$-MCSP whose `(q, s)` depend only on `(v, m)` forces explicit
   circuit lower bounds `> s` on the trivial UNSAT family `trivUnsat3CNF v m` (and on the
   single uniform combined function `L_R`). The first half is a direct unfolding of soundness
   on one UNSAT formula. The informal link from Karp hardness to `E`-computable circuit lower
   bounds via the Dell–van Melkebeek density theorem is commentary and is NOT formalized.
-/

namespace McspLean

/-! ### Part 1: Point-Toggle & Hamming-Distance Circuit-Size Lipschitz Bounds -/

/-- Computable decidable equality on `Fin q → Bool`. -/
def vecEqBool {q : Nat} (x a : Fin q → Bool) : Bool :=
  (List.finRange q).all (fun i => x i == a i)

theorem vecEqBool_eq_true_iff {q : Nat} (x a : Fin q → Bool) :
    vecEqBool x a = true ↔ x = a := by
  unfold vecEqBool
  rw [List.all_eq_true]
  constructor
  · intro hall; funext i
    have hi := hall i (List.mem_finRange i)
    exact eq_of_beq hi
  · intro heq i _; subst heq; exact beq_self_eq_true _

instance {q : Nat} : DecidableEq (Fin q → Bool) := fun x a =>
  if h : vecEqBool x a = true then
    isTrue ((vecEqBool_eq_true_iff x a).mp h)
  else
    isFalse (fun heq => h ((vecEqBool_eq_true_iff x a).mpr heq))

/-- Flip the truth-table entry of `f` at the single point `a : Fin q → Bool`. -/
def togglePoint {q : Nat} (f : (Fin q → Bool) → Bool) (a : Fin q → Bool)
    (x : Fin q → Bool) : Bool :=
  if x = a then !(f x) else f x

theorem togglePoint_eq_xor {q : Nat} (f : (Fin q → Bool) → Bool) (a x : Fin q → Bool) :
    togglePoint f a x = (f x ^^ decide (x = a)) := by
  unfold togglePoint
  by_cases h : x = a
  · simp [h]
  · simp [h]

theorem applyNeg_not_eq {a b : Bool} : Op2.applyNeg (!a) b = (b == a) := by
  cases a <;> cases b <;> rfl

namespace Circuit

/-- Size-`(q - 1)` $B_2$ circuit computing the exact point indicator `decide (x = a)` for `q ≥ 1`. -/
def pointIndicatorCircuit {q : Nat} (hq : 1 ≤ q) (a : Fin q → Bool) : Circuit q (q - 1) where
  gates := fun j =>
    if h0 : j.val = 0 then
      ⟨(Op2.andOp.absorbLeft (!(a ⟨0, by omega⟩))).absorbRight (!(a ⟨1, by omega⟩)),
       ⟨0, by omega⟩, ⟨1, by omega⟩⟩
    else
      ⟨Op2.andOp.absorbRight (!(a ⟨j.val + 1, by omega⟩)),
       ⟨q + (j.val - 1), by omega⟩, ⟨j.val + 1, by omega⟩⟩
  out :=
    if h1 : q = 1 then
      OutRef.wire ⟨0, by omega⟩ (!(a ⟨0, by omega⟩))
    else
      OutRef.wire ⟨q + (q - 2), by omega⟩ false

theorem eval_pointIndicatorCircuit {q : Nat} (hq : 1 ≤ q) (a : Fin q → Bool)
    (x : Fin q → Bool) :
    (pointIndicatorCircuit hq a).eval x = decide (x = a) := by
  by_cases h1 : q = 1
  · subst h1
    unfold eval pointIndicatorCircuit
    simp only [↓reduceDIte]
    rw [evalWire_input_of_lt _ x _ (by simp only; omega), applyNeg_not_eq]
    by_cases hx : x = a
    · subst hx; simp
    · have hne0 : x ⟨0, by omega⟩ ≠ a ⟨0, by omega⟩ := fun h0 =>
        hx (funext (fun i => by
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
          rw [hi]; exact h0))
      rw [decide_eq_false hx, beq_false_of_ne hne0]
  · have hq2 : 2 ≤ q := by omega
    -- Induction on gate index `j < q - 1`: gate `j` computes `∀ i ≤ j + 1, x i = a i`
    have hgate : ∀ (j : Nat) (hj : j < q - 1),
        (pointIndicatorCircuit hq a).evalWire x ⟨q + j, by omega⟩ = true ↔
        (∀ i : Fin q, i.val ≤ j + 1 → x i = a i) := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hweq : (⟨q + 0, by omega⟩ : Fin (q + (q - 1))) =
            ⟨q + (⟨0, hj⟩ : Fin (q - 1)).val, by omega⟩ := rfl
        rw [hweq, evalWire_gate]
        have hg0 : (pointIndicatorCircuit hq a).gates ⟨0, hj⟩ =
            ⟨(Op2.andOp.absorbLeft (!(a ⟨0, by omega⟩))).absorbRight (!(a ⟨1, by omega⟩)),
             ⟨0, by omega⟩, ⟨1, by omega⟩⟩ := by
          simp [pointIndicatorCircuit]
        rw [hg0]
        simp only [castWire, Op2.eval_absorbRight, Op2.eval_absorbLeft, Op2.eval_andOp]
        rw [evalWire_input_of_lt _ x _ (by simp only; omega), evalWire_input_of_lt _ x _ (by simp only; omega),
            applyNeg_not_eq, applyNeg_not_eq]
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨h0, h1'⟩ i hi
          by_cases hi0 : i.val = 0
          · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; exact h0
          · have : i = ⟨1, by omega⟩ := Fin.ext (show i.val = 1 by omega); rw [this]; exact h1'
        · intro hall
          exact ⟨hall ⟨0, by omega⟩ (by simp), hall ⟨1, by omega⟩ (by simp)⟩
      | succ j ih =>
        intro hj
        have hweq : (⟨q + (j + 1), by omega⟩ : Fin (q + (q - 1))) =
            ⟨q + (⟨j + 1, hj⟩ : Fin (q - 1)).val, by omega⟩ := rfl
        rw [hweq, evalWire_gate]
        have hgj : (pointIndicatorCircuit hq a).gates ⟨j + 1, hj⟩ =
            ⟨Op2.andOp.absorbRight (!(a ⟨j + 2, by omega⟩)),
             ⟨q + j, by simp only; omega⟩, ⟨j + 2, by simp only; omega⟩⟩ := by
          unfold pointIndicatorCircuit
          simp only [show ¬ ((⟨j + 1, hj⟩ : Fin (q - 1)).val = 0) by simp, ↓reduceDIte]
          rfl
        rw [hgj]
        simp only [castWire, Op2.eval_absorbRight, Op2.eval_andOp]
        rw [evalWire_input_of_lt _ x ⟨j + 2, by omega⟩ (by simp only; omega), applyNeg_not_eq, Bool.and_eq_true, beq_iff_eq, ih (by omega)]
        constructor
        · rintro ⟨hprev, hlast⟩ i hi
          by_cases hle : i.val ≤ j + 1
          · exact hprev i hle
          · have : i = ⟨j + 2, by omega⟩ := Fin.ext (show i.val = j + 2 by omega); rw [this]; exact hlast
        · intro hall
          exact ⟨fun i hi => hall i (by omega), hall ⟨j + 2, by omega⟩ (by simp)⟩
    have hout : (pointIndicatorCircuit hq a).eval x =
        (pointIndicatorCircuit hq a).evalWire x ⟨q + (q - 2), by omega⟩ := by
      unfold eval pointIndicatorCircuit
      simp only [h1, ↓reduceDIte, Op2.applyNeg_false]
    rw [hout]
    have hiff := hgate (q - 2) (by omega)
    by_cases hx : x = a
    · rw [decide_eq_true hx]
      exact hiff.mpr (fun i _ => by rw [hx])
    · rw [decide_eq_false hx]
      cases hval : (pointIndicatorCircuit hq a).evalWire x ⟨q + (q - 2), by omega⟩
      · rfl
      · exfalso
        have hall := hiff.mp hval
        exact hx (funext (fun i => hall i (by have := i.isLt; omega)))

/-- Shift a wire of `pointIndicatorCircuit` (arity `q`, `q - 1` gates) past `g` existing gates. -/
def shiftIndWire {q g j : Nat} (u : Fin (q + j)) : Fin (q + (g + j)) :=
  if h : u.val < q then
    ⟨u.val, by omega⟩
  else
    ⟨u.val + g, by have := u.isLt; omega⟩

/-- Append a point-indicator and one XOR gate to `c : Circuit q g`, flipping only row `a`
    at an exact cost of `+ q` gates (`g + q` total). -/
def togglePointCircuit {q g : Nat} (hq : 1 ≤ q) (c : Circuit q g) (a : Fin q → Bool) :
    Circuit q (g + q) :=
  let ind := pointIndicatorCircuit hq a
  let indOutW : Fin (q + (g + (q - 1))) :=
    if h1 : q = 1 then ⟨0, by omega⟩ else ⟨q + (g + (q - 2)), by omega⟩
  let indOutNeg : Bool := if q = 1 then !(a ⟨0, by omega⟩) else false
  { gates := fun idx =>
      if hlt : idx.val < g then
        let gt := c.gates ⟨idx.val, hlt⟩
        ⟨gt.op, ⟨gt.lhs.val, by have := gt.lhs.isLt; omega⟩,
                ⟨gt.rhs.val, by have := gt.rhs.isLt; omega⟩⟩
      else if hmid : idx.val < g + (q - 1) then
        let j : Fin (q - 1) := ⟨idx.val - g, by omega⟩
        let gt := ind.gates j
        ⟨gt.op,
         ⟨(shiftIndWire (g := g) gt.lhs).val, by have := (shiftIndWire (g := g) gt.lhs).isLt; dsimp [j] at *; omega⟩,
         ⟨(shiftIndWire (g := g) gt.rhs).val, by have := (shiftIndWire (g := g) gt.rhs).isLt; dsimp [j] at *; omega⟩⟩
      else
        -- Final gate at index `g + (q - 1)`: XOR `c.out` with `ind.out`!
        let indW : Fin (q + idx.val) := ⟨indOutW.val, by have := indOutW.isLt; omega⟩
        match c.out with
        | OutRef.const b =>
          ⟨(Op2.xorOp.fixLeftOp b).absorbRight indOutNeg, ⟨0, by omega⟩, indW⟩
        | OutRef.wire w neg =>
          ⟨(Op2.xorOp.absorbLeft neg).absorbRight indOutNeg,
           ⟨w.val, by have := w.isLt; omega⟩, indW⟩
    out := OutRef.wire ⟨q + (g + (q - 1)), by omega⟩ false }

theorem eval_togglePointCircuit {q g : Nat} (hq : 1 ≤ q) (c : Circuit q g)
    (a : Fin q → Bool) (x : Fin q → Bool) :
    (togglePointCircuit hq c a).eval x = togglePoint (c.eval) a x := by
  let ind := pointIndicatorCircuit hq a
  let cNew := togglePointCircuit hq c a
  -- 1. First `g` gates agree with `c`
  have hprefix : ∀ (n0 : Nat) (w : Fin (q + g)), w.val = n0 →
      cNew.evalWire x ⟨w.val, by have := w.isLt; omega⟩ = c.evalWire x w := by
    intro n0
    refine Nat.strongRecOn n0 (fun n0 ih w hwn => ?_)
    by_cases hlt : w.val < q
    · exact (evalWire_input_of_lt cNew x _ hlt).trans (evalWire_input_of_lt c x w hlt).symm
    · let j : Fin g := ⟨w.val - q, by omega⟩
      have hw_eq : w = ⟨q + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hw_eq' : (⟨w.val, by have := w.isLt; omega⟩ : Fin (q + (g + q))) =
          ⟨q + (⟨j.val, by omega⟩ : Fin (g + q)).val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hlhs : cNew.evalWire x ⟨w.val, by have := w.isLt; omega⟩ =
          cNew.evalWire x ⟨q + (⟨j.val, by omega⟩ : Fin (g + q)).val, by omega⟩ := congrArg _ hw_eq'
      have hrhs : c.evalWire x w = c.evalWire x ⟨q + j.val, by omega⟩ := congrArg _ hw_eq
      rw [hlhs, hrhs, evalWire_gate, evalWire_gate]
      have hgate : cNew.gates ⟨j.val, by omega⟩ =
          let gt := c.gates j
          ⟨gt.op, ⟨gt.lhs.val, by have := gt.lhs.isLt; omega⟩,
                  ⟨gt.rhs.val, by have := gt.rhs.isLt; omega⟩⟩ := by
        unfold cNew togglePointCircuit; simp only [j.isLt, ↓reduceDIte]
      rw [hgate]; simp only [castWire]
      have hl_lt : (c.gates j).lhs.val < n0 := by have := (c.gates j).lhs.isLt; dsimp [j] at *; omega
      have hr_lt : (c.gates j).rhs.val < n0 := by have := (c.gates j).rhs.isLt; dsimp [j] at *; omega
      rw [ih (c.gates j).lhs.val hl_lt ⟨(c.gates j).lhs.val, by omega⟩ rfl,
          ih (c.gates j).rhs.val hr_lt ⟨(c.gates j).rhs.val, by omega⟩ rfl]
  -- 2. Shifted indicator wires agree with `ind`
  have hind : ∀ (n0 : Nat) (w : Fin (q + (q - 1))), w.val = n0 →
      cNew.evalWire x ⟨(shiftIndWire (g := g) w).val, by have := (shiftIndWire (g := g) w).isLt; omega⟩ =
        ind.evalWire x w := by
    intro n0
    refine Nat.strongRecOn n0 (fun n0 ih w hwn => ?_)
    by_cases hlt : w.val < q
    · have hsh : (shiftIndWire (g := g) w).val = w.val := by simp [shiftIndWire, hlt]
      have h1 := evalWire_input_of_lt cNew x
        ⟨(shiftIndWire (g := g) w).val, by have := (shiftIndWire (g := g) w).isLt; omega⟩
        (show (⟨(shiftIndWire (g := g) w).val, by have := (shiftIndWire (g := g) w).isLt; omega⟩ : Fin (q + (g + q))).val < q by simp only; omega)
      have h2 := evalWire_input_of_lt ind x w hlt
      rw [h1, h2]; congr 1; exact Fin.ext (by simp only; omega)
    · let j : Fin (q - 1) := ⟨w.val - q, by omega⟩
      have hw_eq : w = ⟨q + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hsh_eq : (⟨(shiftIndWire (g := g) w).val, by have := (shiftIndWire (g := g) w).isLt; omega⟩ : Fin (q + (g + q))) =
          ⟨q + (⟨g + j.val, by omega⟩ : Fin (g + q)).val, by omega⟩ := by
        apply Fin.ext; unfold shiftIndWire; simp only [hlt, ↓reduceDIte]; dsimp [j]; omega
      have hlhs : cNew.evalWire x ⟨(shiftIndWire (g := g) w).val, by have := (shiftIndWire (g := g) w).isLt; omega⟩ =
          cNew.evalWire x ⟨q + (⟨g + j.val, by omega⟩ : Fin (g + q)).val, by omega⟩ := congrArg _ hsh_eq
      have hrhs : ind.evalWire x w = ind.evalWire x ⟨q + j.val, by omega⟩ := congrArg _ hw_eq
      rw [hlhs, hrhs, evalWire_gate, evalWire_gate]
      have hgate : cNew.gates ⟨g + j.val, by omega⟩ =
          let gt := ind.gates j
          ⟨gt.op,
           ⟨(shiftIndWire (g := g) gt.lhs).val, by have := (shiftIndWire (g := g) gt.lhs).isLt; omega⟩,
           ⟨(shiftIndWire (g := g) gt.rhs).val, by have := (shiftIndWire (g := g) gt.rhs).isLt; omega⟩⟩ := by
        unfold cNew togglePointCircuit
        simp only [show ¬ (g + j.val < g) by omega, show g + j.val < g + (q - 1) by omega, ↓reduceDIte]
        have hjeq : (⟨g + j.val - g, by omega⟩ : Fin (q - 1)) = j := Fin.ext (Nat.add_sub_cancel_left g j.val)
        have hfun : ∀ (j1 : Fin (q - 1)) (hj1 : j1 = j),
            (let gt := ind.gates j1
             (⟨gt.op,
               ⟨(shiftIndWire (g := g) gt.lhs).val, by have := (shiftIndWire (g := g) gt.lhs).isLt; subst hj1; omega⟩,
               ⟨(shiftIndWire (g := g) gt.rhs).val, by have := (shiftIndWire (g := g) gt.rhs).isLt; subst hj1; omega⟩⟩ : Gate q (g + j.val))) =
            (let gt := ind.gates j
             ⟨gt.op,
              ⟨(shiftIndWire (g := g) gt.lhs).val, by have := (shiftIndWire (g := g) gt.lhs).isLt; omega⟩,
              ⟨(shiftIndWire (g := g) gt.rhs).val, by have := (shiftIndWire (g := g) gt.rhs).isLt; omega⟩⟩) := by
          intro j1 hj1; subst hj1; rfl
        exact hfun ⟨g + j.val - g, by omega⟩ hjeq
      rw [hgate]; simp only [castWire]
      have hl_lt : (ind.gates j).lhs.val < n0 := by have := (ind.gates j).lhs.isLt; dsimp [j] at *; omega
      have hr_lt : (ind.gates j).rhs.val < n0 := by have := (ind.gates j).rhs.isLt; dsimp [j] at *; omega
      have hcast_sh : ∀ (u : Fin (q + j.val)),
          (⟨(shiftIndWire (g := g) u).val, by have := (shiftIndWire (g := g) u).isLt; omega⟩ : Fin (q + (g + q))) =
          ⟨(shiftIndWire (g := g) (⟨u.val, by have := u.isLt; omega⟩ : Fin (q + (q - 1)))).val,
           by have := (shiftIndWire (g := g) (⟨u.val, by have := u.isLt; omega⟩ : Fin (q + (q - 1)))).isLt; omega⟩ := by
        intro u; apply Fin.ext; unfold shiftIndWire; by_cases h1 : u.val < q <;> simp [h1]
      rw [hcast_sh (ind.gates j).lhs, hcast_sh (ind.gates j).rhs]
      rw [ih (ind.gates j).lhs.val hl_lt ⟨(ind.gates j).lhs.val, by omega⟩ rfl,
          ih (ind.gates j).rhs.val hr_lt ⟨(ind.gates j).rhs.val, by omega⟩ rfl]
  -- 3. Evaluate the indicator output wire in cNew
  have hind_out :
      Op2.applyNeg (if q = 1 then !(a ⟨0, by omega⟩) else false)
        (cNew.evalWire x
          ⟨(if h1 : q = 1 then (⟨0, by omega⟩ : Fin (q + (g + (q - 1)))) else ⟨q + (g + (q - 2)), by omega⟩).val,
           by by_cases h1 : q = 1 <;> simp [h1] <;> omega⟩) =
      decide (x = a) := by
    rw [← eval_pointIndicatorCircuit hq a x]
    unfold eval
    by_cases h1 : q = 1
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
      have h1' : cNew.evalWire x ⟨0, by omega⟩ = x ⟨0, by omega⟩ :=
        evalWire_input_of_lt cNew x ⟨0, by omega⟩ (by simp only; omega)
      have h2' : (pointIndicatorCircuit hq a).out = OutRef.wire ⟨0, by omega⟩ (!(a ⟨0, by omega⟩)) := by
        simp [pointIndicatorCircuit, h1]
      rw [h2']; dsimp only
      rw [h1', evalWire_input_of_lt _ x ⟨0, by omega⟩ (by simp only; omega)]
    · simp only [h1, ↓reduceDIte, ↓reduceIte, Op2.applyNeg_false]
      have h2' : (pointIndicatorCircuit hq a).out = OutRef.wire ⟨q + (q - 2), by omega⟩ false := by
        simp [pointIndicatorCircuit, h1]
      rw [h2']; dsimp only; simp only [Op2.applyNeg_false]
      have hsh : (shiftIndWire (g := g) (⟨q + (q - 2), by omega⟩ : Fin (q + (q - 1)))).val = q + (g + (q - 2)) := by
        unfold shiftIndWire; simp only [show ¬ (q + (q - 2) < q) by omega, ↓reduceDIte]; omega
      have hweq : (⟨q + (g + (q - 2)), by omega⟩ : Fin (q + (g + q))) =
          ⟨(shiftIndWire (g := g) (⟨q + (q - 2), by omega⟩ : Fin (q + (q - 1)))).val,
           by have := (shiftIndWire (g := g) (⟨q + (q - 2), by omega⟩ : Fin (q + (q - 1)))).isLt; omega⟩ :=
        Fin.ext hsh.symm
      rw [hweq]
      exact hind (q + (q - 2)) ⟨q + (q - 2), by omega⟩ rfl
  -- 4. Evaluate final XOR gate at index `g + (q - 1)`
  rw [togglePoint_eq_xor]
  have hout_cNew : cNew.eval x = cNew.evalWire x ⟨q + (⟨g + (q - 1), by omega⟩ : Fin (g + q)).val, by omega⟩ := by
    unfold cNew eval togglePointCircuit; simp only [Op2.applyNeg_false]
  rw [hout_cNew, evalWire_gate]
  have hgate_last : cNew.gates ⟨g + (q - 1), by omega⟩ =
      match c.out with
      | OutRef.const b =>
        ⟨(Op2.xorOp.fixLeftOp b).absorbRight (if q = 1 then !(a ⟨0, by omega⟩) else false),
         ⟨0, by omega⟩,
         ⟨(if h1 : q = 1 then (⟨0, by omega⟩ : Fin (q + (g + (q - 1)))) else ⟨q + (g + (q - 2)), by omega⟩).val,
          by by_cases h1 : q = 1 <;> simp [h1] <;> omega⟩⟩
      | OutRef.wire w neg =>
        ⟨(Op2.xorOp.absorbLeft neg).absorbRight (if q = 1 then !(a ⟨0, by omega⟩) else false),
         ⟨w.val, by have := w.isLt; simp only; omega⟩,
         ⟨(if h1 : q = 1 then (⟨0, by omega⟩ : Fin (q + (g + (q - 1)))) else ⟨q + (g + (q - 2)), by omega⟩).val,
          by by_cases h1 : q = 1 <;> simp [h1] <;> omega⟩⟩ := by
    unfold cNew togglePointCircuit
    simp only [show ¬ (g + (q - 1) < g) by omega, show ¬ (g + (q - 1) < g + (q - 1)) by omega, ↓reduceDIte]
  rw [hgate_last]
  unfold eval
  cases hout : c.out with
  | const b =>
    simp only [castWire, Op2.eval_absorbRight, Op2.eval_fixLeftOp, Op2.eval_xorOp]
    rw [hind_out]
  | wire w neg =>
    simp only [castWire, Op2.eval_absorbRight, Op2.eval_absorbLeft, Op2.eval_xorOp]
    rw [hprefix w.val w rfl, hind_out]

/-- **Point-Toggle Theorem (`sizeLe_toggle`):**
    Toggling a single row of any `q`-input Boolean function (`q ≥ 1`) increases its $B_2$
    circuit size by at most `q` gates. -/
theorem sizeLe_toggle {q : Nat} (hq : 1 ≤ q) (f : (Fin q → Bool) → Bool)
    (a : Fin q → Bool) (s : Nat) (hle : SizeLe f s) :
    SizeLe (togglePoint f a) (s + q) := by
  rcases hle with ⟨g, hg, c, hcomp⟩
  refine ⟨g + q, by omega, togglePointCircuit hq c a, fun x => ?_⟩
  rw [eval_togglePointCircuit hq c a x]
  unfold togglePoint
  rw [hcomp x]

end Circuit

/-- Enumerate all `2^q` assignments `Fin q → Bool`. -/
def allAssignments : (q : Nat) → List (Fin q → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | q + 1 =>
    (allAssignments q).map (fun x i => if h : i.val < q then x ⟨i.val, h⟩ else false) ++
    (allAssignments q).map (fun x i => if h : i.val < q then x ⟨i.val, h⟩ else true)

theorem mem_allAssignments : ∀ (q : Nat) (x : Fin q → Bool), x ∈ allAssignments q := by
  intro q
  induction q with
  | zero =>
    intro x; simp only [allAssignments, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ q ih =>
    intro x
    let x0 : Fin q → Bool := fun i => x ⟨i.val, by omega⟩
    have hx0 : x0 ∈ allAssignments q := ih x0
    simp only [allAssignments, List.mem_append, List.mem_map]
    cases hlast : x ⟨q, by omega⟩
    · left
      refine ⟨x0, hx0, funext (fun i => ?_)⟩
      by_cases hlt : i.val < q
      · simp [x0, hlt]
      · have hi : i = ⟨q, by omega⟩ := Fin.ext (show i.val = q by have := i.isLt; omega)
        simp only [hlt, ↓reduceDIte]; rw [hi, hlast]
    · right
      refine ⟨x0, hx0, funext (fun i => ?_)⟩
      by_cases hlt : i.val < q
      · simp [x0, hlt]
      · have hi : i = ⟨q, by omega⟩ := Fin.ext (show i.val = q by have := i.isLt; omega)
        simp only [hlt, ↓reduceDIte]; rw [hi, hlast]

/-- Exact Hamming distance between two `q`-input Boolean truth tables. -/
def hammingDist {q : Nat} (f g : (Fin q → Bool) → Bool) : Nat :=
  ((allAssignments q).filter (fun x => f x != g x)).length

/-- **Exact Hamming-Distance Circuit-Size Lipschitz Theorem:**
    For any two `q`-input Boolean functions (`q ≥ 1`),
    `SizeLe f s → SizeLe g (s + q * hammingDist f g)`. -/
theorem sizeLe_hamming {q : Nat} (hq : 1 ≤ q) (f g : (Fin q → Bool) → Bool) (s : Nat)
    (hle : Circuit.SizeLe f s) :
    Circuit.SizeLe g (s + q * hammingDist f g) := by
  have hgen : ∀ (l : List (Fin q → Bool)) (f0 : (Fin q → Bool) → Bool) (s0 : Nat),
      (∀ x, f0 x ≠ g x → x ∈ l) → Circuit.SizeLe f0 s0 →
      Circuit.SizeLe g (s0 + q * l.length) := by
    intro l
    induction l with
    | nil =>
      intro f0 s0 hcov hf0
      have heq : f0 = g := funext (fun x => Classical.byContradiction (fun hne => by
        have := hcov x hne; simp at this))
      subst heq; simpa using hf0
    | cons a rest ih =>
      intro f0 s0 hcov hf0
      simp only [List.length_cons]
      by_cases ha : f0 a = g a
      · have hcov' : ∀ x, f0 x ≠ g x → x ∈ rest := fun x hne => by
          rcases List.mem_cons.mp (hcov x hne) with rfl | hr
          · exact absurd ha hne
          · exact hr
        rcases ih f0 s0 hcov' hf0 with ⟨g0, hg0, c0, hc0⟩
        have hmul : q * rest.length ≤ q * (rest.length + 1) := Nat.mul_le_mul_left q (by omega)
        exact ⟨g0, by omega, c0, hc0⟩
      · let f1 := togglePoint f0 a
        have hf1 : Circuit.SizeLe f1 (s0 + q) := Circuit.sizeLe_toggle hq f0 a s0 hf0
        have hcov' : ∀ x, f1 x ≠ g x → x ∈ rest := fun x hne => by
          by_cases hxa : x = a
          · subst hxa
            exfalso; apply hne; unfold f1 togglePoint; simp only [↓reduceIte]
            cases hf0a : f0 x <;> cases hgx : g x <;> simp [hf0a, hgx] at ha ⊢
          · have hne0 : f0 x ≠ g x := by simpa [f1, togglePoint, hxa] using hne
            rcases List.mem_cons.mp (hcov x hne0) with rfl | hr
            · exact absurd rfl hxa
            · exact hr
        rcases ih f1 (s0 + q) hcov' hf1 with ⟨g0, hg0, c0, hc0⟩
        have hmul : s0 + q + q * rest.length = s0 + q * (rest.length + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        exact ⟨g0, by omega, c0, hc0⟩
  apply hgen ((allAssignments q).filter (fun x => f x != g x)) f s _ hle
  intro x hne
  exact List.mem_filter.mpr ⟨mem_allAssignments q x, by simp [bne_iff_ne, hne]⟩

/-- Lipschitz lower-bound comparison: `SizeLe f s1 → SizeGe g s2 → s2 ≤ s1 + q * hammingDist f g`. -/
theorem circuit_lipschitz_gap {q : Nat} (hq : 1 ≤ q) {f g : (Fin q → Bool) → Bool}
    {s1 s2 : Nat} (hle : Circuit.SizeLe f s1) (hge : Circuit.SizeGe g s2) :
    s2 ≤ s1 + q * hammingDist f g := by
  rcases sizeLe_hamming hq f g s1 hle with ⟨gc, hgc, c, hcomp⟩
  have := hge gc c hcomp
  omega

/-! ### Part 2: v17 Balanced Size-1 UNSAT Clause-Presence Table Counterexample -/

/-- Pack `(a, b, c, σ)` (`a, b, c : Fin k → Bool`, `σ : Fin 3 → Bool`) into `Fin (3 * k + 3) → Bool`. -/
def packClauseInput {k : Nat} (a b c : Fin k → Bool) (σ : Fin 3 → Bool) :
    Fin (3 * k + 3) → Bool :=
  fun i =>
    if h1 : i.val < k then a ⟨i.val, h1⟩
    else if h2 : i.val < 2 * k then b ⟨i.val - k, by omega⟩
    else if h3 : i.val < 3 * k then c ⟨i.val - 2 * k, by omega⟩
    else σ ⟨i.val - 3 * k, by omega⟩

/-- A clause-presence table `f : (Fin (3*k+3) → Bool) → Bool` is satisfiable iff there exist
    three group assignments `A, B, D : (Fin k → Bool) → Bool` avoiding all present clauses. -/
def ClauseTableSat {k : Nat} (f : (Fin (3 * k + 3) → Bool) → Bool) : Prop :=
  ∃ (A B D : (Fin k → Bool) → Bool),
    ∀ (a b c : Fin k → Bool),
      f (packClauseInput a b c (fun s =>
        if s.val = 0 then A a else if s.val = 1 then B b else D c)) = false

/-- The v17 counterexample table `f(a, b, c, σ) = σ₀ ^^ b₀` (on `3k + 3` inputs, `k ≥ 1`). -/
def badClauseTable (k : Nat) (hk : 1 ≤ k) (x : Fin (3 * k + 3) → Bool) : Bool :=
  x ⟨3 * k, by omega⟩ ^^ x ⟨k, by omega⟩

/-- **UNSAT Proof:** `badClauseTable k` is unsatisfiable for every `k ≥ 1`. -/
theorem badClauseTable_unsat (k : Nat) (hk : 1 ≤ k) :
    ¬ ClauseTableSat (badClauseTable k hk) := by
  rintro ⟨A, B, D, hsat⟩
  let z0 : Fin k → Bool := fun _ => false
  let e0 : Fin k → Bool := fun i => i.val == 0
  have h1 := hsat z0 z0 z0
  have h2 := hsat z0 e0 z0
  unfold badClauseTable packClauseInput at h1 h2
  simp only [show ¬ (3 * k < k) by omega, show ¬ (3 * k < 2 * k) by omega,
             show ¬ (3 * k < 3 * k) by omega, show ¬ (k < k) by omega,
             show k < 2 * k by omega, ↓reduceDIte] at h1 h2
  have hsub1 : 3 * k - 3 * k = 0 := Nat.sub_self (3 * k)
  have hsub2 : k - k = 0 := Nat.sub_self k
  simp only [hsub1, hsub2, ↓reduceIte, z0, e0, beq_self_eq_true] at h1 h2
  generalize A (fun _ => false) = av at h1 h2
  cases av <;> simp at h1 h2

/-- **Block-Balanced Proof:** For every address triple `(a, b, c)`, exactly 4 of the 8 sign
    patterns `σ ∈ {0,1}³` are present (`true`) and 4 are absent (`false`). -/
theorem badClauseTable_block_balanced (k : Nat) (hk : 1 ≤ k) (a b c : Fin k → Bool) :
    ((allAssignments 3).filter (fun σ => badClauseTable k hk (packClauseInput a b c σ))).length = 4 := by
  have hev : ∀ σ : Fin 3 → Bool,
      badClauseTable k hk (packClauseInput a b c σ) = (σ ⟨0, Nat.zero_lt_succ 2⟩ ^^ b ⟨0, by omega⟩) := by
    intro σ
    unfold badClauseTable packClauseInput
    simp only [show ¬ (3 * k < k) by omega, show ¬ (3 * k < 2 * k) by omega,
               show ¬ (3 * k < 3 * k) by omega, show ¬ (k < k) by omega,
               show k < 2 * k by omega, ↓reduceDIte]
    have h1 : (⟨3 * k - 3 * k, by omega⟩ : Fin 3) = ⟨0, Nat.zero_lt_succ 2⟩ := Fin.ext (Nat.sub_self (3 * k))
    have h2 : (⟨k - k, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self k)
    rw [h1, h2]
  simp only [hev]
  have hF : ((allAssignments 3).filter (fun σ : Fin 3 → Bool => σ ⟨0, Nat.zero_lt_succ 2⟩ ^^ false)).length = 4 := by decide
  have hT : ((allAssignments 3).filter (fun σ : Fin 3 → Bool => σ ⟨0, Nat.zero_lt_succ 2⟩ ^^ true)).length = 4 := by decide
  cases b ⟨0, by omega⟩
  · exact hF
  · exact hT

/-- **Upper Bound (`C ≤ 1`):** `badClauseTable k` has an explicit 1-gate $B_2$ circuit. -/
theorem badClauseTable_sizeLe_one (k : Nat) (hk : 1 ≤ k) :
    Circuit.SizeLe (badClauseTable k hk) 1 := by
  let c : Circuit (3 * k + 3) 1 :=
    { gates := fun _ => ⟨Op2.xorOp, ⟨3 * k, by omega⟩, ⟨k, by omega⟩⟩
      out   := OutRef.wire ⟨(3 * k + 3) + 0, by omega⟩ false }
  refine ⟨1, Nat.le_refl 1, c, fun x => ?_⟩
  unfold Circuit.eval
  simp only [c, Op2.applyNeg_false]
  have hweq : (⟨3 * k + 3 + 0, by omega⟩ : Fin ((3 * k + 3) + 1)) =
      ⟨(3 * k + 3) + (⟨0, by omega⟩ : Fin 1).val, by omega⟩ := rfl
  rw [hweq, Circuit.evalWire_gate]
  simp only [Circuit.castWire, Op2.eval_xorOp]
  rw [Circuit.evalWire_input_of_lt _ x _ (by simp only; omega),
      Circuit.evalWire_input_of_lt _ x _ (by simp only; omega)]
  rfl

/-- **Lower Bound (`C ≥ 1`):** `badClauseTable k` depends on two distinct inputs, so no 0-gate
    circuit computes it. -/
theorem badClauseTable_sizeGe_one (k : Nat) (hk : 1 ≤ k) :
    Circuit.SizeGe (badClauseTable k hk) 1 := by
  intro g c hcomp
  cases g with
  | succ g' => omega
  | zero =>
    exfalso
    let x0 : Fin (3 * k + 3) → Bool := fun _ => false
    let iS : Fin (3 * k + 3) := ⟨3 * k, by omega⟩
    let iB : Fin (3 * k + 3) := ⟨k, by omega⟩
    have hSB : iS ≠ iB := fun h => by have := congrArg Fin.val h; dsimp [iS, iB] at this; omega
    cases hout : c.out with
    | const b =>
      have h1 := hcomp x0
      have h2 := hcomp (setCoord x0 iS true)
      simp only [Circuit.eval, hout, badClauseTable, x0, setCoord, iS] at h1 h2
      have hne : (⟨k, by omega⟩ : Fin (3 * k + 3)) ≠ ⟨3 * k, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp only [↓reduceIte, hne] at h2
      cases b <;> simp at h1 h2
    | wire w neg =>
      let j : Fin (3 * k + 3) := ⟨w.val, by have := w.isLt; omega⟩
      have hcev : ∀ x, badClauseTable k hk x = Op2.applyNeg neg (x j) := fun x => by
        rw [← hcomp x]; simp only [Circuit.eval, hout]
        rw [Circuit.evalWire_input_of_lt c x w (by have := w.isLt; omega)]
      by_cases hjS : j = iS
      · -- Then f doesn't depend on iB, contradiction!
        have h1 := hcev x0
        have h2 := hcev (setCoord x0 iB true)
        have hBS : iS ≠ iB := hSB
        simp only [hjS, badClauseTable, x0, setCoord, iS, iB, hBS, ↓reduceIte] at h1 h2
        have : Op2.applyNeg neg false = false := h1.symm
        rw [this] at h2; simp at h2
      · -- Then f doesn't depend on iS, contradiction!
        have h1 := hcev x0
        have h2 := hcev (setCoord x0 iS true)
        have hne_b : (⟨k, by omega⟩ : Fin (3 * k + 3)) ≠ iS := fun h => hSB h.symm
        simp only [badClauseTable, x0, setCoord, iS, hjS, hne_b, ↓reduceIte] at h1 h2
        have : Op2.applyNeg neg false = false := h1.symm
        rw [this] at h2; simp at h2

/-- **Refutation of Clause-Table Soundness:** For any `k ≥ 1` and any threshold `s ≥ 1`,
    `badClauseTable k` is an UNSAT block-balanced clause table with `C(f) = 1 ≤ s`. -/
theorem clause_table_soundness_refuted (k : Nat) (hk : 1 ≤ k) (s : Nat) (hs : 1 ≤ s) :
    ∃ f : (Fin (3 * k + 3) → Bool) → Bool,
      ¬ ClauseTableSat f ∧ Circuit.SizeLe f s ∧ Circuit.SizeGe f 1 := by
  rcases badClauseTable_sizeLe_one k hk with ⟨g, hg, c, hc⟩
  exact ⟨badClauseTable k hk, badClauseTable_unsat k hk, ⟨g, by omega, c, hc⟩,
         badClauseTable_sizeGe_one k hk⟩

/-! ### Part 3: Unconditional One-Clause Sensitivity Theorem for Constant-Gap Reductions -/

/-- A `d`-literal clause on `v` variables: each slot chooses a variable and a polarity (`true` = positive). -/
abbrev DClause (v d : Nat) := Fin d → Fin v × Bool

/-- A `d`-CNF formula is a list of `d`-clauses. -/
abbrev DCNF (v d : Nat) := List (DClause v d)

def evalDClause {v d : Nat} (cl : DClause v d) (α : Fin v → Bool) : Bool :=
  (List.finRange d).any (fun j => α (cl j).1 == (cl j).2)

def evalDCNF {v d : Nat} (φ : DCNF v d) (α : Fin v → Bool) : Bool :=
  φ.all (fun cl => evalDClause cl α)

def IsSatDCNF {v d : Nat} (φ : DCNF v d) : Prop :=
  ∃ α : Fin v → Bool, evalDCNF φ α = true

theorem evalDCNF_cons {v d : Nat} (cl : DClause v d) (φ : DCNF v d) (α : Fin v → Bool) :
    evalDCNF (cl :: φ) α = (evalDClause cl α && evalDCNF φ α) := by
  simp [evalDCNF]

/-- All `2^d` sign clauses on a fixed `d`-tuple of variables `vars : Fin d → Fin v`. -/
def allSignClauses {v d : Nat} (vars : Fin d → Fin v) : List (DClause v d) :=
  (allAssignments d).map (fun signs j => (vars j, signs j))

theorem allAssignments_length (d : Nat) : (allAssignments d).length = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [allAssignments, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem allSignClauses_length {v d : Nat} (vars : Fin d → Fin v) :
    (allSignClauses vars).length = 2 ^ d := by
  simp [allSignClauses, allAssignments_length]

/-- Any formula containing all `2^d` sign clauses on `vars` is unsatisfiable! -/
theorem append_allSignClauses_unsat {v d : Nat} (vars : Fin d → Fin v) (φ : DCNF v d) :
    ¬ IsSatDCNF (allSignClauses vars ++ φ) := by
  rintro ⟨α, hsat⟩
  -- Pick the unique sign pattern that falsifies every literal of `vars` under `α`!
  let badSigns : Fin d → Bool := fun j => !(α (vars j))
  have hmem : (fun j => (vars j, badSigns j)) ∈ allSignClauses vars :=
    List.mem_map.mpr ⟨badSigns, mem_allAssignments d badSigns, rfl⟩
  have hall := List.all_eq_true.mp hsat (fun j => (vars j, badSigns j))
    (List.mem_append_left φ hmem)
  rcases List.any_eq_true.mp hall with ⟨j, _, hj⟩
  dsimp [badSigns] at hj
  cases α (vars j) <;> simp at hj

/-- A constant-gap reduction from `d`-CNF SAT to `q`-input $B_2$-MCSP with gap ratio `p / r > 1`. -/
structure ConstantGapReduction (v d q p r : Nat) where
  hr_pos   : 0 < r
  hgap     : r < p
  toTable  : DCNF v d → (Fin q → Bool) → Bool
  toBudget : DCNF v d → Nat
  yes_ok   : ∀ φ, IsSatDCNF φ → Circuit.SizeLe (toTable φ) (toBudget φ)
  no_ok    : ∀ φ, ¬ IsSatDCNF φ →
               ∀ g (c : Circuit q g), c.Computes (toTable φ) → p * toBudget φ < r * g

/-- **Unconditional One-Clause Sensitivity Theorem (v17 §4):**
    For any constant-gap reduction `R` (ratio `p/r > 1`) on `q ≥ 1` outputs, any satisfiable
    formula `φ0`, and any `d`-tuple of variables `vars`, if every single-clause insertion along
    the `2^d`-step chain has truth-table Hamming jump `≤ h` and threshold jump `≤ b`, then
    `(p - r) * s0 < r * q * h + (r + 2^d * (p - r)) * b`. -/
theorem constant_gap_one_clause_sensitivity {v d q p r : Nat} (hq : 1 ≤ q)
    (R : ConstantGapReduction v d q p r) (vars : Fin d → Fin v)
    (φ0 : DCNF v d) (hsat0 : IsSatDCNF φ0) (h b : Nat)
    (hstep_ham : ∀ (cl : DClause v d) (φ : DCNF v d),
      hammingDist (R.toTable φ) (R.toTable (cl :: φ)) ≤ h)
    (hstep_bud : ∀ (cl : DClause v d) (φ : DCNF v d),
      R.toBudget φ ≤ R.toBudget (cl :: φ) + b ∧ R.toBudget (cl :: φ) ≤ R.toBudget φ + b) :
    (p - r) * R.toBudget φ0 < r * q * h + (r + 2 ^ d * (p - r)) * b := by
  have hchain : ∀ (cls : List (DClause v d)) (φ : DCNF v d),
      IsSatDCNF φ → ¬ IsSatDCNF (cls ++ φ) →
      (p - r) * R.toBudget φ < r * q * h + (r + cls.length * (p - r)) * b := by
    intro cls
    induction cls with
    | nil =>
      intro φ hsat hunsat; exact absurd hsat hunsat
    | cons cl rest ih =>
      intro φ hsat hunsat
      have hbud_step := hstep_bud cl φ
      by_cases hsat_next : IsSatDCNF (cl :: φ)
      · -- Note: `rest ++ (cl :: φ)` has the exact same satisfiability as `(cl :: rest) ++ φ`!
        have hunsat_next : ¬ IsSatDCNF (rest ++ cl :: φ) := by
          rintro ⟨α, hα⟩
          apply hunsat
          refine ⟨α, List.all_eq_true.mpr (fun c hc => ?_)⟩
          rcases List.mem_append.mp hc with hc1 | hc2
          · rcases List.mem_cons.mp hc1 with hc_eq | hrest
            · rw [hc_eq]; exact List.all_eq_true.mp hα cl (List.mem_append_right rest List.mem_cons_self)
            · exact List.all_eq_true.mp hα c (List.mem_append_left (cl :: φ) hrest)
          · exact List.all_eq_true.mp hα c (List.mem_append_right rest (List.mem_cons_of_mem cl hc2))
        have hrec := ih (cl :: φ) hsat_next hunsat_next
        have hlen : (cl :: rest).length = rest.length + 1 := List.length_cons
        rw [hlen]
        have hmul1 : (p - r) * R.toBudget φ ≤ (p - r) * R.toBudget (cl :: φ) + (p - r) * b := by
          have := Nat.mul_le_mul_left (p - r) hbud_step.1
          rw [Nat.mul_add] at this; exact this
        have hmul2 : (r + (rest.length + 1) * (p - r)) * b =
            (r + rest.length * (p - r)) * b + (p - r) * b := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul]; omega
        omega
      · -- Transition happens RIGHT HERE: `φ` is SAT and `cl :: φ` is UNSAT!
        have hY : Circuit.SizeLe (R.toTable φ) (R.toBudget φ) := R.yes_ok φ hsat
        rcases sizeLe_hamming hq (R.toTable φ) (R.toTable (cl :: φ)) (R.toBudget φ) hY with
          ⟨gN, hgN_le, cN, hcN_comp⟩
        have hN_strict : p * R.toBudget (cl :: φ) < r * gN := R.no_ok (cl :: φ) hsat_next gN cN hcN_comp
        have hham_le : hammingDist (R.toTable φ) (R.toTable (cl :: φ)) ≤ h := hstep_ham cl φ
        have hgN_bound : gN ≤ R.toBudget φ + q * h := by
          have := Nat.mul_le_mul_left q hham_le; omega
        have hrg : r * gN ≤ r * R.toBudget φ + r * q * h := by
          have := Nat.mul_le_mul_left r hgN_bound
          rw [Nat.mul_add, ← Nat.mul_assoc] at this; exact this
        have hp_lt : p * R.toBudget (cl :: φ) < r * R.toBudget φ + r * q * h := by omega
        have hpr_mul : p * R.toBudget (cl :: φ) = (p - r) * R.toBudget (cl :: φ) + r * R.toBudget (cl :: φ) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt R.hgap)]
        have hbud0 : (p - r) * R.toBudget φ ≤ (p - r) * R.toBudget (cl :: φ) + (p - r) * b := by
          have := Nat.mul_le_mul_left (p - r) hbud_step.1
          rw [Nat.mul_add] at this; exact this
        have hbud_r : r * R.toBudget φ ≤ r * R.toBudget (cl :: φ) + r * b := by
          have := Nat.mul_le_mul_left r hbud_step.1
          rw [Nat.mul_add] at this; exact this
        have hlen : (cl :: rest).length = rest.length + 1 := List.length_cons
        rw [hlen]
        have h1_le : 1 ≤ rest.length + 1 := by omega
        have hpr_le : (p - r) * b ≤ (rest.length + 1) * (p - r) * b := by
          have := Nat.mul_le_mul_right ((p - r) * b) h1_le
          simpa [Nat.mul_assoc] using this
        have hmul_expand : (r + (rest.length + 1) * (p - r)) * b =
            r * b + (rest.length + 1) * (p - r) * b := Nat.add_mul _ _ _
        omega
  have hres := hchain (allSignClauses vars) φ0 hsat0 (append_allSignClauses_unsat vars φ0)
  rw [allSignClauses_length vars] at hres
  exact hres

/-- **Fixed-Threshold Corollary:** If a constant-gap reduction has a fixed threshold (`b = 0`),
    every satisfiable formula forces single-clause truth-table sensitivity `h` satisfying
    `(p - r) * s0 < r * q * h`. -/
theorem fixed_threshold_gap_sensitivity_corollary {v d q p r : Nat} (hq : 1 ≤ q)
    (R : ConstantGapReduction v d q p r) (vars : Fin d → Fin v)
    (φ0 : DCNF v d) (hsat0 : IsSatDCNF φ0) (h : Nat)
    (hfixed : ∀ φ1 φ2 : DCNF v d, R.toBudget φ1 = R.toBudget φ2)
    (hstep_ham : ∀ (cl : DClause v d) (φ : DCNF v d),
      hammingDist (R.toTable φ) (R.toTable (cl :: φ)) ≤ h) :
    (p - r) * R.toBudget φ0 < r * q * h := by
  have h1 := constant_gap_one_clause_sensitivity hq R vars φ0 hsat0 h 0 hstep_ham
    (fun cl φ => by rw [hfixed φ (cl :: φ)]; omega)
  simpa using h1

/-! ### Part 4: Uniform-Parameter Karp Reduction Barrier to Exponential `E` Lower Bounds -/

/-- Explicit trivial UNSAT 3-CNF on `v ≥ 3` variables with exact clause count `m ≥ 8`:
    all 8 sign clauses on `(x₀, x₁, x₂)` padded with `m - 8` copies of `(x₀ ∨ x₀ ∨ x₀)`. -/
def trivUnsat3CNF (v m : Nat) (hv : 3 ≤ v) : DCNF v 3 :=
  let vars3 : Fin 3 → Fin v := fun j => ⟨j.val, by have := j.isLt; omega⟩
  let filler : DClause v 3 := fun _ => (⟨0, by omega⟩, true)
  allSignClauses vars3 ++ List.replicate (m - 8) filler

theorem trivUnsat3CNF_length (v m : Nat) (hv : 3 ≤ v) (hm : 8 ≤ m) :
    (trivUnsat3CNF v m hv).length = m := by
  unfold trivUnsat3CNF
  rw [List.length_append, allSignClauses_length, List.length_replicate]
  omega

theorem trivUnsat3CNF_unsat (v m : Nat) (hv : 3 ≤ v) :
    ¬ IsSatDCNF (trivUnsat3CNF v m hv) := by
  unfold trivUnsat3CNF
  exact append_allSignClauses_unsat _ _

/-- Restricting the first `r` coordinates of a `(r + q)`-input Boolean function to constants
    `pref : Fin r → Bool` never increases $B_2$ circuit complexity. -/
def fixPrefix {r q : Nat} (pref : Fin r → Bool) (F : (Fin (r + q) → Bool) → Bool)
    (x : Fin q → Bool) : Bool :=
  F (fun i => if h : i.val < r then pref ⟨i.val, h⟩ else x ⟨i.val - r, by omega⟩)

theorem restrictMany_sizeLe {q : Nat} (hq : 1 ≤ q) :
    ∀ (r : Nat) (pref : Fin r → Bool) (F : (Fin (r + q) → Bool) → Bool) (s : Nat),
      Circuit.SizeLe F s → Circuit.SizeLe (fixPrefix pref F) s := by
  intro r
  induction r with
  | zero =>
    intro pref F s ⟨g, hg, c, hcomp⟩
    have h0 : 0 + q = q := Nat.zero_add q
    have hgen : ∀ (n1 n2 : Nat) (heq : n1 = n2) (c0 : Circuit n1 g) (F0 : (Fin n1 → Bool) → Bool),
        c0.Computes F0 →
        (heq ▸ c0 : Circuit n2 g).Computes (fun x => F0 (fun i => x ⟨i.val, by omega⟩)) := by
      intro n1 n2 heq c0 F0 hc0; subst heq; exact hc0
    refine ⟨g, hg, h0 ▸ c, fun x => ?_⟩
    have h1 := hgen (0 + q) q h0 c F hcomp x
    rw [h1]; unfold fixPrefix; apply congrArg F; funext i
    simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  | succ r ih =>
    intro pref F s hle
    -- Restrict the single coordinate `0 : Fin ((r + 1) + q)` to `pref 0` using `restrictPrimary`!
    have hcast_eq : (r + 1) + q = (r + q) + 1 := by omega
    let F1 : (Fin ((r + q) + 1) → Bool) → Bool :=
      fun y => F (fun i => y ⟨i.val, by have := i.isLt; omega⟩)
    have hF1_le : Circuit.SizeLe F1 s := by
      rcases hle with ⟨g, hg, c, hcomp⟩
      -- Cast circuit input width from `(r + 1) + q` to `(r + q) + 1`
      have hc' : ∃ c1 : Circuit ((r + q) + 1) g, c1.Computes F1 := by
        refine ⟨hcast_eq ▸ c, fun y => ?_⟩
        -- Even simpler: generalize `hcast_eq`
        have hgen : ∀ (n1 n2 : Nat) (heq : n1 = n2) (c0 : Circuit n1 g) (F0 : (Fin n1 → Bool) → Bool),
            c0.Computes F0 →
            (heq ▸ c0 : Circuit n2 g).Computes (fun y => F0 (fun i => y ⟨i.val, by omega⟩)) := by
          intro n1 n2 heq c0 F0 hc0
          subst heq
          exact hc0
        exact hgen ((r + 1) + q) ((r + q) + 1) hcast_eq c F hcomp y
      rcases hc' with ⟨c1, hc1⟩
      exact ⟨g, hg, c1, hc1⟩
    let p0 : Fin ((r + q) + 1) := ⟨0, by omega⟩
    let F2 : (Fin (r + q) → Bool) → Bool :=
      fun z => F1 (substMap p0 (fun _ => false) (pref ⟨0, by omega⟩) z)
    have hF2_le : Circuit.SizeLe F2 s := by
      rcases hF1_le with ⟨g, hg, c1, hc1⟩
      refine ⟨g, hg, c1.restrictPrimary (by omega) p0 (pref ⟨0, by omega⟩), fun z => ?_⟩
      rw [Circuit.eval_restrictPrimary, hc1]
    let pref' : Fin r → Bool := fun j => pref ⟨j.val + 1, by omega⟩
    have hF2_eq : fixPrefix pref' F2 = fixPrefix pref F := by
      funext x
      unfold fixPrefix F2 F1
      congr 1; funext i
      by_cases hi0 : i.val = 0
      · have h0lt : i.val < r + 1 := by omega
        have heq_p0 : (⟨i.val, by have := i.isLt; omega⟩ : Fin ((r + q) + 1)) = p0 := Fin.ext hi0
        have hi0_fin : (⟨i.val, h0lt⟩ : Fin (r + 1)) = ⟨0, by omega⟩ := Fin.ext hi0
        simp only [h0lt, ↓reduceDIte, heq_p0, substMap_p, xorMask_zero, bool_xor_false, hi0_fin]
      · have hne_p0 : (⟨i.val, by have := i.isLt; omega⟩ : Fin ((r + q) + 1)) ≠ p0 :=
          fun h => hi0 (congrArg Fin.val h)
        simp only [substMap, hne_p0, ↓reduceDIte]
        have hu_val : (unskipIdx p0 ⟨i.val, by have := i.isLt; omega⟩ hne_p0).val = i.val - 1 := by
          unfold unskipIdx; simp only [show ¬ (i.val < p0.val) by dsimp [p0]; omega, ↓reduceDIte]
        by_cases hlt1 : i.val < r + 1
        · have hlt2 : (unskipIdx p0 ⟨i.val, by have := i.isLt; omega⟩ hne_p0).val < r := by omega
          simp only [hlt1, hlt2, ↓reduceDIte, pref']
          congr 1; apply Fin.ext; simp only; omega
        · have hlt2 : ¬ (unskipIdx p0 ⟨i.val, by have := i.isLt; omega⟩ hne_p0).val < r := by omega
          simp only [hlt1, hlt2, ↓reduceDIte]
          congr 1; apply Fin.ext; simp only; omega
    rw [← hF2_eq]
    exact ih pref' F2 s hF2_le

/-- A deterministic exact many-one reduction from `3`-CNF SAT to Explicit Total $B_2$-MCSP
    whose output parameters `(q, s)` depend only on `(v, m)`.
    **Scope:** there is no efficiency (running-time or computability) field, so this structure
    models ALL exact reductions with uniform parameters, not only polynomial-time ones; it is
    classically inhabited (`uniformParamKarpReduction_exists` in `KarpDichotomy.lean`). -/
structure UniformParamKarpReduction where
  outArity  : Nat → Nat → Nat
  outBudget : Nat → Nat → Nat
  arity_pos : ∀ v m, 1 ≤ outArity v m
  toTable   : ∀ v m, DCNF v 3 → (Fin (outArity v m) → Bool) → Bool
  sound     : ∀ v m (φ : DCNF v 3), φ.length = m →
                (IsSatDCNF φ ↔ Circuit.SizeLe (toTable v m φ) (outBudget v m))

/-- **Uniform-Parameter Karp Reduction Barrier (Levin's Question → Explicit Circuit Lower Bounds):**
    For ANY `(v, m)`-uniform exact Karp reduction `R` from 3-CNF SAT to Explicit Total $B_2$-MCSP,
    at EVERY bin `(v, m)` (`v ≥ 3`, `m ≥ 8`) whose threshold satisfies `T ≤ R.outBudget v m`:
    1. The explicit single truth table `f_triv := R.toTable v m (trivUnsat3CNF v m hv)` satisfies
       `Circuit.SizeGe f_triv (T + 1)`.
    2. Any uniform combined family `L_R : (Fin (r + q) → Bool) → Bool` realizing `f_triv` at some
       prefix `pref : Fin r → Bool` also satisfies `Circuit.SizeGe L_R (T + 1)`.

    **Scope:** part 1 is an immediate unfolding of `R.sound` (an UNSAT formula must map to a
    table of complexity above the budget); part 2 adds that restriction cannot increase size.
    Which bins satisfy `T ≤ R.outBudget v m` is a hypothesis: the remark that `T = v^(3 - η)`
    bins are forced infinitely often by Dell–van Melkebeek under `coNP ⊈ NP/poly` is informal
    and not formalized. -/
theorem uniform_param_karp_forces_explicit_lower_bound
    (R : UniformParamKarpReduction) (v m T : Nat) (hv : 3 ≤ v) (hm : 8 ≤ m)
    (hT : T ≤ R.outBudget v m) :
    let q := R.outArity v m
    let f_triv := R.toTable v m (trivUnsat3CNF v m hv)
    Circuit.SizeGe f_triv (T + 1) ∧
    (∀ (r : Nat) (pref : Fin r → Bool) (L_R : (Fin (r + q) → Bool) → Bool),
      fixPrefix pref L_R = f_triv → Circuit.SizeGe L_R (T + 1)) := by
  intro q f_triv
  have hge_triv : Circuit.SizeGe f_triv (T + 1) := by
    intro g c hcomp
    exact Classical.byContradiction (fun hlt => by
      have hle_bud : g ≤ R.outBudget v m := by omega
      have hsat : IsSatDCNF (trivUnsat3CNF v m hv) :=
        (R.sound v m (trivUnsat3CNF v m hv) (trivUnsat3CNF_length v m hv hm)).mpr
          ⟨g, hle_bud, c, hcomp⟩
      exact trivUnsat3CNF_unsat v m hv hsat)
  refine ⟨hge_triv, fun r pref L_R hfix g c hcomp => ?_⟩
  have hle_L : Circuit.SizeLe L_R g := ⟨g, Nat.le_refl g, c, hcomp⟩
  have hle_fix : Circuit.SizeLe f_triv g := hfix ▸ restrictMany_sizeLe (R.arity_pos v m) r pref L_R g hle_L
  rcases hle_fix with ⟨g', hg', c', hc'⟩
  have := hge_triv g' c' hc'
  omega

end McspLean
