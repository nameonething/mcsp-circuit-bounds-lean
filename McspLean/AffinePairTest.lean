import McspLean.B2Circuit

/-!
# Affine Pair Test & Starting Bound (`C(f) ≥ 2m - 2`, Theorem I-v8A Part 1)

Zero-dependency Lean 4 formalization of:
1. Odd-weight and parity 4-bit squares and the exact 2-bit dichotomy lemma
   (`no_single_gate_both_types`).
2. Circuit reduction (`exists_reduced_le`): every circuit reduces without increasing
   gate count to a live, non-degenerate, distinct-operand circuit.
3. Branching-endpoint injection (`endpoint_inj`) and the exact starting lower bound
   `starting_bound`: if every coordinate pair of `f : (Fin m → Bool) → Bool` (`m ≥ 2`)
   realizes both an odd-weight square and a parity square, then `SizeGe f (2 * m - 2)`.
-/

namespace McspLean

/-- A 4-bit square has odd weight (1 or 3 ones — nonlinear essential 2-bit function). -/
def isOddWeight (b00 b01 b10 b11 : Bool) : Bool :=
  b00 ^^ b01 ^^ b10 ^^ b11

/-- A 4-bit square computes XOR or XNOR of the two ordered coordinates. -/
def isParity (b00 b01 b10 b11 : Bool) : Bool :=
  (b00 == b11) && (b01 == b10) && (b00 != b01)

private def evalU (u : Bool × Bool) (x : Bool) : Bool :=
  if x then u.2 else u.1

private theorem evalU_pair (u : Bool → Bool) (x : Bool) :
    evalU (u false, u true) x = u x := by
  cases x <;> rfl

private theorem op_oddWeight_implies_nonlinear (op : Op2) (a b g : Bool × Bool) :
    isOddWeight
      (evalU g (op.eval (evalU a false) (evalU b false)))
      (evalU g (op.eval (evalU a false) (evalU b true)))
      (evalU g (op.eval (evalU a true)  (evalU b false)))
      (evalU g (op.eval (evalU a true)  (evalU b true))) = true →
    op.isNonlinear = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases g with ⟨g0, g1⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases g0 <;> cases g1 <;> decide

private theorem op_parity_implies_xor (op : Op2) (a b g : Bool × Bool) :
    isParity
      (evalU g (op.eval (evalU a false) (evalU b false)))
      (evalU g (op.eval (evalU a false) (evalU b true)))
      (evalU g (op.eval (evalU a true)  (evalU b false)))
      (evalU g (op.eval (evalU a true)  (evalU b true))) = true →
    op.isXor = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases g with ⟨g0, g1⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases g0 <;> cases g1 <;> decide

private theorem op_not_nonlinear_and_xor (op : Op2) :
    !(op.isNonlinear && op.isXor) = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- **Fundamental 2-Bit Dichotomy Lemma:**
    No single binary gate `op` with arbitrary unary pre- and post-maps can realize both
    an odd-weight square and a parity square (in either input order). -/
theorem no_single_gate_both_types (op : Op2)
    (α1 β1 γ1 α2 β2 γ2 : Bool → Bool)
    (hodd : isOddWeight (γ1 (op.eval (α1 false) (β1 false)))
                        (γ1 (op.eval (α1 false) (β1 true)))
                        (γ1 (op.eval (α1 true)  (β1 false)))
                        (γ1 (op.eval (α1 true)  (β1 true))) = true)
    (hpar : isParity    (γ2 (op.eval (α2 false) (β2 false)))
                        (γ2 (op.eval (α2 false) (β2 true)))
                        (γ2 (op.eval (α2 true)  (β2 false)))
                        (γ2 (op.eval (α2 true)  (β2 true))) = true) : False := by
  have h1 : op.isNonlinear = true := by
    apply op_oddWeight_implies_nonlinear op (α1 false, α1 true) (β1 false, β1 true) (γ1 false, γ1 true)
    simpa [evalU_pair] using hodd
  have h2 : op.isXor = true := by
    apply op_parity_implies_xor op (α2 false, α2 true) (β2 false, β2 true) (γ2 false, γ2 true)
    simpa [evalU_pair] using hpar
  have h3 := op_not_nonlinear_and_xor op
  simp [h1, h2] at h3

/-- Update coordinate `i` of `x : Fin m → Bool` to `b`. -/
def setCoord {m : Nat} (x : Fin m → Bool) (i : Fin m) (b : Bool) : Fin m → Bool :=
  fun k => if k = i then b else x k

/-- Update coordinates `i` to `a` and `j` to `b` (`i ≠ j`). -/
def set2 {m : Nat} (y : Fin m → Bool) (i j : Fin m) (a b : Bool) : Fin m → Bool :=
  setCoord (setCoord y i a) j b

theorem set2_i {m : Nat} (y : Fin m → Bool) {i j : Fin m} (hij : i ≠ j) (a b : Bool) :
    set2 y i j a b i = a := by
  simp [set2, setCoord, hij]

theorem set2_j {m : Nat} (y : Fin m → Bool) (i j : Fin m) (a b : Bool) :
    set2 y i j a b j = b := by
  simp [set2, setCoord]

theorem set2_other {m : Nat} (y : Fin m → Bool) {i j k : Fin m} (hki : k ≠ i) (hkj : k ≠ j) (a b : Bool) :
    set2 y i j a b k = y k := by
  simp [set2, setCoord, hki, hkj]

/-- Every distinct coordinate pair `(i, j)` realizes both an odd-weight square and a parity square. -/
def CoordPairRich {m : Nat} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    (∃ y : Fin m → Bool,
      isOddWeight (f (set2 y i j false false)) (f (set2 y i j false true))
                  (f (set2 y i j true  false)) (f (set2 y i j true  true)) = true) ∧
    (∃ y : Fin m → Bool,
      isParity    (f (set2 y i j false false)) (f (set2 y i j false true))
                  (f (set2 y i j true  false)) (f (set2 y i j true  true)) = true)

namespace Circuit

/-! ### Reduced Circuits (Live, Non-Degenerate, Distinct Operands) -/

/-- A circuit is `Reduced` if every gate is live, non-degenerate, and has distinct operands. -/
structure Reduced {n g : Nat} (c : Circuit n g) : Prop where
  live         : ∀ k : Fin g, (∃ neg, c.out = OutRef.wire ⟨n + k.val, by omega⟩ neg) ∨
                              1 ≤ c.fanout ⟨n + k.val, by omega⟩
  nondeg       : ∀ k : Fin g, (c.gates k).op.isDegenerate = false
  distinct_ops : ∀ k : Fin g, (c.gates k).lhs ≠ (c.gates k).rhs

theorem foldl_zero_iff {α : Type} (l : List α) (f : α → Nat) :
    l.foldl (fun acc x => acc + f x) 0 = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.mem_cons]
    rw [foldl_add_shift]
    constructor
    · intro h x hx
      have hf : f y = 0 := by omega
      have hrest : ys.foldl (fun acc x => acc + f x) 0 = 0 := by omega
      rcases hx with rfl | hmem
      · exact hf
      · exact (ih.mp hrest) x hmem
    · intro h
      have hf : f y = 0 := h y (Or.inl rfl)
      have hrest : ys.foldl (fun acc x => acc + f x) 0 = 0 :=
        ih.mpr (fun x hx => h x (Or.inr hx))
      omega

theorem fanout_eq_zero_iff {n g : Nat} (c : Circuit n g) (w : Fin (n + g)) :
    c.fanout w = 0 ↔ ∀ j : Fin g, (c.gates j).lhs.val ≠ w.val ∧ (c.gates j).rhs.val ≠ w.val := by
  unfold fanout
  have hfn : (fun acc (k : Fin g) =>
      acc + (if (c.gates k).lhs.val = w.val then 1 else 0)
          + (if (c.gates k).rhs.val = w.val then 1 else 0)) =
      (fun acc (k : Fin g) =>
      acc + ((if (c.gates k).lhs.val = w.val then 1 else 0)
           + (if (c.gates k).rhs.val = w.val then 1 else 0))) := by
    funext acc k; omega
  rw [hfn, foldl_zero_iff]
  constructor
  · intro h j
    have hj := h j (List.mem_finRange j)
    constructor <;> intro heq <;> simp [heq] at hj
  · intro h j _
    have ⟨hl, hr⟩ := h j
    simp [hl, hr]

theorem fanout_pos_iff {n g : Nat} (c : Circuit n g) (w : Fin (n + g)) :
    1 ≤ c.fanout w ↔ ∃ j : Fin g, (c.gates j).lhs.val = w.val ∨ (c.gates j).rhs.val = w.val := by
  constructor
  · intro hpos
    exact Classical.byContradiction (fun hno => by
      have h0 : c.fanout w = 0 := (fanout_eq_zero_iff c w).mpr (fun j =>
        ⟨fun h => hno ⟨j, Or.inl h⟩, fun h => hno ⟨j, Or.inr h⟩⟩)
      omega)
  · intro ⟨j, hj⟩
    have hne : c.fanout w ≠ 0 := by
      intro h0
      have ⟨hl, hr⟩ := (fanout_eq_zero_iff c w).mp h0 j
      rcases hj with h | h
      · exact hl h
      · exact hr h
    omega

/-- Every circuit on `n > 0` inputs reduces without increasing gate count to a `Reduced` circuit. -/
theorem exists_reduced_le {n : Nat} (hn : 0 < n) (f : (Fin n → Bool) → Bool) :
    ∀ g (c : Circuit n g), c.Computes f →
      ∃ g', g' ≤ g ∧ ∃ c' : Circuit n g', c'.Computes f ∧ c'.Reduced := by
  intro g
  refine Nat.strongRecOn g (fun g ih c hcomp => ?_)
  by_cases hred : c.Reduced
  · exact ⟨g, Nat.le_refl g, c, hcomp, hred⟩
  · -- Find a reducible gate k (dead, degenerate, or duplicate-operand)
    have hbad : (∃ k : Fin g, ¬ ((∃ neg, c.out = OutRef.wire ⟨n + k.val, by omega⟩ neg) ∨
                                 1 ≤ c.fanout ⟨n + k.val, by omega⟩)) ∨
                (∃ k : Fin g, (c.gates k).op.isDegenerate = true) ∨
                (∃ k : Fin g, (c.gates k).lhs = (c.gates k).rhs) := by
      exact Classical.byContradiction (fun h => by
        apply hred
        refine ⟨?_, ?_, ?_⟩
        · intro k
          exact Classical.byContradiction (fun hk => h (Or.inl ⟨k, hk⟩))
        · intro k
          cases hd : (c.gates k).op.isDegenerate
          · rfl
          · exact absurd (Or.inr (Or.inl ⟨k, hd⟩)) h
        · intro k heq
          exact h (Or.inr (Or.inr ⟨k, heq⟩)))
    have hstep : ∃ c1 : Circuit n (g - 1), c1.Computes f ∧ 1 ≤ g := by
      rcases hbad with ⟨k, hdead⟩ | ⟨k, hdeg⟩ | ⟨k, hdup⟩
      · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k)
        have hfo0 : c.fanout ⟨n + k.val, by omega⟩ = 0 := by
          have : ¬ (1 ≤ c.fanout ⟨n + k.val, by omega⟩) := fun h => hdead (Or.inr h)
          omega
        have hno_gate := (fanout_eq_zero_iff c ⟨n + k.val, by omega⟩).mp hfo0
        have hno_out : ∀ w neg, c.out = OutRef.wire w neg → w.val ≠ n + k.val := by
          intro w neg hout hw
          have heqw : w = ⟨n + k.val, by omega⟩ := Fin.ext hw
          rw [heqw] at hout
          exact hdead (Or.inl ⟨neg, hout⟩)
        exact ⟨c.elimGateConst hn k false,
               fun x => by rw [eval_elimDeadGate hn c k hno_gate hno_out x, hcomp], hg1⟩
      · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k)
        rcases Op2.degenerate_classification (c.gates k).op hdeg with
          ⟨rc, hrc⟩ | ⟨rneg, hrl⟩ | ⟨rneg, hrr⟩
        · exact ⟨c.elimGateConst hn k rc,
                 fun x => by rw [eval_elimGateConst hn c k rc x (by rw [evalWire_gate]; exact hrc _ _), hcomp], hg1⟩
        · exact ⟨c.elimGateWire k (c.gates k).lhs rneg,
                 fun x => by rw [eval_elimGateWire c k (c.gates k).lhs rneg x (by rw [evalWire_gate]; exact hrl _ _), hcomp], hg1⟩
        · exact ⟨c.elimGateWire k (c.gates k).rhs rneg,
                 fun x => by rw [eval_elimGateWire c k (c.gates k).rhs rneg x (by rw [evalWire_gate]; exact hrr _ _), hcomp], hg1⟩
      · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k)
        rcases Op2.unary_classification (fun a => (c.gates k).op.eval a a) with
          ⟨rc, hrc⟩ | ⟨rneg, hrn⟩
        · exact ⟨c.elimGateConst hn k rc,
                 fun x => by
                   rw [eval_elimGateConst hn c k rc x (by
                     rw [evalWire_gate]; simp only [hdup]; exact hrc _), hcomp], hg1⟩
        · exact ⟨c.elimGateWire k (c.gates k).lhs rneg,
                 fun x => by
                   rw [eval_elimGateWire c k (c.gates k).lhs rneg x (by
                     rw [evalWire_gate]; simp only [hdup]; exact hrn _), hcomp], hg1⟩
    rcases hstep with ⟨c1, hc1, hg1⟩
    rcases ih (g - 1) (by omega) c1 hc1 with ⟨g', hg'le, c', hc', hred'⟩
    exact ⟨g', by omega, c', hc', hred'⟩

/-! ### Unique Consumer & Fan-Out-1 Chain Tracking -/

/-- Find the first gate reading wire `w`. -/
def consumerGate {n g : Nat} (c : Circuit n g) (w : Fin (n + g)) : Option (Fin g) :=
  (List.finRange g).find? (fun k => (c.gates k).lhs.val == w.val || (c.gates k).rhs.val == w.val)

theorem consumerGate_spec {n g : Nat} (c : Circuit n g) (w : Fin (n + g)) (k : Fin g)
    (h : c.consumerGate w = some k) :
    ((c.gates k).lhs.val = w.val ∨ (c.gates k).rhs.val = w.val) ∧ w.val < n + k.val := by
  unfold consumerGate at h
  have hpred := List.find?_some h
  simp only [Bool.or_eq_true, beq_iff_eq] at hpred
  refine ⟨hpred, ?_⟩
  rcases hpred with hl | hr
  · rw [← hl]; exact (c.gates k).lhs.isLt
  · rw [← hr]; exact (c.gates k).rhs.isLt

theorem fanout_eq_one_unique {n g : Nat} (c : Circuit n g) (w : Fin (n + g))
    (hfo : c.fanout w = 1) :
    ∃ k : Fin g, c.consumerGate w = some k ∧
      ((c.gates k).lhs.val = w.val ∨ (c.gates k).rhs.val = w.val) ∧
      w.val < n + k.val ∧
      (∀ j : Fin g, ((c.gates j).lhs.val = w.val ∨ (c.gates j).rhs.val = w.val) → j = k) := by
  -- First, consumerGate cannot be none because fanout w = 1 ≥ 1
  cases hc : c.consumerGate w with
  | none =>
    unfold consumerGate at hc
    have hnone := List.find?_eq_none.mp hc
    have hfo0 : c.fanout w = 0 := (fanout_eq_zero_iff c w).mpr (fun j => by
      have hj := hnone j (List.mem_finRange j)
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hj
      exact hj)
    omega
  | some k =>
    have ⟨hreads, hlt⟩ := consumerGate_spec c w k hc
    refine ⟨k, rfl, hreads, hlt, ?_⟩
    -- If another j ≠ k also reads w, then fanout w ≥ 2, contradiction!
    intro j hj
    exact Classical.byContradiction (fun hjk => by
      have hge2 : ∀ (l : List (Fin g)) (f : Fin g → Nat),
          l.Nodup → k ∈ l → j ∈ l → k ≠ j → 1 ≤ f k → 1 ≤ f j →
          2 ≤ l.foldl (fun acc x => acc + f x) 0 := by
        intro l f hnd hkmem hjmem hne hfk hfj
        induction l with
        | nil => simp at hkmem
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift]
          have h1elem : ∀ (ys : List (Fin g)) (y : Fin g), y ∈ ys → 1 ≤ f y →
              1 ≤ ys.foldl (fun acc z => acc + f z) 0 := by
            intro ys y hy hfy
            induction ys with
            | nil => simp at hy
            | cons z zs ihz =>
              simp only [List.foldl_cons, Nat.zero_add]
              rw [foldl_add_shift]
              rcases List.mem_cons.mp hy with rfl | hz
              · omega
              · have := ihz hz; omega
          rcases List.mem_cons.mp hkmem with rfl | hk' <;> rcases List.mem_cons.mp hjmem with hxj | hj'
          · exact absurd hxj.symm hne
          · have := h1elem xs j hj' hfj; omega
          · subst hxj; have := h1elem xs k hk' hfk; omega
          · have := ih hnd.2 hk' hj'; omega
      let fn : Fin g → Nat := fun u =>
        (if (c.gates u).lhs.val = w.val then 1 else 0) +
        (if (c.gates u).rhs.val = w.val then 1 else 0)
      have hfn_k : 1 ≤ fn k := by rcases hreads with h | h <;> simp [fn, h]
      have hfn_j : 1 ≤ fn j := by rcases hj with h | h <;> simp [fn, h]
      have h2 := hge2 (List.finRange g) fn (List.nodup_finRange g)
        (List.mem_finRange k) (List.mem_finRange j) (fun h => hjk h.symm) hfn_k hfn_j
      have hfo_eq : c.fanout w = (List.finRange g).foldl (fun acc x => acc + fn x) 0 := by
        unfold fanout; congr 1; funext acc u; dsimp [fn]; omega
      omega)

/-- Follow the unique fan-out-1 chain from wire `w` until reaching `outW` or a wire of fan-out ≥ 2. -/
def chainAux {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) :
    Nat → Fin (n + g) → List (Fin (n + g))
  | 0, w => [w]
  | fuel + 1, w =>
    if w = outW ∨ 2 ≤ c.fanout w then [w]
    else
      match c.consumerGate w with
      | none   => [w]
      | some k => w :: chainAux c outW fuel ⟨n + k.val, by omega⟩

def chain {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) (w : Fin (n + g)) :
    List (Fin (n + g)) :=
  chainAux c outW (n + g - w.val) w

theorem chainAux_ne_nil {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) (fuel : Nat)
    (w : Fin (n + g)) : chainAux c outW fuel w ≠ [] := by
  cases fuel with
  | zero => simp [chainAux]
  | succ f =>
    unfold chainAux
    split
    · simp
    · split <;> simp

theorem chainAux_eq_cons {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) (fuel : Nat)
    (w : Fin (n + g)) : ∃ tl, chainAux c outW fuel w = w :: tl := by
  cases fuel with
  | zero => exact ⟨[], rfl⟩
  | succ f =>
    unfold chainAux
    by_cases hstop : w = outW ∨ 2 ≤ c.fanout w
    · exact ⟨[], by simp [hstop]⟩
    · simp only [hstop, ↓reduceIte]
      cases c.consumerGate w with
      | none => exact ⟨[], rfl⟩
      | some k => exact ⟨chainAux c outW f ⟨n + k.val, by omega⟩, rfl⟩

theorem chainAux_head {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) (fuel : Nat)
    (w : Fin (n + g)) : (chainAux c outW fuel w).head (chainAux_ne_nil c outW fuel w) = w := by
  rcases chainAux_eq_cons c outW fuel w with ⟨tl, htl⟩
  simp [htl]

theorem chainAux_mem_self {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) (fuel : Nat)
    (w : Fin (n + g)) : w ∈ chainAux c outW fuel w := by
  have := List.head_mem (chainAux_ne_nil c outW fuel w)
  rwa [chainAux_head] at this

theorem chainAux_ge {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) (fuel : Nat)
    (w : Fin (n + g)) : ∀ u ∈ chainAux c outW fuel w, w.val ≤ u.val := by
  induction fuel generalizing w with
  | zero =>
    intro u hu; simp [chainAux] at hu; subst hu; exact Nat.le_refl _
  | succ f ih =>
    intro u hu
    unfold chainAux at hu
    by_cases hstop : w = outW ∨ 2 ≤ c.fanout w
    · simp only [hstop, ↓reduceIte, List.mem_singleton] at hu; subst hu; exact Nat.le_refl _
    · simp only [hstop, ↓reduceIte] at hu
      cases hc : c.consumerGate w with
      | none =>
        simp only [hc, List.mem_singleton] at hu; subst hu; exact Nat.le_refl _
      | some k =>
        simp only [hc, List.mem_cons] at hu
        rcases hu with rfl | hmem
        · exact Nat.le_refl _
        · have ⟨_, hlt⟩ := consumerGate_spec c w k hc
          have hge := ih ⟨n + k.val, by omega⟩ u hmem
          simp only at hge
          omega

theorem chainAux_lt_tail {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) (fuel : Nat)
    (w : Fin (n + g)) (u : Fin (n + g)) (hu : u ∈ (chainAux c outW fuel w).tail) :
    w.val < u.val := by
  cases fuel with
  | zero => simp [chainAux] at hu
  | succ f =>
    unfold chainAux at hu
    by_cases hstop : w = outW ∨ 2 ≤ c.fanout w
    · simp [hstop] at hu
    · simp only [hstop, ↓reduceIte] at hu
      cases hc : c.consumerGate w with
      | none => simp [hc] at hu
      | some k =>
        simp only [hc, List.tail_cons] at hu
        have ⟨_, hlt⟩ := consumerGate_spec c w k hc
        have hge := chainAux_ge c outW f ⟨n + k.val, by omega⟩ u hu
        simp only at hge
        omega

/-- Every step in `chainAux` (with sufficient fuel) ends at `outW` or a wire of fan-out ≥ 2,
    assuming every non-output wire has fan-out ≥ 1. -/
theorem chainAux_last_stops {n g : Nat} (c : Circuit n g) (outW : Fin (n + g))
    (hlive : ∀ w : Fin (n + g), w ≠ outW → 1 ≤ c.fanout w) :
    ∀ fuel w, n + g - w.val ≤ fuel →
      let last := (chainAux c outW fuel w).getLast (chainAux_ne_nil c outW fuel w)
      last = outW ∨ 2 ≤ c.fanout last := by
  intro fuel
  induction fuel with
  | zero =>
    intro w hw; omega
  | succ f ih =>
    intro w hw
    by_cases hstop : w = outW ∨ 2 ≤ c.fanout w
    · have heq : chainAux c outW (f + 1) w = [w] := by unfold chainAux; simp [hstop]
      have hlast : (chainAux c outW (f + 1) w).getLast (chainAux_ne_nil c outW (f + 1) w) = w := by
        simp [heq]
      rw [hlast]; exact hstop
    · have hne : w ≠ outW := fun h => hstop (Or.inl h)
      have hge1 : 1 ≤ c.fanout w := hlive w hne
      have hfo1 : c.fanout w = 1 := by
        have : ¬ (2 ≤ c.fanout w) := fun h => hstop (Or.inr h)
        omega
      rcases fanout_eq_one_unique c w hfo1 with ⟨k, hc, _, hlt, _⟩
      have heq : chainAux c outW (f + 1) w = w :: chainAux c outW f ⟨n + k.val, by omega⟩ := by
        conv => lhs; unfold chainAux
        simp [hstop, hc]
      have hne' := chainAux_ne_nil c outW f ⟨n + k.val, by omega⟩
      have hlast : (chainAux c outW (f + 1) w).getLast (chainAux_ne_nil c outW (f + 1) w) =
          (chainAux c outW f ⟨n + k.val, by omega⟩).getLast hne' := by
        simp only [heq]
        exact List.getLast_cons hne'
      rw [hlast]
      exact ih ⟨n + k.val, by omega⟩ (by simp only; omega)

/-- Key local step property for every wire `u ∈ chainAux c outW fuel w` strictly below some `v ∈ chainAux`:
    `u ≠ outW`, `c.fanout u = 1`, and its unique consumer gate wire `⟨n + k.val, _⟩` ALSO lies in `chainAux`
    and satisfies `u.val < n + k.val ≤ v.val`! -/
theorem chainAux_step_below {n g : Nat} (c : Circuit n g) (outW : Fin (n + g))
    (hlive : ∀ w : Fin (n + g), w ≠ outW → 1 ≤ c.fanout w) :
    ∀ fuel w u v,
      u ∈ chainAux c outW fuel w → v ∈ chainAux c outW fuel w → u.val < v.val →
      u ≠ outW ∧ c.fanout u = 1 ∧
      ∃ k : Fin g, c.consumerGate u = some k ∧
        ((c.gates k).lhs.val = u.val ∨ (c.gates k).rhs.val = u.val) ∧
        (∀ j : Fin g, ((c.gates j).lhs.val = u.val ∨ (c.gates j).rhs.val = u.val) → j = k) ∧
        (⟨n + k.val, by omega⟩ : Fin (n + g)) ∈ chainAux c outW fuel w ∧
        u.val < n + k.val ∧ n + k.val ≤ v.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro w u v hu hv hlt
    simp [chainAux] at hu hv; subst hu; subst hv; omega
  | succ f ih =>
    intro w u v hu hv hlt
    unfold chainAux at hu hv
    by_cases hstop : w = outW ∨ 2 ≤ c.fanout w
    · simp only [hstop, ↓reduceIte, List.mem_singleton] at hu hv
      subst hu; subst hv; omega
    · simp only [hstop, ↓reduceIte] at hu hv
      have hne : w ≠ outW := fun h => hstop (Or.inl h)
      have hge1 := hlive w hne
      have hfo1 : c.fanout w = 1 := by
        have : ¬ (2 ≤ c.fanout w) := fun h => hstop (Or.inr h)
        omega
      rcases fanout_eq_one_unique c w hfo1 with ⟨kw, hcw, hreads, hltw, huniq⟩
      simp only [hcw, List.mem_cons] at hu hv
      rcases hu with rfl | hu'
      · rcases hv with rfl | hv'
        · omega
        · refine ⟨hne, hfo1, kw, hcw, hreads, huniq, ?_, hltw, ?_⟩
          · unfold chainAux; simp only [hstop, ↓reduceIte, hcw, List.mem_cons]
            exact Or.inr (chainAux_mem_self c outW f ⟨n + kw.val, by omega⟩)
          · exact chainAux_ge c outW f ⟨n + kw.val, by omega⟩ v hv'
      · rcases hv with rfl | hv'
        · have hge := chainAux_ge c outW f ⟨n + kw.val, by omega⟩ u hu'
          simp only at hge; omega
        · rcases ih ⟨n + kw.val, by omega⟩ u v hu' hv' hlt with
            ⟨h1, h2, k, h3, h4, h5, hmem, h6, h7⟩
          refine ⟨h1, h2, k, h3, h4, h5, ?_, h6, h7⟩
          unfold chainAux; simp only [hstop, ↓reduceIte, hcw, List.mem_cons]
          exact Or.inr hmem

/-- Every non-head element `u` of `chainAux` has a gate index `u.val ≥ n` (if `w` is any wire). -/
theorem chainAux_mem_gt_is_gate {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) :
    ∀ fuel w u, u ∈ chainAux c outW fuel w → w.val < u.val → n ≤ u.val := by
  intro fuel
  induction fuel with
  | zero => intro w u hu hlt; simp [chainAux] at hu; subst hu; omega
  | succ f ih =>
    intro w u hu hlt
    unfold chainAux at hu
    by_cases hstop : w = outW ∨ 2 ≤ c.fanout w
    · simp only [hstop, ↓reduceIte, List.mem_singleton] at hu; subst hu; omega
    · simp only [hstop, ↓reduceIte] at hu
      cases hc : c.consumerGate w with
      | none => simp only [hc, List.mem_singleton] at hu; subst hu; omega
      | some k =>
        simp only [hc, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · omega
        · have hge := chainAux_ge c outW f ⟨n + k.val, by omega⟩ u hu'
          simp only at hge; omega

def endpoint {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) (w : Fin (n + g)) : Fin (n + g) :=
  (chain c outW w).getLast (chainAux_ne_nil c outW (n + g - w.val) w)

theorem endpoint_mem {n g : Nat} (c : Circuit n g) (outW : Fin (n + g)) (w : Fin (n + g)) :
    endpoint c outW w ∈ chain c outW w :=
  List.getLast_mem _

theorem endpoint_stops {n g : Nat} (c : Circuit n g) (outW : Fin (n + g))
    (hlive : ∀ w : Fin (n + g), w ≠ outW → 1 ≤ c.fanout w) (w : Fin (n + g)) :
    endpoint c outW w = outW ∨ 2 ≤ c.fanout (endpoint c outW w) :=
  chainAux_last_stops c outW hlive (n + g - w.val) w (Nat.le_refl _)

/-! ### Branching-Endpoint Injection & `starting_bound` (`2m - 2 ≤ g`) -/

/-- Helper: minimum-value element of a nonempty list of `Fin N`. -/
private theorem exists_min_in_common {N : Nat} (l1 l2 : List (Fin N))
    (hinter : ∃ x, x ∈ l1 ∧ x ∈ l2) :
    ∃ v : Fin N, v ∈ l1 ∧ v ∈ l2 ∧ ∀ u, u ∈ l1 → u ∈ l2 → v.val ≤ u.val := by
  have hmain : ∀ m, (∃ x : Fin N, x.val = m ∧ x ∈ l1 ∧ x ∈ l2) →
      ∃ v : Fin N, v ∈ l1 ∧ v ∈ l2 ∧ ∀ u, u ∈ l1 → u ∈ l2 → v.val ≤ u.val := by
    intro m
    refine Nat.strongRecOn m (fun m ih hex => ?_)
    by_cases hsmaller : ∃ m' < m, ∃ y : Fin N, y.val = m' ∧ y ∈ l1 ∧ y ∈ l2
    · rcases hsmaller with ⟨m', hm', hy⟩
      exact ih m' hm' hy
    · rcases hex with ⟨v, hv_val, hv1, hv2⟩
      refine ⟨v, hv1, hv2, fun u hu1 hu2 => ?_⟩
      exact Classical.byContradiction (fun hlt =>
        hsmaller ⟨u.val, by omega, u, rfl, hu1, hu2⟩)
  rcases hinter with ⟨x, hx1, hx2⟩
  exact hmain x.val ⟨x, rfl, hx1, hx2⟩

/-- **Branching-Endpoint Injection:** Under `CoordPairRich f` on a `Reduced` circuit,
    distinct primary inputs cannot reach the same branching endpoint. -/
theorem endpoint_inj {m g : Nat} {f : (Fin m → Bool) → Bool} (c : Circuit m g)
    (hcomp : c.Computes f) (_hred : c.Reduced) (hrich : CoordPairRich f)
    {outW : Fin (m + g)} {outNeg : Bool} (hout : c.out = OutRef.wire outW outNeg)
    (hlive : ∀ w : Fin (m + g), w ≠ outW → 1 ≤ c.fanout w) :
    ∀ i j : Fin m, i ≠ j →
      endpoint c outW ⟨i.val, by omega⟩ ≠ endpoint c outW ⟨j.val, by omega⟩ := by
  intro i j hij heq_ep
  let wi : Fin (m + g) := ⟨i.val, by omega⟩
  let wj : Fin (m + g) := ⟨j.val, by omega⟩
  let ci := chain c outW wi
  let cj := chain c outW wj
  have hinter : ∃ x, x ∈ ci ∧ x ∈ cj := ⟨endpoint c outW wi, endpoint_mem c outW wi, heq_ep ▸ endpoint_mem c outW wj⟩
  rcases exists_min_in_common ci cj hinter with ⟨v, hv_ci, hv_cj, hv_min⟩
  -- v cannot be wi or wj (nor any primary < m), so v.val ≥ m
  have hv_gt_wi : wi.val < v.val := by
    have hge := chainAux_ge c outW (m + g - wi.val) wi v hv_ci
    by_cases heqv : wi.val = v.val
    · have hv_eq_wi : v = wi := Fin.ext heqv.symm
      rw [hv_eq_wi] at hv_cj
      have hgej := chainAux_ge c outW (m + g - wj.val) wj wi hv_cj
      by_cases heqij : wj.val = wi.val
      · exact absurd (Fin.ext (show i.val = j.val from heqij.symm)) hij
      · have hgate := chainAux_mem_gt_is_gate c outW (m + g - wj.val) wj wi hv_cj (by omega)
        have : wi.val < m := i.isLt
        omega
    · omega
  have hv_gt_wj : wj.val < v.val := by
    have hge := chainAux_ge c outW (m + g - wj.val) wj v hv_cj
    by_cases heqv : wj.val = v.val
    · have hv_eq_wj : v = wj := Fin.ext heqv.symm
      rw [hv_eq_wj] at hv_ci
      have hgate := chainAux_mem_gt_is_gate c outW (m + g - wi.val) wi wj hv_ci (by omega)
      have : wj.val < m := j.isLt
      omega
    · omega
  have hv_is_gate : m ≤ v.val := chainAux_mem_gt_is_gate c outW (m + g - wi.val) wi v hv_ci hv_gt_wi
  let kv : Fin g := ⟨v.val - m, by omega⟩
  have hv_eq : v = ⟨m + kv.val, by omega⟩ := Fin.ext (by dsimp [kv]; omega)
  -- S_i := {u ∈ ci | u.val < v.val}, S_j := {u ∈ cj | u.val < v.val}
  -- First show that for any u ∈ S_i, its consumer is in S_i ∪ {v}, and S_i ∩ S_j = ∅
  have hdisj : ∀ u : Fin (m + g), u ∈ ci → u.val < v.val → ¬ (u ∈ cj) := by
    intro u hu1 hult hu2
    have := hv_min u hu1 hu2
    omega
  -- Find immediate predecessor u_i ∈ S_i and u_j ∈ S_j of gate kv
  have find_pred : ∀ (w0 : Fin (m + g)), w0.val < v.val → v ∈ chain c outW w0 →
      ∃ u : Fin (m + g), u ∈ chain c outW w0 ∧ u.val < v.val ∧
        ((c.gates kv).lhs.val = u.val ∨ (c.gates kv).rhs.val = u.val) := by
    intro w0 hw0 hv_mem
    have hmain : ∀ d (u : Fin (m + g)), v.val - u.val = d →
        u ∈ chain c outW w0 → u.val < v.val →
        ∃ p : Fin (m + g), p ∈ chain c outW w0 ∧ p.val < v.val ∧
          ((c.gates kv).lhs.val = p.val ∨ (c.gates kv).rhs.val = p.val) := by
      intro d
      refine Nat.strongRecOn d (fun d ih u hd hu hult => ?_)
      rcases chainAux_step_below c outW hlive (m + g - w0.val) w0 u v hu hv_mem hult with
        ⟨_, _, k, _, hreads, _, hmem_next, hlt_next, hle_v⟩
      by_cases hreach : m + k.val = v.val
      · have hk_eq : k = kv := Fin.ext (by dsimp [kv]; omega)
        subst hk_eq
        exact ⟨u, hu, hult, hreads⟩
      · exact ih (v.val - (m + k.val)) (by omega) ⟨m + k.val, by omega⟩ rfl hmem_next (by simp only; omega)
    exact hmain (v.val - w0.val) w0 rfl (chainAux_mem_self c outW (m + g - w0.val) w0) hw0
  rcases find_pred wi hv_gt_wi hv_ci with ⟨ui, hui_ci, hui_lt, hui_in⟩
  rcases find_pred wj hv_gt_wj hv_cj with ⟨uj, huj_cj, huj_lt, huj_in⟩
  have hui_ne_uj : ui.val ≠ uj.val := by
    intro heq
    have : ui = uj := Fin.ext heq
    subst this
    exact hdisj ui hui_ci hui_lt huj_cj
  -- Thus the two inputs of gate kv are {ui, uj} (either (ui, uj) or (uj, ui))!
  have hkv_inputs :
      ((c.gates kv).lhs.val = ui.val ∧ (c.gates kv).rhs.val = uj.val) ∨
      ((c.gates kv).lhs.val = uj.val ∧ (c.gates kv).rhs.val = ui.val) := by
    rcases hui_in with hil | hir <;> rcases huj_in with hjl | hjr
    · exact absurd (hil.symm.trans hjl) hui_ne_uj
    · exact Or.inl ⟨hil, hjr⟩
    · exact Or.inr ⟨hjl, hir⟩
    · exact absurd (hir.symm.trans hjr) hui_ne_uj
  -- Now prove the 3-case factorization for ANY fixed assignment y on Fin m \ {i, j}!
  have hfactor : ∀ (y : Fin m → Bool),
      ∃ (α β γ : Bool → Bool),
        (∀ a b, f (set2 y i j a b) = γ ((c.gates kv).op.eval (α a) (β b))) ∨
        (∀ a b, f (set2 y i j a b) = γ ((c.gates kv).op.eval (β b) (α a))) := by
    intro y
    -- First prove: every wire u ∈ S_i depends only on a; every u ∈ S_j depends only on b;
    -- every other wire < v is constant in (a, b)!
    have hbelow : ∀ n0 (w : Fin (m + g)), w.val = n0 → w.val < v.val →
        (w ∈ ci → ∃ α : Bool → Bool, ∀ a b, c.evalWire (set2 y i j a b) w = α a) ∧
        (w ∈ cj → ∃ β : Bool → Bool, ∀ a b, c.evalWire (set2 y i j a b) w = β b) ∧
        (w ∉ ci → w ∉ cj → ∃ constB : Bool, ∀ a b, c.evalWire (set2 y i j a b) w = constB) := by
      intro n0
      refine Nat.strongRecOn n0 (fun n0 ih w hwn hltv => ?_)
      have consumer_in_ci : ∀ (k : Fin g) (u : Fin (m + k.val)),
          ((c.gates k).lhs.val = u.val ∨ (c.gates k).rhs.val = u.val) →
          (⟨u.val, by have := u.isLt; omega⟩ : Fin (m + g)) ∈ ci → u.val < v.val →
          (⟨m + k.val, by omega⟩ : Fin (m + g)) ∈ ci := by
        intro k u hread huci hult
        rcases chainAux_step_below c outW hlive (m + g - wi.val) wi ⟨u.val, by have := u.isLt; omega⟩ v huci hv_ci hult with
          ⟨_, _, ku, _, _, huniq, hmem_ku, _, _⟩
        have hkeq : k = ku := huniq k hread
        subst hkeq; exact hmem_ku
      have consumer_in_cj : ∀ (k : Fin g) (u : Fin (m + k.val)),
          ((c.gates k).lhs.val = u.val ∨ (c.gates k).rhs.val = u.val) →
          (⟨u.val, by have := u.isLt; omega⟩ : Fin (m + g)) ∈ cj → u.val < v.val →
          (⟨m + k.val, by omega⟩ : Fin (m + g)) ∈ cj := by
        intro k u hread hucj hult
        rcases chainAux_step_below c outW hlive (m + g - wj.val) wj ⟨u.val, by have := u.isLt; omega⟩ v hucj hv_cj hult with
          ⟨_, _, ku, _, _, huniq, hmem_ku, _, _⟩
        have hkeq : k = ku := huniq k hread
        subst hkeq; exact hmem_ku
      by_cases hprim : w.val < m
      · let idx : Fin m := ⟨w.val, hprim⟩
        have hevw : ∀ a b, c.evalWire (set2 y i j a b) w = set2 y i j a b idx := by
          intro a b
          have hw_eq : w = ⟨idx.val, by omega⟩ := rfl
          rw [hw_eq, evalWire_input]
        refine ⟨?_, ?_, ?_⟩
        · intro hwci
          have hidx_i : idx = i := by
            have hge := chainAux_ge c outW (m + g - wi.val) wi w hwci
            by_cases heqw : wi.val = w.val
            · exact Fin.ext (show idx.val = i.val from heqw.symm)
            · have := chainAux_mem_gt_is_gate c outW (m + g - wi.val) wi w hwci (by omega)
              omega
          refine ⟨id, fun a b => ?_⟩
          rw [hevw, hidx_i, set2_i y hij]; rfl
        · intro hwcj
          have hidx_j : idx = j := by
            have hge := chainAux_ge c outW (m + g - wj.val) wj w hwcj
            by_cases heqw : wj.val = w.val
            · exact Fin.ext (show idx.val = j.val from heqw.symm)
            · have := chainAux_mem_gt_is_gate c outW (m + g - wj.val) wj w hwcj (by omega)
              omega
          refine ⟨id, fun a b => ?_⟩
          rw [hevw, hidx_j, set2_j]; rfl
        · intro hni hnj
          have hni' : idx ≠ i := fun h => hni (by
            have hv : idx.val = i.val := congrArg Fin.val h
            have : w = wi := Fin.ext hv
            rw [this]; exact chainAux_mem_self _ _ _ _)
          have hnj' : idx ≠ j := fun h => hnj (by
            have hv : idx.val = j.val := congrArg Fin.val h
            have : w = wj := Fin.ext hv
            rw [this]; exact chainAux_mem_self _ _ _ _)
          refine ⟨y idx, fun a b => ?_⟩
          rw [hevw, set2_other y hni' hnj']
      · let k : Fin g := ⟨w.val - m, by omega⟩
        have hw_eq : w = ⟨m + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        let wl : Fin (m + g) := castWire k.isLt (c.gates k).lhs
        let wr : Fin (m + g) := castWire k.isLt (c.gates k).rhs
        have hwl_lt : wl.val < w.val := by have := (c.gates k).lhs.isLt; dsimp [wl, castWire, k]; omega
        have hwr_lt : wr.val < w.val := by have := (c.gates k).rhs.isLt; dsimp [wr, castWire, k]; omega
        have hwl_ltv : (c.gates k).lhs.val < v.val := by have := (c.gates k).lhs.isLt; dsimp [k] at hwl_lt ⊢; omega
        have hwr_ltv : (c.gates k).rhs.val < v.val := by have := (c.gates k).rhs.isLt; dsimp [k] at hwr_lt ⊢; omega
        have hihL := ih wl.val (by omega) wl rfl (by omega)
        have hihR := ih wr.val (by omega) wr rfl (by omega)
        have hev : ∀ a b, c.evalWire (set2 y i j a b) w =
            (c.gates k).op.eval (c.evalWire (set2 y i j a b) wl) (c.evalWire (set2 y i j a b) wr) := by
          intro a b; rw [hw_eq, evalWire_gate]
        refine ⟨?_, ?_, ?_⟩
        · intro hwci
          have hl_not_cj : wl ∉ cj := fun h => hdisj w hwci hltv
            (hw_eq ▸ consumer_in_cj k (c.gates k).lhs (Or.inl rfl) h hwl_ltv)
          have hr_not_cj : wr ∉ cj := fun h => hdisj w hwci hltv
            (hw_eq ▸ consumer_in_cj k (c.gates k).rhs (Or.inr rfl) h hwr_ltv)
          have hL : ∃ α : Bool → Bool, ∀ a b, c.evalWire (set2 y i j a b) wl = α a := by
            by_cases hlci : wl ∈ ci
            · exact hihL.1 hlci
            · rcases hihL.2.2 hlci hl_not_cj with ⟨cb, hcb⟩; exact ⟨fun _ => cb, hcb⟩
          have hR : ∃ α : Bool → Bool, ∀ a b, c.evalWire (set2 y i j a b) wr = α a := by
            by_cases hrci : wr ∈ ci
            · exact hihR.1 hrci
            · rcases hihR.2.2 hrci hr_not_cj with ⟨cb, hcb⟩; exact ⟨fun _ => cb, hcb⟩
          rcases hL with ⟨αL, hαL⟩; rcases hR with ⟨αR, hαR⟩
          exact ⟨fun a => (c.gates k).op.eval (αL a) (αR a), fun a b => by rw [hev, hαL, hαR]⟩
        · intro hwcj
          have hl_not_ci : wl ∉ ci := fun h => hdisj w
            (hw_eq ▸ consumer_in_ci k (c.gates k).lhs (Or.inl rfl) h hwl_ltv) hltv hwcj
          have hr_not_ci : wr ∉ ci := fun h => hdisj w
            (hw_eq ▸ consumer_in_ci k (c.gates k).rhs (Or.inr rfl) h hwr_ltv) hltv hwcj
          have hL : ∃ β : Bool → Bool, ∀ a b, c.evalWire (set2 y i j a b) wl = β b := by
            by_cases hlcj : wl ∈ cj
            · exact hihL.2.1 hlcj
            · rcases hihL.2.2 hl_not_ci hlcj with ⟨cb, hcb⟩; exact ⟨fun _ => cb, hcb⟩
          have hR : ∃ β : Bool → Bool, ∀ a b, c.evalWire (set2 y i j a b) wr = β b := by
            by_cases hrcj : wr ∈ cj
            · exact hihR.2.1 hrcj
            · rcases hihR.2.2 hr_not_ci hrcj with ⟨cb, hcb⟩; exact ⟨fun _ => cb, hcb⟩
          rcases hL with ⟨βL, hβL⟩; rcases hR with ⟨βR, hβR⟩
          exact ⟨fun b => (c.gates k).op.eval (βL b) (βR b), fun a b => by rw [hev, hβL, hβR]⟩
        · intro hni hnj
          have hl_not_ci : wl ∉ ci := fun h => hni (hw_eq ▸ consumer_in_ci k (c.gates k).lhs (Or.inl rfl) h hwl_ltv)
          have hr_not_ci : wr ∉ ci := fun h => hni (hw_eq ▸ consumer_in_ci k (c.gates k).rhs (Or.inr rfl) h hwr_ltv)
          have hl_not_cj : wl ∉ cj := fun h => hnj (hw_eq ▸ consumer_in_cj k (c.gates k).lhs (Or.inl rfl) h hwl_ltv)
          have hr_not_cj : wr ∉ cj := fun h => hnj (hw_eq ▸ consumer_in_cj k (c.gates k).rhs (Or.inr rfl) h hwr_ltv)
          rcases hihL.2.2 hl_not_ci hl_not_cj with ⟨cL, hcL⟩
          rcases hihR.2.2 hr_not_ci hr_not_cj with ⟨cR, hcR⟩
          exact ⟨(c.gates k).op.eval cL cR, fun a b => by rw [hev, hcL, hcR]⟩
    -- Obtain α for ui and β for uj
    rcases (hbelow ui.val ui rfl hui_lt).1 hui_ci with ⟨α, hα⟩
    rcases (hbelow uj.val uj rfl huj_lt).2.1 huj_cj with ⟨β, hβ⟩
    -- Next prove: every wire w NOT in S_i ∪ S_j is a unary function of evalWire v!
    have habove : ∀ n0 (w : Fin (m + g)), w.val = n0 →
        ¬ (w ∈ ci ∧ w.val < v.val) → ¬ (w ∈ cj ∧ w.val < v.val) →
        ∃ γ : Bool → Bool, ∀ a b,
          c.evalWire (set2 y i j a b) w = γ (c.evalWire (set2 y i j a b) v) := by
      intro n0
      refine Nat.strongRecOn n0 (fun n0 ih w hwn hni hnj => ?_)
      by_cases hwv : w = v
      · subst hwv; exact ⟨id, fun _ _ => rfl⟩
      · by_cases hltv : w.val < v.val
        · have hni' : w ∉ ci := fun h => hni ⟨h, hltv⟩
          have hnj' : w ∉ cj := fun h => hnj ⟨h, hltv⟩
          rcases (hbelow w.val w rfl hltv).2.2 hni' hnj' with ⟨cb, hcb⟩
          exact ⟨fun _ => cb, hcb⟩
        · -- w.val > v.val ≥ m, so w is a gate!
          have hgtv : v.val < w.val := by
            have : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            omega
          let k : Fin g := ⟨w.val - m, by omega⟩
          have hw_eq : w = ⟨m + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          let wl : Fin (m + g) := castWire k.isLt (c.gates k).lhs
          let wr : Fin (m + g) := castWire k.isLt (c.gates k).rhs
          have hwl_lt : wl.val < w.val := by have := (c.gates k).lhs.isLt; dsimp [wl, castWire, k]; omega
          have hwr_lt : wr.val < w.val := by have := (c.gates k).rhs.isLt; dsimp [wr, castWire, k]; omega
          -- Neither wl nor wr can lie in S_i or S_j (because any element of S_i/S_j has unique consumer ≤ v < w!)
          have not_in_S : ∀ (u : Fin (m + k.val)),
              ((c.gates k).lhs.val = u.val ∨ (c.gates k).rhs.val = u.val) →
              ¬ ((⟨u.val, by have := u.isLt; omega⟩ : Fin (m + g)) ∈ ci ∧ u.val < v.val) ∧
              ¬ ((⟨u.val, by have := u.isLt; omega⟩ : Fin (m + g)) ∈ cj ∧ u.val < v.val) := by
            intro u hread
            constructor
            · rintro ⟨huci, hult⟩
              rcases chainAux_step_below c outW hlive (m + g - wi.val) wi ⟨u.val, by have := u.isLt; omega⟩ v huci hv_ci hult with
                ⟨_, _, ku, _, _, huniq, _, _, hle_v⟩
              have hk_eq := huniq k hread
              subst hk_eq; dsimp [k] at hle_v; omega
            · rintro ⟨hucj, hult⟩
              rcases chainAux_step_below c outW hlive (m + g - wj.val) wj ⟨u.val, by have := u.isLt; omega⟩ v hucj hv_cj hult with
                ⟨_, _, ku, _, _, huniq, _, _, hle_v⟩
              have hk_eq := huniq k hread
              subst hk_eq; dsimp [k] at hle_v; omega
          have ⟨hL1, hL2⟩ := not_in_S (c.gates k).lhs (Or.inl rfl)
          have ⟨hR1, hR2⟩ := not_in_S (c.gates k).rhs (Or.inr rfl)
          rcases ih wl.val (by omega) wl rfl hL1 hL2 with ⟨γL, hγL⟩
          rcases ih wr.val (by omega) wr rfl hR1 hR2 with ⟨γR, hγR⟩
          refine ⟨fun t => (c.gates k).op.eval (γL t) (γR t), fun a b => ?_⟩
          rw [hw_eq, evalWire_gate]
          exact congr (congrArg (c.gates k).op.eval (hγL a b)) (hγR a b)
    -- outW cannot be in S_i or S_j (every element of S_i / S_j is ≠ outW!)
    have hout_not_Si : ¬ (outW ∈ ci ∧ outW.val < v.val) := by
      rintro ⟨h1, h2⟩
      exact (chainAux_step_below c outW hlive (m + g - wi.val) wi outW v h1 hv_ci h2).1 rfl
    have hout_not_Sj : ¬ (outW ∈ cj ∧ outW.val < v.val) := by
      rintro ⟨h1, h2⟩
      exact (chainAux_step_below c outW hlive (m + g - wj.val) wj outW v h1 hv_cj h2).1 rfl
    rcases habove outW.val outW rfl hout_not_Si hout_not_Sj with ⟨γ0, hγ0⟩
    refine ⟨α, β, fun t => Op2.applyNeg outNeg (γ0 t), ?_⟩
    rcases hkv_inputs with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · left; intro a b
      rw [← hcomp]; simp only [eval, hout, hγ0 a b, hv_eq, evalWire_gate]
      have h1 : castWire kv.isLt (c.gates kv).lhs = ui := Fin.ext hl
      have h2 : castWire kv.isLt (c.gates kv).rhs = uj := Fin.ext hr
      rw [h1, h2, hα, hβ]
    · right; intro a b
      rw [← hcomp]; simp only [eval, hout, hγ0 a b, hv_eq, evalWire_gate]
      have h1 : castWire kv.isLt (c.gates kv).lhs = uj := Fin.ext hl
      have h2 : castWire kv.isLt (c.gates kv).rhs = ui := Fin.ext hr
      rw [h1, h2, hα, hβ]
  -- Contradict CoordPairRich f using no_single_gate_both_types!
  rcases hrich i j hij with ⟨⟨y1, hodd⟩, ⟨y2, hpar⟩⟩
  rcases hfactor y1 with ⟨α1, β1, γ1, hf1 | hf1⟩ <;> rcases hfactor y2 with ⟨α2, β2, γ2, hf2 | hf2⟩
  · simp only [hf1] at hodd; simp only [hf2] at hpar
    exact no_single_gate_both_types (c.gates kv).op α1 β1 γ1 α2 β2 γ2 hodd hpar
  · simp only [hf1] at hodd; simp only [hf2] at hpar
    have hpar' : isParity (γ2 ((c.gates kv).op.swap.eval (α2 false) (β2 false)))
                          (γ2 ((c.gates kv).op.swap.eval (α2 false) (β2 true)))
                          (γ2 ((c.gates kv).op.swap.eval (α2 true)  (β2 false)))
                          (γ2 ((c.gates kv).op.swap.eval (α2 true)  (β2 true))) = true := by
      simpa [Op2.eval_swap] using hpar
    have hnl : (c.gates kv).op.isNonlinear = true := by
      apply op_oddWeight_implies_nonlinear (c.gates kv).op (α1 false, α1 true) (β1 false, β1 true) (γ1 false, γ1 true)
      simpa [evalU_pair] using hodd
    have hxr : (c.gates kv).op.swap.isXor = true := by
      apply op_parity_implies_xor (c.gates kv).op.swap (α2 false, α2 true) (β2 false, β2 true) (γ2 false, γ2 true)
      simpa [evalU_pair] using hpar'
    have hsw : ∀ op : Op2, op.swap.isXor = op.isXor := by
      intro op; rcases op with ⟨a,b,c',d⟩; cases a <;> cases b <;> cases c' <;> cases d <;> decide
    rw [hsw] at hxr
    have hbot := op_not_nonlinear_and_xor (c.gates kv).op
    simp [hnl, hxr] at hbot
  · simp only [hf1] at hodd; simp only [hf2] at hpar
    have hodd' : isOddWeight (γ1 ((c.gates kv).op.swap.eval (α1 false) (β1 false)))
                             (γ1 ((c.gates kv).op.swap.eval (α1 false) (β1 true)))
                             (γ1 ((c.gates kv).op.swap.eval (α1 true)  (β1 false)))
                             (γ1 ((c.gates kv).op.swap.eval (α1 true)  (β1 true))) = true := by
      simpa [Op2.eval_swap] using hodd
    have hnl : (c.gates kv).op.swap.isNonlinear = true := by
      apply op_oddWeight_implies_nonlinear (c.gates kv).op.swap (α1 false, α1 true) (β1 false, β1 true) (γ1 false, γ1 true)
      simpa [evalU_pair] using hodd'
    have hxr : (c.gates kv).op.isXor = true := by
      apply op_parity_implies_xor (c.gates kv).op (α2 false, α2 true) (β2 false, β2 true) (γ2 false, γ2 true)
      simpa [evalU_pair] using hpar
    have hsw : ∀ op : Op2, op.swap.isNonlinear = op.isNonlinear := by
      intro op; rcases op with ⟨a,b,c',d⟩; cases a <;> cases b <;> cases c' <;> cases d <;> decide
    rw [hsw] at hnl
    have hbot := op_not_nonlinear_and_xor (c.gates kv).op
    simp [hnl, hxr] at hbot
  · simp only [hf1] at hodd; simp only [hf2] at hpar
    have hodd' : isOddWeight (γ1 ((c.gates kv).op.swap.eval (α1 false) (β1 false)))
                             (γ1 ((c.gates kv).op.swap.eval (α1 false) (β1 true)))
                             (γ1 ((c.gates kv).op.swap.eval (α1 true)  (β1 false)))
                             (γ1 ((c.gates kv).op.swap.eval (α1 true)  (β1 true))) = true := by
      simpa [Op2.eval_swap] using hodd
    have hpar' : isParity (γ2 ((c.gates kv).op.swap.eval (α2 false) (β2 false)))
                          (γ2 ((c.gates kv).op.swap.eval (α2 false) (β2 true)))
                          (γ2 ((c.gates kv).op.swap.eval (α2 true)  (β2 false)))
                          (γ2 ((c.gates kv).op.swap.eval (α2 true)  (β2 true))) = true := by
      simpa [Op2.eval_swap] using hpar
    exact no_single_gate_both_types (c.gates kv).op.swap α1 β1 γ1 α2 β2 γ2 hodd' hpar'

/-! ### Counting Bound: `starting_bound` (`C(f) ≥ 2m - 2`) -/

private theorem foldl_le_of_pointwise {α : Type} (l : List α) (f1 f2 : α → Nat)
    (h : ∀ x ∈ l, f1 x ≤ f2 x) :
    l.foldl (fun acc x => acc + f1 x) 0 ≤ l.foldl (fun acc x => acc + f2 x) 0 := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift ys f1, foldl_add_shift ys f2]
    have h1 := h y List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem y hx))
    omega

/-- **Theorem I-v8A Starting Bound (`C(f) ≥ 2m - 2`):**
    If `m ≥ 2` and every coordinate pair of `f : (Fin m → Bool) → Bool` realizes both
    an odd-weight square and a parity square, then every $B_2$ circuit computing `f`
    uses at least `2 * m - 2` gates. -/
theorem starting_bound {m : Nat} (hm : 2 ≤ m) (f : (Fin m → Bool) → Bool)
    (hrich : CoordPairRich f) : SizeGe f (2 * m - 2) := by
  intro g0 c0 hcomp0
  rcases exists_reduced_le (by omega) f g0 c0 hcomp0 with ⟨g, hgle, c, hcomp, hred⟩
  suffices hbound : 2 * m - 2 ≤ g by omega
  -- Pick two distinct coordinates i0, i1
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  -- 1. c.out cannot be a constant (since f has an odd-weight square)
  cases hout : c.out with
  | const b =>
    rcases (hrich i0 i1 hi01).1 with ⟨y, hodd⟩
    have hfconst : ∀ x, f x = b := fun x => by rw [← hcomp]; simp [eval, hout]
    simp [hfconst, isOddWeight] at hodd
  | wire outW outNeg =>
    -- 2. outW cannot be a primary input (otherwise f depends only on one variable, contradicting odd weight)
    have hout_not_in : ∀ i : Fin m, outW.val ≠ i.val := by
      intro i heq
      let j : Fin m := if i.val = 0 then i1 else i0
      have hij : i ≠ j := by
        intro h; have hv := congrArg Fin.val h
        by_cases h0 : i.val = 0 <;> simp [j, i0, i1, h0] at hv <;> omega
      rcases (hrich i j hij).1 with ⟨y, hodd⟩
      have hfi : ∀ x, f x = Op2.applyNeg outNeg (x i) := fun x => by
        rw [← hcomp]; simp only [eval, hout]
        have : c.evalWire x outW = c.evalWire x ⟨i.val, by omega⟩ := congrArg (c.evalWire x) (Fin.ext heq)
        rw [this, evalWire_input]
      simp only [hfi, set2_i y hij, isOddWeight] at hodd
      cases Op2.applyNeg outNeg false <;> cases Op2.applyNeg outNeg true <;> simp at hodd
    -- 3. Every primary input i has fanout ≥ 1 (otherwise f is independent of coordinate i!)
    have hprim_fo : ∀ i : Fin m, 1 ≤ c.fanout ⟨i.val, by omega⟩ := by
      intro i
      exact Classical.byContradiction (fun hnot => by
        have hfo0 : c.fanout ⟨i.val, by omega⟩ = 0 := by omega
        have hno := (fanout_eq_zero_iff c ⟨i.val, by omega⟩).mp hfo0
        have hindep : ∀ (x : Fin m → Bool) n0 (w : Fin (m + g)), w.val = n0 → w.val ≠ i.val →
            c.evalWire (setCoord x i false) w = c.evalWire (setCoord x i true) w := by
          intro x n0
          refine Nat.strongRecOn n0 (fun n0 ih w hwn hwi => ?_)
          by_cases hlt : w.val < m
          · rw [evalWire]; simp only [hlt, ↓reduceDIte]
            rw [evalWire]; simp only [hlt, ↓reduceDIte]
            have hne : (⟨w.val, hlt⟩ : Fin m) ≠ i := fun h => hwi (congrArg Fin.val h)
            simp [setCoord, hne]
          · let k : Fin g := ⟨w.val - m, by omega⟩
            have hkm : m + k.val = n0 := by dsimp [k]; omega
            have hw_eq : w = ⟨m + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
            rw [hw_eq, evalWire_gate, evalWire_gate]
            simp only [castWire]
            have ⟨hl, hr⟩ := hno k
            have hl_lt : (c.gates k).lhs.val < m + k.val := (c.gates k).lhs.isLt
            have hr_lt : (c.gates k).rhs.val < m + k.val := (c.gates k).rhs.isLt
            rw [ih (c.gates k).lhs.val (by omega) ⟨(c.gates k).lhs.val, by omega⟩ rfl hl,
                ih (c.gates k).rhs.val (by omega) ⟨(c.gates k).rhs.val, by omega⟩ rfl hr]
        let j : Fin m := if i.val = 0 then i1 else i0
        have hij : i ≠ j := by
          intro h; have hv := congrArg Fin.val h
          by_cases h0 : i.val = 0 <;> simp [j, i0, i1, h0] at hv <;> omega
        rcases (hrich i j hij).1 with ⟨y, hodd⟩
        have hsame : ∀ b, f (set2 y i j false b) = f (set2 y i j true b) := by
          intro b
          rw [← hcomp, ← hcomp]; simp only [eval, hout]
          have hs1 : set2 y i j false b = setCoord (setCoord y j b) i false := by
            funext r; by_cases hrj : r = j <;> by_cases hri : r = i <;> simp [set2, setCoord, hrj, hri, hij, hij.symm]
          have hs2 : set2 y i j true b = setCoord (setCoord y j b) i true := by
            funext r; by_cases hrj : r = j <;> by_cases hri : r = i <;> simp [set2, setCoord, hrj, hri, hij, hij.symm]
          rw [hs1, hs2, hindep (setCoord y j b) outW.val outW rfl (hout_not_in i)]
        rw [hsame false, hsame true] at hodd
        generalize f (set2 y i j true false) = b0 at hodd
        generalize f (set2 y i j true true) = b1 at hodd
        cases b0 <;> cases b1 <;> simp [isOddWeight] at hodd)
    -- 4. Hence EVERY non-output wire has fanout ≥ 1!
    have hlive : ∀ w : Fin (m + g), w ≠ outW → 1 ≤ c.fanout w := by
      intro w hw
      by_cases hlt : w.val < m
      · exact hprim_fo ⟨w.val, hlt⟩
      · let k : Fin g := ⟨w.val - m, by omega⟩
        have hw_eq : w = ⟨m + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        rcases hred.live k with ⟨neg, hwire⟩ | hfo
        · rw [hout] at hwire
          injection hwire with hw_out _
          exact absurd (hw_eq.trans hw_out.symm) hw
        · rw [hw_eq]; exact hfo
    -- 5. Distinct endpoints via endpoint_inj!
    have hinj := endpoint_inj c hcomp hred hrich hout hlive
    let eps : List (Fin (m + g)) := (List.finRange m).map (fun i => endpoint c outW ⟨i.val, by omega⟩)
    let branchEps : List (Fin (m + g)) := eps.filter (fun w => w != outW)
    -- eps has length m and is Nodup
    have heps_nd : eps.Nodup := by
      have hmap_nd : ∀ (l : List (Fin m)), l.Nodup →
          (l.map (fun i => endpoint c outW ⟨i.val, by omega⟩)).Nodup := by
        intro l hnd
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, ih hnd.2⟩
          rintro ⟨y, hy, heq⟩
          have hxy : x ≠ y := fun h => hnd.1 (h ▸ hy)
          exact hinj y x hxy.symm heq
      exact hmap_nd (List.finRange m) (List.nodup_finRange m)
    have hbr_nd : branchEps.Nodup := by
      have hnodup_filter : ∀ (p : Fin (m + g) → Bool) (l : List (Fin (m + g))),
          l.Nodup → (l.filter p).Nodup := by
        intro p l hnd
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons]
          cases p x
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih hnd.2
          · simp only [↓reduceIte, List.nodup_cons]
            exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, ih hnd.2⟩
      exact hnodup_filter _ eps heps_nd
    -- At most 1 element of eps equals outW, so branchEps.length ≥ m - 1!
    have hbr_len : m - 1 ≤ branchEps.length := by
      have hfilter_len : ∀ (l : List (Fin (m + g))), l.Nodup →
          l.length - 1 ≤ (l.filter (fun w => w != outW)).length := by
        intro l hnd
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons, List.length_cons]
          by_cases hx : x = outW
          · subst hx
            have hbx : (x != x) = false := by simp
            have hall : ∀ y ∈ xs, (y != x) = true := fun y hy => by
              simp [bne_iff_ne]; exact fun h => hnd.1 (h ▸ hy)
            have hfeq : xs.filter (fun w => w != x) = xs := List.filter_eq_self.mpr hall
            rw [hbx, hfeq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · have hbx : (x != outW) = true := by simp [bne_iff_ne, hx]
            rw [hbx]; simp only [↓reduceIte, List.length_cons]
            have := ih hnd.2; omega
      have h1 := hfilter_len eps heps_nd
      have hlen : eps.length = m := by simp [eps, List.length_map, List.length_finRange]
      rw [hlen] at h1
      exact h1
    -- Every w ∈ branchEps satisfies w ≠ outW and 2 ≤ c.fanout w!
    have hbr_prop : ∀ w ∈ branchEps, w ≠ outW ∧ 2 ≤ c.fanout w := by
      intro w hw
      simp only [branchEps, eps, List.mem_filter, List.mem_map, bne_iff_ne] at hw
      rcases hw with ⟨⟨i, _, rfl⟩, hne⟩
      refine ⟨hne, ?_⟩
      rcases endpoint_stops c outW hlive ⟨i.val, by omega⟩ with heq | hge2
      · exact absurd heq hne
      · exact hge2
    -- Sum lower bound: fanout w ≥ (if w ≠ outW then 1 else 0) + (if w ∈ branchEps then 1 else 0)
    let lb1 : Fin (m + g) → Nat := fun w => if w ≠ outW then 1 else 0
    let lb2 : Fin (m + g) → Nat := fun w => if w ∈ branchEps then 1 else 0
    have hpw : ∀ w ∈ List.finRange (m + g), lb1 w + lb2 w ≤ c.fanout w := by
      intro w _
      by_cases hmem : w ∈ branchEps
      · have ⟨hne, hge2⟩ := hbr_prop w hmem
        simp [lb1, lb2, hne, hmem, hge2]
      · by_cases hne : w ≠ outW
        · have hge1 := hlive w hne
          simp [lb1, lb2, hne, hmem, hge1]
        · have hweq : w = outW := Classical.byContradiction hne
          subst hweq
          simp [lb1, lb2, hmem]
    have hsum_le := foldl_le_of_pointwise (List.finRange (m + g)) (fun w => lb1 w + lb2 w) c.fanout hpw
    rw [sum_fanout] at hsum_le
    -- Split sum of (lb1 + lb2)
    have hsplit : ∀ (ws : List (Fin (m + g))) (f1 f2 : Fin (m + g) → Nat),
        ws.foldl (fun acc w => acc + (f1 w + f2 w)) 0 =
          ws.foldl (fun acc w => acc + f1 w) 0 + ws.foldl (fun acc w => acc + f2 w) 0 := by
      intro ws f1 f2
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift ws (fun w => f1 w + f2 w), foldl_add_shift ws f1, foldl_add_shift ws f2, ih]
        omega
    rw [hsplit] at hsum_le
    -- Compute sum of lb1 = m + g - 1
    have hsum1 : (List.finRange (m + g)).foldl (fun acc w => acc + lb1 w) 0 = m + g - 1 := by
      have hgen : ∀ (l : List (Fin (m + g))), l.Nodup →
          l.foldl (fun acc w => acc + lb1 w) 0 = if outW ∈ l then l.length - 1 else l.length := by
        intro l hnd
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.foldl_cons, Nat.zero_add, List.mem_cons, List.length_cons]
          rw [foldl_add_shift, ih hnd.2]
          by_cases hx : x = outW
          · subst hx; simp [lb1, hnd.1]
          · have hne : outW ≠ x := fun h => hx h.symm
            by_cases hmem : outW ∈ xs
            · have hpos : 1 ≤ xs.length := List.length_pos_of_mem hmem
              simp [lb1, hx, hne, hmem]; omega
            · simp [lb1, hx, hne, hmem]; omega
      have := hgen (List.finRange (m + g)) (List.nodup_finRange (m + g))
      simp [List.mem_finRange, List.length_finRange] at this
      exact this
    -- Compute sum of lb2 = branchEps.length
    have hsum2 : (List.finRange (m + g)).foldl (fun acc w => acc + lb2 w) 0 = branchEps.length := by
      have hgen : ∀ (bs : List (Fin (m + g))), bs.Nodup →
          (List.finRange (m + g)).foldl (fun acc w => acc + (if w ∈ bs then 1 else 0)) 0 = bs.length := by
        intro bs hnd
        induction bs with
        | nil =>
          have h0 : ∀ (ws : List (Fin (m + g))), ws.foldl (fun acc _ => acc) 0 = 0 := by
            intro ws; induction ws with | nil => rfl | cons _ _ ih => exact ih
          simpa using h0 (List.finRange (m + g))
        | cons b bs ih =>
          rw [List.nodup_cons] at hnd
          have hrew : ∀ w : Fin (m + g), (if w ∈ b :: bs then 1 else 0) =
              (if b = w then 1 else 0) + (if w ∈ bs then 1 else 0) := by
            intro w
            by_cases hbw : b = w
            · subst hbw; simp [hnd.1]
            · have hwb : w ≠ b := fun h => hbw h.symm
              simp [hbw, hwb]
          have hconv : (List.finRange (m + g)).foldl (fun acc w => acc + (if w ∈ b :: bs then 1 else 0)) 0 =
              (List.finRange (m + g)).foldl (fun acc w => acc + ((if b = w then 1 else 0) + (if w ∈ bs then 1 else 0))) 0 := by
            congr 1; funext acc w; rw [hrew]
          rw [hconv, hsplit, ih hnd.2]
          have hind : ∀ (l : List (Fin (m + g))), l.Nodup →
              l.foldl (fun acc w => acc + (if b = w then 1 else 0)) 0 = if b ∈ l then 1 else 0 := by
            intro l hndl
            induction l with
            | nil => simp
            | cons x xs ihx =>
              rw [List.nodup_cons] at hndl
              simp only [List.foldl_cons, Nat.zero_add, List.mem_cons]
              rw [foldl_add_shift, ihx hndl.2]
              by_cases hbx : b = x
              · subst hbx; simp [hndl.1]
              · simp [hbx]
          have h1 := hind (List.finRange (m + g)) (List.nodup_finRange (m + g))
          simp [List.mem_finRange] at h1
          simp [h1]; omega
      exact hgen branchEps hbr_nd
    rw [hsum1, hsum2] at hsum_le
    omega

end Circuit
end McspLean
