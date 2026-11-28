import McspLean.B2Circuit
import McspLean.AffinePairTest
import McspLean.AffineMaps

/-!
# Demenkov–Kulikov 3-Gate Affine Step & Full Theorem I-v8A (`C(f) ≥ 2n + t - 2`)

Zero-dependency Lean 4 formalization of:
1. Gate-deletion invariants (`ClosedDeadBelow`, `elimGate_to_closedDeadBelow`, `elimClosedDeadSet`,
   `elimDegenerate_at`, `elimTwoDegenerate`).
2. Private fan-out-1 XOR cones (`xorConeAux`, `xorConeAux_spec`): exact parity semantics,
   disjointness (`Nodup`), size bound `popcount mask ≤ S.length + 1`, and internal consumer closure.
3. The 3-gate Demenkov–Kulikov affine hyperplane elimination step (`affine_elim_three_gates`):
   - Case 1: Branching XOR cone (`fanout k0 ≥ 2`)
   - Case 2: Nonlinear gate `k0` with a private XOR cone predecessor `r < k0`
   - Case 3: Nonlinear gate `k0` on two primary inputs `p1, p2` (Subcases 3a, 3b, 3c)
4. **Theorem I-v8A** (`theorem_I_v8A`): `R_t t f → t + 2 ≤ n → SizeGe f (2 * n + t - 2)`.
5. **Slope-Two Necessary Condition** (`slope_two_necessity`): `5 ≤ n → SizeLe f (2 * n) → ¬ R_t 3 f`.
-/

namespace McspLean

/-! ### `Op2` Algebraic Helpers -/

namespace Op2

theorem eval_xor_f00 (op : Op2) (h : op.isXor = true) (a b : Bool) :
    op.eval a b = ((op.f00 ^^ a) ^^ b) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
    cases a <;> cases b <;> revert h <;> decide

theorem not_deg_not_nl_isXor (op : Op2) (hd : op.isDegenerate = false) (hnl : op.isNonlinear = false) :
    op.isXor = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> revert hd hnl <;> decide

theorem not_deg_not_xor_isNonlinear (op : Op2) (hd : op.isDegenerate = false) (hx : op.isXor = false) :
    op.isNonlinear = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> revert hd hx <;> decide

theorem isDegenerate_fixLeftOp (op : Op2) (c : Bool) :
    (op.fixLeftOp c).isDegenerate = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases c <;> decide

theorem isDegenerate_fixRightOp (op : Op2) (c : Bool) :
    (op.fixRightOp c).isDegenerate = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases c <;> decide

theorem isDegenerate_absorbLeft (op : Op2) (neg : Bool) (h : op.isDegenerate = true) :
    (op.absorbLeft neg).isDegenerate = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases neg <;> revert h <;> decide

theorem isDegenerate_absorbRight (op : Op2) (neg : Bool) (h : op.isDegenerate = true) :
    (op.absorbRight neg).isDegenerate = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases neg <;> revert h <;> decide

theorem fixLeft_fixRight_const (op : Op2) (c1 c2 : Bool) :
    (op.fixLeftOp c1).fixRightOp c2 = Op2.const (op.eval c1 c2) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases c1 <;> cases c2 <;> decide

theorem fixRight_fixLeft_const (op : Op2) (c1 c2 : Bool) :
    (op.fixRightOp c2).fixLeftOp c1 = Op2.const (op.eval c1 c2) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases c1 <;> cases c2 <;> decide

theorem eval_const (c a b : Bool) : (Op2.const c).eval a b = c := by
  cases a <;> cases b <;> rfl

end Op2

/-! ### Well-Ordering & List Extremum Helpers -/

private theorem exists_min_nat (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  have haux : ∀ k, (∃ n, n ≤ k ∧ P n) → ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
    intro k
    induction k with
    | zero =>
      rintro ⟨n, hle, hn⟩
      have h0 : n = 0 := by omega
      subst h0
      exact ⟨0, hn, fun _ _ => Nat.zero_le _⟩
    | succ k ih =>
      rintro ⟨n, hle, hn⟩
      by_cases hprev : ∃ m, m ≤ k ∧ P m
      · exact ih hprev
      · refine ⟨n, hn, fun m hm => Classical.byContradiction (fun hlt => hprev ⟨m, by omega, hm⟩)⟩
  rcases hex with ⟨n, hn⟩
  exact haux n ⟨n, Nat.le_refl n, hn⟩

private theorem exists_max_in_list {g : Nat} (l : List (Fin g)) (hne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, y.val ≤ x.val := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil =>
      exact ⟨a, List.mem_cons_self, fun y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _⟩
    | cons b bs =>
      rcases ih (List.cons_ne_nil b bs) with ⟨m, hm_mem, hm_max⟩
      by_cases hle : m.val ≤ a.val
      · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | htl
        · exact Nat.le_refl _
        · have := hm_max y htl; omega
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | htl
        · omega
        · exact hm_max y htl

private theorem exists_max_in_common {g : Nat} (l1 l2 : List (Fin g))
    (h : ∃ x, x ∈ l1 ∧ x ∈ l2) :
    ∃ x, x ∈ l1 ∧ x ∈ l2 ∧ ∀ y, y ∈ l1 → y ∈ l2 → y.val ≤ x.val := by
  let common := l1.filter (fun z => decide (z ∈ l2))
  have hne : common ≠ [] := by
    intro hemp
    rcases h with ⟨x, h1, h2⟩
    have hmem : x ∈ common := List.mem_filter.mpr ⟨h1, by simp [h2]⟩
    rw [hemp] at hmem; simp at hmem
  rcases exists_max_in_list common hne with ⟨x, hx_mem, hx_max⟩
  have hx := List.mem_filter.mp hx_mem
  refine ⟨x, hx.1, of_decide_eq_true hx.2, fun y hy1 hy2 => ?_⟩
  exact hx_max y (List.mem_filter.mpr ⟨hy1, by simp [hy2]⟩)

private theorem nodup_filter_fin {g : Nat} (p : Fin g → Bool) (l : List (Fin g)) (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, ih hnd.2⟩

private theorem filter_neq_length {g : Nat} (l : List (Fin g)) (a : Fin g)
    (hnd : l.Nodup) (ha : a ∈ l) :
    (l.filter (fun z => z != a)).length + 1 = l.length := by
  rcases list_split_mem a l ha with ⟨lA, lB, rfl⟩
  have hnd' := (nodup_append_iff lA (a :: lB)).mp hnd
  have hnotB := (List.nodup_cons.mp hnd'.2.1).1
  have hnotA : a ∉ lA := fun h => hnd'.2.2 a h List.mem_cons_self
  have hfA : lA.filter (fun z => z != a) = lA := List.filter_eq_self.mpr (fun z hz => by
    simp [bne_iff_ne]; exact fun h => hnotA (h ▸ hz))
  have hfB : lB.filter (fun z => z != a) = lB := List.filter_eq_self.mpr (fun z hz => by
    simp [bne_iff_ne]; exact fun h => hnotB (h ▸ hz))
  simp only [List.filter_append, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, hfA, hfB, List.length_append, List.length_cons]
  omega

namespace Circuit

/-! ### Fan-Out, Index Shifting, and Gate-Deletion Invariants -/

/-- When no gate has duplicate operands, `fanout w ≥ 2` yields two distinct consumer gates. -/
theorem fanout_ge_two_two_gates {n g : Nat} (c : Circuit n g)
    (hdist : ∀ k : Fin g, (c.gates k).lhs ≠ (c.gates k).rhs)
    (w : Fin (n + g)) (hfo : 2 ≤ c.fanout w) :
    ∃ q1 q2 : Fin g, q1 ≠ q2 ∧
      ((c.gates q1).lhs.val = w.val ∨ (c.gates q1).rhs.val = w.val) ∧
      ((c.gates q2).lhs.val = w.val ∨ (c.gates q2).rhs.val = w.val) := by
  have hpos : 1 ≤ c.fanout w := by omega
  rcases (fanout_pos_iff c w).mp hpos with ⟨q1, hq1⟩
  refine ⟨q1, ?_⟩
  exact Classical.byContradiction (fun hno => by
    have hall_other : ∀ j : Fin g, j ≠ q1 →
        (c.gates j).lhs.val ≠ w.val ∧ (c.gates j).rhs.val ≠ w.val := by
      intro j hj
      exact ⟨fun hl => hno ⟨j, fun heq => hj heq.symm, hq1, Or.inl hl⟩,
             fun hr => hno ⟨j, fun heq => hj heq.symm, hq1, Or.inr hr⟩⟩
    let fn : Fin g → Nat := fun k =>
      (if (c.gates k).lhs.val = w.val then 1 else 0) +
      (if (c.gates k).rhs.val = w.val then 1 else 0)
    have hfn_le1 : fn q1 ≤ 1 := by
      dsimp [fn]
      by_cases hl : (c.gates q1).lhs.val = w.val
      · have hr : (c.gates q1).rhs.val ≠ w.val := fun hr =>
          hdist q1 (Fin.ext (hl.trans hr.symm))
        simp [hl, hr]
      · by_cases hr : (c.gates q1).rhs.val = w.val <;> simp [hl, hr]
    have hfn_zero : ∀ j : Fin g, j ≠ q1 → fn j = 0 := by
      intro j hj; have ⟨hl, hr⟩ := hall_other j hj; simp [fn, hl, hr]
    have hsum : ∀ (l : List (Fin g)), l.Nodup →
        l.foldl (fun acc x => acc + fn x) 0 ≤ 1 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift]
        by_cases hx : x = q1
        · subst hx
          have hxs0 : xs.foldl (fun acc y => acc + fn y) 0 = 0 := by
            rw [foldl_zero_iff]; intro y hy
            exact hfn_zero y (fun h => hnd.1 (h ▸ hy))
          omega
        · have hfx0 := hfn_zero x hx
          have := ih hnd.2
          omega
    have hfo_eq : c.fanout w = (List.finRange g).foldl (fun acc x => acc + fn x) 0 := by
      unfold fanout; congr 1; funext acc u; dsimp [fn]; omega
    have hle := hsum (List.finRange g) (List.nodup_finRange g)
    omega)

/-- Shift gate index `j ≠ k` down after removing gate `k : Fin g`. -/
def shiftGate {g : Nat} (k : Fin g) (j : Fin g) (hjk : j ≠ k) : Fin (g - 1) :=
  if h : j.val < k.val then
    ⟨j.val, by have := k.isLt; omega⟩
  else
    ⟨j.val - 1, by
      have hne : j.val ≠ k.val := fun h' => hjk (Fin.ext h')
      have := j.isLt; omega⟩

theorem shiftGate_inj {g : Nat} (k j1 j2 : Fin g) (h1 : j1 ≠ k) (h2 : j2 ≠ k)
    (heq : shiftGate k j1 h1 = shiftGate k j2 h2) : j1 = j2 := by
  have hv := congrArg Fin.val heq
  unfold shiftGate at hv
  have hn1 : j1.val ≠ k.val := fun h => h1 (Fin.ext h)
  have hn2 : j2.val ≠ k.val := fun h => h2 (Fin.ext h)
  by_cases c1 : j1.val < k.val <;> by_cases c2 : j2.val < k.val <;>
    simp only [c1, c2, ↓reduceDIte] at hv <;> apply Fin.ext <;> omega

theorem shiftGate_ge {g : Nat} (k j : Fin g) (hjk : j ≠ k) (bound : Nat)
    (hbk : bound ≤ k.val) (hbj : bound ≤ j.val) :
    bound ≤ (shiftGate k j hjk).val := by
  unfold shiftGate
  by_cases h : j.val < k.val
  · simp only [h, ↓reduceDIte]; omega
  · simp only [h, ↓reduceDIte]
    have hne : j.val ≠ k.val := fun h' => hjk (Fin.ext h')
    omega

/-- Helper: `rewriteGate` preserves `isDegenerate = true` for any gate `gt`. -/
theorem rewriteGate_preserves_deg {m kval j1 : Nat} (hjk : kval ≤ j1) (rep : WireRep m kval)
    (gt : Gate m (j1 + 1)) (hdeg : gt.op.isDegenerate = true) :
    (rewriteGate hjk rep gt).op.isDegenerate = true := by
  unfold rewriteGate
  cases rep with
  | const b hn =>
    by_cases hl : gt.lhs.val = m + kval <;> by_cases hr : gt.rhs.val = m + kval
    · simp only [hl, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ b
    · by_cases hr2 : gt.rhs.val < m + kval <;>
        (simp only [hl, hr, hr2, ↓reduceDIte]; exact Op2.isDegenerate_fixLeftOp _ b)
    · by_cases hl2 : gt.lhs.val < m + kval <;>
        (simp only [hl, hl2, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ b)
    · by_cases hl2 : gt.lhs.val < m + kval <;> by_cases hr2 : gt.rhs.val < m + kval <;>
        (simp only [hl, hl2, hr, hr2, ↓reduceDIte]; exact hdeg)
  | wire rw rneg =>
    by_cases hl : gt.lhs.val = m + kval <;> by_cases hr : gt.rhs.val = m + kval
    · simp only [hl, hr, ↓reduceDIte]
      exact Op2.isDegenerate_absorbRight _ rneg (Op2.isDegenerate_absorbLeft _ rneg hdeg)
    · by_cases hr2 : gt.rhs.val < m + kval <;>
        (simp only [hl, hr, hr2, ↓reduceDIte]; exact Op2.isDegenerate_absorbLeft _ rneg hdeg)
    · by_cases hl2 : gt.lhs.val < m + kval <;>
        (simp only [hl, hl2, hr, ↓reduceDIte]; exact Op2.isDegenerate_absorbRight _ rneg hdeg)
    · by_cases hl2 : gt.lhs.val < m + kval <;> by_cases hr2 : gt.rhs.val < m + kval <;>
        (simp only [hl, hl2, hr, hr2, ↓reduceDIte]; exact hdeg)

/-- `elimGate` preserves `isDegenerate = true` on every other gate `j ≠ k`. -/
theorem elimGate_preserves_deg {m g : Nat} (c : Circuit m g) (k : Fin g)
    (rep : WireRep m k.val) (j : Fin g) (hjk : j ≠ k)
    (hdeg : (c.gates j).op.isDegenerate = true) :
    ((c.elimGate k rep).gates (shiftGate k j hjk)).op.isDegenerate = true := by
  have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  by_cases hlt : j.val < k.val
  · have hs : (shiftGate k j hjk).val < k.val := by simp [shiftGate, hlt]
    rw [gates_elimGate_lt c k rep (shiftGate k j hjk) hs]
    have hjeq : (⟨(shiftGate k j hjk).val, by omega⟩ : Fin g) = j := Fin.ext (by simp [shiftGate, hlt])
    have hop : (c.gates ⟨(shiftGate k j hjk).val, by omega⟩).op = (c.gates j).op :=
      congrArg (fun u => (c.gates u).op) hjeq
    simpa [hop] using hdeg
  · have hs : ¬ (shiftGate k j hjk).val < k.val := by simp [shiftGate, hlt]; omega
    rw [gates_elimGate_ge c k rep (shiftGate k j hjk) hs]
    have hjeq : (⟨(shiftGate k j hjk).val + 1, by omega⟩ : Fin g) = j := Fin.ext (by simp [shiftGate, hlt]; omega)
    have hop : (c.gates ⟨(shiftGate k j hjk).val + 1, by omega⟩).op = (c.gates j).op :=
      congrArg (fun u => (c.gates u).op) hjeq
    exact rewriteGate_preserves_deg _ rep (c.gates ⟨(shiftGate k j hjk).val + 1, by omega⟩) (hop.symm ▸ hdeg)

/-- Helper: `rewriteGate` with a constant makes any gate reading `m + kval` degenerate. -/
theorem rewriteGate_const_consumer_deg {m kval j1 : Nat} (hm : 0 < m) (hjk : kval ≤ j1)
    (rc : Bool) (gt : Gate m (j1 + 1))
    (hread : gt.lhs.val = m + kval ∨ gt.rhs.val = m + kval) :
    (rewriteGate hjk (WireRep.const rc hm) gt).op.isDegenerate = true := by
  unfold rewriteGate
  by_cases hl : gt.lhs.val = m + kval <;> by_cases hr : gt.rhs.val = m + kval
  · simp only [hl, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ rc
  · by_cases hr2 : gt.rhs.val < m + kval <;>
      (simp only [hl, hr, hr2, ↓reduceDIte]; exact Op2.isDegenerate_fixLeftOp _ rc)
  · by_cases hl2 : gt.lhs.val < m + kval <;>
      (simp only [hl, hl2, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ rc)
  · rcases hread with h | h
    · exact absurd h hl
    · exact absurd h hr

/-- When gate `q` reads gate `k` (`k < q`), deleting `k` with a constant makes `q` degenerate! -/
theorem elimGateConst_makes_consumer_deg {m g : Nat} (hm : 0 < m) (c : Circuit m g)
    (k q : Fin g) (hqk : q ≠ k)
    (hread : (c.gates q).lhs.val = m + k.val ∨ (c.gates q).rhs.val = m + k.val)
    (rc : Bool) :
    ((c.elimGateConst hm k rc).gates (shiftGate k q hqk)).op.isDegenerate = true := by
  have hkq : k.val < q.val := by
    rcases hread with h | h
    · have := (c.gates q).lhs.isLt; omega
    · have := (c.gates q).rhs.isLt; omega
  have hnotlt : ¬ (shiftGate k q hqk).val < k.val := by
    unfold shiftGate; simp only [show ¬ (q.val < k.val) by omega, ↓reduceDIte]; omega
  unfold elimGateConst
  rw [gates_elimGate_ge c k (WireRep.const rc hm) (shiftGate k q hqk) hnotlt]
  have hqeq : (⟨(shiftGate k q hqk).val + 1, by omega⟩ : Fin g) = q := by
    apply Fin.ext; unfold shiftGate; simp only [show ¬ (q.val < k.val) by omega, ↓reduceDIte]; omega
  have hl_eq : (c.gates ⟨(shiftGate k q hqk).val + 1, by omega⟩).lhs.val = (c.gates q).lhs.val :=
    congrArg (fun u => (c.gates u).lhs.val) hqeq
  have hr_eq : (c.gates ⟨(shiftGate k q hqk).val + 1, by omega⟩).rhs.val = (c.gates q).rhs.val :=
    congrArg (fun u => (c.gates u).rhs.val) hqeq
  exact rewriteGate_const_consumer_deg hm _ rc _ (by rw [hl_eq, hr_eq]; exact hread)

/-- Helper: if `gt` has op `op0.fixLeftOp cv`, `lhs = 0`, `rhs = m + kval`, then `rewriteGate` with `const rc`
    produces `Op2.const (op0.eval cv rc)` (and symmetrically for `fixRightOp`). -/
theorem rewriteGate_fixLeft_const {m kval j1 : Nat} (hm : 0 < m) (hjk : kval ≤ j1)
    (rc cv : Bool) (op0 : Op2) (gt : Gate m (j1 + 1))
    (hop : gt.op = op0.fixLeftOp cv) (hl0 : gt.lhs.val = 0) (hrk : gt.rhs.val = m + kval) :
    (rewriteGate hjk (WireRep.const rc hm) gt).op = Op2.const (op0.eval cv rc) := by
  unfold rewriteGate
  have hl_ne : gt.lhs.val ≠ m + kval := by omega
  have hl_lt : gt.lhs.val < m + kval := by omega
  simp only [hl_ne, hl_lt, hrk, ↓reduceDIte, hop, Op2.fixLeft_fixRight_const]

theorem rewriteGate_fixRight_const {m kval j1 : Nat} (hm : 0 < m) (hjk : kval ≤ j1)
    (rc cv : Bool) (op0 : Op2) (gt : Gate m (j1 + 1))
    (hop : gt.op = op0.fixRightOp cv) (hlk : gt.lhs.val = m + kval) (hr0 : gt.rhs.val = 0) :
    (rewriteGate hjk (WireRep.const rc hm) gt).op = Op2.const (op0.eval rc cv) := by
  unfold rewriteGate
  have hr_ne : gt.rhs.val ≠ m + kval := by omega
  have hr_lt : gt.rhs.val < m + kval := by omega
  simp only [hlk, hr_ne, hr_lt, ↓reduceDIte, hop, Op2.fixRight_fixLeft_const]

theorem rewriteGate_shifts_gt_wire {m kval j1 t : Nat} (hm : 0 < m) (hjk : kval ≤ j1)
    (rc : Bool) (gt : Gate m (j1 + 1)) (ht : kval < t)
    (hread : gt.lhs.val = m + t ∨ gt.rhs.val = m + t) :
    (rewriteGate hjk (WireRep.const rc hm) gt).lhs.val = m + (t - 1) ∨
    (rewriteGate hjk (WireRep.const rc hm) gt).rhs.val = m + (t - 1) := by
  unfold rewriteGate
  rcases hread with hl | hr
  · left
    simp only [show gt.lhs.val ≠ m + kval by omega, show ¬ (gt.lhs.val < m + kval) by omega, ↓reduceDIte]
    omega
  · right
    simp only [show gt.rhs.val ≠ m + kval by omega, show ¬ (gt.rhs.val < m + kval) by omega, ↓reduceDIte]
    omega

/-- A closed dead set of gates `D` strictly below index `bound`. -/
def ClosedDeadBelow {m g : Nat} (c : Circuit m g) (bound : Nat) (D : List (Fin g)) : Prop :=
  D.Nodup ∧
  (∀ j ∈ D, j.val < bound) ∧
  (∀ j ∈ D, ∀ neg, c.out ≠ OutRef.wire ⟨m + j.val, by omega⟩ neg) ∧
  (∀ u : Fin g, u ∉ D → ∀ j ∈ D,
    (c.gates u).lhs.val ≠ m + j.val ∧ (c.gates u).rhs.val ≠ m + j.val)

/-- Deleting gate `k` (`bound ≤ k.val`) produces `ClosedDeadBelow` on `c.elimGate k rep` even
    when `k` itself was allowed to read gates in `D` (provided `rep` does not point into `D`). -/
theorem elimGate_to_closedDeadBelow {m g : Nat} (c : Circuit m g)
    (bound : Nat) (D : List (Fin g)) (k : Fin g) (hbk : bound ≤ k.val)
    (hnd : D.Nodup)
    (hbound : ∀ j ∈ D, j.val < bound)
    (hout_no : ∀ j ∈ D, ∀ neg, c.out ≠ OutRef.wire ⟨m + j.val, by omega⟩ neg)
    (hgate_no : ∀ u : Fin g, u ∉ D → u ≠ k → ∀ j ∈ D,
      (c.gates u).lhs.val ≠ m + j.val ∧ (c.gates u).rhs.val ≠ m + j.val)
    (rep : WireRep m k.val)
    (hrep : ∀ rw rneg, rep = WireRep.wire rw rneg → ∀ j ∈ D, rw.val ≠ m + j.val) :
    ∃ D' : List (Fin (g - 1)),
      D'.length = D.length ∧
      ClosedDeadBelow (c.elimGate k rep) bound D' := by
  have hk_gt : ∀ j ∈ D, j.val < k.val := fun j hj => by have := hbound j hj; omega
  let D' : List (Fin (g - 1)) :=
    D.pmap (fun j (h : j.val < k.val) => (⟨j.val, by have := k.isLt; omega⟩ : Fin (g - 1))) hk_gt
  have hD'_len : D'.length = D.length := List.length_pmap
  have hD'_mem : ∀ x : Fin (g - 1), x ∈ D' ↔ ∃ j ∈ D, x.val = j.val := by
    intro x
    simp only [D', List.mem_pmap]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, hxv⟩; exact ⟨j, hj, Fin.ext hxv.symm⟩
  have hD'_nd : D'.Nodup := by
    have hgen : ∀ (l : List (Fin g)) (hlnd : l.Nodup) (hlt : ∀ j ∈ l, j.val < k.val),
        (l.pmap (fun j (h : j.val < k.val) => (⟨j.val, by have := k.isLt; omega⟩ : Fin (g - 1))) hlt).Nodup := by
      intro l hlnd hlt
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hlnd
        simp only [List.pmap, List.nodup_cons, List.mem_pmap]
        refine ⟨?_, ih hlnd.2 _⟩
        rintro ⟨b, hb, heq⟩
        have hv := congrArg Fin.val heq
        simp only at hv
        exact hlnd.1 (Fin.ext hv ▸ hb)
    exact hgen D hnd hk_gt
  refine ⟨D', hD'_len, hD'_nd, ?_, ?_, ?_⟩
  · intro x hx
    rcases (hD'_mem x).mp hx with ⟨j, hj, hxv⟩
    rw [hxv]; exact hbound j hj
  · intro x hx neg hout
    rcases (hD'_mem x).mp hx with ⟨j, hj, hxv⟩
    have hjlt : j.val < k.val := hk_gt j hj
    rw [out_elimGate] at hout
    cases hco : c.out with
    | const b => rw [hco] at hout; simp at hout
    | wire w wneg =>
      rw [hco] at hout
      by_cases hwk : w.val = m + k.val
      · simp only [hwk, ↓reduceDIte] at hout
        cases hrep_c : rep with
        | const b hn => rw [hrep_c] at hout; simp at hout
        | wire rw rneg =>
          rw [hrep_c] at hout
          injection hout with hw_eq _
          have hv := congrArg Fin.val hw_eq
          simp only at hv
          exact hrep rw rneg hrep_c j hj (hv.trans (by omega))
      · simp only [hwk, ↓reduceDIte] at hout
        injection hout with hw_eq _
        have hv := congrArg Fin.val hw_eq
        unfold shiftDown at hv
        by_cases hlt : w.val < m + k.val
        · simp only [hlt, ↓reduceDIte] at hv
          have hv' : w.val = m + x.val := hv
          have hweq : w = ⟨m + j.val, by omega⟩ := Fin.ext (show w.val = m + j.val by omega)
          rw [hweq] at hco
          exact hout_no j hj wneg hco
        · simp only [hlt, ↓reduceDIte] at hv
          have hv' : w.val - 1 = m + x.val := hv
          omega
  · intro u hu x hx
    rcases (hD'_mem x).mp hx with ⟨j, hj, hxv⟩
    have hjlt : j.val < k.val := hk_gt j hj
    by_cases huk : u.val < k.val
    · rw [gates_elimGate_lt c k rep u huk]
      let u0 : Fin g := ⟨u.val, by omega⟩
      have hu0_not_D : u0 ∉ D := fun hmem => hu ((hD'_mem u).mpr ⟨u0, hmem, rfl⟩)
      have hu0_ne_k : u0 ≠ k := fun h => by have := congrArg Fin.val h; dsimp [u0] at this; omega
      have ⟨hl, hr⟩ := hgate_no u0 hu0_not_D hu0_ne_k j hj
      exact ⟨by simp [u0] at hl ⊢; omega, by simp [u0] at hr ⊢; omega⟩
    · rw [gates_elimGate_ge c k rep u huk]
      have hu0_not_D : (⟨u.val + 1, by omega⟩ : Fin g) ∉ D := fun hmem => by
        have := hk_gt ⟨u.val + 1, by omega⟩ hmem; simp only at this; omega
      have hu0_ne_k : (⟨u.val + 1, by omega⟩ : Fin g) ≠ k := fun h => by
        have := congrArg Fin.val h; simp only at this; omega
      have ⟨hl0, hr0⟩ := hgate_no ⟨u.val + 1, by omega⟩ hu0_not_D hu0_ne_k j hj
      unfold rewriteGate
      constructor
      · by_cases hl : (c.gates ⟨u.val + 1, by omega⟩).lhs.val = m + k.val
        · simp only [hl, ↓reduceDIte]
          cases hrep_c : rep with
          | const b hn => simp; omega
          | wire rw rneg => simp; have := hrep rw rneg hrep_c j hj; omega
        · by_cases hl2 : (c.gates ⟨u.val + 1, by omega⟩).lhs.val < m + k.val
          · simp only [hl, hl2, ↓reduceDIte]; simp; omega
          · simp only [hl, hl2, ↓reduceDIte]; simp; omega
      · by_cases hr : (c.gates ⟨u.val + 1, by omega⟩).rhs.val = m + k.val
        · simp only [hr, ↓reduceDIte]
          cases hrep_c : rep with
          | const b hn => simp; omega
          | wire rw rneg => simp; have := hrep rw rneg hrep_c j hj; omega
        · by_cases hr2 : (c.gates ⟨u.val + 1, by omega⟩).rhs.val < m + k.val
          · simp only [hr, hr2, ↓reduceDIte]; simp; omega
          · simp only [hr, hr2, ↓reduceDIte]; simp; omega

/-- Eliminate an entire closed dead set `D` (deleting all `D.length` gates) without
    changing the computed function on any input `x`. -/
theorem elimClosedDeadSet {m : Nat} (hm : 0 < m) :
    ∀ (d g : Nat) (c : Circuit m g) (bound : Nat) (D : List (Fin g)),
      D.length = d → ClosedDeadBelow c bound D →
      ∃ (g' : Nat) (c' : Circuit m g'), g' + d = g ∧ ∀ x, c'.eval x = c.eval x := by
  intro d
  induction d with
  | zero =>
    intro g c _ _ _ _
    exact ⟨g, c, by omega, fun _ => rfl⟩
  | succ d' ih =>
    intro g c bound D hlen hD
    have hne : D ≠ [] := fun h => by rw [h] at hlen; simp at hlen
    rcases exists_max_in_list D hne with ⟨jmax, hjmax_mem, hjmax_max⟩
    have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 jmax)
    have hno_gate : ∀ u : Fin g,
        (c.gates u).lhs.val ≠ m + jmax.val ∧ (c.gates u).rhs.val ≠ m + jmax.val := by
      intro u
      by_cases hu : u ∈ D
      · have hle := hjmax_max u hu
        have hl := (c.gates u).lhs.isLt
        have hr := (c.gates u).rhs.isLt
        exact ⟨by omega, by omega⟩
      · exact hD.2.2.2 u hu jmax hjmax_mem
    have hno_out : ∀ w neg, c.out = OutRef.wire w neg → w.val ≠ m + jmax.val := by
      intro w neg hout hw
      have hweq : w = ⟨m + jmax.val, by omega⟩ := Fin.ext hw
      rw [hweq] at hout
      exact hD.2.2.1 jmax hjmax_mem neg hout
    let Drest := D.filter (fun z => z != jmax)
    have hDrest_len : Drest.length = d' := by
      have := filter_neq_length D jmax hD.1 hjmax_mem
      dsimp [Drest]; omega
    have hDrest_lt : ∀ j ∈ Drest, j.val < jmax.val := fun j hj => by
      have ⟨hjD, hjne⟩ := List.mem_filter.mp hj
      simp only [bne_iff_ne] at hjne
      have hle := hjmax_max j hjD
      have hval : j.val ≠ jmax.val := fun h => hjne (Fin.ext h)
      omega
    have hDrest_gate : ∀ u : Fin g, u ∉ Drest → u ≠ jmax → ∀ j ∈ Drest,
        (c.gates u).lhs.val ≠ m + j.val ∧ (c.gates u).rhs.val ≠ m + j.val := by
      intro u hu hune j hj
      have hjD := (List.mem_filter.mp hj).1
      have huD : u ∉ D := fun hmem => hu (List.mem_filter.mpr ⟨hmem, by simp [bne_iff_ne, hune]⟩)
      exact hD.2.2.2 u huD j hjD
    rcases elimGate_to_closedDeadBelow c jmax.val Drest jmax (Nat.le_refl _)
        (nodup_filter_fin _ D hD.1) hDrest_lt
        (fun j hj neg => hD.2.2.1 j (List.mem_filter.mp hj).1 neg)
        hDrest_gate (WireRep.const false hm)
        (fun _ _ h => by cases h) with ⟨D', hD'_len, hD'_cl⟩
    let c1 : Circuit m (g - 1) := c.elimGateConst hm jmax false
    have hc1_eval : ∀ x, c1.eval x = c.eval x := eval_elimDeadGate hm c jmax hno_gate hno_out
    rcases ih (g - 1) c1 jmax.val D' (hD'_len.trans hDrest_len) hD'_cl with ⟨g', c', hg', hev'⟩
    exact ⟨g', c', by omega, fun x => (hev' x).trans (hc1_eval x)⟩

/-- Eliminate a single degenerate gate `k` (`bound ≤ k.val`), preserving both `ClosedDeadBelow`
    and `isDegenerate = true` on all other gates `u ≠ k`. -/
theorem elimDegenerate_at {m g : Nat} (hm : 0 < m) (c : Circuit m g)
    (k : Fin g) (hdeg : (c.gates k).op.isDegenerate = true)
    (bound : Nat) (D : List (Fin g)) (hD : ClosedDeadBelow c bound D) (hbk : bound ≤ k.val) :
    ∃ (c' : Circuit m (g - 1)) (D' : List (Fin (g - 1))),
      (∀ x, c'.eval x = c.eval x) ∧
      D'.length = D.length ∧
      ClosedDeadBelow c' bound D' ∧
      (∀ j : Fin g, (hjk : j ≠ k) → (c.gates j).op.isDegenerate = true →
        (c'.gates (shiftGate k j hjk)).op.isDegenerate = true) := by
  have hk_not_D : k ∉ D := fun hmem => by have := hD.2.1 k hmem; omega
  have hno_k : ∀ j ∈ D, (c.gates k).lhs.val ≠ m + j.val ∧ (c.gates k).rhs.val ≠ m + j.val :=
    hD.2.2.2 k hk_not_D
  rcases Op2.degenerate_classification (c.gates k).op hdeg with
    ⟨rc, hrc⟩ | ⟨rneg, hrl⟩ | ⟨rneg, hrr⟩
  · rcases elimGate_to_closedDeadBelow c bound D k hbk hD.1 hD.2.1 hD.2.2.1
      (fun u hu _ => hD.2.2.2 u hu) (WireRep.const rc hm) (fun _ _ h => by cases h) with
      ⟨D', hD'len, hD'cl⟩
    refine ⟨c.elimGateConst hm k rc, D', ?_, hD'len, hD'cl, ?_⟩
    · intro x
      exact eval_elimGateConst hm c k rc x (by rw [evalWire_gate]; exact hrc _ _)
    · intro j hjk hjdeg
      exact elimGate_preserves_deg c k (WireRep.const rc hm) j hjk hjdeg
  · rcases elimGate_to_closedDeadBelow c bound D k hbk hD.1 hD.2.1 hD.2.2.1
      (fun u hu _ => hD.2.2.2 u hu) (WireRep.wire (c.gates k).lhs rneg)
      (fun rw _ heq j hj => by injection heq with hrw _; subst hrw; exact (hno_k j hj).1) with
      ⟨D', hD'len, hD'cl⟩
    refine ⟨c.elimGateWire k (c.gates k).lhs rneg, D', ?_, hD'len, hD'cl, ?_⟩
    · intro x
      exact eval_elimGateWire c k (c.gates k).lhs rneg x (by rw [evalWire_gate]; exact hrl _ _)
    · intro j hjk hjdeg
      exact elimGate_preserves_deg c k (WireRep.wire (c.gates k).lhs rneg) j hjk hjdeg
  · rcases elimGate_to_closedDeadBelow c bound D k hbk hD.1 hD.2.1 hD.2.2.1
      (fun u hu _ => hD.2.2.2 u hu) (WireRep.wire (c.gates k).rhs rneg)
      (fun rw _ heq j hj => by injection heq with hrw _; subst hrw; exact (hno_k j hj).2) with
      ⟨D', hD'len, hD'cl⟩
    refine ⟨c.elimGateWire k (c.gates k).rhs rneg, D', ?_, hD'len, hD'cl, ?_⟩
    · intro x
      exact eval_elimGateWire c k (c.gates k).rhs rneg x (by rw [evalWire_gate]; exact hrr _ _)
    · intro j hjk hjdeg
      exact elimGate_preserves_deg c k (WireRep.wire (c.gates k).rhs rneg) j hjk hjdeg

/-- Eliminate two distinct degenerate gates `k1 ≠ k2` (both `≥ bound`), preserving `ClosedDeadBelow`. -/
theorem elimTwoDegenerate {m g : Nat} (hm : 0 < m) (c : Circuit m g)
    (k1 k2 : Fin g) (hne : k1 ≠ k2)
    (hd1 : (c.gates k1).op.isDegenerate = true)
    (hd2 : (c.gates k2).op.isDegenerate = true)
    (bound : Nat) (D : List (Fin g)) (hD : ClosedDeadBelow c bound D)
    (hb1 : bound ≤ k1.val) (hb2 : bound ≤ k2.val) :
    ∃ (g' : Nat) (c' : Circuit m g') (D' : List (Fin g')),
      g' + 2 = g ∧
      (∀ x, c'.eval x = c.eval x) ∧
      D'.length = D.length ∧
      ClosedDeadBelow c' bound D' := by
  have hg2 : 2 ≤ g := by
    have h1 := k1.isLt; have h2 := k2.isLt
    have hv : k1.val ≠ k2.val := fun h => hne (Fin.ext h)
    omega
  rcases elimDegenerate_at hm c k1 hd1 bound D hD hb1 with ⟨c1, D1, hev1, hlen1, hcl1, hdeg1⟩
  let k2' : Fin (g - 1) := shiftGate k1 k2 hne.symm
  have hd2' : (c1.gates k2').op.isDegenerate = true := hdeg1 k2 hne.symm hd2
  have hb2' : bound ≤ k2'.val := shiftGate_ge k1 k2 hne.symm bound hb1 hb2
  rcases elimDegenerate_at hm c1 k2' hd2' bound D1 hcl1 hb2' with ⟨c2, D2, hev2, hlen2, hcl2, _⟩
  exact ⟨g - 1 - 1, c2, D2, by omega, fun x => (hev2 x).trans (hev1 x),
         hlen2.trans hlen1, hcl2⟩

/-! ### Private Fan-Out-1 XOR Cones (`xorConeAux`) -/

/-- Recursively collect the gate cone, linear mask, and affine bias of wire `w`. -/
def xorConeAux {n g : Nat} (c : Circuit n g) (w : Fin (n + g)) :
    List (Fin g) × (Fin n → Bool) × Bool :=
  if hlt : w.val < n then
    ([], fun i => i.val == w.val, false)
  else
    let q : Fin g := ⟨w.val - n, by omega⟩
    let gt := c.gates q
    let wl : Fin (n + g) := ⟨gt.lhs.val, by have := gt.lhs.isLt; omega⟩
    let wr : Fin (n + g) := ⟨gt.rhs.val, by have := gt.rhs.isLt; omega⟩
    let rl := xorConeAux c wl
    let rr := xorConeAux c wr
    (q :: (rl.1 ++ rr.1), fun i => rl.2.1 i ^^ rr.2.1 i, (gt.op.f00 ^^ rl.2.2) ^^ rr.2.2)
termination_by w.val
decreasing_by
  · have := gt.lhs.isLt; omega
  · have := gt.rhs.isLt; omega

/-- If every gate `j` with `j.val ≤ bound` is XOR-type, then every wire `w` with `w.val ≤ n + bound`
    computes an affine function `bias ^^ xorMask mask x`. -/
theorem all_xor_below_affine {n g : Nat} (c : Circuit n g) (bound : Nat)
    (hxor : ∀ j : Fin g, j.val ≤ bound → (c.gates j).op.isXor = true) :
    ∀ (w : Fin (n + g)), w.val ≤ n + bound →
      ∃ (b : Bool) (mask : Fin n → Bool),
        ∀ x, c.evalWire x w = (b ^^ xorMask mask x) := by
  have hmain : ∀ m (w : Fin (n + g)), w.val = m → w.val ≤ n + bound →
      ∃ (b : Bool) (mask : Fin n → Bool),
        ∀ x, c.evalWire x w = (b ^^ xorMask mask x) := by
    intro m
    refine Nat.strongRecOn m (fun m ih w hwn hle => ?_)
    by_cases hlt : w.val < n
    · let i0 : Fin n := ⟨w.val, hlt⟩
      refine ⟨false, fun i => i == i0, fun x => ?_⟩
      rw [evalWire_input_of_lt c x w hlt, xorMask_single, bool_false_xor]
    · let q : Fin g := ⟨w.val - n, by omega⟩
      have hqle : q.val ≤ bound := by dsimp [q]; omega
      have hqxor := hxor q hqle
      have hw_eq : w = ⟨n + q.val, by omega⟩ := Fin.ext (by dsimp [q]; omega)
      let wl : Fin (n + g) := castWire q.isLt (c.gates q).lhs
      let wr : Fin (n + g) := castWire q.isLt (c.gates q).rhs
      have hwl_lt : wl.val < m := by have := (c.gates q).lhs.isLt; dsimp [wl, castWire, q] at *; omega
      have hwr_lt : wr.val < m := by have := (c.gates q).rhs.isLt; dsimp [wr, castWire, q] at *; omega
      rcases ih wl.val hwl_lt wl rfl (by omega) with ⟨bl, ml, hL⟩
      rcases ih wr.val hwr_lt wr rfl (by omega) with ⟨br, mr, hR⟩
      refine ⟨((c.gates q).op.f00 ^^ bl) ^^ br, fun i => ml i ^^ mr i, fun x => ?_⟩
      have hcw : c.evalWire x w = c.evalWire x ⟨n + q.val, by omega⟩ := congrArg _ hw_eq
      rw [hcw, evalWire_gate, Op2.eval_xor_f00 _ hqxor, hL x, hR x, xorMask_xor_mask]
      cases (c.gates q).op.f00 <;> cases bl <;> cases br <;>
        cases xorMask ml x <;> cases xorMask mr x <;> rfl
  exact fun w hle => hmain w.val w rfl hle

/-- Master structural theorem for a private XOR cone rooted at wire `w ≤ n + r`:
    computes `bias ^^ xorMask mask x`, satisfies `popcount mask ≤ S.length + 1`, is `Nodup`,
    contains `q` when `w = n + q`, and every proper subgate `j ∈ S` (`n + j < w`) has its
    unique consumer gate inside `S`! -/
theorem xorConeAux_spec {n g : Nat} (c : Circuit n g) (r : Fin g)
    (hdist : ∀ k : Fin g, (c.gates k).lhs ≠ (c.gates k).rhs)
    (hr_xor : (c.gates r).op.isXor = true)
    (hbelow_xor : ∀ j : Fin g, j.val < r.val → (c.gates j).op.isXor = true)
    (hbelow_fo : ∀ j : Fin g, j.val < r.val → c.fanout ⟨n + j.val, by omega⟩ = 1) :
    ∀ (w : Fin (n + g)), w.val ≤ n + r.val →
      let res := xorConeAux c w
      (∀ x, c.evalWire x w = (res.2.2 ^^ xorMask res.2.1 x)) ∧
      popcount res.2.1 ≤ res.1.length + 1 ∧
      res.1.Nodup ∧
      (∀ j ∈ res.1, n + j.val ≤ w.val) ∧
      (∀ (q : Fin g), w.val = n + q.val → q ∈ res.1) ∧
      (∀ j ∈ res.1, n + j.val < w.val →
        ∃ u ∈ res.1, (c.gates u).lhs.val = n + j.val ∨ (c.gates u).rhs.val = n + j.val) := by
  have hmain : ∀ m (w : Fin (n + g)), w.val = m → w.val ≤ n + r.val →
      let res := xorConeAux c w
      (∀ x, c.evalWire x w = (res.2.2 ^^ xorMask res.2.1 x)) ∧
      popcount res.2.1 ≤ res.1.length + 1 ∧
      res.1.Nodup ∧
      (∀ j ∈ res.1, n + j.val ≤ w.val) ∧
      (∀ (q : Fin g), w.val = n + q.val → q ∈ res.1) ∧
      (∀ j ∈ res.1, n + j.val < w.val →
        ∃ u ∈ res.1, (c.gates u).lhs.val = n + j.val ∨ (c.gates u).rhs.val = n + j.val) := by
    intro m
    refine Nat.strongRecOn m (fun m ih w hwn hle => ?_)
    by_cases hlt : w.val < n
    · have hunf : xorConeAux c w = ([], fun i => i.val == w.val, false) := by
        conv => lhs; unfold xorConeAux
        simp only [hlt, ↓reduceDIte]
      simp only [hunf]
      let i0 : Fin n := ⟨w.val, hlt⟩
      have hmask_eq : (fun i : Fin n => i.val == w.val) = (fun i : Fin n => i == i0) := by
        funext i
        by_cases h : i = i0
        · subst h; simp [i0]
        · have hv : i.val ≠ w.val := fun hv => h (Fin.ext hv)
          rw [beq_false_of_ne hv, beq_false_of_ne h]
      refine ⟨fun x => ?_, ?_, List.nodup_nil, fun j hj => by simp at hj,
              fun q hq => by omega, fun j hj => by simp at hj⟩
      · rw [evalWire_input_of_lt c x w hlt, hmask_eq, xorMask_single, bool_false_xor]
      · rw [hmask_eq, popcount_single]; exact Nat.le_refl 1
    · let q : Fin g := ⟨w.val - n, by omega⟩
      have hq_val : q.val = w.val - n := rfl
      have hqle : q.val ≤ r.val := by omega
      have hqxor : (c.gates q).op.isXor = true := by
        by_cases hqr : q.val = r.val
        · have heq : q = r := Fin.ext hqr
          rw [heq]; exact hr_xor
        · exact hbelow_xor q (by omega)
      have hw_eq : w = ⟨n + q.val, by omega⟩ := Fin.ext (by simp only; omega)
      let wl : Fin (n + g) := ⟨(c.gates q).lhs.val, by have := (c.gates q).lhs.isLt; omega⟩
      let wr : Fin (n + g) := ⟨(c.gates q).rhs.val, by have := (c.gates q).rhs.isLt; omega⟩
      have hwl_val : wl.val = (c.gates q).lhs.val := rfl
      have hwr_val : wr.val = (c.gates q).rhs.val := rfl
      have hunf : xorConeAux c w =
          (q :: ((xorConeAux c wl).1 ++ (xorConeAux c wr).1),
           fun i => (xorConeAux c wl).2.1 i ^^ (xorConeAux c wr).2.1 i,
           ((c.gates q).op.f00 ^^ (xorConeAux c wl).2.2) ^^ (xorConeAux c wr).2.2) := by
        conv => lhs; unfold xorConeAux
        simp only [hlt, ↓reduceDIte]
        rfl
      have hwl_lt : wl.val < m := by have := (c.gates q).lhs.isLt; omega
      have hwr_lt : wr.val < m := by have := (c.gates q).rhs.isLt; omega
      rcases ih wl.val hwl_lt wl rfl (by omega) with
        ⟨hevL, hpcL, hndL, hleL, hmemL, hconsL⟩
      rcases ih wr.val hwr_lt wr rfl (by omega) with
        ⟨hevR, hpcR, hndR, hleR, hmemR, hconsR⟩
      simp only [hunf]
      -- Show sl and sr are disjoint!
      have hdisj : ∀ z, z ∈ (xorConeAux c wl).1 → z ∉ (xorConeAux c wr).1 := by
        intro z hzL hzR
        rcases exists_max_in_common (xorConeAux c wl).1 (xorConeAux c wr).1 ⟨z, hzL, hzR⟩ with
          ⟨zmax, hzmL, hzmR, hzm_max⟩
        have hzmax_lt_q : zmax.val < q.val := by
          have := hleL zmax hzmL; have := (c.gates q).lhs.isLt; omega
        have hfo1 : c.fanout ⟨n + zmax.val, by omega⟩ = 1 := hbelow_fo zmax (by omega)
        rcases fanout_eq_one_unique c ⟨n + zmax.val, by omega⟩ hfo1 with ⟨ku, _, _, _, huniq⟩
        have hle_wl := hleL zmax hzmL
        have hle_wr := hleR zmax hzmR
        by_cases heql : n + zmax.val = wl.val
        · have hku_q : q = ku := huniq q (Or.inl (by simp; omega))
          have hneqr : n + zmax.val ≠ wr.val := fun heqr =>
            hdist q (Fin.ext (by omega))
          rcases hconsR zmax hzmR (by omega) with ⟨ur, hur_mem, hur_read⟩
          have hku_ur : ur = ku := huniq ur (by simp; exact hur_read)
          have hur_le := hleR ur hur_mem
          have hq_ur : q = ur := hku_q.trans hku_ur.symm
          have := (c.gates q).rhs.isLt
          rw [← hq_ur] at hur_le; omega
        · by_cases heqr : n + zmax.val = wr.val
          · have hku_q : q = ku := huniq q (Or.inr (by simp; omega))
            rcases hconsL zmax hzmL (by omega) with ⟨ul, hul_mem, hul_read⟩
            have hku_ul : ul = ku := huniq ul (by simp; exact hul_read)
            have hul_le := hleL ul hul_mem
            have hq_ul : q = ul := hku_q.trans hku_ul.symm
            have := (c.gates q).lhs.isLt
            rw [← hq_ul] at hul_le; omega
          · rcases hconsL zmax hzmL (by omega) with ⟨ul, hul_mem, hul_read⟩
            rcases hconsR zmax hzmR (by omega) with ⟨ur, hur_mem, hur_read⟩
            have hul_eq_ur : ul = ur := (huniq ul (by simp; exact hul_read)).trans (huniq ur (by simp; exact hur_read)).symm
            subst hul_eq_ur
            have hlt_ul : zmax.val < ul.val := by
              rcases hul_read with h | h
              · have := (c.gates ul).lhs.isLt; omega
              · have := (c.gates ul).rhs.isLt; omega
            have := hzm_max ul hul_mem hur_mem
            omega
      have hq_not_app : q ∉ (xorConeAux c wl).1 ++ (xorConeAux c wr).1 := by
        simp only [List.mem_append]; rintro (h | h)
        · have := hleL q h; have := (c.gates q).lhs.isLt; omega
        · have := hleR q h; have := (c.gates q).rhs.isLt; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x
        have hcw : c.evalWire x w = c.evalWire x ⟨n + q.val, by omega⟩ := congrArg _ hw_eq
        rw [hcw, evalWire_gate, Op2.eval_xor_f00 _ hqxor]
        have hL' : c.evalWire x (castWire q.isLt (c.gates q).lhs) = c.evalWire x wl := rfl
        have hR' : c.evalWire x (castWire q.isLt (c.gates q).rhs) = c.evalWire x wr := rfl
        rw [hL', hR', hevL x, hevR x, xorMask_xor_mask]
        cases (c.gates q).op.f00 <;> cases (xorConeAux c wl).2.2 <;> cases (xorConeAux c wr).2.2 <;>
          cases xorMask (xorConeAux c wl).2.1 x <;> cases xorMask (xorConeAux c wr).2.1 x <;> rfl
      · have htri := popcount_xor_le (xorConeAux c wl).2.1 (xorConeAux c wr).2.1
        simp only [List.length_cons, List.length_append]
        omega
      · rw [List.nodup_cons]
        exact ⟨hq_not_app, (nodup_append_iff _ _).mpr ⟨hndL, hndR, hdisj⟩⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | happ
        · dsimp [q]; omega
        · rcases List.mem_append.mp happ with hL | hR
          · have := hleL j hL; omega
          · have := hleR j hR; omega
      · intro q' hq'
        have heq : q' = q := Fin.ext (by dsimp [q]; omega)
        subst heq; exact List.mem_cons_self
      · intro j hj hjlt
        rcases List.mem_cons.mp hj with rfl | happ
        · dsimp [q] at hjlt; omega
        · rcases List.mem_append.mp happ with hL | hR
          · by_cases heql : n + j.val = wl.val
            · exact ⟨q, List.mem_cons_self, Or.inl heql.symm⟩
            · have := hleL j hL
              rcases hconsL j hL (by omega) with ⟨u, hu, hread⟩
              exact ⟨u, List.mem_cons_of_mem q (List.mem_append_left _ hu), hread⟩
          · by_cases heqr : n + j.val = wr.val
            · exact ⟨q, List.mem_cons_self, Or.inr heqr.symm⟩
            · have := hleR j hR
              rcases hconsR j hR (by omega) with ⟨u, hu, hread⟩
              exact ⟨u, List.mem_cons_of_mem q (List.mem_append_right _ hu), hread⟩
  exact fun w hle => hmain w.val w rfl hle

/-! ### Demenkov–Kulikov 3-Gate Affine Elimination Step -/

/-- Minimality predicate: no strictly smaller $B_2$ circuit computes `h`. -/
def IsMinimal {n g : Nat} (c : Circuit n g) (h : (Fin n → Bool) → Bool) : Prop :=
  c.Computes h ∧ ∀ g' (c' : Circuit n g'), c'.Computes h → g ≤ g'

/-- On a minimal circuit, no internal gate computes a constant or a primary literal. -/
theorem minimal_gate_popcount_ge_two {n g : Nat} (hn : 0 < n) {h : (Fin n → Bool) → Bool}
    (c : Circuit n g) (hmin : c.IsMinimal h) (r : Fin g) (bias : Bool) (mask : Fin n → Bool)
    (heval : ∀ x, c.evalWire x ⟨n + r.val, by omega⟩ = (bias ^^ xorMask mask x)) :
    2 ≤ popcount mask := by
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 r)
  have hne0 : popcount mask ≠ 0 := by
    intro h0
    have hall := (popcount_eq_zero_iff mask).mp h0
    have hconst : ∀ x, c.evalWire x ⟨n + r.val, by omega⟩ = bias := fun x => by
      rw [heval x]
      have : mask = fun _ => false := funext hall
      rw [this, xorMask_zero, bool_xor_false]
    let c' := c.elimGateConst hn r bias
    have hcomp' : c'.Computes h := fun x =>
      (eval_elimGateConst hn c r bias x (hconst x)).trans (hmin.1 x)
    have := hmin.2 (g - 1) c' hcomp'
    omega
  have hne1 : popcount mask ≠ 1 := by
    intro h1
    rcases popcount_eq_one_iff mask h1 with ⟨p, hp⟩
    have hlit : ∀ x, c.evalWire x ⟨n + r.val, by omega⟩ =
        Op2.applyNeg bias (c.evalWire x ⟨p.val, by omega⟩) := fun x => by
      rw [heval x, evalWire_input]
      have : mask = fun i => i == p := funext hp
      rw [this, xorMask_single]
      cases bias <;> cases x p <;> rfl
    let c' := c.elimGateWire r ⟨p.val, by omega⟩ bias
    have hcomp' : c'.Computes h := fun x =>
      (eval_elimGateWire c r ⟨p.val, by omega⟩ bias x (hlit x)).trans (hmin.1 x)
    have := hmin.2 (g - 1) c' hcomp'
    omega
  omega

/-- Pick a coordinate `p` with `mask p = true` when `1 ≤ popcount mask`. -/
private theorem exists_mask_true {n : Nat} (mask : Fin n → Bool) (hpos : 1 ≤ popcount mask) :
    ∃ p : Fin n, mask p = true := by
  exact Classical.byContradiction (fun hno => by
    have hall : ∀ i : Fin n, mask i = false := fun i => by
      cases hmi : mask i
      · rfl
      · exact absurd ⟨i, hmi⟩ hno
    have h0 := (popcount_eq_zero_iff mask).mpr hall
    omega)

/-- **Demenkov–Kulikov 3-Gate Affine Substitution Step:**
    Given a minimal `Reduced` circuit `c : Circuit (k + 1) g` (`k ≥ 2`) computing `h`, where `h`
    and every hyperplane restriction `h ∘ ψ` satisfy `CoordPairRich`, there exists an affine
    hyperplane `ψ : AffineEmb k (k + 1)` and a `k`-input circuit `c'` of size `≤ g - 3`
    computing `h ∘ ψ`. -/
theorem affine_elim_three_gates {k g : Nat} (hk : 2 ≤ k) {h : (Fin (k + 1) → Bool) → Bool}
    (c : Circuit (k + 1) g) (hmin : c.IsMinimal h) (hred : c.Reduced)
    (hrich : CoordPairRich h)
    (hstep_rich : ∀ ψ : AffineEmb k (k + 1), CoordPairRich (fun x => h (ψ.eval x))) :
    ∃ (ψ : AffineEmb k (k + 1)) (g' : Nat) (c' : Circuit k g'),
      g' + 3 ≤ g ∧ c'.Computes (fun x => h (ψ.eval x)) := by
  have hk1_pos : 0 < k + 1 := by omega
  have hk_pos : 0 < k := by omega
  -- 0. Output cannot be const or primary input
  have hout_not_const : ∀ b, c.out ≠ OutRef.const b := by
    intro b hc
    exact coordPairRich_not_const (by omega) hrich b (fun x => by rw [← hmin.1]; simp [eval, hc])
  -- 1. There must exist a nonlinear gate (otherwise c computes an affine function, contradicting hrich!)
  have hex_nl : ∃ j : Fin g, (c.gates j).op.isNonlinear = true := by
    exact Classical.byContradiction (fun hno => by
      have hall_xor : ∀ j : Fin g, j.val ≤ g → (c.gates j).op.isXor = true := fun j _ => by
        cases hnl : (c.gates j).op.isNonlinear
        · exact Op2.not_deg_not_nl_isXor _ (hred.nondeg j) hnl
        · exact absurd ⟨j, hnl⟩ hno
      cases hout : c.out with
      | const b => exact hout_not_const b hout
      | wire w neg =>
        rcases all_xor_below_affine c g hall_xor w (by have := w.isLt; omega) with ⟨b, mask, hw⟩
        exact coordPairRich_not_affine (by omega) hrich (neg ^^ b) mask (fun x => by
          rw [← hmin.1]; simp only [eval, hout, hw x]
          cases neg <;> cases b <;> cases xorMask mask x <;> rfl))
  -- 2. Take the topologically first gate `k0` that is either nonlinear OR has fanout ≥ 2
  let isSpec : Nat → Prop := fun idx =>
    ∃ hlt : idx < g,
      (c.gates ⟨idx, hlt⟩).op.isNonlinear = true ∨ 2 ≤ c.fanout ⟨(k + 1) + idx, by omega⟩
  have hex_spec : ∃ idx, isSpec idx := by
    rcases hex_nl with ⟨j, hnl⟩
    exact ⟨j.val, j.isLt, Or.inl hnl⟩
  rcases exists_min_nat isSpec hex_spec with ⟨k0_val, ⟨hk0_lt, hk0_spec⟩, hk0_min⟩
  let k0 : Fin g := ⟨k0_val, hk0_lt⟩
  have hk0_eq : k0.val = k0_val := rfl
  -- 3. Every gate j < k0 is XOR-type, not c.out, and has fanout = 1!
  have hbelow_xor : ∀ j : Fin g, j.val < k0.val → (c.gates j).op.isXor = true := by
    intro j hj
    have hnot : ¬ isSpec j.val := fun hs => by have := hk0_min j.val hs; omega
    have hnl : (c.gates j).op.isNonlinear = false := by
      cases h : (c.gates j).op.isNonlinear
      · rfl
      · exact absurd ⟨j.isLt, Or.inl h⟩ hnot
    exact Op2.not_deg_not_nl_isXor _ (hred.nondeg j) hnl
  have hbelow_not_out : ∀ j : Fin g, j.val < k0.val → ∀ neg,
      c.out ≠ OutRef.wire ⟨(k + 1) + j.val, by omega⟩ neg := by
    intro j hj neg hout
    have hxor_le : ∀ u : Fin g, u.val ≤ j.val → (c.gates u).op.isXor = true :=
      fun u hu => hbelow_xor u (by omega)
    rcases all_xor_below_affine c j.val hxor_le ⟨(k + 1) + j.val, by omega⟩ (by simp) with
      ⟨b, mask, hw⟩
    exact coordPairRich_not_affine (by omega) hrich (neg ^^ b) mask (fun x => by
      rw [← hmin.1]; simp only [eval, hout, hw x]
      cases neg <;> cases b <;> cases xorMask mask x <;> rfl)
  have hbelow_fo : ∀ j : Fin g, j.val < k0.val → c.fanout ⟨(k + 1) + j.val, by omega⟩ = 1 := by
    intro j hj
    have hnot : ¬ isSpec j.val := fun hs => by have := hk0_min j.val hs; omega
    have hle1 : ¬ (2 ≤ c.fanout ⟨(k + 1) + j.val, by omega⟩) :=
      fun h2 => hnot ⟨j.isLt, Or.inr h2⟩
    rcases hred.live j with ⟨neg, hout⟩ | hge1
    · exact absurd hout (hbelow_not_out j hj neg)
    · omega
  -- Helper for fixing a private XOR cone at gate `r ≤ k0` to `target`:
  have mk_cone_subst : ∀ (r : Fin g) (bias : Bool) (mask : Fin (k + 1) → Bool) (target : Bool),
      (∀ x, c.evalWire x ⟨(k + 1) + r.val, by omega⟩ = (bias ^^ xorMask mask x)) →
      ∃ (p : Fin (k + 1)) (mask' : Fin k → Bool) (b' : Bool),
        1 ≤ popcount mask' ∧
        popcount mask' + 1 = popcount mask ∧
        (∀ x, c.evalWire (substMap p mask' b' x) ⟨(k + 1) + r.val, by omega⟩ = target) := by
    intro r bias mask target heval
    have hpc2 := minimal_gate_popcount_ge_two hk1_pos c hmin r bias mask heval
    rcases exists_mask_true mask (by omega) with ⟨p, hp⟩
    let mask' : Fin k → Bool := fun i => mask (skipIdx p i)
    let b' : Bool := target ^^ bias
    have hsplit_pc := popcount_split p mask
    simp only [hp, ↓reduceIte] at hsplit_pc
    have hpc_m' : popcount mask' = popcount (fun i => mask (skipIdx p i)) := rfl
    refine ⟨p, mask', b', by omega, by omega, fun x => ?_⟩
    rw [heval (substMap p mask' b' x), xorMask_split p mask (substMap p mask' b' x)]
    simp only [hp, ↓reduceIte, substMap_p]
    have hsub : (fun i : Fin k => substMap p mask' b' x (skipIdx p i)) = x :=
      funext (substMap_skip p mask' b' x)
    rw [hsub]
    dsimp [b', mask']
    cases target <;> cases bias <;> cases xorMask (fun i => mask (skipIdx p i)) x <;> rfl
  -- Now split on Case 1 (k0 is XOR with fanout ≥ 2) vs Case 2/3 (k0 is nonlinear)!
  by_cases hk0_nl : (c.gates k0).op.isNonlinear = true
  · -- k0 is NONLINEAR! Check whether either operand of k0 is a gate (≥ k + 1)
    by_cases hpred : k + 1 ≤ (c.gates k0).lhs.val ∨ k + 1 ≤ (c.gates k0).rhs.val
    · -- ==================== CASE 2: k0 is nonlinear with a gate predecessor r < k0 ====================
      have hex_r : ∃ (r : Fin g) (target v : Bool),
          r.val < k0.val ∧
          ((c.gates k0).lhs.val = (k + 1) + r.val ∨ (c.gates k0).rhs.val = (k + 1) + r.val) ∧
          (∀ y, c.evalWire y ⟨(k + 1) + r.val, by omega⟩ = target →
            c.evalWire y ⟨(k + 1) + k0.val, by omega⟩ = v) := by
        rcases hpred with hl | hr
        · let r : Fin g := ⟨(c.gates k0).lhs.val - (k + 1), by have := (c.gates k0).lhs.isLt; omega⟩
          rcases Op2.nonlinear_canalize_left (c.gates k0).op hk0_nl with ⟨target, v, hcan⟩
          refine ⟨r, target, v, by have := (c.gates k0).lhs.isLt; dsimp [r]; omega,
                  Or.inl (by dsimp [r]; omega), fun y hy => ?_⟩
          rw [evalWire_gate]
          have h1 : castWire k0.isLt (c.gates k0).lhs = ⟨(k + 1) + r.val, by omega⟩ :=
            Fin.ext (by dsimp [castWire, r]; omega)
          rw [h1, hy]; exact hcan _
        · let r : Fin g := ⟨(c.gates k0).rhs.val - (k + 1), by have := (c.gates k0).rhs.isLt; omega⟩
          rcases Op2.nonlinear_canalize_right (c.gates k0).op hk0_nl with ⟨target, v, hcan⟩
          refine ⟨r, target, v, by have := (c.gates k0).rhs.isLt; dsimp [r]; omega,
                  Or.inr (by dsimp [r]; omega), fun y hy => ?_⟩
          rw [evalWire_gate]
          have h1 : castWire k0.isLt (c.gates k0).rhs = ⟨(k + 1) + r.val, by omega⟩ :=
            Fin.ext (by dsimp [castWire, r]; omega)
          rw [h1, hy]; exact hcan _
      rcases hex_r with ⟨r, target, v, hr_lt, hr_read, hr_can⟩
      have hr_xor := hbelow_xor r hr_lt
      rcases xorConeAux_spec c r hred.distinct_ops hr_xor
          (fun j hj => hbelow_xor j (by omega))
          (fun j hj => hbelow_fo j (by omega))
          ⟨(k + 1) + r.val, by omega⟩ (Nat.le_refl _) with
        ⟨hcone_ev, hcone_pc, hcone_nd, hcone_le, hcone_rmem, hcone_cons⟩
      let S := (xorConeAux c ⟨(k + 1) + r.val, by omega⟩).1
      let mask := (xorConeAux c ⟨(k + 1) + r.val, by omega⟩).2.1
      let bias := (xorConeAux c ⟨(k + 1) + r.val, by omega⟩).2.2
      rcases mk_cone_subst r bias mask target hcone_ev with ⟨p, mask', b', hpos', hpc_eq, hfix_r⟩
      let ψ : AffineEmb k (k + 1) := substEmb p mask' b'
      have hk0_const : ∀ x, c.evalWire (ψ.eval x) ⟨(k + 1) + k0.val, by omega⟩ = v :=
        fun x => hr_can (ψ.eval x) (hfix_r x)
      -- k0 cannot be c.out (otherwise h ∘ ψ is constant!)
      have hk0_not_out : ∀ neg, c.out ≠ OutRef.wire ⟨(k + 1) + k0.val, by omega⟩ neg := by
        intro neg hout
        exact coordPairRich_not_const hk (hstep_rich ψ) (Op2.applyNeg neg v) (fun x => by
          rw [← hmin.1]; simp only [eval, hout, hk0_const x])
      -- So k0 has a successor gate q > k0
      have hk0_fo1 : 1 ≤ c.fanout ⟨(k + 1) + k0.val, by omega⟩ := by
        rcases hred.live k0 with ⟨neg, hout⟩ | hfo
        · exact absurd hout (hk0_not_out neg)
        · exact hfo
      rcases (fanout_pos_iff c ⟨(k + 1) + k0.val, by omega⟩).mp hk0_fo1 with ⟨q, hq_read⟩
      have hq_gt : k0.val < q.val := by
        rcases hq_read with h | h <;> simp only at h
        · have := (c.gates q).lhs.isLt; omega
        · have := (c.gates q).rhs.isLt; omega
      have hqk0 : q ≠ k0 := fun heq => by subst heq; omega
      -- Every j ∈ S has j < k0, not c.out, and every external gate u ∉ S with u ≠ k0 doesn't read j!
      have hS_lt : ∀ j ∈ S, j.val < k0.val := fun j hj => by
        have := hcone_le j hj; simp only at this; omega
      have hS_not_out : ∀ j ∈ S, ∀ neg, c.out ≠ OutRef.wire ⟨(k + 1) + j.val, by omega⟩ neg :=
        fun j hj neg => hbelow_not_out j (hS_lt j hj) neg
      have hS_no_ext : ∀ u : Fin g, u ∉ S → u ≠ k0 → ∀ j ∈ S,
          (c.gates u).lhs.val ≠ (k + 1) + j.val ∧ (c.gates u).rhs.val ≠ (k + 1) + j.val := by
        intro u hu huk0 j hj
        have hfoj := hbelow_fo j (hS_lt j hj)
        rcases fanout_eq_one_unique c ⟨(k + 1) + j.val, by omega⟩ hfoj with ⟨ku, _, _, _, huniq⟩
        by_cases hjr : j = r
        · subst hjr
          have hku : k0 = ku := huniq k0 (by simp; exact hr_read)
          exact ⟨fun hl => huk0 ((huniq u (Or.inl (by simp; exact hl))).trans hku.symm),
                 fun hr' => huk0 ((huniq u (Or.inr (by simp; exact hr'))).trans hku.symm)⟩
        · have hlt_r : (k + 1) + j.val < (k + 1) + r.val := by
            have := hcone_le j hj; simp only at this
            have hne : j.val ≠ r.val := fun h => hjr (Fin.ext h)
            omega
          rcases hcone_cons j hj hlt_r with ⟨us, hus_mem, hus_read⟩
          have hku : us = ku := huniq us (by simp; exact hus_read)
          exact ⟨fun hl => hu (((huniq u (Or.inl (by simp; exact hl))).trans hku.symm) ▸ hus_mem),
                 fun hr' => hu (((huniq u (Or.inr (by simp; exact hr'))).trans hku.symm) ▸ hus_mem)⟩
      -- Step 1: Delete k0 via elimGateConst v (preserving eval on ψ.eval x!)
      let c1 : Circuit (k + 1) (g - 1) := c.elimGateConst hk1_pos k0 v
      have hc1_ev : ∀ x, c1.eval (ψ.eval x) = h (ψ.eval x) := fun x =>
        (eval_elimGateConst hk1_pos c k0 v (ψ.eval x) (hk0_const x)).trans (hmin.1 (ψ.eval x))
      rcases elimGate_to_closedDeadBelow c k0.val S k0 (Nat.le_refl _) hcone_nd hS_lt hS_not_out hS_no_ext
          (WireRep.const v hk1_pos) (fun _ _ h => by cases h) with
        ⟨D1, hD1_len, hD1_cl⟩
      -- Step 2: q' is degenerate in c1 and ≥ k0! Delete q'!
      let q' : Fin (g - 1) := shiftGate k0 q hqk0
      have hq'_deg : (c1.gates q').op.isDegenerate = true :=
        elimGateConst_makes_consumer_deg hk1_pos c k0 q hqk0 (by simp at hq_read; exact hq_read) v
      have hq'_ge : k0.val ≤ q'.val := shiftGate_ge k0 q hqk0 k0.val (Nat.le_refl _) (by omega)
      rcases elimDegenerate_at hk1_pos c1 q' hq'_deg k0.val D1 hD1_cl hq'_ge with
        ⟨c2, D2, hc2_ev, hD2_len, hD2_cl, _⟩
      -- Step 3: Delete entire closed dead cone D2 (|D2| = |S| ≥ popcount mask - 1 = popcount mask')!
      rcases elimClosedDeadSet hk1_pos S.length (g - 1 - 1) c2 k0.val D2
          (hD2_len.trans hD1_len) hD2_cl with ⟨g3, c3, hg3_eq, hc3_ev⟩
      -- Step 4: Inline primary parity p := b' ^^ xorMask mask' x (+ popcount mask' - 1 gates)!
      let cFinal := c3.inlinePrimaryParity p mask' b' hpos'
      have hg2 : 2 ≤ g := by have := q.isLt; omega
      have hpc_S : popcount mask ≤ S.length + 1 := hcone_pc
      refine ⟨ψ, (popcount mask' - 1) + g3, cFinal, ?_, fun x => ?_⟩
      · omega
      · rw [eval_inlinePrimaryParity, hc3_ev, hc2_ev]; exact hc1_ev x
    · -- ==================== CASE 3: k0 is nonlinear on two primaries p1, p2 ====================
      have hl_prim : (c.gates k0).lhs.val < k + 1 := by omega
      have hr_prim : (c.gates k0).rhs.val < k + 1 := by omega
      let p1 : Fin (k + 1) := ⟨(c.gates k0).lhs.val, hl_prim⟩
      let p2 : Fin (k + 1) := ⟨(c.gates k0).rhs.val, hr_prim⟩
      have hp12 : p1 ≠ p2 := fun heq => by
        have hv : p1.val = p2.val := congrArg Fin.val heq
        exact hred.distinct_ops k0 (Fin.ext hv)
      -- Helper: given a reused primary operand `p` of `k0` (fanout p ≥ 2) and canalizing `(cv, kv_const)`,
      -- restrict `p := cv` and eliminate 3 gates!
      have handle_primary : ∀ (p : Fin (k + 1)) (cv kv_const : Bool),
          2 ≤ c.fanout ⟨p.val, by omega⟩ →
          (((c.gates k0).lhs.val = p.val ∧ ∀ b, (c.gates k0).op.eval cv b = kv_const) ∨
           ((c.gates k0).rhs.val = p.val ∧ ∀ a, (c.gates k0).op.eval a cv = kv_const)) →
          ∃ (ψ : AffineEmb k (k + 1)) (g' : Nat) (c' : Circuit k g'),
            g' + 3 ≤ g ∧ c'.Computes (fun x => h (ψ.eval x)) := by
        intro p cv kv_const hfo_p hcan_p
        let ψ : AffineEmb k (k + 1) := substEmb p (fun _ => false) cv
        let h' : (Fin k → Bool) → Bool := fun x => h (ψ.eval x)
        have hrich' : CoordPairRich h' := hstep_rich ψ
        let c1 : Circuit k g := c.restrictPrimary hk_pos p cv
        have hc1_comp : c1.Computes h' := fun x => (eval_restrictPrimary hk_pos c p cv x).trans (hmin.1 _)
        -- k0 evaluates to constant kv_const in c1!
        have hk0_const : ∀ x, c1.evalWire x ⟨k + k0.val, by omega⟩ = kv_const := by
          intro x
          rw [evalWire_gate, gates_restrictPrimary]
          rcases hcan_p with ⟨hlp, hcan⟩ | ⟨hrp, hcan⟩
          · have hrne : (c.gates k0).rhs.val ≠ p.val := fun hrp =>
              hred.distinct_ops k0 (Fin.ext (hlp.trans hrp.symm))
            simp only [hlp, hrne, ↓reduceDIte, Op2.eval_fixLeftOp]
            exact hcan _
          · have hlne : (c.gates k0).lhs.val ≠ p.val := fun hlp =>
              hred.distinct_ops k0 (Fin.ext (hlp.trans hrp.symm))
            simp only [hlne, hrp, ↓reduceDIte, Op2.eval_fixRightOp]
            exact hcan _
        -- k0 cannot be c.out (else c1 computes a constant!)
        have hk0_not_out : ∀ neg, c.out ≠ OutRef.wire ⟨(k + 1) + k0.val, by omega⟩ neg := by
          intro neg hout
          exact coordPairRich_not_const hk hrich' (Op2.applyNeg neg kv_const) (fun x => by
            rw [← hc1_comp]; unfold eval; rw [out_restrictPrimary, hout]
            have hne_p : (k + 1) + k0.val ≠ p.val := by have := p.isLt; omega
            simp only [hne_p, ↓reduceDIte]
            have hdw : dropPrimaryWire p (⟨(k + 1) + k0.val, by omega⟩ : Fin ((k + 1) + g)) hne_p =
                ⟨k + k0.val, by omega⟩ := by
              unfold dropPrimaryWire; simp only [show ¬ ((k + 1) + k0.val < k + 1) by omega, ↓reduceDIte]
              apply Fin.ext; simp only; omega
            rw [hdw, hk0_const x])
        -- Helper: any gate reading wire `(k + 1) + u` in `c` reads wire `k + u` in `c1`!
        have c1_reads_gate : ∀ (u v : Fin g),
            ((c.gates v).lhs.val = (k + 1) + u.val → (c1.gates v).lhs.val = k + u.val) ∧
            ((c.gates v).rhs.val = (k + 1) + u.val → (c1.gates v).rhs.val = k + u.val) := by
          intro u v
          have hne_p : (k + 1) + u.val ≠ p.val := by have := p.isLt; omega
          constructor
          · intro hl
            rw [gates_restrictPrimary]
            simp only [show (c.gates v).lhs.val ≠ p.val by omega, ↓reduceDIte]
            unfold dropPrimaryWire
            simp only [show ¬ ((c.gates v).lhs.val < k + 1) by omega, ↓reduceDIte]
            omega
          · intro hr
            rw [gates_restrictPrimary]
            simp only [show (c.gates v).rhs.val ≠ p.val by omega, ↓reduceDIte]
            unfold dropPrimaryWire
            simp only [show ¬ ((c.gates v).rhs.val < k + 1) by omega, ↓reduceDIte]
            omega
        -- Helper: any gate reading primary `p` in `c` is degenerate in `c1`!
        have c1_p_deg : ∀ (v : Fin g),
            ((c.gates v).lhs.val = p.val ∨ (c.gates v).rhs.val = p.val) →
            (c1.gates v).op.isDegenerate = true := by
          intro v hread
          rw [gates_restrictPrimary]
          by_cases hl : (c.gates v).lhs.val = p.val <;> by_cases hr : (c.gates v).rhs.val = p.val
          · simp only [hl, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ cv
          · simp only [hl, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixLeftOp _ cv
          · simp only [hl, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ cv
          · rcases hread with h | h
            · exact absurd h hl
            · exact absurd h hr
        -- Find another gate jp ≠ k0 reading primary p in c!
        rcases fanout_ge_two_two_gates c hred.distinct_ops ⟨p.val, by omega⟩ hfo_p with
          ⟨gA, gB, hAB, hgA, hgB⟩
        have hex_jp : ∃ jp : Fin g, jp ≠ k0 ∧
            ((c.gates jp).lhs.val = p.val ∨ (c.gates jp).rhs.val = p.val) := by
          by_cases hA : gA = k0
          · exact ⟨gB, fun h => hAB (hA.trans h.symm), hgB⟩
          · exact ⟨gA, hA, hgA⟩
        rcases hex_jp with ⟨jp, hjp_ne, hjp_read⟩
        have hjp_deg1 : (c1.gates jp).op.isDegenerate = true := c1_p_deg jp hjp_read
        -- Delete k0 from c1!
        let c2 : Circuit k (g - 1) := c1.elimGateConst hk_pos k0 kv_const
        have hc2_comp : c2.Computes h' := fun x =>
          (eval_elimGateConst hk_pos c1 k0 kv_const x (hk0_const x)).trans (hc1_comp x)
        have hcl_empty : ClosedDeadBelow c2 0 [] :=
          ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
        -- Split on fanout of k0 in c!
        have hk0_fo1 : 1 ≤ c.fanout ⟨(k + 1) + k0.val, by omega⟩ := by
          rcases hred.live k0 with ⟨neg, hout⟩ | hfo
          · exact absurd hout (hk0_not_out neg)
          · exact hfo
        by_cases hk0_fo2 : 2 ≤ c.fanout ⟨(k + 1) + k0.val, by omega⟩
        · -- Subcase 3a: k0 has two distinct consumers q1 ≠ q2!
          rcases fanout_ge_two_two_gates c hred.distinct_ops ⟨(k + 1) + k0.val, by omega⟩ hk0_fo2 with
            ⟨q1, q2, hq12, hq1_r, hq2_r⟩
          simp only at hq1_r hq2_r
          have hq1_r1 : (c1.gates q1).lhs.val = k + k0.val ∨ (c1.gates q1).rhs.val = k + k0.val :=
            hq1_r.imp (c1_reads_gate k0 q1).1 (c1_reads_gate k0 q1).2
          have hq2_r1 : (c1.gates q2).lhs.val = k + k0.val ∨ (c1.gates q2).rhs.val = k + k0.val :=
            hq2_r.imp (c1_reads_gate k0 q2).1 (c1_reads_gate k0 q2).2
          have hq1_gt : k0.val < q1.val := by
            rcases hq1_r with h | h
            · have := (c.gates q1).lhs.isLt; omega
            · have := (c.gates q1).rhs.isLt; omega
          have hq2_gt : k0.val < q2.val := by
            rcases hq2_r with h | h
            · have := (c.gates q2).lhs.isLt; omega
            · have := (c.gates q2).rhs.isLt; omega
          have hq1_ne : q1 ≠ k0 := fun h => by subst h; omega
          have hq2_ne : q2 ≠ k0 := fun h => by subst h; omega
          let q1' := shiftGate k0 q1 hq1_ne
          let q2' := shiftGate k0 q2 hq2_ne
          have hq12' : q1' ≠ q2' := fun h => hq12 (shiftGate_inj k0 q1 q2 hq1_ne hq2_ne h)
          have hd1' : (c2.gates q1').op.isDegenerate = true :=
            elimGateConst_makes_consumer_deg hk_pos c1 k0 q1 hq1_ne hq1_r1 kv_const
          have hd2' : (c2.gates q2').op.isDegenerate = true :=
            elimGateConst_makes_consumer_deg hk_pos c1 k0 q2 hq2_ne hq2_r1 kv_const
          rcases elimTwoDegenerate hk_pos c2 q1' q2' hq12' hd1' hd2' 0 [] hcl_empty
              (Nat.zero_le _) (Nat.zero_le _) with ⟨g', c', _, hg'2, hev', _, _⟩
          have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k0)
          exact ⟨ψ, g', c', by omega, fun x => (hev' x).trans (hc2_comp x)⟩
        · -- fanout k0 = 1: unique consumer q > k0!
          have hk0_fo_eq1 : c.fanout ⟨(k + 1) + k0.val, by omega⟩ = 1 := by omega
          rcases fanout_eq_one_unique c ⟨(k + 1) + k0.val, by omega⟩ hk0_fo_eq1 with
            ⟨q, _, hq_r, hq_lt, _⟩
          simp only at hq_r hq_lt
          have hq_gt : k0.val < q.val := by omega
          have hq_ne : q ≠ k0 := fun h => by subst h; omega
          have hq_r1 : (c1.gates q).lhs.val = k + k0.val ∨ (c1.gates q).rhs.val = k + k0.val :=
            hq_r.imp (c1_reads_gate k0 q).1 (c1_reads_gate k0 q).2
          let q' := shiftGate k0 q hq_ne
          have hqd' : (c2.gates q').op.isDegenerate = true :=
            elimGateConst_makes_consumer_deg hk_pos c1 k0 q hq_ne hq_r1 kv_const
          by_cases hjpq : jp = q
          · -- Subcase 3c: jp = q (q reads BOTH p and k0, so q' computes a CONSTANT in c2!)
            have hq_p_read : (c.gates q).lhs.val = p.val ∨ (c.gates q).rhs.val = p.val :=
              hjpq ▸ hjp_read
            have hq_const_ex : ∃ q_const : Bool, ∀ x, c2.evalWire x ⟨k + q'.val, by omega⟩ = q_const := by
              have hnotlt : ¬ q'.val < k0.val := by
                unfold q' shiftGate; simp only [show ¬ (q.val < k0.val) by omega, ↓reduceDIte]; omega
              have hqeq : (⟨q'.val + 1, by omega⟩ : Fin g) = q := by
                apply Fin.ext; unfold q' shiftGate
                simp only [show ¬ (q.val < k0.val) by omega, ↓reduceDIte]; omega
              have hq_op : ∃ q_const : Bool, (c2.gates q').op = Op2.const q_const := by
                unfold c2 elimGateConst
                rw [gates_elimGate_ge c1 k0 (WireRep.const kv_const hk_pos) q' hnotlt]
                have hop_eq : (c1.gates ⟨q'.val + 1, by omega⟩).op = (c1.gates q).op :=
                  congrArg (fun u => (c1.gates u).op) hqeq
                have hlv_eq : (c1.gates ⟨q'.val + 1, by omega⟩).lhs.val = (c1.gates q).lhs.val :=
                  congrArg (fun u => (c1.gates u).lhs.val) hqeq
                have hrv_eq : (c1.gates ⟨q'.val + 1, by omega⟩).rhs.val = (c1.gates q).rhs.val :=
                  congrArg (fun u => (c1.gates u).rhs.val) hqeq
                have hne_pk0 : p.val ≠ (k + 1) + k0.val := by have := p.isLt; omega
                rcases hq_p_read with hlp | hrp <;> rcases hq_r with hlk | hrk
                · exact absurd (hlp.symm.trans hlk) hne_pk0
                · have hr1 : (c1.gates q).rhs.val = k + k0.val := (c1_reads_gate k0 q).2 hrk
                  have hl1 : (c1.gates q).lhs.val = 0 := by rw [gates_restrictPrimary]; simp [hlp]
                  have hop1 : (c1.gates q).op = (c.gates q).op.fixLeftOp cv := by
                    rw [gates_restrictPrimary]
                    have hrne : (c.gates q).rhs.val ≠ p.val := by omega
                    simp [hlp, hrne]
                  exact ⟨(c.gates q).op.eval cv kv_const,
                    rewriteGate_fixLeft_const hk_pos _ kv_const cv (c.gates q).op _
                      (hop_eq.trans hop1) (hlv_eq.trans hl1) (hrv_eq.trans hr1)⟩
                · have hl1 : (c1.gates q).lhs.val = k + k0.val := (c1_reads_gate k0 q).1 hlk
                  have hr1 : (c1.gates q).rhs.val = 0 := by rw [gates_restrictPrimary]; simp [hrp]
                  have hop1 : (c1.gates q).op = (c.gates q).op.fixRightOp cv := by
                    rw [gates_restrictPrimary]
                    have hlne : (c.gates q).lhs.val ≠ p.val := by omega
                    simp [hlne, hrp]
                  exact ⟨(c.gates q).op.eval kv_const cv,
                    rewriteGate_fixRight_const hk_pos _ kv_const cv (c.gates q).op _
                      (hop_eq.trans hop1) (hlv_eq.trans hl1) (hrv_eq.trans hr1)⟩
                · exact absurd (hrp.symm.trans hrk) hne_pk0
              rcases hq_op with ⟨q_const, hq_op⟩
              exact ⟨q_const, fun x => by rw [evalWire_gate, hq_op, Op2.eval_const]⟩
            rcases hq_const_ex with ⟨q_const, hq_const⟩
            -- q cannot be c.out (otherwise c2 computes constant!)
            have hq_not_out : ∀ neg, c.out ≠ OutRef.wire ⟨(k + 1) + q.val, by omega⟩ neg := by
              intro neg hout
              exact coordPairRich_not_const hk hrich' (Op2.applyNeg neg q_const) (fun x => by
                rw [← hc2_comp]; unfold c2 elimGateConst eval; rw [out_elimGate, out_restrictPrimary, hout]
                have hne_p : (k + 1) + q.val ≠ p.val := by have := p.isLt; omega
                simp only [hne_p, ↓reduceDIte]
                have hdw : dropPrimaryWire p (⟨(k + 1) + q.val, by omega⟩ : Fin ((k + 1) + g)) hne_p =
                    ⟨k + q.val, by omega⟩ := by
                  unfold dropPrimaryWire; simp only [show ¬ ((k + 1) + q.val < k + 1) by omega, ↓reduceDIte]
                  apply Fin.ext; simp only; omega
                rw [hdw]
                have hne_k0 : k + q.val ≠ k + k0.val := by omega
                simp only [hne_k0, ↓reduceDIte]
                have hsd : shiftDown k0 (⟨k + q.val, by omega⟩ : Fin (k + g)) hne_k0 = ⟨k + q'.val, by omega⟩ := by
                  unfold shiftDown q' shiftGate
                  simp only [show ¬ (k + q.val < k + k0.val) by omega,
                             show ¬ (q.val < k0.val) by omega, ↓reduceDIte]
                  apply Fin.ext; simp only; omega
                rw [hsd]
                exact congrArg (Op2.applyNeg neg) (hq_const x))
            -- So q has a consumer gate s > q in c!
            have hq_fo1 : 1 ≤ c.fanout ⟨(k + 1) + q.val, by omega⟩ := by
              rcases hred.live q with ⟨neg, hout⟩ | hfo
              · exact absurd hout (hq_not_out neg)
              · exact hfo
            rcases (fanout_pos_iff c ⟨(k + 1) + q.val, by omega⟩).mp hq_fo1 with ⟨s, hs_r⟩
            simp only at hs_r
            have hs_gt_q : q.val < s.val := by
              rcases hs_r with h | h
              · have := (c.gates s).lhs.isLt; omega
              · have := (c.gates s).rhs.isLt; omega
            have hs_ne_k0 : s ≠ k0 := fun h => by subst h; omega
            let s' : Fin (g - 1) := shiftGate k0 s hs_ne_k0
            have hs'_r2 : (c2.gates s').lhs.val = k + q'.val ∨ (c2.gates s').rhs.val = k + q'.val := by
              have hnotlt : ¬ s'.val < k0.val := by
                unfold s' shiftGate; simp only [show ¬ (s.val < k0.val) by omega, ↓reduceDIte]; omega
              have hseq : (⟨s'.val + 1, by omega⟩ : Fin g) = s := by
                apply Fin.ext; unfold s' shiftGate
                simp only [show ¬ (s.val < k0.val) by omega, ↓reduceDIte]; omega
              have hq'_val : q'.val = q.val - 1 := by
                unfold q' shiftGate; simp only [show ¬ (q.val < k0.val) by omega, ↓reduceDIte]
              have hlv_eq : (c1.gates ⟨s'.val + 1, by omega⟩).lhs.val = (c1.gates s).lhs.val :=
                congrArg (fun u => (c1.gates u).lhs.val) hseq
              have hrv_eq : (c1.gates ⟨s'.val + 1, by omega⟩).rhs.val = (c1.gates s).rhs.val :=
                congrArg (fun u => (c1.gates u).rhs.val) hseq
              have hs_r1 : (c1.gates ⟨s'.val + 1, by omega⟩).lhs.val = k + q.val ∨
                           (c1.gates ⟨s'.val + 1, by omega⟩).rhs.val = k + q.val := by
                rw [hlv_eq, hrv_eq]
                exact hs_r.imp (c1_reads_gate q s).1 (c1_reads_gate q s).2
              unfold c2 elimGateConst
              rw [gates_elimGate_ge c1 k0 (WireRep.const kv_const hk_pos) s' hnotlt, hq'_val]
              exact rewriteGate_shifts_gt_wire hk_pos _ kv_const _ hq_gt hs_r1
            -- Delete q' from c2, making s'' degenerate in c3, then delete s''!
            let c3 : Circuit k (g - 1 - 1) := c2.elimGateConst hk_pos q' q_const
            have hc3_comp : c3.Computes h' := fun x =>
              (eval_elimGateConst hk_pos c2 q' q_const x (hq_const x)).trans (hc2_comp x)
            have hs'_gt_q' : q'.val < s'.val := by
              rcases hs'_r2 with h | h
              · have := (c2.gates s').lhs.isLt; omega
              · have := (c2.gates s').rhs.isLt; omega
            have hs'_ne_q' : s' ≠ q' := fun h => by have := congrArg Fin.val h; omega
            let s'' : Fin (g - 1 - 1) := shiftGate q' s' hs'_ne_q'
            have hs''_deg : (c3.gates s'').op.isDegenerate = true :=
              elimGateConst_makes_consumer_deg hk_pos c2 q' s' hs'_ne_q' hs'_r2 q_const
            have hcl3 : ClosedDeadBelow c3 0 [] :=
              ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
            rcases elimDegenerate_at hk_pos c3 s'' hs''_deg 0 [] hcl3 (Nat.zero_le _) with
              ⟨c4, _, hc4_ev, _, _, _⟩
            have hg3 : 3 ≤ g := by have := s.isLt; omega
            exact ⟨ψ, g - 1 - 1 - 1, c4, by omega, fun x => (hc4_ev x).trans (hc3_comp x)⟩
          · -- Subcase 3b: jp ≠ q, so q' and jp' are two distinct degenerate gates in c2!
            let jp' := shiftGate k0 jp hjp_ne
            have hqjp' : q' ≠ jp' := fun h => hjpq (shiftGate_inj k0 q jp hq_ne hjp_ne h).symm
            have hjp_deg2 : (c2.gates jp').op.isDegenerate = true :=
              elimGate_preserves_deg c1 k0 (WireRep.const kv_const hk_pos) jp hjp_ne hjp_deg1
            rcases elimTwoDegenerate hk_pos c2 q' jp' hqjp' hqd' hjp_deg2 0 [] hcl_empty
                (Nat.zero_le _) (Nat.zero_le _) with ⟨g', c', _, hg'2, hev', _, _⟩
            have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k0)
            exact ⟨ψ, g', c', by omega, fun x => (hev' x).trans (hc2_comp x)⟩
      -- Show at least one of p1, p2 has fanout ≥ 2!
      by_cases hfo1 : 2 ≤ c.fanout ⟨p1.val, by omega⟩
      · rcases Op2.nonlinear_canalize_left (c.gates k0).op hk0_nl with ⟨cv, kv_const, hcan⟩
        exact handle_primary p1 cv kv_const hfo1 (Or.inl ⟨rfl, hcan⟩)
      · by_cases hfo2 : 2 ≤ c.fanout ⟨p2.val, by omega⟩
        · rcases Op2.nonlinear_canalize_right (c.gates k0).op hk0_nl with ⟨cv, kv_const, hcan⟩
          exact handle_primary p2 cv kv_const hfo2 (Or.inr ⟨rfl, hcan⟩)
        · -- Both p1 and p2 have fanout ≤ 1! Since k0 reads p2, fanout p2 = 1 and k0 is its unique consumer!
          exfalso
          have hp2_ge1 : 1 ≤ c.fanout ⟨p2.val, by omega⟩ :=
            (fanout_pos_iff c ⟨p2.val, by omega⟩).mpr ⟨k0, Or.inr rfl⟩
          have hp2_eq1 : c.fanout ⟨p2.val, by omega⟩ = 1 := by omega
          rcases fanout_eq_one_unique c ⟨p2.val, by omega⟩ hp2_eq1 with ⟨ku, _, _, _, huniq⟩
          have hku : k0 = ku := huniq k0 (Or.inr rfl)
          rcases Op2.nonlinear_canalize_left (c.gates k0).op hk0_nl with ⟨c1, v1, hcan⟩
          let ψ : AffineEmb k (k + 1) := substEmb p1 (fun _ => false) c1
          let x_i : Fin k := unskipIdx p1 p2 hp12.symm
          -- Every wire w ≠ p2 evaluates identically on x_i = false and x_i = true!
          have hindep : ∀ (x : Fin k → Bool) (m : Nat) (w : Fin ((k + 1) + g)),
              w.val = m → w.val ≠ p2.val →
              c.evalWire (ψ.eval (setCoord x x_i false)) w =
              c.evalWire (ψ.eval (setCoord x x_i true)) w := by
            intro x m
            refine Nat.strongRecOn m (fun m ih w hwn hwp2 => ?_)
            by_cases hlt : w.val < k + 1
            · rw [evalWire_input_of_lt c _ w hlt, evalWire_input_of_lt c _ w hlt]
              by_cases hr1 : (⟨w.val, hlt⟩ : Fin (k + 1)) = p1
              · rw [hr1]; simp [ψ, substEmb, substMap_p, xorMask_zero]
              · have hne_xi : unskipIdx p1 ⟨w.val, hlt⟩ hr1 ≠ x_i := fun heq => by
                  have := congrArg (skipIdx p1) heq
                  rw [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
                  exact hwp2 (congrArg Fin.val this)
                simp only [ψ, substEmb, substMap, hr1, ↓reduceDIte, setCoord, hne_xi, ↓reduceIte]
            · let j : Fin g := ⟨w.val - (k + 1), by omega⟩
              by_cases hjk0 : j = k0
              · have hw_val : w.val = (k + 1) + k0.val := by
                  have hjv : j.val = k0.val := congrArg Fin.val hjk0
                  dsimp [j] at hjv; omega
                have hw_eq : w = ⟨(k + 1) + k0.val, by omega⟩ := Fin.ext hw_val
                have h1 : c.evalWire (ψ.eval (setCoord x x_i false)) w =
                    c.evalWire (ψ.eval (setCoord x x_i false)) ⟨(k + 1) + k0.val, by omega⟩ := congrArg _ hw_eq
                have h2 : c.evalWire (ψ.eval (setCoord x x_i true)) w =
                    c.evalWire (ψ.eval (setCoord x x_i true)) ⟨(k + 1) + k0.val, by omega⟩ := congrArg _ hw_eq
                rw [h1, h2, evalWire_gate, evalWire_gate]
                have hlp1 : castWire k0.isLt (c.gates k0).lhs = ⟨p1.val, by omega⟩ := rfl
                rw [hlp1, evalWire_input, evalWire_input]
                simp only [ψ, substEmb, substMap_p, xorMask_zero, bool_xor_false, hcan]
              · have hw_eq : w = ⟨(k + 1) + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
                have h1 : c.evalWire (ψ.eval (setCoord x x_i false)) w =
                    c.evalWire (ψ.eval (setCoord x x_i false)) ⟨(k + 1) + j.val, by omega⟩ := congrArg _ hw_eq
                have h2 : c.evalWire (ψ.eval (setCoord x x_i true)) w =
                    c.evalWire (ψ.eval (setCoord x x_i true)) ⟨(k + 1) + j.val, by omega⟩ := congrArg _ hw_eq
                rw [h1, h2, evalWire_gate, evalWire_gate]
                have hl_ne : (c.gates j).lhs.val ≠ p2.val := fun hl =>
                  hjk0 ((huniq j (Or.inl hl)).trans hku.symm)
                have hr_ne : (c.gates j).rhs.val ≠ p2.val := fun hr =>
                  hjk0 ((huniq j (Or.inr hr)).trans hku.symm)
                have hl_lt : (c.gates j).lhs.val < m := by have := (c.gates j).lhs.isLt; dsimp [j] at *; omega
                have hr_lt : (c.gates j).rhs.val < m := by have := (c.gates j).rhs.isLt; dsimp [j] at *; omega
                rw [ih (c.gates j).lhs.val hl_lt (castWire j.isLt (c.gates j).lhs) rfl hl_ne,
                    ih (c.gates j).rhs.val hr_lt (castWire j.isLt (c.gates j).rhs) rfl hr_ne]
          -- Contradict coordPairRich_essential on h ∘ ψ at coordinate x_i!
          rcases coordPairRich_essential hk (hstep_rich ψ) x_i with ⟨x, hne_x⟩
          apply hne_x
          rw [← hmin.1, ← hmin.1]
          cases hout : c.out with
          | const b => simp [eval, hout]
          | wire outW outNeg =>
            have hout_ne_p2 : outW.val ≠ p2.val := by
              intro heq
              exact coordPairRich_not_literal (by omega) hrich p2 outNeg (fun y => by
                rw [← hmin.1]; simp only [eval, hout]
                have hweq : outW = ⟨p2.val, by omega⟩ := Fin.ext heq
                rw [hweq, evalWire_input])
            simp only [eval, hout]
            rw [hindep x outW.val outW rfl hout_ne_p2]
  · -- ==================== CASE 1: k0 is XOR-type with fanout ≥ 2 ====================
    have hk0_nl_f : (c.gates k0).op.isNonlinear = false := by
      cases h : (c.gates k0).op.isNonlinear
      · rfl
      · exact absurd h hk0_nl
    have hk0_xor : (c.gates k0).op.isXor = true :=
      Op2.not_deg_not_nl_isXor _ (hred.nondeg k0) hk0_nl_f
    have hk0_fo2 : 2 ≤ c.fanout ⟨(k + 1) + k0.val, by omega⟩ := by
      rcases hk0_spec with hnl | hfo
      · exact absurd hnl hk0_nl
      · exact hfo
    rcases xorConeAux_spec c k0 hred.distinct_ops hk0_xor hbelow_xor hbelow_fo
        ⟨(k + 1) + k0.val, by omega⟩ (Nat.le_refl _) with
      ⟨hcone_ev, hcone_pc, hcone_nd, hcone_le, hcone_k0mem, hcone_cons⟩
    let S := (xorConeAux c ⟨(k + 1) + k0.val, by omega⟩).1
    let mask := (xorConeAux c ⟨(k + 1) + k0.val, by omega⟩).2.1
    let bias := (xorConeAux c ⟨(k + 1) + k0.val, by omega⟩).2.2
    rcases mk_cone_subst k0 bias mask false hcone_ev with ⟨p, mask', b', hpos', hpc_eq, hfix_k0⟩
    let ψ : AffineEmb k (k + 1) := substEmb p mask' b'
    -- Find two distinct consumers q1 ≠ q2 of k0 (both > k0)!
    rcases fanout_ge_two_two_gates c hred.distinct_ops ⟨(k + 1) + k0.val, by omega⟩ hk0_fo2 with
      ⟨q1, q2, hq12, hq1_r, hq2_r⟩
    simp only at hq1_r hq2_r
    have hq1_gt : k0.val < q1.val := by
      rcases hq1_r with h | h
      · have := (c.gates q1).lhs.isLt; omega
      · have := (c.gates q1).rhs.isLt; omega
    have hq2_gt : k0.val < q2.val := by
      rcases hq2_r with h | h
      · have := (c.gates q2).lhs.isLt; omega
      · have := (c.gates q2).rhs.isLt; omega
    have hq1_ne : q1 ≠ k0 := fun h => by subst h; omega
    have hq2_ne : q2 ≠ k0 := fun h => by subst h; omega
    -- Form S' = S \ {k0}: every j ∈ S' has j < k0, not c.out, and unique consumer in S!
    let S' := S.filter (fun z => z != k0)
    have hS'_len : S'.length + 1 = S.length := filter_neq_length S k0 hcone_nd (hcone_k0mem k0 rfl)
    have hS'_nd : S'.Nodup := nodup_filter_fin _ S hcone_nd
    have hS'_lt : ∀ j ∈ S', j.val < k0.val := fun j hj => by
      have ⟨hjS, hjne⟩ := List.mem_filter.mp hj
      simp only [bne_iff_ne] at hjne
      have hle := hcone_le j hjS; simp only at hle
      have hval : j.val ≠ k0.val := fun h => hjne (Fin.ext h)
      omega
    have hS'_not_out : ∀ j ∈ S', ∀ neg, c.out ≠ OutRef.wire ⟨(k + 1) + j.val, by omega⟩ neg :=
      fun j hj neg => hbelow_not_out j (hS'_lt j hj) neg
    have hS'_no_ext : ∀ u : Fin g, u ∉ S' → u ≠ k0 → ∀ j ∈ S',
        (c.gates u).lhs.val ≠ (k + 1) + j.val ∧ (c.gates u).rhs.val ≠ (k + 1) + j.val := by
      intro u hu huk0 j hj
      have hjS := (List.mem_filter.mp hj).1
      have hfoj := hbelow_fo j (hS'_lt j hj)
      rcases fanout_eq_one_unique c ⟨(k + 1) + j.val, by omega⟩ hfoj with ⟨ku, _, _, _, huniq⟩
      have hlt_k0 : (k + 1) + j.val < (k + 1) + k0.val := by have := hS'_lt j hj; omega
      rcases hcone_cons j hjS hlt_k0 with ⟨us, hus_mem, hus_read⟩
      have hku : us = ku := huniq us (by simp; exact hus_read)
      have huS : u ∉ S := fun hmem => hu (List.mem_filter.mpr ⟨hmem, by simp [bne_iff_ne, huk0]⟩)
      exact ⟨fun hl => huS (((huniq u (Or.inl (by simp; exact hl))).trans hku.symm) ▸ hus_mem),
             fun hr => huS (((huniq u (Or.inr (by simp; exact hr))).trans hku.symm) ▸ hus_mem)⟩
    -- Step 1: Delete k0 via elimGateConst false (preserving eval on ψ.eval x!)
    let c1 : Circuit (k + 1) (g - 1) := c.elimGateConst hk1_pos k0 false
    have hc1_ev : ∀ x, c1.eval (ψ.eval x) = h (ψ.eval x) := fun x =>
      (eval_elimGateConst hk1_pos c k0 false (ψ.eval x) (hfix_k0 x)).trans (hmin.1 (ψ.eval x))
    rcases elimGate_to_closedDeadBelow c k0.val S' k0 (Nat.le_refl _) hS'_nd hS'_lt hS'_not_out hS'_no_ext
        (WireRep.const false hk1_pos) (fun _ _ h => by cases h) with
      ⟨D1, hD1_len, hD1_cl⟩
    -- Step 2: Delete both degenerate consumers q1' ≠ q2' (both ≥ k0)!
    let q1' := shiftGate k0 q1 hq1_ne
    let q2' := shiftGate k0 q2 hq2_ne
    have hq12' : q1' ≠ q2' := fun h => hq12 (shiftGate_inj k0 q1 q2 hq1_ne hq2_ne h)
    have hd1' : (c1.gates q1').op.isDegenerate = true :=
      elimGateConst_makes_consumer_deg hk1_pos c k0 q1 hq1_ne hq1_r false
    have hd2' : (c1.gates q2').op.isDegenerate = true :=
      elimGateConst_makes_consumer_deg hk1_pos c k0 q2 hq2_ne hq2_r false
    have hq1'_ge : k0.val ≤ q1'.val := shiftGate_ge k0 q1 hq1_ne k0.val (Nat.le_refl _) (by omega)
    have hq2'_ge : k0.val ≤ q2'.val := shiftGate_ge k0 q2 hq2_ne k0.val (Nat.le_refl _) (by omega)
    rcases elimTwoDegenerate hk1_pos c1 q1' q2' hq12' hd1' hd2' k0.val D1 hD1_cl hq1'_ge hq2'_ge with
      ⟨g2, c2, D2, hg2_eq, hc2_ev, hD2_len, hD2_cl⟩
    -- Step 3: Delete closed dead cone D2 (|D2| = |S'| = |S| - 1 ≥ popcount mask' - 1)!
    rcases elimClosedDeadSet hk1_pos S'.length g2 c2 k0.val D2
        (hD2_len.trans hD1_len) hD2_cl with ⟨g3, c3, hg3_eq, hc3_ev⟩
    -- Step 4: Inline primary parity (+ popcount mask' - 1 gates)!
    let cFinal := c3.inlinePrimaryParity p mask' b' hpos'
    have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k0)
    have hpc_S : popcount mask ≤ S.length + 1 := hcone_pc
    refine ⟨ψ, (popcount mask' - 1) + g3, cFinal, ?_, fun x => ?_⟩
    · omega
    · rw [eval_inlinePrimaryParity, hc3_ev, hc2_ev]; exact hc1_ev x

end Circuit

/-! ### Theorem I-v8A (`C(f) ≥ 2n + t - 2`) & Slope-Two Necessity Corollary -/

/-- **Theorem I-v8A (Full Binary Basis Lower Bound from `R_t`):**
    If `f : (Fin n → Bool) → Bool` satisfies `R_t t f` with `t + 2 ≤ n`, then every
    $B_2$ circuit computing `f` requires at least `2 * n + t - 2` gates. -/
theorem theorem_I_v8A :
    ∀ (t n : Nat), t + 2 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
      R_t t f → Circuit.SizeGe f (2 * n + t - 2) := by
  intro t
  induction t with
  | zero =>
    intro n hn f hR
    simpa using Circuit.starting_bound (by omega) f (R_t_zero hR)
  | succ t ih =>
    intro n hn f hR
    cases n with
    | zero => omega
    | succ k =>
      intro g0 c0 hcomp0
      -- Extract minimum circuit size `g ≤ g0` computing `f`
      rcases exists_min_nat (fun g => ∃ c : Circuit (k + 1) g, c.Computes f) ⟨g0, c0, hcomp0⟩ with
        ⟨g, ⟨c_raw, hc_raw⟩, hmin_g⟩
      have hg_le_g0 : g ≤ g0 := hmin_g g0 ⟨c0, hcomp0⟩
      -- Reduce `c_raw` without increasing gate count; by minimality, size stays `g`!
      rcases Circuit.exists_reduced_le (by omega) f g c_raw hc_raw with
        ⟨g_red, hg_red_le, c, hc_comp, hc_red⟩
      have hg_eq : g_red = g := by
        have := hmin_g g_red ⟨c, hc_comp⟩
        omega
      subst hg_eq
      have hmin : c.IsMinimal f := ⟨hc_comp, fun g' c' hc' => hmin_g g' ⟨c', hc'⟩⟩
      -- Apply the 3-gate Demenkov–Kulikov affine step!
      have hrich : CoordPairRich f := R_t_coordPairRich hR
      have hstep_rich : ∀ ψ : AffineEmb k (k + 1), CoordPairRich (fun x => f (ψ.eval x)) :=
        fun ψ => R_t_coordPairRich (R_t_restrict hR ψ)
      rcases Circuit.affine_elim_three_gates (by omega) c hmin hc_red hrich hstep_rich with
        ⟨ψ, g', c', hg'3, hc'_comp⟩
      -- Apply IH to `f ∘ ψ` on `k` inputs with depth `t`!
      have hR' : R_t t (fun x => f (ψ.eval x)) := R_t_restrict hR ψ
      have hbound' : 2 * k + t - 2 ≤ g' := ih k (by omega) (fun x => f (ψ.eval x)) hR' g' c' hc'_comp
      omega

/-- **Corollary (Universal Structural Necessity at Slope Two, `s = 2n`):**
    Every Boolean function on `n ≥ 5` variables computable by a $B_2$ circuit of size
    at most `2n` must fail the affine pair test `R_3(f)`. -/
theorem slope_two_necessity {n : Nat} (hn : 5 ≤ n) {f : (Fin n → Bool) → Bool}
    (hle : Circuit.SizeLe f (2 * n)) : ¬ R_t 3 f := by
  intro hR3
  rcases hle with ⟨g, hg_le, c, hcomp⟩
  have hge := theorem_I_v8A 3 n (by omega) f hR3 g c hcomp
  omega

end McspLean
