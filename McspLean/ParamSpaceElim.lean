import McspLean.B2Circuit
import McspLean.AffinePairTest
import McspLean.AffineMaps
import McspLean.AffineGateElim
import McspLean.FiniteR0Impossibility
import McspLean.CircuitCounting

/-!
# Parameter-Space Gate Elimination: `3n - 4d + 1` Unrestricted $B_2$ Circuit Lower Bound

Zero-dependency Lean 4 formalization of parameter-space gate elimination over the full binary
basis $B_2$ (potential $\Phi = g + m$ on `ParamCircuit k m g` wrapping `inputs : Fin m → AffForm k`
and `core : Circuit m g`):

1. **Affine Forms & Parameter-Space Circuits (`AffForm`, `ParamCircuit`):**
   - Exact zero-gate pullback along any codimension-1 affine substitution `substEmb`.
   - Exact cleanup surgeries: constant-wire deletion (`dropConstInput`), dead-wire deletion
     (`dropDeadInput`), duplicate-mask wire merging (`mergeInputWire`), and wire-index-preserving
     top-layer XOR absorption (`absorbTopXor`, sending `(m, g + 1) → (m + 1, g)` with
     `Δ(m + g) = 0` and `Δg = -1`).
2. **4-Unit Parameter-Space Elimination Step (`param_elim_four_units`):**
   - From a lexicographically `(m + g, g)`-minimal `ParamCircuit (k + 1) m g`, gate `0` is
     forced to be nonlinear on two distinct nonzero affine forms; canalizing the chosen input
     along a codimension-1 `substEmb` drops `m + g` by at least `4` in all cases.
3. **Unrestricted $B_2$ Circuit Lower Bounds (`theorem_affine_disperser_3n`,
   `theorem_periodFree_disperser_3n_minus_2d`):**
   - For every `d`-dimensional affine disperser `f` (`d ≤ n`):
     `3 * n + 1 ≤ g + 4 * d`, i.e. **`C_{B_2}(f) ≥ 3n - 4d + 1`**.
   - For every `d`-dimensional period-free disperser `f` (`1 ≤ d ≤ n`):
     `3 * n ≤ g + 2 * d + 1`, i.e. **`C_{B_2}(f) ≥ 3n - 2d - 1`** (tight to the exact gate at
     `n = d = 2` on `x_0 ∧ x_1`).
4. **Probabilistic Existence (`affine_disperser_exists`):**
   - Whenever `d ≤ n` and `n * (d + 1) + 1 < 2 ^ d`, an `n`-input `d`-dimensional affine
     disperser exists, yielding `3n - O(log n)` functions directly via `theorem_affine_disperser_3n`.
5. **Sharpness / Tightness Barrier Witness (`innerProduct_sizeLe`, `innerProduct_affineDisperser`):**
   - The inner-product function $I_m(x) = \bigoplus_{i=0}^{m-1} x_{2i} x_{2i+1}$ on $n = 2m$
     variables satisfies **`Circuit.SizeLe (innerProduct m) (2 * m - 1)`** (`n - 1` gates) AND
     **`AffineDisperser (m + 1) (innerProduct m)`** (proved constructively via symplectic
     double summation), certifying why pure affine dispersion at $d = n/2 + 1$ cannot exceed
     $n - 1$ (matching `3n - 4d + 1 = n - 3` to within 2 gates).
-/

namespace McspLean

/-! ### Minimal Natural Number Helper -/

private theorem exists_min_nat_ps (P : Nat → Prop) (hex : ∃ n, P n) :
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

/-! ### Affine Forms Over `𝔽₂ᵏ` (`AffForm`) -/

/-- An affine Boolean form `y ↦ bias ^^ xorMask mask y` on `k` independent parameters. -/
structure AffForm (k : Nat) where
  mask : Fin k → Bool
  bias : Bool

namespace AffForm

def eval {k : Nat} (a : AffForm k) (y : Fin k → Bool) : Bool :=
  a.bias ^^ xorMask a.mask y

def const {k : Nat} (b : Bool) : AffForm k :=
  ⟨fun _ => false, b⟩

def var {k : Nat} (i : Fin k) : AffForm k :=
  ⟨fun j => j == i, false⟩

def xorForm {k : Nat} (a b : AffForm k) (c : Bool) : AffForm k :=
  ⟨fun i => a.mask i ^^ b.mask i, (c ^^ a.bias) ^^ b.bias⟩

@[simp] theorem eval_const {k : Nat} (b : Bool) (y : Fin k → Bool) :
    (AffForm.const b).eval y = b := by
  simp [eval, const, xorMask_zero]

@[simp] theorem eval_var {k : Nat} (i : Fin k) (y : Fin k → Bool) :
    (AffForm.var i).eval y = y i := by
  simp [eval, var, xorMask_single]

theorem eval_xorForm {k : Nat} (a b : AffForm k) (c : Bool) (y : Fin k → Bool) :
    (a.xorForm b c).eval y = ((c ^^ a.eval y) ^^ b.eval y) := by
  unfold eval xorForm
  rw [xorMask_xor_mask]
  cases c <;> cases a.bias <;> cases b.bias <;>
    cases xorMask a.mask y <;> cases xorMask b.mask y <;> rfl

/-- Exact zero-cost pullback of an affine form along `substMap p smask sb`. -/
def pullbackSubst {k : Nat} (p : Fin (k + 1)) (smask : Fin k → Bool) (sb : Bool)
    (a : AffForm (k + 1)) : AffForm k where
  mask := fun i => a.mask (skipIdx p i) ^^ (if a.mask p then smask i else false)
  bias := a.bias ^^ (if a.mask p then sb else false)

theorem eval_pullbackSubst {k : Nat} (p : Fin (k + 1)) (smask : Fin k → Bool) (sb : Bool)
    (a : AffForm (k + 1)) (y : Fin k → Bool) :
    (a.pullbackSubst p smask sb).eval y = a.eval (substMap p smask sb y) := by
  unfold eval pullbackSubst
  rw [xorMask_xor_mask, xorMask_split p a.mask (substMap p smask sb y)]
  have hskip : (fun i : Fin k => substMap p smask sb y (skipIdx p i)) = y :=
    funext (fun i => substMap_skip p smask sb y i)
  rw [hskip, substMap_p]
  cases hmp : a.mask p
  · simp only [Bool.false_eq_true, ↓reduceIte, xorMask_zero, bool_xor_false, bool_false_xor]
  · simp only [↓reduceIte]
    cases a.bias <;> cases sb <;> cases xorMask smask y <;>
      cases xorMask (fun i => a.mask (skipIdx p i)) y <;> rfl

theorem eval_pullbackSubst_fix {k : Nat} (a : AffForm (k + 1)) (p : Fin (k + 1))
    (hp : a.mask p = true) (cv : Bool) (y : Fin k → Bool) :
    (a.pullbackSubst p (fun i => a.mask (skipIdx p i)) (a.bias ^^ cv)).eval y = cv := by
  unfold eval pullbackSubst
  simp only [hp, ↓reduceIte]
  have hz : (fun i : Fin k => a.mask (skipIdx p i) ^^ a.mask (skipIdx p i)) = (fun _ => false) :=
    funext (fun i => bool_xor_self _)
  rw [hz, xorMask_zero, bool_xor_false]
  cases a.bias <;> cases cv <;> rfl

end AffForm

/-! ### Circuit Input-Wire Surgery (`eval_setCoord_of_dead_input` & `mergeInputWire`) -/

namespace Circuit

/-- If primary input `p` has fan-out `0` and is not `c.out`, changing `x p` does not change `c.eval x`. -/
theorem eval_setCoord_of_dead_input {m g : Nat} (c : Circuit m g) (p : Fin m)
    (hfo : c.fanout ⟨p.val, by omega⟩ = 0)
    (hout : ∀ neg, c.out ≠ OutRef.wire ⟨p.val, by omega⟩ neg)
    (x : Fin m → Bool) (b : Bool) :
    c.eval (setCoord x p b) = c.eval x := by
  have hno_gate := (fanout_eq_zero_iff c ⟨p.val, by omega⟩).mp hfo
  have hwire : ∀ n0 (w : Fin (m + g)), w.val = n0 → w.val ≠ p.val →
      c.evalWire (setCoord x p b) w = c.evalWire x w := by
    intro n0
    refine Nat.strongRecOn n0 (fun n0 ih w hwn hwne => ?_)
    by_cases hlt : w.val < m
    · rw [evalWire_input_of_lt c _ w hlt, evalWire_input_of_lt c _ w hlt]
      have hne : (⟨w.val, hlt⟩ : Fin m) ≠ p := fun h => hwne (congrArg Fin.val h)
      simp [setCoord, hne]
    · let k : Fin g := ⟨w.val - m, by omega⟩
      have hw_eq : w = ⟨m + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hw_eq, evalWire_gate, evalWire_gate]
      have ⟨hl_ne, hr_ne⟩ := hno_gate k
      simp only at hl_ne hr_ne
      have hwl_lt : (castWire k.isLt (c.gates k).lhs).val < n0 := by
        have := (c.gates k).lhs.isLt; dsimp [castWire, k]; omega
      have hwr_lt : (castWire k.isLt (c.gates k).rhs).val < n0 := by
        have := (c.gates k).rhs.isLt; dsimp [castWire, k]; omega
      rw [ih _ hwl_lt _ rfl hl_ne, ih _ hwr_lt _ rfl hr_ne]
  unfold eval
  cases hco : c.out with
  | const bv => rfl
  | wire w neg =>
    dsimp only
    have hwne : w.val ≠ p.val := fun heq => by
      have : w = ⟨p.val, by omega⟩ := Fin.ext heq
      rw [this] at hco
      exact hout neg hco
    rw [hwire w.val w rfl hwne]

/-- Merge primary input `j2` into distinct primary input `j1` with polarity `neg`
    (`x j2 = applyNeg neg (x j1)`), eliminating wire `j2` at zero gate cost. -/
def mergeInputWire {m g : Nat} (c : Circuit (m + 1) g)
    (j1 j2 : Fin (m + 1)) (hne : j1 ≠ j2) (neg : Bool) : Circuit m g where
  gates := fun k =>
    let gt := c.gates k
    let j1' : Fin (m + k.val) :=
      ⟨(unskipIdx j2 j1 hne).val, by have := (unskipIdx j2 j1 hne).isLt; omega⟩
    let (op1, l1) : Op2 × Fin (m + k.val) :=
      if hl : gt.lhs.val = j2.val then
        (gt.op.absorbLeft neg, j1')
      else
        (gt.op, dropPrimaryWire j2 gt.lhs hl)
    let (op2, r2) : Op2 × Fin (m + k.val) :=
      if hr : gt.rhs.val = j2.val then
        (op1.absorbRight neg, j1')
      else
        (op1, dropPrimaryWire j2 gt.rhs hr)
    ⟨op2, l1, r2⟩
  out :=
    match c.out with
    | OutRef.const b => OutRef.const b
    | OutRef.wire w wneg =>
      if hw : w.val = j2.val then
        OutRef.wire ⟨(unskipIdx j2 j1 hne).val, by have := (unskipIdx j2 j1 hne).isLt; omega⟩
          (wneg ^^ neg)
      else
        OutRef.wire (dropPrimaryWire j2 w hw) wneg

theorem gates_mergeInputWire {m g : Nat} (c : Circuit (m + 1) g)
    (j1 j2 : Fin (m + 1)) (hne : j1 ≠ j2) (neg : Bool) (k : Fin g) :
    (c.mergeInputWire j1 j2 hne neg).gates k =
      let gt := c.gates k
      let j1' : Fin (m + k.val) :=
        ⟨(unskipIdx j2 j1 hne).val, by have := (unskipIdx j2 j1 hne).isLt; omega⟩
      let (op1, l1) : Op2 × Fin (m + k.val) :=
        if hl : gt.lhs.val = j2.val then (gt.op.absorbLeft neg, j1')
        else (gt.op, dropPrimaryWire j2 gt.lhs hl)
      let (op2, r2) : Op2 × Fin (m + k.val) :=
        if hr : gt.rhs.val = j2.val then (op1.absorbRight neg, j1')
        else (op1, dropPrimaryWire j2 gt.rhs hr)
      ⟨op2, l1, r2⟩ := rfl

theorem out_mergeInputWire {m g : Nat} (c : Circuit (m + 1) g)
    (j1 j2 : Fin (m + 1)) (hne : j1 ≠ j2) (neg : Bool) :
    (c.mergeInputWire j1 j2 hne neg).out =
      match c.out with
      | OutRef.const b => OutRef.const b
      | OutRef.wire w wneg =>
        if hw : w.val = j2.val then
          OutRef.wire ⟨(unskipIdx j2 j1 hne).val, by have := (unskipIdx j2 j1 hne).isLt; omega⟩
            (wneg ^^ neg)
        else
          OutRef.wire (dropPrimaryWire j2 w hw) wneg := rfl

theorem evalWire_mergeInputWire {m g : Nat} (c : Circuit (m + 1) g)
    (j1 j2 : Fin (m + 1)) (hne : j1 ≠ j2) (neg : Bool) (x : Fin m → Bool) :
    let x_ext : Fin (m + 1) → Bool := fun r =>
      if hr : r = j2 then Op2.applyNeg neg (x (unskipIdx j2 j1 hne))
      else x (unskipIdx j2 r hr)
    ∀ (w : Fin ((m + 1) + g)) (hw : w.val ≠ j2.val),
      (c.mergeInputWire j1 j2 hne neg).evalWire x (dropPrimaryWire j2 w hw) =
        c.evalWire x_ext w := by
  intro x_ext
  have hmain : ∀ n0 (w : Fin ((m + 1) + g)), w.val = n0 → (hw : w.val ≠ j2.val) →
      (c.mergeInputWire j1 j2 hne neg).evalWire x (dropPrimaryWire j2 w hw) =
        c.evalWire x_ext w := by
    intro n0
    refine Nat.strongRecOn n0 (fun n0 ih w hwn hw => ?_)
    by_cases hlt : w.val < m + 1
    · unfold dropPrimaryWire
      simp only [hlt, ↓reduceDIte]
      have hne_w : (⟨w.val, hlt⟩ : Fin (m + 1)) ≠ j2 := fun h => hw (congrArg Fin.val h)
      have h1 := evalWire_input (c.mergeInputWire j1 j2 hne neg) x (unskipIdx j2 ⟨w.val, hlt⟩ hne_w)
      have h2 := evalWire_input_of_lt c x_ext w hlt
      rw [h1, h2]
      dsimp only [x_ext]
      simp only [hne_w, ↓reduceDIte]
    · unfold dropPrimaryWire
      simp only [hlt, ↓reduceDIte]
      let k : Fin g := ⟨w.val - (m + 1), by omega⟩
      have hw_eq : w = ⟨(m + 1) + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hdw_eq : (⟨w.val - 1, by have := w.isLt; omega⟩ : Fin (m + g)) = ⟨m + k.val, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      have hlhs : (c.mergeInputWire j1 j2 hne neg).evalWire x ⟨w.val - 1, by have := w.isLt; omega⟩ =
          (c.mergeInputWire j1 j2 hne neg).evalWire x ⟨m + k.val, by omega⟩ := congrArg _ hdw_eq
      have hrhs : c.evalWire x_ext w = c.evalWire x_ext ⟨(m + 1) + k.val, by omega⟩ :=
        congrArg _ hw_eq
      rw [hlhs, hrhs, evalWire_gate, evalWire_gate, gates_mergeInputWire]
      simp only [castWire]
      have hkm : (m + 1) + k.val = n0 := by dsimp [k]; omega
      have eval_op : ∀ (u : Fin ((m + 1) + k.val)) (hu : u.val ≠ j2.val),
          (c.mergeInputWire j1 j2 hne neg).evalWire x
            ⟨(dropPrimaryWire j2 u hu).val, by have := (dropPrimaryWire j2 u hu).isLt; omega⟩ =
          c.evalWire x_ext ⟨u.val, by have := u.isLt; omega⟩ := by
        intro u hu
        have hu_lt : u.val < (m + 1) + k.val := u.isLt
        have hrec := ih u.val (by omega) ⟨u.val, by omega⟩ rfl hu
        have hcast : (⟨(dropPrimaryWire j2 u hu).val, by have := (dropPrimaryWire j2 u hu).isLt; omega⟩ : Fin (m + g)) =
            dropPrimaryWire j2 (⟨u.val, by omega⟩ : Fin ((m + 1) + g)) hu := by
          unfold dropPrimaryWire
          by_cases h1 : u.val < m + 1 <;> simp [h1]
        rw [hcast, hrec]
      have hj2_val : Op2.applyNeg neg ((c.mergeInputWire j1 j2 hne neg).evalWire x
            ⟨(unskipIdx j2 j1 hne).val, by have := (unskipIdx j2 j1 hne).isLt; omega⟩) =
          c.evalWire x_ext ⟨j2.val, by omega⟩ := by
        rw [evalWire_input, evalWire_input]
        dsimp only [x_ext]
        simp only [↓reduceDIte]
      by_cases hl : (c.gates k).lhs.val = j2.val <;> by_cases hr : (c.gates k).rhs.val = j2.val
      · simp only [hl, hr, ↓reduceDIte, Op2.eval_absorbRight, Op2.eval_absorbLeft]
        rw [hj2_val]
      · simp only [hl, hr, ↓reduceDIte, Op2.eval_absorbLeft]
        rw [hj2_val, eval_op (c.gates k).rhs hr]
      · simp only [hl, hr, ↓reduceDIte, Op2.eval_absorbRight]
        rw [hj2_val, eval_op (c.gates k).lhs hl]
      · simp only [hl, hr, ↓reduceDIte]
        rw [eval_op (c.gates k).lhs hl, eval_op (c.gates k).rhs hr]
  exact fun w hw => hmain w.val w rfl hw

theorem eval_mergeInputWire {m g : Nat} (c : Circuit (m + 1) g)
    (j1 j2 : Fin (m + 1)) (hne : j1 ≠ j2) (neg : Bool) (x : Fin m → Bool) :
    (c.mergeInputWire j1 j2 hne neg).eval x =
      c.eval (fun r =>
        if hr : r = j2 then Op2.applyNeg neg (x (unskipIdx j2 j1 hne))
        else x (unskipIdx j2 r hr)) := by
  unfold eval
  rw [out_mergeInputWire]
  cases hco : c.out with
  | const b => rfl
  | wire w wneg =>
    dsimp only
    by_cases hw : w.val = j2.val
    · simp only [hw, ↓reduceDIte]
      have hweq : w = ⟨j2.val, by omega⟩ := Fin.ext hw
      rw [hweq, evalWire_input, evalWire_input]
      simp only [↓reduceDIte, Op2.applyNeg_applyNeg]
    · simp only [hw, ↓reduceDIte]
      rw [evalWire_mergeInputWire c j1 j2 hne neg x w hw]

end Circuit

/-! ### Parameter-Space Circuits (`ParamCircuit`) & Exact Cleanup Surgeries -/

/-- A parameter-space $B_2$ circuit on `k` independent parameters: `m` affine input forms
    feeding an acyclic `g`-gate $B_2$ core circuit (`Φ = m + g`). -/
structure ParamCircuit (k m g : Nat) where
  inputs : Fin m → AffForm k
  core   : Circuit m g

namespace ParamCircuit

def eval {k m g : Nat} (pc : ParamCircuit k m g) (y : Fin k → Bool) : Bool :=
  pc.core.eval (fun j => (pc.inputs j).eval y)

def Computes {k m g : Nat} (pc : ParamCircuit k m g) (f : (Fin k → Bool) → Bool) : Prop :=
  ∀ y, pc.eval y = f y

/-- Embed any standard `Circuit n g` as a `ParamCircuit n n g` with `inputs = var` (`Φ = n + g`). -/
def ofCircuit {n g : Nat} (c : Circuit n g) : ParamCircuit n n g where
  inputs := AffForm.var
  core   := c

theorem eval_ofCircuit {n g : Nat} (c : Circuit n g) (x : Fin n → Bool) :
    (ofCircuit c).eval x = c.eval x := by
  unfold eval ofCircuit
  have h : (fun j : Fin n => (AffForm.var j).eval x) = x := funext (fun j => AffForm.eval_var j x)
  rw [h]

/-- Pull back a `ParamCircuit (k + 1) m g` along `substMap p smask sb` at zero gate cost. -/
def pullbackSubst {k m g : Nat} (pc : ParamCircuit (k + 1) m g)
    (p : Fin (k + 1)) (smask : Fin k → Bool) (sb : Bool) : ParamCircuit k m g where
  inputs := fun j => (pc.inputs j).pullbackSubst p smask sb
  core   := pc.core

theorem eval_pullbackSubst {k m g : Nat} (pc : ParamCircuit (k + 1) m g)
    (p : Fin (k + 1)) (smask : Fin k → Bool) (sb : Bool) (y : Fin k → Bool) :
    (pc.pullbackSubst p smask sb).eval y = pc.eval (substMap p smask sb y) := by
  unfold eval pullbackSubst
  have h : (fun j => ((pc.inputs j).pullbackSubst p smask sb).eval y) =
      (fun j => (pc.inputs j).eval (substMap p smask sb y)) :=
    funext (fun j => AffForm.eval_pullbackSubst p smask sb (pc.inputs j) y)
  rw [h]

/-- Delete a constant input wire `j` (`(inputs j).eval y = cv`), reducing `(m + 1, g) → (m, g)`. -/
def dropConstInput {k m g : Nat} (hm : 0 < m) (pc : ParamCircuit k (m + 1) g)
    (j : Fin (m + 1)) (cv : Bool) : ParamCircuit k m g where
  inputs := fun i => pc.inputs (skipIdx j i)
  core   := pc.core.restrictPrimary hm j cv

theorem eval_dropConstInput {k m g : Nat} (hm : 0 < m) (pc : ParamCircuit k (m + 1) g)
    (j : Fin (m + 1)) (cv : Bool) (y : Fin k → Bool)
    (hconst : (pc.inputs j).eval y = cv) :
    (pc.dropConstInput hm j cv).eval y = pc.eval y := by
  unfold eval dropConstInput
  rw [Circuit.eval_restrictPrimary]
  congr 1; funext r
  by_cases hr : r = j
  · subst hr; rw [substMap_p, xorMask_zero, bool_xor_false, hconst]
  · simp only [substMap, hr, ↓reduceDIte, skipIdx_unskipIdx]

/-- Delete a dead input wire `j` (`fanout j = 0`, `out ≠ wire j _`), reducing `(m + 1, g) → (m, g)`. -/
theorem eval_dropDeadInput {k m g : Nat} (hm : 0 < m) (pc : ParamCircuit k (m + 1) g)
    (j : Fin (m + 1))
    (hfo : pc.core.fanout ⟨j.val, by omega⟩ = 0)
    (hout : ∀ neg, pc.core.out ≠ OutRef.wire ⟨j.val, by omega⟩ neg)
    (y : Fin k → Bool) :
    (pc.dropConstInput hm j false).eval y = pc.eval y := by
  unfold eval dropConstInput
  rw [Circuit.eval_restrictPrimary]
  have hsub : substMap j (fun _ => false) false (fun i => (pc.inputs (skipIdx j i)).eval y) =
      setCoord (fun r => (pc.inputs r).eval y) j false := by
    funext r
    by_cases hr : r = j
    · subst hr; simp [substMap_p, xorMask_zero, setCoord]
    · simp only [substMap, hr, ↓reduceDIte, skipIdx_unskipIdx, setCoord, ↓reduceIte]
  rw [hsub]
  exact Circuit.eval_setCoord_of_dead_input pc.core j hfo hout _ false

/-- Merge duplicate-mask input wires `j1 ≠ j2`, reducing `(m + 1, g) → (m, g)`. -/
def mergeDupInputs {k m g : Nat} (pc : ParamCircuit k (m + 1) g)
    (j1 j2 : Fin (m + 1)) (hne : j1 ≠ j2) (neg : Bool) : ParamCircuit k m g where
  inputs := fun i => pc.inputs (skipIdx j2 i)
  core   := pc.core.mergeInputWire j1 j2 hne neg

theorem eval_mergeDupInputs {k m g : Nat} (pc : ParamCircuit k (m + 1) g)
    (j1 j2 : Fin (m + 1)) (hne : j1 ≠ j2) (neg : Bool) (y : Fin k → Bool)
    (hdup : (pc.inputs j2).eval y = Op2.applyNeg neg ((pc.inputs j1).eval y)) :
    (pc.mergeDupInputs j1 j2 hne neg).eval y = pc.eval y := by
  unfold eval mergeDupInputs
  rw [Circuit.eval_mergeInputWire]
  congr 1; funext r
  by_cases hr : r = j2
  · subst hr
    simp only [↓reduceDIte, skipIdx_unskipIdx]
    exact hdup.symm
  · simp only [hr, ↓reduceDIte, skipIdx_unskipIdx]

/-- **Wire-Index-Preserving Top-Layer XOR Absorption:**
    Absorb a top-layer XOR gate `core.gates 0` into `inputs` as input wire `m`, transforming
    `(m, g + 1) → (m + 1, g)` with `(m + 1) + g = m + (g + 1)` (zero wire-index shift!). -/
def absorbTopXor {k m g : Nat} (pc : ParamCircuit k m (g + 1)) : ParamCircuit k (m + 1) g :=
  let gt0 := pc.core.gates ⟨0, Nat.zero_lt_succ g⟩
  let newForm : AffForm k :=
    (pc.inputs ⟨gt0.lhs.val, by have := gt0.lhs.isLt; omega⟩).xorForm
    (pc.inputs ⟨gt0.rhs.val, by have := gt0.rhs.isLt; omega⟩)
    gt0.op.f00
  { inputs := fun i => if h : i.val < m then pc.inputs ⟨i.val, h⟩ else newForm
    core :=
      { gates := fun j =>
          let gt := pc.core.gates ⟨j.val + 1, by omega⟩
          have hl : gt.lhs.val < m + (j.val + 1) := gt.lhs.isLt
          have hr : gt.rhs.val < m + (j.val + 1) := gt.rhs.isLt
          ⟨gt.op,
           ⟨gt.lhs.val, by omega⟩,
           ⟨gt.rhs.val, by omega⟩⟩
        out :=
          match pc.core.out with
          | OutRef.const b => OutRef.const b
          | OutRef.wire w neg => OutRef.wire ⟨w.val, by have := w.isLt; omega⟩ neg } }

theorem eval_absorbTopXor {k m g : Nat} (pc : ParamCircuit k m (g + 1))
    (hxor : (pc.core.gates ⟨0, Nat.zero_lt_succ g⟩).op.isXor = true)
    (y : Fin k → Bool) :
    (pc.absorbTopXor).eval y = pc.eval y := by
  let pc' := pc.absorbTopXor
  let x  : Fin m → Bool := fun i => (pc.inputs i).eval y
  let x' : Fin (m + 1) → Bool := fun i => (pc'.inputs i).eval y
  have hwire : ∀ n0 (w : Fin ((m + 1) + g)), w.val = n0 →
      pc'.core.evalWire x' w = pc.core.evalWire x ⟨w.val, by have := w.isLt; omega⟩ := by
    intro n0
    refine Nat.strongRecOn n0 (fun n0 ih w hwn => ?_)
    by_cases hlt : w.val < m
    · have h1 := Circuit.evalWire_input_of_lt pc'.core x' w (by omega)
      have h2 := Circuit.evalWire_input_of_lt pc.core x ⟨w.val, by have := w.isLt; omega⟩ hlt
      rw [h1, h2]
      dsimp only [x', x, pc', absorbTopXor]
      simp only [hlt, ↓reduceDIte]
    · by_cases heqm : w.val = m
      · have h1 := Circuit.evalWire_input_of_lt pc'.core x' w (by omega)
        have hweq : (⟨w.val, by have := w.isLt; omega⟩ : Fin (m + (g + 1))) =
            ⟨m + (⟨0, Nat.zero_lt_succ g⟩ : Fin (g + 1)).val, by omega⟩ := Fin.ext (by simp [heqm])
        rw [h1, hweq, Circuit.evalWire_gate]
        dsimp only [x', pc', absorbTopXor]
        have hnotlt : ¬ (w.val < m) := by omega
        simp only [hnotlt, ↓reduceDIte, Circuit.castWire]
        rw [AffForm.eval_xorForm, Op2.eval_xor_f00 _ hxor]
        let gt0 := pc.core.gates ⟨0, Nat.zero_lt_succ g⟩
        have hl_lt : gt0.lhs.val < m := by have := gt0.lhs.isLt; omega
        have hr_lt : gt0.rhs.val < m := by have := gt0.rhs.isLt; omega
        rw [Circuit.evalWire_input_of_lt pc.core x ⟨gt0.lhs.val, by omega⟩ hl_lt,
            Circuit.evalWire_input_of_lt pc.core x ⟨gt0.rhs.val, by omega⟩ hr_lt]
      · let j : Fin g := ⟨w.val - (m + 1), by omega⟩
        have hw1 : w = ⟨(m + 1) + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hw2 : (⟨w.val, by have := w.isLt; omega⟩ : Fin (m + (g + 1))) =
            ⟨m + (⟨j.val + 1, by omega⟩ : Fin (g + 1)).val, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        have hlhs : pc'.core.evalWire x' w = pc'.core.evalWire x' ⟨(m + 1) + j.val, by omega⟩ :=
          congrArg _ hw1
        have hrhs : pc.core.evalWire x ⟨w.val, by have := w.isLt; omega⟩ =
            pc.core.evalWire x ⟨m + (⟨j.val + 1, by omega⟩ : Fin (g + 1)).val, by omega⟩ :=
          congrArg _ hw2
        rw [hlhs, hrhs, Circuit.evalWire_gate, Circuit.evalWire_gate]
        have hgt_eq : pc'.core.gates j =
            let gt := pc.core.gates ⟨j.val + 1, by omega⟩
            have hl0 : gt.lhs.val < m + (j.val + 1) := gt.lhs.isLt
            have hr0 : gt.rhs.val < m + (j.val + 1) := gt.rhs.isLt
            ⟨gt.op, ⟨gt.lhs.val, by omega⟩, ⟨gt.rhs.val, by omega⟩⟩ := rfl
        rw [hgt_eq]
        dsimp only [Circuit.castWire]
        let gt := pc.core.gates ⟨j.val + 1, by omega⟩
        have hgl : gt.lhs.val < m + (j.val + 1) := gt.lhs.isLt
        have hgr : gt.rhs.val < m + (j.val + 1) := gt.rhs.isLt
        have hl_lt : gt.lhs.val < n0 := by dsimp [j] at *; omega
        have hr_lt : gt.rhs.val < n0 := by dsimp [j] at *; omega
        rw [ih gt.lhs.val hl_lt ⟨gt.lhs.val, by omega⟩ rfl,
            ih gt.rhs.val hr_lt ⟨gt.rhs.val, by omega⟩ rfl]
  unfold eval Circuit.eval
  cases hco : pc.core.out with
  | const b =>
    have hout : pc'.core.out = OutRef.const b := by simp [pc', absorbTopXor, hco]
    rw [hout]
  | wire w neg =>
    have hout : pc'.core.out = OutRef.wire ⟨w.val, by have := w.isLt; omega⟩ neg := by
      simp [pc', absorbTopXor, hco]
    rw [hout]
    dsimp only
    exact congrArg (Op2.applyNeg neg) (hwire w.val ⟨w.val, by have := w.isLt; omega⟩ rfl)

end ParamCircuit

/-! ### Non-Constant, Affine Disperser, & Period-Free Disperser Definitions -/

/-- `f` is non-constant on `𝔽₂ᵏ`. -/
def NonConst {k : Nat} (f : (Fin k → Bool) → Bool) : Prop :=
  ∃ x y : Fin k → Bool, f x ≠ f y

/-- `f : 𝔽₂ⁿ → {0, 1}` is a `d`-dimensional **affine disperser** iff `f` is non-constant
    on every `d`-dimensional affine subspace (`AffineEmb d n`). -/
def AffineDisperser {n : Nat} (d : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ ψ : AffineEmb d n, NonConst (fun y => f (ψ.eval y))

/-- `h : 𝔽₂ᵈ → {0, 1}` is **period-free** iff no nonzero vector `v` is a translation period. -/
def PeriodFree {d : Nat} (h : (Fin d → Bool) → Bool) : Prop :=
  ∀ v : Fin d → Bool, v ≠ zeroVec d → ∃ y : Fin d → Bool, h (xorVec y v) ≠ h y

/-- `f : 𝔽₂ⁿ → {0, 1}` is a `d`-dimensional **period-free disperser** iff every `d`-flat
    restriction `f ∘ ψ` is period-free. -/
def PeriodFreeDisperser {n : Nat} (d : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ ψ : AffineEmb d n, PeriodFree (fun y => f (ψ.eval y))

theorem nonConst_of_periodFree {d : Nat} (hd : 1 ≤ d) {h : (Fin d → Bool) → Bool}
    (hpf : PeriodFree h) : NonConst h := by
  let v : Fin d → Bool := unitVec ⟨0, by omega⟩
  have hv : v ≠ zeroVec d := by
    intro heq
    have := congrFun heq ⟨0, by omega⟩
    simp [v, unitVec, zeroVec] at this
  rcases hpf v hv with ⟨y, hne⟩
  exact ⟨xorVec y v, y, hne⟩

theorem affineDisperser_of_periodFreeDisperser {n d : Nat} (hd : 1 ≤ d)
    {f : (Fin n → Bool) → Bool} (hpf : PeriodFreeDisperser d f) : AffineDisperser d f :=
  fun ψ => nonConst_of_periodFree hd (hpf ψ)

theorem affineDisperser_restrict {k d : Nat} {f : (Fin (k + 1) → Bool) → Bool}
    (hD : AffineDisperser d f) (ψ : AffineEmb k (k + 1)) :
    AffineDisperser d (fun y => f (ψ.eval y)) :=
  fun φ => hD (φ.comp ψ)

theorem periodFreeDisperser_restrict {k d : Nat} {f : (Fin (k + 1) → Bool) → Bool}
    (hD : PeriodFreeDisperser d f) (ψ : AffineEmb k (k + 1)) :
    PeriodFreeDisperser d (fun y => f (ψ.eval y)) :=
  fun φ => hD (φ.comp ψ)

theorem nonConst_of_affineDisperser_le {n d : Nat} (hd : d ≤ n)
    {f : (Fin n → Bool) → Bool} (hD : AffineDisperser d f) : NonConst f := by
  let emb : AffineEmb d n :=
    { eval := fun y i => if h : i.val < d then y ⟨i.val, h⟩ else false
      affine := fun x y z r => by
        by_cases hr : r.val < d <;> simp [hr]
      inj := fun x y h => by
        funext i
        have := congrFun h ⟨i.val, by omega⟩
        simpa [i.isLt] using this }
  rcases hD emb with ⟨x, y, hne⟩
  exact ⟨emb.eval x, emb.eval y, hne⟩

/-- A `ParamCircuit k 0 g` computes a constant function. -/
theorem paramCircuit_zero_inputs_const {k g : Nat} (pc : ParamCircuit k 0 g) :
    ∀ x y : Fin k → Bool, pc.eval x = pc.eval y := by
  intro x y
  unfold ParamCircuit.eval
  congr 1; funext j; exact Fin.elim0 j

/-- Any affine function on `k + 1` variables is constant on some codimension-1 flat! -/
theorem affForm_const_on_hyperplane {k : Nat} (a : AffForm (k + 1)) :
    ∃ ψ : AffineEmb k (k + 1), ¬ NonConst (fun z => a.eval (ψ.eval z)) := by
  by_cases hz : a.mask = zeroVec (k + 1)
  · refine ⟨substEmb ⟨0, Nat.zero_lt_succ k⟩ (fun _ => false) false, ?_⟩
    rintro ⟨x, y, hne⟩
    apply hne
    unfold AffForm.eval; rw [hz]; rfl
  · have hex : ∃ p : Fin (k + 1), a.mask p = true :=
      Classical.byContradiction (fun hno => hz (funext (fun p => by
        cases hmp : a.mask p
        · rfl
        · exact absurd ⟨p, hmp⟩ hno)))
    rcases hex with ⟨p, hp⟩
    let ψ := substEmb p (fun i => a.mask (skipIdx p i)) (a.bias ^^ false)
    refine ⟨ψ, ?_⟩
    rintro ⟨x, y, hne⟩
    have hx : a.eval (ψ.eval x) = false := by
      dsimp only [ψ, substEmb]
      rw [← AffForm.eval_pullbackSubst]
      exact AffForm.eval_pullbackSubst_fix a p hp false x
    have hy : a.eval (ψ.eval y) = false := by
      dsimp only [ψ, substEmb]
      rw [← AffForm.eval_pullbackSubst]
      exact AffForm.eval_pullbackSubst_fix a p hp false y
    exact hne (hx.trans hy.symm)

/-! ### The 4-Unit Parameter-Space Elimination Step (`param_elim_four_units`) -/

/-- **4-Unit Parameter-Space Gate-Elimination Step:**
    If `f : 𝔽₂^{k+1} → {0, 1}` is non-constant on every codimension-1 affine subspace, and
    admits a `ParamCircuit (k + 1) m0 g0`, then there exists a codimension-1 affine substitution
    `ψ : AffineEmb k (k + 1)` and a `ParamCircuit k m' g'` computing `f ∘ ψ` with
    **`m' + g' + 4 ≤ m0 + g0`**. -/
theorem param_elim_four_units {k : Nat} {f : (Fin (k + 1) → Bool) → Bool}
    (hstep_nc : ∀ ψ : AffineEmb k (k + 1), NonConst (fun z => f (ψ.eval z)))
    (m0 g0 : Nat) (pc0 : ParamCircuit (k + 1) m0 g0) (hcomp0 : pc0.Computes f) :
    ∃ (ψ : AffineEmb k (k + 1)) (m' g' : Nat) (pc' : ParamCircuit k m' g'),
      m' + g' + 4 ≤ m0 + g0 ∧ pc'.Computes (fun z => f (ψ.eval z)) := by
  have hf_nc : NonConst f := by
    let ψ0 := substEmb ⟨0, Nat.zero_lt_succ k⟩ (fun _ => false) false
    rcases hstep_nc ψ0 with ⟨x, y, hne⟩
    exact ⟨ψ0.eval x, ψ0.eval y, hne⟩
  -- Step 1: Choose lexicographically `(m + g, g)`-minimal `ParamCircuit (k + 1) m g` computing `f`!
  rcases exists_min_nat_ps
      (fun s => ∃ m, ∃ g, ∃ pc : ParamCircuit (k + 1) m g, m + g = s ∧ pc.Computes f)
      ⟨m0 + g0, m0, g0, pc0, rfl, hcomp0⟩ with ⟨smin, hsmin_ex, hsmin_min⟩
  have hsmin_le : smin ≤ m0 + g0 := hsmin_min (m0 + g0) ⟨m0, g0, pc0, rfl, hcomp0⟩
  rcases exists_min_nat_ps
      (fun g => ∃ m, ∃ pc : ParamCircuit (k + 1) m g, m + g = smin ∧ pc.Computes f)
      (by rcases hsmin_ex with ⟨m, g, pc, hsum, hc⟩; exact ⟨g, m, pc, hsum, hc⟩) with
    ⟨g, ⟨m, pc, hmg_eq, hcomp⟩, hg_min⟩
  have hno_smaller_sum : ∀ m1 g1 (pc1 : ParamCircuit (k + 1) m1 g1),
      pc1.Computes f → m + g ≤ m1 + g1 := by
    intro m1 g1 pc1 hc1
    rw [hmg_eq]
    exact hsmin_min (m1 + g1) ⟨m1, g1, pc1, rfl, hc1⟩
  have hno_smaller_g : ∀ m1 g1 (pc1 : ParamCircuit (k + 1) m1 g1),
      m1 + g1 = m + g → pc1.Computes f → g ≤ g1 := by
    intro m1 g1 pc1 hsum hc1
    exact hg_min g1 ⟨m1, pc1, hsum.trans hmg_eq, hc1⟩
  -- Property (1): `1 ≤ m`
  have hm_pos : 0 < m := by
    cases m with
    | zero =>
      exfalso; rcases hf_nc with ⟨x, y, hne⟩
      exact hne (by rw [← hcomp x, ← hcomp y]; exact paramCircuit_zero_inputs_const pc x y)
    | succ _ => exact Nat.zero_lt_succ _
  -- Property (2): Every input wire has a nonzero mask
  have hmask_nz : ∀ j : Fin m, (pc.inputs j).mask ≠ zeroVec (k + 1) := by
    intro j hz
    have hconst_j : ∀ y, (pc.inputs j).eval y = (pc.inputs j).bias := fun y => by
      unfold AffForm.eval; rw [hz]
      exact (congrArg ((pc.inputs j).bias ^^ ·) (xorMask_zero y)).trans (bool_xor_false _)
    have hm2 : 2 ≤ m := by
      refine Classical.byContradiction (fun hlt => ?_)
      have hm1 : m = 1 := by omega
      rcases hf_nc with ⟨x, y, hne⟩
      apply hne; rw [← hcomp x, ← hcomp y]
      unfold ParamCircuit.eval; congr 1; funext r
      have hrj : r = j := Fin.ext (by have := r.isLt; have := j.isLt; omega)
      rw [hrj, hconst_j x, hconst_j y]
    cases m with
    | zero => omega
    | succ m' =>
      have hm'_pos : 0 < m' := by omega
      let pc1 := pc.dropConstInput hm'_pos j (pc.inputs j).bias
      have hc1 : pc1.Computes f := fun y =>
        (pc.eval_dropConstInput hm'_pos j (pc.inputs j).bias y (hconst_j y)).trans (hcomp y)
      have hle := hno_smaller_sum m' g pc1 hc1
      omega
  -- Property (3): All input wires have pairwise distinct masks
  have hmask_dist : ∀ j1 j2 : Fin m, j1 ≠ j2 → (pc.inputs j1).mask ≠ (pc.inputs j2).mask := by
    intro j1 j2 hne heqm
    cases m with
    | zero => exact Fin.elim0 j1
    | succ m' =>
      let neg := (pc.inputs j1).bias ^^ (pc.inputs j2).bias
      have hdup : ∀ y, (pc.inputs j2).eval y = Op2.applyNeg neg ((pc.inputs j1).eval y) := by
        intro y; unfold AffForm.eval; rw [heqm]
        dsimp only [neg]
        cases (pc.inputs j1).bias <;> cases (pc.inputs j2).bias <;>
          cases xorMask (pc.inputs j2).mask y <;> rfl
      let pc1 := pc.mergeDupInputs j1 j2 hne neg
      have hc1 : pc1.Computes f := fun y =>
        (pc.eval_mergeDupInputs j1 j2 hne neg y (hdup y)).trans (hcomp y)
      have hle := hno_smaller_sum m' g pc1 hc1
      omega
  -- Property (4): `pc.core` is `Reduced` (all gates live, non-degenerate, distinct operands)
  have hred : pc.core.Reduced := by
    rcases Circuit.exists_reduced_le hm_pos pc.core.eval g pc.core (fun _ => rfl) with
      ⟨g1, hg1_le, c1, hc1_ev, hc1_red⟩
    have hc1_comp : (ParamCircuit.mk pc.inputs c1).Computes f := fun y =>
      (hc1_ev (fun j => (pc.inputs j).eval y)).trans (hcomp y)
    have hle := hno_smaller_sum m g1 ⟨pc.inputs, c1⟩ hc1_comp
    have hg_eq : g1 = g := by omega
    -- Wait: `c1` might differ from `pc.core`, so prove `pc.core.Reduced` directly by contradiction!
    refine ⟨?_, ?_, ?_⟩
    · intro idx
      exact Classical.byContradiction (fun hdead => by
        have hfo0 : pc.core.fanout ⟨m + idx.val, by omega⟩ = 0 := by
          have : ¬ (1 ≤ pc.core.fanout ⟨m + idx.val, by omega⟩) := fun h => hdead (Or.inr h)
          omega
        have hno_gate := (Circuit.fanout_eq_zero_iff pc.core ⟨m + idx.val, by omega⟩).mp hfo0
        have hno_out : ∀ w neg, pc.core.out = OutRef.wire w neg → w.val ≠ m + idx.val := by
          intro w neg hout hw
          have : w = ⟨m + idx.val, by omega⟩ := Fin.ext hw
          rw [this] at hout; exact hdead (Or.inl ⟨neg, hout⟩)
        have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 idx)
        let pc1 : ParamCircuit (k + 1) m (g - 1) :=
          ⟨pc.inputs, pc.core.elimGateConst hm_pos idx false⟩
        have hc1 : pc1.Computes f := fun y =>
          (Circuit.eval_elimDeadGate hm_pos pc.core idx hno_gate hno_out _).trans (hcomp y)
        have := hno_smaller_sum m (g - 1) pc1 hc1; omega)
    · intro idx
      cases hd : (pc.core.gates idx).op.isDegenerate
      · rfl
      · exfalso
        have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 idx)
        rcases Op2.degenerate_classification (pc.core.gates idx).op hd with
          ⟨rc, hrc⟩ | ⟨rneg, hrl⟩ | ⟨rneg, hrr⟩
        · let pc1 : ParamCircuit (k + 1) m (g - 1) :=
            ⟨pc.inputs, pc.core.elimGateConst hm_pos idx rc⟩
          have hc1 : pc1.Computes f := fun y =>
            (Circuit.eval_elimGateConst hm_pos pc.core idx rc _
              (by rw [Circuit.evalWire_gate]; exact hrc _ _)).trans (hcomp y)
          have := hno_smaller_sum m (g - 1) pc1 hc1; omega
        · let pc1 : ParamCircuit (k + 1) m (g - 1) :=
            ⟨pc.inputs, pc.core.elimGateWire idx (pc.core.gates idx).lhs rneg⟩
          have hc1 : pc1.Computes f := fun y =>
            (Circuit.eval_elimGateWire pc.core idx (pc.core.gates idx).lhs rneg _
              (by rw [Circuit.evalWire_gate]; exact hrl _ _)).trans (hcomp y)
          have := hno_smaller_sum m (g - 1) pc1 hc1; omega
        · let pc1 : ParamCircuit (k + 1) m (g - 1) :=
            ⟨pc.inputs, pc.core.elimGateWire idx (pc.core.gates idx).rhs rneg⟩
          have hc1 : pc1.Computes f := fun y =>
            (Circuit.eval_elimGateWire pc.core idx (pc.core.gates idx).rhs rneg _
              (by rw [Circuit.evalWire_gate]; exact hrr _ _)).trans (hcomp y)
          have := hno_smaller_sum m (g - 1) pc1 hc1; omega
    · intro idx hdup
      have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 idx)
      rcases Op2.unary_classification (fun a => (pc.core.gates idx).op.eval a a) with
        ⟨rc, hrc⟩ | ⟨rneg, hrn⟩
      · let pc1 : ParamCircuit (k + 1) m (g - 1) :=
          ⟨pc.inputs, pc.core.elimGateConst hm_pos idx rc⟩
        have hc1 : pc1.Computes f := fun y =>
          (Circuit.eval_elimGateConst hm_pos pc.core idx rc _
            (by rw [Circuit.evalWire_gate]; simp only [hdup]; exact hrc _)).trans (hcomp y)
        have := hno_smaller_sum m (g - 1) pc1 hc1; omega
      · let pc1 : ParamCircuit (k + 1) m (g - 1) :=
          ⟨pc.inputs, pc.core.elimGateWire idx (pc.core.gates idx).lhs rneg⟩
        have hc1 : pc1.Computes f := fun y =>
          (Circuit.eval_elimGateWire pc.core idx (pc.core.gates idx).lhs rneg _
            (by rw [Circuit.evalWire_gate]; simp only [hdup]; exact hrn _)).trans (hcomp y)
        have := hno_smaller_sum m (g - 1) pc1 hc1; omega
  -- Property (5): `pc.core.out` is neither constant nor an input wire; hence `1 ≤ g` and every input has `fanout ≥ 1`
  have hout_not_input : ∀ (j : Fin m) (neg : Bool),
      pc.core.out ≠ OutRef.wire ⟨j.val, by omega⟩ neg := by
    intro j neg hout
    let a : AffForm (k + 1) := ⟨(pc.inputs j).mask, (pc.inputs j).bias ^^ neg⟩
    have hf_aff : ∀ y, f y = a.eval y := fun y => by
      rw [← hcomp y]
      unfold ParamCircuit.eval Circuit.eval
      rw [hout]; dsimp only
      rw [Circuit.evalWire_input]
      unfold AffForm.eval; dsimp only [a]
      cases neg <;> cases (pc.inputs j).bias <;> cases xorMask (pc.inputs j).mask y <;> rfl
    rcases affForm_const_on_hyperplane a with ⟨ψ, hconst⟩
    apply hconst
    rcases hstep_nc ψ with ⟨x, y, hne⟩
    exact ⟨x, y, by dsimp only; rw [← hf_aff, ← hf_aff]; exact hne⟩
  have hinput_fo_pos : ∀ j : Fin m, 1 ≤ pc.core.fanout ⟨j.val, by omega⟩ := by
    intro j
    exact Classical.byContradiction (fun hnot => by
      have hfo0 : pc.core.fanout ⟨j.val, by omega⟩ = 0 := by omega
      have hm2 : 2 ≤ m := by
        refine Classical.byContradiction (fun hlt => ?_)
        have hm1 : m = 1 := by omega
        rcases hf_nc with ⟨x, y, hne⟩
        apply hne; rw [← hcomp x, ← hcomp y]
        unfold ParamCircuit.eval
        have hfx := Circuit.eval_setCoord_of_dead_input pc.core j hfo0 (hout_not_input j)
          (fun r => (pc.inputs r).eval x) false
        have hfy := Circuit.eval_setCoord_of_dead_input pc.core j hfo0 (hout_not_input j)
          (fun r => (pc.inputs r).eval y) false
        rw [← hfx, ← hfy]; congr 1; funext r
        have hrj : r = j := Fin.ext (by have := r.isLt; have := j.isLt; omega)
        subst hrj; simp [setCoord]
      cases m with
      | zero => omega
      | succ m' =>
        have hm'_pos : 0 < m' := by omega
        let pc1 := pc.dropConstInput hm'_pos j false
        have hc1 : pc1.Computes f := fun y =>
          (pc.eval_dropDeadInput hm'_pos j hfo0 (hout_not_input j) y).trans (hcomp y)
        have := hno_smaller_sum m' g pc1 hc1; omega)
  have hg_pos : 0 < g := by
    cases g with
    | zero =>
      exfalso
      cases hout : pc.core.out with
      | const b =>
        rcases hf_nc with ⟨x, y, hne⟩
        apply hne; rw [← hcomp x, ← hcomp y]
        unfold ParamCircuit.eval Circuit.eval; rw [hout]
      | wire w neg =>
        have hwlt : w.val < m := by have := w.isLt; omega
        exact hout_not_input ⟨w.val, hwlt⟩ neg hout
    | succ _ => exact Nat.zero_lt_succ _
  -- Property (6): Gate `0` (`G0`) MUST be nonlinear (if XOR, `absorbTopXor` keeps `m + g` and drops `g`!)
  let idx0 : Fin g := ⟨0, hg_pos⟩
  have hG0_not_xor : (pc.core.gates idx0).op.isXor = false := by
    cases hxor : (pc.core.gates idx0).op.isXor
    · rfl
    · exfalso
      cases g with
      | zero => omega
      | succ g' =>
        let pc1 : ParamCircuit (k + 1) (m + 1) g' := pc.absorbTopXor
        have hc1 : pc1.Computes f := fun y => (pc.eval_absorbTopXor hxor y).trans (hcomp y)
        have hle := hno_smaller_g (m + 1) g' pc1 (by omega) hc1
        omega
  have hG0_nl : (pc.core.gates idx0).op.isNonlinear = true :=
    Op2.not_deg_not_xor_isNonlinear _ (hred.nondeg idx0) hG0_not_xor
  -- Extract the two distinct input wires `i1 ≠ i2 : Fin m` of gate `0`
  let i1 : Fin m := ⟨(pc.core.gates idx0).lhs.val, by have := (pc.core.gates idx0).lhs.isLt; omega⟩
  let i2 : Fin m := ⟨(pc.core.gates idx0).rhs.val, by have := (pc.core.gates idx0).rhs.isLt; omega⟩
  have hi12 : i1 ≠ i2 := fun h => hred.distinct_ops idx0 (Fin.ext (congrArg Fin.val h))
  -- Choose `i_fix` and `i_other` so that either `2 ≤ fanout i_fix` or `fanout i_fix = 1 ∧ fanout i_other = 1`,
  -- together with canalizing values `(c_fix, v0)` for `G0`!
  have hchoice : ∃ (i_fix i_other : Fin m) (c_fix v0 : Bool),
      i_fix ≠ i_other ∧
      ((pc.core.gates idx0).lhs.val = i_fix.val ∧ (pc.core.gates idx0).rhs.val = i_other.val ∨
       (pc.core.gates idx0).lhs.val = i_other.val ∧ (pc.core.gates idx0).rhs.val = i_fix.val) ∧
      (∀ x : Fin m → Bool, x i_fix = c_fix →
        pc.core.evalWire x ⟨m + 0, by omega⟩ = v0) ∧
      (2 ≤ pc.core.fanout ⟨i_fix.val, by omega⟩ ∨
        (pc.core.fanout ⟨i_fix.val, by omega⟩ = 1 ∧ pc.core.fanout ⟨i_other.val, by omega⟩ = 1)) := by
    by_cases hswap : pc.core.fanout ⟨i1.val, by omega⟩ = 1 ∧ 2 ≤ pc.core.fanout ⟨i2.val, by omega⟩
    · rcases Op2.nonlinear_canalize_right (pc.core.gates idx0).op hG0_nl with ⟨c_fix, v0, hcan⟩
      refine ⟨i2, i1, c_fix, v0, hi12.symm, Or.inr ⟨rfl, rfl⟩, ?_, Or.inl hswap.2⟩
      intro x hxf
      have hgt := Circuit.evalWire_gate pc.core x idx0
      dsimp only [idx0, Circuit.castWire] at hgt
      have hrl : (pc.core.gates idx0).rhs.val < m := by
        have := (pc.core.gates idx0).rhs.isLt; dsimp only [idx0] at this; omega
      rw [hgt, Circuit.evalWire_input_of_lt pc.core x ⟨(pc.core.gates idx0).rhs.val, by omega⟩ hrl]
      have heq : (⟨(pc.core.gates idx0).rhs.val, hrl⟩ : Fin m) = i2 := rfl
      rw [heq, hxf]; exact hcan _
    · rcases Op2.nonlinear_canalize_left (pc.core.gates idx0).op hG0_nl with ⟨c_fix, v0, hcan⟩
      refine ⟨i1, i2, c_fix, v0, hi12, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
      · intro x hxf
        have hgt := Circuit.evalWire_gate pc.core x idx0
        dsimp only [idx0, Circuit.castWire] at hgt
        have hll : (pc.core.gates idx0).lhs.val < m := by
          have := (pc.core.gates idx0).lhs.isLt; dsimp only [idx0] at this; omega
        rw [hgt, Circuit.evalWire_input_of_lt pc.core x ⟨(pc.core.gates idx0).lhs.val, by omega⟩ hll]
        have heq : (⟨(pc.core.gates idx0).lhs.val, hll⟩ : Fin m) = i1 := rfl
        rw [heq, hxf]; exact hcan _
      · have hfo1 := hinput_fo_pos i1
        have hfo2 := hinput_fo_pos i2
        by_cases h2 : 2 ≤ pc.core.fanout ⟨i1.val, by omega⟩
        · exact Or.inl h2
        · right; constructor
          · omega
          · have hnot2 : ¬ (2 ≤ pc.core.fanout ⟨i2.val, by omega⟩) := fun h => hswap ⟨by omega, h⟩
            omega
  rcases hchoice with ⟨i_fix, i_other, c_fix, v0, hne_io, hG0_pins, hG0_can, hfo_cases⟩
  -- Construct the codimension-1 affine substitution `ψ` fixing `(inputs i_fix).eval (ψ.eval z) = c_fix`!
  have hp_ex : ∃ p : Fin (k + 1), (pc.inputs i_fix).mask p = true :=
    Classical.byContradiction (fun hno => hmask_nz i_fix (funext (fun p => by
      cases hmp : (pc.inputs i_fix).mask p
      · rfl
      · exact absurd ⟨p, hmp⟩ hno)))
  rcases hp_ex with ⟨p, hp⟩
  let smask : Fin k → Bool := fun i => (pc.inputs i_fix).mask (skipIdx p i)
  let sb : Bool := (pc.inputs i_fix).bias ^^ c_fix
  let ψ : AffineEmb k (k + 1) := substEmb p smask sb
  let f' : (Fin k → Bool) → Bool := fun z => f (ψ.eval z)
  have hf'_nc : NonConst f' := hstep_nc ψ
  let pc1 : ParamCircuit k m g := pc.pullbackSubst p smask sb
  have hpc1_comp : pc1.Computes f' := fun z =>
    (pc.eval_pullbackSubst p smask sb z).trans (hcomp (ψ.eval z))
  have hfix_val : ∀ z, (pc1.inputs i_fix).eval z = c_fix := fun z =>
    AffForm.eval_pullbackSubst_fix (pc.inputs i_fix) p hp c_fix z
  -- Gate `0` cannot be `pc.core.out` (since `f'` is non-constant!), so it has a consumer `q > 0`!
  have hG0_not_out : ∀ neg, pc.core.out ≠ OutRef.wire ⟨m + 0, by omega⟩ neg := by
    intro neg hout
    rcases hf'_nc with ⟨z1, z2, hne⟩
    apply hne; rw [← hpc1_comp z1, ← hpc1_comp z2]
    change pc.core.eval (fun j => (pc1.inputs j).eval z1) =
           pc.core.eval (fun j => (pc1.inputs j).eval z2)
    unfold Circuit.eval
    rw [hout]; dsimp only
    rw [hG0_can _ (hfix_val z1), hG0_can _ (hfix_val z2)]
  have hG0_fo_pos : 1 ≤ pc.core.fanout ⟨m + 0, by omega⟩ := by
    rcases hred.live idx0 with ⟨neg, hout⟩ | hfo
    · exact absurd hout (hG0_not_out neg)
    · exact hfo
  rcases (Circuit.fanout_pos_iff pc.core ⟨m + 0, by omega⟩).mp hG0_fo_pos with ⟨q, hq_reads⟩
  simp only at hq_reads
  have hq_gt : 0 < q.val := by
    rcases hq_reads with hl | hr
    · have := (pc.core.gates q).lhs.isLt; omega
    · have := (pc.core.gates q).rhs.isLt; omega
  have hq_ne : q ≠ idx0 := fun h => by have := congrArg Fin.val h; dsimp [idx0] at this; omega
  -- Split into Case B (`2 ≤ fanout i_fix`) and Case A (`fanout i_fix = 1 ∧ fanout i_other = 1`)!
  rcases hfo_cases with hfo_ge2 | ⟨hfo_fix1, hfo_other1⟩
  · -- **CASE B (`2 ≤ fanout i_fix`):** drop `i_fix` (`m → m - 1`) and eliminate 3 gates (`g → g - 3`)!
    have hm2 : 2 ≤ m := by
      have h1 := i_fix.isLt; have h2 := i_other.isLt
      have hv : i_fix.val ≠ i_other.val := fun h => hne_io (Fin.ext h)
      omega
    cases m with
    | zero => omega
    | succ m1 =>
      have hm1_pos : 0 < m1 := by omega
      -- Step B1: Drop constant input `i_fix` via `restrictPrimary` (`m1 + 1 → m1`, `g` gates unchanged!)
      let in1 : Fin m1 → AffForm k := fun i => pc1.inputs (skipIdx i_fix i)
      let c1 : Circuit m1 g := pc.core.restrictPrimary hm1_pos i_fix c_fix
      have hc1_comp : (ParamCircuit.mk in1 c1).Computes f' := fun z =>
        (pc1.eval_dropConstInput hm1_pos i_fix c_fix z (hfix_val z)).trans (hpc1_comp z)
      -- Gate `0` in `c1` evaluates identically to `v0`!
      have hc1_G0_val : ∀ x : Fin m1 → Bool, c1.evalWire x ⟨m1 + 0, by omega⟩ = v0 := by
        intro x
        have hneq : ((m1 + 1) + 0) ≠ i_fix.val := by have := i_fix.isLt; omega
        have hdw : Circuit.dropPrimaryWire i_fix (⟨(m1 + 1) + 0, by omega⟩ : Fin ((m1 + 1) + g)) hneq =
            ⟨m1 + 0, by omega⟩ := by
          unfold Circuit.dropPrimaryWire
          have hnotlt : ¬ ((m1 + 1) + 0 < m1 + 1) := by omega
          simp only [hnotlt, ↓reduceDIte]; apply Fin.ext; simp
        rw [← hdw, Circuit.evalWire_restrictPrimary]
        apply hG0_can
        rw [substMap_p, xorMask_zero, bool_xor_false]
      -- Find a second gate `h ≠ 0` reading `i_fix` in `pc.core`!
      rcases Circuit.fanout_ge_two_two_gates pc.core hred.distinct_ops ⟨i_fix.val, by omega⟩ hfo_ge2 with
        ⟨h1, h2, hh12, hh1_r, hh2_r⟩
      simp only at hh1_r hh2_r
      have hex_h : ∃ h : Fin g, h ≠ idx0 ∧
          ((pc.core.gates h).lhs.val = i_fix.val ∨ (pc.core.gates h).rhs.val = i_fix.val) := by
        by_cases h10 : h1 = idx0
        · exact ⟨h2, fun h => hh12 (h10.trans h.symm), hh2_r⟩
        · exact ⟨h1, h10, hh1_r⟩
      rcases hex_h with ⟨h, hh_ne, hh_reads⟩
      -- Gate `h` is degenerate in `c1`!
      have hh_deg_c1 : (c1.gates h).op.isDegenerate = true := by
        dsimp only [c1]; rw [Circuit.gates_restrictPrimary]
        by_cases hl : (pc.core.gates h).lhs.val = i_fix.val <;>
        by_cases hr : (pc.core.gates h).rhs.val = i_fix.val
        · simp only [hl, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ c_fix
        · simp only [hl, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixLeftOp _ c_fix
        · simp only [hl, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ c_fix
        · rcases hh_reads with h' | h'
          · exact absurd h' hl
          · exact absurd h' hr
      -- Gate `q` reads wire `m1 + 0` in `c1`!
      have hq_reads_c1 : (c1.gates q).lhs.val = m1 + 0 ∨ (c1.gates q).rhs.val = m1 + 0 := by
        dsimp only [c1]; rw [Circuit.gates_restrictPrimary]
        rcases hq_reads with hl | hr
        · left
          have hne_l : (pc.core.gates q).lhs.val ≠ i_fix.val := by have := i_fix.isLt; omega
          simp only [hne_l, ↓reduceDIte]
          unfold Circuit.dropPrimaryWire
          have hnotlt : ¬ ((pc.core.gates q).lhs.val < m1 + 1) := by omega
          simp only [hnotlt, ↓reduceDIte]; omega
        · right
          have hne_r : (pc.core.gates q).rhs.val ≠ i_fix.val := by have := i_fix.isLt; omega
          simp only [hne_r, ↓reduceDIte]
          unfold Circuit.dropPrimaryWire
          have hnotlt : ¬ ((pc.core.gates q).rhs.val < m1 + 1) := by omega
          simp only [hnotlt, ↓reduceDIte]; omega
      -- Step B2: Delete gate `0` from `c1` via `elimGateConst hm1_pos idx0 v0` (`g → g - 1`)!
      let c2 : Circuit m1 (g - 1) := c1.elimGateConst hm1_pos idx0 v0
      have hc2_comp : (ParamCircuit.mk in1 c2).Computes f' := fun z =>
        (Circuit.eval_elimGateConst hm1_pos c1 idx0 v0 _ (hc1_G0_val _)).trans (hc1_comp z)
      let q' : Fin (g - 1) := Circuit.shiftGate idx0 q hq_ne
      let h' : Fin (g - 1) := Circuit.shiftGate idx0 h hh_ne
      have hq'_deg : (c2.gates q').op.isDegenerate = true :=
        Circuit.elimGateConst_makes_consumer_deg hm1_pos c1 idx0 q hq_ne hq_reads_c1 v0
      have hh'_deg : (c2.gates h').op.isDegenerate = true :=
        Circuit.elimGate_preserves_deg c1 idx0 (Circuit.WireRep.const v0 hm1_pos) h hh_ne hh_deg_c1
      have hD0 : Circuit.ClosedDeadBelow c2 0 [] :=
        ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      by_cases hhq : h = q
      · -- **Subcase B2 (`h = q`):** `q` reads BOTH `i_fix` and `G0`, so `q'` is CONSTANT `v1` in `c2`!
        subst h
        have hq'_const : ∃ v1 : Bool, (c2.gates q').op = Op2.const v1 := by
          have hq'_val : q'.val = q.val - 1 := by
            unfold q' Circuit.shiftGate
            have hnotlt : ¬ (q.val < idx0.val) := by dsimp [idx0]; omega
            simp only [hnotlt, ↓reduceDIte]
          have hnotlt' : ¬ (q'.val < idx0.val) := by dsimp [idx0]; omega
          have hqeq : (⟨q'.val + 1, by omega⟩ : Fin g) = q := Fin.ext (by dsimp; omega)
          have hcg : c2.gates q' =
              Circuit.rewriteGate (Nat.zero_le _) (Circuit.WireRep.const v0 hm1_pos)
                (c1.gates ⟨q'.val + 1, by omega⟩) :=
            Circuit.gates_elimGate_ge c1 idx0 (Circuit.WireRep.const v0 hm1_pos) q' hnotlt'
          let uq : Fin g := ⟨q'.val + 1, by omega⟩
          have huq : uq = q := hqeq
          have hl_eq : (pc.core.gates uq).lhs.val = (pc.core.gates q).lhs.val :=
            congrArg (fun u => (pc.core.gates u).lhs.val) huq
          have hr_eq : (pc.core.gates uq).rhs.val = (pc.core.gates q).rhs.val :=
            congrArg (fun u => (pc.core.gates u).rhs.val) huq
          have hne_i_m : i_fix.val ≠ (m1 + 1) + 0 := by have := i_fix.isLt; omega
          rcases hh_reads with hli | hri
          · have hrm : (pc.core.gates q).rhs.val = (m1 + 1) + 0 := by
              rcases hq_reads with hlm | hrm
              · exact absurd (hli.symm.trans hlm) hne_i_m
              · exact hrm
            have hli' : (pc.core.gates uq).lhs.val = i_fix.val := hl_eq.trans hli
            have hrm' : (pc.core.gates uq).rhs.val = (m1 + 1) + 0 := hr_eq.trans hrm
            have hnr' : (pc.core.gates uq).rhs.val ≠ i_fix.val := by omega
            have hop1 : (c1.gates uq).op = (pc.core.gates uq).op.fixLeftOp c_fix := by
              dsimp only [c1]; rw [Circuit.gates_restrictPrimary]
              simp only [hli', hnr', ↓reduceDIte]
            have hl1 : (c1.gates uq).lhs.val = 0 := by
              dsimp only [c1]; rw [Circuit.gates_restrictPrimary]
              simp only [hli', ↓reduceDIte]
            have hr1 : (c1.gates uq).rhs.val = m1 + idx0.val := by
              dsimp only [c1]; rw [Circuit.gates_restrictPrimary]
              simp only [hli', hnr', ↓reduceDIte]
              unfold Circuit.dropPrimaryWire
              have hnotlt : ¬ ((pc.core.gates uq).rhs.val < m1 + 1) := by omega
              simp only [hnotlt, ↓reduceDIte, idx0]; omega
            refine ⟨(pc.core.gates uq).op.eval c_fix v0, ?_⟩
            rw [hcg]
            exact Circuit.rewriteGate_fixLeft_const hm1_pos (Nat.zero_le _) v0 c_fix
              (pc.core.gates uq).op (c1.gates uq) hop1 hl1 hr1
          · have hlm : (pc.core.gates q).lhs.val = (m1 + 1) + 0 := by
              rcases hq_reads with hlm | hrm
              · exact hlm
              · exact absurd (hri.symm.trans hrm) hne_i_m
            have hri' : (pc.core.gates uq).rhs.val = i_fix.val := hr_eq.trans hri
            have hlm' : (pc.core.gates uq).lhs.val = (m1 + 1) + 0 := hl_eq.trans hlm
            have hnl' : (pc.core.gates uq).lhs.val ≠ i_fix.val := by omega
            have hop1 : (c1.gates uq).op = (pc.core.gates uq).op.fixRightOp c_fix := by
              dsimp only [c1]; rw [Circuit.gates_restrictPrimary]
              simp only [hnl', hri', ↓reduceDIte]
            have hl1 : (c1.gates uq).lhs.val = m1 + idx0.val := by
              dsimp only [c1]; rw [Circuit.gates_restrictPrimary]
              simp only [hnl', ↓reduceDIte]
              unfold Circuit.dropPrimaryWire
              have hnotlt : ¬ ((pc.core.gates uq).lhs.val < m1 + 1) := by omega
              simp only [hnotlt, ↓reduceDIte, idx0]; omega
            have hr1 : (c1.gates uq).rhs.val = 0 := by
              dsimp only [c1]; rw [Circuit.gates_restrictPrimary]
              simp only [hnl', hri', ↓reduceDIte]
            refine ⟨(pc.core.gates uq).op.eval v0 c_fix, ?_⟩
            rw [hcg]
            exact Circuit.rewriteGate_fixRight_const hm1_pos (Nat.zero_le _) v0 c_fix
              (pc.core.gates uq).op (c1.gates uq) hop1 hl1 hr1
        rcases hq'_const with ⟨v1, hq'_op⟩
        have hc2_q'_val : ∀ x : Fin m1 → Bool, c2.evalWire x ⟨m1 + q'.val, by omega⟩ = v1 := by
          intro x; rw [Circuit.evalWire_gate, hq'_op, Op2.eval_const]
        -- `q` cannot be `pc.core.out` (otherwise `c2.out = q'`, making `f'` constant `applyNeg neg v1`!)
        have hq_not_out : ∀ neg, pc.core.out ≠ OutRef.wire ⟨(m1 + 1) + q.val, by omega⟩ neg := by
          intro neg hout
          have hc1_out : c1.out = OutRef.wire ⟨m1 + q.val, by omega⟩ neg := by
            dsimp only [c1]; rw [Circuit.out_restrictPrimary, hout]
            have hne_q : (m1 + 1) + q.val ≠ i_fix.val := by have := i_fix.isLt; omega
            simp only [hne_q, ↓reduceDIte]
            congr 1; unfold Circuit.dropPrimaryWire
            have hnotlt : ¬ ((m1 + 1) + q.val < m1 + 1) := by omega
            simp only [hnotlt, ↓reduceDIte]; apply Fin.ext; simp
          have hc2_out : c2.out = OutRef.wire ⟨m1 + q'.val, by omega⟩ neg := by
            dsimp only [c2, Circuit.elimGateConst]; rw [Circuit.out_elimGate, hc1_out]
            have hne0 : m1 + q.val ≠ m1 + idx0.val := by dsimp [idx0]; omega
            simp only [hne0, ↓reduceDIte]
            congr 1; unfold Circuit.shiftDown q' Circuit.shiftGate
            have hnotlt : ¬ (m1 + q.val < m1 + idx0.val) := by dsimp [idx0]; omega
            have hnotlt2 : ¬ (q.val < idx0.val) := by dsimp [idx0]; omega
            simp only [hnotlt, hnotlt2, ↓reduceDIte]; apply Fin.ext; dsimp; omega
          rcases hf'_nc with ⟨z1, z2, hne⟩
          apply hne; rw [← hc2_comp z1, ← hc2_comp z2]
          change c2.eval (fun j => (in1 j).eval z1) = c2.eval (fun j => (in1 j).eval z2)
          unfold Circuit.eval
          rw [hc2_out]; dsimp only
          rw [hc2_q'_val, hc2_q'_val]
        -- Hence `q` has a consumer gate `s > q > 0` in `pc.core`!
        have hq_fo_pos : 1 ≤ pc.core.fanout ⟨(m1 + 1) + q.val, by omega⟩ := by
          rcases hred.live q with ⟨neg, hout⟩ | hfo
          · exact absurd hout (hq_not_out neg)
          · exact hfo
        rcases (Circuit.fanout_pos_iff pc.core ⟨(m1 + 1) + q.val, by omega⟩).mp hq_fo_pos with ⟨s, hs_reads⟩
        simp only at hs_reads
        have hs_gt : q.val < s.val := by
          rcases hs_reads with hl | hr
          · have := (pc.core.gates s).lhs.isLt; omega
          · have := (pc.core.gates s).rhs.isLt; omega
        have hs_ne0 : s ≠ idx0 := fun h => by have := congrArg Fin.val h; dsimp [idx0] at this; omega
        -- `s` reads `m1 + q.val` in `c1`, and `s' := shiftGate 0 s` reads `m1 + q'.val` in `c2`!
        let s' : Fin (g - 1) := Circuit.shiftGate idx0 s hs_ne0
        have hs'_ne : s' ≠ q' := fun h => by
          have := Circuit.shiftGate_inj idx0 s q hs_ne0 hq_ne h; subst this; omega
        have hs'_reads_c2 : (c2.gates s').lhs.val = m1 + q'.val ∨ (c2.gates s').rhs.val = m1 + q'.val := by
          have hs'_val : s'.val = s.val - 1 := by
            unfold s' Circuit.shiftGate
            simp only [show ¬ (s.val < idx0.val) by dsimp [idx0]; omega, ↓reduceDIte]
          have hq'_val : q'.val = q.val - 1 := by
            unfold q' Circuit.shiftGate
            simp only [show ¬ (q.val < idx0.val) by dsimp [idx0]; omega, ↓reduceDIte]
          have hnotlt : ¬ (s'.val < idx0.val) := by dsimp [idx0]; omega
          dsimp only [c2, Circuit.elimGateConst]
          rw [Circuit.gates_elimGate_ge c1 idx0 (Circuit.WireRep.const v0 hm1_pos) s' hnotlt]
          have hseq : (⟨s'.val + 1, by omega⟩ : Fin g) = s := Fin.ext (by dsimp; omega)
          have hreads_c1 : (c1.gates ⟨s'.val + 1, by omega⟩).lhs.val = m1 + q.val ∨
                           (c1.gates ⟨s'.val + 1, by omega⟩).rhs.val = m1 + q.val := by
            have hl_eq : (pc.core.gates ⟨s'.val + 1, by omega⟩).lhs.val = (pc.core.gates s).lhs.val :=
              congrArg (fun u => (pc.core.gates u).lhs.val) hseq
            have hr_eq : (pc.core.gates ⟨s'.val + 1, by omega⟩).rhs.val = (pc.core.gates s).rhs.val :=
              congrArg (fun u => (pc.core.gates u).rhs.val) hseq
            dsimp only [c1]; rw [Circuit.gates_restrictPrimary]
            rcases hs_reads with hl | hr
            · left
              have hl' : (pc.core.gates ⟨s'.val + 1, by omega⟩).lhs.val = (m1 + 1) + q.val := hl_eq.trans hl
              have hne_l : (pc.core.gates ⟨s'.val + 1, by omega⟩).lhs.val ≠ i_fix.val := by
                have := i_fix.isLt; omega
              simp only [hne_l, ↓reduceDIte]
              unfold Circuit.dropPrimaryWire
              simp only [show ¬ ((pc.core.gates ⟨s'.val + 1, by omega⟩).lhs.val < m1 + 1) by omega, ↓reduceDIte]
              omega
            · right
              have hr' : (pc.core.gates ⟨s'.val + 1, by omega⟩).rhs.val = (m1 + 1) + q.val := hr_eq.trans hr
              have hne_r : (pc.core.gates ⟨s'.val + 1, by omega⟩).rhs.val ≠ i_fix.val := by
                have := i_fix.isLt; omega
              simp only [hne_r, ↓reduceDIte]
              unfold Circuit.dropPrimaryWire
              simp only [show ¬ ((pc.core.gates ⟨s'.val + 1, by omega⟩).rhs.val < m1 + 1) by omega, ↓reduceDIte]
              omega
          rw [hq'_val]
          exact Circuit.rewriteGate_shifts_gt_wire hm1_pos (by dsimp [idx0]; omega) v0 _
            (by dsimp [idx0]; omega) hreads_c1
        -- Delete `q'` from `c2`, making `s''` degenerate, and delete `s''`!
        let c3 : Circuit m1 (g - 1 - 1) := c2.elimGateConst hm1_pos q' v1
        have hc3_comp : (ParamCircuit.mk in1 c3).Computes f' := fun z =>
          (Circuit.eval_elimGateConst hm1_pos c2 q' v1 _ (hc2_q'_val _)).trans (hc2_comp z)
        let s'' : Fin (g - 1 - 1) := Circuit.shiftGate q' s' hs'_ne
        have hs''_deg : (c3.gates s'').op.isDegenerate = true :=
          Circuit.elimGateConst_makes_consumer_deg hm1_pos c2 q' s' hs'_ne hs'_reads_c2 v1
        have hD3 : Circuit.ClosedDeadBelow c3 0 [] :=
          ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
        rcases Circuit.elimDegenerate_at hm1_pos c3 s'' hs''_deg 0 [] hD3 (Nat.zero_le _) with
          ⟨c4, _, hc4_ev, _, _, _⟩
        have hg3 : 3 ≤ g := by have := s.isLt; omega
        refine ⟨ψ, m1, g - 1 - 1 - 1, ⟨in1, c4⟩, by omega, fun z => (hc4_ev _).trans (hc3_comp z)⟩
      · -- **Subcase B1 (`h ≠ q`):** delete BOTH degenerate gates `h' ≠ q'` in `c2`!
        have hhq' : h' ≠ q' := fun heq => hhq (Circuit.shiftGate_inj idx0 h q hh_ne hq_ne heq)
        rcases Circuit.elimTwoDegenerate hm1_pos c2 h' q' hhq' hh'_deg hq'_deg 0 [] hD0
            (Nat.zero_le _) (Nat.zero_le _) with ⟨g3, c3, _, hg3_eq, hc3_ev, _, _⟩
        refine ⟨ψ, m1, g3, ⟨in1, c3⟩, by omega, fun z => (hc3_ev _).trans (hc2_comp z)⟩
  · -- **CASE A (`fanout i_fix = 1 ∧ fanout i_other = 1`):**
    -- Replace `inputs i_other` by `AffForm.const false` (semantically identical once `x i_fix = c_fix`!),
    -- eliminate `G0` and its consumer `q` (`g → g - 2`), then drop BOTH constant inputs (`m → m - 2`)!
    rcases Circuit.fanout_eq_one_unique pc.core ⟨i_other.val, by omega⟩ hfo_other1 with
      ⟨ko, _, _, _, hko_uniq⟩
    have hko_eq0 : idx0 = ko := hko_uniq idx0 (by
      rcases hG0_pins with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact Or.inr hr
      · exact Or.inl hl)
    have hother_only0 : ∀ j : Fin g, j ≠ idx0 →
        (pc.core.gates j).lhs.val ≠ i_other.val ∧ (pc.core.gates j).rhs.val ≠ i_other.val := by
      intro j hj
      exact ⟨fun hl => hj ((hko_uniq j (Or.inl hl)).trans hko_eq0.symm),
             fun hr => hj ((hko_uniq j (Or.inr hr)).trans hko_eq0.symm)⟩
    have hignore_other : ∀ (x : Fin m → Bool), x i_fix = c_fix →
        pc.core.eval (setCoord x i_other false) = pc.core.eval x := by
      intro x hxf
      have hxf' : setCoord x i_other false i_fix = c_fix := by
        simp [setCoord, hne_io, hxf]
      have hwire : ∀ n0 (w : Fin (m + g)), w.val = n0 → w.val ≠ i_other.val →
          pc.core.evalWire (setCoord x i_other false) w = pc.core.evalWire x w := by
        intro n0
        refine Nat.strongRecOn n0 (fun n0 ih w hwn hwne => ?_)
        by_cases hlt : w.val < m
        · rw [Circuit.evalWire_input_of_lt _ _ w hlt, Circuit.evalWire_input_of_lt _ _ w hlt]
          have hne_w : (⟨w.val, hlt⟩ : Fin m) ≠ i_other := fun h => hwne (congrArg Fin.val h)
          simp [setCoord, hne_w]
        · let j : Fin g := ⟨w.val - m, by omega⟩
          have hw_eq : w = ⟨m + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          by_cases hj0 : j = idx0
          · have hw0 : w = ⟨m + 0, by omega⟩ := Fin.ext (by
              have hjv := congrArg Fin.val hj0; dsimp [j, idx0] at hw_eq hjv ⊢; omega)
            rw [hw0, hG0_can _ hxf', hG0_can _ hxf]
          · rw [hw_eq, Circuit.evalWire_gate, Circuit.evalWire_gate]
            have ⟨hl_ne, hr_ne⟩ := hother_only0 j hj0
            have hwl_lt : (Circuit.castWire j.isLt (pc.core.gates j).lhs).val < n0 := by
              have := (pc.core.gates j).lhs.isLt; dsimp [Circuit.castWire, j]; omega
            have hwr_lt : (Circuit.castWire j.isLt (pc.core.gates j).rhs).val < n0 := by
              have := (pc.core.gates j).rhs.isLt; dsimp [Circuit.castWire, j]; omega
            rw [ih _ hwl_lt _ rfl hl_ne, ih _ hwr_lt _ rfl hr_ne]
      unfold Circuit.eval
      cases hco : pc.core.out with
      | const b => rfl
      | wire w neg =>
        dsimp only
        have hwne : w.val ≠ i_other.val := fun heq => by
          have : w = ⟨i_other.val, by omega⟩ := Fin.ext heq
          rw [this] at hco
          exact hout_not_input i_other neg hco
        rw [hwire w.val w rfl hwne]
    let in_c2 : Fin m → AffForm k := fun r => if r = i_other then AffForm.const false else pc1.inputs r
    have hin_c2_fix : ∀ z, (in_c2 i_fix).eval z = c_fix := fun z => by
      dsimp only [in_c2]; simp only [hne_io, ↓reduceIte]; exact hfix_val z
    have hin_c2_other : ∀ z, (in_c2 i_other).eval z = false := fun z => by
      dsimp only [in_c2]; simp only [↓reduceIte, AffForm.eval_const]
    have hpc_c2_comp : (ParamCircuit.mk in_c2 pc.core).Computes f' := fun z => by
      unfold ParamCircuit.eval
      have hsc : (fun r => (in_c2 r).eval z) = setCoord (fun r => (pc1.inputs r).eval z) i_other false := by
        funext r
        by_cases hr : r = i_other
        · subst hr; simp [in_c2, setCoord]
        · simp [in_c2, setCoord, hr]
      rw [hsc, hignore_other _ (hfix_val z)]
      exact hpc1_comp z
    -- Delete gate `0` (`G0`) via `elimGateConst`, then delete its degenerate consumer `q'`!
    let c1 : Circuit m (g - 1) := pc.core.elimGateConst hm_pos idx0 v0
    have hc1_comp : (ParamCircuit.mk in_c2 c1).Computes f' := fun z =>
      (Circuit.eval_elimGateConst hm_pos pc.core idx0 v0 _ (hG0_can _ (hin_c2_fix z))).trans
        (hpc_c2_comp z)
    let q' : Fin (g - 1) := Circuit.shiftGate idx0 q hq_ne
    have hq'_deg : (c1.gates q').op.isDegenerate = true :=
      Circuit.elimGateConst_makes_consumer_deg hm_pos pc.core idx0 q hq_ne hq_reads v0
    have hD0 : Circuit.ClosedDeadBelow c1 0 [] :=
      ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
    rcases Circuit.elimDegenerate_at hm_pos c1 q' hq'_deg 0 [] hD0 (Nat.zero_le _) with
      ⟨c2, _, hc2_ev, _, _, _⟩
    have hc2_comp : (ParamCircuit.mk in_c2 c2).Computes f' := fun z =>
      (hc2_ev _).trans (hc1_comp z)
    -- Since `f'` is non-constant and two distinct inputs `i_fix ≠ i_other` are constant, `3 ≤ m`!
    have hm3 : 3 ≤ m := by
      refine Classical.byContradiction (fun hlt => ?_)
      have h1 := i_fix.isLt; have h2 := i_other.isLt
      have hv : i_fix.val ≠ i_other.val := fun h => hne_io (Fin.ext h)
      have hm2 : m = 2 := by omega
      rcases hf'_nc with ⟨z1, z2, hne⟩
      apply hne; rw [← hc2_comp z1, ← hc2_comp z2]
      unfold ParamCircuit.eval; congr 1; funext r
      have hr : r = i_fix ∨ r = i_other := by
        have := r.isLt
        by_cases hrf : r.val = i_fix.val
        · exact Or.inl (Fin.ext hrf)
        · exact Or.inr (Fin.ext (by omega))
      rcases hr with rfl | rfl
      · rw [hin_c2_fix z1, hin_c2_fix z2]
      · rw [hin_c2_other z1, hin_c2_other z2]
    -- Drop BOTH constant inputs `i_fix` and `i_other`!
    have hg2 : 2 ≤ g := by have := q.isLt; omega
    cases m with
    | zero => omega
    | succ m1 =>
      cases m1 with
      | zero => omega
      | succ m2 =>
        have hm1_pos : 0 < m2 + 1 := Nat.zero_lt_succ m2
        have hm2_pos : 0 < m2 := by omega
        let pc_a : ParamCircuit k (m2 + 1) (g - 1 - 1) :=
          (ParamCircuit.mk in_c2 c2).dropConstInput hm1_pos i_fix c_fix
        have hpc_a : pc_a.Computes f' := fun z =>
          (ParamCircuit.eval_dropConstInput hm1_pos ⟨in_c2, c2⟩ i_fix c_fix z (hin_c2_fix z)).trans
            (hc2_comp z)
        let i_other' : Fin (m2 + 1) := unskipIdx i_fix i_other hne_io.symm
        have hi_other'_const : ∀ z, (pc_a.inputs i_other').eval z = false := fun z => by
          dsimp only [pc_a, ParamCircuit.dropConstInput, i_other']
          rw [skipIdx_unskipIdx]
          exact hin_c2_other z
        let pc_b : ParamCircuit k m2 (g - 1 - 1) := pc_a.dropConstInput hm2_pos i_other' false
        have hpc_b : pc_b.Computes f' := fun z =>
          (pc_a.eval_dropConstInput hm2_pos i_other' false z (hi_other'_const z)).trans (hpc_a z)
        exact ⟨ψ, m2, g - 1 - 1, pc_b, by omega, hpc_b⟩

/-! ### Main Lower Bound Theorems (`3n - 4d + 1` and `3n - 2d - 1`) -/

private theorem param_potential_affine_disperser :
    ∀ (r n d : Nat), n = d + r →
      ∀ (f : (Fin n → Bool) → Bool), AffineDisperser d f →
      ∀ (m g : Nat) (pc : ParamCircuit n m g), pc.Computes f →
        4 * r + 1 ≤ m + g := by
  intro r
  induction r with
  | zero =>
    intro n d hnd f hD m g pc hcomp
    have hnc : NonConst f := nonConst_of_affineDisperser_le (by omega) hD
    have hm1 : 1 ≤ m := by
      cases m with
      | zero =>
        exfalso; rcases hnc with ⟨x, y, hne⟩
        exact hne (by rw [← hcomp x, ← hcomp y]; exact paramCircuit_zero_inputs_const pc x y)
      | succ _ => omega
    omega
  | succ r' ih =>
    intro n d hnd f hD m g pc hcomp
    have hn_eq : n = (d + r') + 1 := by omega
    subst hn_eq
    have hstep_nc : ∀ ψ : AffineEmb (d + r') ((d + r') + 1), NonConst (fun z => f (ψ.eval z)) :=
      fun ψ => nonConst_of_affineDisperser_le (by omega) (affineDisperser_restrict hD ψ)
    rcases param_elim_four_units hstep_nc m g pc hcomp with ⟨ψ, m', g', pc', hdrop, hc'⟩
    have hrec := ih (d + r') d rfl (fun z => f (ψ.eval z)) (affineDisperser_restrict hD ψ) m' g' pc' hc'
    omega

/-- **Machine-Verified `3n - 4d + 1` Unrestricted $B_2$ Circuit Lower Bound:**
    Every `d`-dimensional affine disperser `f : 𝔽₂ⁿ → {0, 1}` (`d ≤ n`) requires at least
    `3n - 4d + 1` gates over the full binary basis $B_2$ (written in subtraction-free form
    `3 * n + 1 ≤ g + 4 * d`). -/
theorem theorem_affine_disperser_3n {n d : Nat} (hd : d ≤ n)
    {f : (Fin n → Bool) → Bool} (hD : AffineDisperser d f) :
    ∀ g (c : Circuit n g), c.Computes f → 3 * n + 1 ≤ g + 4 * d := by
  intro g c hcomp
  have hpc : (ParamCircuit.ofCircuit c).Computes f := fun x =>
    (ParamCircuit.eval_ofCircuit c x).trans (hcomp x)
  have hpot := param_potential_affine_disperser (n - d) n d (by omega) f hD n g
    (ParamCircuit.ofCircuit c) hpc
  omega

/-- Standard `Circuit.SizeGe` form of `theorem_affine_disperser_3n`. -/
theorem theorem_affine_disperser_3n_sizeGe {n d : Nat} (hd : d ≤ n)
    {f : (Fin n → Bool) → Bool} (hD : AffineDisperser d f) :
    Circuit.SizeGe f (3 * n + 1 - 4 * d) := by
  intro g c hcomp
  have := theorem_affine_disperser_3n hd hD g c hcomp
  omega

/-! ### Period-Free Base Bound (`2d - 1 ≤ m + g`) & Strengthened `3n - 2d - 1` Bound -/

/-- For a period-free function `h` on `d ≥ 1` variables, any `ParamCircuit d m g` computing `h`
    satisfies `2 * d - 1 ≤ m + g` (via `d ≤ m` by pigeonhole and `m - 1 ≤ g` by `sum_fanout`). -/
theorem periodFree_param_base_bound {d : Nat} (hd : 1 ≤ d) {h : (Fin d → Bool) → Bool}
    (hpf : PeriodFree h) (m0 g0 : Nat) (pc0 : ParamCircuit d m0 g0) (hcomp0 : pc0.Computes h) :
    2 * d ≤ m0 + g0 + 1 := by
  have hnc : NonConst h := nonConst_of_periodFree hd hpf
  -- Minimize `m + g` over all `ParamCircuit d m g` computing `h`
  rcases exists_min_nat_ps
      (fun s => ∃ m, ∃ g, ∃ pc : ParamCircuit d m g, m + g = s ∧ pc.Computes h)
      ⟨m0 + g0, m0, g0, pc0, rfl, hcomp0⟩ with ⟨smin, ⟨m, g, pc, hmg_eq, hcomp⟩, hsmin_min⟩
  have hsmin_le : m + g ≤ m0 + g0 := hmg_eq ▸ hsmin_min (m0 + g0) ⟨m0, g0, pc0, rfl, hcomp0⟩
  have hno_smaller : ∀ m1 g1 (pc1 : ParamCircuit d m1 g1), pc1.Computes h → m + g ≤ m1 + g1 :=
    fun m1 g1 pc1 hc1 => hmg_eq ▸ hsmin_min (m1 + g1) ⟨m1, g1, pc1, rfl, hc1⟩
  -- Part 1: `d ≤ m` by pigeonhole on `y ↦ (fun j => xorMask (pc.inputs j).mask y)`!
  have hd_le_m : d ≤ m := by
    refine Classical.byContradiction (fun hlt => ?_)
    have hpow : 2 ^ m < 2 ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
    let Lmap : (Fin d → Bool) → (Fin m → Bool) := fun y j => xorMask (pc.inputs j).mask y
    have hdup : ∃ x y : Fin d → Bool, x ≠ y ∧ Lmap x = Lmap y := by
      refine Classical.byContradiction (fun hinj => ?_)
      have hmap_nd : ((allAssignments d).map Lmap).Nodup := by
        have hgen : ∀ l : List (Fin d → Bool), l.Nodup → (l.map Lmap).Nodup := by
          intro l hnd
          induction l with
          | nil => simp
          | cons a tl ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons, List.mem_map]
            refine ⟨?_, ih hnd.2⟩
            rintro ⟨b, hb, heq⟩
            have hab : b = a := Classical.byContradiction (fun hne => hinj ⟨b, a, hne, heq⟩)
            exact hnd.1 (hab ▸ hb)
        exact hgen (allAssignments d) (nodup_allAssignments d)
      have hcov := nodup_length_le_of_cover' id ((allAssignments d).map Lmap) (allAssignments m)
        hmap_nd (fun z _ => ⟨z, mem_allAssignments m z, rfl⟩)
      rw [List.length_map, allAssignments_length, allAssignments_length] at hcov
      omega
    rcases hdup with ⟨x, y, hxy, hLeq⟩
    let v := xorVec x y
    have hv_nz : v ≠ zeroVec d := fun h => hxy ((xorVec_eq_zero_iff x y).mp h)
    have hLv : ∀ j : Fin m, xorMask (pc.inputs j).mask v = false := fun j => by
      have h1 : xorMask (pc.inputs j).mask (xorVec x y) =
          (xorMask (pc.inputs j).mask x ^^ xorMask (pc.inputs j).mask y) :=
        xorMask_xor_input (pc.inputs j).mask x y
      have h2 := congrFun hLeq j
      dsimp only [Lmap] at h2
      rw [h1, h2, bool_xor_self]
    rcases hpf v hv_nz with ⟨z, hzne⟩
    apply hzne
    rw [← hcomp (xorVec z v), ← hcomp z]
    unfold ParamCircuit.eval; congr 1; funext j
    unfold AffForm.eval
    change ((pc.inputs j).bias ^^ xorMask (pc.inputs j).mask (fun i => z i ^^ v i)) =
           ((pc.inputs j).bias ^^ xorMask (pc.inputs j).mask z)
    rw [xorMask_xor_input, hLv j, bool_xor_false]
  have hm_pos : 0 < m := by omega
  -- Part 2: `m ≤ g + 1` via `Circuit.sum_fanout` (every non-output wire has `fanout ≥ 1`)!
  cases hout : pc.core.out with
  | const b =>
    exfalso; rcases hnc with ⟨x, y, hne⟩
    apply hne; rw [← hcomp x, ← hcomp y]
    unfold ParamCircuit.eval Circuit.eval; rw [hout]
  | wire outW outNeg =>
    have hlive_all : ∀ w : Fin (m + g), w ≠ outW → 1 ≤ pc.core.fanout w := by
      intro w hne
      exact Classical.byContradiction (fun hnot => by
        have hfo0 : pc.core.fanout w = 0 := by omega
        by_cases hwlt : w.val < m
        · let j : Fin m := ⟨w.val, hwlt⟩
          have hw_eq : w = ⟨j.val, by omega⟩ := rfl
          have hout_no : ∀ neg, pc.core.out ≠ OutRef.wire ⟨j.val, by omega⟩ neg := by
            intro neg h
            rw [hout] at h; injection h with hweq _
            exact hne hweq.symm
          have hm2 : 2 ≤ m := by
            refine Classical.byContradiction (fun hlt => ?_)
            have hm1 : m = 1 := by omega
            rcases hnc with ⟨x, y, hxy⟩
            apply hxy; rw [← hcomp x, ← hcomp y]
            unfold ParamCircuit.eval
            have hfx := Circuit.eval_setCoord_of_dead_input pc.core j (hw_eq ▸ hfo0) hout_no
              (fun r => (pc.inputs r).eval x) false
            have hfy := Circuit.eval_setCoord_of_dead_input pc.core j (hw_eq ▸ hfo0) hout_no
              (fun r => (pc.inputs r).eval y) false
            rw [← hfx, ← hfy]; congr 1; funext r
            have hrj : r = j := Fin.ext (by have := r.isLt; have := j.isLt; omega)
            subst hrj; simp [setCoord]
          cases m with
          | zero => omega
          | succ m' =>
            have hm'_pos : 0 < m' := by omega
            let pc1 := pc.dropConstInput hm'_pos j false
            have hc1 : pc1.Computes h := fun y =>
              (pc.eval_dropDeadInput hm'_pos j (hw_eq ▸ hfo0) hout_no y).trans (hcomp y)
            have := hno_smaller m' g pc1 hc1; omega
        · let idx : Fin g := ⟨w.val - m, by omega⟩
          have hw_eq : w = ⟨m + idx.val, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
          have hno_gate := (Circuit.fanout_eq_zero_iff pc.core ⟨m + idx.val, by omega⟩).mp (hw_eq ▸ hfo0)
          have hno_out : ∀ w' neg, pc.core.out = OutRef.wire w' neg → w'.val ≠ m + idx.val := by
            intro w' neg h hwv
            rw [hout] at h; injection h with hweq _
            exact hne (Fin.ext (by rw [hw_eq]; exact hwv.symm.trans (congrArg Fin.val hweq.symm)))
          have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 idx)
          let pc1 : ParamCircuit d m (g - 1) := ⟨pc.inputs, pc.core.elimGateConst hm_pos idx false⟩
          have hc1 : pc1.Computes h := fun y =>
            (Circuit.eval_elimDeadGate hm_pos pc.core idx hno_gate hno_out _).trans (hcomp y)
          have := hno_smaller m (g - 1) pc1 hc1; omega)
    -- Sum `fanout w` over all `w ∈ List.finRange (m + g)`: at least `(m + g) - 1`, and equals `2 * g`!
    have hsum_lb : ∀ (l : List (Fin (m + g))), l.Nodup →
        l.length - (if outW ∈ l then 1 else 0) ≤ l.foldl (fun acc w => acc + pc.core.fanout w) 0 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons, List.mem_cons]
        rw [Circuit.foldl_add_shift]
        have hrec := ih hnd.2
        by_cases ha : a = outW
        · subst ha
          have hnot : a ∉ tl := hnd.1
          simp only [true_or, ↓reduceIte, hnot] at hrec ⊢
          omega
        · have hfo1 : 1 ≤ pc.core.fanout a := hlive_all a ha
          have hne' : ¬ (outW = a) := fun h => ha h.symm
          by_cases hmem : outW ∈ tl <;> simp only [hne', false_or, hmem, ↓reduceIte] at hrec ⊢ <;> omega
    have htot := hsum_lb (List.finRange (m + g)) (List.nodup_finRange (m + g))
    rw [Circuit.sum_fanout, List.length_finRange] at htot
    simp only [List.mem_finRange, ↓reduceIte] at htot
    omega

private theorem param_potential_periodFree_disperser :
    ∀ (r n d : Nat), 1 ≤ d → n = d + r →
      ∀ (f : (Fin n → Bool) → Bool), PeriodFreeDisperser d f →
      ∀ (m g : Nat) (pc : ParamCircuit n m g), pc.Computes f →
        4 * r + 2 * d ≤ m + g + 1 := by
  intro r
  induction r with
  | zero =>
    intro n d hd hnd f hD m g pc hcomp
    have hne : n = d := by omega
    subst hne
    have hpf : PeriodFree f := hD (AffineEmb.id n)
    have hbase := periodFree_param_base_bound hd hpf m g pc hcomp
    omega
  | succ r' ih =>
    intro n d hd hnd f hD m g pc hcomp
    have hn_eq : n = (d + r') + 1 := by omega
    subst hn_eq
    have hstep_nc : ∀ ψ : AffineEmb (d + r') ((d + r') + 1), NonConst (fun z => f (ψ.eval z)) :=
      fun ψ => nonConst_of_affineDisperser_le (by omega)
        (affineDisperser_of_periodFreeDisperser hd (periodFreeDisperser_restrict hD ψ))
    rcases param_elim_four_units hstep_nc m g pc hcomp with ⟨ψ, m', g', pc', hdrop, hc'⟩
    have hrec := ih (d + r') d hd rfl (fun z => f (ψ.eval z))
      (periodFreeDisperser_restrict hD ψ) m' g' pc' hc'
    omega

/-- **Strengthened `3n - 2d - 1` Unrestricted $B_2$ Circuit Lower Bound:**
    Every `d`-dimensional period-free disperser `f : 𝔽₂ⁿ → {0, 1}` (`1 ≤ d ≤ n`) satisfies
    `3 * n ≤ g + 2 * d + 1`, i.e. **`C_{B_2}(f) ≥ 3n - 2d - 1`**.
    The hypothesis is inhabited and the bound is attained at full dimension `d = n = 2m` by the
    inner-product function (`innerProduct_periodFreeDisperser`, `innerProduct_sizeGe`); no instance
    with `d < n` is formalized in this library. -/
theorem theorem_periodFree_disperser_3n_minus_2d {n d : Nat} (hd1 : 1 ≤ d) (hd : d ≤ n)
    {f : (Fin n → Bool) → Bool} (hD : PeriodFreeDisperser d f) :
    ∀ g (c : Circuit n g), c.Computes f → 3 * n ≤ g + 2 * d + 1 := by
  intro g c hcomp
  have hpc : (ParamCircuit.ofCircuit c).Computes f := fun x =>
    (ParamCircuit.eval_ofCircuit c x).trans (hcomp x)
  have hpot := param_potential_periodFree_disperser (n - d) n d hd1 (by omega) f hD n g
    (ParamCircuit.ofCircuit c) hpc
  omega

theorem theorem_periodFree_disperser_3n_minus_2d_sizeGe {n d : Nat} (hd1 : 1 ≤ d) (hd : d ≤ n)
    {f : (Fin n → Bool) → Bool} (hD : PeriodFreeDisperser d f) :
    Circuit.SizeGe f (3 * n - 2 * d - 1) := by
  intro g c hcomp
  have := theorem_periodFree_disperser_3n_minus_2d hd1 hd hD g c hcomp
  omega

/-! ### Probabilistic Existence of Affine Dispersers (`3n - O(log n)`) -/

/-- Enumerate all lists of length `k` of vectors in `𝔽₂ⁿ`. -/
def allVecTuples (n : Nat) : Nat → List (List (Fin n → Bool))
  | 0     => [[]]
  | k + 1 => (allAssignments n).flatMap (fun v => (allVecTuples n k).map (fun vs => v :: vs))

theorem length_allVecTuples (n k : Nat) : (allVecTuples n k).length = (2 ^ n) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold allVecTuples
    rw [length_flatMap_const (allAssignments n) _ ((2 ^ n) ^ k)]
    · rw [allAssignments_length, Nat.pow_succ, Nat.mul_comm]
    · intro v _; rw [List.length_map, ih]

theorem mem_allVecTuples {n : Nat} :
    ∀ (k : Nat) (l : List (Fin n → Bool)), l.length = k → l ∈ allVecTuples n k := by
  intro k
  induction k with
  | zero =>
    intro l hl
    cases l with
    | nil => exact List.mem_cons_self
    | cons _ _ => simp at hl
  | succ k ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.length_cons] at hl
      unfold allVecTuples
      refine List.mem_flatMap.mpr ⟨v, mem_allAssignments n v, ?_⟩
      exact List.mem_map.mpr ⟨vs, ih vs (by omega), rfl⟩

/-- Any `AffineEmb d n` is uniquely parametrized by its origin `x0` and `d` basis directions `B`. -/
theorem affineEmb_eq_shift_linComb {d n : Nat} (ψ : AffineEmb d n) :
    let x0 := ψ.eval (zeroVec d)
    let B : List (Fin n → Bool) := (List.finRange d).map (fun i => xorVec (ψ.eval (unitVec i)) x0)
    B.length = d ∧
    (∀ y : Fin d → Bool,
      ψ.eval y = xorVec x0 (linComb B (fun i => y ⟨i.val, by
        have := i.isLt; simp only [B, List.length_map, List.length_finRange] at this; exact this⟩))) := by
  intro x0 B
  have hBlen : B.length = d := by simp [B, List.length_finRange]
  refine ⟨hBlen, ?_⟩
  let L : (Fin d → Bool) → (Fin n → Bool) := fun y => xorVec (ψ.eval y) x0
  have hL_xor : ∀ y z : Fin d → Bool, L (xorVec y z) = xorVec (L y) (L z) := by
    intro y z; funext r
    have haff := ψ.affine y z (zeroVec d) r
    have harg : (fun i : Fin d => (y i ^^ z i) ^^ zeroVec d i) = xorVec y z :=
      funext (fun i => bool_xor_false _)
    rw [harg] at haff
    dsimp only [L, x0, xorVec]
    rw [haff]
    cases ψ.eval y r <;> cases ψ.eval z r <;> cases ψ.eval (zeroVec d) r <;> rfl
  have hL_zero : L (zeroVec d) = zeroVec n := xorVec_self _
  -- Prove `linComb ((List.finRange d).map (fun i => L (unitVec i))) c = L (fun i => c ...)`
  have hgen : ∀ (l : List (Fin d)) (c : Fin l.length → Bool),
      linComb (l.map (fun i => L (unitVec i))) (fun j => c ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (List.length_map _)⟩) =
      L (fun r => listXor (List.finRange l.length) (fun j => if c j && (r == l[j]) then true else false)) := by
    intro l
    induction l with
    | nil =>
      intro c; exact hL_zero.symm
    | cons a tl ih =>
      intro c
      dsimp only [List.map, linComb]
      let c_tl : Fin tl.length → Bool := fun j => c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      have hrec := ih c_tl
      have harg_eq : (fun r : Fin d =>
          listXor (List.finRange (a :: tl).length)
            (fun j => if c j && (r == (a :: tl)[j]) then true else false)) =
          xorVec (if c ⟨0, Nat.zero_lt_succ _⟩ then unitVec a else zeroVec d)
            (fun r => listXor (List.finRange tl.length)
              (fun j => if c_tl j && (r == tl[j]) then true else false)) := by
        funext r
        have hfr : List.finRange (tl.length + 1) =
            ⟨0, Nat.zero_lt_succ _⟩ :: (List.finRange tl.length).map Fin.succ := List.finRange_succ
        rw [show List.finRange (a :: tl).length =
              ⟨0, Nat.zero_lt_succ _⟩ :: (List.finRange tl.length).map Fin.succ from hfr]
        rw [listXor_cons, listXor_map]
        dsimp only [xorVec, c_tl]
        cases c ⟨0, Nat.zero_lt_succ _⟩
        · simp [zeroVec, Fin.succ]
        · simp only [Bool.true_and, ↓reduceIte, unitVec, Fin.succ]
          by_cases hra : r = a
          · subst hra; simp
          · simp [beq_false_of_ne hra]
      rw [harg_eq, hL_xor]
      by_cases hc0 : c ⟨0, Nat.zero_lt_succ _⟩ = true
      · simp only [hc0, ↓reduceIte]
        rw [← hrec]
      · simp only [hc0, ↓reduceIte, Bool.false_eq_true, hL_zero, zero_xorVec]
        exact hrec
  intro y
  have hy_eq : (fun r : Fin d =>
      listXor (List.finRange (List.finRange d).length)
        (fun j => if y ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (List.length_finRange)⟩ &&
                     (r == (List.finRange d)[j]) then true else false)) = y := by
    funext r
    have hgen_r : ∀ (l : List (Fin d)), l.Nodup →
        listXor (List.finRange l.length)
          (fun j => if y l[j] && (r == l[j]) then true else false) =
          if r ∈ l then y r else false := by
      intro l hnd
      induction l with
      | nil => simp [listXor_nil]
      | cons a tl ihl =>
        rw [List.nodup_cons] at hnd
        have hfr : List.finRange (a :: tl).length =
            ⟨0, Nat.zero_lt_succ _⟩ :: (List.finRange tl.length).map Fin.succ := List.finRange_succ
        rw [hfr, listXor_cons, listXor_map]
        have htail := ihl hnd.2
        have hstep : (fun x : Fin tl.length => if y (a :: tl)[x.succ] && (r == (a :: tl)[x.succ]) then true else false) =
            (fun x : Fin tl.length => if y tl[x] && (r == tl[x]) then true else false) := rfl
        have h0 : (a :: tl)[(⟨0, Nat.zero_lt_succ _⟩ : Fin (a :: tl).length)] = a := rfl
        rw [hstep, htail, h0]
        simp only [List.mem_cons]
        by_cases hra : r = a
        · subst hra; simp [hnd.1]
        · have hb : (r == a) = false := beq_false_of_ne hra
          simp [hb, hra]
    have hfr_get : ∀ j : Fin (List.finRange d).length,
        (List.finRange d)[j] = ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (List.length_finRange)⟩ :=
      fun j => Fin.ext (by simp)
    have hfn : (fun j : Fin (List.finRange d).length =>
        if y ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (List.length_finRange)⟩ &&
           (r == (List.finRange d)[j]) then true else false) =
        (fun j : Fin (List.finRange d).length =>
        if y (List.finRange d)[j] && (r == (List.finRange d)[j]) then true else false) := by
      funext j; rw [hfr_get j]
    rw [hfn, hgen_r (List.finRange d) (List.nodup_finRange d)]
    simp [List.mem_finRange]
  have hcomb := hgen (List.finRange d)
    (fun j => y ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (List.length_finRange)⟩)
  rw [hy_eq] at hcomb
  dsimp only [B]
  rw [hcomb]
  dsimp only [L]
  rw [xorVec_comm x0, xorVec_cancel_right]

/-- **Probabilistic Existence of Affine Dispersers (`affine_disperser_exists`):**
    Whenever `d ≤ n` and `n * (d + 1) + 1 < 2 ^ d` (i.e., `d = ⌈log₂ n + log₂ log₂ n⌉ + O(1)`),
    there exists an `n`-input `d`-dimensional affine disperser `f`, which unconditionally satisfies
    `C_{B_2}(f) ≥ 3n - 4d + 1` via `theorem_affine_disperser_3n`. -/
theorem affine_disperser_exists {n d : Nat} (hd : d ≤ n) (hbound : n * (d + 1) + 1 < 2 ^ d) :
    ∃ f : (Fin n → Bool) → Bool, AffineDisperser d f := by
  classical
  -- Enumerate all triples `(t, b, g)` covering every Boolean function constant on some `d`-flat!
  let flatImg : List (Fin n → Bool) → List (Fin n → Bool) := fun t =>
    match t with
    | [] => []
    | x0 :: B => (allAssignments B.length).map (fun c => xorVec x0 (linComb B c))
  let inDom : List (Fin n → Bool) → List (Fin n → Bool) := fun t =>
    (allAssignments n).filter (fun x => decide (x ∈ flatImg t))
  let outDom : List (Fin n → Bool) → List (Fin n → Bool) := fun t =>
    (allAssignments n).filter (fun x => !decide (x ∈ flatImg t))
  let validTuples := (allVecTuples n (d + 1)).filter (fun t => decide (2 ^ d ≤ (inDom t).length))
  -- Cover list of candidate functions constant on some `d`-flat
  let cover : List ((Fin n → Bool) → Bool) :=
    validTuples.flatMap (fun t =>
      allBools.flatMap (fun b =>
        (allFunsOn (outDom t)).map (fun g x => if x ∈ flatImg t then b else g x)))
  -- Bound `cover.length ≤ 2 ^ (n * (d + 1)) * (2 * 2 ^ (2 ^ n - 2 ^ d)) < 2 ^ (2 ^ n)`!
  have hdom_le : ∀ t ∈ validTuples, (outDom t).length ≤ 2 ^ n - 2 ^ d := by
    intro t ht
    have hge : 2 ^ d ≤ (inDom t).length := of_decide_eq_true (List.mem_filter.mp ht).2
    have hsplit : (allAssignments n).length = (inDom t).length + (outDom t).length := by
      have hgen : ∀ (l : List (Fin n → Bool)) (p : (Fin n → Bool) → Bool),
          l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
        intro l p; induction l with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.length_cons, List.filter_cons]
          cases p a <;> simp <;> omega
      exact hgen (allAssignments n) (fun x => decide (x ∈ flatImg t))
    rw [allAssignments_length] at hsplit
    omega
  have hcover_le : cover.length ≤ (2 ^ n) ^ (d + 1) * (2 * 2 ^ (2 ^ n - 2 ^ d)) := by
    have h1 : cover.length ≤ validTuples.length * (2 * 2 ^ (2 ^ n - 2 ^ d)) := by
      apply length_flatMap_le_const validTuples _ (2 * 2 ^ (2 ^ n - 2 ^ d))
      intro t ht
      have h2 : (allBools.flatMap (fun b =>
          (allFunsOn (outDom t)).map (fun g x => if x ∈ flatImg t then b else g x))).length ≤
          allBools.length * 2 ^ (2 ^ n - 2 ^ d) := by
        apply length_flatMap_le_const allBools _ (2 ^ (2 ^ n - 2 ^ d))
        intro b _
        rw [List.length_map, length_allFunsOn]
        exact Nat.pow_le_pow_right (by omega) (hdom_le t ht)
      simpa [allBools] using h2
    have hvt_le : validTuples.length ≤ (2 ^ n) ^ (d + 1) := by
      have hfl := List.length_filter_le (fun t => decide (2 ^ d ≤ (inDom t).length))
        (allVecTuples n (d + 1))
      rw [length_allVecTuples] at hfl
      exact hfl
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hvt_le)
  have hcover_lt : cover.length < 2 ^ (2 ^ n) := by
    have h2d_le : 2 ^ d ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hd
    have hpow_eq : (2 ^ n) ^ (d + 1) * (2 * 2 ^ (2 ^ n - 2 ^ d)) =
        2 ^ (n * (d + 1) + 1 + (2 ^ n - 2 ^ d)) := by
      rw [← Nat.pow_mul, ← Nat.pow_succ', ← Nat.pow_add]
      congr 1; omega
    have hlt_exp : n * (d + 1) + 1 + (2 ^ n - 2 ^ d) < 2 ^ n := by omega
    have hlt_pow : 2 ^ (n * (d + 1) + 1 + (2 ^ n - 2 ^ d)) < 2 ^ (2 ^ n) :=
      Nat.pow_lt_pow_right (by omega) hlt_exp
    omega
  -- If NO function in `allBoolFuns n` were an `AffineDisperser d`, then `cover` would cover ALL `2^(2^n)` functions!
  exact Classical.byContradiction (fun hno => by
    have hcov : ∀ f ∈ allBoolFuns n, ∃ g ∈ cover, g = f := by
      intro f _
      have hnotD : ¬ AffineDisperser d f := fun hD => hno ⟨f, hD⟩
      have hex_flat : ∃ ψ : AffineEmb d n, ¬ NonConst (fun y => f (ψ.eval y)) :=
        Classical.byContradiction (fun h => hnotD (fun ψ =>
          Classical.byContradiction (fun hnc => h ⟨ψ, hnc⟩)))
      rcases hex_flat with ⟨ψ, hconst_ψ⟩
      let x0 := ψ.eval (zeroVec d)
      let B := (List.finRange d).map (fun i => xorVec (ψ.eval (unitVec i)) x0)
      let t := x0 :: B
      have ⟨hBlen, hψ_eq⟩ := affineEmb_eq_shift_linComb ψ
      have ht_len : t.length = d + 1 := by
        dsimp only [t, List.length_cons]; rw [hBlen]
      have ht_mem : t ∈ allVecTuples n (d + 1) := mem_allVecTuples (d + 1) t ht_len
      -- `inDom t` has `≥ 2 ^ d` elements (by injectivity of `ψ`!)
      have himg_eq : ∀ y : Fin d → Bool, ψ.eval y ∈ flatImg t := by
        intro y
        dsimp only [flatImg, t]
        refine List.mem_map.mpr ⟨fun i => y ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hBlen⟩, mem_allAssignments _ _, ?_⟩
        exact (hψ_eq y).symm
      have himg_ge : 2 ^ d ≤ (inDom t).length := by
        have hlen := nodup_length_le_of_cover' (fun x => x)
          ((allAssignments d).map ψ.eval) (inDom t)
          (by
            have hgen : ∀ l : List (Fin d → Bool), l.Nodup → (l.map ψ.eval).Nodup := by
              intro l hnd; induction l with
              | nil => simp
              | cons a tl ih =>
                rw [List.nodup_cons] at hnd
                simp only [List.map_cons, List.nodup_cons, List.mem_map]
                exact ⟨fun ⟨b, hb, heq⟩ => hnd.1 (ψ.inj b a heq ▸ hb), ih hnd.2⟩
            exact hgen (allAssignments d) (nodup_allAssignments d))
          (fun z hz => by
            rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
            exact ⟨ψ.eval y, List.mem_filter.mpr ⟨mem_allAssignments n _, decide_eq_true (himg_eq y)⟩, rfl⟩)
        rw [List.length_map, allAssignments_length] at hlen
        exact hlen
      have ht_valid : t ∈ validTuples := List.mem_filter.mpr ⟨ht_mem, decide_eq_true himg_ge⟩
      let b := f x0
      have hf_on_flat : ∀ z ∈ flatImg t, f z = b := by
        intro z hz
        dsimp only [flatImg, t] at hz
        rcases List.mem_map.mp hz with ⟨c, _, rfl⟩
        let y : Fin d → Bool := fun i => c ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hBlen.symm⟩
        have hzy : xorVec x0 (linComb B c) = ψ.eval y := by
          rw [hψ_eq y]
        rw [hzy]
        exact Classical.byContradiction (fun hne => hconst_ψ ⟨y, zeroVec d, hne⟩)
      have hout_nd : (outDom t).Nodup := by
        have hgen : ∀ (l : List (Fin n → Bool)) (p : (Fin n → Bool) → Bool),
            l.Nodup → (l.filter p).Nodup := by
          intro l p hnd; induction l with
          | nil => simp
          | cons a tl ih =>
            rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
            cases p a
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2
            · simp only [↓reduceIte, List.nodup_cons]
              exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, ih hnd.2⟩
        exact hgen (allAssignments n) _ (nodup_allAssignments n)
      rcases allFunsOn_complete (outDom t) hout_nd f with ⟨g, hg_mem, hg_agree⟩
      refine ⟨fun x => if x ∈ flatImg t then b else g x, ?_, ?_⟩
      · refine List.mem_flatMap.mpr ⟨t, ht_valid, ?_⟩
        refine List.mem_flatMap.mpr ⟨b, mem_allBools b, ?_⟩
        exact List.mem_map.mpr ⟨g, hg_mem, rfl⟩
      · funext x
        by_cases hxin : x ∈ flatImg t
        · simp only [hxin, ↓reduceIte]; exact (hf_on_flat x hxin).symm
        · simp only [hxin, ↓reduceIte]
          exact hg_agree x (List.mem_filter.mpr ⟨mem_allAssignments n x, by simp [hxin]⟩)
    have hle := nodup_length_le_of_cover' id (allBoolFuns n) cover (nodup_allBoolFuns n) hcov
    rw [length_allBoolFuns] at hle
    omega)

/-- Corollary: `theorem_affine_disperser_3n` + `affine_disperser_exists` unconditionally yield
    `3n - 4d + 1` hard functions whenever `d ≤ n` and `n * (d + 1) + 1 < 2 ^ d`. -/
theorem exists_3n_hard_via_affine_disperser {n d : Nat} (hd : d ≤ n)
    (hbound : n * (d + 1) + 1 < 2 ^ d) :
    ∃ f : (Fin n → Bool) → Bool, Circuit.SizeGe f (3 * n + 1 - 4 * d) := by
  rcases affine_disperser_exists hd hbound with ⟨f, hD⟩
  exact ⟨f, theorem_affine_disperser_3n_sizeGe hd hD⟩

/-! ### Sharpness Barrier Witness: Inner Product `I_m` (`n = 2m`, Size `≤ n - 1`, `AffineDisperser (m + 1)`) -/

/-- The `2m`-input inner-product function $I_m(x) = \bigoplus_{i=0}^{m-1} (x_{2i} \land x_{2i+1})$. -/
def innerProduct (m : Nat) (x : Fin (2 * m) → Bool) : Bool :=
  listXor (List.finRange m) (fun i => x ⟨2 * i.val, by omega⟩ && x ⟨2 * i.val + 1, by omega⟩)

/-- Explicit `(2m - 1)`-gate $B_2$ circuit computing `innerProduct m` for every `m ≥ 1`. -/
def innerProductCircuit (m : Nat) (hm : 1 ≤ m) : Circuit (2 * m) (2 * m - 1) where
  gates := fun k =>
    if hk : k.val < m then
      ⟨Op2.andOp, ⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩⟩
    else
      let j := k.val - m
      let prevW : Fin (2 * m + k.val) :=
        if j = 0 then ⟨2 * m + 0, by omega⟩ else ⟨2 * m + (k.val - 1), by omega⟩
      ⟨Op2.xorOp, prevW, ⟨2 * m + (j + 1), by omega⟩⟩
  out := OutRef.wire ⟨2 * m + (2 * m - 2), by omega⟩ false

private theorem gates_innerProductCircuit (m : Nat) (hm : 1 ≤ m) (k : Fin (2 * m - 1)) :
    (innerProductCircuit m hm).gates k =
      if hk : k.val < m then
        ⟨Op2.andOp, ⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩⟩
      else
        let j := k.val - m
        let prevW : Fin (2 * m + k.val) :=
          if j = 0 then ⟨2 * m + 0, by omega⟩ else ⟨2 * m + (k.val - 1), by omega⟩
        ⟨Op2.xorOp, prevW, ⟨2 * m + (j + 1), by omega⟩⟩ := rfl

private theorem out_innerProductCircuit (m : Nat) (hm : 1 ≤ m) :
    (innerProductCircuit m hm).out = OutRef.wire ⟨2 * m + (2 * m - 2), by omega⟩ false := rfl

/-- **Constructive Circuit Upper Bound (`innerProduct_sizeLe`):**
    For every `m ≥ 1`, `C_{B_2}(I_m) ≤ 2m - 1 = n - 1` (zero `Classical.choice`!). -/
theorem innerProduct_sizeLe (m : Nat) (hm : 1 ≤ m) :
    Circuit.SizeLe (innerProduct m) (2 * m - 1) := by
  refine ⟨2 * m - 1, Nat.le_refl _, innerProductCircuit m hm, fun x => ?_⟩
  let c := innerProductCircuit m hm
  let term : Fin m → Bool := fun i => x ⟨2 * i.val, by omega⟩ && x ⟨2 * i.val + 1, by omega⟩
  -- Part 1: First `m` gates compute `term i`
  have hprod : ∀ (i : Fin m), c.evalWire x ⟨2 * m + i.val, by omega⟩ = term i := by
    intro i
    have hi := i.isLt
    have hgt := Circuit.evalWire_gate c x ⟨i.val, by omega⟩
    rw [hgt, gates_innerProductCircuit]
    simp only [hi, ↓reduceDIte, Op2.eval_andOp, Circuit.castWire]
    rw [Circuit.evalWire_input_of_lt c x ⟨2 * i.val, by omega⟩ (by dsimp; omega),
        Circuit.evalWire_input_of_lt c x ⟨2 * i.val + 1, by omega⟩ (by dsimp; omega)]
  -- Part 2: Prefix XOR over `Fin m` of length `t + 1 ≤ m`
  let prefXor : (t : Nat) → t < m → Bool := fun t ht =>
    listXor ((List.finRange m).take (t + 1)) term
  have htake_succ : ∀ (t : Nat) (ht : t + 1 < m),
      (List.finRange m).take (t + 2) = (List.finRange m).take (t + 1) ++ [⟨t + 1, ht⟩] := by
    intro t ht
    have h1 := List.take_succ_eq_append_getElem (l := List.finRange m) (i := t + 1)
      (by rw [List.length_finRange]; omega)
    simpa [List.getElem_finRange] using h1
  have htake_one : (List.finRange m).take 1 = [⟨0, by omega⟩] := by
    have h1 := List.take_succ_eq_append_getElem (l := List.finRange m) (i := 0)
      (by rw [List.length_finRange]; omega)
    simpa [List.getElem_finRange] using h1
  have hacc : ∀ (j : Nat) (hj : j + 1 < m),
      c.evalWire x ⟨2 * m + (m + j), by omega⟩ = prefXor (j + 1) hj := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hgt := Circuit.evalWire_gate c x ⟨m + 0, by omega⟩
      rw [hgt, gates_innerProductCircuit]
      simp only [show ¬ (m + 0 < m) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
        ↓reduceIte, Op2.eval_xorOp, Circuit.castWire]
      have h0 := hprod ⟨0, by omega⟩
      have h1 := hprod ⟨1, hj⟩
      rw [h0, h1]
      dsimp only [prefXor]
      rw [htake_succ 0 hj, htake_one, listXor_append, listXor_cons, listXor_nil,
          listXor_cons, listXor_nil, bool_xor_false, bool_xor_false]
    | succ j' ih =>
      intro hj
      have hgt := Circuit.evalWire_gate c x ⟨m + (j' + 1), by omega⟩
      rw [hgt, gates_innerProductCircuit]
      simp only [show ¬ (m + (j' + 1) < m) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
        show ¬ (j' + 1 = 0) by omega, ↓reduceIte, Op2.eval_xorOp, Circuit.castWire]
      have hprev_eq : (⟨2 * m + (m + (j' + 1) - 1), by omega⟩ : Fin (2 * m + (2 * m - 1))) =
          ⟨2 * m + (m + j'), by omega⟩ := Fin.ext (by dsimp)
      rw [hprev_eq, ih (by omega), hprod ⟨j' + 1 + 1, hj⟩]
      dsimp only [prefXor]
      rw [htake_succ (j' + 1) hj, listXor_append, listXor_cons, listXor_nil, bool_xor_false]
  -- Evaluate `c.eval x`
  change c.eval x = innerProduct m x
  unfold Circuit.eval
  rw [out_innerProductCircuit]
  dsimp only [Op2.applyNeg]
  by_cases hm1 : m = 1
  · subst hm1
    have h0 := hprod ⟨0, by omega⟩
    have hweq : (⟨2 * 1 + (2 * 1 - 2), by omega⟩ : Fin (2 * 1 + (2 * 1 - 1))) =
        ⟨2 * 1 + 0, by omega⟩ := Fin.ext (by simp)
    rw [hweq, h0]
    unfold innerProduct
    have hfr : List.finRange 1 = [⟨0, by omega⟩] := rfl
    rw [hfr, listXor_cons, listXor_nil, bool_xor_false]; rfl
  · have hm2 : 2 ≤ m := by omega
    have hweq : (⟨2 * m + (2 * m - 2), by omega⟩ : Fin (2 * m + (2 * m - 1))) =
        ⟨2 * m + (m + (m - 2)), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hweq, hacc (m - 2) (by omega)]
    dsimp only [prefXor]
    have hfull : (List.finRange m).take (m - 2 + 1 + 1) = List.finRange m := by
      rw [List.take_of_length_le (by rw [List.length_finRange]; omega)]
    rw [hfull]; rfl

/-- Standard symplectic bilinear form on `𝔽₂^{2m}`:
    `ω(u, v) = ⊕_{i=0}^{m-1} (u_{2i} v_{2i+1} ⊕ u_{2i+1} v_{2i})`. -/
def sympForm (m : Nat) (u v : Fin (2 * m) → Bool) : Bool :=
  listXor (List.finRange m) (fun i =>
    (u ⟨2 * i.val, by omega⟩ && v ⟨2 * i.val + 1, by omega⟩) ^^
    (u ⟨2 * i.val + 1, by omega⟩ && v ⟨2 * i.val, by omega⟩))

theorem innerProduct_polar (m : Nat) (a u v : Fin (2 * m) → Bool) :
    (((innerProduct m a ^^ innerProduct m (xorVec a u)) ^^
       innerProduct m (xorVec a v)) ^^
      innerProduct m (xorVec (xorVec a u) v)) = sympForm m u v := by
  unfold innerProduct sympForm
  rw [← listXor_xor, ← listXor_xor, ← listXor_xor]
  congr 1; funext i
  dsimp only [xorVec]
  cases a ⟨2 * i.val, by omega⟩ <;> cases a ⟨2 * i.val + 1, by omega⟩ <;>
    cases u ⟨2 * i.val, by omega⟩ <;> cases u ⟨2 * i.val + 1, by omega⟩ <;>
    cases v ⟨2 * i.val, by omega⟩ <;> cases v ⟨2 * i.val + 1, by omega⟩ <;> rfl

theorem sympForm_xor_right (m : Nat) (u v1 v2 : Fin (2 * m) → Bool) :
    sympForm m u (xorVec v1 v2) = (sympForm m u v1 ^^ sympForm m u v2) := by
  unfold sympForm; rw [← listXor_xor]; congr 1; funext i; dsimp only [xorVec]
  cases u ⟨2 * i.val, by omega⟩ <;> cases u ⟨2 * i.val + 1, by omega⟩ <;>
    cases v1 ⟨2 * i.val, by omega⟩ <;> cases v1 ⟨2 * i.val + 1, by omega⟩ <;>
    cases v2 ⟨2 * i.val, by omega⟩ <;> cases v2 ⟨2 * i.val + 1, by omega⟩ <;> rfl

theorem sympForm_xor_left (m : Nat) (u1 u2 v : Fin (2 * m) → Bool) :
    sympForm m (xorVec u1 u2) v = (sympForm m u1 v ^^ sympForm m u2 v) := by
  unfold sympForm; rw [← listXor_xor]; congr 1; funext i; dsimp only [xorVec]
  cases u1 ⟨2 * i.val, by omega⟩ <;> cases u1 ⟨2 * i.val + 1, by omega⟩ <;>
    cases u2 ⟨2 * i.val, by omega⟩ <;> cases u2 ⟨2 * i.val + 1, by omega⟩ <;>
    cases v ⟨2 * i.val, by omega⟩ <;> cases v ⟨2 * i.val + 1, by omega⟩ <;> rfl

theorem sympForm_zero_right (m : Nat) (u : Fin (2 * m) → Bool) :
    sympForm m u (zeroVec (2 * m)) = false := by
  unfold sympForm
  have hfn : (fun i : Fin m =>
      (u ⟨2 * i.val, by omega⟩ && zeroVec (2 * m) ⟨2 * i.val + 1, by omega⟩) ^^
      (u ⟨2 * i.val + 1, by omega⟩ && zeroVec (2 * m) ⟨2 * i.val, by omega⟩)) =
      (fun _ => false) := by
    funext i; simp [zeroVec]
  rw [hfn, listXor_false]

/-- Non-degeneracy of `sympForm m`: every nonzero `v` has a vector `w` with `sympForm m w v = true`. -/
theorem sympForm_nondeg (m : Nat) (v : Fin (2 * m) → Bool) (hv : v ≠ zeroVec (2 * m)) :
    ∃ w : Fin (2 * m) → Bool, sympForm m w v = true := by
  have hex : ∃ r : Fin (2 * m), v r = true := by
    -- Finite decidable search over `List.finRange (2 * m)` (constructive!)
    cases hf : (List.finRange (2 * m)).find? (fun r => v r) with
    | some r => exact ⟨r, List.find?_some hf⟩
    | none =>
      exfalso; apply hv; funext r
      have h := List.find?_eq_none.mp hf r (List.mem_finRange r)
      cases hvr : v r
      · rfl
      · exact absurd hvr h
  rcases hex with ⟨r, hr⟩
  have hr_lt : r.val < 2 * m := r.isLt
  let partner : Fin (2 * m) :=
    if h : r.val % 2 = 0 then ⟨r.val + 1, by omega⟩ else ⟨r.val - 1, by omega⟩
  refine ⟨unitVec partner, ?_⟩
  unfold sympForm
  let idx : Fin m := ⟨r.val / 2, by omega⟩
  have hterm : ∀ i : Fin m,
      ((unitVec partner ⟨2 * i.val, by omega⟩ && v ⟨2 * i.val + 1, by omega⟩) ^^
       (unitVec partner ⟨2 * i.val + 1, by omega⟩ && v ⟨2 * i.val, by omega⟩)) =
      if i == idx then true else false := by
    intro i
    by_cases hmod : r.val % 2 = 0
    · have hp_val : partner.val = r.val + 1 := by simp [partner, hmod]
      by_cases hi : i = idx
      · subst hi
        have h2i : 2 * idx.val = r.val := by dsimp [idx]; omega
        have hne1 : (⟨2 * idx.val, by omega⟩ : Fin (2 * m)) ≠ partner :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have heq2 : (⟨2 * idx.val + 1, by omega⟩ : Fin (2 * m)) = partner :=
          Fin.ext (by dsimp; omega)
        have hvr : (⟨2 * idx.val, by omega⟩ : Fin (2 * m)) = r := Fin.ext h2i
        dsimp only [unitVec]
        rw [beq_false_of_ne hne1, heq2, hvr, hr]
        simp
      · have hiv : i.val ≠ r.val / 2 := fun h => hi (Fin.ext h)
        have hne1 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ partner :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hne2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ≠ partner :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        simp [unitVec, beq_false_of_ne hne1, beq_false_of_ne hne2, beq_false_of_ne hi]
    · have hp_val : partner.val = r.val - 1 := by simp [partner, hmod]
      by_cases hi : i = idx
      · subst hi
        have h2i : 2 * idx.val + 1 = r.val := by dsimp [idx]; omega
        have heq1 : (⟨2 * idx.val, by omega⟩ : Fin (2 * m)) = partner :=
          Fin.ext (by dsimp; omega)
        have hne2 : (⟨2 * idx.val + 1, by omega⟩ : Fin (2 * m)) ≠ partner :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hvr : (⟨2 * idx.val + 1, by omega⟩ : Fin (2 * m)) = r := Fin.ext h2i
        dsimp only [unitVec]
        rw [heq1, beq_false_of_ne hne2, hvr, hr]
        simp
      · have hiv : i.val ≠ r.val / 2 := fun h => hi (Fin.ext h)
        have hne1 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ partner :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hne2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ≠ partner :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        simp [unitVec, beq_false_of_ne hne1, beq_false_of_ne hne2, beq_false_of_ne hi]
  have hfn : (fun i : Fin m =>
      (unitVec partner ⟨2 * i.val, by omega⟩ && v ⟨2 * i.val + 1, by omega⟩) ^^
      (unitVec partner ⟨2 * i.val + 1, by omega⟩ && v ⟨2 * i.val, by omega⟩)) =
      (fun i : Fin m => if i == idx then true else false) := funext hterm
  rw [hfn]
  have hsing := xorMask_single idx (fun _ => true)
  unfold xorMask at hsing
  simpa using hsing

/-! #### Constructive Double-Sum Helpers Over `Int` -/

private def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

private theorem sumInt_shift {α : Type} (l : List α) (f : α → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + sumInt l f := by
  induction l generalizing a with
  | nil => simp [sumInt]
  | cons x xs ih =>
    unfold sumInt; simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + f x), ih (f x)]; omega

private theorem sumInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := by
  unfold sumInt; simp only [List.foldl_cons, Int.zero_add]
  exact sumInt_shift xs f (f x)

private theorem sumInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumInt (l1 ++ l2) f = sumInt l1 f + sumInt l2 f := by
  induction l1 with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.cons_append, sumInt_cons, ih]; omega

private theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumInt_cons, ih]; omega

private theorem sumInt_const {α : Type} (l : List α) (c : Int) :
    sumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    rw [sumInt_cons, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem sumInt_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumInt la (fun a => sumInt lb (fun b => f a b)) =
    sumInt lb (fun b => sumInt la (fun a => f a b)) := by
  induction la with
  | nil =>
    have hz : sumInt lb (fun _ => (0 : Int)) = 0 := by rw [sumInt_const]; omega
    exact hz.symm
  | cons a tl ih =>
    rw [sumInt_cons, ih]
    have hfun : (fun b => sumInt (a :: tl) (fun x => f x b)) =
        (fun b => f a b + sumInt tl (fun x => f x b)) := funext (fun b => sumInt_cons a tl _)
    rw [hfun, sumInt_add]

private theorem sumInt_eq_of_nodup_equiv {α : Type} [DecidableEq α] (f : α → Int)
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    sumInt l1 f = sumInt l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y _ => have := (heq y).mpr List.mem_cons_self; simp at this
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    rcases list_split_mem x l2 ((heq x).mp List.mem_cons_self) with ⟨lA, lB, rfl⟩
    have hnd2 := (nodup_append_iff lA (x :: lB)).mp h2
    have hxB := (List.nodup_cons.mp hnd2.2.1).1
    have hBnd := (List.nodup_cons.mp hnd2.2.1).2
    have hxA : x ∉ lA := fun h => hnd2.2.2 x h List.mem_cons_self
    have hAB_nd : (lA ++ lB).Nodup := (nodup_append_iff lA lB).mpr
      ⟨hnd2.1, hBnd, fun z hz hzb => hnd2.2.2 z hz (List.mem_cons_of_mem x hzb)⟩
    have heq' : ∀ y, y ∈ xs ↔ y ∈ lA ++ lB := by
      intro y; have hy := heq y
      simp only [List.mem_cons, List.mem_append] at hy ⊢
      constructor
      · intro hys
        have hyx : y ≠ x := fun h => h1.1 (h ▸ hys)
        rcases hy.mp (Or.inr hys) with hA | rfl | hB
        · exact Or.inl hA
        · exact absurd rfl hyx
        · exact Or.inr hB
      · intro hAB
        have hyx : y ≠ x := by rintro rfl; rcases hAB with hA | hB; exact hxA hA; exact hxB hB
        rcases hy.mpr (by rcases hAB with hA | hB; exact Or.inl hA; exact Or.inr (Or.inr hB)) with rfl | hys
        · exact absurd rfl hyx
        · exact hys
    have hrec := ih (lA ++ lB) h1.2 hAB_nd heq'
    rw [sumInt_cons, hrec, sumInt_append, sumInt_append, sumInt_cons]; omega

private theorem sumInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumInt (l.map g) f = sumInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumInt_cons, ih]

private theorem sumInt_nonneg_sublist_le {α : Type} [DecidableEq α] (f : α → Int)
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) (hnn : ∀ x ∈ l2, 0 ≤ f x) :
    sumInt l1 f ≤ sumInt l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    have hge : ∀ l : List α, (∀ x ∈ l, 0 ≤ f x) → 0 ≤ sumInt l f := by
      intro l hl; induction l with
      | nil => exact Int.le_refl 0
      | cons a tl ih =>
        rw [sumInt_cons]
        have h1 := hl a List.mem_cons_self
        have h2 := ih (fun z hz => hl z (List.mem_cons_of_mem a hz))
        omega
    exact hge l2 hnn
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    rcases list_split_mem x l2 (hsub x List.mem_cons_self) with ⟨lA, lB, rfl⟩
    have hnd2 := (nodup_append_iff lA (x :: lB)).mp h2
    have hxB := (List.nodup_cons.mp hnd2.2.1).1
    have hBnd := (List.nodup_cons.mp hnd2.2.1).2
    have hAB_nd : (lA ++ lB).Nodup := (nodup_append_iff lA lB).mpr
      ⟨hnd2.1, hBnd, fun z hz hzb => hnd2.2.2 z hz (List.mem_cons_of_mem x hzb)⟩
    have hsub' : ∀ z ∈ xs, z ∈ lA ++ lB := by
      intro z hz
      have hzx : z ≠ x := fun h => h1.1 (h ▸ hz)
      have hmem := hsub z (List.mem_cons_of_mem x hz)
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with hA | rfl | hB
      · exact Or.inl hA
      · exact absurd rfl hzx
      · exact Or.inr hB
    have hnn' : ∀ z ∈ lA ++ lB, 0 ≤ f z := fun z hz => by
      apply hnn; simp only [List.mem_append, List.mem_cons] at hz ⊢
      rcases hz with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inr hB)
    have hrec := ih (lA ++ lB) h1.2 hAB_nd hsub' hnn'
    rw [sumInt_append] at hrec
    rw [sumInt_cons, sumInt_append, sumInt_cons]
    omega

private def signBool (b : Bool) : Int := if b then -1 else 1

private theorem sumInt_linear_char {k : Nat} (χ : (Fin k → Bool) → Bool)
    (hlin : ∀ u v, χ (xorVec u v) = (χ u ^^ χ v)) :
    (∀ u, χ u = false) ∧ sumInt (allAssignments k) (fun u => signBool (χ u)) = (2 ^ k : Int) ∨
    (∃ u0, χ u0 = true) ∧ sumInt (allAssignments k) (fun u => signBool (χ u)) = 0 := by
  cases hf : (allAssignments k).find? χ with
  | none =>
    left
    have hall : ∀ u, χ u = false := fun u => by
      have h := List.find?_eq_none.mp hf u (mem_allAssignments k u)
      cases hcu : χ u
      · rfl
      · exact absurd hcu h
    refine ⟨hall, ?_⟩
    have hfn : (fun u => signBool (χ u)) = (fun _ => (1 : Int)) :=
      funext (fun u => by simp [hall u, signBool])
    rw [hfn, sumInt_const, allAssignments_length]
    simp [Int.natCast_pow]
  | some u0 =>
    right
    have hu0 : χ u0 = true := List.find?_some hf
    refine ⟨⟨u0, hu0⟩, ?_⟩
    -- Translation `u ↦ xorVec u u0` is a bijection negating `signBool (χ u)`!
    let shifted := (allAssignments k).map (fun u => xorVec u u0)
    have hsh_nd : shifted.Nodup := by
      have hgen : ∀ l : List (Fin k → Bool), l.Nodup → (l.map (fun u => xorVec u u0)).Nodup := by
        intro l hnd; induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, ih hnd.2⟩
          rintro ⟨b, hb, heq⟩
          have hba : b = a := by
            have := congrArg (fun z => xorVec z u0) heq
            simpa [xorVec_cancel_right] using this
          exact hnd.1 (hba ▸ hb)
      exact hgen (allAssignments k) (nodup_allAssignments k)
    have hsh_eq : ∀ z, z ∈ allAssignments k ↔ z ∈ shifted := by
      intro z
      constructor
      · intro _
        exact List.mem_map.mpr ⟨xorVec z u0, mem_allAssignments k _, xorVec_cancel_right z u0⟩
      · intro _
        exact mem_allAssignments k z
    have hS : sumInt (allAssignments k) (fun u => signBool (χ u)) =
        sumInt shifted (fun u => signBool (χ u)) :=
      sumInt_eq_of_nodup_equiv _ _ _ (nodup_allAssignments k) hsh_nd hsh_eq
    rw [sumInt_map] at hS
    have hneg : ∀ u, signBool (χ (xorVec u u0)) = -(signBool (χ u)) := fun u => by
      rw [hlin u u0, hu0]; cases χ u <;> rfl
    have hadd : sumInt (allAssignments k) (fun u => signBool (χ u) + signBool (χ (xorVec u u0))) = 0 := by
      have hfn : (fun u => signBool (χ u) + signBool (χ (xorVec u u0))) = (fun _ => (0 : Int)) :=
        funext (fun u => by rw [hneg u]; omega)
      rw [hfn, sumInt_const]; omega
    rw [sumInt_add] at hadd
    omega

/-- **Constructive Symplectic Sharpness Theorem (`innerProduct_affineDisperser`):**
    The `2m`-input inner-product function $I_m$ is an `(m + 1)`-dimensional affine disperser
    (proved constructively with zero `Classical.choice`, via symplectic character double-summation).
    Paired with `innerProduct_sizeLe` (`C_{B_2}(I_m) ≤ 2m - 1 = n - 1`), this certifies that
    pure affine dispersion at dimension $d = n/2 + 1$ cannot prove a lower bound above $n - 1$,
    matching `theorem_affine_disperser_3n` (`3n - 4d + 1 = n - 3`) to within 2 gates! -/
theorem innerProduct_affineDisperser (m : Nat) :
    AffineDisperser (m + 1) (innerProduct m) := by
  intro ψ
  -- Constructive check: if `innerProduct m ∘ ψ` were constant, derive `4 * 2^{2m} ≤ 2^{2m}`!
  let fψ : (Fin (m + 1) → Bool) → Bool := fun y => innerProduct m (ψ.eval y)
  let c0 := fψ (zeroVec (m + 1))
  cases hf : (allAssignments (m + 1)).find? (fun y => fψ y != c0) with
  | some y1 =>
    have hy1 : (fψ y1 != c0) = true := List.find?_some (p := fun y => fψ y != c0) hf
    exact ⟨y1, zeroVec (m + 1), by simpa [bne_iff_ne] using hy1⟩
  | none =>
    exfalso
    have hconst : ∀ y : Fin (m + 1) → Bool, innerProduct m (ψ.eval y) = c0 := fun y => by
      have h := List.find?_eq_none.mp hf y (mem_allAssignments (m + 1) y)
      change fψ y = c0
      cases h1 : fψ y <;> cases h2 : c0 <;> simp [h1, h2] at h ⊢
    let x0 := ψ.eval (zeroVec (m + 1))
    let L : (Fin (m + 1) → Bool) → (Fin (2 * m) → Bool) := fun y => xorVec (ψ.eval y) x0
    have hL_xor : ∀ y z, L (xorVec y z) = xorVec (L y) (L z) := by
      intro y z; funext r
      have haff := ψ.affine y z (zeroVec (m + 1)) r
      have harg : (fun i => (y i ^^ z i) ^^ zeroVec (m + 1) i) = xorVec y z :=
        funext (fun i => bool_xor_false _)
      rw [harg] at haff
      dsimp only [L, x0, xorVec]; rw [haff]
      cases ψ.eval y r <;> cases ψ.eval z r <;> cases ψ.eval (zeroVec (m + 1)) r <;> rfl
    have hL_inj : ∀ y z, L y = L z → y = z := by
      intro y z heq
      apply ψ.inj
      have := congrArg (fun v => xorVec v x0) heq
      simpa [L, xorVec_cancel_right] using this
    have hL_zero : L (zeroVec (m + 1)) = zeroVec (2 * m) := xorVec_self _
    -- Isotropy: `sympForm m (L y) (L z) = false` for ALL `y, z`!
    have hiso : ∀ y z : Fin (m + 1) → Bool, sympForm m (L y) (L z) = false := by
      intro y z
      have hpol := innerProduct_polar m x0 (L y) (L z)
      have h1 : xorVec x0 (L y) = ψ.eval y := by
        dsimp only [L]; rw [xorVec_comm x0, xorVec_cancel_right]
      have h2 : xorVec x0 (L z) = ψ.eval z := by
        dsimp only [L]; rw [xorVec_comm x0, xorVec_cancel_right]
      have h3 : xorVec (xorVec x0 (L y)) (L z) = ψ.eval (xorVec y z) := by
        rw [xorVec_assoc, ← hL_xor y z, xorVec_comm x0, xorVec_cancel_right]
      rw [h3, h1, h2, hconst (zeroVec (m + 1)), hconst y, hconst z, hconst (xorVec y z)] at hpol
      rw [← hpol]; cases c0 <;> rfl
    -- Double sum `S := ∑_{w ∈ F_2^{2m}} ∑_{y ∈ F_2^{m+1}} (-1)^{sympForm m w (L y)}`!
    let S := sumInt (allAssignments (2 * m)) (fun w =>
      sumInt (allAssignments (m + 1)) (fun y => signBool (sympForm m w (L y))))
    -- Order 1: Swap sums → only `y = 0` contributes `2^(2m)`, all `y ≠ 0` contribute `0`!
    have hS_eq : S = (2 ^ (2 * m) : Int) := by
      dsimp only [S]
      rw [sumInt_swap]
      have hterm : ∀ y : Fin (m + 1) → Bool,
          sumInt (allAssignments (2 * m)) (fun w => signBool (sympForm m w (L y))) =
          if y = zeroVec (m + 1) then (2 ^ (2 * m) : Int) else 0 := by
        intro y
        by_cases hy0 : y = zeroVec (m + 1)
        · subst hy0
          simp only [↓reduceIte]
          have hfn : (fun w => signBool (sympForm m w (L (zeroVec (m + 1))))) = (fun _ => (1 : Int)) :=
            funext (fun w => by rw [hL_zero, sympForm_zero_right]; rfl)
          rw [hfn, sumInt_const, allAssignments_length]
          simp [Int.natCast_pow]
        · simp only [hy0, ↓reduceIte]
          have hLy_nz : L y ≠ zeroVec (2 * m) := fun h => hy0 (hL_inj y (zeroVec (m + 1)) (h.trans hL_zero.symm))
          rcases sympForm_nondeg m (L y) hLy_nz with ⟨w0, hw0⟩
          rcases sumInt_linear_char (fun w => sympForm m w (L y))
              (fun u v => sympForm_xor_left m u v (L y)) with ⟨hall, _⟩ | ⟨_, hsum0⟩
          · exact absurd hw0 (by rw [hall w0]; decide)
          · exact hsum0
      have hfn : (fun y => sumInt (allAssignments (2 * m)) (fun w => signBool (sympForm m w (L y)))) =
          (fun y => if y = zeroVec (m + 1) then (2 ^ (2 * m) : Int) else 0) := funext hterm
      rw [hfn]
      have hsingle : ∀ (l : List (Fin (m + 1) → Bool)), l.Nodup →
          sumInt l (fun y => if y = zeroVec (m + 1) then (2 ^ (2 * m) : Int) else 0) =
          if zeroVec (m + 1) ∈ l then (2 ^ (2 * m) : Int) else 0 := by
        intro l hnd; induction l with
        | nil => simp [sumInt]
        | cons a tl ih =>
          rw [List.nodup_cons] at hnd
          rw [sumInt_cons, ih hnd.2]
          by_cases ha : a = zeroVec (m + 1)
          · subst ha; simp [hnd.1]
          · have hne : zeroVec (m + 1) ≠ a := fun h => ha h.symm
            simp [ha, hne]
      rw [hsingle (allAssignments (m + 1)) (nodup_allAssignments (m + 1))]
      simp [mem_allAssignments]
    -- Order 2: Every `w` gives `≥ 0`, and every `w = L z` (`2^{m+1}` distinct values!) gives `2^{m+1}`!
    let inner : (Fin (2 * m) → Bool) → Int := fun w =>
      sumInt (allAssignments (m + 1)) (fun y => signBool (sympForm m w (L y)))
    have hinner_nn : ∀ w, 0 ≤ inner w := fun w => by
      rcases sumInt_linear_char (fun y => sympForm m w (L y))
          (fun y1 y2 => by rw [hL_xor, sympForm_xor_right]) with ⟨_, hpos⟩ | ⟨_, h0⟩
      · dsimp only [inner]; rw [hpos]; exact Int.natCast_nonneg _
      · dsimp only [inner]; rw [h0]; exact Int.le_refl 0
    have hinner_im : ∀ z : Fin (m + 1) → Bool, inner (L z) = (2 ^ (m + 1) : Int) := fun z => by
      dsimp only [inner]
      have hfn : (fun y => signBool (sympForm m (L z) (L y))) = (fun _ => (1 : Int)) :=
        funext (fun y => by rw [hiso z y]; rfl)
      rw [hfn, sumInt_const, allAssignments_length]
      simp [Int.natCast_pow]
    let imL := (allAssignments (m + 1)).map L
    have himL_nd : imL.Nodup := by
      have hgen : ∀ l : List (Fin (m + 1) → Bool), l.Nodup → (l.map L).Nodup := by
        intro l hnd; induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          exact ⟨fun ⟨b, hb, heq⟩ => hnd.1 (hL_inj b a heq ▸ hb), ih hnd.2⟩
      exact hgen (allAssignments (m + 1)) (nodup_allAssignments (m + 1))
    have hS_ge : sumInt imL inner ≤ S :=
      sumInt_nonneg_sublist_le inner imL (allAssignments (2 * m)) himL_nd
        (nodup_allAssignments (2 * m)) (fun w _ => mem_allAssignments (2 * m) w)
        (fun w _ => hinner_nn w)
    have himL_sum : sumInt imL inner = (2 ^ (m + 1) : Int) * (2 ^ (m + 1) : Int) := by
      dsimp only [imL]
      rw [sumInt_map]
      have hfn : (fun z => inner (L z)) = (fun _ => (2 ^ (m + 1) : Int)) := funext hinner_im
      rw [hfn, sumInt_const, allAssignments_length]
      simp [Int.natCast_pow]
    rw [himL_sum, hS_eq] at hS_ge
    -- Now `2^(m+1) * 2^(m+1) ≤ 2^(2m)`, i.e. `4 * 2^(2m) ≤ 2^(2m)`, contradiction!
    have hnat : 2 ^ (m + 1) * 2 ^ (m + 1) ≤ 2 ^ (2 * m) := by
      have : ((2 ^ (m + 1) * 2 ^ (m + 1) : Nat) : Int) ≤ ((2 ^ (2 * m) : Nat) : Int) := by
        simpa [Int.natCast_mul, Int.natCast_pow] using hS_ge
      exact Int.ofNat_le.mp this
    have hmul : 2 ^ (m + 1) * 2 ^ (m + 1) = 4 * 2 ^ (2 * m) := by
      rw [← Nat.pow_add, show (m + 1) + (m + 1) = 2 * m + 2 by omega, Nat.pow_add, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by omega)
    omega

/-! ### Non-Vacuity & Tightness of the Period-Free Disperser Bound at Full Dimension (`d = n`) -/

/-- At full dimension `d = n`, the period-free disperser property is just period-freeness:
    every `AffineEmb n n` is an affine bijection and transports translation periods. -/
theorem periodFreeDisperser_of_periodFree {n : Nat} {f : (Fin n → Bool) → Bool}
    (hpf : PeriodFree f) : PeriodFreeDisperser n f := by
  intro ψ v hv
  have hshift : ∀ y : Fin n → Bool, ψ.eval (xorVec y v) =
      xorVec (ψ.eval y) (xorVec (ψ.eval v) (ψ.eval (zeroVec n))) := by
    intro y
    funext r
    have h := ψ.affine y v (zeroVec n) r
    have harg : (fun i => (y i ^^ v i) ^^ zeroVec n i) = xorVec y v := by
      funext i; simp [xorVec, zeroVec]
    rw [harg] at h
    rw [h]
    simp only [xorVec, Bool.xor_assoc]
  have hw : xorVec (ψ.eval v) (ψ.eval (zeroVec n)) ≠ zeroVec n := by
    intro hw0
    exact hv (ψ.inj v (zeroVec n) ((xorVec_eq_zero_iff _ _).mp hw0))
  rcases hpf _ hw with ⟨z, hz⟩
  rcases affineEmb_surj_of_ge (Nat.le_refl n) ψ z with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  show f (ψ.eval (xorVec y v)) ≠ f (ψ.eval y)
  rw [hshift y, hy]
  exact hz

/-- The inner-product function $I_m$ has no nonzero translation period
    (non-degeneracy of the symplectic polar form `sympForm m`). -/
theorem innerProduct_periodFree (m : Nat) : PeriodFree (innerProduct m) := by
  intro v hv
  rcases sympForm_nondeg m v hv with ⟨w, hw⟩
  have hpol := innerProduct_polar m (zeroVec (2 * m)) w v
  rw [hw] at hpol
  by_cases h0 : innerProduct m (xorVec (zeroVec (2 * m)) v) = innerProduct m (zeroVec (2 * m))
  · refine ⟨xorVec (zeroVec (2 * m)) w, fun heq => ?_⟩
    rw [heq, h0] at hpol
    generalize innerProduct m (zeroVec (2 * m)) = a at hpol
    generalize innerProduct m (xorVec (zeroVec (2 * m)) w) = b at hpol
    cases a <;> cases b <;> exact absurd hpol (by decide)
  · exact ⟨zeroVec (2 * m), h0⟩

/-- **Non-vacuity of `PeriodFreeDisperser` (`innerProduct_periodFreeDisperser`):**
    $I_m$ is a full-dimensional (`d = n = 2m`) period-free disperser. -/
theorem innerProduct_periodFreeDisperser (m : Nat) :
    PeriodFreeDisperser (2 * m) (innerProduct m) :=
  periodFreeDisperser_of_periodFree (innerProduct_periodFree m)

/-- **Exact $B_2$ Complexity of Inner Product (`innerProduct_sizeGe`):**
    `theorem_periodFree_disperser_3n_minus_2d` at `d = n = 2m` gives `C_{B_2}(I_m) ≥ 2m - 1`,
    matching `innerProduct_sizeLe`, so `C_{B_2}(I_m) = 2m - 1 = n - 1` exactly. This coincides with
    the elementary `n - 1` bound for functions depending on all `n` inputs; its role here is to
    show that the period-free disperser bound is non-vacuous and tight at full dimension. -/
theorem innerProduct_sizeGe (m : Nat) (hm : 1 ≤ m) :
    Circuit.SizeGe (innerProduct m) (2 * m - 1) := by
  intro g c hcomp
  have h := theorem_periodFree_disperser_3n_minus_2d (n := 2 * m) (d := 2 * m) (by omega)
    (Nat.le_refl _) (innerProduct_periodFreeDisperser m) g c hcomp
  omega

end McspLean
