/-!
# Full Binary Basis ($B_2$) Boolean Circuits & Gate-Elimination Surgery

Zero-dependency Lean 4 formalization of acyclic fan-in-2 circuits over the full
binary basis $B_2$ with unbounded fan-out, free constants, and free input/output
negations.
-/

namespace McspLean

/-- All 16 binary Boolean operations, represented by their 4 truth-table bits. -/
structure Op2 where
  f00 : Bool
  f01 : Bool
  f10 : Bool
  f11 : Bool
  deriving DecidableEq, Repr

namespace Op2

def eval (op : Op2) (a b : Bool) : Bool :=
  match a, b with
  | false, false => op.f00
  | false, true  => op.f01
  | true,  false => op.f10
  | true,  true  => op.f11

def const (c : Bool) : Op2 := ⟨c, c, c, c⟩
def andOp : Op2 := ⟨false, false, false, true⟩
def orOp  : Op2 := ⟨false, true, true, true⟩
def xorOp : Op2 := ⟨false, true, true, false⟩

def negLeft (op : Op2) : Op2 := ⟨op.f10, op.f11, op.f00, op.f01⟩
def negRight (op : Op2) : Op2 := ⟨op.f01, op.f00, op.f11, op.f10⟩
def negOut (op : Op2) : Op2 := ⟨!op.f00, !op.f01, !op.f10, !op.f11⟩
def swap (op : Op2) : Op2 := ⟨op.f00, op.f10, op.f01, op.f11⟩

/-- Replace left input by constant `c`, ignoring the new left operand. -/
def fixLeftOp (op : Op2) (c : Bool) : Op2 :=
  ⟨op.eval c false, op.eval c true, op.eval c false, op.eval c true⟩

/-- Replace right input by constant `c`, ignoring the new right operand. -/
def fixRightOp (op : Op2) (c : Bool) : Op2 :=
  ⟨op.eval false c, op.eval false c, op.eval true c, op.eval true c⟩

/-- An operation is XOR-type iff it computes `a ^^ b` or `!(a ^^ b)`. -/
def isXor (op : Op2) : Bool :=
  (op.f00 == op.f11) && (op.f01 == op.f10) && (op.f00 != op.f01)

/-- An operation is nonlinear (essential in both inputs, non-XOR) iff it has odd weight. -/
def isNonlinear (op : Op2) : Bool :=
  op.f00 ^^ op.f01 ^^ op.f10 ^^ op.f11

/-- An operation is degenerate iff it depends on at most one input (constant or unary). -/
def isDegenerate (op : Op2) : Bool :=
  !op.isXor && !op.isNonlinear

@[simp] theorem eval_negLeft (op : Op2) (a b : Bool) :
    op.negLeft.eval a b = op.eval (!a) b := by
  cases a <;> cases b <;> rfl

@[simp] theorem eval_negRight (op : Op2) (a b : Bool) :
    op.negRight.eval a b = op.eval a (!b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem eval_negOut (op : Op2) (a b : Bool) :
    op.negOut.eval a b = !(op.eval a b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem eval_swap (op : Op2) (a b : Bool) :
    op.swap.eval a b = op.eval b a := by
  cases a <;> cases b <;> rfl

@[simp] theorem eval_fixLeftOp (op : Op2) (c a b : Bool) :
    (op.fixLeftOp c).eval a b = op.eval c b := by
  cases c <;> cases a <;> cases b <;> rfl

@[simp] theorem eval_fixRightOp (op : Op2) (c a b : Bool) :
    (op.fixRightOp c).eval a b = op.eval a c := by
  cases c <;> cases a <;> cases b <;> rfl

@[simp] theorem eval_xorOp (a b : Bool) :
    xorOp.eval a b = (a ^^ b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem eval_andOp (a b : Bool) :
    andOp.eval a b = (a && b) := by
  cases a <;> cases b <;> rfl

/-- Apply a Boolean polarity flag: `applyNeg false b = b`, `applyNeg true b = !b`. -/
def applyNeg (neg : Bool) (b : Bool) : Bool :=
  if neg then !b else b

@[simp] theorem applyNeg_false (b : Bool) : applyNeg false b = b := rfl
@[simp] theorem applyNeg_true (b : Bool) : applyNeg true b = !b := rfl

theorem applyNeg_applyNeg (n1 n2 b : Bool) :
    applyNeg n1 (applyNeg n2 b) = applyNeg (n1 ^^ n2) b := by
  cases n1 <;> cases n2 <;> cases b <;> rfl

/-- Absorb an optional negation on the left operand. -/
def absorbLeft (op : Op2) (neg : Bool) : Op2 :=
  if neg then op.negLeft else op

/-- Absorb an optional negation on the right operand. -/
def absorbRight (op : Op2) (neg : Bool) : Op2 :=
  if neg then op.negRight else op

@[simp] theorem eval_absorbLeft (op : Op2) (neg a b : Bool) :
    (op.absorbLeft neg).eval a b = op.eval (applyNeg neg a) b := by
  cases neg <;> simp [absorbLeft]

@[simp] theorem eval_absorbRight (op : Op2) (neg a b : Bool) :
    (op.absorbRight neg).eval a b = op.eval a (applyNeg neg b) := by
  cases neg <;> simp [absorbRight]

/-- Every unary Boolean function is either constant or `applyNeg neg`. -/
theorem unary_classification (u : Bool → Bool) :
    (∃ c : Bool, ∀ x, u x = c) ∨ (∃ neg : Bool, ∀ x, u x = applyNeg neg x) := by
  cases h0 : u false <;> cases h1 : u true
  · left; exact ⟨false, fun x => by cases x <;> assumption⟩
  · right; exact ⟨false, fun x => by cases x <;> assumption⟩
  · right; exact ⟨true, fun x => by cases x <;> assumption⟩
  · left; exact ⟨true, fun x => by cases x <;> assumption⟩

/-- Every degenerate binary op is constant, unary in `a`, or unary in `b`. -/
theorem degenerate_classification (op : Op2) (h : op.isDegenerate = true) :
    (∃ c : Bool, ∀ a b, op.eval a b = c) ∨
    (∃ neg : Bool, ∀ a b, op.eval a b = applyNeg neg a) ∨
    (∃ neg : Bool, ∀ a b, op.eval a b = applyNeg neg b) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> revert h <;> decide

/-- Every nonlinear op has a canalizing value on the left input and on the right input. -/
theorem nonlinear_canalize_left (op : Op2) (h : op.isNonlinear = true) :
    ∃ c v : Bool, ∀ b, op.eval c b = v := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> revert h <;> decide

theorem nonlinear_canalize_right (op : Op2) (h : op.isNonlinear = true) :
    ∃ c v : Bool, ∀ a, op.eval a c = v := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> revert h <;> decide

theorem xor_classification (op : Op2) (h : op.isXor = true) :
    ∃ neg : Bool, ∀ a b, op.eval a b = applyNeg neg (a ^^ b) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> revert h <;> decide

end Op2

/-- A gate at topological position `k` reads two earlier wires in `Fin (n + k)`. -/
structure Gate (n k : Nat) where
  op  : Op2
  lhs : Fin (n + k)
  rhs : Fin (n + k)
  deriving DecidableEq, Repr

/-- Circuit output: either a free constant or a (possibly negated) wire. -/
inductive OutRef (n g : Nat) where
  | const (b : Bool) : OutRef n g
  | wire (w : Fin (n + g)) (neg : Bool) : OutRef n g
  deriving DecidableEq, Repr

/-- An acyclic $B_2$ circuit with `n` primary inputs and `g` fan-in-2 gates. -/
structure Circuit (n g : Nat) where
  gates : (k : Fin g) → Gate n k.val
  out   : OutRef n g

namespace Circuit

/-- Evaluate wire `w : Fin (n + g)` on input assignment `x : Fin n → Bool`. -/
def evalWire {n g : Nat} (c : Circuit n g) (x : Fin n → Bool) (w : Fin (n + g)) : Bool :=
  if h : w.val < n then
    x ⟨w.val, h⟩
  else
    let k : Fin g := ⟨w.val - n, by omega⟩
    let gt := c.gates k
    gt.op.eval
      (c.evalWire x ⟨gt.lhs.val, by omega⟩)
      (c.evalWire x ⟨gt.rhs.val, by omega⟩)
termination_by w.val
decreasing_by
  · have := gt.lhs.isLt; omega
  · have := gt.rhs.isLt; omega

theorem evalWire_input {n g : Nat} (c : Circuit n g) (x : Fin n → Bool) (i : Fin n) :
    c.evalWire x ⟨i.val, by omega⟩ = x i := by
  rw [evalWire]
  simp [i.isLt]

/-- Embed a gate operand `u : Fin (n + k)` into `Fin (n + g)` when `k < g`. -/
def castWire {n k g : Nat} (hk : k < g) (u : Fin (n + k)) : Fin (n + g) :=
  ⟨u.val, by have := u.isLt; omega⟩

theorem evalWire_gate {n g : Nat} (c : Circuit n g) (x : Fin n → Bool) (k : Fin g) :
    c.evalWire x ⟨n + k.val, by omega⟩ =
      (c.gates k).op.eval
        (c.evalWire x (castWire k.isLt (c.gates k).lhs))
        (c.evalWire x (castWire k.isLt (c.gates k).rhs)) := by
  conv => lhs; rw [evalWire]
  have h1 : ¬ (n + k.val < n) := by omega
  simp only [h1, ↓reduceDIte]
  have hfun : ∀ k1 k2 : Fin g, k1 = k2 →
      (c.gates k1).op.eval
        (c.evalWire x (castWire k1.isLt (c.gates k1).lhs))
        (c.evalWire x (castWire k1.isLt (c.gates k1).rhs)) =
      (c.gates k2).op.eval
        (c.evalWire x (castWire k2.isLt (c.gates k2).lhs))
        (c.evalWire x (castWire k2.isLt (c.gates k2).rhs)) := by
    intro k1 k2 h; subst h; rfl
  exact hfun ⟨n + k.val - n, by omega⟩ k (Fin.ext (Nat.add_sub_cancel_left n k.val))

/-- Evaluate the circuit output on input `x`. -/
def eval {n g : Nat} (c : Circuit n g) (x : Fin n → Bool) : Bool :=
  match c.out with
  | OutRef.const b      => b
  | OutRef.wire w neg   => Op2.applyNeg neg (c.evalWire x w)

/-- Circuit `c` computes Boolean function `f`. -/
def Computes {n g : Nat} (c : Circuit n g) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, c.eval x = f x

/-- Universal size lower bound: every $B_2$ circuit computing `f` has at least `s` gates. -/
def SizeGe {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∀ g (c : Circuit n g), c.Computes f → s ≤ g

/-- Size upper bound: there exists a $B_2$ circuit of size `≤ s` computing `f`. -/
def SizeLe {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∃ g, g ≤ s ∧ ∃ c : Circuit n g, c.Computes f

/-! ### Unified Gate-Deletion Surgery (`WireRep` & `elimGate`) -/

/-- Index shift down after removing gate `k : Fin g` (wire `n + k`). -/
def shiftDown {n g : Nat} (k : Fin g) (w : Fin (n + g)) (hw : w.val ≠ n + k.val) :
    Fin (n + (g - 1)) :=
  if h : w.val < n + k.val then
    ⟨w.val, by omega⟩
  else
    ⟨w.val - 1, by omega⟩

/-- Replacement specification for deleting gate `k` (wire `n + k`). -/
inductive WireRep (n kval : Nat) where
  | const (b : Bool) (hn : 0 < n) : WireRep n kval
  | wire (w : Fin (n + kval)) (neg : Bool) : WireRep n kval

/-- Rewrite a single gate `gt` at index `j + 1` (`j ≥ k`) when wire `n + k` is deleted via `rep`. -/
def rewriteGate {n kval j : Nat} (hjk : kval ≤ j) (rep : WireRep n kval)
    (gt : Gate n (j + 1)) : Gate n j :=
  have hl_lt : gt.lhs.val < n + (j + 1) := gt.lhs.isLt
  have hr_lt : gt.rhs.val < n + (j + 1) := gt.rhs.isLt
  let (op1, l1) : Op2 × Fin (n + j) :=
    if hl : gt.lhs.val = n + kval then
      match rep with
      | WireRep.const b hn   => (gt.op.fixLeftOp b, ⟨0, by omega⟩)
      | WireRep.wire rw rneg => (gt.op.absorbLeft rneg, ⟨rw.val, by have := rw.isLt; omega⟩)
    else if hl2 : gt.lhs.val < n + kval then
      (gt.op, ⟨gt.lhs.val, by omega⟩)
    else
      (gt.op, ⟨gt.lhs.val - 1, by omega⟩)
  let (op2, r2) : Op2 × Fin (n + j) :=
    if hr : gt.rhs.val = n + kval then
      match rep with
      | WireRep.const b hn   => (op1.fixRightOp b, ⟨0, by omega⟩)
      | WireRep.wire rw rneg => (op1.absorbRight rneg, ⟨rw.val, by have := rw.isLt; omega⟩)
    else if hr2 : gt.rhs.val < n + kval then
      (op1, ⟨gt.rhs.val, by omega⟩)
    else
      (op1, ⟨gt.rhs.val - 1, by omega⟩)
  ⟨op2, l1, r2⟩

/-- Delete gate `k : Fin g` using replacement `rep : WireRep n k.val`. -/
def elimGate {n g : Nat} (c : Circuit n g) (k : Fin g) (rep : WireRep n k.val) :
    Circuit n (g - 1) where
  gates := fun j =>
    if hj : j.val < k.val then
      let gt := c.gates ⟨j.val, by omega⟩
      ⟨gt.op, ⟨gt.lhs.val, by have := gt.lhs.isLt; omega⟩,
              ⟨gt.rhs.val, by have := gt.rhs.isLt; omega⟩⟩
    else
      rewriteGate (by omega) rep (c.gates ⟨j.val + 1, by omega⟩)
  out :=
    match c.out with
    | OutRef.const b => OutRef.const b
    | OutRef.wire w neg =>
      if hw : w.val = n + k.val then
        match rep with
        | WireRep.const b _    => OutRef.const (Op2.applyNeg neg b)
        | WireRep.wire rw rneg => OutRef.wire ⟨rw.val, by have := rw.isLt; omega⟩ (neg ^^ rneg)
      else
        OutRef.wire (shiftDown k w hw) neg

theorem gates_elimGate_lt {n g : Nat} (c : Circuit n g) (k : Fin g) (rep : WireRep n k.val)
    (j : Fin (g - 1)) (hj : j.val < k.val) :
    (c.elimGate k rep).gates j =
      let gt := c.gates ⟨j.val, by omega⟩
      ⟨gt.op, ⟨gt.lhs.val, by have := gt.lhs.isLt; omega⟩,
              ⟨gt.rhs.val, by have := gt.rhs.isLt; omega⟩⟩ := by
  simp [elimGate, hj]

theorem gates_elimGate_ge {n g : Nat} (c : Circuit n g) (k : Fin g) (rep : WireRep n k.val)
    (j : Fin (g - 1)) (hj : ¬ j.val < k.val) :
    (c.elimGate k rep).gates j = rewriteGate (by omega) rep (c.gates ⟨j.val + 1, by omega⟩) := by
  simp [elimGate, hj]

theorem out_elimGate {n g : Nat} (c : Circuit n g) (k : Fin g) (rep : WireRep n k.val) :
    (c.elimGate k rep).out =
      match c.out with
      | OutRef.const b => OutRef.const b
      | OutRef.wire w neg =>
        if hw : w.val = n + k.val then
          match rep with
          | WireRep.const b _    => OutRef.const (Op2.applyNeg neg b)
          | WireRep.wire rw rneg => OutRef.wire ⟨rw.val, by have := rw.isLt; omega⟩ (neg ^^ rneg)
        else
          OutRef.wire (shiftDown k w hw) neg := rfl

/-- Semantic value of `rep` on circuit `c` at input `x`. -/
def WireRep.eval {n g : Nat} (c : Circuit n g) (k : Fin g) (x : Fin n → Bool) :
    WireRep n k.val → Bool
  | WireRep.const b _    => b
  | WireRep.wire rw rneg => Op2.applyNeg rneg (c.evalWire x ⟨rw.val, by have := rw.isLt; omega⟩)

/-- Master evaluation theorem for `elimGate` (covers wire-replace, const-replace, AND dead-gate). -/
theorem evalWire_elimGate {n g : Nat} (c : Circuit n g) (k : Fin g) (rep : WireRep n k.val)
    (x : Fin n → Bool)
    (hvalid : (c.evalWire x ⟨n + k.val, by omega⟩ = rep.eval c k x) ∨
              (∀ j : Fin g, (c.gates j).lhs.val ≠ n + k.val ∧ (c.gates j).rhs.val ≠ n + k.val)) :
    ∀ (w : Fin (n + (g - 1))),
      (c.elimGate k rep).evalWire x w =
        if hw : w.val < n + k.val then
          c.evalWire x ⟨w.val, by omega⟩
        else
          c.evalWire x ⟨w.val + 1, by omega⟩ := by
  have hmain : ∀ m (w : Fin (n + (g - 1))), w.val = m →
      (c.elimGate k rep).evalWire x w =
        if hw : w.val < n + k.val then
          c.evalWire x ⟨w.val, by omega⟩
        else
          c.evalWire x ⟨w.val + 1, by omega⟩ := by
    intro m
    refine Nat.strongRecOn m (fun m ih w hm => ?_)
    by_cases hlt : w.val < n
    · have h1 : w.val < n + k.val := by omega
      simp only [h1, ↓reduceDIte]
      rw [evalWire]; simp only [hlt, ↓reduceDIte]
      rw [evalWire]; simp only [hlt, ↓reduceDIte]
    · let j : Fin (g - 1) := ⟨w.val - n, by omega⟩
      have hjm : n + j.val = m := by dsimp [j]; omega
      have hw_eq : w = ⟨n + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hw_eq, evalWire_gate]
      by_cases hjk : j.val < k.val
      · have hwk : (⟨n + j.val, by omega⟩ : Fin (n + (g - 1))).val < n + k.val := by simp; omega
        simp only [hwk, ↓reduceDIte]
        have heq_rhs : (⟨n + j.val, by omega⟩ : Fin (n + g)) =
                       ⟨n + (⟨j.val, by omega⟩ : Fin g).val, by omega⟩ := rfl
        rw [heq_rhs, evalWire_gate, gates_elimGate_lt c k rep j hjk]
        simp only [castWire]
        let gt := c.gates ⟨j.val, by omega⟩
        have hl_lt : gt.lhs.val < n + j.val := gt.lhs.isLt
        have hr_lt : gt.rhs.val < n + j.val := gt.rhs.isLt
        have ihl := ih gt.lhs.val (by omega) ⟨gt.lhs.val, by omega⟩ rfl
        have ihr := ih gt.rhs.val (by omega) ⟨gt.rhs.val, by omega⟩ rfl
        simp only [show gt.lhs.val < n + k.val by omega,
                   show gt.rhs.val < n + k.val by omega, ↓reduceDIte] at ihl ihr
        rw [ihl, ihr]
      · have hwk : ¬ ((⟨n + j.val, by omega⟩ : Fin (n + (g - 1))).val < n + k.val) := by simp; omega
        simp only [hwk, ↓reduceDIte]
        have heq_rhs : (⟨n + j.val + 1, by omega⟩ : Fin (n + g)) =
                       ⟨n + (⟨j.val + 1, by omega⟩ : Fin g).val, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq_rhs, evalWire_gate, gates_elimGate_ge c k rep j hjk]
        simp only [castWire]
        have hvalid_j : (c.evalWire x ⟨n + k.val, by omega⟩ = rep.eval c k x) ∨
            ((c.gates ⟨j.val + 1, by omega⟩).lhs.val ≠ n + k.val ∧
             (c.gates ⟨j.val + 1, by omega⟩).rhs.val ≠ n + k.val) :=
          hvalid.imp id (fun h => h ⟨j.val + 1, by omega⟩)
        generalize c.gates ⟨j.val + 1, by omega⟩ = gt at hvalid_j ⊢
        have hgl_lt : gt.lhs.val < n + (j.val + 1) := gt.lhs.isLt
        have hgr_lt : gt.rhs.val < n + (j.val + 1) := gt.rhs.isLt
        -- Helper for evaluating any non-(n+k) operand via IH
        have eval_other : ∀ (u : Fin (n + (j.val + 1))) (hu : u.val ≠ n + k.val),
            (c.elimGate k rep).evalWire x
              (if hu2 : u.val < n + k.val then ⟨u.val, by omega⟩
               else ⟨u.val - 1, by have := u.isLt; omega⟩) =
            c.evalWire x ⟨u.val, by have := u.isLt; omega⟩ := by
          intro u hu
          have hu_lt : u.val < n + (j.val + 1) := u.isLt
          by_cases hu2 : u.val < n + k.val
          · simp only [hu2, ↓reduceDIte]
            have hiu := ih u.val (by omega) ⟨u.val, by omega⟩ rfl
            simp only [hu2, ↓reduceDIte] at hiu; exact hiu
          · simp only [hu2, ↓reduceDIte]
            have hiu := ih (u.val - 1) (by omega) ⟨u.val - 1, by omega⟩ rfl
            simp only [show ¬ (u.val - 1 < n + k.val) by omega, ↓reduceDIte] at hiu
            rw [hiu]; congr 1; exact Fin.ext (by simp; omega)
        -- Helper for evaluating wire n+k when it actually occurs
        have eval_at_k : (gt.lhs.val = n + k.val ∨ gt.rhs.val = n + k.val) →
            c.evalWire x ⟨n + k.val, by omega⟩ = rep.eval c k x := by
          intro hor
          rcases hvalid_j with hrep | ⟨hnl, hnr⟩
          · exact hrep
          · rcases hor with h | h
            · exact absurd h hnl
            · exact absurd h hnr
        -- Evaluate rw if rep is WireRep.wire
        have eval_rw : ∀ (rw : Fin (n + k.val)),
            (c.elimGate k rep).evalWire x ⟨rw.val, by have := rw.isLt; omega⟩ =
              c.evalWire x ⟨rw.val, by have := rw.isLt; omega⟩ := by
          intro rw
          have hrw_lt : rw.val < n + k.val := rw.isLt
          have hirw := ih rw.val (by omega) ⟨rw.val, by omega⟩ rfl
          simp only [hrw_lt, ↓reduceDIte] at hirw; exact hirw
        unfold rewriteGate
        by_cases hl : gt.lhs.val = n + k.val <;> by_cases hr : gt.rhs.val = n + k.val
        · have hk_val := eval_at_k (Or.inl hl)
          cases rep with
          | const b hn =>
            simp only [hl, hr, ↓reduceDIte, Op2.eval_fixRightOp, Op2.eval_fixLeftOp]
            rw [hk_val]; rfl
          | wire rw rneg =>
            simp only [hl, hr, ↓reduceDIte, Op2.eval_absorbRight, Op2.eval_absorbLeft]
            rw [eval_rw rw, hk_val]; rfl
        · have hk_val := eval_at_k (Or.inl hl)
          have hR := eval_other gt.rhs hr
          by_cases hr2 : gt.rhs.val < n + k.val <;> simp only [hr2, ↓reduceDIte] at hR
          · cases rep with
            | const b hn =>
              simp only [hl, hr, hr2, ↓reduceDIte, Op2.eval_fixLeftOp]
              rw [hk_val, hR]; rfl
            | wire rw rneg =>
              simp only [hl, hr, hr2, ↓reduceDIte, Op2.eval_absorbLeft]
              rw [eval_rw rw, hk_val, hR]; rfl
          · cases rep with
            | const b hn =>
              simp only [hl, hr, hr2, ↓reduceDIte, Op2.eval_fixLeftOp]
              rw [hk_val, hR]; rfl
            | wire rw rneg =>
              simp only [hl, hr, hr2, ↓reduceDIte, Op2.eval_absorbLeft]
              rw [eval_rw rw, hk_val, hR]; rfl
        · have hL := eval_other gt.lhs hl
          have hk_val := eval_at_k (Or.inr hr)
          by_cases hl2 : gt.lhs.val < n + k.val <;> simp only [hl2, ↓reduceDIte] at hL
          · cases rep with
            | const b hn =>
              simp only [hl, hl2, hr, ↓reduceDIte, Op2.eval_fixRightOp]
              rw [hL, hk_val]; rfl
            | wire rw rneg =>
              simp only [hl, hl2, hr, ↓reduceDIte, Op2.eval_absorbRight]
              rw [eval_rw rw, hL, hk_val]; rfl
          · cases rep with
            | const b hn =>
              simp only [hl, hl2, hr, ↓reduceDIte, Op2.eval_fixRightOp]
              rw [hL, hk_val]; rfl
            | wire rw rneg =>
              simp only [hl, hl2, hr, ↓reduceDIte, Op2.eval_absorbRight]
              rw [eval_rw rw, hL, hk_val]; rfl
        · have hL := eval_other gt.lhs hl
          have hR := eval_other gt.rhs hr
          by_cases hl2 : gt.lhs.val < n + k.val <;> by_cases hr2 : gt.rhs.val < n + k.val <;>
            simp only [hl, hl2, hr, hr2, ↓reduceDIte] at hL hR ⊢ <;>
            rw [hL, hR]
  exact fun w => hmain w.val w rfl

/-- Specializations with clean API: `elimGateWire`, `elimGateConst`, and `elimDeadGate`. -/
def elimGateWire {n g : Nat} (c : Circuit n g) (k : Fin g)
    (rwire : Fin (n + k.val)) (rneg : Bool) : Circuit n (g - 1) :=
  c.elimGate k (WireRep.wire rwire rneg)

def elimGateConst {n g : Nat} (hn : 0 < n) (c : Circuit n g) (k : Fin g) (rc : Bool) :
    Circuit n (g - 1) :=
  c.elimGate k (WireRep.const rc hn)

theorem eval_elimGateWire {n g : Nat} (c : Circuit n g) (k : Fin g)
    (rwire : Fin (n + k.val)) (rneg : Bool) (x : Fin n → Bool)
    (hrep : c.evalWire x ⟨n + k.val, by omega⟩ =
            Op2.applyNeg rneg (c.evalWire x ⟨rwire.val, by have := rwire.isLt; omega⟩)) :
    (c.elimGateWire k rwire rneg).eval x = c.eval x := by
  have hw := evalWire_elimGate c k (WireRep.wire rwire rneg) x (Or.inl hrep)
  unfold elimGateWire eval
  rw [out_elimGate]
  cases hout : c.out with
  | const b => rfl
  | wire w neg =>
    by_cases hwk : w.val = n + k.val
    · simp only [hwk, ↓reduceDIte]
      have h1 := hw ⟨rwire.val, by have := rwire.isLt; omega⟩
      simp only [rwire.isLt, ↓reduceDIte] at h1
      rw [h1]
      have hcw : c.evalWire x w = c.evalWire x ⟨n + k.val, by omega⟩ :=
        congrArg (c.evalWire x) (Fin.ext hwk)
      rw [hcw, hrep, Op2.applyNeg_applyNeg]
    · simp only [hwk, ↓reduceDIte]
      rw [hw (shiftDown k w hwk)]
      unfold shiftDown
      by_cases hlt : w.val < n + k.val
      · simp only [hlt, ↓reduceDIte]
      · simp only [hlt, show ¬ (w.val - 1 < n + k.val) by omega, ↓reduceDIte]
        have : (⟨w.val - 1 + 1, by omega⟩ : Fin (n + g)) = w := Fin.ext (by simp; omega)
        rw [this]

theorem eval_elimGateConst {n g : Nat} (hn : 0 < n) (c : Circuit n g) (k : Fin g)
    (rc : Bool) (x : Fin n → Bool)
    (hrep : c.evalWire x ⟨n + k.val, by omega⟩ = rc) :
    (c.elimGateConst hn k rc).eval x = c.eval x := by
  have hw := evalWire_elimGate c k (WireRep.const rc hn) x (Or.inl hrep)
  unfold elimGateConst eval
  rw [out_elimGate]
  cases hout : c.out with
  | const b => rfl
  | wire w neg =>
    by_cases hwk : w.val = n + k.val
    · simp only [hwk, ↓reduceDIte]
      have hcw : c.evalWire x w = c.evalWire x ⟨n + k.val, by omega⟩ :=
        congrArg (c.evalWire x) (Fin.ext hwk)
      rw [hcw, hrep]
    · simp only [hwk, ↓reduceDIte]
      rw [hw (shiftDown k w hwk)]
      unfold shiftDown
      by_cases hlt : w.val < n + k.val
      · simp only [hlt, ↓reduceDIte]
      · simp only [hlt, show ¬ (w.val - 1 < n + k.val) by omega, ↓reduceDIte]
        have : (⟨w.val - 1 + 1, by omega⟩ : Fin (n + g)) = w := Fin.ext (by simp; omega)
        rw [this]

theorem eval_elimDeadGate {n g : Nat} (hn : 0 < n) (c : Circuit n g) (k : Fin g)
    (hno_gate : ∀ j : Fin g, (c.gates j).lhs.val ≠ n + k.val ∧ (c.gates j).rhs.val ≠ n + k.val)
    (hno_out : ∀ w neg, c.out = OutRef.wire w neg → w.val ≠ n + k.val) (x : Fin n → Bool) :
    (c.elimGateConst hn k false).eval x = c.eval x := by
  have hw := evalWire_elimGate c k (WireRep.const false hn) x (Or.inr hno_gate)
  unfold elimGateConst eval
  rw [out_elimGate]
  cases hout : c.out with
  | const b => rfl
  | wire w neg =>
    have hwk := hno_out w neg hout
    simp only [hwk, ↓reduceDIte]
    rw [hw (shiftDown k w hwk)]
    unfold shiftDown
    by_cases hlt : w.val < n + k.val
    · simp only [hlt, ↓reduceDIte]
    · simp only [hlt, show ¬ (w.val - 1 < n + k.val) by omega, ↓reduceDIte]
      have : (⟨w.val - 1 + 1, by omega⟩ : Fin (n + g)) = w := Fin.ext (by simp; omega)
      rw [this]

/-! ### Pin-Count & Fan-Out Accounting -/

/-- Number of operand pins of gates in `c` that read wire `w`. -/
def fanout {n g : Nat} (c : Circuit n g) (w : Fin (n + g)) : Nat :=
  (List.finRange g).foldl (fun acc k =>
    acc + (if (c.gates k).lhs.val = w.val then 1 else 0)
        + (if (c.gates k).rhs.val = w.val then 1 else 0)) 0

theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x)]
    omega

/-- Exact pin-count identity: total fan-out across all `n + g` wires equals `2 * g`. -/
theorem sum_fanout {n g : Nat} (c : Circuit n g) :
    (List.finRange (n + g)).foldl (fun acc w => acc + c.fanout w) 0 = 2 * g := by
  have h1 : ∀ (ks : List (Fin g)),
      (List.finRange (n + g)).foldl (fun acc w =>
        acc + ks.foldl (fun a k =>
          a + (if (c.gates k).lhs.val = w.val then 1 else 0)
            + (if (c.gates k).rhs.val = w.val then 1 else 0)) 0) 0 = 2 * ks.length := by
    intro ks
    induction ks with
    | nil =>
      have hzero : ∀ (ws : List (Fin (n + g))), ws.foldl (fun acc _ => acc) 0 = 0 := by
        intro ws; induction ws with
        | nil => rfl
        | cons _ _ ih => exact ih
      simpa using hzero (List.finRange (n + g))
    | cons k ks ih =>
      have hind : ∀ (N t : Nat) (ht : t < N),
          (List.finRange N).foldl (fun acc w => acc + (if t = w.val then 1 else 0)) 0 = 1 := by
        intro N t ht
        have hgen : ∀ (M : Nat) (l : List (Fin M)) (hnd : l.Nodup) (x : Fin M),
            l.foldl (fun acc w => acc + (if x.val = w.val then 1 else 0)) 0 =
              if x ∈ l then 1 else 0 := by
          intro M l hnd x
          induction l with
          | nil => simp
          | cons y ys ihl =>
            rw [List.nodup_cons] at hnd
            simp only [List.foldl_cons, Nat.zero_add, List.mem_cons]
            rw [foldl_add_shift, ihl hnd.2]
            by_cases hxy : x = y
            · subst hxy; simp [hnd.1]
            · have hval : x.val ≠ y.val := fun h => hxy (Fin.ext h)
              simp [hxy, hval]
        have hmem : (⟨t, ht⟩ : Fin N) ∈ List.finRange N := List.mem_finRange _
        have := hgen N (List.finRange N) (List.nodup_finRange N) ⟨t, ht⟩
        simpa [hmem] using this
      have hsplit : ∀ (ws : List (Fin (n + g))) (f1 f2 : Fin (n + g) → Nat),
          ws.foldl (fun acc w => acc + (f1 w + f2 w)) 0 =
            ws.foldl (fun acc w => acc + f1 w) 0 + ws.foldl (fun acc w => acc + f2 w) 0 := by
        intro ws f1 f2
        induction ws with
        | nil => rfl
        | cons w ws ihw =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift ws (fun w => f1 w + f2 w),
              foldl_add_shift ws f1, foldl_add_shift ws f2, ihw]
          omega
      have hrewrite :
          (List.finRange (n + g)).foldl (fun acc w =>
            acc + (k :: ks).foldl (fun a k' =>
              a + (if (c.gates k').lhs.val = w.val then 1 else 0)
                + (if (c.gates k').rhs.val = w.val then 1 else 0)) 0) 0 =
          (List.finRange (n + g)).foldl (fun acc w =>
            acc + (((if (c.gates k).lhs.val = w.val then 1 else 0)
                  + (if (c.gates k).rhs.val = w.val then 1 else 0))
                  + ks.foldl (fun a k' =>
                      a + (if (c.gates k').lhs.val = w.val then 1 else 0)
                        + (if (c.gates k').rhs.val = w.val then 1 else 0)) 0)) 0 := by
        congr 1; funext acc w; congr 1
        simp only [List.foldl_cons, Nat.zero_add]
        have hshift := foldl_add_shift ks
          (fun k' => (if (c.gates k').lhs.val = w.val then 1 else 0)
                   + (if (c.gates k').rhs.val = w.val then 1 else 0))
          ((if (c.gates k).lhs.val = w.val then 1 else 0)
         + (if (c.gates k).rhs.val = w.val then 1 else 0))
        have heq_fn : (fun a k' => a + (if (c.gates k').lhs.val = w.val then 1 else 0)
                                     + (if (c.gates k').rhs.val = w.val then 1 else 0)) =
                      (fun a k' => a + ((if (c.gates k').lhs.val = w.val then 1 else 0)
                                     + (if (c.gates k').rhs.val = w.val then 1 else 0))) := by
          funext a k'; omega
        rw [heq_fn, hshift]
      rw [hrewrite, hsplit, hsplit, ih]
      have hl_lt : (c.gates k).lhs.val < n + g := by have := (c.gates k).lhs.isLt; omega
      have hr_lt : (c.gates k).rhs.val < n + g := by have := (c.gates k).rhs.isLt; omega
      rw [hind (n + g) _ hl_lt, hind (n + g) _ hr_lt]
      simp; omega
  simpa [fanout, List.length_finRange] using h1 (List.finRange g)

end Circuit
end McspLean
