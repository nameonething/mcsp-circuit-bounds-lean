import Std

/-! A finite lifting theorem for zero sets of Boolean quadratic equations. -/
namespace VeroneseTransfer

/-- Each new coordinate j contributes its products with coordinates i < j. -/
inductive Slot : Nat → Type
  | old {p : Nat} : Slot p → Slot (p+1)
  | last {p : Nat} : Fin p → Slot (p+1)

def ends : {p : Nat} → Slot p → Fin p × Fin p
  | _+1, .old a => ((ends a).1.castSucc, (ends a).2.castSucc)
  | p+1, .last i => (i.castSucc, Fin.last p)

theorem ends_lt {p} (a : Slot p) : (ends a).1.val < (ends a).2.val := by
  induction a with
  | old a ih => exact ih
  | last i => exact i.isLt

theorem all_pairs {p} (i j : Fin p) (h : i.val < j.val) :
    ∃ a : Slot p, ends a = (i,j) := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih =>
    have hj := j.isLt
    let i' : Fin p := ⟨i.val, by omega⟩
    by_cases last : j.val = p
    · refine ⟨Slot.last i', Prod.ext (Fin.ext rfl) (Fin.ext ?_)⟩
      exact last.symm
    · let j' : Fin p := ⟨j.val, by omega⟩
      obtain ⟨a,ha⟩ := ih i' j' h
      refine ⟨Slot.old a, ?_⟩
      simp only [ends, ha]
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)

def slots : (p : Nat) → List (Slot p)
  | 0 => []
  | p+1 => (slots p).map Slot.old ++ (List.finRange p).map Slot.last

theorem mem_slots {p : Nat} (a : Slot p) : a ∈ slots p := by
  induction a with
  | old a ih => simp [slots, List.mem_map, ih]
  | last i => simp [slots, List.mem_map]

def pairCount : Nat → Nat
  | 0 => 0
  | p+1 => pairCount p + p

theorem slots_length (p : Nat) : (slots p).length = pairCount p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [slots,pairCount,ih]

theorem twice_pairCount (p : Nat) : 2 * pairCount p + p = p*p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [pairCount, Nat.mul_add, Nat.succ_mul, Nat.mul_succ]
    omega

abbrev Bits (p : Nat) := Fin p → Bool
abbrev Lifted (p : Nat) := Bits p × (Slot p → Bool)
abbrev Wire (p : Nat) := Sum (Fin p) (Slot p)

def monomial {p} (x : Bits p) (a : Slot p) : Bool := x (ends a).1 && x (ends a).2
def lift {p} (x : Bits p) : Lifted p := (x, monomial x)

def onLifted {p} (z : Lifted p) : Wire p → Bool
  | .inl i => z.1 i
  | .inr a => z.2 a

def onOriginal {p} (x : Bits p) : Wire p → Bool
  | .inl i => x i
  | .inr a => monomial x a

/-- A list of squarefree monomials downstairs, or a list of wires upstairs. -/
structure Form (p : Nat) where
  bias : Bool
  terms : List (Wire p)

def eval {p} (q : Form p) (value : Wire p → Bool) : Bool :=
  q.terms.foldr (fun i acc => Bool.xor (value i) acc) q.bias

theorem linearization {p} (q : Form p) (x : Bits p) :
    eval q (onLifted (lift x)) = eval q (onOriginal x) := by
  have h : onLifted (lift x) = onOriginal x := by
    funext a
    cases a <;> rfl
  rw [h]

structure RankTwo (p : Nat) where
  a : Form p
  b : Form p
  c : Form p

def zero {p} : Form p := ⟨false, []⟩
def wire {p} (i : Wire p) : Form p := ⟨false, [i]⟩
def rankEval {p} (e : RankTwo p) (z : Lifted p) : Bool :=
  Bool.xor (eval e.a (onLifted z) && eval e.b (onLifted z)) (eval e.c (onLifted z))

def productEq {p} (a : Slot p) : RankTwo p :=
  ⟨wire (.inl (ends a).1), wire (.inl (ends a).2), wire (.inr a)⟩
def affineEq {p} (q : Form p) : RankTwo p := ⟨zero,zero,q⟩

theorem productEq_iff {p} (a : Slot p) (z : Lifted p) :
    rankEval (productEq a) z = false ↔ z.2 a = monomial z.1 a := by
  have truth (u v : Bool) : (Bool.xor u v = false ↔ v = u) := by
    cases u <;> cases v <;> decide
  simpa [rankEval,productEq,eval,wire,onLifted,monomial] using
    truth (z.1 (ends a).1 && z.1 (ends a).2) (z.2 a)

theorem affineEq_eval {p} (q : Form p) (z : Lifted p) :
    rankEval (affineEq q) z = eval q (onLifted z) := by
  simp [rankEval, affineEq, zero, eval]

def liftedEquations {p} (qs : List (Form p)) : List (RankTwo p) :=
  (slots p).map productEq ++ qs.map affineEq

theorem liftedEquations_length {p} (qs : List (Form p)) :
    (liftedEquations qs).length = pairCount p + qs.length := by
  simp [liftedEquations, slots_length]

def originalZero {p} (qs : List (Form p)) (x : Bits p) : Prop :=
  ∀ q ∈ qs, eval q (onOriginal x) = false

def liftedZero {p} (qs : List (Form p)) (z : Lifted p) : Prop :=
  ∀ q ∈ liftedEquations qs, rankEval q z = false

theorem reflection {p} (qs : List (Form p)) (z : Lifted p) :
    liftedZero qs z ↔ z = lift z.1 ∧ originalZero qs z.1 := by
  constructor
  · intro hz
    have hg : z.2 = monomial z.1 := by
      funext a
      apply (productEq_iff a z).1
      apply hz
      exact List.mem_append_left _ (List.mem_map.mpr ⟨a, mem_slots a, rfl⟩)
    have hid : z = lift z.1 := Prod.ext rfl hg
    refine ⟨hid, ?_⟩
    intro q hq
    have h := hz (affineEq q) (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
    rw [affineEq_eval] at h
    calc
      eval q (onOriginal z.1) = eval q (onLifted (lift z.1)) := (linearization q z.1).symm
      _ = eval q (onLifted z) := congrArg (fun w => eval q (onLifted w)) hid.symm
      _ = false := h
  · rintro ⟨hid,h0⟩ e he
    change e ∈ (slots p).map productEq ++ qs.map affineEq at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_map.mp he with ⟨a,_,rfl⟩
      apply (productEq_iff a z).2
      exact congrArg (fun w : Lifted p => w.2 a) hid
    · rcases List.mem_map.mp he with ⟨q,hq,rfl⟩
      calc
        rankEval (affineEq q) z = eval q (onLifted z) := affineEq_eval q z
        _ = eval q (onLifted (lift z.1)) := congrArg (fun w => eval q (onLifted w)) hid
        _ = eval q (onOriginal z.1) := linearization q z.1
        _ = false := h0 q hq

theorem colored_zero_iff {p} (qs : List (Form p)) (h : Lifted p → Bool) (b : Bool) :
    (∃ z, liftedZero qs z ∧ h z = b) ↔
      ∃ x, originalZero qs x ∧ h (lift x) = b := by
  constructor
  · rintro ⟨z,hz,hb⟩
    obtain ⟨hid,hq⟩ := (reflection qs z).1 hz
    exact ⟨z.1,hq,(congrArg h hid).symm.trans hb⟩
  · rintro ⟨x,hx,hb⟩
    exact ⟨lift x, (reflection qs (lift x)).2 ⟨rfl,hx⟩, hb⟩

def up {p} (qs : List (Form p)) (h : Lifted p → Bool) (b : Bool)
    (x : {x // originalZero qs x ∧ h (lift x) = b}) :
    {z // liftedZero qs z ∧ h z = b} :=
  ⟨lift x.val, (reflection qs (lift x.val)).2 ⟨rfl,x.property.1⟩, x.property.2⟩

def down {p} (qs : List (Form p)) (h : Lifted p → Bool) (b : Bool)
    (z : {z // liftedZero qs z ∧ h z = b}) :
    {x // originalZero qs x ∧ h (lift x) = b} := by
  obtain ⟨hid,hq⟩ := (reflection qs z.val).1 z.property.1
  exact ⟨z.val.1, hq, (congrArg h hid).symm.trans z.property.2⟩

theorem color_bijection {p} (qs : List (Form p)) (h : Lifted p → Bool) (b : Bool) :
    (∀ x, down qs h b (up qs h b x) = x) ∧
    (∀ z, up qs h b (down qs h b z) = z) := by
  constructor
  · intro x
    apply Subtype.ext
    rfl
  · intro z
    apply Subtype.ext
    exact ((reflection qs z.val).1 z.property.1).1.symm

theorem equation_budget {p} (qs : List (Form p)) (hp : 1 ≤ p)
    (hq : qs.length ≤ p + pairCount p + 1) :
    (liftedEquations qs).length ≤ 2 * (p + pairCount p) := by
  rw [liftedEquations_length]
  omega

#print axioms twice_pairCount
#print axioms liftedEquations_length
#print axioms reflection
#print axioms colored_zero_iff
#print axioms color_bijection
#print axioms equation_budget

end VeroneseTransfer
