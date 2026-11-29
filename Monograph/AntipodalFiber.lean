/-!
# Exact key fibers of completed antipodal partial tables

A key pair (a,b) is admissible for a four-bit completion T when T(a,b)=0
and T(!a,!b)=1. The admissible set is empty, one point, or a full axis fiber.
Gluing these local conditions on a graph yields a coordinate subcube of the
space of key assignments, provided the completion has any compatible keys.
-/

namespace AntipodalFiber

structure Square where
  t00 : Bool
  t01 : Bool
  t10 : Bool
  t11 : Bool

def Square.eval (t : Square) : Bool → Bool → Bool
  | false, false => t.t00
  | false, true => t.t01
  | true, false => t.t10
  | true, true => t.t11

def admissible (t : Square) (a b : Bool) : Bool :=
  !(t.eval a b) && t.eval (!a) (!b)

inductive Shape where
  | empty
  | point (left right : Bool)
  | fixedLeft (value : Bool)
  | fixedRight (value : Bool)
  deriving DecidableEq

def classify (t : Square) : Shape :=
  match admissible t false false, admissible t false true,
        admissible t true false, admissible t true true with
  | true, true, _, _ => .fixedLeft false
  | _, _, true, true => .fixedLeft true
  | true, _, true, _ => .fixedRight false
  | _, true, _, true => .fixedRight true
  | true, _, _, _ => .point false false
  | _, true, _, _ => .point false true
  | _, _, true, _ => .point true false
  | _, _, _, true => .point true true
  | _, _, _, _ => .empty

def Shape.fits (s : Shape) (a b : Bool) : Bool :=
  match s with
  | .empty => false
  | .point l r => (a == l) && (b == r)
  | .fixedLeft l => a == l
  | .fixedRight r => b == r

/-- The exact classification for all 16 completed squares and all four keys. -/
theorem classify_exact (t : Square) (a b : Bool) :
    admissible t a b = (classify t).fits a b := by
  rcases t with ⟨t₀₀,t₀₁,t₁₀,t₁₁⟩
  cases t₀₀ <;> cases t₀₁ <;> cases t₁₀ <;> cases t₁₁ <;>
    cases a <;> cases b <;> decide

def Shape.leftReq : Shape → Option Bool
  | .point l _ | .fixedLeft l => some l
  | _ => none

def Shape.rightReq : Shape → Option Bool
  | .point _ r | .fixedRight r => some r
  | _ => none

private theorem fits_iff (s : Shape) (a b : Bool) :
    s.fits a b = true ↔ s ≠ .empty ∧
      (∀ z, s.leftReq = some z → a = z) ∧ (∀ z, s.rightReq = some z → b = z) := by
  cases s <;> simp [Shape.fits, Shape.leftReq, Shape.rightReq]

def Valid {E V R : Type} (u v : E → V) (T : E → R → Square) (K : V → R → Bool) : Prop :=
  ∀ e r, admissible (T e r) (K (u e) r) (K (v e) r) = true

def Forced {E V R : Type} (u v : E → V) (T : E → R → Square)
    (w : V) (r : R) (b : Bool) : Prop :=
  (∃ e, u e = w ∧ (classify (T e r)).leftReq = some b) ∨
  (∃ e, v e = w ∧ (classify (T e r)).rightReq = some b)

def Used {E V R : Type} (u v : E → V) (T : E → R → Square) (w : V) (r : R) : Prop :=
  ∃ b, Forced u v T w r b

/-- An assignment is valid precisely when every local shape is nonempty and
every coordinate equality read from the completed table holds. -/
theorem valid_iff_forced {E V R : Type} (u v : E → V) (T : E → R → Square)
    (K : V → R → Bool) :
    Valid u v T K ↔ (∀ e r, classify (T e r) ≠ .empty) ∧
      ∀ w r b, Forced u v T w r b → K w r = b := by
  constructor
  · intro valid
    have localConditions (e : E) (r : R) :=
      (fits_iff _ _ _).mp ((classify_exact _ _ _).symm.trans (valid e r))
    constructor
    · exact fun e r => (localConditions e r).1
    · intro w r b forced
      rcases forced with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩
      · exact (localConditions e r).2.1 b he
      · exact (localConditions e r).2.2 b he
  · rintro ⟨nonempty, assigned⟩ e r
    rw [classify_exact]
    apply (fits_iff _ _ _).mpr
    exact ⟨nonempty e r, fun b h => assigned _ _ _ (Or.inl ⟨e, rfl, h⟩),
      fun b h => assigned _ _ _ (Or.inr ⟨e, rfl, h⟩)⟩

/-- At each key position every valid completed table gives a vertex cover. -/
theorem forced_cover {E V R : Type} (u v : E → V) (T : E → R → Square)
    (K : V → R → Bool) (valid : Valid u v T K) (r : R) (e : E) :
    Used u v T (u e) r ∨ Used u v T (v e) r := by
  cases h : classify (T e r) with
  | empty =>
    exact False.elim (((valid_iff_forced u v T K).mp valid).1 e r h)
  | point l _ =>
    exact Or.inl ⟨l, Or.inl ⟨e, rfl, by simp [h, Shape.leftReq]⟩⟩
  | fixedLeft l =>
    exact Or.inl ⟨l, Or.inl ⟨e, rfl, by simp [h, Shape.leftReq]⟩⟩
  | fixedRight b =>
    exact Or.inr ⟨b, Or.inr ⟨e, rfl, by simp [h, Shape.rightReq]⟩⟩

/-- For a nonempty fiber, all and only the used coordinates must match any one
reference assignment. Every unused coordinate can be chosen independently. -/
theorem exact_subcube {E V R : Type} (u v : E → V) (T : E → R → Square)
    (reference K : V → R → Bool) (hRef : Valid u v T reference) :
    Valid u v T K ↔ ∀ w r, Used u v T w r → K w r = reference w r := by
  obtain ⟨nonempty, pinned⟩ := (valid_iff_forced u v T reference).mp hRef
  constructor
  · intro valid w r used
    obtain ⟨b, hb⟩ := used
    exact (((valid_iff_forced u v T K).mp valid).2 w r b hb).trans (pinned w r b hb).symm
  · intro agrees
    apply (valid_iff_forced u v T K).mpr
    exact ⟨nonempty, fun w r b forced => (agrees w r ⟨b, forced⟩).trans (pinned w r b forced)⟩

#print axioms classify_exact
#print axioms valid_iff_forced
#print axioms forced_cover
#print axioms exact_subcube

end AntipodalFiber
