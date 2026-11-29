import Std

/-!
Finite identities used by the affine cover argument. A list of affine equations
describes an affine flat, possibly empty. The unpruned three-way expansion below
counts exactly how many such flats cover each point. The last theorems give the
integer-scaled point and color bounds for any cover with a potential certificate.
-/
namespace FractionalAffine

abbrev Bits (n : Nat) := Fin n → Bool

inductive Aff (n : Nat) where
  | const (c : Bool)
  | var (i : Fin n)
  | add (a b : Aff n)

def Aff.eval {n} (x : Bits n) : Aff n → Bool
  | .const c => c
  | .var i => x i
  | .add a b => xor (a.eval x) (b.eval x)

structure ProductEq (n : Nat) where
  a : Aff n
  b : Aff n

def ProductEq.holds {n} (p : ProductEq n) (x : Bits n) : Bool :=
  !(p.a.eval x && p.b.eval x)

def clauses {n} (a b c : Aff n) : List (ProductEq n) :=
  [⟨.add (.const true) a, c⟩, ⟨a,.add b c⟩]

theorem clauses_agree {n} (a b c : Aff n) (x : Bits n) :
    (clauses a b c).all (fun e => e.holds x) =
      ((a.eval x && b.eval x) == c.eval x) := by
  simp only [clauses, List.all_cons, List.all_nil, ProductEq.holds, Aff.eval]
  cases a.eval x <;> cases b.eval x <;> cases c.eval x <;> rfl

abbrev Flat (n : Nat) := List (Aff n)

def pointOn {n} (x : Bits n) (f : Flat n) : Bool := f.all fun a => !(a.eval x)

def mass {n} (x : Bits n) (fs : List (Flat n)) : Nat :=
  (fs.map fun f => (pointOn x f).toNat).sum

theorem mass_append {n} (x : Bits n) (fs gs : List (Flat n)) :
    mass x (fs ++ gs) = mass x fs + mass x gs := by
  simp [mass, List.sum_append]

theorem mass_cut {n} (x : Bits n) (l : Aff n) (fs : List (Flat n)) :
    mass x (fs.map (l :: ·)) = if l.eval x then 0 else mass x fs := by
  induction fs with
  | nil => simp [mass]
  | cons f fs ih =>
    cases h : l.eval x <;> simp_all [mass, pointOn]

def flats {n} : List (ProductEq n) → List (Flat n)
  | [] => [[]]
  | p :: ps =>
    let rest := flats ps
    let other := Aff.add (.const true) (.add p.a p.b)
    rest.map (p.a :: ·) ++ rest.map (p.b :: ·) ++ rest.map (other :: ·)

private theorem choice_count (a b ok : Bool) (w : Nat) :
    let z := if ok then w else 0
    (if a then 0 else z) + (if b then 0 else z) +
      (if xor true (xor a b) then 0 else z) =
        if (!(a && b) && ok) then w*2 else 0 := by
  cases a <;> cases b <;> cases ok <;> simp [Nat.mul_two]

theorem exact_multiplicity {n} (x : Bits n) (ps : List (ProductEq n)) :
    mass x (flats ps) =
      if ps.all (fun p => p.holds x) then 2^ps.length else 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [flats, mass_append, mass_cut, List.length_cons, List.all_cons,
      ProductEq.holds, Aff.eval, ih, Nat.pow_succ]
    exact choice_count _ _ (ps.all (fun e => e.holds x)) _

/-- The affine involution exchanging two zeros, stated in terms of translation
by their difference t. The caller supplies the involution and derivative laws. -/
theorem swap_zeros {α : Type} (shift : α → α) (q b : α → Bool)
    (shift_twice : ∀ x, shift (shift x) = x)
    (same : ∀ x, b (shift x) = b x)
    (derivative : ∀ x, q (shift x) = xor (q x) (b x)) :
    let swap := fun x => if b x then x else shift x
    (∀ x, swap (swap x) = x) ∧ (∀ x, q (swap x) = q x) ∧
    (∀ x, b x = false → swap x = shift x) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases h : b x <;> simp [h, same, shift_twice]
  · intro x
    cases h : b x <;> simp [h, derivative]
  · intro x hx
    simp [hx]

/-- Put a = u/v in the potential and j = k−1. Clearing denominators
converts the short-flat bound into a natural-number inequality. -/
theorem short_flat (d j n u v : Nat) (hd : d ≤ j) (hn : d ≤ n) (ratio : u ≤ 2*v) :
    (2^d * v^n) * u^j ≤ (v^(n-d) * u^d) * (2*v)^j := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := Nat.pow_le_pow_left ratio s
  simp only [Nat.add_sub_cancel_left, Nat.pow_add, Nat.mul_pow]
  calc
    2^d*(v^d*v^t)*(u^d*u^s) ≤ 2^d*(v^d*v^t)*(u^d*((2*v)^s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = _ := by simp only [Nat.mul_pow]; ac_rfl

structure Cell where
  points : Nat
  color : Nat
  potential : Nat

/-- The parameters P/Q describe a color fraction. Each large cell meets
that fraction. K times the points on each remaining cell fit B times its
potential. The expression is linear in the masses, so integer weights can
be incorporated into every field of a cell. -/
theorem weighted_color (cells : List Cell) (P Q K B : Nat)
    (localBound : ∀ t ∈ cells,
      P*t.points ≤ Q*t.color ∨ K*t.points ≤ B*t.potential) :
    P*K*(cells.map Cell.points).sum ≤ Q*K*(cells.map Cell.color).sum +
      P*B*(cells.map Cell.potential).sum := by
  induction cells with
  | nil => simp
  | cons t cells ih =>
    have tail := ih (fun a ha => localBound a (List.mem_cons_of_mem t ha))
    have head : P*K*t.points ≤ Q*K*t.color + P*B*t.potential := by
      rcases localBound t (by simp) with h | h
      · have hh := Nat.mul_le_mul_right K h
        calc
          P*K*t.points = P*t.points*K := by ac_rfl
          _ ≤ Q*t.color*K := hh
          _ ≤ Q*K*t.color + P*B*t.potential := by
            rw [Nat.mul_right_comm Q t.color K]
            omega
      · have hh := Nat.mul_le_mul_left P h
        calc
          P*K*t.points = P*(K*t.points) := Nat.mul_assoc .. 
          _ ≤ P*(B*t.potential) := hh
          _ ≤ Q*K*t.color + P*B*t.potential := by
            rw [← Nat.mul_assoc]
            omega
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

#print axioms clauses_agree
#print axioms exact_multiplicity
#print axioms swap_zeros
#print axioms short_flat
#print axioms weighted_color

end FractionalAffine
