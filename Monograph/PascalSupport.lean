import Std

/-!
# A support-product inequality for the binary Pascal transform

If a coefficient at a binary index of weight `k` occurs on either side of the
upper-subset transform, the input and output support sizes have product at
least `2 ^ k`. In characteristic two the transform is an involution, and the
difference between a table and its transform is fixed by the transform.
-/

namespace McspLean.PascalSupport

/-- The proof uses only the additive group laws and characteristic two. -/
structure BinaryAddition (α : Type u) where
  zero : α
  add : α → α → α
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_self : ∀ x, add x x = zero

/-- An index is a subset of the `n` coordinate positions. -/
inductive Index : Nat → Type
  | nil : Index 0
  | lo {n} : Index n → Index (n+1)
  | hi {n} : Index n → Index (n+1)

def Index.weight : {n : Nat} → Index n → Nat
  | _, .nil => 0
  | _, .lo i => i.weight
  | _, .hi i => i.weight + 1

abbrev Table (α : Type u) (n : Nat) := Index n → α

def low (f : Table α (n+1)) : Table α n := fun i => f (.lo i)
def high (f : Table α (n+1)) : Table α n := fun i => f (.hi i)
def plus (A : BinaryAddition α) (f g : Table α n) : Table α n := fun i => A.add (f i) (g i)

def support [DecidableEq α] (A : BinaryAddition α) : {n : Nat} → Table α n → Nat
  | 0, f => if f .nil = A.zero then 0 else 1
  | _+1, f => support A (low f) + support A (high f)

/-- The recursive upper binary Pascal transform sends `(u,v)` to `(Z(u+v), Zv)`. -/
def pascal (A : BinaryAddition α) : {n : Nat} → Table α n → Table α n
  | 0, f, .nil => f .nil
  | _+1, f, .lo i => pascal A (plus A (low f) (high f)) i
  | _+1, f, .hi i => pascal A (high f) i

/-- Sum over all index sets containing the given index. A zero bit admits both choices. -/
def supersetSum (A : BinaryAddition α) : {n : Nat} → Index n → Table α n → α
  | _, .nil, f => f .nil
  | _, .lo i, f => A.add (supersetSum A i (low f)) (supersetSum A i (high f))
  | _, .hi i, f => supersetSum A i (high f)

private theorem interchange (A : BinaryAddition α) (a b c d : α) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc a b, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d,
    ← A.add_assoc a c]

private theorem cancel_right (A : BinaryAddition α) (a b : α) : A.add (A.add a b) b = a := by
  rw [A.add_assoc, A.add_self, A.add_comm, A.zero_add]

theorem pascal_add (A : BinaryAddition α) : ∀ {n} (u v : Table α n),
    pascal A (plus A u v) = plus A (pascal A u) (pascal A v) := by
  intro n
  induction n with
  | zero => intro u v; funext i; cases i; rfl
  | succ n ih =>
    intro u v
    funext i
    cases i with
    | hi i => exact congrFun (ih (high u) (high v)) i
    | lo i =>
      change pascal A (plus A (low (plus A u v)) (high (plus A u v))) i = _
      have regroup : plus A (low (plus A u v)) (high (plus A u v)) =
          plus A (plus A (low u) (high u)) (plus A (low v) (high v)) := by
        funext j
        exact interchange A _ _ _ _
      rw [regroup, ih]
      rfl

theorem pascal_eq_supersetSum (A : BinaryAddition α) (i : Index n) :
    ∀ f : Table α n, pascal A f i = supersetSum A i f := by
  induction i with
  | nil => intro f; rfl
  | hi i ih => intro f; exact ih (high f)
  | lo i ih =>
    intro f
    change pascal A (plus A (low f) (high f)) i = _
    rw [pascal_add]
    change A.add (pascal A (low f) i) (pascal A (high f) i) = _
    rw [ih, ih]
    rfl

private theorem recover_low (A : BinaryAddition α) (u v : Table α n) :
    plus A (pascal A (plus A u v)) (pascal A v) = pascal A u := by
  rw [pascal_add]
  funext i
  exact cancel_right A _ _

theorem pascal_involution (A : BinaryAddition α) : ∀ {n} (f : Table α n),
    pascal A (pascal A f) = f := by
  intro n
  induction n with
  | zero => intro f; funext i; cases i; rfl
  | succ n ih =>
    intro f
    funext i
    cases i with
    | hi i => exact congrFun (ih (high f)) i
    | lo i =>
      change pascal A (plus A (pascal A (plus A (low f) (high f))) (pascal A (high f))) i = _
      rw [recover_low, ih]
      rfl

theorem support_add_le [DecidableEq α] (A : BinaryAddition α) : ∀ {n} (u v : Table α n),
    support A (plus A u v) ≤ support A u + support A v := by
  intro n
  induction n with
  | zero =>
    intro u v
    by_cases hs : plus A u v .nil = A.zero
    · simp [support, hs]
    · change (if plus A u v .nil = A.zero then 0 else 1) ≤
          (if u .nil = A.zero then 0 else 1) + (if v .nil = A.zero then 0 else 1)
      rw [ite_eq_right hs]
      by_cases hu : u .nil = A.zero
      · have hv : v .nil ≠ A.zero := by
          intro hv
          apply hs
          simp [plus, hu, hv, A.zero_add]
        simp [hu, hv]
      · simp [hu]
  | succ n ih =>
    intro u v
    have hl := ih (low u) (low v)
    have hh := ih (high u) (high v)
    change support A (plus A (low u) (low v)) + support A (plus A (high u) (high v)) ≤
      (support A (low u) + support A (high u)) + (support A (low v) + support A (high v))
    omega

private theorem low_support_le [DecidableEq α] (A : BinaryAddition α) (u v : Table α n) :
    support A (pascal A u) ≤ support A (pascal A (plus A u v)) + support A (pascal A v) := by
  have h := support_add_le A (pascal A (plus A u v)) (pascal A v)
  rwa [recover_low] at h

/-- Each nonzero input coefficient gives its own support-product bound. -/
theorem input_support_product [DecidableEq α] (A : BinaryAddition α) (i : Index n) :
    ∀ f : Table α n, f i ≠ A.zero → 2 ^ i.weight ≤ support A f * support A (pascal A f) := by
  induction i with
  | nil =>
    intro f h
    simp [support, pascal, Index.weight, h]
  | lo i ih =>
    intro f h
    have h₀ := ih (low f) h
    have h₁ := low_support_le A (low f) (high f)
    exact Nat.le_trans h₀ (Nat.mul_le_mul (Nat.le_add_right _ _) h₁)
  | hi i ih =>
    intro f h
    let u := low f
    let v := high f
    let x := support A (pascal A (plus A u v))
    let y := support A (pascal A v)
    have hv := ih v h
    change 2 ^ (i.weight + 1) ≤ (support A u + support A v) * (x+y)
    rw [Nat.pow_succ]
    by_cases hu : u i = A.zero
    · have hi : v i ≠ A.zero := h
      have hs : plus A u v i ≠ A.zero := by simpa [plus, hu, A.zero_add] using hi
      have leftCol : 2 ^ i.weight ≤ (support A u + support A v) * x :=
        Nat.le_trans (ih (plus A u v) hs) (Nat.mul_le_mul_right _ (support_add_le A u v))
      have rightCol : 2 ^ i.weight ≤ (support A u + support A v) * y :=
        Nat.le_trans hv (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      rw [Nat.mul_add]
      omega
    · have leftRow : 2 ^ i.weight ≤ support A u * (x+y) :=
        Nat.le_trans (ih u hu) (Nat.mul_le_mul_left _ (low_support_le A u v))
      have rightRow : 2 ^ i.weight ≤ support A v * (x+y) :=
        Nat.le_trans hv (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      rw [Nat.add_mul]
      omega

/-- The same bound applies to every supported index on either side of the transform. -/
theorem support_product [DecidableEq α] (A : BinaryAddition α) (f : Table α n) (i : Index n)
    (h : f i ≠ A.zero ∨ pascal A f i ≠ A.zero) :
    2 ^ i.weight ≤ support A f * support A (pascal A f) := by
  rcases h with h | h
  · exact input_support_product A i f h
  · have bound := input_support_product A i (pascal A f) h
    rwa [pascal_involution, Nat.mul_comm] at bound

theorem fixed_support_square [DecidableEq α] (A : BinaryAddition α) (f : Table α n) (i : Index n)
    (fixed : pascal A f = f) (active : f i ≠ A.zero) :
    2 ^ i.weight ≤ support A f * support A f := by
  simpa only [fixed] using input_support_product A i f active

theorem difference_fixed (A : BinaryAddition α) (f : Table α n) :
    pascal A (plus A f (pascal A f)) = plus A f (pascal A f) := by
  rw [pascal_add, pascal_involution]
  funext i
  exact A.add_comm _ _

theorem difference_support_square [DecidableEq α] (A : BinaryAddition α) (f : Table α n)
    (i : Index n) (active : plus A f (pascal A f) i ≠ A.zero) :
    2 ^ i.weight ≤ support A (plus A f (pascal A f)) * support A (plus A f (pascal A f)) :=
  fixed_support_square A _ i (difference_fixed A f) active

/-- Count positions of disagreement between coefficient arrays. -/
def mismatches [DecidableEq α] : {n : Nat} → Table α n → Table α n → Nat
  | 0, f, g => if f .nil = g .nil then 0 else 1
  | _+1, f, g => mismatches (low f) (low g) + mismatches (high f) (high g)

theorem support_difference_eq_mismatches [DecidableEq α] (A : BinaryAddition α) :
    ∀ {n} (f g : Table α n), support A (plus A f g) = mismatches f g := by
  intro n
  induction n with
  | zero =>
    intro f g
    have eq : A.add (f .nil) (g .nil) = A.zero ↔ f .nil = g .nil := by
      constructor
      · intro h
        have s := congrArg (fun x => A.add x (g .nil)) h
        simpa only [cancel_right, A.zero_add] using s
      · intro h
        rw [h, A.add_self]
    simp only [support, plus, mismatches, eq]
  | succ n ih =>
    intro f g
    change support A (plus A (low f) (low g)) + support A (plus A (high f) (high g)) = _
    rw [ih, ih]
    rfl

namespace Polynomial

open Lean.Grind

/-- Natural exponent represented by these binary positions. `hi` adds the new high bit. -/
def exponent : {n : Nat} → Index n → Nat
  | _, .nil => 0
  | _, .lo i => exponent i
  | n+1, .hi i => exponent i + 2^n

def addition [CommSemiring α] (two : ∀ a : α, a+a=0) : BinaryAddition α where
  zero := 0
  add := (· + ·)
  zero_add := AddCommMonoid.zero_add
  add_comm := Semiring.add_comm
  add_assoc := Semiring.add_assoc
  add_self := two

/-- Diagonal scaling is coefficient substitution `X ↦ c X`. -/
def scale [CommSemiring α] (c : α) (f : Table α n) : Table α n := fun i => c ^ exponent i * f i

def smul [CommSemiring α] (c : α) (f : Table α n) : Table α n := fun i => c * f i

/-- Evaluation of the coefficient table in the ordinary monomial basis. -/
def eval [CommSemiring α] (x : α) : {n : Nat} → Table α n → α
  | 0, f => f .nil
  | n+1, f => eval x (low f) + x ^ (2^n : Nat) * eval x (high f)

/-- Coefficients of the translate in characteristic two. The evaluation theorem proves its semantics. -/
def shift [CommSemiring α] (c : α) : {n : Nat} → Table α n → Table α n
  | 0, f, .nil => f .nil
  | n+1, f, .lo i => shift c (fun j => low f j + c ^ (2^n : Nat) * high f j) i
  | _+1, f, .hi i => shift c (high f) i

private theorem pascal_smul [CommSemiring α] (two : ∀ a : α, a+a=0) (d : α) :
    ∀ {n} (f : Table α n), pascal (addition two) (smul d f) = smul d (pascal (addition two) f) := by
  intro n
  induction n with
  | zero => intro f; funext i; cases i; rfl
  | succ n ih =>
    intro f
    funext i
    cases i with
    | hi i => exact congrFun (ih (high f)) i
    | lo i =>
      have factored : plus (addition two) (low (smul d f)) (high (smul d f)) =
          smul d (plus (addition two) (low f) (high f)) := by
        funext j
        exact (Semiring.left_distrib d (low f j) (high f j)).symm
      change pascal (addition two) (plus (addition two) (low (smul d f)) (high (smul d f))) i = _
      rw [factored, ih]
      rfl

theorem scaled_shift [CommSemiring α] (two : ∀ a : α, a+a=0) (c : α) :
    ∀ {n} (f : Table α n), pascal (addition two) (scale c f) = scale c (shift c f) := by
  intro n
  induction n with
  | zero => intro f; funext i; cases i; rfl
  | succ n ih =>
    intro f
    have high_scale (g : Table α (n+1)) : high (scale c g) = smul (c ^ (2^n : Nat)) (scale c (high g)) := by
      funext j
      change c ^ (exponent j + 2^n) * high g j = c ^ (2^n : Nat) * (c ^ exponent j * high g j)
      rw [Semiring.pow_add, CommSemiring.mul_comm (c ^ exponent j), Semiring.mul_assoc]
    funext i
    cases i with
    | lo i =>
      let v : Table α n := fun j => low f j + c ^ (2^n : Nat) * high f j
      have collect : plus (addition two) (low (scale c f)) (high (scale c f)) = scale c v := by
        funext j
        change c ^ exponent j * low f j + c ^ (exponent j + 2^n) * high f j =
            c ^ exponent j * (low f j + c ^ (2^n : Nat) * high f j)
        rw [Semiring.pow_add, Semiring.mul_assoc, Semiring.left_distrib]
      change pascal (addition two) (plus (addition two) (low (scale c f)) (high (scale c f))) i = _
      rw [collect, ih]
      rfl
    | hi i =>
      change pascal (addition two) (high (scale c f)) i = high (scale c (shift c f)) i
      rw [high_scale, high_scale, pascal_smul, ih]
      rfl

private theorem eval_add [CommSemiring α] (x : α) : ∀ {n} (u v : Table α n),
    eval x (fun i => u i + v i) = eval x u + eval x v := by
  intro n
  induction n with
  | zero => intro u v; rfl
  | succ n ih =>
    intro u v
    change eval x (fun i => low u i + low v i) + x ^ (2^n : Nat) * eval x (fun i => high u i + high v i) = _
    rw [ih, ih, Semiring.left_distrib]
    change (_ + _) + (_ + _) = (eval x (low u) + _) + (eval x (low v) + _)
    simp only [Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm]

private theorem eval_smul [CommSemiring α] (x d : α) : ∀ {n} (f : Table α n),
    eval x (smul d f) = d * eval x f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    change eval x (smul d (low f)) + x ^ (2^n : Nat) * eval x (smul d (high f)) =
        d * (eval x (low f) + x ^ (2^n : Nat) * eval x (high f))
    rw [ih, ih, Semiring.left_distrib, CommSemiring.mul_left_comm]

private theorem frobenius_add [CommSemiring α] (two : ∀ a : α, a+a=0) (a b : α) (n : Nat) :
    (a+b) ^ (2^n : Nat) = a ^ (2^n : Nat) + b ^ (2^n : Nat) := by
  induction n with
  | zero => simp only [Nat.pow_zero, Semiring.pow_one]
  | succ n ih =>
    have exponent_step : 2^(n+1) = 2^n + 2^n := by rw [Nat.pow_succ]; omega
    rw [exponent_step, Semiring.pow_add, Semiring.pow_add, Semiring.pow_add, ih]
    let u := a ^ (2^n : Nat)
    let v := b ^ (2^n : Nat)
    change (u+v)*(u+v) = u*u + v*v
    rw [Semiring.right_distrib, Semiring.left_distrib, Semiring.left_distrib,
      CommSemiring.mul_comm v u, Semiring.add_assoc, ← Semiring.add_assoc (u*v), two,
      AddCommMonoid.zero_add]

theorem eval_shift [CommSemiring α] (two : ∀ a : α, a+a=0) (c x : α) :
    ∀ {n} (f : Table α n), eval x (shift c f) = eval (x+c) f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    change eval x (shift c (fun j => low f j + smul (c ^ (2^n : Nat)) (high f) j)) +
        x ^ (2^n : Nat) * eval x (shift c (high f)) =
        eval (x+c) (low f) + (x+c) ^ (2^n : Nat) * eval (x+c) (high f)
    rw [ih, ih, eval_add, eval_smul, frobenius_add two, Semiring.right_distrib,
      Semiring.add_assoc, Semiring.add_comm (c ^ (2^n : Nat) * _)]

private theorem nonzero_scale [Field α] (c : α) (hc : c ≠ 0) (i : Index n) (value : α) :
    c ^ exponent i * value = 0 ↔ value = 0 := by
  constructor
  · intro h
    have hw : c ^ exponent i ≠ 0 := fun e => hc (Field.of_pow_eq_zero _ _ e)
    have divided := congrArg (fun t => (c ^ exponent i)⁻¹ * t) h
    simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel hw, Semiring.one_mul,
      Semiring.mul_zero] using divided
  · intro h
    rw [h, Semiring.mul_zero]

private theorem support_ext [DecidableEq α] (A : BinaryAddition α) : ∀ {n} (p q : Table α n),
    (∀ i, p i = A.zero ↔ q i = A.zero) → support A p = support A q := by
  intro n
  induction n with
  | zero =>
    intro p q h
    simp only [support, h]
  | succ n ih =>
    intro p q h
    change support A (low p) + support A (high p) = support A (low q) + support A (high q)
    rw [ih (low p) (low q) (fun i => h (.lo i)), ih (high p) (high q) (fun i => h (.hi i))]

theorem support_scale [Field α] [DecidableEq α] (two : ∀ a : α, a+a=0) (c : α) (hc : c ≠ 0)
    (f : Table α n) : support (addition two) (scale c f) = support (addition two) f :=
  support_ext _ _ _ (fun i => nonzero_scale c hc i (f i))

theorem shifted_support_product [Field α] [DecidableEq α] (two : ∀ a : α, a+a=0)
    (c : α) (hc : c ≠ 0) (f : Table α n) (i : Index n) (h : f i ≠ 0 ∨ shift c f i ≠ 0) :
    2 ^ i.weight ≤ support (addition two) f * support (addition two) (shift c f) := by
  have active : scale c f i ≠ (addition two).zero ∨ pascal (addition two) (scale c f) i ≠ (addition two).zero := by
    rw [scaled_shift]
    rcases h with h | h
    · exact Or.inl fun bad => h ((nonzero_scale c hc i _).1 bad)
    · exact Or.inr fun bad => h ((nonzero_scale c hc i _).1 bad)
  have bound := support_product (addition two) (scale c f) i active
  rwa [scaled_shift, support_scale two c hc, support_scale two c hc] at bound

theorem shifted_difference_square [Field α] [DecidableEq α] (two : ∀ a : α, a+a=0)
    (c : α) (hc : c ≠ 0) (f : Table α n) (i : Index n) (h : f i + shift c f i ≠ 0) :
    2 ^ i.weight ≤ support (addition two) (plus (addition two) f (shift c f)) *
      support (addition two) (plus (addition two) f (shift c f)) := by
  let d := plus (addition two) f (shift c f)
  have normalized : plus (addition two) (scale c f) (pascal (addition two) (scale c f)) = scale c d := by
    rw [scaled_shift]
    funext j
    exact (Semiring.left_distrib _ _ _).symm
  have active : plus (addition two) (scale c f) (pascal (addition two) (scale c f)) i ≠ (addition two).zero := by
    rw [normalized]
    exact fun bad => h ((nonzero_scale c hc i _).1 bad)
  have bound := difference_support_square (addition two) (scale c f) i active
  rwa [normalized, support_scale two c hc] at bound

/-- All `n` low exponent bits are one. -/
def full : (n : Nat) → Index n
  | 0 => .nil
  | n+1 => .hi (full n)

/-- The low bit is zero, and the following `k` bits are one. -/
def lowGap : (k : Nat) → Index (k+1)
  | 0 => .lo .nil
  | k+1 => .hi (lowGap k)

private theorem exponent_full (n : Nat) : exponent (full n) + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change exponent (full n) + 2^n + 1 = 2^(n+1)
    rw [Nat.pow_succ]
    omega

private theorem exponent_lowGap (k : Nat) : exponent (lowGap k) + 2 = 2^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change exponent (lowGap k) + 2^(k+1) + 2 = 2^(k+1+1)
    rw [Nat.pow_succ 2 (k+1)]
    omega

private theorem weight_lowGap (k : Nat) : (lowGap k).weight = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (·+1) ih

private theorem shift_lowGap [CommSemiring α] (c : α) (k : Nat) : ∀ f : Table α (k+1),
    shift c f (lowGap k) = f (lowGap k) + c * f (full (k+1)) := by
  induction k with
  | zero =>
    intro f
    change f (.lo .nil) + c ^ (2^0 : Nat) * f (.hi .nil) = _
    rw [Nat.pow_zero, Semiring.pow_one]
    rfl
  | succ k ih => intro f; exact ih (high f)

/-- The coefficient at `(2^(k+1)-2)` of the translated difference is the nonzero shift
times the coefficient at `(2^(k+1)-1)`, if the source vanishes from `2^(k+2)-2` on.
Two leading zero bits place both positions in the `k+3`-dimensional table. -/
theorem adjacent_difference [CommSemiring α] (two : ∀ a : α, a+a=0) (c : α) (k : Nat)
    (f : Table α (k+3)) (tailZero : ∀ i, 2^(k+2)-2 ≤ exponent i → f i = 0) :
    f (.lo (.lo (lowGap k))) + shift c f (.lo (.lo (lowGap k))) =
      c * f (.lo (.lo (full (k+1)))) := by
  let g : Table α (k+1) := fun i =>
    (f (.lo (.lo i)) + c ^ (2^(k+2) : Nat) * f (.hi (.lo i))) +
      c ^ (2^(k+1) : Nat) * (f (.lo (.hi i)) + c ^ (2^(k+2) : Nat) * f (.hi (.hi i)))
  have vanish (i : Index (k+1)) (large : 2^(k+1)-2 ≤ exponent i) : g i = f (.lo (.lo i)) := by
    have positive : 0 < (2 : Nat)^k := Nat.pow_pos (by decide)
    have twice : 2^(k+2) = 2^(k+1) + 2^(k+1) := by rw [Nat.pow_succ 2 (k+1)]; omega
    have h₁ := tailZero (.hi (.lo i)) (by change _ ≤ exponent i + 2^(k+2); omega)
    have h₂ := tailZero (.lo (.hi i)) (by change _ ≤ exponent i + 2^(k+1); omega)
    have h₃ := tailZero (.hi (.hi i)) (by change _ ≤ (exponent i + 2^(k+1)) + 2^(k+2); omega)
    simp only [g, h₁, h₂, h₃, Semiring.mul_zero, Semiring.add_zero]
  have gap := exponent_lowGap k
  have top := exponent_full (k+1)
  change f (.lo (.lo (lowGap k))) + shift c g (lowGap k) = _
  rw [shift_lowGap, vanish _ (by omega), vanish _ (by omega), ← Semiring.add_assoc, two,
    AddCommMonoid.zero_add]

/-- Numeric form of the graph writer's word-distance estimate. With `Q = 2^(k+3)`,
the nonzero neighbor word at `Q/4-1` forces at least `Q/8` squared support for every
nonzero field shift. The hypotheses on the raw coefficient table are explicit. -/
theorem anchored_shift_square [Field α] [DecidableEq α] (two : ∀ a : α, a+a=0)
    (c : α) (hc : c ≠ 0) (k : Nat) (f : Table α (k+3))
    (tailZero : ∀ i, 2^(k+2)-2 ≤ exponent i → f i = 0)
    (anchor : f (.lo (.lo (full (k+1)))) ≠ 0) :
    2^k ≤ support (addition two) (plus (addition two) f (shift c f)) *
      support (addition two) (plus (addition two) f (shift c f)) := by
  have active : f (.lo (.lo (lowGap k))) + shift c f (.lo (.lo (lowGap k))) ≠ 0 := by
    rw [adjacent_difference two c k f tailZero]
    intro h
    have divided := congrArg (fun t => c⁻¹ * t) h
    apply anchor
    simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel hc, Semiring.one_mul,
      Semiring.mul_zero] using divided
  have bound := shifted_difference_square two c hc f (.lo (.lo (lowGap k))) active
  simpa only [Index.weight, weight_lowGap] using bound

/-- The graph writer allocates three consecutive slots to each of `N` rows and pads by zero. -/
def threeSlotTable [CommSemiring α] (N : Nat) (words : Nat → Nat → α) : Table α n := fun i =>
  if exponent i < 3*N then words (exponent i / 3) (exponent i % 3) else 0

private theorem pow_mod_three (n : Nat) : 2^n % 3 = 1 ∨ 2^n % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- Every row of a double subdivision has two nonzero sorted neighbor words. The third
slot is unrestricted. If `Q = 2^(k+3)` and `Q/4 ≤ 3*N ≤ Q/2-2`, the square of the
number of changed coefficient words is at least `Q/8`. -/
theorem three_slot_word_distance [Field α] [DecidableEq α] (two : ∀ a : α, a+a=0)
    (c : α) (hc : c ≠ 0) (k N : Nat) (words : Nat → Nat → α)
    (occupied : ∀ row, row < N → ∀ slot, slot < 2 → words row slot ≠ 0)
    (reaches : 2^(k+1) ≤ 3*N) (short : 3*N ≤ 2^(k+2)-2) :
    let f : Table α (k+3) := threeSlotTable N words
    2^k ≤ mismatches f (shift c f) * mismatches f (shift c f) := by
  let f : Table α (k+3) := threeSlotTable N words
  have tailZero (i) (hi : 2^(k+2)-2 ≤ exponent i) : f i = 0 := by
    change (if exponent i < 3*N then _ else 0) = 0
    rw [ite_eq_right (by omega)]
  let top := exponent (full (k+1))
  have encoded : top+1 = 2^(k+1) := exponent_full (k+1)
  have within : top < 3*N := by omega
  have slot : top%3 < 2 := by
    rcases pow_mod_three (k+1) with h | h <;> rw [← encoded] at h <;> omega
  have nonzero : f (.lo (.lo (full (k+1)))) ≠ 0 := by
    change (if top < 3*N then words (top/3) (top%3) else 0) ≠ 0
    rw [ite_eq_left within]
    exact occupied _ (by omega) _ slot
  have bound := anchored_shift_square two c hc k f tailZero nonzero
  simpa only [support_difference_eq_mismatches] using bound

/-- The least dyadic field order at least `6*N` lies below `12*N`. For even `N`,
the two multiples of two `3*N` and `Q/2` cannot agree, since `3` does not divide `Q/2`. -/
theorem graph_scale_range (k N : Nat) (even : 2 ∣ N)
    (enough : 6*N ≤ 2^(k+3)) (minimal : 2^(k+3) < 12*N) :
    2^(k+1) ≤ 3*N ∧ 3*N ≤ 2^(k+2)-2 := by
  have last : 2^(k+3) = 2^(k+2)*2 := Nat.pow_succ _ _
  have middle : 2^(k+2) = 2^(k+1)*2 := Nat.pow_succ _ _
  have notThree : 2^(k+2)%3 ≠ 0 := by rcases pow_mod_three (k+2) with h | h <;> omega
  have distinct : 3*N ≠ 2^(k+2) := by
    intro h
    apply notThree
    rw [← h]
    omega
  obtain ⟨u, hu⟩ := even
  omega

/-- The graph writer’s field-order rule and its first two occupied row slots suffice for
the nonzero-translation word-distance estimate. The other graph conditions play no role. -/
theorem graph_writer_word_distance [Field α] [DecidableEq α] (two : ∀ a : α, a+a=0)
    (c : α) (hc : c ≠ 0) (k N : Nat) (words : Nat → Nat → α)
    (occupied : ∀ row, row < N → ∀ slot, slot < 2 → words row slot ≠ 0)
    (even : 2 ∣ N) (enough : 6*N ≤ 2^(k+3)) (minimal : 2^(k+3) < 12*N) :
    let f : Table α (k+3) := threeSlotTable N words
    2^k ≤ mismatches f (shift c f) * mismatches f (shift c f) :=
  let bounds := graph_scale_range k N even enough minimal
  three_slot_word_distance two c hc k N words occupied bounds.1 bounds.2

end Polynomial

end McspLean.PascalSupport
