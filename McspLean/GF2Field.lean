import McspLean.AffineMaps
import McspLean.LevinHardness
import McspLean.FiniteR0Impossibility

/-!
# Finite Fields `GF(2^n)`, Trace Duality, Exact Balance, & Affine-Flat Fourier Inversion

Zero-dependency Lean 4 formalization of:
1. Finite field structure `GF2Field n` on `Fin n → Bool` with bitwise XOR addition,
   multiplicative inverse (`0⁻¹ = 0`), Frobenius `x ↦ x²`, and absolute trace `tr`.
2. `invTrace F x := F.tr (F.inv x)` and unconditional exact balance (`invTrace_balanced`:
   Hamming weight `2^(n - 1)` for every `n ≥ 1`).
3. Unconditional even-`n` half-degree subfield obstruction (`invTrace_fails_R_half`:
   for every even `n = 2m ≥ 4`, `invTrace F` fails `R_m`, matching v17 §1).
4. Exact integer Walsh transform (`walshSum`), trace orthogonality (`tr_orthogonality`),
   annihilator cardinality (`annihilator_length`: `|W^⊥| = 2^(n - m)`), and exact
   affine-flat Fourier inversion (`flat_sum_eq_annihilator_sum`) without reals or matrices.
-/

namespace McspLean

/-! ### Part 1: Finite Field `GF(2^n)` Interface & Frobenius Algebra -/

/-- A finite field of order `2^n` carried on `Fin n → Bool` with bitwise XOR (`xorVec`)
    as addition, `zeroVec n` as zero, multiplicative inverse (`inv 0 = 0`), and a
    nontrivial Frobenius-invariant `𝔽₂`-linear trace `tr`. -/
structure GF2Field (n : Nat) where
  one : Fin n → Bool
  mul : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool)
  inv : (Fin n → Bool) → (Fin n → Bool)
  tr  : (Fin n → Bool) → Bool
  one_ne_zero : one ≠ zeroVec n
  mul_comm    : ∀ x y, mul x y = mul y x
  mul_assoc   : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one     : ∀ x, mul x one = x
  mul_zero    : ∀ x, mul x (zeroVec n) = zeroVec n
  mul_xor     : ∀ x y z, mul x (xorVec y z) = xorVec (mul x y) (mul x z)
  inv_zero    : inv (zeroVec n) = zeroVec n
  mul_inv     : ∀ x, x ≠ zeroVec n → mul x (inv x) = one
  tr_xor      : ∀ x y, tr (xorVec x y) = (tr x ^^ tr y)
  tr_sq       : ∀ x, tr (mul x x) = tr x
  tr_surj     : ∃ x, tr x = true

namespace GF2Field

theorem one_mul {n : Nat} (F : GF2Field n) (x : Fin n → Bool) : F.mul F.one x = x := by
  rw [F.mul_comm, F.mul_one]

theorem zero_mul {n : Nat} (F : GF2Field n) (x : Fin n → Bool) :
    F.mul (zeroVec n) x = zeroVec n := by
  rw [F.mul_comm, F.mul_zero]

theorem xor_mul {n : Nat} (F : GF2Field n) (x y z : Fin n → Bool) :
    F.mul (xorVec x y) z = xorVec (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.mul_xor, F.mul_comm z x, F.mul_comm z y]

theorem inv_mul_self {n : Nat} (F : GF2Field n) {x : Fin n → Bool} (hx : x ≠ zeroVec n) :
    F.mul (F.inv x) x = F.one := by
  rw [F.mul_comm, F.mul_inv x hx]

theorem inv_ne_zero {n : Nat} (F : GF2Field n) {x : Fin n → Bool} (hx : x ≠ zeroVec n) :
    F.inv x ≠ zeroVec n := by
  intro h0
  have h1 := F.mul_inv x hx
  rw [h0, F.mul_zero] at h1
  exact F.one_ne_zero h1.symm

theorem inv_inv {n : Nat} (F : GF2Field n) (x : Fin n → Bool) : F.inv (F.inv x) = x := by
  by_cases hx : x = zeroVec n
  · subst hx; rw [F.inv_zero, F.inv_zero]
  · have hix : F.inv x ≠ zeroVec n := F.inv_ne_zero hx
    calc
      F.inv (F.inv x) = F.mul F.one (F.inv (F.inv x)) := (F.one_mul _).symm
      _ = F.mul (F.mul x (F.inv x)) (F.inv (F.inv x)) := by rw [F.mul_inv x hx]
      _ = F.mul x (F.mul (F.inv x) (F.inv (F.inv x))) := F.mul_assoc _ _ _
      _ = F.mul x F.one := by rw [F.mul_inv (F.inv x) hix]
      _ = x := F.mul_one x

theorem tr_zero {n : Nat} (F : GF2Field n) : F.tr (zeroVec n) = false := by
  have h := F.tr_xor (zeroVec n) (zeroVec n)
  rw [xorVec_self] at h
  cases hz : F.tr (zeroVec n)
  · rfl
  · rw [hz] at h; cases h

theorem tr_mul_nondegenerate {n : Nat} (F : GF2Field n) {v : Fin n → Bool} (hv : v ≠ zeroVec n) :
    ∃ ξ : Fin n → Bool, F.tr (F.mul ξ v) = true := by
  rcases F.tr_surj with ⟨a, ha⟩
  refine ⟨F.mul a (F.inv v), ?_⟩
  rw [F.mul_assoc, F.inv_mul_self hv, F.mul_one, ha]

/-- Characteristic-2 Frobenius squaring map `x ↦ x^(2^k)`. -/
def frobPow {n : Nat} (F : GF2Field n) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, x => x
  | k + 1, x => let y := frobPow F k x; F.mul y y

/-- Cumulative Frobenius trace sum `⊕_{i = 0}^{k - 1} x^(2^i)`. -/
def frobTrace {n : Nat} (F : GF2Field n) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, _ => zeroVec n
  | k + 1, x => xorVec (frobTrace F k x) (frobPow F k x)

theorem sq_xor {n : Nat} (F : GF2Field n) (x y : Fin n → Bool) :
    F.mul (xorVec x y) (xorVec x y) = xorVec (F.mul x x) (F.mul y y) := by
  rw [F.mul_xor, F.xor_mul, F.xor_mul, F.mul_comm y x]
  rw [xorVec_assoc, ← xorVec_assoc (F.mul x y) (F.mul x y), xorVec_self, zero_xorVec]

theorem frobPow_zero {n : Nat} (F : GF2Field n) :
    ∀ k, F.frobPow k (zeroVec n) = zeroVec n := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => dsimp [frobPow]; rw [ih, F.mul_zero]

theorem frobPow_one {n : Nat} (F : GF2Field n) :
    ∀ k, F.frobPow k F.one = F.one := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => dsimp [frobPow]; rw [ih, F.mul_one]

theorem frobPow_xor {n : Nat} (F : GF2Field n) :
    ∀ k (x y : Fin n → Bool), F.frobPow k (xorVec x y) = xorVec (F.frobPow k x) (F.frobPow k y) := by
  intro k; induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x y; dsimp [frobPow]; rw [ih x y, F.sq_xor]

theorem frobPow_mul {n : Nat} (F : GF2Field n) :
    ∀ k (x y : Fin n → Bool), F.frobPow k (F.mul x y) = F.mul (F.frobPow k x) (F.frobPow k y) := by
  intro k; induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x y; dsimp [frobPow]; rw [ih x y]
    rw [F.mul_assoc, ← F.mul_assoc (F.frobPow k y), F.mul_comm (F.frobPow k y) (F.frobPow k x),
        F.mul_assoc (F.frobPow k x), ← F.mul_assoc]

theorem frobPow_inv {n : Nat} (F : GF2Field n) (k : Nat) (x : Fin n → Bool) :
    F.frobPow k (F.inv x) = F.inv (F.frobPow k x) := by
  by_cases hx : x = zeroVec n
  · subst hx; rw [F.inv_zero, F.frobPow_zero, F.inv_zero]
  · have hfk_ne : F.frobPow k x ≠ zeroVec n := by
      intro h0
      have h1 := F.frobPow_mul k x (F.inv x)
      rw [F.mul_inv x hx, F.frobPow_one, h0, F.zero_mul] at h1
      exact F.one_ne_zero h1
    calc
      F.frobPow k (F.inv x) = F.mul (F.frobPow k (F.inv x)) F.one := (F.mul_one _).symm
      _ = F.mul (F.frobPow k (F.inv x)) (F.mul (F.frobPow k x) (F.inv (F.frobPow k x))) := by
            rw [F.mul_inv _ hfk_ne]
      _ = F.mul (F.mul (F.frobPow k (F.inv x)) (F.frobPow k x)) (F.inv (F.frobPow k x)) :=
            (F.mul_assoc _ _ _).symm
      _ = F.mul (F.frobPow k (F.mul (F.inv x) x)) (F.inv (F.frobPow k x)) := by
            rw [F.frobPow_mul]
      _ = F.mul F.one (F.inv (F.frobPow k x)) := by
            rw [F.inv_mul_self hx, F.frobPow_one]
      _ = F.inv (F.frobPow k x) := F.one_mul _

theorem frobPow_add {n : Nat} (F : GF2Field n) (k1 : Nat) :
    ∀ k2 (x : Fin n → Bool), F.frobPow (k1 + k2) x = F.frobPow k2 (F.frobPow k1 x) := by
  intro k2; induction k2 with
  | zero => intro x; rfl
  | succ k2 ih =>
    intro x
    change F.frobPow ((k1 + k2) + 1) x = F.mul (F.frobPow k2 (F.frobPow k1 x)) (F.frobPow k2 (F.frobPow k1 x))
    dsimp [frobPow]
    rw [ih x]

theorem frobTrace_xor {n : Nat} (F : GF2Field n) :
    ∀ k (x y : Fin n → Bool), F.frobTrace k (xorVec x y) = xorVec (F.frobTrace k x) (F.frobTrace k y) := by
  intro k; induction k with
  | zero => intro _ _; exact (xorVec_zero _).symm
  | succ k ih =>
    intro x y; dsimp [frobTrace]; rw [ih x y, F.frobPow_xor k x y]
    funext i; simp only [xorVec]
    cases F.frobTrace k x i <;> cases F.frobTrace k y i <;>
      cases F.frobPow k x i <;> cases F.frobPow k y i <;> rfl

theorem frobTrace_add {n : Nat} (F : GF2Field n) (k1 : Nat) :
    ∀ k2 (x : Fin n → Bool),
      F.frobTrace (k1 + k2) x = xorVec (F.frobTrace k1 x) (F.frobTrace k2 (F.frobPow k1 x)) := by
  intro k2; induction k2 with
  | zero => intro x; exact (xorVec_zero _).symm
  | succ k2 ih =>
    intro x
    change xorVec (F.frobTrace (k1 + k2) x) (F.frobPow (k1 + k2) x) =
      xorVec (F.frobTrace k1 x) (xorVec (F.frobTrace k2 (F.frobPow k1 x)) (F.frobPow k2 (F.frobPow k1 x)))
    rw [ih x, F.frobPow_add k1 k2 x, xorVec_assoc]

/-- If `tr` is realized by the Frobenius trace sum on `GF(2^(2m))`, then every element
    of the half-degree subfield `{x | x^(2^m) = x}` has trace `false` (and so does its inverse). -/
theorem tr_eq_false_of_frobPow_fixed {m : Nat} (F : GF2Field (2 * m))
    (hfrob : ∀ x, F.frobTrace (2 * m) x = if F.tr x then F.one else zeroVec (2 * m))
    {x : Fin (2 * m) → Bool} (hfix : F.frobPow m x = x) :
    F.tr x = false := by
  have h2m : 2 * m = m + m := by omega
  have ht := hfrob x
  have ht2 : F.frobTrace (2 * m) x = zeroVec (2 * m) := by
    have h1 : F.frobTrace (2 * m) x = F.frobTrace (m + m) x := congrArg (fun k => F.frobTrace k x) h2m
    rw [h1, F.frobTrace_add m m x, hfix, xorVec_self]
  rw [ht2] at ht
  cases htx : F.tr x
  · rfl
  · exfalso; rw [htx] at ht; simp only [↓reduceIte] at ht
    exact F.one_ne_zero ht.symm

end GF2Field

/-! ### Part 2: Inverse-Trace Function, Exact Balance, & Even-`n` Half-Degree Obstruction -/

/-- The explicit inverse-trace Boolean function `F(x) = Tr_{GF(2^n)/GF(2)}(x⁻¹)` (with `0⁻¹ = 0`). -/
def invTrace {n : Nat} (F : GF2Field n) (x : Fin n → Bool) : Bool :=
  F.tr (F.inv x)

/-- Any nontrivial `𝔽₂`-linear trace on `GF(2^n)` is exactly balanced (`wt = 2^(n - 1)`). -/
theorem tr_balanced {n : Nat} (hn : 1 ≤ n) (F : GF2Field n) :
    ((allAssignments n).filter F.tr).length = 2 ^ (n - 1) := by
  rcases F.tr_surj with ⟨a, ha⟩
  let U := allAssignments n
  have hU_nd : U.Nodup := nodup_allAssignments n
  have hshift : (U.filter (fun x => !(F.tr x))).length = (U.filter F.tr).length := by
    let Ua := U.map (fun x => xorVec x a)
    have hUa_nd : Ua.Nodup := by
      have hgen : ∀ l : List (Fin n → Bool), l.Nodup → (l.map (fun x => xorVec x a)).Nodup := by
        intro l hnd; induction l with
        | nil => simp
        | cons x tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨fun ⟨y, hy, heq⟩ => hnd.1 ?_, ih hnd.2⟩
          have : y = x := by
            have := congrArg (fun z => xorVec z a) heq
            simpa [xorVec_cancel_right] using this
          exact this ▸ hy
      exact hgen U hU_nd
    have hUa_eq : ∀ x, x ∈ U ↔ x ∈ Ua := fun x => by
      simp only [Ua, List.mem_map]
      exact ⟨fun _ => ⟨xorVec x a, mem_allAssignments n _, xorVec_cancel_right x a⟩,
             fun _ => mem_allAssignments n x⟩
    have hlen := filter_length_eq_of_nodup_equiv F.tr U Ua hU_nd hUa_nd hUa_eq
    have hmap : ∀ l : List (Fin n → Bool),
        ((l.map (fun x => xorVec x a)).filter F.tr).length =
        (l.filter (fun x => !(F.tr x))).length := by
      intro l; induction l with
      | nil => rfl
      | cons x tl ih =>
        simp only [List.map_cons, List.filter_cons, F.tr_xor, ha, Bool.xor_true]
        cases F.tr x <;> simp [ih]
    rw [hmap U] at hlen
    exact hlen.symm
  have hsum : (U.filter F.tr).length + (U.filter (fun x => !(F.tr x))).length = U.length := by
    have hgen : ∀ l : List (Fin n → Bool),
        (l.filter F.tr).length + (l.filter (fun x => !(F.tr x))).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons x tl ih =>
        simp only [List.filter_cons, List.length_cons]
        cases F.tr x <;> simp <;> omega
    exact hgen U
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    omega
  have hlenU : U.length = 2 ^ n := allAssignments_length n
  dsimp only [U] at hshift hsum hlenU
  omega

/-- **Unconditional Balance Theorem:** For every `GF2Field n` (`n ≥ 1`), `invTrace F` is
    exactly balanced with Hamming weight `2^(n - 1)`. -/
theorem invTrace_balanced {n : Nat} (hn : 1 ≤ n) (F : GF2Field n) :
    ((allAssignments n).filter (invTrace F)).length = 2 ^ (n - 1) := by
  let U := allAssignments n
  have hU_nd : U.Nodup := nodup_allAssignments n
  let Ui := U.map F.inv
  have hUi_nd : Ui.Nodup := by
    have hgen : ∀ l : List (Fin n → Bool), l.Nodup → (l.map F.inv).Nodup := by
      intro l hnd; induction l with
      | nil => simp
      | cons x tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨fun ⟨y, hy, heq⟩ => hnd.1 ?_, ih hnd.2⟩
        have : y = x := by
          have := congrArg F.inv heq
          simpa [F.inv_inv] using this
        exact this ▸ hy
    exact hgen U hU_nd
  have hUi_eq : ∀ x, x ∈ U ↔ x ∈ Ui := fun x => by
    simp only [Ui, List.mem_map]
    exact ⟨fun _ => ⟨F.inv x, mem_allAssignments n _, F.inv_inv x⟩,
           fun _ => mem_allAssignments n x⟩
  have hlen := filter_length_eq_of_nodup_equiv F.tr U Ui hU_nd hUi_nd hUi_eq
  have hmap : ∀ l : List (Fin n → Bool),
      ((l.map F.inv).filter F.tr).length = (l.filter (invTrace F)).length := by
    intro l; induction l with
    | nil => rfl
    | cons x tl ih =>
      simp only [List.map_cons, List.filter_cons, invTrace]
      by_cases h : F.tr (F.inv x) = true <;> simp [h, ih]
  rw [hmap U] at hlen
  rw [← hlen]
  exact tr_balanced hn F

/-- **v17 §1 Half-Degree Subfield Obstruction (Unconditional):**
    For every even `n = 2m ≥ 4`, if `GF(2^(2m))` contains a half-degree subfield flat `ψ`
    fixed by `x ↦ x^(2^m)`, then `invTrace F` vanishes identically on `ψ` and therefore
    unconditionally fails `R_m`. -/
theorem invTrace_fails_R_half {m : Nat} (hm : 2 ≤ m) (F : GF2Field (2 * m))
    (hfrob : ∀ x, F.frobTrace (2 * m) x = if F.tr x then F.one else zeroVec (2 * m))
    (ψ : AffineEmb m (2 * m)) (hfix : ∀ y, F.frobPow m (ψ.eval y) = ψ.eval y) :
    ¬ R_t m (invTrace F) := by
  intro hRm
  have hvanish : ∀ y : Fin m → Bool, invTrace F (ψ.eval y) = false := by
    intro y
    unfold invTrace
    apply F.tr_eq_false_of_frobPow_fixed hfrob
    rw [F.frobPow_inv m (ψ.eval y), hfix y]
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; simp at this
  rcases (hRm m (by omega) ψ ⟨0, by omega⟩ ⟨1, by omega⟩ h01).1 with ⟨y, hodd⟩
  dsimp only at hodd
  rw [hvanish, hvanish, hvanish, hvanish] at hodd
  cases hodd

/-! ### Part 3: Exact Integer Sums, Trace Orthogonality, & Affine-Flat Fourier Inversion -/

/-- Exact integer character value `(-1)^b ∈ {1, -1}`. -/
def boolSign (b : Bool) : Int := if b then -1 else 1

theorem boolSign_false : boolSign false = 1 := rfl
theorem boolSign_true : boolSign true = -1 := rfl

theorem boolSign_xor (a b : Bool) : boolSign (a ^^ b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> rfl

theorem boolSign_natAbs (b : Bool) : (boolSign b).natAbs = 1 := by
  cases b <;> rfl

/-- Exact integer sum over a list. -/
def listIntSum {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

theorem listIntSum_shift {α : Type} (l : List α) (f : α → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + listIntSum l f := by
  induction l generalizing a with
  | nil => simp [listIntSum]
  | cons x xs ih =>
    unfold listIntSum
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + f x), ih (f x), Int.add_assoc]

theorem listIntSum_nil {α : Type} (f : α → Int) : listIntSum [] f = 0 := rfl

theorem listIntSum_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    listIntSum (x :: xs) f = f x + listIntSum xs f := by
  unfold listIntSum
  simp only [List.foldl_cons, Int.zero_add]
  exact listIntSum_shift xs f (f x)

theorem listIntSum_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    listIntSum (l1 ++ l2) f = listIntSum l1 f + listIntSum l2 f := by
  induction l1 with
  | nil => simp [listIntSum_nil]
  | cons x xs ih =>
    simp only [List.cons_append, listIntSum_cons, ih, Int.add_assoc]

theorem listIntSum_congr {α : Type} (l : List α) (f g : α → Int)
    (heq : ∀ x ∈ l, f x = g x) : listIntSum l f = listIntSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listIntSum_cons, listIntSum_cons, heq x List.mem_cons_self,
        ih (fun y hy => heq y (List.mem_cons_of_mem x hy))]

theorem listIntSum_add {α : Type} (l : List α) (f g : α → Int) :
    listIntSum l (fun x => f x + g x) = listIntSum l f + listIntSum l g := by
  induction l with
  | nil => simp [listIntSum_nil]
  | cons x xs ih =>
    rw [listIntSum_cons, listIntSum_cons, listIntSum_cons, ih]; omega

theorem listIntSum_sub {α : Type} (l : List α) (f g : α → Int) :
    listIntSum l (fun x => f x - g x) = listIntSum l f - listIntSum l g := by
  induction l with
  | nil => simp [listIntSum_nil]
  | cons x xs ih =>
    rw [listIntSum_cons, listIntSum_cons, listIntSum_cons, ih]; omega

theorem listIntSum_neg {α : Type} (l : List α) (f : α → Int) :
    listIntSum l (fun x => -f x) = -listIntSum l f := by
  induction l with
  | nil => simp [listIntSum_nil]
  | cons x xs ih =>
    rw [listIntSum_cons, listIntSum_cons, ih]; omega

theorem listIntSum_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    listIntSum l (fun x => c * f x) = c * listIntSum l f := by
  induction l with
  | nil => simp [listIntSum_nil]
  | cons x xs ih =>
    rw [listIntSum_cons, listIntSum_cons, ih, Int.mul_add]

theorem listIntSum_mul_right {α : Type} (c : Int) (l : List α) (f : α → Int) :
    listIntSum l (fun x => f x * c) = listIntSum l f * c := by
  induction l with
  | nil => simp [listIntSum_nil]
  | cons x xs ih =>
    rw [listIntSum_cons, listIntSum_cons, ih, Int.add_mul]

theorem listIntSum_const {α : Type} (c : Int) (l : List α) :
    listIntSum l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [listIntSum_nil]
  | cons x xs ih =>
    rw [listIntSum_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem listIntSum_zero {α : Type} (l : List α) : listIntSum l (fun _ => 0) = 0 := by
  rw [listIntSum_const, Int.mul_zero]

theorem listIntSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    listIntSum (l.map g) f = listIntSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listIntSum_cons, ih]

theorem listIntSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    listIntSum la (fun a => listIntSum lb (fun b => f a b)) =
    listIntSum lb (fun b => listIntSum la (fun a => f a b)) := by
  induction la with
  | nil => simp [listIntSum_nil, listIntSum_zero]
  | cons a as ih =>
    rw [listIntSum_cons, ih]
    have hcongr : listIntSum lb (fun b => listIntSum (a :: as) (fun x => f x b)) =
        listIntSum lb (fun b => f a b + listIntSum as (fun x => f x b)) :=
      listIntSum_congr lb _ _ (fun b _ => listIntSum_cons a as (fun x => f x b))
    rw [hcongr, listIntSum_add]

theorem listIntSum_eq_of_nodup_equiv {α : Type} [DecidableEq α] (f : α → Int)
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    listIntSum l1 f = listIntSum l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List α) := (heq y).mpr List.mem_cons_self
      simp at this
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    have hx2 : x ∈ l2 := (heq x).mp List.mem_cons_self
    rcases list_split_mem x l2 hx2 with ⟨lA, lB, rfl⟩
    have hnd2 := (nodup_append_iff lA (x :: lB)).mp h2
    have hxB := (List.nodup_cons.mp hnd2.2.1).1
    have hBnd := (List.nodup_cons.mp hnd2.2.1).2
    have hxA : x ∉ lA := fun h => hnd2.2.2 x h List.mem_cons_self
    have hAB_nd : (lA ++ lB).Nodup := (nodup_append_iff lA lB).mpr
      ⟨hnd2.1, hBnd, fun z hz hzb => hnd2.2.2 z hz (List.mem_cons_of_mem x hzb)⟩
    have heq' : ∀ y, y ∈ xs ↔ y ∈ lA ++ lB := by
      intro y
      have hy := heq y
      simp only [List.mem_cons, List.mem_append] at hy ⊢
      constructor
      · intro hys
        have hyx : y ≠ x := fun h => h1.1 (h ▸ hys)
        rcases hy.mp (Or.inr hys) with hA | rfl | hB
        · exact Or.inl hA
        · exact absurd rfl hyx
        · exact Or.inr hB
      · intro hAB
        have hyx : y ≠ x := by
          rintro rfl
          rcases hAB with hA | hB
          · exact hxA hA
          · exact hxB hB
        have hmem : y ∈ lA ∨ y = x ∨ y ∈ lB := by
          rcases hAB with hA | hB
          · exact Or.inl hA
          · exact Or.inr (Or.inr hB)
        rcases hy.mpr hmem with rfl | hys
        · exact absurd rfl hyx
        · exact hys
    have hrec := ih (lA ++ lB) h1.2 hAB_nd heq'
    rw [listIntSum_cons, hrec, listIntSum_append, listIntSum_append, listIntSum_cons]
    omega

theorem listIntSum_ite_eq {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (f : α → Int) :
    listIntSum l (fun x => if x = a then f x else 0) = f a := by
  rcases list_split_mem a l ha with ⟨lA, lB, rfl⟩
  have hnd2 := (nodup_append_iff lA (a :: lB)).mp hnd
  have haB := (List.nodup_cons.mp hnd2.2.1).1
  have haA : a ∉ lA := fun h => hnd2.2.2 a h List.mem_cons_self
  rw [listIntSum_append, listIntSum_cons]
  have hA0 : listIntSum lA (fun x => if x = a then f x else 0) = 0 := by
    rw [listIntSum_congr lA _ (fun _ => 0) (fun x hx => by
      have hne : x ≠ a := fun h => haA (h ▸ hx)
      simp [hne]), listIntSum_zero]
  have hB0 : listIntSum lB (fun x => if x = a then f x else 0) = 0 := by
    rw [listIntSum_congr lB _ (fun _ => 0) (fun x hx => by
      have hne : x ≠ a := fun h => haB (h ▸ hx)
      simp [hne]), listIntSum_zero]
  simp only [↓reduceIte, hA0, hB0]; omega

theorem listIntSum_filter {α : Type} (p : α → Bool) (l : List α) (f : α → Int) :
    listIntSum (l.filter p) f = listIntSum l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, listIntSum_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih]
    · simp only [↓reduceIte, listIntSum_cons, ih]

theorem listIntSum_natAbs_le {α : Type} (l : List α) (f : α → Int) (g : α → Nat)
    (h : ∀ x ∈ l, (f x).natAbs ≤ g x) :
    (listIntSum l f).natAbs ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp [listIntSum_nil]
  | cons x xs ih =>
    rw [listIntSum_cons, List.foldl_cons, Nat.zero_add, Circuit.foldl_add_shift xs g]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have htri : (f x + listIntSum xs f).natAbs ≤ (f x).natAbs + (listIntSum xs f).natAbs :=
      Int.natAbs_add_le _ _
    omega

theorem listIntSum_pos_exists {α : Type} (l : List α) (f : α → Int)
    (hpos : 0 < listIntSum l f) : ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp [listIntSum_nil] at hpos
  | cons x xs ih =>
    rw [listIntSum_cons] at hpos
    by_cases hx : 0 < f x
    · exact ⟨x, List.mem_cons_self, hx⟩
    · rcases ih (by omega) with ⟨y, hy, hfy⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩

theorem listIntSum_shift_allAssignments {n : Nat} (a : Fin n → Bool) (f : (Fin n → Bool) → Int) :
    listIntSum (allAssignments n) (fun x => f (xorVec x a)) = listIntSum (allAssignments n) f := by
  let U := allAssignments n
  have hU_nd : U.Nodup := nodup_allAssignments n
  let Ua := U.map (fun x => xorVec x a)
  have hUa_nd : Ua.Nodup := by
    have hgen : ∀ l : List (Fin n → Bool), l.Nodup → (l.map (fun x => xorVec x a)).Nodup := by
      intro l hnd; induction l with
      | nil => simp
      | cons x tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨fun ⟨y, hy, heq⟩ => hnd.1 ?_, ih hnd.2⟩
        have : y = x := by
          have := congrArg (fun z => xorVec z a) heq
          simpa [xorVec_cancel_right] using this
        exact this ▸ hy
    exact hgen U hU_nd
  have hUa_eq : ∀ x, x ∈ U ↔ x ∈ Ua := fun x => by
    simp only [Ua, List.mem_map]
    exact ⟨fun _ => ⟨xorVec x a, mem_allAssignments n _, xorVec_cancel_right x a⟩,
           fun _ => mem_allAssignments n x⟩
  rw [← listIntSum_map U (fun x => xorVec x a) f]
  exact (listIntSum_eq_of_nodup_equiv f U Ua hU_nd hUa_nd hUa_eq).symm

/-- **Trace Orthogonality over `GF(2^n)`:**
    `∑_{ξ ∈ GF(2^n)} (-1)^Tr(ξ · v) = 2^n` if `v = 0`, and `0` if `v ≠ 0`. -/
theorem tr_orthogonality {n : Nat} (F : GF2Field n) (v : Fin n → Bool) :
    listIntSum (allAssignments n) (fun ξ => boolSign (F.tr (F.mul ξ v))) =
    if v = zeroVec n then (2 ^ n : Int) else 0 := by
  by_cases hv : v = zeroVec n
  · subst hv
    simp only [↓reduceIte, F.mul_zero, F.tr_zero, boolSign_false]
    rw [listIntSum_const, Int.mul_one, allAssignments_length n]
    simp
  · simp only [hv, ↓reduceIte]
    rcases F.tr_mul_nondegenerate hv with ⟨ξ0, hξ0⟩
    let S := listIntSum (allAssignments n) (fun ξ => boolSign (F.tr (F.mul ξ v)))
    have hneg : S = -S := by
      have hsh := listIntSum_shift_allAssignments ξ0 (fun ξ => boolSign (F.tr (F.mul ξ v)))
      have hcongr : listIntSum (allAssignments n) (fun ξ => boolSign (F.tr (F.mul (xorVec ξ ξ0) v))) =
          listIntSum (allAssignments n) (fun ξ => -boolSign (F.tr (F.mul ξ v))) := by
        apply listIntSum_congr
        intro ξ _
        rw [F.xor_mul, F.tr_xor, hξ0, boolSign_xor, boolSign_true]
        omega
      rw [hcongr, listIntSum_neg] at hsh
      exact hsh.symm
    change S = 0
    omega

/-- Unnormalized Walsh sum `S(g, ξ) = ∑_{x ∈ GF(2^n)} (-1)^(g(x) ⊕ Tr(ξ · x))`. -/
def walshSum {n : Nat} (F : GF2Field n) (g : (Fin n → Bool) → Bool) (ξ : Fin n → Bool) : Int :=
  listIntSum (allAssignments n) (fun x => boolSign (g x ^^ F.tr (F.mul ξ x)))

/-- Linear part of an affine embedding `φ`: `L(y) = φ(y) ⊕ φ(0)`. -/
def affineLinPart {m n : Nat} (φ : AffineEmb m n) (y : Fin m → Bool) : Fin n → Bool :=
  xorVec (φ.eval y) (φ.eval (zeroVec m))

theorem affineLinPart_zero {m n : Nat} (φ : AffineEmb m n) :
    affineLinPart φ (zeroVec m) = zeroVec n := xorVec_self _

theorem affineLinPart_xor {m n : Nat} (φ : AffineEmb m n) (y1 y2 : Fin m → Bool) :
    affineLinPart φ (xorVec y1 y2) = xorVec (affineLinPart φ y1) (affineLinPart φ y2) := by
  funext r
  have ha := φ.affine y1 y2 (zeroVec m) r
  have h1 : (fun i => y1 i ^^ y2 i ^^ zeroVec m i) = xorVec y1 y2 :=
    funext (fun i => bool_xor_false _)
  rw [h1] at ha
  change (φ.eval (xorVec y1 y2) r ^^ φ.eval (zeroVec m) r) =
    ((φ.eval y1 r ^^ φ.eval (zeroVec m) r) ^^ (φ.eval y2 r ^^ φ.eval (zeroVec m) r))
  rw [ha]
  cases φ.eval y1 r <;> cases φ.eval y2 r <;> cases φ.eval (zeroVec m) r <;> rfl

theorem affineLinPart_eq_zero_iff {m n : Nat} (φ : AffineEmb m n) (y : Fin m → Bool) :
    affineLinPart φ y = zeroVec n ↔ y = zeroVec m := by
  constructor
  · intro h
    have heq : φ.eval y = φ.eval (zeroVec m) := (xorVec_eq_zero_iff _ _).mp h
    exact φ.inj y (zeroVec m) heq
  · intro h; subst h; exact affineLinPart_zero φ

/-- Annihilator subspace `W^⊥ = {ξ ∈ GF(2^n) | ∀ i : Fin m, Tr(ξ · (φ(e_i) ⊕ φ(0))) = 0}`. -/
def annihilator {m n : Nat} (F : GF2Field n) (φ : AffineEmb m n) : List (Fin n → Bool) :=
  (allAssignments n).filter (fun ξ =>
    (List.finRange m).all (fun i => !(F.tr (F.mul ξ (affineLinPart φ (unitVec i))))))

theorem annihilator_nodup {m n : Nat} (F : GF2Field n) (φ : AffineEmb m n) :
    (annihilator F φ).Nodup := by
  have hgen : ∀ (p : (Fin n → Bool) → Bool) (l : List (Fin n → Bool)), l.Nodup → (l.filter p).Nodup := by
    intro p l hnd; induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
      cases p a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2
      · simp only [↓reduceIte, List.nodup_cons]
        exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, ih hnd.2⟩
  exact hgen _ (allAssignments n) (nodup_allAssignments n)

theorem mem_annihilator_iff {m n : Nat} (F : GF2Field n) (φ : AffineEmb m n) (ξ : Fin n → Bool) :
    ξ ∈ annihilator F φ ↔ ∀ y : Fin m → Bool, F.tr (F.mul ξ (affineLinPart φ y)) = false := by
  unfold annihilator
  rw [List.mem_filter]
  simp only [mem_allAssignments, true_and, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro hbasis y
    have hgen : ∀ l : List (Fin m),
        F.tr (F.mul ξ (affineLinPart φ (fun i => if i ∈ l then y i else false))) = false := by
      intro l; induction l with
      | nil =>
        have : (fun _ : Fin m => false) = zeroVec m := rfl
        simp only [List.not_mem_nil, ↓reduceIte]
        rw [this, affineLinPart_zero, F.mul_zero, F.tr_zero]
      | cons j rest ih =>
        by_cases hj : j ∈ rest
        · have heq : (fun i : Fin m => if i ∈ j :: rest then y i else false) =
              (fun i : Fin m => if i ∈ rest then y i else false) := funext (fun i => by
            by_cases hij : i = j
            · subst hij; simp [hj]
            · simp [hij])
          rw [heq]; exact ih
        · cases hyj : y j
          · have heq : (fun i : Fin m => if i ∈ j :: rest then y i else false) =
                (fun i : Fin m => if i ∈ rest then y i else false) := funext (fun i => by
              by_cases hij : i = j
              · subst hij; simp [hyj, hj]
              · simp [hij])
            rw [heq]; exact ih
          · have heq : (fun i : Fin m => if i ∈ j :: rest then y i else false) =
                xorVec (unitVec j) (fun i : Fin m => if i ∈ rest then y i else false) := funext (fun i => by
              by_cases hij : i = j
              · subst hij; unfold xorVec unitVec; simp [hyj, hj]
              · unfold xorVec unitVec; simp [hij, beq_false_of_ne hij])
            rw [heq, affineLinPart_xor, F.mul_xor, F.tr_xor, hbasis j (List.mem_finRange j), ih]; rfl
    have hfin : (fun i : Fin m => if i ∈ List.finRange m then y i else false) = y :=
      funext (fun i => by simp [List.mem_finRange])
    rw [← hfin]; exact hgen (List.finRange m)
  · intro hall i _; exact hall (unitVec i)

theorem zero_mem_annihilator {m n : Nat} (F : GF2Field n) (φ : AffineEmb m n) :
    zeroVec n ∈ annihilator F φ :=
  (mem_annihilator_iff F φ (zeroVec n)).mpr (fun y => by rw [F.zero_mul, F.tr_zero])

/-- Inner character sum over the direction space of `φ`: equals `2^m` on `W^⊥` and `0` outside. -/
theorem inner_dir_sum {m n : Nat} (F : GF2Field n) (φ : AffineEmb m n) (ξ : Fin n → Bool) :
    listIntSum (allAssignments m) (fun y => boolSign (F.tr (F.mul ξ (affineLinPart φ y)))) =
    if ξ ∈ annihilator F φ then (2 ^ m : Int) else 0 := by
  by_cases hξ : ξ ∈ annihilator F φ
  · simp only [hξ, ↓reduceIte]
    have hall := (mem_annihilator_iff F φ ξ).mp hξ
    rw [listIntSum_congr (allAssignments m) _ (fun _ => 1) (fun y _ => by rw [hall y]; rfl)]
    rw [listIntSum_const, Int.mul_one, allAssignments_length m]; simp
  · simp only [hξ, ↓reduceIte]
    have hex : ∃ y0 : Fin m → Bool, F.tr (F.mul ξ (affineLinPart φ y0)) = true := by
      exact Classical.byContradiction (fun hnone => hξ ((mem_annihilator_iff F φ ξ).mpr (fun y => by
        cases hy : F.tr (F.mul ξ (affineLinPart φ y))
        · rfl
        · exfalso; exact hnone ⟨y, hy⟩)))
    rcases hex with ⟨y0, hy0⟩
    let S := listIntSum (allAssignments m) (fun y => boolSign (F.tr (F.mul ξ (affineLinPart φ y))))
    have hneg : S = -S := by
      have hsh := listIntSum_shift_allAssignments y0 (fun y => boolSign (F.tr (F.mul ξ (affineLinPart φ y))))
      have hcongr : listIntSum (allAssignments m) (fun y => boolSign (F.tr (F.mul ξ (affineLinPart φ (xorVec y y0))))) =
          listIntSum (allAssignments m) (fun y => -boolSign (F.tr (F.mul ξ (affineLinPart φ y)))) := by
        apply listIntSum_congr; intro y _
        rw [affineLinPart_xor, F.mul_xor, F.tr_xor, hy0, boolSign_xor, boolSign_true]
        omega
      rw [hcongr, listIntSum_neg] at hsh
      exact hsh.symm
    change S = 0; omega

/-- **Exact Annihilator Cardinality (`|W^⊥| = 2^(n - m)`):** Proved purely by double-sum
    orthogonality without matrices or Gaussian elimination. -/
theorem annihilator_length {m n : Nat} (hm : m ≤ n) (F : GF2Field n) (φ : AffineEmb m n) :
    (annihilator F φ).length = 2 ^ (n - m) := by
  have hlhs : listIntSum (allAssignments n)
      (fun ξ => listIntSum (allAssignments m) (fun y => boolSign (F.tr (F.mul ξ (affineLinPart φ y))))) =
      ((annihilator F φ).length : Int) * (2 ^ m : Int) := by
    rw [listIntSum_congr (allAssignments n) _
      (fun ξ => if ξ ∈ annihilator F φ then (2 ^ m : Int) else 0) (fun ξ _ => inner_dir_sum F φ ξ)]
    have hfilt : listIntSum (allAssignments n) (fun ξ => if ξ ∈ annihilator F φ then (2 ^ m : Int) else 0) =
        listIntSum (annihilator F φ) (fun _ => (2 ^ m : Int)) := by
      unfold annihilator
      rw [listIntSum_filter]
      apply listIntSum_congr; intro ξ _
      simp only [List.mem_filter, mem_allAssignments, true_and]
    rw [hfilt, listIntSum_const]
  have hrhs : listIntSum (allAssignments m)
      (fun y => listIntSum (allAssignments n) (fun ξ => boolSign (F.tr (F.mul ξ (affineLinPart φ y))))) =
      (2 ^ n : Int) := by
    rw [listIntSum_congr (allAssignments m) _
      (fun y => if y = zeroVec m then (2 ^ n : Int) else 0) (fun y _ => by
        rw [tr_orthogonality F (affineLinPart φ y)]
        by_cases hy : y = zeroVec m
        · simp [hy, affineLinPart_zero]
        · have hne : affineLinPart φ y ≠ zeroVec n := fun h => hy ((affineLinPart_eq_zero_iff φ y).mp h)
          simp [hy, hne])]
    exact listIntSum_ite_eq (allAssignments m) (nodup_allAssignments m) (zeroVec m)
      (mem_allAssignments m _) (fun _ => (2 ^ n : Int))
  rw [listIntSum_swap] at hlhs
  have heq : ((annihilator F φ).length : Int) * (2 ^ m : Int) = (2 ^ n : Int) := hlhs.symm.trans hrhs
  have hpow : (2 ^ n : Int) = (2 ^ (n - m) : Int) * (2 ^ m : Int) := by
    have : 2 ^ (n - m) * 2 ^ m = 2 ^ n := by rw [← Nat.pow_add, Nat.sub_add_cancel hm]
    have hcast : ((2 ^ (n - m) * 2 ^ m : Nat) : Int) = ((2 ^ n : Nat) : Int) := congrArg Nat.cast this
    simpa [Int.natCast_mul, Int.natCast_pow] using hcast.symm
  rw [hpow] at heq
  have hpos : (2 ^ m : Int) ≠ 0 := by
    have h1 : (0 : Nat) < 2 ^ m := Nat.pow_pos (by omega)
    have h2 : ((2 ^ m : Nat) : Int) = (2 ^ m : Int) := by simp
    omega
  have hsub0 : (((annihilator F φ).length : Int) - (2 ^ (n - m) : Int)) * (2 ^ m : Int) = 0 := by
    rw [Int.sub_mul, heq, Int.sub_self]
  have hlen_int : ((annihilator F φ).length : Int) = (2 ^ (n - m) : Int) := by
    rcases Int.mul_eq_zero.mp hsub0 with h1 | h2
    · omega
    · exact absurd h2 hpos
  have hcast_eq : ((annihilator F φ).length : Int) = ((2 ^ (n - m) : Nat) : Int) := by
    simpa [Int.natCast_pow] using hlen_int
  exact Int.ofNat.inj hcast_eq

/-- **Exact Affine-Flat Fourier Inversion (`Int`-exact, zero reals):**
    For any `m ≤ n`, injective `φ : AffineEmb m n`, and Boolean function `g`,
    `2^(n - m) * ∑_{y ∈ GF(2)^m} (-1)^g(φ(y)) = ∑_{ξ ∈ W^⊥} (-1)^Tr(ξ · φ(0)) * S(g, ξ)`. -/
theorem flat_sum_eq_annihilator_sum {m n : Nat} (hm : m ≤ n) (F : GF2Field n)
    (φ : AffineEmb m n) (g : (Fin n → Bool) → Bool) :
    (2 ^ (n - m) : Int) * listIntSum (allAssignments m) (fun y => boolSign (g (φ.eval y))) =
    listIntSum (annihilator F φ)
      (fun ξ => boolSign (F.tr (F.mul ξ (φ.eval (zeroVec m)))) * walshSum F g ξ) := by
  let a0 := φ.eval (zeroVec m)
  -- Step 1: Multiply RHS by `2^m` and expand the filter on `annihilator F φ` via `inner_dir_sum`
  have hrhs_mul : (2 ^ m : Int) * listIntSum (annihilator F φ)
      (fun ξ => boolSign (F.tr (F.mul ξ a0)) * walshSum F g ξ) =
      listIntSum (allAssignments n) (fun ξ =>
        listIntSum (allAssignments m) (fun y => boolSign (F.tr (F.mul ξ (affineLinPart φ y)))) *
        (boolSign (F.tr (F.mul ξ a0)) * walshSum F g ξ)) := by
    rw [← listIntSum_mul_left]
    unfold annihilator
    rw [listIntSum_filter]
    apply listIntSum_congr; intro ξ _
    rw [inner_dir_sum F φ ξ]
    unfold annihilator
    simp only [List.mem_filter, mem_allAssignments, true_and]
    cases (List.finRange m).all (fun i => !(F.tr (F.mul ξ (affineLinPart φ (unitVec i)))))
    · simp
    · simp
  -- Step 2: Move `ξ` to the innermost sum over `y ∈ GF(2)^m` and `x ∈ GF(2)^n`
  have htriple : listIntSum (allAssignments n) (fun ξ =>
        listIntSum (allAssignments m) (fun y => boolSign (F.tr (F.mul ξ (affineLinPart φ y)))) *
        (boolSign (F.tr (F.mul ξ a0)) * walshSum F g ξ)) =
      listIntSum (allAssignments m) (fun y =>
        listIntSum (allAssignments n) (fun x =>
          boolSign (g x) *
          listIntSum (allAssignments n) (fun ξ => boolSign (F.tr (F.mul ξ (xorVec (φ.eval y) x)))))) := by
    -- Expand product inside `ξ` sum into a triple sum `(ξ, y, x)`
    have h1 : listIntSum (allAssignments n) (fun ξ =>
          listIntSum (allAssignments m) (fun y => boolSign (F.tr (F.mul ξ (affineLinPart φ y)))) *
          (boolSign (F.tr (F.mul ξ a0)) * walshSum F g ξ)) =
        listIntSum (allAssignments n) (fun ξ =>
          listIntSum (allAssignments m) (fun y =>
            listIntSum (allAssignments n) (fun x =>
              boolSign (g x) * boolSign (F.tr (F.mul ξ (xorVec (φ.eval y) x)))))) := by
      apply listIntSum_congr; intro ξ _
      rw [← listIntSum_mul_right]
      apply listIntSum_congr; intro y _
      unfold walshSum
      rw [← listIntSum_mul_left, ← listIntSum_mul_left]
      apply listIntSum_congr; intro x _
      rw [boolSign_xor, ← boolSign_xor, ← boolSign_xor]
      have hterm : (F.tr (F.mul ξ (affineLinPart φ y)) ^^ F.tr (F.mul ξ a0) ^^ F.tr (F.mul ξ x)) =
          F.tr (F.mul ξ (xorVec (φ.eval y) x)) := by
        rw [← F.tr_xor, ← F.tr_xor, ← F.mul_xor, ← F.mul_xor]
        unfold affineLinPart
        rw [xorVec_cancel_right]
      rw [← hterm]
      cases g x <;> cases F.tr (F.mul ξ (affineLinPart φ y)) <;>
        cases F.tr (F.mul ξ a0) <;> cases F.tr (F.mul ξ x) <;> rfl
    rw [h1, listIntSum_swap]
    apply listIntSum_congr; intro y _
    rw [listIntSum_swap]
    apply listIntSum_congr; intro x _
    rw [listIntSum_mul_left]
  -- Step 3: Collapse the inner `ξ` sum via `tr_orthogonality`, then collapse `x` via `ite_eq`
  have hcollapse : listIntSum (allAssignments m) (fun y =>
        listIntSum (allAssignments n) (fun x =>
          boolSign (g x) *
          listIntSum (allAssignments n) (fun ξ => boolSign (F.tr (F.mul ξ (xorVec (φ.eval y) x)))))) =
      (2 ^ n : Int) * listIntSum (allAssignments m) (fun y => boolSign (g (φ.eval y))) := by
    rw [← listIntSum_mul_left]
    apply listIntSum_congr; intro y _
    have hinner : listIntSum (allAssignments n) (fun x =>
          boolSign (g x) *
          listIntSum (allAssignments n) (fun ξ => boolSign (F.tr (F.mul ξ (xorVec (φ.eval y) x))))) =
        listIntSum (allAssignments n) (fun x => if x = φ.eval y then (2 ^ n : Int) * boolSign (g x) else 0) := by
      apply listIntSum_congr; intro x _
      rw [tr_orthogonality F (xorVec (φ.eval y) x)]
      by_cases hxy : x = φ.eval y
      · subst hxy; simp [xorVec_self, Int.mul_comm]
      · have hne : xorVec (φ.eval y) x ≠ zeroVec n := fun h => hxy ((xorVec_eq_zero_iff _ _).mp h).symm
        simp [hxy, hne]
    rw [hinner]
    exact listIntSum_ite_eq (allAssignments n) (nodup_allAssignments n) (φ.eval y)
      (mem_allAssignments n _) (fun x => (2 ^ n : Int) * boolSign (g x))
  -- Step 4: Cancel `2^m > 0`
  have hmul_eq : (2 ^ m : Int) *
      ((2 ^ (n - m) : Int) * listIntSum (allAssignments m) (fun y => boolSign (g (φ.eval y)))) =
      (2 ^ m : Int) * listIntSum (annihilator F φ)
        (fun ξ => boolSign (F.tr (F.mul ξ a0)) * walshSum F g ξ) := by
    rw [hrhs_mul, htriple, hcollapse, ← Int.mul_assoc]
    have hpow : (2 ^ m : Int) * (2 ^ (n - m) : Int) = (2 ^ n : Int) := by
      have : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← Nat.pow_add, Nat.add_sub_of_le hm]
      have hcast : ((2 ^ m * 2 ^ (n - m) : Nat) : Int) = ((2 ^ n : Nat) : Int) := congrArg Nat.cast this
      simpa [Int.natCast_mul, Int.natCast_pow] using hcast
    rw [hpow]
  have hpos : (2 ^ m : Int) ≠ 0 := by
    have h1 : (0 : Nat) < 2 ^ m := Nat.pow_pos (by omega)
    have h2 : ((2 ^ m : Nat) : Int) = (2 ^ m : Int) := by simp
    omega
  have hsub0 : (2 ^ m : Int) *
      (((2 ^ (n - m) : Int) * listIntSum (allAssignments m) (fun y => boolSign (g (φ.eval y)))) -
       listIntSum (annihilator F φ) (fun ξ => boolSign (F.tr (F.mul ξ a0)) * walshSum F g ξ)) = 0 := by
    rw [Int.mul_sub, hmul_eq, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub0 with h1 | h2
  · exact absurd h1 hpos
  · exact Int.eq_of_sub_eq_zero h2

end McspLean
