import McspLean.GF2Field

/-!
# Explicit Polynomial-Basis Finite Field `GF(2¹⁸) = 𝔽₂[X] / (X¹⁸ + X⁵ + X² + X + 1)`

Zero-dependency, 100% kernel-checked Lean 4 construction of:
1. Carryless polynomial arithmetic over `𝔽₂` (`bitLen`, `clMul`, `polyDivMod`, `polyMod`,
   `polyExtGcd`) with full ring laws, Euclidean uniqueness, and Bézout identity.
2. Generic field constructor `gf2FieldOfIrred` turning ANY irreducible degree-`n` polynomial
   modulus `P` + valid trace mask into a verified `GF2Field n`.
3. Concrete v16/v17 18-input benchmark field `gf2_18` (`P = 0x40027`, trace mask `0x22000`):
   - Kernel-checked irreducibility (zero divisors of degree `1..9`, verified via `decide`).
   - Kernel-checked Frobenius trace identity `frobTrace 18 x = if tr x then 1 else 0`
     across all `2¹⁸` elements (by linearity from the 18 basis checks).
   - Unconditional exact balance: `wt(invTrace gf2_18) = 131,072`.
   - Unconditional half-degree subfield obstruction: `¬ R_t 9 (invTrace gf2_18)` via the
     verified 9-element basis of `GF(2⁹) ⊂ GF(2¹⁸)`.
-/

namespace McspLean
namespace GF2Poly

/-! ### Part 1: Bitvector ↔ `Nat` Encoding (`natToVec` / `vecToNat`) -/

def natToVec (n : Nat) (a : Nat) : Fin n → Bool :=
  fun i => a.testBit i.val

def vecToNat : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, x =>
    2 * vecToNat n (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) +
    (if x ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0)

theorem vecToNat_lt : ∀ (n : Nat) (x : Fin n → Bool), vecToNat n x < 2 ^ n := by
  intro n; induction n with
  | zero => intro _; simp [vecToNat]
  | succ n ih =>
    intro x; unfold vecToNat
    have h := ih (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [Nat.pow_succ]
    cases x ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega

theorem testBit_two_mul_add_bit (q : Nat) (b : Bool) (j : Nat) :
    (2 * q + (if b then 1 else 0)).testBit j =
    match j with
    | 0 => b
    | j' + 1 => q.testBit j' := by
  cases j with
  | zero =>
    rw [Nat.testBit_zero]
    cases b <;> simp <;> omega
  | succ j' =>
    rw [Nat.testBit_succ]
    have hdiv : (2 * q + (if b then 1 else 0)) / 2 = q := by
      cases b <;> simp <;> omega
    rw [hdiv]

theorem testBit_vecToNat : ∀ (n : Nat) (x : Fin n → Bool) (j : Nat),
    (vecToNat n x).testBit j = if hj : j < n then x ⟨j, hj⟩ else false := by
  intro n; induction n with
  | zero => intro _ j; simp [vecToNat]
  | succ n ih =>
    intro x j
    unfold vecToNat
    rw [testBit_two_mul_add_bit]
    cases j with
    | zero => simp
    | succ j' =>
      dsimp only
      rw [ih]
      by_cases hlt : j' < n
      · simp [hlt]
      · have hnot : ¬ (j' + 1 < n + 1) := by omega
        simp [hlt, hnot]

theorem natToVec_vecToNat {n : Nat} (x : Fin n → Bool) : natToVec n (vecToNat n x) = x := by
  funext i; unfold natToVec
  rw [testBit_vecToNat]; simp [i.isLt]

theorem testBit_eq_false_of_lt_pow {a n j : Nat} (hlt : a < 2 ^ n) (hge : n ≤ j) :
    a.testBit j = false := by
  have h1 : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hge
  have hdiv : a / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

theorem vecToNat_natToVec {n a : Nat} (hlt : a < 2 ^ n) : vecToNat n (natToVec n a) = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_vecToNat]
  by_cases hj : j < n
  · simp [hj, natToVec]
  · simp only [hj, ↓reduceDIte]
    exact (testBit_eq_false_of_lt_pow hlt (by omega)).symm

theorem vecToNat_zero (n : Nat) : vecToNat n (zeroVec n) = 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_vecToNat]; by_cases hj : j < n <;> simp [hj, zeroVec]

theorem natToVec_zero (n : Nat) : natToVec n 0 = zeroVec n := by
  funext i; simp [natToVec, zeroVec]

theorem vecToNat_xor {n : Nat} (x y : Fin n → Bool) :
    vecToNat n (xorVec x y) = vecToNat n x ^^^ vecToNat n y := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor, testBit_vecToNat, testBit_vecToNat, testBit_vecToNat]
  by_cases hj : j < n
  · simp [hj, xorVec]
  · simp [hj]

theorem natToVec_xor (n a b : Nat) :
    natToVec n (a ^^^ b) = xorVec (natToVec n a) (natToVec n b) := by
  funext i; simp [natToVec, xorVec, Nat.testBit_xor]

/-! ### Part 2: `𝔽₂[X]` Polynomial Arithmetic via `Nat` Bitmasks -/

/-- Bit-length of `a : Nat` (`0` for `a = 0`, `deg(a) + 1` for `a > 0`). -/
def bitLen (a : Nat) : Nat :=
  if a = 0 then 0 else 1 + bitLen (a / 2)

theorem bitLen_zero : bitLen 0 = 0 := by unfold bitLen; rfl

theorem bitLen_pos_eq {a : Nat} (ha : a ≠ 0) : bitLen a = 1 + bitLen (a / 2) := by
  conv => lhs; unfold bitLen
  simp [ha]

theorem bitLen_eq_zero_iff (a : Nat) : bitLen a = 0 ↔ a = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [bitLen_zero]
  · rw [bitLen_pos_eq ha]; omega

theorem bitLen_pos_of_ne_zero {a : Nat} (ha : a ≠ 0) : 1 ≤ bitLen a := by
  rw [bitLen_pos_eq ha]; omega

theorem lt_pow_bitLen : ∀ a : Nat, a < 2 ^ bitLen a := by
  intro a
  refine Nat.strongRecOn a (fun a ih => ?_)
  by_cases ha : a = 0
  · subst ha; simp [bitLen_zero]
  · rw [bitLen_pos_eq ha]
    have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
    have hrec := ih (a / 2) hlt
    rw [Nat.add_comm, Nat.pow_succ]
    omega

theorem pow_pred_bitLen_le : ∀ a : Nat, a ≠ 0 → 2 ^ (bitLen a - 1) ≤ a := by
  intro a
  refine Nat.strongRecOn a (fun a ih ha => ?_)
  rw [bitLen_pos_eq ha]
  by_cases hdiv : a / 2 = 0
  · rw [hdiv, bitLen_zero]; simp; omega
  · have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
    have hrec := ih (a / 2) hlt hdiv
    have hpos : 1 ≤ bitLen (a / 2) := bitLen_pos_of_ne_zero hdiv
    have hexp : 1 + bitLen (a / 2) - 1 = (bitLen (a / 2) - 1) + 1 := by omega
    rw [hexp, Nat.pow_succ]
    omega

theorem bitLen_le_iff (a k : Nat) : bitLen a ≤ k ↔ a < 2 ^ k := by
  constructor
  · intro hle
    exact Nat.lt_of_lt_of_le (lt_pow_bitLen a) (Nat.pow_le_pow_right (by omega) hle)
  · intro hlt
    by_cases ha : a = 0
    · subst ha; rw [bitLen_zero]; omega
    · exact Classical.byContradiction (fun hgt => by
        have h1 : k ≤ bitLen a - 1 := by omega
        have h2 : 2 ^ k ≤ 2 ^ (bitLen a - 1) := Nat.pow_le_pow_right (by omega) h1
        have h3 := pow_pred_bitLen_le a ha
        omega)

theorem testBit_pred_bitLen {a : Nat} (ha : a ≠ 0) : a.testBit (bitLen a - 1) = true := by
  have h1 := pow_pred_bitLen_le a ha
  have h2 := lt_pow_bitLen a
  have hpos := bitLen_pos_of_ne_zero ha
  have hpow : 2 ^ bitLen a = 2 * 2 ^ (bitLen a - 1) := by
    have : bitLen a = (bitLen a - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    omega
  have hdiv : a / 2 ^ (bitLen a - 1) = 1 := by
    have hge1 : 1 ≤ a / 2 ^ (bitLen a - 1) := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by simpa using h1)
    have hlt2 : a / 2 ^ (bitLen a - 1) < 2 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by omega)
    omega
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

theorem testBit_eq_false_of_ge_bitLen {a k : Nat} (hge : bitLen a ≤ k) : a.testBit k = false :=
  testBit_eq_false_of_lt_pow (lt_pow_bitLen a) hge

theorem bitLen_mul2 {a : Nat} (ha : a ≠ 0) : bitLen (a * 2) = bitLen a + 1 := by
  have hne : a * 2 ≠ 0 := by omega
  rw [bitLen_pos_eq hne, Nat.mul_div_cancel a (by omega)]
  omega

theorem bitLen_mul_pow2 {a k : Nat} (ha : a ≠ 0) : bitLen (a * 2 ^ k) = bitLen a + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, bitLen_mul2 (by have := Nat.pow_pos (n := k) (by omega : 0 < 2); exact Nat.mul_ne_zero ha (by omega)), ih]
    omega

theorem bitLen_xor_le (a b : Nat) : bitLen (a ^^^ b) ≤ max (bitLen a) (bitLen b) := by
  rw [bitLen_le_iff]
  have hlt : ∀ j, max (bitLen a) (bitLen b) ≤ j → (a ^^^ b).testBit j = false := fun j hj => by
    rw [Nat.testBit_xor,
        testBit_eq_false_of_ge_bitLen (by omega),
        testBit_eq_false_of_ge_bitLen (by omega)]
    rfl
  exact Classical.byContradiction (fun hge => by
    have hne : a ^^^ b ≠ 0 := by
      have : 0 < 2 ^ max (bitLen a) (bitLen b) := Nat.pow_pos (by omega)
      omega
    have hbl : max (bitLen a) (bitLen b) < bitLen (a ^^^ b) := by
      exact Classical.byContradiction (fun hle => hge ((bitLen_le_iff _ _).mp (by omega)))
    have ht := testBit_pred_bitLen hne
    have hf := hlt (bitLen (a ^^^ b) - 1) (by omega)
    rw [ht] at hf; cases hf)

theorem bitLen_xor_of_lt {a b : Nat} (hlt : bitLen a < bitLen b) : bitLen (a ^^^ b) = bitLen b := by
  have hle : bitLen (a ^^^ b) ≤ bitLen b := by
    have := bitLen_xor_le a b; omega
  have hb_ne : b ≠ 0 := fun h => by rw [h, bitLen_zero] at hlt; omega
  have ht : (a ^^^ b).testBit (bitLen b - 1) = true := by
    rw [Nat.testBit_xor, testBit_eq_false_of_ge_bitLen (by omega), testBit_pred_bitLen hb_ne]
    rfl
  have hge : bitLen b ≤ bitLen (a ^^^ b) := Classical.byContradiction (fun hlt' => by
    have hf := testBit_eq_false_of_ge_bitLen (a := a ^^^ b) (k := bitLen b - 1) (by omega)
    rw [ht] at hf; cases hf)
  omega

theorem bitLen_xor_cancel_top {a b : Nat} (ha : a ≠ 0) (heq : bitLen a = bitLen b) :
    bitLen (a ^^^ b) < bitLen a := by
  have hb : b ≠ 0 := fun h => by rw [h, bitLen_zero] at heq; exact (bitLen_eq_zero_iff a).mp heq |> ha
  have hle : bitLen (a ^^^ b) ≤ bitLen a := by have := bitLen_xor_le a b; omega
  by_cases hab : a ^^^ b = 0
  · rw [hab, bitLen_zero]; exact bitLen_pos_of_ne_zero ha
  · have htop : (a ^^^ b).testBit (bitLen a - 1) = false := by
      rw [Nat.testBit_xor, testBit_pred_bitLen ha, heq, testBit_pred_bitLen hb]; rfl
    exact Classical.byContradiction (fun hge => by
      have heq' : bitLen (a ^^^ b) = bitLen a := by omega
      have ht := testBit_pred_bitLen hab
      rw [heq', htop] at ht; cases ht)

theorem nat_xor_mul2 (a b : Nat) : (a ^^^ b) * 2 = (a * 2) ^^^ (b * 2) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor]
  cases j with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp
  | succ j' =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        Nat.mul_div_cancel _ (by omega), Nat.mul_div_cancel _ (by omega),
        Nat.mul_div_cancel _ (by omega), Nat.testBit_xor]

theorem nat_xor_div2 (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_xor]

theorem nat_xor_mod2 (a b : Nat) :
    ((a ^^^ b) % 2 == 1) = ((a % 2 == 1) ^^ (b % 2 == 1)) := by
  have h1 : ∀ x : Nat, (x % 2 == 1) = x.testBit 0 := fun x => by
    rw [Nat.testBit_zero]
    have hcases : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hcases with h | h <;> simp [h]
  rw [h1, h1, h1, Nat.testBit_xor]

/-- Carryless multiplication over `𝔽₂[X]`. -/
def clMul (a b : Nat) : Nat :=
  if a = 0 then 0
  else (if a % 2 = 1 then b else 0) ^^^ clMul (a / 2) (b * 2)

theorem clMul_zero_left (b : Nat) : clMul 0 b = 0 := by unfold clMul; rfl

theorem clMul_pos_unfold {a : Nat} (ha : a ≠ 0) (b : Nat) :
    clMul a b = (if a % 2 = 1 then b else 0) ^^^ clMul (a / 2) (b * 2) := by
  conv => lhs; unfold clMul
  simp [ha]

theorem clMul_zero_right : ∀ a : Nat, clMul a 0 = 0 := by
  intro a
  refine Nat.strongRecOn a (fun a ih => ?_)
  by_cases ha : a = 0
  · subst ha; exact clMul_zero_left 0
  · rw [clMul_pos_unfold ha]
    have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
    simp [ih (a / 2) hlt]

theorem clMul_one_left (b : Nat) : clMul 1 b = b := by
  rw [clMul_pos_unfold (by omega)]; simp [clMul_zero_left]

theorem clMul_shift_right : ∀ a b : Nat, clMul a (b * 2) = clMul a b * 2 := by
  intro a
  refine Nat.strongRecOn a (fun a ih b => ?_)
  by_cases ha : a = 0
  · subst ha; simp [clMul_zero_left]
  · rw [clMul_pos_unfold ha, clMul_pos_unfold ha]
    have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
    rw [ih (a / 2) hlt (b * 2), nat_xor_mul2]
    by_cases h : a % 2 = 1 <;> simp [h]

theorem clMul_xor_right : ∀ a b c : Nat, clMul a (b ^^^ c) = clMul a b ^^^ clMul a c := by
  intro a
  refine Nat.strongRecOn a (fun a ih b c => ?_)
  by_cases ha : a = 0
  · subst ha; simp [clMul_zero_left]
  · rw [clMul_pos_unfold ha, clMul_pos_unfold ha, clMul_pos_unfold ha]
    have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
    rw [nat_xor_mul2, ih (a / 2) hlt (b * 2) (c * 2)]
    by_cases hm : a % 2 = 1
    · simp only [hm, ↓reduceIte]
      apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]
      cases b.testBit j <;> cases c.testBit j <;>
        cases (clMul (a / 2) (b * 2)).testBit j <;> cases (clMul (a / 2) (c * 2)).testBit j <;> rfl
    · simp [hm]

theorem clMul_xor_left : ∀ s a b c : Nat, a + b ≤ s →
    clMul (a ^^^ b) c = clMul a c ^^^ clMul b c := by
  intro s
  induction s with
  | zero =>
    intro a b c hle
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [clMul_zero_left]
  | succ s ih =>
    intro a b c hle
    by_cases ha : a = 0
    · subst ha; simp [clMul_zero_left]
    · by_cases hb : b = 0
      · subst hb; simp [clMul_zero_left]
      · by_cases hab : a ^^^ b = 0
        · have heq : a = b := by
            apply Nat.eq_of_testBit_eq; intro j
            have h0 := congrArg (fun x => x.testBit j) hab
            rw [Nat.testBit_xor, Nat.zero_testBit] at h0
            cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> simp [ha', hb'] at h0 ⊢
          subst heq; simp [hab, clMul_zero_left]
        · rw [clMul_pos_unfold hab, clMul_pos_unfold ha, clMul_pos_unfold hb]
          rw [nat_xor_div2, ih (a / 2) (b / 2) (c * 2) (by omega)]
          have hmod := nat_xor_mod2 a b
          have hbit : (if (a ^^^ b) % 2 = 1 then c else 0) =
              (if a % 2 = 1 then c else 0) ^^^ (if b % 2 = 1 then c else 0) := by
            by_cases h1 : a % 2 = 1 <;> by_cases h2 : b % 2 = 1
            · simp only [h1, h2, beq_self_eq_true, Bool.xor_self, beq_eq_false_iff_ne] at hmod
              simp [h1, h2, hmod]
            · have h2' : (b % 2 == 1) = false := beq_false_of_ne h2
              simp only [h1, beq_self_eq_true, h2', Bool.xor_false, beq_iff_eq] at hmod
              simp [h1, h2, hmod]
            · have h1' : (a % 2 == 1) = false := beq_false_of_ne h1
              simp only [h1', h2, beq_self_eq_true, Bool.false_xor, beq_iff_eq] at hmod
              simp [h1, h2, hmod]
            · have h1' : (a % 2 == 1) = false := beq_false_of_ne h1
              have h2' : (b % 2 == 1) = false := beq_false_of_ne h2
              simp only [h1', h2', Bool.false_xor, beq_eq_false_iff_ne] at hmod
              simp [h1, h2, hmod]
          rw [hbit]
          apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]
          cases (if a % 2 = 1 then c else 0).testBit j <;>
            cases (if b % 2 = 1 then c else 0).testBit j <;>
            cases (clMul (a / 2) (c * 2)).testBit j <;>
            cases (clMul (b / 2) (c * 2)).testBit j <;> rfl

theorem clMul_xor_left' (a b c : Nat) : clMul (a ^^^ b) c = clMul a c ^^^ clMul b c :=
  clMul_xor_left (a + b) a b c (Nat.le_refl _)

theorem clMul_shift_left (a b : Nat) : clMul (a * 2) b = clMul a b * 2 := by
  by_cases ha : a = 0
  · subst ha; simp [clMul_zero_left]
  · rw [clMul_pos_unfold (by omega)]
    have hmod : ¬ (a * 2 % 2 = 1) := by omega
    simp only [hmod, ↓reduceIte, Nat.zero_xor, Nat.mul_div_cancel a Nat.zero_lt_two, clMul_shift_right]

theorem clMul_pow2_left (k b : Nat) : clMul (2 ^ k) b = b * 2 ^ k := by
  induction k with
  | zero => simp [clMul_one_left]
  | succ k ih =>
    rw [Nat.pow_succ, clMul_shift_left, ih, Nat.mul_assoc]

theorem clMul_one_right : ∀ a : Nat, clMul a 1 = a := by
  intro a
  refine Nat.strongRecOn a (fun a ih => ?_)
  by_cases ha : a = 0
  · subst ha; exact clMul_zero_left 1
  · rw [clMul_pos_unfold ha, show (1 * 2 : Nat) = 1 * 2 from rfl, clMul_shift_right, ih (a / 2) (Nat.div_lt_self (by omega) (by omega))]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_xor]
    cases j with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have h0 : (a / 2 * 2) % 2 = 0 := by omega
      rw [h0]; by_cases h : a % 2 = 1 <;> simp [h] <;> omega
    | succ j' =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel _ (by omega)]
      have h0 : (if a % 2 = 1 then 1 else 0) / 2 = 0 := by by_cases h : a % 2 = 1 <;> simp [h]
      rw [h0, Nat.zero_testBit, Bool.false_xor]

theorem clMul_comm : ∀ a b : Nat, clMul a b = clMul b a := by
  intro a
  refine Nat.strongRecOn a (fun a ih b => ?_)
  by_cases ha : a = 0
  · subst ha; rw [clMul_zero_left, clMul_zero_right]
  · rw [clMul_pos_unfold ha, clMul_shift_right, ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) b]
    have hsplit : a = (if a % 2 = 1 then 1 else 0) ^^^ (a / 2 * 2) := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_xor]
      cases j with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have h0 : (a / 2 * 2) % 2 = 0 := by omega
        rw [h0]; by_cases h : a % 2 = 1 <;> simp [h] <;> omega
      | succ j' =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel _ (by omega)]
        have h0 : (if a % 2 = 1 then 1 else 0) / 2 = 0 := by by_cases h : a % 2 = 1 <;> simp [h]
        rw [h0, Nat.zero_testBit, Bool.false_xor]
    conv => rhs; rw [hsplit]
    rw [clMul_xor_right, clMul_shift_right]
    by_cases h : a % 2 = 1 <;> simp [h, clMul_one_right, clMul_zero_right]

theorem clMul_assoc : ∀ a b c : Nat, clMul (clMul a b) c = clMul a (clMul b c) := by
  intro a
  refine Nat.strongRecOn a (fun a ih b c => ?_)
  by_cases ha : a = 0
  · subst ha; simp [clMul_zero_left]
  · rw [clMul_pos_unfold ha, clMul_pos_unfold ha, clMul_xor_left',
        clMul_shift_right, clMul_shift_left, clMul_shift_right,
        ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) b c]
    by_cases h : a % 2 = 1 <;> simp [h, clMul_zero_left]

theorem bitLen_clMul : ∀ a b : Nat, a ≠ 0 → b ≠ 0 →
    bitLen (clMul a b) = bitLen a + bitLen b - 1 := by
  intro a
  refine Nat.strongRecOn a (fun a ih b ha hb => ?_)
  by_cases ha1 : a = 1
  · subst ha1; rw [clMul_one_left, bitLen_pos_eq (a := 1) (by omega), bitLen_zero]; omega
  · have hdiv_ne : a / 2 ≠ 0 := by omega
    rw [clMul_pos_unfold ha]
    have hrec := ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) (b * 2) hdiv_ne (by omega)
    rw [bitLen_mul2 hb] at hrec
    have hbl_a : bitLen a = 1 + bitLen (a / 2) := bitLen_pos_eq ha
    have hbl_div : 1 ≤ bitLen (a / 2) := bitLen_pos_of_ne_zero hdiv_ne
    have hlt : bitLen (if a % 2 = 1 then b else 0) < bitLen (clMul (a / 2) (b * 2)) := by
      by_cases hm : a % 2 = 1
      · simp only [hm, ↓reduceIte]; omega
      · simp only [hm, ↓reduceIte, bitLen_zero]; omega
    rw [bitLen_xor_of_lt hlt]
    omega

/-! ### Part 3: Euclidean Division, Quotient Ring `𝔽₂[X]/(P)`, & Extended GCD -/

/-- Polynomial division with remainder in `𝔽₂[X]` (for `b ≠ 0`). -/
def polyDivMod (a b : Nat) : Nat × Nat :=
  if hb : b = 0 then (0, a)
  else if hlt : bitLen a < bitLen b then (0, a)
  else
    let shift := bitLen a - bitLen b
    let a' := a ^^^ (b * 2 ^ shift)
    let qr := polyDivMod a' b
    (qr.1 ^^^ 2 ^ shift, qr.2)
termination_by bitLen a
decreasing_by
  have ha_ne : a ≠ 0 := fun h => by
    rw [h, bitLen_zero] at hlt
    have := bitLen_pos_of_ne_zero hb
    omega
  have heq : bitLen a = bitLen (b * 2 ^ (bitLen a - bitLen b)) := by
    rw [bitLen_mul_pow2 hb]; omega
  exact bitLen_xor_cancel_top ha_ne heq

def polyDiv (a b : Nat) : Nat := (polyDivMod a b).1
def polyMod (a b : Nat) : Nat := (polyDivMod a b).2

theorem polyDivMod_spec : ∀ k a b : Nat, bitLen a ≤ k → b ≠ 0 →
    clMul (polyDivMod a b).1 b ^^^ (polyDivMod a b).2 = a ∧
    bitLen (polyDivMod a b).2 < bitLen b := by
  intro k
  induction k with
  | zero =>
    intro a b hle hb
    have ha0 : a = 0 := (bitLen_eq_zero_iff a).mp (by omega)
    subst ha0
    have h0lt : 0 < bitLen b := by have := bitLen_pos_of_ne_zero hb; omega
    unfold polyDivMod
    simp [hb, bitLen_zero, h0lt, clMul_zero_left]
  | succ k ih =>
    intro a b hle hb
    unfold polyDivMod
    by_cases hlt : bitLen a < bitLen b
    · simp [hb, hlt, clMul_zero_left]
    · simp only [hb, hlt, ↓reduceDIte]
      have ha_ne : a ≠ 0 := fun h => by
        rw [h, bitLen_zero] at hlt
        have := bitLen_pos_of_ne_zero hb
        omega
      let shift := bitLen a - bitLen b
      let a' := a ^^^ (b * 2 ^ shift)
      have ha'_lt : bitLen a' < bitLen a :=
        bitLen_xor_cancel_top ha_ne (by rw [bitLen_mul_pow2 hb]; omega)
      rcases ih a' b (by omega) hb with ⟨heq, hrem⟩
      refine ⟨?_, hrem⟩
      rw [clMul_xor_left', clMul_pow2_left]
      have hre : (clMul (polyDivMod a' b).1 b ^^^ b * 2 ^ shift) ^^^ (polyDivMod a' b).2 =
          (clMul (polyDivMod a' b).1 b ^^^ (polyDivMod a' b).2) ^^^ b * 2 ^ shift := by
        apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]
        cases (clMul (polyDivMod a' b).1 b).testBit j <;>
          cases (b * 2 ^ shift).testBit j <;>
          cases (polyDivMod a' b).2.testBit j <;> rfl
      rw [hre, heq]
      show (a ^^^ b * 2 ^ shift) ^^^ b * 2 ^ shift = a
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem polyDivMod_eq {a b : Nat} (hb : b ≠ 0) :
    clMul (polyDiv a b) b ^^^ polyMod a b = a :=
  (polyDivMod_spec (bitLen a) a b (Nat.le_refl _) hb).1

theorem bitLen_polyMod_lt {a b : Nat} (hb : b ≠ 0) :
    bitLen (polyMod a b) < bitLen b :=
  (polyDivMod_spec (bitLen a) a b (Nat.le_refl _) hb).2

theorem polyDivMod_unique {a b q r : Nat} (hb : b ≠ 0)
    (heq : clMul q b ^^^ r = a) (hrem : bitLen r < bitLen b) :
    q = polyDiv a b ∧ r = polyMod a b := by
  have hswap : ∀ x1 x2 y1 y2 : Bool, (x1 ^^ x2) = (y1 ^^ y2) → (x1 ^^ y1) = (x2 ^^ y2) := by
    intro x1 x2 y1 y2; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp
  have hxe : ∀ x y : Bool, (x ^^ y) = false → x = y := by
    intro x y; cases x <;> cases y <;> simp
  have hspec := polyDivMod_eq (a := a) hb
  have hrem2 := bitLen_polyMod_lt (a := a) hb
  have hdiff : clMul (q ^^^ polyDiv a b) b = r ^^^ polyMod a b := by
    rw [clMul_xor_left']
    have h1 : clMul q b ^^^ r = clMul (polyDiv a b) b ^^^ polyMod a b := heq.trans hspec.symm
    apply Nat.eq_of_testBit_eq; intro j
    have hj := congrArg (fun x => x.testBit j) h1
    simp only [Nat.testBit_xor] at hj ⊢
    exact hswap _ _ _ _ hj
  have hq_eq : q = polyDiv a b := by
    exact Classical.byContradiction (fun hne => by
      have hqne : q ^^^ polyDiv a b ≠ 0 := by
        intro h0; apply hne
        apply Nat.eq_of_testBit_eq; intro j
        have hj := congrArg (fun x => x.testBit j) h0
        rw [Nat.testBit_xor, Nat.zero_testBit] at hj
        exact hxe _ _ hj
      have hbl_l := bitLen_clMul (q ^^^ polyDiv a b) b hqne hb
      have hbl_q := bitLen_pos_of_ne_zero hqne
      have hbl_r := bitLen_xor_le r (polyMod a b)
      rw [hdiff] at hbl_l
      omega)
  subst hq_eq
  rw [Nat.xor_self, clMul_zero_left] at hdiff
  have hr_eq : r = polyMod a b := by
    apply Nat.eq_of_testBit_eq; intro j
    have hj := congrArg (fun x => x.testBit j) hdiff.symm
    rw [Nat.testBit_xor, Nat.zero_testBit] at hj
    exact hxe _ _ hj
  exact ⟨rfl, hr_eq⟩

theorem polyMod_eq_of_lt {a b : Nat} (hb : b ≠ 0) (hlt : bitLen a < bitLen b) :
    polyMod a b = a :=
  (polyDivMod_unique hb (by rw [clMul_zero_left, Nat.zero_xor]) hlt).2.symm

theorem polyMod_zero {b : Nat} (hb : b ≠ 0) : polyMod 0 b = 0 :=
  polyMod_eq_of_lt hb (by rw [bitLen_zero]; exact bitLen_pos_of_ne_zero hb)

theorem polyMod_xor {a1 a2 b : Nat} (hb : b ≠ 0) :
    polyMod (a1 ^^^ a2) b = polyMod a1 b ^^^ polyMod a2 b := by
  have h1 := polyDivMod_eq (a := a1) hb
  have h2 := polyDivMod_eq (a := a2) hb
  have hrem : bitLen (polyMod a1 b ^^^ polyMod a2 b) < bitLen b := by
    have := bitLen_xor_le (polyMod a1 b) (polyMod a2 b)
    have := bitLen_polyMod_lt (a := a1) hb
    have := bitLen_polyMod_lt (a := a2) hb
    omega
  have heq : clMul (polyDiv a1 b ^^^ polyDiv a2 b) b ^^^ (polyMod a1 b ^^^ polyMod a2 b) = a1 ^^^ a2 := by
    rw [clMul_xor_left']
    conv => rhs; rw [← h1, ← h2]
    apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]
    cases (clMul (polyDiv a1 b) b).testBit j <;> cases (clMul (polyDiv a2 b) b).testBit j <;>
      cases (polyMod a1 b).testBit j <;> cases (polyMod a2 b).testBit j <;> rfl
  exact (polyDivMod_unique hb heq hrem).2.symm

theorem polyMod_clMul_mod_left {a1 a2 b : Nat} (hb : b ≠ 0) :
    polyMod (clMul (polyMod a1 b) a2) b = polyMod (clMul a1 a2) b := by
  have h1 := polyDivMod_eq (a := a1) hb
  have hq : clMul (polyDiv (clMul (polyMod a1 b) a2) b ^^^ clMul (polyDiv a1 b) a2) b ^^^
      polyMod (clMul (polyMod a1 b) a2) b = clMul a1 a2 := by
    rw [clMul_xor_left', clMul_assoc, clMul_comm a2 b, ← clMul_assoc]
    have h2 := polyDivMod_eq (a := clMul (polyMod a1 b) a2) hb
    conv => rhs; rw [← h1, clMul_xor_left', ← h2]
    apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]
    cases (clMul (polyDiv (clMul (polyMod a1 b) a2) b) b).testBit j <;>
      cases (clMul (clMul (polyDiv a1 b) b) a2).testBit j <;>
      cases (polyMod (clMul (polyMod a1 b) a2) b).testBit j <;> rfl
  exact (polyDivMod_unique hb hq (bitLen_polyMod_lt hb)).2

theorem polyMod_clMul_mod_right {a1 a2 b : Nat} (hb : b ≠ 0) :
    polyMod (clMul a1 (polyMod a2 b)) b = polyMod (clMul a1 a2) b := by
  rw [clMul_comm a1 (polyMod a2 b), clMul_comm a1 a2]
  exact polyMod_clMul_mod_left hb

/-- Extended Euclidean algorithm in `𝔽₂[X]`, returning `(g, u, v)` with `u·a ⊕ v·b = g`. -/
def polyExtGcd (a b : Nat) : Nat × Nat × Nat :=
  if _hb : b = 0 then (a, 1, 0)
  else
    let qr := polyDivMod a b
    let res := polyExtGcd b qr.2
    (res.1, res.2.2, res.2.1 ^^^ clMul qr.1 res.2.2)
termination_by bitLen b
decreasing_by
  exact bitLen_polyMod_lt _hb

theorem polyExtGcd_spec : ∀ k a b : Nat, bitLen b ≤ k →
    let res := polyExtGcd a b
    clMul res.2.1 a ^^^ clMul res.2.2 b = res.1 ∧
    ((a ≠ 0 ∨ b ≠ 0) → res.1 ≠ 0) ∧
    (res.1 ≠ 0 → polyMod a res.1 = 0 ∧ polyMod b res.1 = 0) := by
  intro k
  induction k with
  | zero =>
    intro a b hle
    have hb0 : b = 0 := (bitLen_eq_zero_iff b).mp (by omega)
    subst hb0
    unfold polyExtGcd
    simp only [↓reduceDIte, clMul_one_left, clMul_zero_left, Nat.xor_zero]
    refine ⟨trivial, fun h => h.elim id (fun h0 => absurd rfl h0), fun ha => ?_⟩
    exact ⟨(polyDivMod_unique ha (by rw [clMul_one_left, Nat.xor_zero])
            (by rw [bitLen_zero]; exact bitLen_pos_of_ne_zero ha)).2.symm,
           polyMod_zero ha⟩
  | succ k ih =>
    intro a b hle
    by_cases hb : b = 0
    · subst hb
      unfold polyExtGcd
      simp only [↓reduceDIte, clMul_one_left, clMul_zero_left, Nat.xor_zero]
      refine ⟨trivial, fun h => h.elim id (fun h0 => absurd rfl h0), fun ha => ?_⟩
      exact ⟨(polyDivMod_unique ha (by rw [clMul_one_left, Nat.xor_zero])
              (by rw [bitLen_zero]; exact bitLen_pos_of_ne_zero ha)).2.symm,
             polyMod_zero ha⟩
    · unfold polyExtGcd
      simp only [hb, ↓reduceDIte]
      have hr_lt : bitLen (polyMod a b) < bitLen b := bitLen_polyMod_lt hb
      rcases ih b (polyMod a b) (by omega) with ⟨hbez, hne, hdiv⟩
      let res := polyExtGcd b (polyMod a b)
      have hbez' : clMul res.2.2 a ^^^ clMul (res.2.1 ^^^ clMul (polyDiv a b) res.2.2) b = res.1 := by
        have hdm := polyDivMod_eq (a := a) hb
        conv => lhs; arg 1; rw [← hdm]
        rw [clMul_xor_right, clMul_xor_left', ← hbez]
        have hsame : clMul res.2.2 (clMul (polyDiv a b) b) = clMul (clMul (polyDiv a b) res.2.2) b := by
          rw [clMul_comm res.2.2, clMul_assoc, clMul_comm b, ← clMul_assoc, clMul_comm (polyDiv a b) res.2.2]
        rw [hsame]
        apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]
        cases (clMul (clMul (polyDiv a b) res.2.2) b).testBit j <;>
          cases (clMul res.2.2 (polyMod a b)).testBit j <;>
          cases (clMul res.2.1 b).testBit j <;> rfl
      refine ⟨hbez', fun _ => hne (Or.inl hb), fun hg => ?_⟩
      rcases hdiv hg with ⟨hdiv_b, hdiv_r⟩
      refine ⟨?_, hdiv_b⟩
      have hdm := polyDivMod_eq (a := a) hb
      change (polyExtGcd b (polyMod a b)).1 ≠ 0 at hg
      change polyMod a (polyExtGcd b (polyMod a b)).1 = 0
      conv => lhs; arg 1; rw [← hdm]
      rw [polyMod_xor hg, ← polyMod_clMul_mod_right hg, hdiv_b, clMul_zero_right,
          polyMod_zero hg, hdiv_r, Nat.xor_zero]

/-! ### Part 4: Generic Field Construction from Any Irreducible Polynomial Over `𝔽₂` -/

/-- If `P` has `bitLen P = n + 1` and no divisor `d` with `1 < bitLen d ≤ n / 2 + 1`, then
    `P` has no divisor `d` with `1 < bitLen d < n + 1` at all. -/
theorem no_proper_divisor_of_half_check {n P : Nat} (hP : bitLen P = n + 1)
    (hhalf : ∀ d : Nat, 1 < bitLen d → bitLen d ≤ n / 2 + 1 → polyMod P d ≠ 0) :
    ∀ d : Nat, 1 < bitLen d → bitLen d < n + 1 → polyMod P d ≠ 0 := by
  intro d hd1 hdlt hdiv
  by_cases hle : bitLen d ≤ n / 2 + 1
  · exact hhalf d hd1 hle hdiv
  · have hd_ne : d ≠ 0 := fun h => by rw [h, bitLen_zero] at hd1; omega
    have hdm := polyDivMod_eq (a := P) hd_ne
    rw [hdiv, Nat.xor_zero] at hdm
    let q := polyDiv P d
    have hP_ne : P ≠ 0 := fun h => by rw [h, bitLen_zero] at hP; omega
    have hq_ne : q ≠ 0 := fun h => by dsimp [q] at h; rw [h, clMul_zero_left] at hdm; exact hP_ne hdm.symm
    have hbl := bitLen_clMul q d hq_ne hd_ne
    rw [hdm, hP] at hbl
    have hq_gt1 : 1 < bitLen q := by omega
    have hq_le : bitLen q ≤ n / 2 + 1 := by omega
    have hq_div : polyMod P q = 0 := by
      have heq : clMul d q ^^^ 0 = P := by rw [Nat.xor_zero, clMul_comm]; exact hdm
      exact (polyDivMod_unique hq_ne heq (by rw [bitLen_zero]; exact bitLen_pos_of_ne_zero hq_ne)).2.symm
    exact hhalf q hq_gt1 hq_le hq_div

/-- Construct a verified `GF2Field n` for `𝔽₂[X] / (P)` from an irreducible modulus `P`
    of degree `n ≥ 1` and a valid trace mask `tmask`. -/
def gf2FieldOfIrred {n : Nat} (hn : 1 ≤ n) (P tmask : Nat)
    (hP : bitLen P = n + 1)
    (hhalf : ∀ d : Nat, 1 < bitLen d → bitLen d ≤ n / 2 + 1 → polyMod P d ≠ 0)
    (htr_sq : ∀ a : Nat, a < 2 ^ n →
      xorMask (natToVec n tmask) (natToVec n (polyMod (clMul a a) P)) =
      xorMask (natToVec n tmask) (natToVec n a))
    (htr_surj : ∃ a : Nat, a < 2 ^ n ∧ xorMask (natToVec n tmask) (natToVec n a) = true) :
    GF2Field n :=
  have hP_ne : P ≠ 0 := fun h => by rw [h, bitLen_zero] at hP; omega
  have h1_lt : 1 < 2 ^ n := by
    have : 2 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
      simpa using this
    omega
  have h1_bl : bitLen 1 < bitLen P := by
    rw [hP, bitLen_pos_eq (by omega), bitLen_zero]; omega
  have hmod_lt : ∀ a : Nat, polyMod a P < 2 ^ n := fun a => by
    have h := bitLen_polyMod_lt (a := a) hP_ne
    exact (bitLen_le_iff _ _).mp (by omega)
  have hmul_spec : ∀ x y : Fin n → Bool,
      vecToNat n (natToVec n (polyMod (clMul (vecToNat n x) (vecToNat n y)) P)) =
      polyMod (clMul (vecToNat n x) (vecToNat n y)) P := fun x y =>
    vecToNat_natToVec (hmod_lt _)
  { one := natToVec n 1
    mul := fun x y => natToVec n (polyMod (clMul (vecToNat n x) (vecToNat n y)) P)
    inv := fun x =>
      let a := vecToNat n x
      if a = 0 then zeroVec n else natToVec n (polyMod (polyExtGcd a P).2.1 P)
    tr  := fun x => xorMask (natToVec n tmask) x
    one_ne_zero := fun h => by
      have h0 := congrArg (vecToNat n) h
      rw [vecToNat_natToVec h1_lt, vecToNat_zero] at h0
      omega
    mul_comm := fun x y => by simp only [clMul_comm]
    mul_assoc := fun x y z => by
      rw [hmul_spec x y, hmul_spec y z, polyMod_clMul_mod_left hP_ne,
          polyMod_clMul_mod_right hP_ne, clMul_assoc]
    mul_one := fun x => by
      rw [vecToNat_natToVec h1_lt, clMul_one_right]
      have hbl : bitLen (vecToNat n x) < bitLen P := by
        have := (bitLen_le_iff (vecToNat n x) n).mpr (vecToNat_lt n x)
        omega
      rw [polyMod_eq_of_lt hP_ne hbl, natToVec_vecToNat]
    mul_zero := fun x => by
      rw [vecToNat_zero, clMul_zero_right, polyMod_zero hP_ne, natToVec_zero]
    mul_xor := fun x y z => by
      rw [vecToNat_xor, clMul_xor_right, polyMod_xor hP_ne, natToVec_xor]
    inv_zero := by simp [vecToNat_zero]
    mul_inv := fun x hx => by
      dsimp only
      have ha_ne : vecToNat n x ≠ 0 := fun h0 => hx (by
        rw [← natToVec_vecToNat x, h0, natToVec_zero])
      simp only [ha_ne, ↓reduceIte]
      rw [vecToNat_natToVec (hmod_lt _), polyMod_clMul_mod_right hP_ne, clMul_comm (vecToNat n x)]
      rcases polyExtGcd_spec (bitLen P) (vecToNat n x) P (Nat.le_refl _) with ⟨hbez, hg_ne0, hdiv⟩
      have hg_ne : (polyExtGcd (vecToNat n x) P).1 ≠ 0 := hg_ne0 (Or.inr hP_ne)
      rcases hdiv hg_ne with ⟨hdiv_a, hdiv_P⟩
      -- `g` divides `a` (degree `< n`) and `P` (irreducible degree `n`), so `g = 1`!
      have hg_ltP : bitLen (polyExtGcd (vecToNat n x) P).1 < n + 1 := by
        have hdm := polyDivMod_eq (a := vecToNat n x) hg_ne
        rw [hdiv_a, Nat.xor_zero] at hdm
        have hq_ne : polyDiv (vecToNat n x) (polyExtGcd (vecToNat n x) P).1 ≠ 0 := fun h => by
          rw [h, clMul_zero_left] at hdm; exact ha_ne hdm.symm
        have hbl := bitLen_clMul _ _ hq_ne hg_ne
        rw [hdm] at hbl
        have hbl_a : bitLen (vecToNat n x) ≤ n := (bitLen_le_iff _ _).mpr (vecToNat_lt n x)
        have hq_pos := bitLen_pos_of_ne_zero hq_ne
        omega
      have hg_bl1 : bitLen (polyExtGcd (vecToNat n x) P).1 = 1 := by
        have hg_pos := bitLen_pos_of_ne_zero hg_ne
        exact Classical.byContradiction (fun hne1 =>
          no_proper_divisor_of_half_check hP hhalf _ (by omega) hg_ltP hdiv_P)
      have hg_eq1 : (polyExtGcd (vecToNat n x) P).1 = 1 := by
        have h1 := lt_pow_bitLen (polyExtGcd (vecToNat n x) P).1
        rw [hg_bl1] at h1; omega
      have hmod_bez := congrArg (fun z => polyMod z P) hbez
      rw [hg_eq1, polyMod_eq_of_lt hP_ne h1_bl, polyMod_xor hP_ne] at hmod_bez
      have hmod_vP : polyMod (clMul (polyExtGcd (vecToNat n x) P).2.2 P) P = 0 := by
        have heq : clMul (polyExtGcd (vecToNat n x) P).2.2 P ^^^ 0 =
            clMul (polyExtGcd (vecToNat n x) P).2.2 P := Nat.xor_zero _
        exact (polyDivMod_unique hP_ne heq (by rw [bitLen_zero]; exact bitLen_pos_of_ne_zero hP_ne)).2.symm
      rw [hmod_vP, Nat.xor_zero] at hmod_bez
      rw [hmod_bez]
    tr_xor := fun x y => by
      change xorMask (natToVec n tmask) (fun i => x i ^^ y i) =
        (xorMask (natToVec n tmask) x ^^ xorMask (natToVec n tmask) y)
      exact xorMask_xor_input (natToVec n tmask) x y
    tr_sq := fun x => by
      have h1 := htr_sq (vecToNat n x) (vecToNat_lt n x)
      rwa [natToVec_vecToNat] at h1
    tr_surj := by
      rcases htr_surj with ⟨a, _, ha⟩
      exact ⟨natToVec n a, ha⟩ }

/-! ### Part 5: Linear-Extension Helper (Checking `2ⁿ` Elements via `n` Basis Vectors) -/

/-- Any `𝔽₂`-linear equation `L1 x = L2 x` holds for ALL `x : Fin n → Bool` once it holds on
    the `n` standard basis vectors `unitVec i`. -/
theorem eq_of_linear_on_basis {n : Nat} {α : Type} (add : α → α → α) (zero : α)
    (L1 L2 : (Fin n → Bool) → α)
    (h1z : L1 (zeroVec n) = zero) (h2z : L2 (zeroVec n) = zero)
    (h1x : ∀ x y, L1 (xorVec x y) = add (L1 x) (L1 y))
    (h2x : ∀ x y, L2 (xorVec x y) = add (L2 x) (L2 y))
    (hbasis : ∀ i : Fin n, L1 (unitVec i) = L2 (unitVec i)) :
    ∀ x : Fin n → Bool, L1 x = L2 x := by
  intro x
  have hgen : ∀ l : List (Fin n),
      L1 (fun i => if i ∈ l then x i else false) = L2 (fun i => if i ∈ l then x i else false) := by
    intro l; induction l with
    | nil =>
      have : (fun _ : Fin n => false) = zeroVec n := rfl
      simp only [List.not_mem_nil, ↓reduceIte]
      rw [this, h1z, h2z]
    | cons j rest ih =>
      by_cases hj : j ∈ rest
      · have heq : (fun i : Fin n => if i ∈ j :: rest then x i else false) =
            (fun i : Fin n => if i ∈ rest then x i else false) := funext (fun i => by
          by_cases hij : i = j
          · subst hij; simp [hj]
          · simp [hij])
        rw [heq]; exact ih
      · cases hxj : x j
        · have heq : (fun i : Fin n => if i ∈ j :: rest then x i else false) =
              (fun i : Fin n => if i ∈ rest then x i else false) := funext (fun i => by
            by_cases hij : i = j
            · subst hij; simp [hxj, hj]
            · simp [hij])
          rw [heq]; exact ih
        · have heq : (fun i : Fin n => if i ∈ j :: rest then x i else false) =
              xorVec (unitVec j) (fun i : Fin n => if i ∈ rest then x i else false) := funext (fun i => by
            by_cases hij : i = j
            · subst hij; unfold xorVec unitVec; simp [hxj, hj]
            · unfold xorVec unitVec; simp [hij, beq_false_of_ne hij])
          rw [heq, h1x, h2x, hbasis j, ih]
  have hfin : (fun i : Fin n => if i ∈ List.finRange n then x i else false) = x :=
    funext (fun i => by simp [List.mem_finRange])
  rw [← hfin]; exact hgen (List.finRange n)

/-! ### Part 6: Structural-Recursion Kernel Evaluators & Concrete Verified `gf2_18` (`0x40027`, `0x22000`) -/

/-- Structural-recursion `bitLen` evaluator for fast kernel reduction via `decide`. -/
def bitLenFast : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, a => if a = 0 then 0 else 1 + bitLenFast fuel (a / 2)

theorem bitLenFast_eq : ∀ fuel a : Nat, a < 2 ^ fuel → bitLenFast fuel a = bitLen a := by
  intro fuel; induction fuel with
  | zero =>
    intro a ha
    have h0 : a = 0 := by simp at ha; omega
    subst h0; simp [bitLenFast, bitLen_zero]
  | succ fuel ih =>
    intro a ha
    unfold bitLenFast
    by_cases h0 : a = 0
    · subst h0; simp [bitLen_zero]
    · simp only [h0, ↓reduceIte]
      rw [bitLen_pos_eq h0, ih (a / 2) (by rw [Nat.pow_succ] at ha; omega)]

/-- Structural-recursion `clMul` evaluator for fast kernel reduction via `decide`. -/
def clMulFast : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if a = 0 then 0
    else (if a % 2 = 1 then b else 0) ^^^ clMulFast fuel (a / 2) (b * 2)

theorem clMulFast_eq : ∀ fuel a b : Nat, a < 2 ^ fuel → clMulFast fuel a b = clMul a b := by
  intro fuel; induction fuel with
  | zero =>
    intro a b ha
    have h0 : a = 0 := by simp at ha; omega
    subst h0; simp [clMulFast, clMul_zero_left]
  | succ fuel ih =>
    intro a b ha
    unfold clMulFast
    by_cases h0 : a = 0
    · subst h0; simp [clMul_zero_left]
    · simp only [h0, ↓reduceIte]
      rw [clMul_pos_unfold h0, ih (a / 2) (b * 2) (by rw [Nat.pow_succ] at ha; omega)]

/-- Structural-recursion `polyMod` evaluator (valid for `a, b < 2^40`, `bitLen a ≤ fuel`). -/
def polyModFast : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if b = 0 then a
    else
      let bla := bitLenFast 40 a
      let blb := bitLenFast 40 b
      if bla < blb then a
      else polyModFast fuel (a ^^^ (b * 2 ^ (bla - blb))) b

theorem polyModFast_eq : ∀ fuel a b : Nat,
    b ≠ 0 → a < 2 ^ 40 → b < 2 ^ 40 → bitLen a ≤ fuel →
    polyModFast fuel a b = polyMod a b := by
  intro fuel; induction fuel with
  | zero =>
    intro a b hb _ _ hle
    have ha0 : a = 0 := (bitLen_eq_zero_iff a).mp (by omega)
    subst ha0; simp [polyModFast, polyMod_zero hb]
  | succ fuel ih =>
    intro a b hb ha40 hb40 hle
    unfold polyModFast
    simp only [hb, ↓reduceIte, bitLenFast_eq 40 a ha40, bitLenFast_eq 40 b hb40]
    by_cases hlt : bitLen a < bitLen b
    · simp only [hlt, ↓reduceIte]; exact (polyMod_eq_of_lt hb hlt).symm
    · simp only [hlt, ↓reduceIte]
      have ha_ne : a ≠ 0 := fun h => by
        rw [h, bitLen_zero] at hlt
        have := bitLen_pos_of_ne_zero hb
        omega
      let shift := bitLen a - bitLen b
      let a' := a ^^^ (b * 2 ^ shift)
      have ha'_lt : bitLen a' < bitLen a :=
        bitLen_xor_cancel_top ha_ne (by rw [bitLen_mul_pow2 hb]; omega)
      have ha'_40 : a' < 2 ^ 40 :=
        (bitLen_le_iff a' 40).mp (by have := (bitLen_le_iff a 40).mpr ha40; omega)
      rw [ih a' b hb ha'_40 hb40 (by omega)]
      have hmod_same : polyMod a' b = polyMod a b := by
        dsimp [a']
        rw [polyMod_xor hb]
        have hzero : polyMod (b * 2 ^ shift) b = 0 := by
          have heq : clMul (2 ^ shift) b ^^^ 0 = b * 2 ^ shift := by
            rw [Nat.xor_zero, clMul_pow2_left]
          exact (polyDivMod_unique hb heq (by rw [bitLen_zero]; exact bitLen_pos_of_ne_zero hb)).2.symm
        rw [hzero, Nat.xor_zero]
      exact hmod_same

def mod18 : Nat := 0x40027
def tmask18 : Nat := 0x22000

def gfMul18Fast (a b : Nat) : Nat := polyModFast 36 (clMulFast 18 a b) mod18

def frobPow18Fast : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => let y := frobPow18Fast k a; gfMul18Fast y y

def frobTrace18Fast : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, a => frobTrace18Fast k a ^^^ frobPow18Fast k a

theorem bitLen_mod18 : bitLen mod18 = 19 := by
  have h1 : bitLenFast 20 mod18 = 19 := by decide
  rw [bitLenFast_eq 20 mod18 (by decide)] at h1
  exact h1

/-- Kernel-checked irreducibility of `X¹⁸ + X⁵ + X² + X + 1` (`0x40027`) over `𝔽₂`:
    zero divisors of degree `1..9` (`d ∈ [2, 1023]`), checked over a `32 × 32` grid. -/
theorem mod18_no_half_divisor :
    ∀ d : Nat, 1 < bitLen d → bitLen d ≤ 18 / 2 + 1 → polyMod mod18 d ≠ 0 := by
  have hdec : ∀ hi : Fin 32, ∀ lo : Fin 32,
      hi.val * 32 + lo.val < 2 ∨ polyModFast 19 mod18 (hi.val * 32 + lo.val) ≠ 0 := by decide
  intro d hd1 hdle
  have hlt : d < 1024 := (bitLen_le_iff d 10).mp (by omega)
  have hge2 : 2 ≤ d := Classical.byContradiction (fun h => by
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with rfl | rfl
    · rw [bitLen_zero] at hd1; omega
    · rw [bitLen_pos_eq (a := 1) (by omega), bitLen_zero] at hd1; omega)
  have h := hdec ⟨d / 32, by omega⟩ ⟨d % 32, by omega⟩
  have hre : (⟨d / 32, by omega⟩ : Fin 32).val * 32 + (⟨d % 32, by omega⟩ : Fin 32).val = d := by
    dsimp; omega
  rw [hre] at h
  rcases h with hlt2 | hne
  · omega
  · rw [polyModFast_eq 19 mod18 d (by omega) (by decide) (by omega) (by rw [bitLen_mod18]; omega)] at hne
    exact hne

theorem gfMul18Fast_eq {a b : Nat} (ha : a < 2 ^ 18) (hb : b < 2 ^ 18) :
    gfMul18Fast a b = polyMod (clMul a b) mod18 := by
  unfold gfMul18Fast
  rw [clMulFast_eq 18 a b ha]
  have hprod_bl : bitLen (clMul a b) ≤ 36 := by
    by_cases ha0 : a = 0
    · subst ha0; rw [clMul_zero_left, bitLen_zero]; omega
    · by_cases hb0 : b = 0
      · subst hb0; rw [clMul_zero_right, bitLen_zero]; omega
      · rw [bitLen_clMul a b ha0 hb0]
        have := (bitLen_le_iff a 18).mpr ha
        have := (bitLen_le_iff b 18).mpr hb
        omega
  have hprod_40 : clMul a b < 2 ^ 40 := (bitLen_le_iff _ 40).mp (by omega)
  exact polyModFast_eq 36 (clMul a b) mod18 (by decide) hprod_40 (by decide) hprod_bl

theorem tr18_sq_basis :
    ∀ i : Fin 18,
      xorMask (natToVec 18 tmask18) (natToVec 18 (polyMod (clMul (2 ^ i.val) (2 ^ i.val)) mod18)) =
      xorMask (natToVec 18 tmask18) (natToVec 18 (2 ^ i.val)) := by
  have hdec : ∀ i : Fin 18,
      xorMask (natToVec 18 tmask18) (natToVec 18 (gfMul18Fast (2 ^ i.val) (2 ^ i.val))) =
      xorMask (natToVec 18 tmask18) (natToVec 18 (2 ^ i.val)) := by decide
  intro i
  have hlt : 2 ^ i.val < 2 ^ 18 := Nat.pow_lt_pow_right (by omega) i.isLt
  have h := hdec i
  rwa [gfMul18Fast_eq hlt hlt] at h

theorem vecToNat_unitVec {n : Nat} (i : Fin n) : vecToNat n (unitVec i) = 2 ^ i.val := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_vecToNat, Nat.testBit_two_pow]
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte, unitVec]
    by_cases hij : i.val = j
    · have h1 : (⟨j, hj⟩ : Fin n) = i := Fin.ext hij.symm
      rw [h1, beq_self_eq_true, hij]; simp
    · have h1 : (⟨j, hj⟩ : Fin n) ≠ i := fun h => hij (congrArg Fin.val h).symm
      rw [beq_false_of_ne h1]; simp [hij]
  · simp only [hj, ↓reduceDIte]
    have hij : i.val ≠ j := by have := i.isLt; omega
    simp [hij]

theorem xorMask_zero_input {n : Nat} (mask : Fin n → Bool) :
    xorMask mask (zeroVec n) = false := by
  unfold xorMask zeroVec
  simp [listXor_false]

theorem tr18_sq_all : ∀ a : Nat, a < 2 ^ 18 →
    xorMask (natToVec 18 tmask18) (natToVec 18 (polyMod (clMul a a) mod18)) =
    xorMask (natToVec 18 tmask18) (natToVec 18 a) := by
  have hP_ne : mod18 ≠ 0 := by decide
  have hlin : ∀ x : Fin 18 → Bool,
      xorMask (natToVec 18 tmask18) (natToVec 18 (polyMod (clMul (vecToNat 18 x) (vecToNat 18 x)) mod18)) =
      xorMask (natToVec 18 tmask18) x := by
    apply eq_of_linear_on_basis Bool.xor false
    · rw [vecToNat_zero, clMul_zero_left, polyMod_zero hP_ne, natToVec_zero, xorMask_zero_input]
    · exact xorMask_zero_input _
    · intro x y
      rw [vecToNat_xor, clMul_xor_right, clMul_xor_left', clMul_xor_left',
          clMul_comm (vecToNat 18 y) (vecToNat 18 x)]
      have hsq : (clMul (vecToNat 18 x) (vecToNat 18 x) ^^^ clMul (vecToNat 18 x) (vecToNat 18 y)) ^^^
          (clMul (vecToNat 18 x) (vecToNat 18 y) ^^^ clMul (vecToNat 18 y) (vecToNat 18 y)) =
          clMul (vecToNat 18 x) (vecToNat 18 x) ^^^ clMul (vecToNat 18 y) (vecToNat 18 y) := by
        apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]
        cases (clMul (vecToNat 18 x) (vecToNat 18 x)).testBit j <;>
          cases (clMul (vecToNat 18 x) (vecToNat 18 y)).testBit j <;>
          cases (clMul (vecToNat 18 y) (vecToNat 18 y)).testBit j <;> rfl
      rw [hsq, polyMod_xor hP_ne, natToVec_xor]
      exact xorMask_xor_input _ _ _
    · intro x y; exact xorMask_xor_input _ _ _
    · intro i
      rw [vecToNat_unitVec i]
      have hb := tr18_sq_basis i
      have hu : natToVec 18 (2 ^ i.val) = unitVec i := by
        rw [← vecToNat_unitVec i, natToVec_vecToNat]
      rwa [hu] at hb
  intro a ha
  have h := hlin (natToVec 18 a)
  rwa [vecToNat_natToVec ha] at h

end GF2Poly

open GF2Poly

/-- **Concrete Verified Field `GF(2¹⁸)`** matching the v16/v17 benchmark (`0x40027`, trace `0x22000`). -/
def gf2_18 : GF2Field 18 :=
  gf2FieldOfIrred (by omega) mod18 tmask18 bitLen_mod18 mod18_no_half_divisor tr18_sq_all
    ⟨0x2000, by omega, by decide⟩

theorem frobPow18Fast_eq : ∀ k a : Nat, a < 2 ^ 18 →
    frobPow18Fast k a = vecToNat 18 (gf2_18.frobPow k (natToVec 18 a)) := by
  intro k; induction k with
  | zero => intro a ha; exact (vecToNat_natToVec ha).symm
  | succ k ih =>
    intro a ha
    dsimp [frobPow18Fast, GF2Field.frobPow]
    have hprev := ih a ha
    have hlt : frobPow18Fast k a < 2 ^ 18 := hprev ▸ vecToNat_lt 18 _
    rw [gfMul18Fast_eq hlt hlt, hprev]
    have hmod_lt : polyMod (clMul (vecToNat 18 (gf2_18.frobPow k (natToVec 18 a)))
        (vecToNat 18 (gf2_18.frobPow k (natToVec 18 a)))) mod18 < 2 ^ 18 := by
      have h := bitLen_polyMod_lt (a := clMul (vecToNat 18 (gf2_18.frobPow k (natToVec 18 a)))
        (vecToNat 18 (gf2_18.frobPow k (natToVec 18 a)))) (by decide : mod18 ≠ 0)
      rw [bitLen_mod18] at h
      exact (bitLen_le_iff _ 18).mp (by omega)
    exact (vecToNat_natToVec hmod_lt).symm

theorem frobTrace18Fast_eq : ∀ k a : Nat, a < 2 ^ 18 →
    frobTrace18Fast k a = vecToNat 18 (gf2_18.frobTrace k (natToVec 18 a)) := by
  intro k; induction k with
  | zero => intro a _; exact (vecToNat_zero 18).symm
  | succ k ih =>
    intro a ha
    dsimp [frobTrace18Fast, GF2Field.frobTrace]
    rw [ih a ha, frobPow18Fast_eq k a ha, ← vecToNat_xor]

/-- The `tmask18 = 0x22000` trace equals the exact Frobenius trace sum `⊕_{i=0}^{17} x^(2^i)`
    on ALL `2¹⁸ = 262,144` elements of `gf2_18`. -/
theorem gf2_18_frobTrace :
    ∀ x : Fin 18 → Bool,
      gf2_18.frobTrace 18 x = if gf2_18.tr x then gf2_18.one else zeroVec 18 := by
  have hbasis : ∀ i : Fin 18,
      gf2_18.frobTrace 18 (unitVec i) = if gf2_18.tr (unitVec i) then gf2_18.one else zeroVec 18 := by
    have hdec : ∀ i : Fin 18,
        frobTrace18Fast 18 (2 ^ i.val) =
        if xorMask (natToVec 18 tmask18) (natToVec 18 (2 ^ i.val)) then 1 else 0 := by decide
    intro i
    have hlt : 2 ^ i.val < 2 ^ 18 := Nat.pow_lt_pow_right (by omega) i.isLt
    have hu : natToVec 18 (2 ^ i.val) = unitVec i := by
      rw [← vecToNat_unitVec i, natToVec_vecToNat]
    have hi := hdec i
    rw [frobTrace18Fast_eq 18 (2 ^ i.val) hlt, hu] at hi
    have h1 := congrArg (natToVec 18) hi
    rw [natToVec_vecToNat] at h1
    rw [h1]
    change natToVec 18 (if gf2_18.tr (unitVec i) then 1 else 0) = _
    cases gf2_18.tr (unitVec i)
    · exact natToVec_zero 18
    · rfl
  apply eq_of_linear_on_basis xorVec (zeroVec 18)
  · have hz : ∀ k, gf2_18.frobTrace k (zeroVec 18) = zeroVec 18 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => dsimp [GF2Field.frobTrace]; rw [ih, gf2_18.frobPow_zero, xorVec_self]
    exact hz 18
  · rw [gf2_18.tr_zero]; rfl
  · exact gf2_18.frobTrace_xor 18
  · intro x y
    rw [gf2_18.tr_xor]
    cases gf2_18.tr x <;> cases gf2_18.tr y <;> simp [xorVec_zero, zero_xorVec, xorVec_self]
  · exact hbasis

/-- **Unconditional Balance of the v16/v17 18-Input Benchmark:**
    `invTrace gf2_18` has exact Hamming weight `131,072 = 2¹⁷`. -/
theorem invTrace_18_balanced :
    ((allAssignments 18).filter (invTrace gf2_18)).length = 131072 := by
  simpa using invTrace_balanced (by omega) gf2_18

/-- Explicit 9-element basis of the half-degree subfield `GF(2⁹) ⊂ GF(2¹⁸)`. -/
def subfield9Basis : Fin 9 → Nat
  | ⟨0, _⟩ => 0x1
  | ⟨1, _⟩ => 0x1dc
  | ⟨2, _⟩ => 0x418
  | ⟨3, _⟩ => 0xa7e
  | ⟨4, _⟩ => 0x12c6
  | ⟨5, _⟩ => 0x4096
  | ⟨6, _⟩ => 0x80fe
  | ⟨7, _⟩ => 0x102dc
  | ⟨8, _⟩ => 0x22090

/-- Pivot bit indices `[0, 8, 10, 11, 12, 14, 15, 16, 17]` certifying upper-triangular
    linear independence of `subfield9Basis`. -/
def subfield9Pivot : Fin 9 → Fin 18
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨8, by omega⟩
  | ⟨2, _⟩ => ⟨10, by omega⟩
  | ⟨3, _⟩ => ⟨11, by omega⟩
  | ⟨4, _⟩ => ⟨12, by omega⟩
  | ⟨5, _⟩ => ⟨14, by omega⟩
  | ⟨6, _⟩ => ⟨15, by omega⟩
  | ⟨7, _⟩ => ⟨16, by omega⟩
  | ⟨8, _⟩ => ⟨17, by omega⟩

theorem subfield9_pivot_upper :
    (∀ k : Fin 9, (subfield9Basis k).testBit (subfield9Pivot k).val = true) ∧
    (∀ j k : Fin 9, j.val < k.val → (subfield9Basis j).testBit (subfield9Pivot k).val = false) := by
  decide

theorem subfield9_basis_lt : ∀ k : Fin 9, subfield9Basis k < 2 ^ 18 := by decide

theorem subfield9_frob_fixed :
    ∀ k : Fin 9, vecToNat 18 (gf2_18.frobPow 9 (natToVec 18 (subfield9Basis k))) = subfield9Basis k := by
  have hdec : ∀ k : Fin 9, frobPow18Fast 9 (subfield9Basis k) = subfield9Basis k := by decide
  intro k
  have hk := hdec k
  rwa [frobPow18Fast_eq 9 (subfield9Basis k) (subfield9_basis_lt k)] at hk

/-- Explicit linear embedding `GF(2)⁹ ↪ GF(2¹⁸)` whose image is the subfield `GF(2⁹)`. -/
def subfield9Eval (y : Fin 9 → Bool) : Fin 18 → Bool :=
  fun r => (List.finRange 9).foldl (fun acc k => acc ^^ (y k && (subfield9Basis k).testBit r.val)) false

theorem subfield9Eval_xor (y1 y2 : Fin 9 → Bool) :
    subfield9Eval (xorVec y1 y2) = xorVec (subfield9Eval y1) (subfield9Eval y2) := by
  funext r
  unfold subfield9Eval xorVec
  change listXor (List.finRange 9) (fun k => (y1 k ^^ y2 k) && (subfield9Basis k).testBit r.val) =
    (listXor (List.finRange 9) (fun k => y1 k && (subfield9Basis k).testBit r.val) ^^
     listXor (List.finRange 9) (fun k => y2 k && (subfield9Basis k).testBit r.val))
  rw [← listXor_xor]
  congr 1; funext k
  cases y1 k <;> cases y2 k <;> cases (subfield9Basis k).testBit r.val <;> rfl

theorem subfield9Eval_zero : subfield9Eval (zeroVec 9) = zeroVec 18 := by
  funext r
  unfold subfield9Eval zeroVec
  change listXor (List.finRange 9) (fun k => false && (subfield9Basis k).testBit r.val) = false
  exact listXor_false _

theorem subfield9Eval_unit (k : Fin 9) :
    subfield9Eval (unitVec k) = natToVec 18 (subfield9Basis k) := by
  funext r; unfold subfield9Eval natToVec
  have hlist : ∀ l : List (Fin 9), l.Nodup →
      listXor l (fun j => unitVec k j && (subfield9Basis j).testBit r.val) =
      if k ∈ l then (subfield9Basis k).testBit r.val else false := by
    intro l hnd; induction l with
    | nil => simp [listXor_nil]
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      rw [listXor_cons, ih hnd.2]
      by_cases hka : k = a
      · subst hka
        simp only [unitVec, beq_self_eq_true, Bool.true_and, hnd.1, ↓reduceIte,
          List.mem_cons, true_or, bool_xor_false]
      · have hne : a ≠ k := fun h => hka h.symm
        simp only [unitVec, beq_false_of_ne hne, Bool.false_and, bool_false_xor,
          List.mem_cons, hka, false_or]
  change listXor (List.finRange 9) (fun j => unitVec k j && (subfield9Basis j).testBit r.val) = _
  rw [hlist (List.finRange 9) (List.nodup_finRange 9)]
  simp [List.mem_finRange]

theorem subfield9Eval_inj (y1 y2 : Fin 9 → Bool) (heq : subfield9Eval y1 = subfield9Eval y2) :
    y1 = y2 := by
  have hzero : subfield9Eval (xorVec y1 y2) = zeroVec 18 := by
    rw [subfield9Eval_xor, heq, xorVec_self]
  -- Show `(xorVec y1 y2) k = false` by descending induction from `k = 8` down to `0`!
  have hfalse : ∀ d : Nat, ∀ k : Fin 9, 8 - k.val ≤ d → xorVec y1 y2 k = false := by
    intro d; induction d with
    | zero =>
      intro k hk
      let k8 : Fin 9 := ⟨8, Nat.lt_succ_self 8⟩
      have hk8 : k = k8 := Fin.ext (by have := k.isLt; dsimp [k8]; omega)
      rw [hk8]
      have hr := congrFun hzero (subfield9Pivot k8)
      unfold subfield9Eval zeroVec at hr
      have hterm : ∀ j : Fin 9, j ≠ k8 →
          (xorVec y1 y2 j && (subfield9Basis j).testBit (subfield9Pivot k8).val) = false := by
        intro j hj
        have hlt : j.val < k8.val := by
          have := j.isLt; have hne : j.val ≠ 8 := fun h => hj (Fin.ext h); dsimp [k8]; omega
        rw [subfield9_pivot_upper.2 j k8 hlt, Bool.and_false]
      have hsum : listXor (List.finRange 9)
          (fun j => xorVec y1 y2 j && (subfield9Basis j).testBit (subfield9Pivot k8).val) =
          xorVec y1 y2 k8 := by
        have hgen : ∀ l : List (Fin 9), l.Nodup →
            listXor l (fun j => xorVec y1 y2 j && (subfield9Basis j).testBit (subfield9Pivot k8).val) =
            if k8 ∈ l then xorVec y1 y2 k8 else false := by
          intro l hnd; induction l with
          | nil => simp [listXor_nil]
          | cons a tl ih =>
            rw [List.nodup_cons] at hnd
            rw [listXor_cons, ih hnd.2]
            by_cases ha : a = k8
            · subst ha
              rw [subfield9_pivot_upper.1 k8, Bool.and_true]
              simp [hnd.1]
            · rw [hterm a ha, bool_false_xor]
              have : k8 ≠ a := fun h => ha h.symm
              simp [this]
        rw [hgen (List.finRange 9) (List.nodup_finRange 9)]
        simp [List.mem_finRange]
      change listXor (List.finRange 9) _ = false at hr
      rw [hsum] at hr; exact hr
    | succ d ih =>
      intro k hk
      by_cases hprev : 8 - k.val ≤ d
      · exact ih k hprev
      · have hr := congrFun hzero (subfield9Pivot k)
        unfold subfield9Eval zeroVec at hr
        have hterm : ∀ j : Fin 9, j ≠ k →
            (xorVec y1 y2 j && (subfield9Basis j).testBit (subfield9Pivot k).val) = false := by
          intro j hj
          have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
          by_cases hlt : j.val < k.val
          · rw [subfield9_pivot_upper.2 j k hlt, Bool.and_false]
          · have hgt : 8 - j.val ≤ d := by omega
            rw [ih j hgt, Bool.false_and]
        have hsum : listXor (List.finRange 9)
            (fun j => xorVec y1 y2 j && (subfield9Basis j).testBit (subfield9Pivot k).val) =
            xorVec y1 y2 k := by
          have hgen : ∀ l : List (Fin 9), l.Nodup →
              listXor l (fun j => xorVec y1 y2 j && (subfield9Basis j).testBit (subfield9Pivot k).val) =
              if k ∈ l then xorVec y1 y2 k else false := by
            intro l hnd; induction l with
            | nil => simp [listXor_nil]
            | cons a tl ih2 =>
              rw [List.nodup_cons] at hnd
              rw [listXor_cons, ih2 hnd.2]
              by_cases ha : a = k
              · rw [ha, subfield9_pivot_upper.1 k, Bool.and_true]
                simp [ha ▸ hnd.1]
              · rw [hterm a ha, bool_false_xor]
                have : k ≠ a := fun h => ha h.symm
                simp [this]
          rw [hgen (List.finRange 9) (List.nodup_finRange 9)]
          simp [List.mem_finRange]
        change listXor (List.finRange 9) _ = false at hr
        rw [hsum] at hr; exact hr
  exact (xorVec_eq_zero_iff y1 y2).mp (funext (fun k => hfalse 8 k (by omega)))

def subfield9Emb : AffineEmb 9 18 where
  eval := subfield9Eval
  affine := fun y1 y2 y3 r => by
    have h1 := subfield9Eval_xor (xorVec y1 y2) y3
    have h2 := subfield9Eval_xor y1 y2
    rw [h2] at h1
    exact congrFun h1 r
  inj := subfield9Eval_inj

/-- **v17 §1 Concrete Sharpness Obstruction (Unconditional):**
    The explicit 18-input inverse-trace benchmark `invTrace gf2_18` vanishes identically on
    the half-degree subfield `GF(2⁹) ⊂ GF(2¹⁸)` and therefore unconditionally fails `R_9`. -/
theorem invTrace_18_fails_R9 : ¬ R_t 9 (invTrace gf2_18) := by
  have hfix : ∀ y : Fin 9 → Bool, gf2_18.frobPow 9 (subfield9Emb.eval y) = subfield9Emb.eval y := by
    apply eq_of_linear_on_basis xorVec (zeroVec 18)
    · change gf2_18.frobPow 9 (subfield9Eval (zeroVec 9)) = zeroVec 18
      rw [subfield9Eval_zero, gf2_18.frobPow_zero]
    · exact subfield9Eval_zero
    · intro y1 y2
      change gf2_18.frobPow 9 (subfield9Eval (xorVec y1 y2)) = _
      rw [subfield9Eval_xor, gf2_18.frobPow_xor]; rfl
    · exact subfield9Eval_xor
    · intro k
      change gf2_18.frobPow 9 (subfield9Eval (unitVec k)) = subfield9Eval (unitVec k)
      rw [subfield9Eval_unit k]
      have hk := subfield9_frob_fixed k
      have h1 := congrArg (natToVec 18) hk
      rwa [natToVec_vecToNat] at h1
  exact invTrace_fails_R_half (m := 9) (by omega) gf2_18 gf2_18_frobTrace subfield9Emb hfix

end McspLean
