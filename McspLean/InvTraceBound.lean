import McspLean.AffineGateElim
import McspLean.GF2Field
import McspLean.GF2_18

/-!
# v16/v17 Explicit Inverse-Trace `B₂` Lower Bound (`C(Tr(x⁻¹)) ≥ 2n + ⌊n/2⌋ - 7`)

Zero-dependency Lean 4 formalization of v17 §1 ("A sharper inverse-trace bound") and
v16 Theorem I-v8D:
1. Exact integer-square formulation `BombieriInvTraceBound` of Bombieri's projective
   character-sum bound on `2`-shift and `4`-shift rational sums of `invTrace F` over `GF(2^n)`
   (zero real numbers, zero global axioms — passed as an explicit hypothesis).
2. Exact 4-bit Klein-4 translation invariance and integer Walsh-indicator identities for
   `isParity` (`8 · 1_parity = 1 + 6 weight-2 terms + 1 weight-4 term`) and `isOddWeight`.
3. Pure-integer Bombieri-to-`R_t` arithmetic proof:
   `BombieriInvTraceBound F → n ≥ 10 → R_t (n / 2 - 5) (invTrace F)`.
4. Plugging directly into `theorem_I_v8A` yields:
   - **`theorem_v17_invTrace_lower_bound`**: `C_{B₂}(invTrace F) ≥ 2n + ⌊n/2⌋ - 7` (`n ≥ 10`).
   - **`theorem_v16_invTrace_lower_bound`**: `C_{B₂}(invTrace F) ≥ 2n + ⌊n/2⌋ - 8` (`n ≥ 12`).
   - **`invTrace_18_sizeGe_38`**: for the concrete kernel-verified benchmark `gf2_18`
     (`0x40027`, trace mask `0x22000`), `C_{B₂}(invTrace gf2_18) ≥ 38 > 36 = 2 · 18`,
     paired with the unconditional balance (`wt = 131,072`) and unconditional `¬ R_9` sharpness
     obstruction (`invTrace_18_sharpness_summary`).
-/

namespace McspLean

/-! ### Part 1: Shift-XOR Functions & Integer-Exact Bombieri Hypothesis -/

/-- Two-shift XOR `f(x ⊕ a0) ⊕ f(x ⊕ a1)`. -/
def shiftXor2 {n : Nat} (f : (Fin n → Bool) → Bool) (a0 a1 x : Fin n → Bool) : Bool :=
  f (xorVec x a0) ^^ f (xorVec x a1)

/-- Four-shift XOR `f(x ⊕ a0) ⊕ f(x ⊕ a1) ⊕ f(x ⊕ a2) ⊕ f(x ⊕ a3)`. -/
def shiftXor4 {n : Nat} (f : (Fin n → Bool) → Bool) (a0 a1 a2 a3 x : Fin n → Bool) : Bool :=
  ((f (xorVec x a0) ^^ f (xorVec x a1)) ^^ f (xorVec x a2)) ^^ f (xorVec x a3)

/-- Real-free exact integer form of `|z| ≤ c · √N + d`:
    holds iff `z.natAbs ≤ d` or `(z.natAbs - d)² ≤ c² · N`. -/
def absLeSqrtPlus (z : Int) (c d N : Nat) : Prop :=
  (z.natAbs - d) ^ 2 ≤ c ^ 2 * N

/-- **Bombieri Projective Character-Sum Bound for `invTrace F` (v17 §1 / CDGM Theorem 5):**
    Explicitly packaged as a `Prop` hypothesis (no global `axiom`), stating for `N = 2^n`:
    - `|S_2(0)| ≤ 2√N + 3`, `|S_2(ξ)| ≤ 4√N + 2` (`ξ ≠ 0`) for any 2 distinct shifts;
    - `|S_4(0)| ≤ 6√N + 5`, `|S_4(ξ)| ≤ 8√N + 4` (`ξ ≠ 0`) for any 4 pairwise distinct shifts. -/
structure BombieriInvTraceBound {n : Nat} (F : GF2Field n) : Prop where
  bound2_zero : ∀ a0 a1 : Fin n → Bool, a0 ≠ a1 →
    absLeSqrtPlus (walshSum F (shiftXor2 (invTrace F) a0 a1) (zeroVec n)) 2 3 (2 ^ n)
  bound2_nz   : ∀ a0 a1 ξ : Fin n → Bool, a0 ≠ a1 → ξ ≠ zeroVec n →
    absLeSqrtPlus (walshSum F (shiftXor2 (invTrace F) a0 a1) ξ) 4 2 (2 ^ n)
  bound4_zero : ∀ a0 a1 a2 a3 : Fin n → Bool,
    a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
    absLeSqrtPlus (walshSum F (shiftXor4 (invTrace F) a0 a1 a2 a3) (zeroVec n)) 6 5 (2 ^ n)
  bound4_nz   : ∀ a0 a1 a2 a3 ξ : Fin n → Bool,
    a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 → ξ ≠ zeroVec n →
    absLeSqrtPlus (walshSum F (shiftXor4 (invTrace F) a0 a1 a2 a3) ξ) 8 4 (2 ^ n)

/-! ### Part 2: Pure-Integer Square-Root Arithmetic & v17 Strict Inequality -/

private theorem nat_le_of_sq_le {a b : Nat} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  exact Classical.byContradiction (fun hgt => by
    have h1 : b < a := by omega
    have h2 : b * b < a * a := Nat.mul_lt_mul'' h1 h1
    simp only [Nat.pow_two] at h
    omega)

private theorem nat_lt_of_sq_lt {a b : Nat} (h : a ^ 2 < b ^ 2) : a < b := by
  exact Classical.byContradiction (fun hge => by
    have h1 : b ≤ a := by omega
    have h2 : b * b ≤ a * a := Nat.mul_le_mul h1 h1
    simp only [Nat.pow_two] at h
    omega)

private theorem nat_add_sq_le_mul {x y u v N : Nat}
    (hx : x ^ 2 ≤ u ^ 2 * N) (hy : y ^ 2 ≤ v ^ 2 * N) :
    (x + y) ^ 2 ≤ (u + v) ^ 2 * N := by
  have hxy_sq : (x * y) ^ 2 ≤ (u * v * N) ^ 2 := by
    have hmul := Nat.mul_le_mul hx hy
    have hlhs : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by
      simp only [Nat.pow_two]
      rw [Nat.mul_assoc, ← Nat.mul_assoc y x y, Nat.mul_comm y x, Nat.mul_assoc x y y, ← Nat.mul_assoc]
    have hrhs : (u * v * N) ^ 2 = (u ^ 2 * N) * (v ^ 2 * N) := by
      simp only [Nat.pow_two]
      -- Normalize both sides by commutativity/associativity
      have h1 : u * v * N * (u * v * N) = u * u * N * (v * v * N) := by
        rw [Nat.mul_assoc u v N]
        have hstep1 : u * (v * N) * (u * (v * N)) = u * u * (v * N * (v * N)) := by
          rw [Nat.mul_assoc u (v * N), ← Nat.mul_assoc (v * N) u, Nat.mul_comm (v * N) u,
              Nat.mul_assoc u (v * N), ← Nat.mul_assoc]
        rw [hstep1]
        have hstep2 : v * N * (v * N) = N * (v * v * N) := by
          rw [Nat.mul_assoc v N (v * N), ← Nat.mul_assoc N v N, Nat.mul_comm N v,
              Nat.mul_assoc v N N, ← Nat.mul_assoc v v (N * N), Nat.mul_comm (v * v) (N * N),
              Nat.mul_assoc N N (v * v), Nat.mul_comm N (v * v)]
        rw [hstep2, ← Nat.mul_assoc]
      exact h1
    rw [hlhs, hrhs]; exact hmul
  have hxy : x * y ≤ u * v * N := nat_le_of_sq_le hxy_sq
  have hexp_l : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm y x]; omega
  have hexp_r : (u + v) ^ 2 * N = u ^ 2 * N + 2 * (u * v * N) + v ^ 2 * N := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm v u, Nat.mul_assoc]; omega
  omega

private theorem nat_sum_sqrt_bound {a b c1 d1 c2 d2 N : Nat}
    (h1 : (a - d1) ^ 2 ≤ c1 ^ 2 * N) (h2 : (b - d2) ^ 2 ≤ c2 ^ 2 * N) :
    (a + b - (d1 + d2)) ^ 2 ≤ (c1 + c2) ^ 2 * N := by
  have hsub : a + b - (d1 + d2) ≤ (a - d1) + (b - d2) := by omega
  have hsq : (a + b - (d1 + d2)) ^ 2 ≤ ((a - d1) + (b - d2)) ^ 2 := by
    simp only [Nat.pow_two]; exact Nat.mul_le_mul hsub hsub
  exact Nat.le_trans hsq (nat_add_sq_le_mul h1 h2)

private theorem nat_list_sqrt_bound {α : Type} (l : List α) (val : α → Nat) (c d N : Nat)
    (h : ∀ x ∈ l, (val x - d) ^ 2 ≤ c ^ 2 * N) :
    (l.foldl (fun acc x => acc + val x) 0 - l.length * d) ^ 2 ≤ (l.length * c) ^ 2 * N := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, Nat.zero_add, Circuit.foldl_add_shift xs val, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hstep := nat_sum_sqrt_bound h1 h2
    have hd : d + xs.length * d = (xs.length + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hc : c + xs.length * c = (xs.length + 1) * c := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rwa [hd, hc] at hstep

/-- **Exact v17 Numerical Core:**
    If `1 ≤ K`, `1024 * K² ≤ N` (i.e., `K ≤ √N / 32`), and
    `(total - (16*K + 7))² ≤ (32*K - 14)² · N`, then strictly `total < N`. -/
theorem v17_bombieri_strict_lt {K N total : Nat} (hK : 1 ≤ K) (hKN : 1024 * K ^ 2 ≤ N)
    (hbound : (total - (16 * K + 7)) ^ 2 ≤ (32 * K - 14) ^ 2 * N) :
    total < N := by
  have hK_le_K2 : K ≤ K ^ 2 := by
    simp only [Nat.pow_two]
    have := Nat.mul_le_mul_left K hK
    simpa using this
  have hconst_lt : 16 * K + 7 < N := by omega
  -- Prove `(32 * K - 14)^2 * N < (N - (16 * K + 7))^2` in `Int` via exact algebraic identity:
  -- `(N - (16K+7))^2 - (32K-14)^2 * N = N * (N - (32K-14)^2 - 32K - 14) + (16K+7)^2 > 0`
  have hstrict_sq : (32 * K - 14) ^ 2 * N < (N - (16 * K + 7)) ^ 2 := by
    have hmargin : (32 * K - 14) ^ 2 + 32 * K + 14 < N := by
      have hsq : (32 * K - 14) ^ 2 + 896 * K = 1024 * K ^ 2 + 196 := by
        have h32 : 14 ≤ 32 * K := by omega
        -- Compute `((32*K - 14) + 14)^2 = (32*K)^2 = 1024*K^2`
        have hexp : ((32 * K - 14) + 14) ^ 2 =
            (32 * K - 14) ^ 2 + 28 * (32 * K - 14) + 196 := by
          simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega
        rw [Nat.sub_add_cancel h32] at hexp
        have h32sq : (32 * K) ^ 2 = 1024 * K ^ 2 := by
          simp only [Nat.pow_two]
          rw [Nat.mul_assoc 32 K, ← Nat.mul_assoc K 32 K, Nat.mul_comm K 32,
              Nat.mul_assoc 32 K K, ← Nat.mul_assoc 32 32]
        have h28 : 28 * (32 * K - 14) = 896 * K - 392 := by
          rw [Nat.mul_sub_left_distrib]; omega
        omega
      omega
    -- Now multiply `hmargin` by `N` and compare `(N - c)^2` with `(32K - 14)^2 * N`
    let c := 16 * K + 7
    have hc2 : 2 * c = 32 * K + 14 := by omega
    have hdiff : (N - c) ^ 2 + 2 * c * N = N ^ 2 + c ^ 2 := by
      have h1 : ((N - c) + c) ^ 2 = (N - c) ^ 2 + 2 * c * (N - c) + c ^ 2 := by
        simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm c (N - c), Nat.mul_assoc]
        omega
      rw [Nat.sub_add_cancel (Nat.le_of_lt hconst_lt)] at h1
      have h2 : 2 * c * (N - c) + 2 * c * c = 2 * c * N := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hconst_lt)]
      have h3 : 2 * c * c = 2 * c ^ 2 := by simp only [Nat.pow_two, Nat.mul_assoc]
      omega
    have hN_pos : 0 < N := by omega
    have hmul_lt : ((32 * K - 14) ^ 2 + 2 * c) * N < N * N := by
      rw [hc2]
      exact Nat.mul_lt_mul_of_pos_right hmargin hN_pos
    rw [Nat.add_mul, ← Nat.pow_two] at hmul_lt
    change (32 * K - 14) ^ 2 * N < (N - c) ^ 2
    omega
  have hlt_sub : total - (16 * K + 7) < N - (16 * K + 7) :=
    nat_lt_of_sq_lt (Nat.lt_of_le_of_lt hbound hstrict_sq)
  omega

/-! ### Part 3: Affine Dimension Bound, Klein-4 Invariance, & 4-Bit Walsh Identities -/

/-- Any injective affine embedding `φ : AffineEmb m n` satisfies `m ≤ n`. -/
theorem AffineEmb.le_dim {m n : Nat} (φ : AffineEmb m n) : m ≤ n := by
  have hlen_le : ∀ (l1 : List (Fin m → Bool)) (l2 : List (Fin n → Bool)),
      l1.Nodup → (∀ y ∈ l1, φ.eval y ∈ l2) → l1.length ≤ l2.length := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons y ys ih =>
      intro l2 hnd hcov
      rw [List.nodup_cons] at hnd
      have hy2 : φ.eval y ∈ l2 := hcov y List.mem_cons_self
      rcases list_split_mem (φ.eval y) l2 hy2 with ⟨lA, lB, rfl⟩
      have hcov' : ∀ z ∈ ys, φ.eval z ∈ lA ++ lB := by
        intro z hz
        have hz2 := hcov z (List.mem_cons_of_mem y hz)
        simp only [List.mem_append, List.mem_cons] at hz2 ⊢
        rcases hz2 with hA | heq | hB
        · exact Or.inl hA
        · exact absurd (φ.inj z y heq ▸ hz) hnd.1
        · exact Or.inr hB
      have hrec := ih (lA ++ lB) hnd.2 hcov'
      simp only [List.length_cons, List.length_append] at hrec ⊢
      omega
  have hpow : 2 ^ m ≤ 2 ^ n := by
    rw [← allAssignments_length m, ← allAssignments_length n]
    exact hlen_le (allAssignments m) (allAssignments n) (nodup_allAssignments m)
      (fun y _ => mem_allAssignments n (φ.eval y))
  exact Classical.byContradiction (fun hgt => by
    have hlt : n < m := by omega
    have h2 : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by omega) hlt
    omega)

theorem isParity_klein4 (a b c d : Bool) :
    isParity b a d c = isParity a b c d ∧
    isParity c d a b = isParity a b c d ∧
    isParity d c b a = isParity a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem isOddWeight_klein4 (a b c d : Bool) :
    isOddWeight b a d c = isOddWeight a b c d ∧
    isOddWeight c d a b = isOddWeight a b c d ∧
    isOddWeight d c b a = isOddWeight a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact integer Fourier expansion of `8 · 1_{isParity}`:
    1 constant + 6 weight-2 characters + 1 weight-4 character. -/
theorem eight_isParity_eq (a b c d : Bool) :
    (if isParity a b c d then (8 : Int) else 0) =
    1 + boolSign (a ^^ d) + boolSign (b ^^ c)
      - boolSign (a ^^ b) - boolSign (b ^^ d) - boolSign (a ^^ c) - boolSign (c ^^ d)
      + boolSign (((a ^^ b) ^^ c) ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Exact integer Fourier expansion of `2 · 1_{isOddWeight}`:
    1 constant - 1 weight-4 character. -/
theorem two_isOddWeight_eq (a b c d : Bool) :
    (if isOddWeight a b c d then (2 : Int) else 0) =
    1 - boolSign (((a ^^ b) ^^ c) ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Shifting an affine embedding `φ.eval` by `unitVec i` translates the output by `affineLinPart φ (unitVec i)`. -/
theorem affineEmb_eval_xor_unit {m n : Nat} (φ : AffineEmb m n) (y : Fin m → Bool) (i : Fin m) :
    φ.eval (xorVec y (unitVec i)) = xorVec (φ.eval y) (affineLinPart φ (unitVec i)) := by
  have h := affineLinPart_xor φ y (unitVec i)
  unfold affineLinPart at h ⊢
  have h1 := congrArg (fun z => xorVec z (φ.eval (zeroVec m))) h
  rw [xorVec_cancel_right] at h1
  rw [h1, xorVec_comm (xorVec (φ.eval y) (φ.eval (zeroVec m))), xorVec_assoc, xorVec_cancel_right, xorVec_comm]

theorem set2_as_klein4 {m n : Nat} (φ : AffineEmb m n) (y : Fin m → Bool)
    {i j : Fin m} (hij : i ≠ j) (f : (Fin n → Bool) → Bool) :
    let u := affineLinPart φ (unitVec i)
    let v := affineLinPart φ (unitVec j)
    let x := φ.eval y
    isParity (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
             (f (φ.eval (set2 y i j true false)))  (f (φ.eval (set2 y i j true true))) =
      isParity (f x) (f (xorVec x v)) (f (xorVec x u)) (f (xorVec (xorVec x u) v)) ∧
    isOddWeight (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
                (f (φ.eval (set2 y i j true false)))  (f (φ.eval (set2 y i j true true))) =
      isOddWeight (f x) (f (xorVec x v)) (f (xorVec x u)) (f (xorVec (xorVec x u) v)) := by
  intro u v x
  have hset : ∀ (bi bj : Bool),
      set2 y i j (y i ^^ bi) (y j ^^ bj) =
      xorVec (xorVec y (if bi then unitVec i else zeroVec m))
             (if bj then unitVec j else zeroVec m) := by
    intro bi bj; funext r; unfold xorVec unitVec zeroVec
    by_cases hri : r = i
    · subst hri; rw [set2_i y hij]
      cases bi <;> cases bj <;> simp [beq_false_of_ne hij]
    · by_cases hrj : r = j
      · subst hrj; rw [set2_j]
        cases bi <;> cases bj <;> simp [beq_false_of_ne hri]
      · rw [set2_other y hri hrj]
        cases bi <;> cases bj <;> simp [beq_false_of_ne hri, beq_false_of_ne hrj]
  have h00 : φ.eval (set2 y i j (y i) (y j)) = x := by
    have h := hset false false
    simp only [bool_xor_false, Bool.false_eq_true, ↓reduceIte, xorVec_zero] at h
    rw [h]
  have h01 : φ.eval (set2 y i j (y i) (!(y j))) = xorVec x v := by
    have h := hset false true
    simp only [bool_xor_false, Bool.xor_true, Bool.false_eq_true, ↓reduceIte, xorVec_zero] at h
    rw [h, affineEmb_eval_xor_unit]
  have h10 : φ.eval (set2 y i j (!(y i)) (y j)) = xorVec x u := by
    have h := hset true false
    simp only [bool_xor_false, Bool.xor_true, Bool.false_eq_true, ↓reduceIte, xorVec_zero] at h
    rw [h, affineEmb_eval_xor_unit]
  have h11 : φ.eval (set2 y i j (!(y i)) (!(y j))) = xorVec (xorVec x u) v := by
    have h := hset true true
    simp only [Bool.xor_true, ↓reduceIte] at h
    rw [h, affineEmb_eval_xor_unit, affineEmb_eval_xor_unit]
  cases hyi : y i <;> cases hyj : y j <;> simp only [hyi, hyj, Bool.not_false, Bool.not_true] at h00 h01 h10 h11
  · rw [h00, h01, h10, h11]; exact ⟨rfl, rfl⟩
  · rw [h00, h01, h10, h11]
    exact ⟨(isParity_klein4 _ _ _ _).1, (isOddWeight_klein4 _ _ _ _).1⟩
  · rw [h00, h01, h10, h11]
    exact ⟨(isParity_klein4 _ _ _ _).2.1, (isOddWeight_klein4 _ _ _ _).2.1⟩
  · rw [h00, h01, h10, h11]
    exact ⟨(isParity_klein4 _ _ _ _).2.2, (isOddWeight_klein4 _ _ _ _).2.2⟩

/-! ### Part 4: Main Theorems (`invTrace_R_t`, v17 `2n + ⌊n/2⌋ - 7`, & Concrete `n = 18` `≥ 38`) -/

/-- **v17 §1 Main Certificate Theorem (`invTrace_R_t`):**
    For every `n ≥ 10`, every finite field `F : GF2Field n` satisfying `BombieriInvTraceBound F`
    passes the full affine pair test `R_{⌊n/2⌋ - 5}(invTrace F)`. -/
theorem invTrace_R_t {n : Nat} (hn : 10 ≤ n) (F : GF2Field n) (hB : BombieriInvTraceBound F) :
    R_t (n / 2 - 5) (invTrace F) := by
  intro m hm φ i j hij
  have hm_le : m ≤ n := φ.le_dim
  let codim := n - m
  have hcodim_le : codim ≤ n / 2 - 5 := by omega
  let K := 2 ^ codim
  have hK_pos : 1 ≤ K := Nat.pow_pos (by omega)
  have hKN : 1024 * K ^ 2 ≤ 2 ^ n := by
    have hpow : 1024 * (2 ^ codim) ^ 2 = 2 ^ (10 + 2 * codim) := by
      have h10 : (1024 : Nat) = 2 ^ 10 := by decide
      rw [h10, Nat.pow_two, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    rw [hpow]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  -- The 4 distinct shift vectors `0, v, u, u ⊕ v`
  let f := invTrace F
  let u := affineLinPart φ (unitVec i)
  let v := affineLinPart φ (unitVec j)
  let uv := xorVec u v
  let z0 := zeroVec n
  have hui_ne0 : unitVec i ≠ zeroVec m := fun h => by
    have := congrFun h i; simp [unitVec, zeroVec] at this
  have huj_ne0 : unitVec j ≠ zeroVec m := fun h => by
    have := congrFun h j; simp [unitVec, zeroVec] at this
  have huij_ne : unitVec i ≠ unitVec j := fun h => by
    have := congrFun h i; simp [unitVec, beq_false_of_ne hij] at this
  have hu_ne0 : u ≠ z0 := fun h => hui_ne0 ((affineLinPart_eq_zero_iff φ _).mp h)
  have hv_ne0 : v ≠ z0 := fun h => huj_ne0 ((affineLinPart_eq_zero_iff φ _).mp h)
  have huv_ne : u ≠ v := fun h => by
    have : affineLinPart φ (xorVec (unitVec i) (unitVec j)) = z0 := by
      rw [affineLinPart_xor]
      change xorVec u v = z0
      rw [h, xorVec_self]
    exact huij_ne ((xorVec_eq_zero_iff _ _).mp ((affineLinPart_eq_zero_iff φ _).mp this))
  have huv_ne0 : uv ≠ z0 := fun h => huv_ne ((xorVec_eq_zero_iff u v).mp h)
  have hv_ne_uv : v ≠ uv := fun h => hu_ne0 (by
    have := congrArg (fun z => xorVec z v) h
    simpa [uv, xorVec_self, xorVec_cancel_right] using this.symm)
  have hu_ne_uv : u ≠ uv := fun h => hv_ne0 (by
    have := congrArg (fun z => xorVec u z) h
    simpa [uv, ← xorVec_assoc, xorVec_self, zero_xorVec] using this.symm)
  -- The 7 nonconstant shift-XOR functions appearing in `8 · 1_parity` and `2 · 1_oddWeight`
  let g1 := shiftXor2 f z0 uv
  let g2 := shiftXor2 f v u
  let g3 := shiftXor2 f z0 v
  let g4 := shiftXor2 f v uv
  let g5 := shiftXor2 f z0 u
  let g6 := shiftXor2 f u uv
  let g7 := shiftXor4 f z0 v u uv
  -- Express flat sums of `g1..g7` via `flat_sum_eq_annihilator_sum`
  let Wp := annihilator F φ
  let a0 := φ.eval (zeroVec m)
  let flatS (g : (Fin n → Bool) → Bool) : Int :=
    listIntSum (allAssignments m) (fun y => boolSign (g (φ.eval y)))
  let annS (g : (Fin n → Bool) → Bool) : Int :=
    listIntSum Wp (fun ξ => boolSign (F.tr (F.mul ξ a0)) * walshSum F g ξ)
  have hflat_eq : ∀ g, (K : Int) * flatS g = annS g := fun g =>
    flat_sum_eq_annihilator_sum hm_le F φ g
  -- Bound `∑_{ξ ∈ Wp} (|S(g1,ξ)| + ... + |S(g7,ξ)|) < 2^n` using `BombieriInvTraceBound`!
  let mag7 (ξ : Fin n → Bool) : Nat :=
    (walshSum F g1 ξ).natAbs + (walshSum F g2 ξ).natAbs + (walshSum F g3 ξ).natAbs +
    (walshSum F g4 ξ).natAbs + (walshSum F g5 ξ).natAbs + (walshSum F g6 ξ).natAbs +
    (walshSum F g7 ξ).natAbs
  have hmag7_zero : (mag7 z0 - 23) ^ 2 ≤ 18 ^ 2 * 2 ^ n := by
    have h1 := hB.bound2_zero z0 uv huv_ne0.symm
    have h2 := hB.bound2_zero v u huv_ne.symm
    have h3 := hB.bound2_zero z0 v hv_ne0.symm
    have h4 := hB.bound2_zero v uv hv_ne_uv
    have h5 := hB.bound2_zero z0 u hu_ne0.symm
    have h6 := hB.bound2_zero u uv hu_ne_uv
    have h7 := hB.bound4_zero z0 v u uv hv_ne0.symm hu_ne0.symm huv_ne0.symm huv_ne.symm hv_ne_uv hu_ne_uv
    have h12 := nat_sum_sqrt_bound h1 h2
    have h123 := nat_sum_sqrt_bound h12 h3
    have h1234 := nat_sum_sqrt_bound h123 h4
    have h12345 := nat_sum_sqrt_bound h1234 h5
    have h123456 := nat_sum_sqrt_bound h12345 h6
    simpa [mag7] using nat_sum_sqrt_bound h123456 h7
  have hmag7_nz : ∀ ξ : Fin n → Bool, ξ ≠ z0 → (mag7 ξ - 16) ^ 2 ≤ 32 ^ 2 * 2 ^ n := by
    intro ξ hξ
    have h1 := hB.bound2_nz z0 uv ξ huv_ne0.symm hξ
    have h2 := hB.bound2_nz v u ξ huv_ne.symm hξ
    have h3 := hB.bound2_nz z0 v ξ hv_ne0.symm hξ
    have h4 := hB.bound2_nz v uv ξ hv_ne_uv hξ
    have h5 := hB.bound2_nz z0 u ξ hu_ne0.symm hξ
    have h6 := hB.bound2_nz u uv ξ hu_ne_uv hξ
    have h7 := hB.bound4_nz z0 v u uv ξ hv_ne0.symm hu_ne0.symm huv_ne0.symm huv_ne.symm hv_ne_uv hu_ne_uv hξ
    have h12 := nat_sum_sqrt_bound h1 h2
    have h123 := nat_sum_sqrt_bound h12 h3
    have h1234 := nat_sum_sqrt_bound h123 h4
    have h12345 := nat_sum_sqrt_bound h1234 h5
    have h123456 := nat_sum_sqrt_bound h12345 h6
    simpa [mag7] using nat_sum_sqrt_bound h123456 h7
  -- Split `z0 ∈ Wp` to separate the single `ξ = 0` term from the `K - 1` nonzero terms!
  have hWp_len : Wp.length = K := annihilator_length hm_le F φ
  have hWp_nd : Wp.Nodup := annihilator_nodup F φ
  have hz0_mem : z0 ∈ Wp := zero_mem_annihilator F φ
  rcases list_split_mem z0 Wp hz0_mem with ⟨lA, lB, hsplit⟩
  have hnd_sp := (nodup_append_iff lA (z0 :: lB)).mp (hsplit ▸ hWp_nd)
  have hz_notB := (List.nodup_cons.mp hnd_sp.2.1).1
  have hz_notA : z0 ∉ lA := fun h => hnd_sp.2.2 z0 h List.mem_cons_self
  let lRest := lA ++ lB
  have hlRest_len : lRest.length = K - 1 := by
    have h1 : lA.length + (lB.length + 1) = K := by
      rw [← hWp_len, hsplit, List.length_append, List.length_cons]
    dsimp [lRest]; rw [List.length_append]; omega
  have hlRest_nz : ∀ ξ ∈ lRest, ξ ≠ z0 := by
    intro ξ hξ h0; subst h0
    rcases List.mem_append.mp hξ with hA | hB'
    · exact hz_notA hA
    · exact hz_notB hB'
  have hsum_split : Wp.foldl (fun acc ξ => acc + mag7 ξ) 0 =
      mag7 z0 + lRest.foldl (fun acc ξ => acc + mag7 ξ) 0 := by
    have hfold_app : ∀ (la lb : List (Fin n → Bool)) (v : (Fin n → Bool) → Nat),
        (la ++ lb).foldl (fun acc ξ => acc + v ξ) 0 =
        la.foldl (fun acc ξ => acc + v ξ) 0 + lb.foldl (fun acc ξ => acc + v ξ) 0 := by
      intro la lb v; induction la with
      | nil => simp
      | cons a tl ih =>
        rw [List.cons_append, List.foldl_cons, List.foldl_cons, Nat.zero_add,
            Circuit.foldl_add_shift (tl ++ lb) v, Circuit.foldl_add_shift tl v, ih]
        omega
    rw [hsplit, hfold_app lA (z0 :: lB) mag7, List.foldl_cons, Nat.zero_add,
        Circuit.foldl_add_shift lB mag7, hfold_app lA lB mag7]
    omega
  have hrest_bound := nat_list_sqrt_bound lRest mag7 32 16 (2 ^ n)
    (fun ξ hξ => hmag7_nz ξ (hlRest_nz ξ hξ))
  rw [hlRest_len] at hrest_bound
  have htotal_sq : (Wp.foldl (fun acc ξ => acc + mag7 ξ) 0 - (16 * K + 7)) ^ 2 ≤
      (32 * K - 14) ^ 2 * 2 ^ n := by
    have hcomb := nat_sum_sqrt_bound hmag7_zero hrest_bound
    rw [← hsum_split] at hcomb
    have hd : 23 + (K - 1) * 16 = 16 * K + 7 := by
      rw [Nat.sub_mul, Nat.one_mul]; omega
    have hc : 18 + (K - 1) * 32 = 32 * K - 14 := by
      rw [Nat.sub_mul, Nat.one_mul]; omega
    rwa [hd, hc] at hcomb
  have htotal_lt : Wp.foldl (fun acc ξ => acc + mag7 ξ) 0 < 2 ^ n :=
    v17_bombieri_strict_lt hK_pos hKN htotal_sq
  -- Bound the sum of `|annS g1| + ... + |annS g7|` by `Wp.foldl (· + mag7 ·) 0`!
  have hann_le : ∀ g, (annS g).natAbs ≤ Wp.foldl (fun acc ξ => acc + (walshSum F g ξ).natAbs) 0 := by
    intro g
    apply listIntSum_natAbs_le Wp _ (fun ξ => (walshSum F g ξ).natAbs)
    intro ξ _
    rw [Int.natAbs_mul, boolSign_natAbs, Nat.one_mul]
    exact Nat.le_refl _
  have hfold_add : ∀ (l : List (Fin n → Bool)) (v1 v2 : (Fin n → Bool) → Nat),
      l.foldl (fun acc ξ => acc + (v1 ξ + v2 ξ)) 0 =
      l.foldl (fun acc ξ => acc + v1 ξ) 0 + l.foldl (fun acc ξ => acc + v2 ξ) 0 := by
    intro l v1 v2; induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, Nat.zero_add, Nat.zero_add, Nat.zero_add,
          Circuit.foldl_add_shift tl (fun ξ => v1 ξ + v2 ξ),
          Circuit.foldl_add_shift tl v1, Circuit.foldl_add_shift tl v2, ih]
      omega
  have hsum7_natAbs_lt :
      (annS g1).natAbs + (annS g2).natAbs + (annS g3).natAbs +
      (annS g4).natAbs + (annS g5).natAbs + (annS g6).natAbs +
      (annS g7).natAbs < 2 ^ n := by
    have h1 := hann_le g1; have h2 := hann_le g2; have h3 := hann_le g3
    have h4 := hann_le g4; have h5 := hann_le g5; have h6 := hann_le g6; have h7 := hann_le g7
    have hsplit7 : Wp.foldl (fun acc ξ => acc + mag7 ξ) 0 =
        Wp.foldl (fun acc ξ => acc + (walshSum F g1 ξ).natAbs) 0 +
        Wp.foldl (fun acc ξ => acc + (walshSum F g2 ξ).natAbs) 0 +
        Wp.foldl (fun acc ξ => acc + (walshSum F g3 ξ).natAbs) 0 +
        Wp.foldl (fun acc ξ => acc + (walshSum F g4 ξ).natAbs) 0 +
        Wp.foldl (fun acc ξ => acc + (walshSum F g5 ξ).natAbs) 0 +
        Wp.foldl (fun acc ξ => acc + (walshSum F g6 ξ).natAbs) 0 +
        Wp.foldl (fun acc ξ => acc + (walshSum F g7 ξ).natAbs) 0 := by
      unfold mag7
      rw [hfold_add, hfold_add, hfold_add, hfold_add, hfold_add, hfold_add]
    omega
  -- Common `2^n` scaling identity: `(K : Int) * (2^m : Int) = (2^n : Int)`
  have hKm_eq : (K : Int) * (2 ^ m : Int) = (2 ^ n : Int) := by
    have hnat : 2 ^ codim * 2 ^ m = 2 ^ n := by
      rw [← Nat.pow_add]; congr 1; omega
    have hcast : ((2 ^ codim * 2 ^ m : Nat) : Int) = ((2 ^ n : Nat) : Int) := congrArg Nat.cast hnat
    simpa [K, Int.natCast_mul, Int.natCast_pow] using hcast
  have hnatAbs_ge : ∀ z : Int, -(z.natAbs : Int) ≤ z := fun z => by omega
  have hnatAbs_le : ∀ z : Int, z ≤ (z.natAbs : Int) := fun z => by omega
  have h2n_cast : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := by simp
  -- Helper: evaluate `g1..g7` at `x = φ.eval y`
  have hg_eval : ∀ x : Fin n → Bool,
      g1 x = (f x ^^ f (xorVec (xorVec x u) v)) ∧
      g2 x = (f (xorVec x v) ^^ f (xorVec x u)) ∧
      g3 x = (f x ^^ f (xorVec x v)) ∧
      g4 x = (f (xorVec x v) ^^ f (xorVec (xorVec x u) v)) ∧
      g5 x = (f x ^^ f (xorVec x u)) ∧
      g6 x = (f (xorVec x u) ^^ f (xorVec (xorVec x u) v)) ∧
      g7 x = (((f x ^^ f (xorVec x v)) ^^ f (xorVec x u)) ^^ f (xorVec (xorVec x u) v)) := by
    intro x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [g1, g2, g3, g4, g5, g6, g7, shiftXor2, shiftXor4, z0, uv, xorVec_zero, xorVec_assoc]
  -- Construct BOTH witnesses (`isOddWeight` and `isParity`)!
  constructor
  · -- Part A: Odd-weight square witness via `2^codim · 2 · ∑ 1_odd = 2^n - annS g7 > 0`
    let oddSum := listIntSum (allAssignments m) (fun y =>
      if isOddWeight (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
                     (f (φ.eval (set2 y i j true false)))  (f (φ.eval (set2 y i j true true)))
      then (2 : Int) else 0)
    have hodd_eq : oddSum = (2 ^ m : Int) - flatS g7 := by
      unfold oddSum flatS
      have hcongr : listIntSum (allAssignments m) (fun y =>
          if isOddWeight (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
                         (f (φ.eval (set2 y i j true false)))  (f (φ.eval (set2 y i j true true)))
          then (2 : Int) else 0) =
          listIntSum (allAssignments m) (fun y => 1 - boolSign (g7 (φ.eval y))) := by
        apply listIntSum_congr; intro y _
        rw [(set2_as_klein4 φ y hij f).2, two_isOddWeight_eq, (hg_eval (φ.eval y)).2.2.2.2.2.2]
      rw [hcongr, listIntSum_sub, listIntSum_const, Int.mul_one, allAssignments_length m]
      simp
    have hodd_pos : 0 < oddSum := by
      have hmul : (K : Int) * oddSum = (2 ^ n : Int) - annS g7 := by
        rw [hodd_eq, Int.mul_sub, hKm_eq, hflat_eq g7]
      have hpos_mul : 0 < (K : Int) * oddSum := by
        have hle := hnatAbs_le (annS g7)
        omega
      exact Classical.byContradiction (fun hle0 => by
        have hnonpos : (K : Int) * oddSum ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega)
    rcases listIntSum_pos_exists _ _ hodd_pos with ⟨y, _, hy⟩
    refine ⟨y, ?_⟩
    cases h : isOddWeight (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
                          (f (φ.eval (set2 y i j true false)))  (f (φ.eval (set2 y i j true true)))
    · simp [h] at hy
    · rfl
  · -- Part B: Parity square witness via `2^codim · 8 · ∑ 1_par = 2^n + annS g1 + annS g2 - ... + annS g7 > 0`
    let parSum := listIntSum (allAssignments m) (fun y =>
      if isParity (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
                  (f (φ.eval (set2 y i j true false)))  (f (φ.eval (set2 y i j true true)))
      then (8 : Int) else 0)
    have hpar_eq : parSum = (2 ^ m : Int) + flatS g1 + flatS g2
        - flatS g3 - flatS g4 - flatS g5 - flatS g6 + flatS g7 := by
      unfold parSum flatS
      have hcongr : listIntSum (allAssignments m) (fun y =>
          if isParity (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
                      (f (φ.eval (set2 y i j true false)))  (f (φ.eval (set2 y i j true true)))
          then (8 : Int) else 0) =
          listIntSum (allAssignments m) (fun y =>
            1 + boolSign (g1 (φ.eval y)) + boolSign (g2 (φ.eval y))
              - boolSign (g3 (φ.eval y)) - boolSign (g4 (φ.eval y))
              - boolSign (g5 (φ.eval y)) - boolSign (g6 (φ.eval y))
              + boolSign (g7 (φ.eval y))) := by
        apply listIntSum_congr; intro y _
        rcases hg_eval (φ.eval y) with ⟨e1, e2, e3, e4, e5, e6, e7⟩
        rw [(set2_as_klein4 φ y hij f).1, eight_isParity_eq, e1, e2, e3, e4, e5, e6, e7]
      rw [hcongr, listIntSum_add, listIntSum_sub, listIntSum_sub, listIntSum_sub,
          listIntSum_sub, listIntSum_add, listIntSum_add, listIntSum_const, Int.mul_one,
          allAssignments_length m]
      simp
    have hpar_pos : 0 < parSum := by
      have hmul : (K : Int) * parSum = (2 ^ n : Int) + annS g1 + annS g2
          - annS g3 - annS g4 - annS g5 - annS g6 + annS g7 := by
        rw [hpar_eq, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
            Int.mul_add, Int.mul_add, hKm_eq, hflat_eq g1, hflat_eq g2, hflat_eq g3,
            hflat_eq g4, hflat_eq g5, hflat_eq g6, hflat_eq g7]
      have hpos_mul : 0 < (K : Int) * parSum := by
        have h1 := hnatAbs_ge (annS g1)
        have h2 := hnatAbs_ge (annS g2)
        have h3 := hnatAbs_le (annS g3)
        have h4 := hnatAbs_le (annS g4)
        have h5 := hnatAbs_le (annS g5)
        have h6 := hnatAbs_le (annS g6)
        have h7 := hnatAbs_ge (annS g7)
        omega
      exact Classical.byContradiction (fun hle0 => by
        have hnonpos : (K : Int) * parSum ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega)
    rcases listIntSum_pos_exists _ _ hpar_pos with ⟨y, _, hy⟩
    refine ⟨y, ?_⟩
    cases h : isParity (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
                       (f (φ.eval (set2 y i j true false)))  (f (φ.eval (set2 y i j true true)))
    · simp [h] at hy
    · rfl

/-- **v17 Explicit Inverse-Trace Full-$B_2$ Circuit Lower Bound (`C ≥ 2n + ⌊n/2⌋ - 7`):**
    For every `n ≥ 10` and every `F : GF2Field n` satisfying `BombieriInvTraceBound F`,
    every $B_2$ circuit computing `invTrace F` requires at least `2n + ⌊n/2⌋ - 7` gates. -/
theorem theorem_v17_invTrace_lower_bound {n : Nat} (hn : 10 ≤ n) (F : GF2Field n)
    (hB : BombieriInvTraceBound F) :
    Circuit.SizeGe (invTrace F) (2 * n + n / 2 - 7) := by
  have hR : R_t (n / 2 - 5) (invTrace F) := invTrace_R_t hn F hB
  have hge := theorem_I_v8A (n / 2 - 5) n (by omega) (invTrace F) hR
  have heq : 2 * n + (n / 2 - 5) - 2 = 2 * n + n / 2 - 7 := by omega
  rwa [heq] at hge

/-- **v16 Theorem I-v8D Corollary (`C ≥ 2n + ⌊n/2⌋ - 8` for `n ≥ 12`):** -/
theorem theorem_v16_invTrace_lower_bound {n : Nat} (hn : 12 ≤ n) (F : GF2Field n)
    (hB : BombieriInvTraceBound F) :
    Circuit.SizeGe (invTrace F) (2 * n + n / 2 - 8) := by
  intro g c hcomp
  have hge := theorem_v17_invTrace_lower_bound (by omega) F hB g c hcomp
  omega

/-- **Concrete 18-Input Benchmark Theorem (`C_{B₂}(invTrace gf2_18) ≥ 38 > 36 = 2 · 18`):**
    For the explicit polynomial-basis field `gf2_18 = 𝔽₂[X] / (0x40027)` with trace mask `0x22000`,
    `BombieriInvTraceBound gf2_18` implies `R_4` and an exact `38`-gate full-$B_2$ lower bound. -/
theorem invTrace_18_sizeGe_38 (hB : BombieriInvTraceBound gf2_18) :
    Circuit.SizeGe (invTrace gf2_18) 38 := by
  have hge := theorem_v17_invTrace_lower_bound (by omega) gf2_18 hB
  simpa using hge

/-- **Complete Verified 18-Input Benchmark Summary (`gf2_18`):**
    1. Unconditional exact balance: Hamming weight `131,072 = 2¹⁷`.
    2. Unconditional sharpness obstruction: fails `R_9` on `GF(2⁹) ⊂ GF(2¹⁸)`.
    3. Under `BombieriInvTraceBound gf2_18`: passes `R_4` and requires `≥ 38` $B_2$ gates. -/
theorem invTrace_18_sharpness_summary :
    ((allAssignments 18).filter (invTrace gf2_18)).length = 131072 ∧
    ¬ R_t 9 (invTrace gf2_18) ∧
    (BombieriInvTraceBound gf2_18 → R_t 4 (invTrace gf2_18) ∧ Circuit.SizeGe (invTrace gf2_18) 38) :=
  ⟨invTrace_18_balanced, invTrace_18_fails_R9,
   fun hB => ⟨invTrace_R_t (by omega) gf2_18 hB, invTrace_18_sizeGe_38 hB⟩⟩

end McspLean
