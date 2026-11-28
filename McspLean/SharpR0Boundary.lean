import McspLean.B2Circuit
import McspLean.AffinePairTest
import McspLean.AffineMaps
import McspLean.AffineGateElim
import McspLean.LevinHardness
import McspLean.FiniteR0Impossibility
import McspLean.CircuitCounting

/-!
# Sharp Finite Boundary & Structural Ceiling of the Affine Pair Test `R_t`

Zero-dependency Lean 4 formalization of:
1. **Complete Small-Dimension Impossibility (`no_two_input_R0`, `no_three_input_R0`, `no_R0_le_five`):**
   No Boolean function on `n ∈ {2, 3, 4, 5}` inputs satisfies `R_0(f)`.
2. **Exact Structural Ceiling of `R_t` (`R_t_requires_six_remaining`):**
   For every `n ≥ 2` and every `f : (Fin n → Bool) → Bool`, `R_t t f` implies `t + 6 ≤ n`.
   In particular, Demenkov–Kulikov's `R_t` lower-bound criterion (`2n + t - 2`) cannot certify
   any bound exceeding `3n - 8`.
3. **Exact Finite Square Characterization (`R_t_zero_of_all_squares`):**
   `R_t 0 f` holds if every linearly independent pair `(v₀, v₁)` in `𝔽₂ⁿ` has an odd-weight
   square and a parity square in `f`.
4. **Explicit Machine-Verified 7-Input `R_0` Witness (`witness7`, `witness7_R0`, `witness7_sizeGe_12`):**
   An explicit 128-bit Boolean function on 7 inputs verified directly in the Lean 4 kernel
   to satisfy full `R_0(f)` — proving `R_0` becomes satisfiable by `n = 7` (narrowing the
   sharp onset threshold to `n ∈ {6, 7}`) and unconditionally certifying `Circuit.SizeGe witness7 12`
   via `theorem_I_v8A`.
-/

namespace McspLean

/-! ### Part 1: Complete Impossibility on `n ∈ {2, 3, 4, 5}` & Structural Ceiling of `R_t` -/

theorem no_two_input_R0 : ∀ f : (Fin 2 → Bool) → Bool, ¬ R_t 0 f := by
  apply no_R0_of_pigeonhole_bound 2 (by omega)
  intro k hk
  have hdec : ∀ k : Fin 3,
      let b := k.val * (k.val - 1) / (2 * (2 ^ 2 - 1))
      b * (2 ^ 1 - k.val + b) < 2 ^ 1 - 1 := by decide
  exact hdec ⟨k, by omega⟩

theorem no_three_input_R0 : ∀ f : (Fin 3 → Bool) → Bool, ¬ R_t 0 f := by
  apply no_R0_of_pigeonhole_bound 3 (by omega)
  intro k hk
  have hdec : ∀ k : Fin 5,
      let b := k.val * (k.val - 1) / (2 * (2 ^ 3 - 1))
      b * (2 ^ 2 - k.val + b) < 2 ^ 2 - 1 := by decide
  exact hdec ⟨k, by omega⟩

/-- Every Boolean function on `2 ≤ n ≤ 5` variables fails full `R_0`. -/
theorem no_R0_le_five (n : Nat) (h2 : 2 ≤ n) (h5 : n ≤ 5) :
    ∀ f : (Fin n → Bool) → Bool, ¬ R_t 0 f := by
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact no_two_input_R0
  · exact no_three_input_R0
  · exact no_four_input_R0
  · exact no_five_input_R0

/-- Standard coordinate embedding `𝔽₂ᵐ ↪ 𝔽₂ⁿ` (`m ≤ n`) padding trailing coordinates with `false`. -/
def stdPrefixEmb {m n : Nat} (hmn : m ≤ n) : AffineEmb m n where
  eval := fun x i => if h : i.val < m then x ⟨i.val, h⟩ else false
  affine := fun x y z r => by
    by_cases h : r.val < m
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]; rfl
  inj := fun x y heq => by
    funext i
    have hi := congrFun heq ⟨i.val, by omega⟩
    simpa [i.isLt] using hi

/-- **Exact Structural Ceiling of `R_t` (`R_t_requires_six_remaining`):**
    If `f : (Fin n → Bool) → Bool` (`n ≥ 2`) satisfies `R_t t f`, then necessarily `t + 6 ≤ n`.
    Consequently `2 * n + t - 2 ≤ 3 * n - 8` for every satisfiable invocation of `theorem_I_v8A`. -/
theorem R_t_requires_six_remaining {n t : Nat} (hn : 2 ≤ n) {f : (Fin n → Bool) → Bool}
    (hR : R_t t f) : t + 6 ≤ n := by
  exact Classical.byContradiction (fun hlt => by
    let m := max 2 (n - t)
    have hm2 : 2 ≤ m := Nat.le_max_left 2 (n - t)
    have hm5 : m ≤ 5 := by dsimp [m]; omega
    have hmn : m ≤ n := by dsimp [m]; omega
    have hnt_le : n - t ≤ m := Nat.le_max_right 2 (n - t)
    let emb := stdPrefixEmb hmn
    have hR0 : R_t 0 (fun x => f (emb.eval x)) := by
      intro m' hm' φ
      exact hR m' (by omega) (φ.comp emb)
    exact no_R0_le_five m hm2 hm5 (fun x => f (emb.eval x)) hR0)

/-! ### Part 2: Exact Finite Square Characterization of `R_t 0 f` -/

private theorem affineEmb_surj_of_ge {m n : Nat} (hmn : n ≤ m) (φ : AffineEmb m n) :
    ∀ target : Fin n → Bool, ∃ y : Fin m → Bool, φ.eval y = target := by
  intro target
  exact Classical.byContradiction (fun hno => by
    let U_m := allAssignments m
    let img := U_m.map φ.eval
    have himg_nd : img.Nodup := by
      have hgen : ∀ l : List (Fin m → Bool), l.Nodup → (l.map φ.eval).Nodup := by
        intro l hl; induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.nodup_cons] at hl
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          exact ⟨fun ⟨y, hy, heq⟩ => hl.1 (φ.inj y a heq ▸ hy), ih hl.2⟩
      exact hgen U_m (nodup_allAssignments m)
    let withoutTarget := (allAssignments n).filter (fun z => z != target)
    have hcov : ∀ z ∈ img, ∃ w ∈ withoutTarget, id w = z := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
      have hne : φ.eval y ≠ target := fun h => hno ⟨y, h⟩
      exact ⟨φ.eval y, List.mem_filter.mpr ⟨mem_allAssignments n _, by simp [bne_iff_ne, hne]⟩, rfl⟩
    have hle := nodup_length_le_of_cover id img withoutTarget himg_nd hcov
    have hlen_img : img.length = 2 ^ m := by rw [List.length_map, allAssignments_length]
    have hlen_wt : withoutTarget.length + 1 = 2 ^ n := by
      have hmem : target ∈ allAssignments n := mem_allAssignments n target
      rcases list_split_mem target (allAssignments n) hmem with ⟨lA, lB, hsplit⟩
      have hnd := (nodup_append_iff lA (target :: lB)).mp (hsplit ▸ nodup_allAssignments n)
      have hnotB := (List.nodup_cons.mp hnd.2.1).1
      have hnotA : target ∉ lA := fun h => hnd.2.2 target h List.mem_cons_self
      have hfA : lA.filter (fun z => z != target) = lA := List.filter_eq_self.mpr (fun z hz => by
        simp [bne_iff_ne]; exact fun h => hnotA (h ▸ hz))
      have hfB : lB.filter (fun z => z != target) = lB := List.filter_eq_self.mpr (fun z hz => by
        simp [bne_iff_ne]; exact fun h => hnotB (h ▸ hz))
      have h1 : withoutTarget = lA ++ lB := by
        simp only [withoutTarget, hsplit, List.filter_append, List.filter_cons, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hfA, hfB]
      have h2 : lA.length + lB.length + 1 = 2 ^ n := by
        rw [← allAssignments_length n, hsplit, List.length_append, List.length_cons]; omega
      rw [h1, List.length_append]; omega
    have hpow : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hmn
    omega)

private theorem isOddWeight_flip_row (a b c d : Bool) :
    isOddWeight c d a b = isOddWeight a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem isOddWeight_flip_col (a b c d : Bool) :
    isOddWeight b a d c = isOddWeight a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem isParity_flip_row (a b c d : Bool) :
    isParity c d a b = isParity a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem isParity_flip_col (a b c d : Bool) :
    isParity b a d c = isParity a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xorVec_cancel2 {n : Nat} (a u v : Fin n → Bool) :
    xorVec (xorVec (xorVec (xorVec a u) v) u) v = a := by
  funext r; unfold xorVec; cases a r <;> cases u r <;> cases v r <;> rfl

private theorem xorVec_swap2 {n : Nat} (a u v : Fin n → Bool) :
    xorVec (xorVec a u) v = xorVec (xorVec a v) u := by
  funext r; unfold xorVec; cases a r <;> cases u r <;> cases v r <;> rfl

/-- **Finite Square Characterization of `R_t 0 f` (`R_t_zero_of_all_squares`):**
    If every linearly independent pair `(v0, v1)` in `𝔽₂ⁿ` has both an odd-weight square
    and a parity square in `f`, then `R_t 0 f` holds. -/
theorem R_t_zero_of_all_squares {n : Nat} {f : (Fin n → Bool) → Bool}
    (hall : ∀ (v0 v1 : Fin n → Bool), v0 ≠ zeroVec n → v1 ≠ zeroVec n → v0 ≠ v1 →
      (∃ x : Fin n → Bool,
        isOddWeight (f x) (f (xorVec x v1)) (f (xorVec x v0)) (f (xorVec (xorVec x v0) v1)) = true) ∧
      (∃ x : Fin n → Bool,
        isParity    (f x) (f (xorVec x v1)) (f (xorVec x v0)) (f (xorVec (xorVec x v0) v1)) = true)) :
    R_t 0 f := by
  intro m hm φ i j hij
  have hmn : n ≤ m := by omega
  let c0 := φ.eval (zeroVec m)
  let v0 := xorVec c0 (φ.eval (unitVec i))
  let v1 := xorVec c0 (φ.eval (unitVec j))
  have hv0_ne0 : v0 ≠ zeroVec n := fun h => by
    have h1 := (xorVec_eq_zero_iff c0 (φ.eval (unitVec i))).mp h
    have h2 := φ.inj (zeroVec m) (unitVec i) h1
    have h3 := congrFun h2 i
    simp [zeroVec, unitVec] at h3
  have hv1_ne0 : v1 ≠ zeroVec n := fun h => by
    have h1 := (xorVec_eq_zero_iff c0 (φ.eval (unitVec j))).mp h
    have h2 := φ.inj (zeroVec m) (unitVec j) h1
    have h3 := congrFun h2 j
    simp [zeroVec, unitVec] at h3
  have hv01 : v0 ≠ v1 := fun h => by
    have h1 : φ.eval (unitVec i) = φ.eval (unitVec j) := by
      have := congrArg (xorVec c0) h
      simpa [v0, v1, ← xorVec_assoc, xorVec_self, zero_xorVec] using this
    have h2 := φ.inj (unitVec i) (unitVec j) h1
    have h3 := congrFun h2 i
    simp [unitVec, hij] at h3
  have hshift : ∀ (u : Fin m → Bool) (k : Fin m),
      φ.eval (xorVec u (unitVec k)) = xorVec (φ.eval u) (xorVec c0 (φ.eval (unitVec k))) := by
    intro u k
    funext r
    have haff := φ.affine u (zeroVec m) (unitVec k) r
    have heq : (fun t => (u t ^^ zeroVec m t) ^^ unitVec k t) = xorVec u (unitVec k) := by
      funext t; simp [xorVec, zeroVec]
    rw [heq] at haff
    rw [haff]
    unfold xorVec c0
    rw [bool_xor_assoc]
  have hlift : ∀ (x : Fin n → Bool), ∃ y : Fin m → Bool,
      isOddWeight (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
                  (f (φ.eval (set2 y i j true  false))) (f (φ.eval (set2 y i j true  true))) =
        isOddWeight (f x) (f (xorVec x v1)) (f (xorVec x v0)) (f (xorVec (xorVec x v0) v1)) ∧
      isParity    (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
                  (f (φ.eval (set2 y i j true  false))) (f (φ.eval (set2 y i j true  true))) =
        isParity    (f x) (f (xorVec x v1)) (f (xorVec x v0)) (f (xorVec (xorVec x v0) v1)) := by
    intro x
    rcases affineEmb_surj_of_ge hmn φ x with ⟨y, hyx⟩
    refine ⟨y, ?_⟩
    let y00 := set2 y i j false false
    have h01 : set2 y i j false true = xorVec y00 (unitVec j) := by
      funext r; unfold xorVec unitVec y00
      by_cases h1 : r = j
      · subst h1; simp [set2_j]
      · by_cases h0 : r = i
        · subst h0; simp [set2_i y hij, h1]
        · simp [set2_other y h0 h1, beq_false_of_ne h1]
    have h10 : set2 y i j true false = xorVec y00 (unitVec i) := by
      funext r; unfold xorVec unitVec y00
      by_cases h0 : r = i
      · subst h0; simp [set2_i y hij]
      · by_cases h1 : r = j
        · subst h1; simp [set2_j, h0]
        · simp [set2_other y h0 h1, beq_false_of_ne h0]
    have h11 : set2 y i j true true = xorVec (xorVec y00 (unitVec i)) (unitVec j) := by
      funext r; unfold xorVec unitVec y00
      by_cases h0 : r = i
      · subst h0; simp [set2_i y hij, hij]
      · by_cases h1 : r = j
        · subst h1; simp [set2_j, h0]
        · simp [set2_other y h0 h1, beq_false_of_ne h0, beq_false_of_ne h1]
    have hf01 : φ.eval (set2 y i j false true) = xorVec (φ.eval y00) v1 := by
      rw [h01, hshift]
    have hf10 : φ.eval (set2 y i j true false) = xorVec (φ.eval y00) v0 := by
      rw [h10, hshift]
    have hf11 : φ.eval (set2 y i j true true) = xorVec (xorVec (φ.eval y00) v0) v1 := by
      rw [h11, hshift, hshift]
    have hy_eq : y = set2 y i j (y i) (y j) := by
      funext r
      by_cases h1 : r = j
      · subst h1; simp [set2_j]
      · by_cases h0 : r = i
        · subst h0; simp [set2_i y hij]
        · simp [set2_other y h0 h1]
    rw [hf01, hf10, hf11]
    cases hyi : y i <;> cases hyj : y j
    · have hxy0 : φ.eval y00 = x := by
        rw [← hyx, hy_eq, hyi, hyj]
      rw [hxy0]; exact ⟨rfl, rfl⟩
    · have hxy0 : φ.eval y00 = xorVec x v1 := by
        have h1 : x = xorVec (φ.eval y00) v1 := by
          rw [← hyx, hy_eq, hyi, hyj]; exact hf01
        rw [h1, xorVec_cancel_right]
      rw [hxy0, xorVec_cancel_right, xorVec_swap2 x v1 v0, xorVec_cancel_right]
      exact ⟨isOddWeight_flip_col _ _ _ _, isParity_flip_col _ _ _ _⟩
    · have hxy0 : φ.eval y00 = xorVec x v0 := by
        have h1 : x = xorVec (φ.eval y00) v0 := by
          rw [← hyx, hy_eq, hyi, hyj]; exact hf10
        rw [h1, xorVec_cancel_right]
      rw [hxy0, xorVec_cancel_right]
      exact ⟨isOddWeight_flip_row _ _ _ _, isParity_flip_row _ _ _ _⟩
    · have hxy0 : φ.eval y00 = xorVec (xorVec x v0) v1 := by
        have h1 : x = xorVec (xorVec (φ.eval y00) v0) v1 := by
          rw [← hyx, hy_eq, hyi, hyj]; exact hf11
        rw [h1, xorVec_cancel2]
      rw [hxy0, xorVec_cancel_right,
          show xorVec (xorVec (xorVec x v0) v1) v0 = xorVec x v1 by
            rw [xorVec_swap2 (xorVec x v0) v1 v0, xorVec_cancel_right],
          xorVec_cancel_right]
      exact ⟨(isOddWeight_flip_row _ _ _ _).trans (isOddWeight_flip_col _ _ _ _),
             (isParity_flip_row _ _ _ _).trans (isParity_flip_col _ _ _ _)⟩
  rcases hall v0 v1 hv0_ne0 hv1_ne0 hv01 with ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
  rcases hlift x1 with ⟨y1, hy1_odd, _⟩
  rcases hlift x2 with ⟨y2, _, hy2_par⟩
  exact ⟨⟨y1, hy1_odd.trans hx1⟩, ⟨y2, hy2_par.trans hx2⟩⟩

/-! ### Part 3: Fast Binary-Tree Bitmask Verifier & Explicit Verified 7-Input `R_0` Witness -/

/-- Pack `x : Fin n → Bool` into a natural number `< 2 ^ n`. -/
def vecToNat : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, x =>
    vecToNat (fun i : Fin n => x ⟨i.val, by omega⟩) + (if x ⟨n, by omega⟩ then 2 ^ n else 0)

/-- Unpack a natural number `k` into `Fin n → Bool` via its lowest `n` bits. -/
def natToVec (n : Nat) (k : Nat) : Fin n → Bool :=
  fun i => k.testBit i.val

theorem vecToNat_lt : ∀ {n : Nat} (x : Fin n → Bool), vecToNat x < 2 ^ n
  | 0, _ => by simp [vecToNat]
  | n + 1, x => by
    have ih := vecToNat_lt (fun i : Fin n => x ⟨i.val, by omega⟩)
    unfold vecToNat
    rw [Nat.pow_succ]
    cases x ⟨n, by omega⟩ <;> simp <;> omega

private theorem testBit_add_two_pow (a n j : Nat) (ha : a < 2 ^ n) :
    (a + 2 ^ n).testBit j = if j < n then a.testBit j else decide (j = n) := by
  have h1 : (a + 2 ^ n).testBit j = ((a + 2 ^ n) / 2 ^ j % 2 != 0) := by
    unfold Nat.testBit
    rw [Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have h2 : a.testBit j = (a / 2 ^ j % 2 != 0) := by
    unfold Nat.testBit
    rw [Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  rw [h1, h2]
  by_cases hjn : j < n
  · simp only [hjn, ↓reduceIte]
    have hpow : 2 ^ n = 2 ^ j * (2 * 2 ^ (n - j - 1)) := by
      have : n = j + (1 + (n - j - 1)) := by omega
      conv => lhs; rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hdiv : (a + 2 ^ n) / 2 ^ j = a / 2 ^ j + 2 * 2 ^ (n - j - 1) := by
      rw [hpow, Nat.mul_comm (2 ^ j), Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · simp only [hjn, ↓reduceIte]
    by_cases hjeq : j = n
    · subst hjeq
      have hdiv : (a + 2 ^ j) / 2 ^ j = 1 := by
        have := Nat.add_mul_div_right a 1 (Nat.pow_pos (a := 2) (n := j) (by omega))
        simp only [Nat.one_mul, Nat.div_eq_of_lt ha, Nat.zero_add] at this
        exact this
      rw [hdiv]; simp
    · have hgt : n + 1 ≤ j := by omega
      have hpow : 2 * 2 ^ n ≤ 2 ^ j := by
        have h1 : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hgt
        rw [Nat.pow_succ, Nat.mul_comm] at h1; exact h1
      have hdiv : (a + 2 ^ n) / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]; simp [hjeq]

theorem testBit_vecToNat : ∀ {n : Nat} (x : Fin n → Bool) (i : Fin n),
    (vecToNat x).testBit i.val = x i
  | 0, _, i => Fin.elim0 i
  | n + 1, x, i => by
    let x' : Fin n → Bool := fun j => x ⟨j.val, by omega⟩
    have hlt : vecToNat x' < 2 ^ n := vecToNat_lt x'
    unfold vecToNat
    cases hx : x ⟨n, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases h : i.val < n
      · exact testBit_vecToNat x' ⟨i.val, h⟩
      · have hiv : i.val = n := by have := i.isLt; omega
        cases i with
        | mk iv ilt =>
          dsimp only at hiv
          subst hiv
          have hzero : (vecToNat x').testBit iv = false := by
            unfold Nat.testBit
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
          rw [hzero, hx]
    · simp only [↓reduceIte]
      rw [testBit_add_two_pow (vecToNat x') n i.val hlt]
      by_cases h : i.val < n
      · simp only [h, ↓reduceIte]
        exact testBit_vecToNat x' ⟨i.val, h⟩
      · have hiv : i.val = n := by have := i.isLt; omega
        cases i with
        | mk iv ilt =>
          dsimp only at hiv
          subst hiv
          simp [hx]

theorem natToVec_vecToNat {n : Nat} (x : Fin n → Bool) : natToVec n (vecToNat x) = x :=
  funext (testBit_vecToNat x)

theorem vecToNat_natToVec (n k : Nat) (hk : k < 2 ^ n) : vecToNat (natToVec n k) = k := by
  induction n generalizing k with
  | zero => simp [vecToNat]; omega
  | succ n ih =>
    unfold vecToNat natToVec
    have hmod_lt : k % 2 ^ n < 2 ^ n := Nat.mod_lt k (Nat.pow_pos (by omega))
    have hlow : (fun i : Fin n => k.testBit i.val) = natToVec n (k % 2 ^ n) := by
      funext i; unfold natToVec
      rw [Nat.testBit_mod_two_pow]; simp [i.isLt]
    rw [hlow, ih (k % 2 ^ n) hmod_lt]
    have hdiv_lt : k / 2 ^ n < 2 := by
      rw [Nat.pow_succ] at hk
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by omega)
    have hbit : k.testBit n = decide (k / 2 ^ n = 1) := by
      unfold Nat.testBit
      rw [Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      cases hq : k / 2 ^ n with
      | zero => rfl
      | succ q' =>
        have : q' = 0 := by omega
        subst this; rfl
    rw [hbit]
    have hdm := Nat.div_add_mod k (2 ^ n)
    cases hq : k / 2 ^ n with
    | zero => rw [hq] at hdm; simp at hdm ⊢; omega
    | succ q' =>
      have : q' = 0 := by omega
      subst this; rw [hq] at hdm; simp at hdm ⊢; omega

theorem vecToNat_xor {n : Nat} (x y : Fin n → Bool) :
    vecToNat (xorVec x y) = (vecToNat x) ^^^ (vecToNat y) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hk : k < n
  · rw [testBit_vecToNat (xorVec x y) ⟨k, hk⟩,
        testBit_vecToNat x ⟨k, hk⟩,
        testBit_vecToNat y ⟨k, hk⟩]
    rfl
  · have hlt : ∀ z : Fin n → Bool, (vecToNat z).testBit k = false := fun z => by
      have hz := vecToNat_lt z
      have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      unfold Nat.testBit
      simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hz hpow)]
    rw [hlt (xorVec x y), hlt x, hlt y]; rfl

theorem vecToNat_zeroVec (n : Nat) : vecToNat (zeroVec n) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · rw [testBit_vecToNat (zeroVec n) ⟨k, hk⟩]; simp [zeroVec]
  · have hz := vecToNat_lt (zeroVec n)
    have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    unfold Nat.testBit
    simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hz hpow)]

theorem vecToNat_inj {n : Nat} {x y : Fin n → Bool} (h : vecToNat x = vecToNat y) : x = y := by
  rw [← natToVec_vecToNat x, ← natToVec_vecToNat y, h]

/-- Depth-`k` binary-tree universal quantifier over `[base, base + 2^k)` (recursion depth `k`!). -/
def forallPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, p => p base
  | k + 1, base, p => forallPow2 k base p && forallPow2 k (base + 2 ^ k) p

theorem forallPow2_spec : ∀ (k base : Nat) (p : Nat → Bool),
    forallPow2 k base p = true → ∀ x, base ≤ x → x < base + 2 ^ k → p x = true := by
  intro k
  induction k with
  | zero =>
    intro base p h x h1 h2
    have hx : x = base := by simp at h2; omega
    subst hx; exact h
  | succ k ih =>
    intro base p h x h1 h2
    unfold forallPow2 at h
    simp only [Bool.and_eq_true] at h
    rw [Nat.pow_succ] at h2
    by_cases hmid : x < base + 2 ^ k
    · exact ih base p h.1 x h1 hmid
    · exact ih (base + 2 ^ k) p h.2 x (by omega) (by omega)

/-- Depth-`k` binary-tree collector of elements in `[base, base + 2^k)` satisfying `p`. -/
def collectPow2 : Nat → Nat → (Nat → Bool) → List Nat
  | 0, base, p => if p base then [base] else []
  | k + 1, base, p => collectPow2 k base p ++ collectPow2 k (base + 2 ^ k) p

theorem mem_collectPow2_spec : ∀ (k base : Nat) (p : Nat → Bool) (x : Nat),
    x ∈ collectPow2 k base p → base ≤ x ∧ x < base + 2 ^ k ∧ p x = true := by
  intro k
  induction k with
  | zero =>
    intro base p x hx
    unfold collectPow2 at hx
    cases hp : p base
    · simp [hp] at hx
    · simp only [hp, ↓reduceIte, List.mem_singleton] at hx
      subst hx; exact ⟨Nat.le_refl _, by omega, hp⟩
  | succ k ih =>
    intro base p x hx
    unfold collectPow2 at hx
    rw [Nat.pow_succ]
    rcases List.mem_append.mp hx with h1 | h2
    · rcases ih base p x h1 with ⟨ha, hb, hc⟩
      exact ⟨ha, by omega, hc⟩
    · rcases ih (base + 2 ^ k) p x h2 with ⟨ha, hb, hc⟩
      exact ⟨by omega, by omega, hc⟩

/-- Short-circuiting binary-tree checker for `R_0` on `tt : Nat` (zero 128-bit `Nat.lor`s!).
    For every `w ∈ 1..2^n-1` and `u ∈ 1..2^n-1` (`u ≠ w`, `u < u ^^^ w`), finds a parity witness
    in `Aw` (half-size `≤ 2^(n-2)`) and an odd-weight witness in `Cw` using pure 7-bit XORs. -/
def fastBit (tt x : Nat) : Bool := (tt / 2 ^ x) % 2 == 1

theorem fastBit_eq_testBit (tt x : Nat) : fastBit tt x = tt.testBit x := by
  unfold fastBit Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have hlt : tt / 2 ^ x % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : tt / 2 ^ x % 2 with
  | zero => rfl
  | succ k =>
    have : k = 0 := by omega
    subst this; rfl

def checkW_R0_fast (n : Nat) (tt : Nat) (w : Nat) : Bool :=
  let Aw := collectPow2 n 0 (fun x => x < (x ^^^ w) && !(fastBit tt x) && !(fastBit tt (x ^^^ w)))
  let Cw := collectPow2 n 0 (fun x => x < (x ^^^ w) && (fastBit tt x != fastBit tt (x ^^^ w)))
  forallPow2 n 0 (fun u =>
    if u == 0 || u == w || !(u < (u ^^^ w)) then true
    else
      Aw.any (fun a => fastBit tt (a ^^^ u) && fastBit tt (a ^^^ u ^^^ w)) &&
      Cw.any (fun c => fastBit tt (c ^^^ u) == fastBit tt (c ^^^ u ^^^ w)))

def checkR0Fast (n : Nat) (tt : Nat) : Bool :=
  forallPow2 n 0 (fun w => w == 0 || checkW_R0_fast n tt w)

/-- **Soundness of `checkR0Fast`:**
    Whenever `checkR0Fast n tt = true`, `fun x => tt.testBit (vecToNat x)` satisfies `R_t 0`. -/
theorem R_t_zero_of_checkR0Fast (n : Nat) (tt : Nat) (hcheck : checkR0Fast n tt = true) :
    R_t 0 (fun x : Fin n → Bool => tt.testBit (vecToNat x)) := by
  let f : (Fin n → Bool) → Bool := fun x => tt.testBit (vecToNat x)
  apply R_t_zero_of_all_squares
  intro v0 v1 hv0 hv1 hv01
  let w := vecToNat (xorVec v0 v1)
  have hw_lt : w < 2 ^ n := vecToNat_lt (xorVec v0 v1)
  have hw_ne0 : w ≠ 0 := fun h => hv01 ((xorVec_eq_zero_iff v0 v1).mp (vecToNat_inj (h.trans (vecToNat_zeroVec n).symm)))
  -- Pick canonical `u ∈ {vecToNat v0, vecToNat v1}` with `u < u ^^^ w`!
  let u0 := vecToNat v0
  let u1 := vecToNat v1
  have hu0_lt : u0 < 2 ^ n := vecToNat_lt v0
  have hu1_lt : u1 < 2 ^ n := vecToNat_lt v1
  have hu0_ne0 : u0 ≠ 0 := fun h => hv0 (vecToNat_inj (h.trans (vecToNat_zeroVec n).symm))
  have hu1_ne0 : u1 ≠ 0 := fun h => hv1 (vecToNat_inj (h.trans (vecToNat_zeroVec n).symm))
  have hu01_xor : u0 ^^^ w = u1 := by
    have h1 : xorVec v0 (xorVec v0 v1) = v1 := by rw [← xorVec_assoc, xorVec_self, zero_xorVec]
    dsimp only [u0, w, u1]
    rw [← vecToNat_xor, h1]
  have hu10_xor : u1 ^^^ w = u0 := by
    rw [← hu01_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hu0_ne_u1 : u0 ≠ u1 := fun h => hv01 (vecToNat_inj h)
  have hu0_new : u0 ≠ w := fun h => by
    have : u1 = 0 := by rw [← hu01_xor, h, Nat.xor_self]
    exact hu1_ne0 this
  have hu1_new : u1 ≠ w := fun h => by
    have : u0 = 0 := by rw [← hu10_xor, h, Nat.xor_self]
    exact hu0_ne0 this
  have hw_ok : checkW_R0_fast n tt w = true := by
    have hmem := forallPow2_spec n 0 _ hcheck w (Nat.zero_le w) (by simpa using hw_lt)
    simp only [Bool.or_eq_true, beq_iff_eq] at hmem
    rcases hmem with h0 | hok
    · exact absurd h0 hw_ne0
    · exact hok
  -- Extract canonical `u ∈ {u0, u1}` satisfying `u < u ^^^ w`
  let u := if u0 < u1 then u0 else u1
  have hu_lt : u < 2 ^ n := by dsimp [u]; split <;> assumption
  have hu_ne0 : u ≠ 0 := by dsimp [u]; split <;> assumption
  have hu_new : u ≠ w := by dsimp [u]; split <;> assumption
  have hu_can : u < (u ^^^ w) := by
    dsimp [u]
    by_cases hlt : u0 < u1
    · simp only [hlt, ↓reduceIte, hu01_xor]
    · simp only [hlt, ↓reduceIte, hu10_xor]; omega
  unfold checkW_R0_fast at hw_ok
  have hu_ok := forallPow2_spec n 0 _ hw_ok u (Nat.zero_le u) (by simpa using hu_lt)
  have hskip_f : (u == 0 || u == w || !(u < (u ^^^ w))) = false := by
    simp [beq_false_of_ne hu_ne0, beq_false_of_ne hu_new, hu_can]
  simp only [hskip_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.any_eq_true] at hu_ok
  rcases hu_ok with ⟨⟨a, ha_mem, ha_hit⟩, ⟨c, hc_mem, hc_hit⟩⟩
  -- Helper: evaluate the 4 corners of `(natToVec n x0, v0, v1)` in terms of `{x0, x0 ^^^ w, x0 ^^^ u, x0 ^^^ u ^^^ w}`!
  have hcorners : ∀ (x0 : Nat), x0 < 2 ^ n →
      (f (natToVec n x0) = tt.testBit x0 ∧
       f (xorVec (xorVec (natToVec n x0) v0) v1) = tt.testBit (x0 ^^^ w) ∧
       ((f (xorVec (natToVec n x0) v0) = tt.testBit (x0 ^^^ u) ∧
         f (xorVec (natToVec n x0) v1) = tt.testBit (x0 ^^^ u ^^^ w)) ∨
        (f (xorVec (natToVec n x0) v0) = tt.testBit (x0 ^^^ u ^^^ w) ∧
         f (xorVec (natToVec n x0) v1) = tt.testBit (x0 ^^^ u)))) := by
    intro x0 hx0
    have hvx : vecToNat (natToVec n x0) = x0 := vecToNat_natToVec n x0 hx0
    have hdiag : xorVec (xorVec (natToVec n x0) v0) v1 = xorVec (natToVec n x0) (xorVec v0 v1) :=
      xorVec_assoc _ _ _
    refine ⟨by simp [f, hvx], by rw [hdiag]; simp [f, vecToNat_xor, hvx, w], ?_⟩
    by_cases hlt : u0 < u1
    · left
      have hu_eq : u = u0 := by simp [u, hlt]
      have huw_eq : u ^^^ w = u1 := by rw [hu_eq, hu01_xor]
      refine ⟨by simp [f, vecToNat_xor, hvx, hu_eq, u0], ?_⟩
      have h1 : x0 ^^^ u ^^^ w = x0 ^^^ u1 := by rw [Nat.xor_assoc, huw_eq]
      rw [h1]; simp [f, vecToNat_xor, hvx, u1]
    · right
      have hu_eq : u = u1 := by simp [u, hlt]
      have huw_eq : u ^^^ w = u0 := by rw [hu_eq, hu10_xor]
      refine ⟨?_, by simp [f, vecToNat_xor, hvx, hu_eq, u1]⟩
      have h1 : x0 ^^^ u ^^^ w = x0 ^^^ u0 := by rw [Nat.xor_assoc, huw_eq]
      rw [h1]; simp [f, vecToNat_xor, hvx, u0]
  constructor
  · rcases mem_collectPow2_spec n 0 _ c hc_mem with ⟨_, hc_lt, hc_p⟩
    simp only [Nat.zero_add, Bool.and_eq_true, fastBit_eq_testBit] at hc_lt hc_p hc_hit
    refine ⟨natToVec n c, ?_⟩
    change isOddWeight (f (natToVec n c)) (f (xorVec (natToVec n c) v1))
                       (f (xorVec (natToVec n c) v0)) (f (xorVec (xorVec (natToVec n c) v0) v1)) = true
    rcases hcorners c hc_lt with ⟨e0, e3, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ <;>
    · rw [e0, e1, e2, e3]; unfold isOddWeight
      cases h1 : tt.testBit c <;> cases h2 : tt.testBit (c ^^^ w) <;>
        cases h3 : tt.testBit (c ^^^ u) <;> cases h4 : tt.testBit (c ^^^ u ^^^ w) <;>
        simp [h1, h2, h3, h4] at hc_p hc_hit ⊢
  · rcases mem_collectPow2_spec n 0 _ a ha_mem with ⟨_, ha_lt, ha_p⟩
    simp only [Nat.zero_add, Bool.and_eq_true, fastBit_eq_testBit] at ha_lt ha_p ha_hit
    refine ⟨natToVec n a, ?_⟩
    change isParity (f (natToVec n a)) (f (xorVec (natToVec n a) v1))
                    (f (xorVec (natToVec n a) v0)) (f (xorVec (xorVec (natToVec n a) v0) v1)) = true
    rcases hcorners a ha_lt with ⟨e0, e3, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ <;>
    · rw [e0, e1, e2, e3]; unfold isParity
      cases h1 : tt.testBit a <;> cases h2 : tt.testBit (a ^^^ w) <;>
        cases h3 : tt.testBit (a ^^^ u) <;> cases h4 : tt.testBit (a ^^^ u ^^^ w) <;>
        simp [h1, h2, h3, h4] at ha_p ha_hit ⊢

/-- Explicit 128-bit truth table on 7 inputs satisfying full `R_0` (weight 60). -/
def witness7Mask : Nat :=
  0b10111101100110010101000010000001011101011010000111110000000101011100101101100011110110100100100101100101010010011000010011110100

def witness7 (x : Fin 7 → Bool) : Bool :=
  witness7Mask.testBit (vecToNat x)

/-- **Explicit Machine-Verified 7-Input `R_0` Witness (`witness7_R0`):**
    Verified directly in the Lean 4 kernel (zero `native_decide`, zero `sorry`)! -/
theorem witness7_R0 : R_t 0 witness7 := by
  apply R_t_zero_of_checkR0Fast 7 witness7Mask
  decide

/-- **Immediate Unconditional `B₂` Lower Bound on `witness7` (`witness7_sizeGe_12`):**
    By `theorem_I_v8A`, every `B₂` circuit computing `witness7` requires at least `12` gates. -/
theorem witness7_sizeGe_12 : Circuit.SizeGe witness7 12 := by
  simpa using theorem_I_v8A 0 7 (by omega) witness7 witness7_R0

end McspLean
