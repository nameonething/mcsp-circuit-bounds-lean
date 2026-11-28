import McspLean.InvTraceBound

/-!
# Reciprocal Subspace Identities & Single-Spectrum Inverse-Trace Lower Bound (v26 §2)

Zero-dependency Lean 4 formalization of:
1. **Reciprocal subspace identities (`T`, `T_add`, `T_kernel`, `two_off_poles`, `two_all_points`,
   `four_off_poles`):** reducing 2-point (line) and 4-point (plane) reciprocal sums over any
   `GF2Field n` to a single inverse evaluation along the linear map `T_u(x) = x ⊕ u⁻¹ x²`.
2. **Complete single-spectrum flat-sum certificate (`single_spectrum_implies_Rt`,
   `single_spectrum_implies_sizeGe`):** for any `F : GF2Field n`, codimension `j` (`j + 2 ≤ n`),
   and ordinary Walsh-spectrum bound `B` (`∀ ξ ≠ 0, |W(invTrace F, ξ)| ≤ B`), whenever
   `16 * 2^j * (B + 2) < 2^n + 7 * B`, we have `R_t j (invTrace F)` and
   `Circuit.SizeGe (invTrace F) (2 * n + j - 2)` — eliminating the 4-field `BombieriInvTraceBound`
   structure completely.
3. **Concrete 18-bit & Genus-1 Kloosterman Corollaries:**
   - `invTrace_18_sizeGe_38_of_walsh`: `B ≤ 1024` on `gf2_18` implies `R_4` and `C_{B₂} ≥ 38`.
   - `theorem_v26_invTrace_kloosterman_bound`: the single genus-1 elliptic-curve bound
     `|W(invTrace F, ξ)| ≤ 2√(2^n) + 1` (`ξ ≠ 0`) implies `C_{B₂}(invTrace F) ≥ 2n + ⌊n/2⌋ - 7`
     for every `n ≥ 10`.
-/

namespace McspLean.Reciprocal

abbrev Vec (n : Nat) := Fin n → Bool

/-! ### Part 1: Reciprocal Identities on Affine Lines & Planes -/

def T {n : Nat} (F : GF2Field n) (u x : Vec n) : Vec n :=
  xorVec x (F.mul (F.inv u) (F.mul x x))

private theorem shuffle {n : Nat} (a b c d : Vec n) :
    xorVec (xorVec a b) (xorVec c d) = xorVec (xorVec a c) (xorVec b d) := by
  funext i
  have h : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  exact h _ _ _ _

theorem T_add {n : Nat} (F : GF2Field n) (u x y : Vec n) :
    T F u (xorVec x y) = xorVec (T F u x) (T F u y) := by
  simp only [T, F.sq_xor, F.mul_xor]
  exact shuffle _ _ _ _

theorem T_product {n : Nat} (F : GF2Field n) {u : Vec n} (hu : u ≠ zeroVec n) (x : Vec n) :
    T F u x = F.mul (F.inv u) (F.mul x (xorVec x u)) := by
  rw [F.mul_xor, F.mul_xor]
  have h : F.mul (F.inv u) (F.mul x u) = x := by
    rw [F.mul_comm x u, ← F.mul_assoc, F.inv_mul_self hu, F.one_mul]
  rw [h]; exact xorVec_comm _ _

theorem T_zero {n : Nat} (F : GF2Field n) (u : Vec n) : T F u (zeroVec n) = zeroVec n := by
  simp [T, F.mul_zero, xorVec_self]

private theorem inv_unique {n : Nat} (F : GF2Field n) {p b : Vec n} (h : F.mul p b = F.one) :
    b = F.inv p := by
  have hp : p ≠ zeroVec n := by intro hp; rw [hp, F.zero_mul] at h; exact F.one_ne_zero h.symm
  calc
    b = F.mul F.one b := (F.one_mul b).symm
    _ = F.mul (F.mul (F.inv p) p) b := by rw [F.inv_mul_self hp]
    _ = F.mul (F.inv p) (F.mul p b) := F.mul_assoc _ _ _
    _ = F.inv p := by rw [h, F.mul_one]

private theorem pair_unit {n : Nat} (F : GF2Field n) {x u : Vec n}
    (hu : u ≠ zeroVec n) (hx : x ≠ zeroVec n) (hxu : x ≠ u) :
    F.mul (T F u x) (xorVec (F.inv x) (F.inv (xorVec x u))) = F.one := by
  let z := xorVec x u
  have hz : z ≠ zeroVec n := fun h => hxu ((xorVec_eq_zero_iff _ _).mp h)
  have h1 : F.mul (F.mul x z) (F.inv x) = z := by
    rw [F.mul_comm x z, F.mul_assoc, F.mul_inv x hx, F.mul_one]
  have h2 : F.mul (F.mul x z) (F.inv z) = x := by
    rw [F.mul_assoc, F.mul_inv z hz, F.mul_one]
  have hzx : xorVec z x = u := by
    dsimp [z]; rw [xorVec_comm x u, xorVec_cancel_right]
  rw [T_product F hu]
  change F.mul (F.mul (F.inv u) (F.mul x z)) (xorVec (F.inv x) (F.inv z)) = _
  rw [F.mul_assoc, F.mul_xor, h1, h2, hzx, F.inv_mul_self hu]

theorem T_kernel {n : Nat} (F : GF2Field n) {u : Vec n} (hu : u ≠ zeroVec n) (x : Vec n) :
    T F u x = zeroVec n ↔ x = zeroVec n ∨ x = u := by
  constructor
  · intro h
    by_cases hx : x = zeroVec n
    · exact Or.inl hx
    by_cases he : x = u
    · exact Or.inr he
    have contra := pair_unit F hu hx he
    rw [h, F.zero_mul] at contra
    exact False.elim (F.one_ne_zero contra.symm)
  · rintro (rfl | rfl)
    · exact T_zero F _
    · rw [T_product F hu, xorVec_self, F.mul_zero, F.mul_zero]

theorem two_off_poles {n : Nat} (F : GF2Field n) {u x : Vec n}
    (hu : u ≠ zeroVec n) (hx : x ≠ zeroVec n) (hxu : x ≠ u) :
    xorVec (F.inv x) (F.inv (xorVec x u)) = F.inv (T F u x) :=
  inv_unique F (pair_unit F hu hx hxu)

theorem two_all_points {n : Nat} (F : GF2Field n) {u : Vec n} (hu : u ≠ zeroVec n) (x : Vec n) :
    xorVec (F.inv x) (F.inv (xorVec x u)) =
      xorVec (F.inv (T F u x)) (if x = zeroVec n ∨ x = u then F.inv u else zeroVec n) := by
  by_cases hx : x = zeroVec n
  · subst x; simp [F.inv_zero, T_zero, zero_xorVec]
  by_cases hxu : x = u
  · subst x
    have h := (T_kernel F hu u).mpr (Or.inr rfl)
    simp [h, F.inv_zero, xorVec_self, xorVec_zero, zero_xorVec]
  simp [hx, hxu, two_off_poles F hu hx hxu, xorVec_zero]

theorem four_off_poles {n : Nat} (F : GF2Field n) {u v x : Vec n}
    (hu : u ≠ zeroVec n) (hv : v ≠ zeroVec n) (hvu : v ≠ u)
    (hx : x ≠ zeroVec n) (hxu : x ≠ u) (hxv : x ≠ v) (hxuv : x ≠ xorVec u v) :
    xorVec (xorVec (F.inv x) (F.inv (xorVec x u)))
      (xorVec (F.inv (xorVec x v)) (F.inv (xorVec (xorVec x v) u))) =
    F.inv (T F (T F u v) (T F u x)) := by
  have hv' : T F u v ≠ zeroVec n := by
    intro h; rcases (T_kernel F hu v).mp h with h | h <;> contradiction
  have hx' : T F u x ≠ zeroVec n := by
    intro h; rcases (T_kernel F hu x).mp h with h | h <;> contradiction
  have h1 : xorVec x v ≠ zeroVec n := fun h => hxv ((xorVec_eq_zero_iff _ _).mp h)
  have h2 : xorVec x v ≠ u := by
    intro h; apply hxuv; rw [← h, xorVec_cancel_right]
  have h3 : T F u x ≠ T F u v := by
    intro h
    have hzero : T F u (xorVec x v) = zeroVec n := by
      rw [T_add, h, xorVec_self]
    rcases (T_kernel F hu _).mp hzero with hh | hh <;> contradiction
  rw [two_off_poles F hu hx hxu, two_off_poles F hu h1 h2, T_add F u x v]
  exact two_off_poles F hv' hx' h3

/-! ### Part 2: Single-Spectrum Flat-Sum Reductions (v26 §2.2) -/

private theorem listIntSum_boolSign_eq_filter {α : Type} (l : List α) (f : α → Bool) :
    listIntSum l (fun x => boolSign (f x)) = (l.length : Int) - 2 * ((l.filter f).length : Int) := by
  induction l with
  | nil => simp [listIntSum_nil]
  | cons x xs ih =>
    rw [listIntSum_cons, List.length_cons, List.filter_cons, ih]
    cases f x
    · simp only [boolSign_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_add, Int.natCast_one]
      omega
    · simp only [boolSign_true, ↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one]
      omega

/-- Exact zero-frequency vanishing: `walshSum F (invTrace F) 0 = 0` for every `n ≥ 1`. -/
theorem walshSum_invTrace_zero {n : Nat} (hn : 1 ≤ n) (F : GF2Field n) :
    walshSum F (invTrace F) (zeroVec n) = 0 := by
  unfold walshSum
  have hcongr : listIntSum (allAssignments n) (fun x => boolSign (invTrace F x ^^ F.tr (F.mul (zeroVec n) x))) =
      listIntSum (allAssignments n) (fun x => boolSign (invTrace F x)) := by
    apply listIntSum_congr; intro x _
    rw [F.zero_mul, F.tr_zero, bool_xor_false]
  rw [hcongr, listIntSum_boolSign_eq_filter, allAssignments_length n, invTrace_balanced hn F]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv => lhs; rw [h1, Nat.pow_succ]
    omega
  omega

private theorem foldl_add_const_nat {α : Type} (l : List α) (c : Nat) :
    l.foldl (fun acc _ => acc + c) 0 = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, Nat.zero_add, Circuit.foldl_add_shift xs (fun _ => c), ih, List.length_cons,
        Nat.add_mul, Nat.one_mul]
    omega

/-- Flat-sum bound for `invTrace F` on any `m`-dimensional affine flat `φ` (`m ≤ n`) from a single
    bound `B` on all nonzero ordinary Walsh coefficients. -/
theorem flatSum_invTrace_abs_le {m n B : Nat} (hn : 1 ≤ n) (hm : m ≤ n)
    (F : GF2Field n) (φ : AffineEmb m n)
    (hW : ∀ ξ : Vec n, ξ ≠ zeroVec n → (walshSum F (invTrace F) ξ).natAbs ≤ B) :
    2 ^ (n - m) * (listIntSum (allAssignments m) (fun y => boolSign (invTrace F (φ.eval y)))).natAbs ≤
      (2 ^ (n - m) - 1) * B := by
  let Wp := annihilator F φ
  let a0 := φ.eval (zeroVec m)
  have hflat := flat_sum_eq_annihilator_sum hm F φ (invTrace F)
  have hnat : 2 ^ (n - m) * (listIntSum (allAssignments m) (fun y => boolSign (invTrace F (φ.eval y)))).natAbs =
      (listIntSum Wp (fun ξ => boolSign (F.tr (F.mul ξ a0)) * walshSum F (invTrace F) ξ)).natAbs := by
    have h1 := congrArg Int.natAbs hflat
    rw [Int.natAbs_mul] at h1
    have hpow : ((2 ^ (n - m) : Int)).natAbs = 2 ^ (n - m) := by
      have : ((2 ^ (n - m) : Nat) : Int) = (2 ^ (n - m) : Int) := by simp
      rw [← this, Int.natAbs_natCast]
    rwa [hpow] at h1
  rw [hnat]
  have hWp_len : Wp.length = 2 ^ (n - m) := annihilator_length hm F φ
  have hWp_nd : Wp.Nodup := annihilator_nodup F φ
  have hz0_mem : zeroVec n ∈ Wp := zero_mem_annihilator F φ
  rcases list_split_mem (zeroVec n) Wp hz0_mem with ⟨lA, lB, hsplit⟩
  have hnd_sp := (nodup_append_iff lA (zeroVec n :: lB)).mp (hsplit ▸ hWp_nd)
  have hz_notB := (List.nodup_cons.mp hnd_sp.2.1).1
  have hz_notA : zeroVec n ∉ lA := fun h => hnd_sp.2.2 (zeroVec n) h List.mem_cons_self
  let lRest := lA ++ lB
  have hlRest_len : lRest.length = 2 ^ (n - m) - 1 := by
    have h1 : lA.length + (lB.length + 1) = 2 ^ (n - m) := by
      rw [← hWp_len, hsplit, List.length_append, List.length_cons]
    dsimp [lRest]; rw [List.length_append]; omega
  have hlRest_nz : ∀ ξ ∈ lRest, ξ ≠ zeroVec n := by
    intro ξ hξ h0; subst h0
    rcases List.mem_append.mp hξ with hA | hB'
    · exact hz_notA hA
    · exact hz_notB hB'
  have hsum_eq : listIntSum Wp (fun ξ => boolSign (F.tr (F.mul ξ a0)) * walshSum F (invTrace F) ξ) =
      listIntSum lRest (fun ξ => boolSign (F.tr (F.mul ξ a0)) * walshSum F (invTrace F) ξ) := by
    rw [hsplit, listIntSum_append, listIntSum_cons, walshSum_invTrace_zero hn F, Int.mul_zero,
        Int.zero_add, ← listIntSum_append]
  rw [hsum_eq]
  have hle := listIntSum_natAbs_le lRest
      (fun ξ => boolSign (F.tr (F.mul ξ a0)) * walshSum F (invTrace F) ξ)
      (fun _ => B)
      (fun ξ hξ => by
        rw [Int.natAbs_mul, boolSign_natAbs, Nat.one_mul]
        exact hW ξ (hlRest_nz ξ hξ))
  rw [foldl_add_const_nat lRest B, hlRest_len] at hle
  exact hle

/-- If two integer functions on a `Nodup` list disagree on at most one element and differ by at most `C`
    there, their sums differ by at most `C`. -/
private theorem listIntSum_diff_at_most_one {α : Type} (l : List α) (hnd : l.Nodup)
    (f g : α → Int) (C : Nat)
    (huniq : ∀ x y, f x ≠ g x → f y ≠ g y → x = y)
    (hdiff : ∀ x, (f x - g x).natAbs ≤ C) :
    (listIntSum l f - listIntSum l g).natAbs ≤ C := by
  induction l with
  | nil => simp [listIntSum_nil]
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [listIntSum_cons, listIntSum_cons]
    by_cases hfa : f a = g a
    · have hsub : (f a + listIntSum tl f) - (g a + listIntSum tl g) =
          listIntSum tl f - listIntSum tl g := by omega
      rw [hsub]
      exact ih hnd.2
    · have htl : listIntSum tl f = listIntSum tl g := by
        apply listIntSum_congr; intro y hy
        exact Classical.byContradiction (fun hne => hnd.1 ((huniq y a hne hfa) ▸ hy))
      have hsub : (f a + listIntSum tl f) - (g a + listIntSum tl g) = f a - g a := by omega
      rw [hsub]
      exact hdiff a

private theorem boolSign_diff_natAbs_le_two (a b : Bool) : (boolSign a - boolSign b).natAbs ≤ 2 := by
  cases a <;> cases b <;> decide

/-- Insert `false` at coordinate `p : Fin (k + 1)`. -/
private def insertFalse {k : Nat} (p : Fin (k + 1)) (z : Vec k) : Vec (k + 1) :=
  fun r => if h : r = p then false else z (unskipIdx p r h)

private theorem insertFalse_self {k : Nat} (p : Fin (k + 1)) (z : Vec k) :
    insertFalse p z p = false := by
  simp [insertFalse]

private theorem insertFalse_skip {k : Nat} (p : Fin (k + 1)) (z : Vec k) (i : Fin k) :
    insertFalse p z (skipIdx p i) = z i := by
  simp [insertFalse, skipIdx_ne, unskipIdx_skipIdx]

private theorem insertFalse_xor {k : Nat} (p : Fin (k + 1)) (z1 z2 : Vec k) :
    insertFalse p (xorVec z1 z2) = xorVec (insertFalse p z1) (insertFalse p z2) := by
  funext r; unfold insertFalse xorVec
  by_cases h : r = p
  · simp [h]
  · simp [h]

private theorem insertFalse_zero {k : Nat} (p : Fin (k + 1)) :
    insertFalse p (zeroVec k) = zeroVec (k + 1) := by
  funext r; unfold insertFalse zeroVec
  by_cases h : r = p <;> simp [h]

private theorem insertFalse_inj {k : Nat} (p : Fin (k + 1)) {z1 z2 : Vec k}
    (h : insertFalse p z1 = insertFalse p z2) : z1 = z2 := by
  funext i
  have := congrFun h (skipIdx p i)
  rwa [insertFalse_skip, insertFalse_skip] at this

private theorem insertFalse_unit {k : Nat} (p : Fin (k + 1)) (i : Fin k) :
    insertFalse p (unitVec i) = unitVec (skipIdx p i) := by
  funext r; unfold insertFalse unitVec
  by_cases h : r = p
  · rw [h]
    have hne : p ≠ skipIdx p i := (skipIdx_ne p i).symm
    simp [beq_false_of_ne hne]
  · simp only [h, ↓reduceDIte]
    by_cases hr : r = skipIdx p i
    · subst hr; simp [unskipIdx_skipIdx]
    · have hu : unskipIdx p r h ≠ i := fun heq => hr (by rw [← heq, skipIdx_unskipIdx])
      simp [beq_false_of_ne hu, beq_false_of_ne hr]

private theorem nodup_map_inj_rec {α β : Type} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨y, hy, heq⟩ => hnd.1 ((hinj y a heq) ▸ hy), ih hnd.2⟩

/-- Splitting a sum over `𝔽₂^(k+1)` along a nonzero direction `d` with `d p = true` when the summand
    `G` is invariant under `y ↦ y ⊕ d`. -/
private theorem listIntSum_pair_split {k : Nat} (p : Fin (k + 1)) (d : Vec (k + 1))
    (hd : d p = true) (G : Vec (k + 1) → Int)
    (hinv : ∀ y, G (xorVec y d) = G y) :
    listIntSum (allAssignments (k + 1)) G =
      2 * listIntSum (allAssignments k) (fun z => G (insertFalse p z)) := by
  let L0 := (allAssignments k).map (insertFalse p)
  let L1 := (allAssignments k).map (fun z => xorVec (insertFalse p z) d)
  have hL0_nd : L0.Nodup :=
    nodup_map_inj_rec (insertFalse p) (allAssignments k) (nodup_allAssignments k)
      (fun _ _ h => insertFalse_inj p h)
  have hL1_nd : L1.Nodup :=
    nodup_map_inj_rec (fun z => xorVec (insertFalse p z) d) (allAssignments k) (nodup_allAssignments k)
      (fun z1 z2 h => insertFalse_inj p (by
        have := congrArg (fun w => xorVec w d) h
        simpa [xorVec_cancel_right] using this))
  have hdisj : ∀ y, y ∈ L0 → y ∉ L1 := by
    intro y hy0 hy1
    rcases List.mem_map.mp hy0 with ⟨z0, _, rfl⟩
    rcases List.mem_map.mp hy1 with ⟨z1, _, heq⟩
    have hp := congrFun heq p
    simp [xorVec, insertFalse_self, hd] at hp
  have hL_nd : (L0 ++ L1).Nodup := (nodup_append_iff L0 L1).mpr ⟨hL0_nd, hL1_nd, hdisj⟩
  have hcov : ∀ y : Vec (k + 1), y ∈ allAssignments (k + 1) ↔ y ∈ L0 ++ L1 := by
    intro y
    simp only [L0, L1, mem_allAssignments, true_iff, List.mem_append, List.mem_map]
    cases hyp : y p
    · left
      refine ⟨fun i => y (skipIdx p i), trivial, ?_⟩
      funext r; unfold insertFalse
      by_cases h : r = p
      · subst h; simp [hyp]
      · simp [h, skipIdx_unskipIdx]
    · right
      let y' := xorVec y d
      have hy'p : y' p = false := by simp [y', xorVec, hyp, hd]
      refine ⟨fun i => y' (skipIdx p i), trivial, ?_⟩
      have h1 : insertFalse p (fun i => y' (skipIdx p i)) = y' := by
        funext r; unfold insertFalse
        by_cases h : r = p
        · subst h; simp [hy'p]
        · simp [h, skipIdx_unskipIdx]
      rw [h1]; dsimp [y']; exact xorVec_cancel_right y d
  rw [listIntSum_eq_of_nodup_equiv G (allAssignments (k + 1)) (L0 ++ L1)
        (nodup_allAssignments (k + 1)) hL_nd hcov,
      listIntSum_append, listIntSum_map, listIntSum_map]
  have hL1_eq : listIntSum (allAssignments k) (fun z => G (xorVec (insertFalse p z) d)) =
      listIntSum (allAssignments k) (fun z => G (insertFalse p z)) :=
    listIntSum_congr (allAssignments k) _ _ (fun z _ => hinv (insertFalse p z))
  change listIntSum (allAssignments k) (fun z => G (insertFalse p z)) +
         listIntSum (allAssignments k) (fun z => G (xorVec (insertFalse p z) d)) = _
  rw [hL1_eq]; omega

private theorem affineEmb_eval_xor_lin {m n : Nat} (φ : AffineEmb m n) (y d : Vec m) :
    φ.eval (xorVec y d) = xorVec (φ.eval y) (affineLinPart φ d) := by
  have h := affineLinPart_xor φ y d
  unfold affineLinPart at h ⊢
  have h1 := congrArg (fun z => xorVec z (φ.eval (zeroVec m))) h
  rw [xorVec_cancel_right] at h1
  rw [h1, xorVec_comm (xorVec (φ.eval y) (φ.eval (zeroVec m))), xorVec_assoc, xorVec_cancel_right, xorVec_comm]

/-- **Single-Spectrum Line-Shift Flat-Sum Bound:**
    For any `φ : AffineEmb (k + 1) n`, shift `a`, and nonzero direction `d` (`d p = true`),
    setting `u = affineLinPart φ d` and `D = 2^(n - (k + 1))`,
    `D * |flatS(shiftXor2 (invTrace F) a (a ⊕ u))| + B ≤ 2 * D * (B + 2)`. -/
theorem flatSum_shiftXor2_abs_le {k n B : Nat} (hn : 1 ≤ n) (hk : k + 1 ≤ n)
    (F : GF2Field n) (φ : AffineEmb (k + 1) n) (a : Vec n)
    (d : Vec (k + 1)) (p : Fin (k + 1)) (hd : d p = true)
    (hW : ∀ ξ : Vec n, ξ ≠ zeroVec n → (walshSum F (invTrace F) ξ).natAbs ≤ B) :
    let u := affineLinPart φ d
    2 ^ (n - (k + 1)) *
      (listIntSum (allAssignments (k + 1))
        (fun y => boolSign (shiftXor2 (invTrace F) a (xorVec a u) (φ.eval y)))).natAbs + B ≤
      2 * 2 ^ (n - (k + 1)) * (B + 2) := by
  intro u
  have hd_ne0 : d ≠ zeroVec (k + 1) := fun h => by
    have := congrFun h p; simp [zeroVec, hd] at this
  have hu_ne0 : u ≠ zeroVec n := fun h => hd_ne0 ((affineLinPart_eq_zero_iff φ d).mp h)
  let G : Vec (k + 1) → Int := fun y => boolSign (shiftXor2 (invTrace F) a (xorVec a u) (φ.eval y))
  have hG_inv : ∀ y, G (xorVec y d) = G y := by
    intro y; dsimp only [G, shiftXor2]
    rw [affineEmb_eval_xor_lin φ y d]
    have h1 : xorVec (xorVec (φ.eval y) u) a = xorVec (φ.eval y) (xorVec a u) := by
      rw [xorVec_assoc, xorVec_comm u a]
    have h2 : xorVec (xorVec (φ.eval y) u) (xorVec a u) = xorVec (φ.eval y) a := by
      rw [xorVec_comm a u, ← xorVec_assoc, xorVec_cancel_right]
    rw [h1, h2, bool_xor_comm]
  have hsplit := listIntSum_pair_split p d hd G hG_inv
  -- Build the injective affine embedding `φ1 : AffineEmb k n` via `z ↦ T F u (φ(insertFalse p z) ⊕ a)`
  let φ1 : AffineEmb k n := {
    eval := fun z => T F u (xorVec (φ.eval (insertFalse p z)) a)
    affine := fun z1 z2 z3 r => by
      have ha_ins : (fun i => (insertFalse p z1) i ^^ (insertFalse p z2) i ^^ (insertFalse p z3) i) =
          insertFalse p (fun i => z1 i ^^ z2 i ^^ z3 i) := by
        change xorVec (xorVec (insertFalse p z1) (insertFalse p z2)) (insertFalse p z3) =
          insertFalse p (xorVec (xorVec z1 z2) z3)
        rw [insertFalse_xor, insertFalse_xor]
      have hφ : φ.eval (insertFalse p (fun i => z1 i ^^ z2 i ^^ z3 i)) =
          xorVec (xorVec (φ.eval (insertFalse p z1)) (φ.eval (insertFalse p z2)))
                 (φ.eval (insertFalse p z3)) := by
        funext s; rw [← ha_ins]; exact φ.affine _ _ _ s
      have harg : xorVec (φ.eval (insertFalse p (fun i => z1 i ^^ z2 i ^^ z3 i))) a =
          xorVec (xorVec (xorVec (φ.eval (insertFalse p z1)) a)
                         (xorVec (φ.eval (insertFalse p z2)) a))
                 (xorVec (φ.eval (insertFalse p z3)) a) := by
        rw [hφ]
        funext s; unfold xorVec
        cases φ.eval (insertFalse p z1) s <;> cases φ.eval (insertFalse p z2) s <;>
          cases φ.eval (insertFalse p z3) s <;> cases a s <;> rfl
      have hT : T F u (xorVec (φ.eval (insertFalse p (fun i => z1 i ^^ z2 i ^^ z3 i))) a) =
          xorVec (xorVec (T F u (xorVec (φ.eval (insertFalse p z1)) a))
                         (T F u (xorVec (φ.eval (insertFalse p z2)) a)))
                 (T F u (xorVec (φ.eval (insertFalse p z3)) a)) := by
        rw [harg, T_add, T_add]
      exact congrFun hT r
    inj := fun z1 z2 heq => by
      have hzero : T F u (xorVec (φ.eval (insertFalse p z1)) (φ.eval (insertFalse p z2))) = zeroVec n := by
        have hxor : xorVec (xorVec (φ.eval (insertFalse p z1)) a)
                           (xorVec (φ.eval (insertFalse p z2)) a) =
                    xorVec (φ.eval (insertFalse p z1)) (φ.eval (insertFalse p z2)) := by
          funext s; unfold xorVec
          cases φ.eval (insertFalse p z1) s <;> cases φ.eval (insertFalse p z2) s <;> cases a s <;> rfl
        rw [← hxor, T_add, heq, xorVec_self]
      rcases (T_kernel F hu_ne0 _).mp hzero with h0 | hu'
      · exact insertFalse_inj p (φ.inj _ _ ((xorVec_eq_zero_iff _ _).mp h0))
      · exfalso
        have hlin : affineLinPart φ (xorVec (insertFalse p z1) (insertFalse p z2)) = affineLinPart φ d := by
          rw [affineLinPart_xor]
          unfold affineLinPart
          have hcancel : xorVec (xorVec (φ.eval (insertFalse p z1)) (φ.eval (zeroVec (k + 1))))
                                (xorVec (φ.eval (insertFalse p z2)) (φ.eval (zeroVec (k + 1)))) =
                         xorVec (φ.eval (insertFalse p z1)) (φ.eval (insertFalse p z2)) := by
            funext s; unfold xorVec
            cases φ.eval (insertFalse p z1) s <;> cases φ.eval (insertFalse p z2) s <;>
              cases φ.eval (zeroVec (k + 1)) s <;> rfl
          rw [hcancel]; exact hu'
        have hdiff0 : affineLinPart φ (xorVec (xorVec (insertFalse p z1) (insertFalse p z2)) d) = zeroVec n := by
          rw [affineLinPart_xor, hlin, xorVec_self]
        have heqd := (xorVec_eq_zero_iff _ _).mp ((affineLinPart_eq_zero_iff φ _).mp hdiff0)
        have hp := congrFun heqd p
        simp [xorVec, insertFalse_self, hd] at hp
  }
  -- Compare `G (insertFalse p z)` with `boolSign (invTrace F (φ1.eval z))`
  let H1 : Vec k → Int := fun z => boolSign (invTrace F (φ1.eval z))
  have hagree : ∀ z : Vec k, φ1.eval z ≠ zeroVec n → G (insertFalse p z) = H1 z := by
    intro z hz
    have hnot : xorVec (φ.eval (insertFalse p z)) a ≠ zeroVec n ∧
                xorVec (φ.eval (insertFalse p z)) a ≠ u := by
      constructor
      · intro h0; exact hz ((T_kernel F hu_ne0 _).mpr (Or.inl h0))
      · intro hu'; exact hz ((T_kernel F hu_ne0 _).mpr (Or.inr hu'))
    dsimp only [G, H1, shiftXor2, invTrace]
    have hshift : xorVec (φ.eval (insertFalse p z)) (xorVec a u) =
        xorVec (xorVec (φ.eval (insertFalse p z)) a) u := (xorVec_assoc _ _ _).symm
    rw [hshift, ← F.tr_xor, two_off_poles F hu_ne0 hnot.1 hnot.2]
  have hdiff2 : (listIntSum (allAssignments k) (fun z => G (insertFalse p z)) -
                 listIntSum (allAssignments k) H1).natAbs ≤ 2 := by
    apply listIntSum_diff_at_most_one (allAssignments k) (nodup_allAssignments k) _ H1 2
    · intro z1 z2 hne1 hne2
      have hz1 : φ1.eval z1 = zeroVec n := Classical.byContradiction (fun h => hne1 (hagree z1 h))
      have hz2 : φ1.eval z2 = zeroVec n := Classical.byContradiction (fun h => hne2 (hagree z2 h))
      exact φ1.inj z1 z2 (hz1.trans hz2.symm)
    · intro z; exact boolSign_diff_natAbs_le_two _ _
  have hflat1 := flatSum_invTrace_abs_le hn (by omega : k ≤ n) F φ1 hW
  have hpow2 : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
    have h1 : n - k = (n - (k + 1)) + 1 := by omega
    conv => lhs; rw [h1, Nat.pow_succ]
    omega
  rw [hpow2] at hflat1
  -- Triangle inequality: `|flatS| = 2 * |sum_z G| ≤ 2 * |sum_z H1| + 4`
  have htri : (listIntSum (allAssignments k) (fun z => G (insertFalse p z))).natAbs ≤
      (listIntSum (allAssignments k) H1).natAbs + 2 := by
    have h1 := Int.natAbs_add_le
      (listIntSum (allAssignments k) (fun z => G (insertFalse p z)) - listIntSum (allAssignments k) H1)
      (listIntSum (allAssignments k) H1)
    have h2 : (listIntSum (allAssignments k) (fun z => G (insertFalse p z)) - listIntSum (allAssignments k) H1) +
        listIntSum (allAssignments k) H1 = listIntSum (allAssignments k) (fun z => G (insertFalse p z)) := by omega
    rw [h2] at h1; omega
  have hS_le : (listIntSum (allAssignments (k + 1)) G).natAbs ≤
      2 * (listIntSum (allAssignments k) H1).natAbs + 4 := by
    rw [hsplit, Int.natAbs_mul]
    have h2abs : (2 : Int).natAbs = 2 := rfl
    rw [h2abs]; omega
  let D := 2 ^ (n - (k + 1))
  have hD_pos : 1 ≤ D := Nat.pow_pos (by omega)
  have hmul_le : D * (listIntSum (allAssignments (k + 1)) G).natAbs ≤
      D * (2 * (listIntSum (allAssignments k) H1).natAbs + 4) := Nat.mul_le_mul_left D hS_le
  have hmul_rhs : D * (2 * (listIntSum (allAssignments k) H1).natAbs + 4) =
      2 * D * (listIntSum (allAssignments k) H1).natAbs + 4 * D := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm D 2, Nat.mul_comm D 4]
  have hsubB : (2 * D - 1) * B + B = 2 * D * B := by
    rw [Nat.sub_mul, Nat.one_mul]
    have h1 : B ≤ 2 * D * B := by
      have := Nat.mul_le_mul_right B (show 1 ≤ 2 * D by omega)
      simpa using this
    omega
  have hmul_dist : 2 * D * (B + 2) = 2 * D * B + 4 * D := by
    rw [Nat.mul_add]; omega
  change D * (listIntSum (allAssignments (k + 1)) G).natAbs + B ≤ 2 * D * (B + 2)
  change 2 * D * (listIntSum (allAssignments k) H1).natAbs ≤ (2 * D - 1) * B at hflat1
  omega

/-- **Single-Spectrum Plane-Shift Flat-Sum Bound:**
    For any `φ : AffineEmb (k + 2) n` and distinct `i ≠ j : Fin (k + 2)`, setting
    `u = affineLinPart φ (unitVec i)`, `v = affineLinPart φ (unitVec j)`, and `D = 2^(n - (k + 2))`,
    `D * |flatS(shiftXor4 (invTrace F) 0 v u (u ⊕ v))| + B ≤ 4 * D * (B + 2)`. -/
theorem flatSum_shiftXor4_abs_le {k n B : Nat} (hn : 1 ≤ n) (hk : k + 2 ≤ n)
    (F : GF2Field n) (φ : AffineEmb (k + 2) n)
    {i j : Fin (k + 2)} (hij : i ≠ j)
    (hW : ∀ ξ : Vec n, ξ ≠ zeroVec n → (walshSum F (invTrace F) ξ).natAbs ≤ B) :
    let u := affineLinPart φ (unitVec i)
    let v := affineLinPart φ (unitVec j)
    2 ^ (n - (k + 2)) *
      (listIntSum (allAssignments (k + 2))
        (fun y => boolSign (shiftXor4 (invTrace F) (zeroVec n) v u (xorVec u v) (φ.eval y)))).natAbs + B ≤
      4 * 2 ^ (n - (k + 2)) * (B + 2) := by
  intro u v
  have hui_ne0 : unitVec i ≠ zeroVec (k + 2) := fun h => by
    have := congrFun h i; simp [unitVec, zeroVec] at this
  have huj_ne0 : unitVec j ≠ zeroVec (k + 2) := fun h => by
    have := congrFun h j; simp [unitVec, zeroVec] at this
  have huij_ne : unitVec i ≠ unitVec j := fun h => by
    have := congrFun h i; simp [unitVec, beq_false_of_ne hij] at this
  have hu_ne0 : u ≠ zeroVec n := fun h => hui_ne0 ((affineLinPart_eq_zero_iff φ _).mp h)
  have hv_ne0 : v ≠ zeroVec n := fun h => huj_ne0 ((affineLinPart_eq_zero_iff φ _).mp h)
  have hvu_ne : v ≠ u := fun h => by
    have : affineLinPart φ (xorVec (unitVec i) (unitVec j)) = zeroVec n := by
      rw [affineLinPart_xor]
      change xorVec u v = zeroVec n
      rw [h, xorVec_self]
    exact huij_ne ((xorVec_eq_zero_iff _ _).mp ((affineLinPart_eq_zero_iff φ _).mp this))
  have hv'_ne0 : T F u v ≠ zeroVec n := fun h => by
    rcases (T_kernel F hu_ne0 v).mp h with h0 | heq
    · exact hv_ne0 h0
    · exact hvu_ne heq
  let f := invTrace F
  let G : Vec (k + 2) → Int := fun y =>
    boolSign (shiftXor4 f (zeroVec n) v u (xorVec u v) (φ.eval y))
  have hG_xor : ∀ y : Vec (k + 2),
      G y = boolSign (((f (φ.eval y) ^^ f (xorVec (φ.eval y) v)) ^^
                       f (xorVec (φ.eval y) u)) ^^ f (xorVec (xorVec (φ.eval y) u) v)) := by
    intro y; simp [G, shiftXor4, xorVec_zero, xorVec_assoc]
  have hG_inv_i : ∀ y, G (xorVec y (unitVec i)) = G y := by
    intro y
    rw [hG_xor, hG_xor, affineEmb_eval_xor_lin φ y (unitVec i)]
    change boolSign (((f (xorVec (φ.eval y) u) ^^ f (xorVec (xorVec (φ.eval y) u) v)) ^^
                      f (xorVec (xorVec (φ.eval y) u) u)) ^^
                     f (xorVec (xorVec (xorVec (φ.eval y) u) u) v)) = _
    rw [xorVec_cancel_right]
    have hbool : ∀ a b c d : Bool, (((c ^^ d) ^^ a) ^^ b) = (((a ^^ b) ^^ c) ^^ d) := by decide
    rw [hbool]
  have hG_inv_j : ∀ y, G (xorVec y (unitVec j)) = G y := by
    intro y
    rw [hG_xor, hG_xor, affineEmb_eval_xor_lin φ y (unitVec j)]
    change boolSign (((f (xorVec (φ.eval y) v) ^^ f (xorVec (xorVec (φ.eval y) v) v)) ^^
                      f (xorVec (xorVec (φ.eval y) v) u)) ^^
                     f (xorVec (xorVec (xorVec (φ.eval y) v) u) v)) = _
    rw [xorVec_cancel_right]
    have hvu_sw : xorVec (xorVec (φ.eval y) v) u = xorVec (xorVec (φ.eval y) u) v := by
      rw [xorVec_assoc, xorVec_comm v u, ← xorVec_assoc]
    rw [hvu_sw, xorVec_cancel_right]
    have hbool : ∀ a b c d : Bool, (((b ^^ a) ^^ d) ^^ c) = (((a ^^ b) ^^ c) ^^ d) := by decide
    rw [hbool]
  -- Split twice using `listIntSum_pair_split` along `i` then `j' = unskipIdx i j`!
  let j' : Fin (k + 1) := unskipIdx i j hij.symm
  have hj'_skip : skipIdx i j' = j := skipIdx_unskipIdx i j hij.symm
  have hui_i : unitVec i i = true := by simp [unitVec]
  have huj'_j' : unitVec j' j' = true := by simp [unitVec]
  have hsplit1 := listIntSum_pair_split i (unitVec i) hui_i G hG_inv_i
  have hG1_inv : ∀ w : Vec (k + 1), G (insertFalse i (xorVec w (unitVec j'))) = G (insertFalse i w) := by
    intro w
    rw [insertFalse_xor, insertFalse_unit, hj'_skip]
    exact hG_inv_j (insertFalse i w)
  have hsplit2 := listIntSum_pair_split j' (unitVec j') huj'_j' (fun w => G (insertFalse i w)) hG1_inv
  let ins2 : Vec k → Vec (k + 2) := fun z => insertFalse i (insertFalse j' z)
  have hsplit4 : listIntSum (allAssignments (k + 2)) G =
      4 * listIntSum (allAssignments k) (fun z => G (ins2 z)) := by
    dsimp only [ins2]; rw [hsplit1, hsplit2]; omega
  have hins2_i : ∀ z, ins2 z i = false := fun z => insertFalse_self i _
  have hins2_j : ∀ z, ins2 z j = false := fun z => by
    dsimp only [ins2]; rw [← hj'_skip, insertFalse_skip, insertFalse_self]
  have hins2_xor : ∀ z1 z2, ins2 (xorVec z1 z2) = xorVec (ins2 z1) (ins2 z2) := fun z1 z2 => by
    dsimp only [ins2]; rw [insertFalse_xor, insertFalse_xor]
  have hins2_inj : ∀ {z1 z2}, ins2 z1 = ins2 z2 → z1 = z2 := fun h =>
    insertFalse_inj j' (insertFalse_inj i h)
  -- Build injective affine embedding `φ2 : AffineEmb k n` via `z ↦ T F (T F u v) (T F u (φ (ins2 z)))`
  let φ2 : AffineEmb k n := {
    eval := fun z => T F (T F u v) (T F u (φ.eval (ins2 z)))
    affine := fun z1 z2 z3 r => by
      have ha_ins : (fun t => (ins2 z1) t ^^ (ins2 z2) t ^^ (ins2 z3) t) =
          ins2 (fun t => z1 t ^^ z2 t ^^ z3 t) := by
        change xorVec (xorVec (ins2 z1) (ins2 z2)) (ins2 z3) = ins2 (xorVec (xorVec z1 z2) z3)
        rw [hins2_xor, hins2_xor]
      have hφ : φ.eval (ins2 (fun t => z1 t ^^ z2 t ^^ z3 t)) =
          xorVec (xorVec (φ.eval (ins2 z1)) (φ.eval (ins2 z2))) (φ.eval (ins2 z3)) := by
        funext s; rw [← ha_ins]; exact φ.affine _ _ _ s
      have hT : T F (T F u v) (T F u (φ.eval (ins2 (fun t => z1 t ^^ z2 t ^^ z3 t)))) =
          xorVec (xorVec (T F (T F u v) (T F u (φ.eval (ins2 z1))))
                         (T F (T F u v) (T F u (φ.eval (ins2 z2)))))
                 (T F (T F u v) (T F u (φ.eval (ins2 z3)))) := by
        rw [hφ, T_add, T_add, T_add, T_add]
      exact congrFun hT r
    inj := fun z1 z2 heq => by
      have hzero2 : T F (T F u v) (T F u (xorVec (φ.eval (ins2 z1)) (φ.eval (ins2 z2)))) = zeroVec n := by
        rw [T_add, T_add, heq, xorVec_self]
      have hlin_eq : ∀ d : Vec (k + 2),
          xorVec (φ.eval (ins2 z1)) (φ.eval (ins2 z2)) = affineLinPart φ d →
          xorVec (ins2 z1) (ins2 z2) = d := by
        intro d hdeq
        have hlin : affineLinPart φ (xorVec (ins2 z1) (ins2 z2)) = affineLinPart φ d := by
          rw [affineLinPart_xor]; unfold affineLinPart
          have hcancel : xorVec (xorVec (φ.eval (ins2 z1)) (φ.eval (zeroVec (k + 2))))
                                (xorVec (φ.eval (ins2 z2)) (φ.eval (zeroVec (k + 2)))) =
                         xorVec (φ.eval (ins2 z1)) (φ.eval (ins2 z2)) := by
            funext s; unfold xorVec
            cases φ.eval (ins2 z1) s <;> cases φ.eval (ins2 z2) s <;>
              cases φ.eval (zeroVec (k + 2)) s <;> rfl
          rw [hcancel]; exact hdeq
        have hdiff0 : affineLinPart φ (xorVec (xorVec (ins2 z1) (ins2 z2)) d) = zeroVec n := by
          rw [affineLinPart_xor, hlin, xorVec_self]
        exact (xorVec_eq_zero_iff _ _).mp ((affineLinPart_eq_zero_iff φ _).mp hdiff0)
      rcases (T_kernel F hv'_ne0 _).mp hzero2 with h1 | h1
      · rcases (T_kernel F hu_ne0 _).mp h1 with h0 | hu'
        · exact hins2_inj (φ.inj _ _ ((xorVec_eq_zero_iff _ _).mp h0))
        · exfalso
          have hd := hlin_eq (unitVec i) hu'
          have hi := congrFun hd i
          simp [xorVec, hins2_i, unitVec] at hi
      · have hzero1 : T F u (xorVec (xorVec (φ.eval (ins2 z1)) (φ.eval (ins2 z2))) v) = zeroVec n := by
          rw [T_add, h1, xorVec_self]
        rcases (T_kernel F hu_ne0 _).mp hzero1 with hv' | huv'
        · exfalso
          have hv_eq : xorVec (φ.eval (ins2 z1)) (φ.eval (ins2 z2)) = v :=
            (xorVec_eq_zero_iff _ _).mp hv'
          have hd := hlin_eq (unitVec j) hv_eq
          have hj := congrFun hd j
          simp [xorVec, hins2_j, unitVec] at hj
        · exfalso
          have huv_eq : xorVec (φ.eval (ins2 z1)) (φ.eval (ins2 z2)) = xorVec u v := by
            have := congrArg (fun w => xorVec w v) huv'
            simpa [xorVec_cancel_right] using this
          have huv_lin : xorVec u v = affineLinPart φ (xorVec (unitVec i) (unitVec j)) :=
            (affineLinPart_xor φ (unitVec i) (unitVec j)).symm
          have hd := hlin_eq (xorVec (unitVec i) (unitVec j)) (huv_eq.trans huv_lin)
          have hi := congrFun hd i
          simp [xorVec, hins2_i, unitVec, beq_false_of_ne hij] at hi
  }
  -- Compare `G (ins2 z)` with `boolSign (invTrace F (φ2.eval z))`
  let H2 : Vec k → Int := fun z => boolSign (invTrace F (φ2.eval z))
  have hagree : ∀ z : Vec k, φ2.eval z ≠ zeroVec n → G (ins2 z) = H2 z := by
    intro z hz
    let x := φ.eval (ins2 z)
    have hx_ne0 : x ≠ zeroVec n := fun h0 => hz (by
      change T F (T F u v) (T F u x) = zeroVec n
      rw [h0, T_zero, T_zero])
    have hxu : x ≠ u := fun heq => hz (by
      change T F (T F u v) (T F u x) = zeroVec n
      rw [heq, (T_kernel F hu_ne0 u).mpr (Or.inr rfl), T_zero])
    have hxv : x ≠ v := fun heq => hz (by
      change T F (T F u v) (T F u x) = zeroVec n
      rw [heq, (T_kernel F hv'_ne0 _).mpr (Or.inr rfl)])
    have hxuv : x ≠ xorVec u v := fun heq => hz (by
      change T F (T F u v) (T F u x) = zeroVec n
      rw [heq, T_add, (T_kernel F hu_ne0 u).mpr (Or.inr rfl), zero_xorVec,
          (T_kernel F hv'_ne0 _).mpr (Or.inr rfl)])
    rw [hG_xor]
    dsimp only [H2, f, invTrace]
    have hfour := four_off_poles F hu_ne0 hv_ne0 hvu_ne hx_ne0 hxu hxv hxuv
    have htr := congrArg F.tr hfour
    rw [F.tr_xor, F.tr_xor, F.tr_xor] at htr
    have hcomm : xorVec (xorVec x v) u = xorVec (xorVec x u) v := by
      rw [xorVec_assoc, xorVec_comm v u, ← xorVec_assoc]
    rw [hcomm] at htr
    have hbool : ∀ a b c d : Bool, (((a ^^ b) ^^ c) ^^ d) = ((a ^^ c) ^^ (b ^^ d)) := by decide
    change boolSign (((F.tr (F.inv x) ^^ F.tr (F.inv (xorVec x v))) ^^
                      F.tr (F.inv (xorVec x u))) ^^
                     F.tr (F.inv (xorVec (xorVec x u) v))) =
           boolSign (F.tr (F.inv (T F (T F u v) (T F u x))))
    rw [hbool, htr]
  have hdiff2 : (listIntSum (allAssignments k) (fun z => G (ins2 z)) -
                 listIntSum (allAssignments k) H2).natAbs ≤ 2 := by
    apply listIntSum_diff_at_most_one (allAssignments k) (nodup_allAssignments k) _ H2 2
    · intro z1 z2 hne1 hne2
      have hz1 : φ2.eval z1 = zeroVec n := Classical.byContradiction (fun h => hne1 (hagree z1 h))
      have hz2 : φ2.eval z2 = zeroVec n := Classical.byContradiction (fun h => hne2 (hagree z2 h))
      exact φ2.inj z1 z2 (hz1.trans hz2.symm)
    · intro z; exact boolSign_diff_natAbs_le_two _ _
  have hflat2 := flatSum_invTrace_abs_le hn (by omega : k ≤ n) F φ2 hW
  have hpow4 : 2 ^ (n - k) = 4 * 2 ^ (n - (k + 2)) := by
    have h1 : n - k = (n - (k + 2)) + 2 := by omega
    conv => lhs; rw [h1, Nat.pow_add]
    have h4 : (2 : Nat) ^ 2 = 4 := rfl
    rw [h4, Nat.mul_comm]
  rw [hpow4] at hflat2
  have htri : (listIntSum (allAssignments k) (fun z => G (ins2 z))).natAbs ≤
      (listIntSum (allAssignments k) H2).natAbs + 2 := by
    have h1 := Int.natAbs_add_le
      (listIntSum (allAssignments k) (fun z => G (ins2 z)) - listIntSum (allAssignments k) H2)
      (listIntSum (allAssignments k) H2)
    have h2 : (listIntSum (allAssignments k) (fun z => G (ins2 z)) - listIntSum (allAssignments k) H2) +
        listIntSum (allAssignments k) H2 = listIntSum (allAssignments k) (fun z => G (ins2 z)) := by omega
    rw [h2] at h1; omega
  have hS_le : (listIntSum (allAssignments (k + 2)) G).natAbs ≤
      4 * (listIntSum (allAssignments k) H2).natAbs + 8 := by
    rw [hsplit4, Int.natAbs_mul]
    have h4abs : (4 : Int).natAbs = 4 := rfl
    rw [h4abs]; omega
  let D := 2 ^ (n - (k + 2))
  have hD_pos : 1 ≤ D := Nat.pow_pos (by omega)
  have hmul_le : D * (listIntSum (allAssignments (k + 2)) G).natAbs ≤
      D * (4 * (listIntSum (allAssignments k) H2).natAbs + 8) := Nat.mul_le_mul_left D hS_le
  have hmul_rhs : D * (4 * (listIntSum (allAssignments k) H2).natAbs + 8) =
      4 * D * (listIntSum (allAssignments k) H2).natAbs + 8 * D := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm D 4, Nat.mul_comm D 8]
  have hsubB : (4 * D - 1) * B + B = 4 * D * B := by
    rw [Nat.sub_mul, Nat.one_mul]
    have h1 : B ≤ 4 * D * B := by
      have := Nat.mul_le_mul_right B (show 1 ≤ 4 * D by omega)
      simpa using this
    omega
  have hmul_dist : 4 * D * (B + 2) = 4 * D * B + 8 * D := by
    rw [Nat.mul_add]; omega
  change D * (listIntSum (allAssignments (k + 2)) G).natAbs + B ≤ 4 * D * (B + 2)
  change 4 * D * (listIntSum (allAssignments k) H2).natAbs ≤ (4 * D - 1) * B at hflat2
  omega

/-! ### Part 3: Main Single-Spectrum `R_t`, Concrete 18-Bit, & Genus-1 Kloosterman Theorems -/

/-- **Single-Spectrum `R_j` Certificate Theorem (v26 §2.2):**
    Given ANY finite field `F : GF2Field n`, codimension `j` (`j + 2 ≤ n`), and single bound `B`
    on all nonzero ordinary Walsh coefficients of `invTrace F`, whenever
    `16 * 2^j * (B + 2) < 2^n + 7 * B`, full affine `R_t j (invTrace F)` holds. -/
theorem single_spectrum_implies_Rt {n j B : Nat} (hj : j + 2 ≤ n) (F : GF2Field n)
    (hW : ∀ ξ : Vec n, ξ ≠ zeroVec n → (walshSum F (invTrace F) ξ).natAbs ≤ B)
    (hmargin : 16 * 2 ^ j * (B + 2) < 2 ^ n + 7 * B) :
    R_t j (invTrace F) := by
  intro m hm φ i jIdx hij
  have hm_le : m ≤ n := φ.le_dim
  have hm2 : 2 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  let codim := n - m
  have hcodim_le : codim ≤ j := by omega
  let D := 2 ^ codim
  have hD_pos : 1 ≤ D := Nat.pow_pos (by omega)
  have hD_le : D ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hcodim_le
  -- Re-index `m` as `k + 2` cleanly for `flatSum_shiftXor2_abs_le` and `flatSum_shiftXor4_abs_le`
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  let f := invTrace F
  let u := affineLinPart φ (unitVec i)
  let v := affineLinPart φ (unitVec jIdx)
  let uv := xorVec u v
  let z0 := zeroVec n
  let g1 := shiftXor2 f z0 uv
  let g2 := shiftXor2 f v u
  let g3 := shiftXor2 f z0 v
  let g4 := shiftXor2 f v uv
  let g5 := shiftXor2 f z0 u
  let g6 := shiftXor2 f u uv
  let g7 := shiftXor4 f z0 v u uv
  let flatS (g : Vec n → Bool) : Int :=
    listIntSum (allAssignments (k + 2)) (fun y => boolSign (g (φ.eval y)))
  -- Apply the 6 line bounds and 1 plane bound!
  have h_uv_lin : affineLinPart φ (xorVec (unitVec i) (unitVec jIdx)) = uv :=
    affineLinPart_xor φ (unitVec i) (unitVec jIdx)
  have h_eij_i : xorVec (unitVec i) (unitVec jIdx) i = true := by
    simp [xorVec, unitVec, beq_false_of_ne hij]
  have h_ei_i : unitVec i i = true := by simp [unitVec]
  have h_ej_j : unitVec jIdx jIdx = true := by simp [unitVec]
  have hb1 : D * (flatS g1).natAbs + B ≤ 2 * D * (B + 2) := by
    have h := flatSum_shiftXor2_abs_le (k := k + 1) hn1 hm_le F φ z0
      (xorVec (unitVec i) (unitVec jIdx)) i h_eij_i hW
    simpa [D, codim, flatS, g1, f, z0, h_uv_lin, zero_xorVec] using h
  have hb2 : D * (flatS g2).natAbs + B ≤ 2 * D * (B + 2) := by
    have h := flatSum_shiftXor2_abs_le (k := k + 1) hn1 hm_le F φ v
      (xorVec (unitVec i) (unitVec jIdx)) i h_eij_i hW
    have hvuv : xorVec v uv = u := by
      dsimp only [uv]; rw [xorVec_comm u v, ← xorVec_assoc, xorVec_self, zero_xorVec]
    simpa [D, codim, flatS, g2, f, h_uv_lin, hvuv] using h
  have hb3 : D * (flatS g3).natAbs + B ≤ 2 * D * (B + 2) := by
    have h := flatSum_shiftXor2_abs_le (k := k + 1) hn1 hm_le F φ z0 (unitVec jIdx) jIdx h_ej_j hW
    simpa [D, codim, flatS, g3, f, z0, v, zero_xorVec] using h
  have hb4 : D * (flatS g4).natAbs + B ≤ 2 * D * (B + 2) := by
    have h := flatSum_shiftXor2_abs_le (k := k + 1) hn1 hm_le F φ v (unitVec i) i h_ei_i hW
    have hvu : xorVec v u = uv := xorVec_comm v u
    simpa [D, codim, flatS, g4, f, u, hvu] using h
  have hb5 : D * (flatS g5).natAbs + B ≤ 2 * D * (B + 2) := by
    have h := flatSum_shiftXor2_abs_le (k := k + 1) hn1 hm_le F φ z0 (unitVec i) i h_ei_i hW
    simpa [D, codim, flatS, g5, f, z0, u, zero_xorVec] using h
  have hb6 : D * (flatS g6).natAbs + B ≤ 2 * D * (B + 2) := by
    have h := flatSum_shiftXor2_abs_le (k := k + 1) hn1 hm_le F φ u (unitVec jIdx) jIdx h_ej_j hW
    simpa [D, codim, flatS, g6, f, v, uv] using h
  have hb7 : D * (flatS g7).natAbs + B ≤ 4 * D * (B + 2) := by
    have h := flatSum_shiftXor4_abs_le hn1 hm_le F φ hij hW
    simpa [D, codim, flatS, g7, f, u, v, uv] using h
  have h16_le : 16 * D * (B + 2) ≤ 16 * 2 ^ j * (B + 2) :=
    Nat.mul_le_mul_right (B + 2) (Nat.mul_le_mul_left 16 hD_le)
  have hsum_nat :
      D * ((flatS g1).natAbs + (flatS g2).natAbs + (flatS g3).natAbs +
           (flatS g4).natAbs + (flatS g5).natAbs + (flatS g6).natAbs +
           (flatS g7).natAbs) < 2 ^ n := by
    have hdist : D * ((flatS g1).natAbs + (flatS g2).natAbs + (flatS g3).natAbs +
           (flatS g4).natAbs + (flatS g5).natAbs + (flatS g6).natAbs + (flatS g7).natAbs) =
        D * (flatS g1).natAbs + D * (flatS g2).natAbs + D * (flatS g3).natAbs +
        D * (flatS g4).natAbs + D * (flatS g5).natAbs + D * (flatS g6).natAbs +
        D * (flatS g7).natAbs := by
      simp only [Nat.mul_add]
    have h16sum : 2 * D * (B + 2) + 2 * D * (B + 2) + 2 * D * (B + 2) +
        2 * D * (B + 2) + 2 * D * (B + 2) + 2 * D * (B + 2) + 4 * D * (B + 2) =
        16 * D * (B + 2) := by
      have : ∀ x : Nat, 2 * x + 2 * x + 2 * x + 2 * x + 2 * x + 2 * x + 4 * x = 16 * x := fun x => by omega
      simpa [Nat.mul_assoc] using this (D * (B + 2))
    omega
  have hDn : D * 2 ^ (k + 2) = 2 ^ n := by
    dsimp only [D, codim]; rw [← Nat.pow_add]; congr 1; omega
  have hsum7_lt :
      (flatS g1).natAbs + (flatS g2).natAbs + (flatS g3).natAbs +
      (flatS g4).natAbs + (flatS g5).natAbs + (flatS g6).natAbs +
      (flatS g7).natAbs < 2 ^ (k + 2) := by
    rw [← hDn] at hsum_nat
    exact Nat.lt_of_mul_lt_mul_left hsum_nat
  have hg_eval : ∀ x : Vec n,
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
  have hnatAbs_ge : ∀ z : Int, -(z.natAbs : Int) ≤ z := fun z => by omega
  have hnatAbs_le : ∀ z : Int, z ≤ (z.natAbs : Int) := fun z => by omega
  have h2m_cast : ((2 ^ (k + 2) : Nat) : Int) = (2 ^ (k + 2) : Int) := by simp
  constructor
  · -- Odd-weight square witness
    let oddSum := listIntSum (allAssignments (k + 2)) (fun y =>
      if isOddWeight (f (φ.eval (set2 y i jIdx false false))) (f (φ.eval (set2 y i jIdx false true)))
                     (f (φ.eval (set2 y i jIdx true false)))  (f (φ.eval (set2 y i jIdx true true)))
      then (2 : Int) else 0)
    have hodd_eq : oddSum = (2 ^ (k + 2) : Int) - flatS g7 := by
      unfold oddSum flatS
      have hcongr : listIntSum (allAssignments (k + 2)) (fun y =>
          if isOddWeight (f (φ.eval (set2 y i jIdx false false))) (f (φ.eval (set2 y i jIdx false true)))
                         (f (φ.eval (set2 y i jIdx true false)))  (f (φ.eval (set2 y i jIdx true true)))
          then (2 : Int) else 0) =
          listIntSum (allAssignments (k + 2)) (fun y => 1 - boolSign (g7 (φ.eval y))) := by
        apply listIntSum_congr; intro y _
        rw [(set2_as_klein4 φ y hij f).2, two_isOddWeight_eq, (hg_eval (φ.eval y)).2.2.2.2.2.2]
      rw [hcongr, listIntSum_sub, listIntSum_const, Int.mul_one, allAssignments_length (k + 2)]
      simp
    have hodd_pos : 0 < oddSum := by
      have h7 := hnatAbs_le (flatS g7)
      omega
    rcases listIntSum_pos_exists _ _ hodd_pos with ⟨y, _, hy⟩
    refine ⟨y, ?_⟩
    cases h : isOddWeight (f (φ.eval (set2 y i jIdx false false))) (f (φ.eval (set2 y i jIdx false true)))
                          (f (φ.eval (set2 y i jIdx true false)))  (f (φ.eval (set2 y i jIdx true true)))
    · simp [h] at hy
    · rfl
  · -- Parity square witness
    let parSum := listIntSum (allAssignments (k + 2)) (fun y =>
      if isParity (f (φ.eval (set2 y i jIdx false false))) (f (φ.eval (set2 y i jIdx false true)))
                  (f (φ.eval (set2 y i jIdx true false)))  (f (φ.eval (set2 y i jIdx true true)))
      then (8 : Int) else 0)
    have hpar_eq : parSum = (2 ^ (k + 2) : Int) + flatS g1 + flatS g2
        - flatS g3 - flatS g4 - flatS g5 - flatS g6 + flatS g7 := by
      unfold parSum flatS
      have hcongr : listIntSum (allAssignments (k + 2)) (fun y =>
          if isParity (f (φ.eval (set2 y i jIdx false false))) (f (φ.eval (set2 y i jIdx false true)))
                      (f (φ.eval (set2 y i jIdx true false)))  (f (φ.eval (set2 y i jIdx true true)))
          then (8 : Int) else 0) =
          listIntSum (allAssignments (k + 2)) (fun y =>
            1 + boolSign (g1 (φ.eval y)) + boolSign (g2 (φ.eval y))
              - boolSign (g3 (φ.eval y)) - boolSign (g4 (φ.eval y))
              - boolSign (g5 (φ.eval y)) - boolSign (g6 (φ.eval y))
              + boolSign (g7 (φ.eval y))) := by
        apply listIntSum_congr; intro y _
        rcases hg_eval (φ.eval y) with ⟨e1, e2, e3, e4, e5, e6, e7⟩
        rw [(set2_as_klein4 φ y hij f).1, eight_isParity_eq, e1, e2, e3, e4, e5, e6, e7]
      rw [hcongr, listIntSum_add, listIntSum_sub, listIntSum_sub, listIntSum_sub,
          listIntSum_sub, listIntSum_add, listIntSum_add, listIntSum_const, Int.mul_one,
          allAssignments_length (k + 2)]
      simp
    have hpar_pos : 0 < parSum := by
      have h1 := hnatAbs_ge (flatS g1)
      have h2 := hnatAbs_ge (flatS g2)
      have h3 := hnatAbs_le (flatS g3)
      have h4 := hnatAbs_le (flatS g4)
      have h5 := hnatAbs_le (flatS g5)
      have h6 := hnatAbs_le (flatS g6)
      have h7 := hnatAbs_ge (flatS g7)
      omega
    rcases listIntSum_pos_exists _ _ hpar_pos with ⟨y, _, hy⟩
    refine ⟨y, ?_⟩
    cases h : isParity (f (φ.eval (set2 y i jIdx false false))) (f (φ.eval (set2 y i jIdx false true)))
                       (f (φ.eval (set2 y i jIdx true false)))  (f (φ.eval (set2 y i jIdx true true)))
    · simp [h] at hy
    · rfl

/-- **Single-Spectrum Full-$B_2$ Circuit Lower Bound (v26 §2.2):** -/
theorem single_spectrum_implies_sizeGe {n j B : Nat} (hj : j + 2 ≤ n) (F : GF2Field n)
    (hW : ∀ ξ : Vec n, ξ ≠ zeroVec n → (walshSum F (invTrace F) ξ).natAbs ≤ B)
    (hmargin : 16 * 2 ^ j * (B + 2) < 2 ^ n + 7 * B) :
    Circuit.SizeGe (invTrace F) (2 * n + j - 2) :=
  theorem_I_v8A j n hj (invTrace F) (single_spectrum_implies_Rt hj F hW hmargin)

/-- **Concrete 18-Input Single-Spectrum Lower Bound (v26 §2.3):**
    The single Walsh-spectrum bound `|W(invTrace gf2_18, ξ)| ≤ 1024` (`ξ ≠ 0`) implies
    `R_4` and `C_{B₂}(invTrace gf2_18) ≥ 38`, with strict margin `262,144 > 255,488`. -/
theorem invTrace_18_sizeGe_38_of_walsh
    (hW : ∀ ξ : Vec 18, ξ ≠ zeroVec 18 → (walshSum gf2_18 (invTrace gf2_18) ξ).natAbs ≤ 1024) :
    R_t 4 (invTrace gf2_18) ∧ Circuit.SizeGe (invTrace gf2_18) 38 := by
  have hmargin : 16 * 2 ^ 4 * (1024 + 2) < 2 ^ 18 + 7 * 1024 := by decide
  have hR4 : R_t 4 (invTrace gf2_18) := single_spectrum_implies_Rt (by omega) gf2_18 hW hmargin
  exact ⟨hR4, theorem_I_v8A 4 18 (by omega) (invTrace gf2_18) hR4⟩

/-- **Genus-1 Kloosterman / Elliptic-Curve Family Bound (v26 §2.4):**
    For every `n ≥ 10`, the single Hasse elliptic-curve bound `|W(invTrace F, ξ)| ≤ 2√(2^n) + 1`
    (`ξ ≠ 0`) implies `R_{⌊n/2⌋ - 5}` and `C_{B₂}(invTrace F) ≥ 2n + ⌊n/2⌋ - 7`, replacing the
    4-field Artin–Schreier `BombieriInvTraceBound` by one genus-1 estimate. -/
theorem theorem_v26_invTrace_kloosterman_bound {n : Nat} (hn : 10 ≤ n) (F : GF2Field n)
    (hK : ∀ ξ : Vec n, ξ ≠ zeroVec n →
      absLeSqrtPlus (walshSum F (invTrace F) ξ) 2 1 (2 ^ n)) :
    R_t (n / 2 - 5) (invTrace F) ∧ Circuit.SizeGe (invTrace F) (2 * n + n / 2 - 7) := by
  let Q := 2 ^ n
  let s := Nat.sqrt (4 * Q)
  let B := s + 1
  have hs_sq : s * s ≤ 4 * Q := Nat.sqrt_le (4 * Q)
  have hs_lt : 4 * Q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (4 * Q)
  have hle_s : ∀ a : Nat, a * a ≤ 4 * Q → a ≤ s := fun a ha =>
    Classical.byContradiction (fun hgt => by
      have h1 : s + 1 ≤ a := by omega
      have h2 := Nat.mul_le_mul h1 h1
      omega)
  have hW : ∀ ξ : Vec n, ξ ≠ zeroVec n → (walshSum F (invTrace F) ξ).natAbs ≤ B := by
    intro ξ hξ
    have h1 := hK ξ hξ
    unfold absLeSqrtPlus at h1
    have h2 : (walshSum F (invTrace F) ξ).natAbs - 1 ≤ s :=
      hle_s _ (by simpa [Nat.pow_two, Q] using h1)
    omega
  let j := n / 2 - 5
  let D := 2 ^ j
  have hD_pos : 1 ≤ D := Nat.pow_pos (by omega)
  have hDQ : 1024 * D ^ 2 ≤ Q := by
    have hpow : 1024 * (2 ^ j) ^ 2 = 2 ^ (10 + 2 * j) := by
      have h10 : (1024 : Nat) = 2 ^ 10 := by decide
      rw [h10, Nat.pow_two, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    rw [hpow]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  -- Show `16 * D * (s + 3) < Q + 7 * (s + 1)` via pure `Nat` arithmetic!
  have h16Ds : 16 * D * s ≤ Q := by
    have hsq : (16 * D * s) * (16 * D * s) ≤ Q * Q := by
      have hl : (16 * D * s) * (16 * D * s) = 256 * D ^ 2 * (s * s) := by
        simp only [Nat.pow_two]
        have : ∀ a b c : Nat, (16 * a * b) * (16 * a * b) = 256 * (a * a) * (b * b) := by
          intro a b c
          calc (16 * a * b) * (16 * a * b)
              = 16 * a * (b * (16 * a * b)) := by rw [Nat.mul_assoc]
            _ = 16 * a * (16 * a * (b * b)) := by
                congr 1
                calc b * (16 * a * b) = (b * (16 * a)) * b := (Nat.mul_assoc _ _ _).symm
                  _ = ((16 * a) * b) * b := by rw [Nat.mul_comm b (16 * a)]
                  _ = 16 * a * (b * b) := Nat.mul_assoc _ _ _
            _ = (16 * a * (16 * a)) * (b * b) := (Nat.mul_assoc _ _ _).symm
            _ = 256 * (a * a) * (b * b) := by
                congr 1
                calc 16 * a * (16 * a) = 16 * (a * (16 * a)) := Nat.mul_assoc _ _ _
                  _ = 16 * ((a * 16) * a) := by rw [Nat.mul_assoc]
                  _ = 16 * ((16 * a) * a) := by rw [Nat.mul_comm a 16]
                  _ = 16 * (16 * (a * a)) := by rw [Nat.mul_assoc]
                  _ = 256 * (a * a) := by rw [← Nat.mul_assoc]
        exact this D s 0
      rw [hl]
      have h1 := Nat.mul_le_mul_left (256 * D ^ 2) hs_sq
      have h2 : 256 * D ^ 2 * (4 * Q) = (1024 * D ^ 2) * Q := by
        calc 256 * D ^ 2 * (4 * Q) = (256 * D ^ 2 * 4) * Q := (Nat.mul_assoc _ _ _).symm
          _ = (256 * 4 * D ^ 2) * Q := by rw [Nat.mul_assoc 256, Nat.mul_comm (D ^ 2) 4, ← Nat.mul_assoc]
          _ = (1024 * D ^ 2) * Q := rfl
      rw [h2] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul_right Q hDQ)
    exact Classical.byContradiction (fun hgt => by
      have hlt : Q < 16 * D * s := by omega
      have hmul := Nat.mul_lt_mul'' hlt hlt
      omega)
  -- Also `64 * D ≤ s` because `(64 * D)^2 = 4096 * D^2 ≤ 4 * Q`, so `64 * D ≤ s`!
  have h64D : 64 * D ≤ s := by
    have h4096 : (64 * D) * (64 * D) ≤ 4 * Q := by
      have hl : (64 * D) * (64 * D) = 4 * (1024 * D ^ 2) := by
        simp only [Nat.pow_two]
        calc (64 * D) * (64 * D) = 64 * (D * (64 * D)) := Nat.mul_assoc _ _ _
          _ = 64 * ((D * 64) * D) := by rw [← Nat.mul_assoc D 64 D]
          _ = 64 * ((64 * D) * D) := by rw [Nat.mul_comm D 64]
          _ = 64 * (64 * (D * D)) := by rw [Nat.mul_assoc 64 D D]
          _ = (64 * 64) * (D * D) := (Nat.mul_assoc _ _ _).symm
          _ = (4 * 1024) * (D * D) := rfl
          _ = 4 * (1024 * (D * D)) := Nat.mul_assoc _ _ _
      rw [hl]
      exact Nat.mul_le_mul_left 4 hDQ
    exact hle_s (64 * D) h4096
  have hmargin : 16 * D * (B + 2) < Q + 7 * B := by
    have hexp : 16 * D * (s + 3) = 16 * D * s + 48 * D := by
      rw [Nat.mul_add]; omega
    change 16 * D * (s + 3) < Q + 7 * (s + 1)
    omega
  have hR : R_t j (invTrace F) := single_spectrum_implies_Rt (by omega) F hW hmargin
  have hge := theorem_I_v8A j n (by omega) (invTrace F) hR
  have heq : 2 * n + j - 2 = 2 * n + n / 2 - 7 := by dsimp [j]; omega
  rw [heq] at hge
  exact ⟨hR, hge⟩

end McspLean.Reciprocal
