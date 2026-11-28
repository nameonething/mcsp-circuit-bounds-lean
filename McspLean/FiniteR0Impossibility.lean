import McspLean.AffineMaps
import McspLean.LevinHardness

/-!
# v17 Finite Boundary Theorem: Full `R_0` Impossibility on 4 and 5 Inputs

Zero-dependency Lean 4 formalization of the exact analytic impossibility proof from v17 §1:
every 4-input and every 5-input Boolean truth table fails the full affine pair test `R_0(f)`.
In particular, `R_t(f)` is unsatisfiable whenever its tested flats include dimension 4 or 5.
-/

namespace McspLean

/-! ### Bitvector Operations & `allAssignments` Bijection Helpers -/

def zeroVec (n : Nat) : Fin n → Bool := fun _ => false

def xorVec {n : Nat} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => x i ^^ y i

def unitVec {n : Nat} (j : Fin n) : Fin n → Bool :=
  fun i => i == j

theorem xorVec_comm {n : Nat} (x y : Fin n → Bool) : xorVec x y = xorVec y x :=
  funext (fun i => bool_xor_comm (x i) (y i))

theorem xorVec_assoc {n : Nat} (x y z : Fin n → Bool) :
    xorVec (xorVec x y) z = xorVec x (xorVec y z) :=
  funext (fun i => bool_xor_assoc (x i) (y i) (z i))

theorem xorVec_self {n : Nat} (x : Fin n → Bool) : xorVec x x = zeroVec n :=
  funext (fun i => bool_xor_self (x i))

theorem xorVec_zero {n : Nat} (x : Fin n → Bool) : xorVec x (zeroVec n) = x :=
  funext (fun i => bool_xor_false (x i))

theorem zero_xorVec {n : Nat} (x : Fin n → Bool) : xorVec (zeroVec n) x = x :=
  funext (fun i => bool_false_xor (x i))

theorem xorVec_cancel_right {n : Nat} (x y : Fin n → Bool) :
    xorVec (xorVec x y) y = x := by
  rw [xorVec_assoc, xorVec_self, xorVec_zero]

theorem xorVec_eq_zero_iff {n : Nat} (x y : Fin n → Bool) :
    xorVec x y = zeroVec n ↔ x = y := by
  constructor
  · intro h; funext i
    have hi := congrFun h i
    dsimp [xorVec, zeroVec] at hi
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
  · intro h; subst h; exact xorVec_self x

theorem nodup_allAssignments : ∀ (n : Nat), (allAssignments n).Nodup := by
  intro n
  induction n with
  | zero => simp [allAssignments]
  | succ n ih =>
    unfold allAssignments
    have hmap_nd : ∀ (b : Bool) (l : List (Fin n → Bool)), l.Nodup →
        (l.map (fun x (i : Fin (n + 1)) => if h : i.val < n then x ⟨i.val, h⟩ else b)).Nodup := by
      intro b l hnd
      induction l with
      | nil => simp
      | cons a tl ihl =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, ihl hnd.2⟩
        rintro ⟨y, hy, heq⟩
        have hya : y = a := funext (fun i => by
          have := congrFun heq ⟨i.val, by omega⟩
          simpa [i.isLt] using this)
        exact hnd.1 (hya ▸ hy)
    rw [nodup_append_iff]
    refine ⟨hmap_nd false _ ih, hmap_nd true _ ih, ?_⟩
    intro z hz1 hz2
    rcases List.mem_map.mp hz1 with ⟨x1, _, rfl⟩
    rcases List.mem_map.mp hz2 with ⟨x2, _, heq⟩
    have hlast := congrFun heq ⟨n, by omega⟩
    simp at hlast

/-- Complementing a truth table preserves `R_t 0 f`. -/
theorem R_t_zero_compl {n : Nat} {f : (Fin n → Bool) → Bool} (hR : R_t 0 f) :
    R_t 0 (fun x => !(f x)) := by
  intro m hm φ i j hij
  rcases hR m hm φ i j hij with ⟨⟨y1, hodd⟩, ⟨y2, hpar⟩⟩
  refine ⟨⟨y1, ?_⟩, ⟨y2, ?_⟩⟩
  · have h : ∀ a b c d : Bool, isOddWeight (!a) (!b) (!c) (!d) = isOddWeight a b c d := by
      intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [h]; exact hodd
  · have h : ∀ a b c d : Bool, isParity (!a) (!b) (!c) (!d) = isParity a b c d := by
      intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [h]; exact hpar

/-! ### Basis Extension Over `𝔽₂ⁿ` for Any Linearly Independent Pair `(v0, v1)` -/

/-- Linear span predicate: `x` lies in the `𝔽₂`-linear span of vector list `B`. -/
def inSpan {n : Nat} : List (Fin n → Bool) → (Fin n → Bool) → Bool
  | [], x => decide (x = zeroVec n)
  | v :: vs, x => inSpan vs x || inSpan vs (xorVec x v)

/-- Linear independence over `𝔽₂`: no vector in `B` lies in the span of the remaining vectors. -/
def LinIndep {n : Nat} : List (Fin n → Bool) → Prop
  | [] => True
  | v :: vs => inSpan vs v = false ∧ LinIndep vs

/-- Linear combination `⊕_{i} (if c i then vecs[i] else 0)`. -/
def linComb {n : Nat} : (vecs : List (Fin n → Bool)) → (Fin vecs.length → Bool) → (Fin n → Bool)
  | [], _ => zeroVec n
  | v :: vs, c =>
    let tail := linComb vs (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    if c ⟨0, Nat.zero_lt_succ _⟩ then xorVec v tail else tail

theorem inSpan_iff_exists_linComb {n : Nat} :
    ∀ (vecs : List (Fin n → Bool)) (x : Fin n → Bool),
      inSpan vecs x = true ↔ ∃ c : Fin vecs.length → Bool, linComb vecs c = x := by
  intro vecs
  induction vecs with
  | nil =>
    intro x
    simp only [inSpan, decide_eq_true_eq]
    constructor
    · intro hx; exact ⟨fun i => Fin.elim0 i, hx.symm⟩
    · rintro ⟨_, hc⟩; exact hc.symm
  | cons v vs ih =>
    intro x
    simp only [inSpan, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
      · let c_ext : Fin (v :: vs).length → Bool := fun i =>
          if h : i.val = 0 then false
          else c ⟨i.val - 1, by have h1 := i.isLt; have h2 : (v :: vs).length = vs.length + 1 := rfl; omega⟩
        refine ⟨c_ext, ?_⟩
        simp only [linComb]
        have hc0 : c_ext ⟨0, Nat.zero_lt_succ _⟩ = false := rfl
        have hct : (fun i : Fin vs.length => c_ext ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = c :=
          funext (fun i => by simp [c_ext])
        rw [hc0, hct]; exact hc
      · let c_ext : Fin (v :: vs).length → Bool := fun i =>
          if h : i.val = 0 then true
          else c ⟨i.val - 1, by have h1 := i.isLt; have h2 : (v :: vs).length = vs.length + 1 := rfl; omega⟩
        refine ⟨c_ext, ?_⟩
        simp only [linComb]
        have hc0 : c_ext ⟨0, Nat.zero_lt_succ _⟩ = true := rfl
        have hct : (fun i : Fin vs.length => c_ext ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = c :=
          funext (fun i => by simp [c_ext])
        rw [hc0, hct]; simp only [↓reduceIte]; rw [hc, xorVec_comm, xorVec_cancel_right]
    · rintro ⟨c, hc⟩
      simp only [linComb] at hc
      let c' : Fin vs.length → Bool := fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      cases h0 : c ⟨0, Nat.zero_lt_succ _⟩
      · left; exact ⟨c', by simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc; exact hc⟩
      · right; refine ⟨c', ?_⟩
        simp only [h0, ↓reduceIte] at hc
        rw [← hc, xorVec_comm v, xorVec_cancel_right]

theorem linComb_xor {n : Nat} :
    ∀ (vecs : List (Fin n → Bool)) (c1 c2 : Fin vecs.length → Bool),
      linComb vecs (fun i => c1 i ^^ c2 i) = xorVec (linComb vecs c1) (linComb vecs c2) := by
  intro vecs
  induction vecs with
  | nil => intro _ _; exact (xorVec_zero _).symm
  | cons v vs ih =>
    intro c1 c2
    simp only [linComb]
    rw [ih]
    cases c1 ⟨0, Nat.zero_lt_succ _⟩ <;> cases c2 ⟨0, Nat.zero_lt_succ _⟩ <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] <;>
      (funext i; simp only [xorVec]; cases v i <;> cases linComb vs _ i <;> cases linComb vs _ i <;> rfl)

theorem linComb_inj_of_linIndep {n : Nat} :
    ∀ (vecs : List (Fin n → Bool)), LinIndep vecs →
      ∀ c1 c2 : Fin vecs.length → Bool, linComb vecs c1 = linComb vecs c2 → c1 = c2 := by
  intro vecs
  induction vecs with
  | nil => intro _ c1 c2 _; funext i; exact Fin.elim0 i
  | cons v vs ih =>
    intro ⟨hv_not, hvs_ind⟩ c1 c2 heq
    have hzero : linComb (v :: vs) (fun i => c1 i ^^ c2 i) = zeroVec n := by
      rw [linComb_xor, heq, xorVec_self]
    simp only [linComb] at hzero
    have h0 : (c1 ⟨0, Nat.zero_lt_succ _⟩ ^^ c2 ⟨0, Nat.zero_lt_succ _⟩) = false := by
      cases h : (c1 ⟨0, Nat.zero_lt_succ _⟩ ^^ c2 ⟨0, Nat.zero_lt_succ _⟩)
      · rfl
      · exfalso
        simp only [h, ↓reduceIte] at hzero
        have hv_eq : linComb vs (fun i => c1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ^^
            c2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = v := by
          have := (xorVec_eq_zero_iff v _).mp hzero
          exact this.symm
        have hin : inSpan vs v = true := (inSpan_iff_exists_linComb vs v).mpr ⟨_, hv_eq⟩
        rw [hv_not] at hin; cases hin
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hzero
    have htail_eq : linComb vs (fun i => c1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        linComb vs (fun i => c2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      rw [linComb_xor, xorVec_eq_zero_iff] at hzero
      exact hzero
    have htail := ih hvs_ind _ _ htail_eq
    funext i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
      rw [hi]
      cases h1 : c1 ⟨0, Nat.zero_lt_succ _⟩ <;> cases h2 : c2 ⟨0, Nat.zero_lt_succ _⟩
      · rfl
      · rw [h1, h2] at h0; cases h0
      · rw [h1, h2] at h0; cases h0
      · rfl
    · have hlt : i.val - 1 < vs.length := by
        have h1 := i.isLt; have h2 : (v :: vs).length = vs.length + 1 := rfl; omega
      have hti := congrFun htail ⟨i.val - 1, hlt⟩
      have hi : (⟨(⟨i.val - 1, hlt⟩ : Fin vs.length).val + 1, Nat.succ_lt_succ hlt⟩ : Fin (v :: vs).length) = i :=
        Fin.ext (by dsimp; omega)
      simpa [hi] using hti

/-- Greedily extend a linearly independent list `B` using candidates from `cands`. -/
def greedyExtend {n : Nat} (B : List (Fin n → Bool)) : List (Fin n → Bool) → List (Fin n → Bool)
  | [] => B
  | v :: vs =>
    let B' := greedyExtend B vs
    if inSpan B' v then B' else v :: B'

theorem greedyExtend_indep {n : Nat} (B cands : List (Fin n → Bool)) (hB : LinIndep B) :
    LinIndep (greedyExtend B cands) := by
  induction cands with
  | nil => exact hB
  | cons v vs ih =>
    unfold greedyExtend; dsimp only
    cases h : inSpan (greedyExtend B vs) v
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨h, ih⟩
    · simp only [↓reduceIte]; exact ih

theorem inSpan_mono {n : Nat} (B : List (Fin n → Bool)) (v x : Fin n → Bool)
    (hx : inSpan B x = true) : inSpan (v :: B) x = true := by
  simp [inSpan, hx]

theorem greedyExtend_covers {n : Nat} (B cands : List (Fin n → Bool)) :
    ∀ v ∈ cands, inSpan (greedyExtend B cands) v = true := by
  induction cands with
  | nil => intro v hv; simp at hv
  | cons a vs ih =>
    intro v hv
    unfold greedyExtend; dsimp only
    rcases List.mem_cons.mp hv with rfl | hvs
    · cases h : inSpan (greedyExtend B vs) v
      · simp only [Bool.false_eq_true, ↓reduceIte, inSpan, Bool.or_eq_true]
        right
        rw [xorVec_self]
        exact (inSpan_iff_exists_linComb _ _).mpr ⟨fun _ => false, by
          have hz : ∀ (l : List (Fin n → Bool)), linComb l (fun _ => false) = zeroVec n := by
            intro l; induction l with | nil => rfl | cons _ _ ihl => simp [linComb, ihl]
          exact hz _⟩
      · simp only [↓reduceIte]; exact h
    · have hrec := ih v hvs
      cases h : inSpan (greedyExtend B vs) a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact inSpan_mono _ a v hrec
      · simp only [↓reduceIte]; exact hrec

theorem inSpan_xor {n : Nat} (B : List (Fin n → Bool)) (x y : Fin n → Bool)
    (hx : inSpan B x = true) (hy : inSpan B y = true) : inSpan B (xorVec x y) = true := by
  rcases (inSpan_iff_exists_linComb B x).mp hx with ⟨cx, rfl⟩
  rcases (inSpan_iff_exists_linComb B y).mp hy with ⟨cy, rfl⟩
  exact (inSpan_iff_exists_linComb B _).mpr ⟨fun i => cx i ^^ cy i, linComb_xor B cx cy⟩

theorem greedyExtend_suffix {n : Nat} (B cands : List (Fin n → Bool)) :
    ∃ pref : List (Fin n → Bool), greedyExtend B cands = pref ++ B := by
  induction cands with
  | nil => exact ⟨[], rfl⟩
  | cons a vs ih =>
    rcases ih with ⟨pref, hpref⟩
    unfold greedyExtend; dsimp only
    cases inSpan (greedyExtend B vs) a
    · exact ⟨a :: pref, by simp [hpref]⟩
    · exact ⟨pref, by simp [hpref]⟩

/-- Any linearly independent pair `(v0, v1)` extends to a full basis of `𝔽₂ⁿ` (length `n`),
    yielding a bijective `AffineEmb n n` sending `e_{n-2} ↦ v0`, `e_{n-1} ↦ v1`! -/
theorem exists_parity_square_of_R0 {n : Nat} {f : (Fin n → Bool) → Bool} (hR : R_t 0 f)
    (v0 v1 : Fin n → Bool) (h0 : v0 ≠ zeroVec n) (h1 : v1 ≠ zeroVec n) (h01 : v0 ≠ v1) :
    ∃ x : Fin n → Bool,
      isParity (f x) (f (xorVec x v1)) (f (xorVec x v0)) (f (xorVec (xorVec x v0) v1)) = true := by
  let B0 : List (Fin n → Bool) := [v0, v1]
  have hB0_ind : LinIndep B0 := by
    refine ⟨?_, ?_, trivial⟩
    · simp only [inSpan, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨h0, fun h => h01 ((xorVec_eq_zero_iff v0 v1).mp h)⟩
    · simp only [inSpan, decide_eq_false_iff_not]; exact h1
  let stdBasis : List (Fin n → Bool) := (List.finRange n).map unitVec
  let B := greedyExtend B0 stdBasis
  have hB_ind : LinIndep B := greedyExtend_indep B0 stdBasis hB0_ind
  -- Every vector `x : Fin n → Bool` is in the span of `B`!
  have hB_span : ∀ x : Fin n → Bool, inSpan B x = true := by
    have hunit : ∀ j : Fin n, inSpan B (unitVec j) = true := fun j =>
      greedyExtend_covers B0 stdBasis (unitVec j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    intro x
    have hgen : ∀ (l : List (Fin n)),
        inSpan B (fun i => if i ∈ l then x i else false) = true := by
      intro l
      induction l with
      | nil =>
        have : (fun _ : Fin n => false) = zeroVec n := rfl
        simp only [List.not_mem_nil, ↓reduceIte]
        exact (inSpan_iff_exists_linComb B _).mpr ⟨fun _ => false, by
          have hz : ∀ (bs : List (Fin n → Bool)), linComb bs (fun _ => false) = zeroVec n := by
            intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp [linComb, ihb]
          exact hz B⟩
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
            rw [heq]; exact inSpan_xor B _ _ (hunit j) ih
    have hfin : (fun i : Fin n => if i ∈ List.finRange n then x i else false) = x :=
      funext (fun i => by simp [List.mem_finRange])
    rw [← hfin]; exact hgen (List.finRange n)
  -- Since `linComb B` is surjective onto `Fin n → Bool`, `2^n ≤ 2^(B.length)` so `n ≤ B.length`!
  have hB_len : n ≤ B.length := by
    have hlen_le : ∀ (l1 : List (Fin n → Bool)) (l2 : List (Fin B.length → Bool)),
        l1.Nodup → (∀ y ∈ l1, ∃ c ∈ l2, linComb B c = y) → l1.length ≤ l2.length := by
      intro l1
      induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons y ys ih =>
        intro l2 hnd hcov
        rw [List.nodup_cons] at hnd
        rcases hcov y List.mem_cons_self with ⟨cy, hcy_mem, hcy_eq⟩
        rcases list_split_mem cy l2 hcy_mem with ⟨lA, lB, rfl⟩
        have hcov' : ∀ z ∈ ys, ∃ c ∈ lA ++ lB, linComb B c = z := by
          intro z hz
          rcases hcov z (List.mem_cons_of_mem y hz) with ⟨cz, hcz_mem, hcz_eq⟩
          have hne : cz ≠ cy := fun heq => hnd.1 ((hcy_eq.symm.trans (heq ▸ hcz_eq)) ▸ hz)
          simp only [List.mem_append, List.mem_cons] at hcz_mem ⊢
          rcases hcz_mem with hA | rfl | hB
          · exact ⟨cz, Or.inl hA, hcz_eq⟩
          · exact absurd rfl hne
          · exact ⟨cz, Or.inr hB, hcz_eq⟩
        have hrec := ih (lA ++ lB) hnd.2 hcov'
        simp only [List.length_cons, List.length_append] at hrec ⊢
        omega
    have hpow : 2 ^ n ≤ 2 ^ B.length := by
      rw [← allAssignments_length n, ← allAssignments_length B.length]
      apply hlen_le (allAssignments n) (allAssignments B.length) (nodup_allAssignments n)
      intro y _
      rcases (inSpan_iff_exists_linComb B y).mp (hB_span y) with ⟨c, hc⟩
      exact ⟨c, mem_allAssignments B.length c, hc⟩
    exact Classical.byContradiction (fun hlt => by
      have h1 : B.length < n := by omega
      have h2 : 2 ^ B.length < 2 ^ n := Nat.pow_lt_pow_right (by omega) h1
      omega)
  -- Build `φ : AffineEmb B.length n` from `linComb B`!
  let φ : AffineEmb B.length n :=
    { eval := linComb B
      affine := fun c1 c2 c3 r => by
        have h1 := linComb_xor B (fun i => c1 i ^^ c2 i) c3
        have h2 := linComb_xor B c1 c2
        rw [h2] at h1
        exact congrFun h1 r
      inj := linComb_inj_of_linIndep B hB_ind }
  -- Locate indices `i0, i1` of `v0, v1` at the end of `B = pref ++ [v0, v1]`!
  rcases greedyExtend_suffix B0 stdBasis with ⟨pref, hpref⟩
  have hB_len_eq : B.length = pref.length + 2 := by dsimp [B]; rw [hpref, List.length_append]; rfl
  let i0 : Fin B.length := ⟨pref.length, by omega⟩
  let i1 : Fin B.length := ⟨pref.length + 1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  -- Helper: `linComb (pref ++ [v0, v1]) (unitVec i0) = v0` and `unitVec i1 ↦ v1`
  have hlin_unit : ∀ (l : List (Fin n → Bool)) (p : List (Fin n → Bool))
      (idx : Fin (p ++ l).length) (hlt : p.length ≤ idx.val),
      linComb (p ++ l) (unitVec idx) =
        linComb l (unitVec ⟨idx.val - p.length, by
          have h1 : idx.val < (p ++ l).length := idx.isLt
          have h2 : (p ++ l).length = p.length + l.length := List.length_append
          omega⟩) := by
    intro l p
    induction p with
    | nil =>
      intro idx _
      have heq : (⟨idx.val - [].length, by have h1 := idx.isLt; have h2 : ([] ++ l).length = l.length := rfl; omega⟩ : Fin l.length) = idx :=
        Fin.ext (Nat.sub_zero _)
      rw [heq]; rfl
    | cons a ps ih =>
      intro idx hlt
      simp only [List.cons_append, linComb]
      have hne0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (a :: (ps ++ l)).length) ≠ idx := fun h => by
        have hv := congrArg Fin.val h
        have hlen : (a :: ps).length = ps.length + 1 := rfl
        dsimp at hv; omega
      have h0f : unitVec idx ⟨0, Nat.zero_lt_succ _⟩ = false := beq_false_of_ne hne0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      have hidx_lt : idx.val - 1 < (ps ++ l).length := by
        have h1 : idx.val < (a :: (ps ++ l)).length := idx.isLt
        have h2 : (a :: (ps ++ l)).length = (ps ++ l).length + 1 := rfl
        have h3 : (a :: ps).length = ps.length + 1 := rfl
        omega
      have htail : (fun i : Fin (ps ++ l).length =>
          unitVec idx ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          unitVec ⟨idx.val - 1, hidx_lt⟩ := by
        funext i; unfold unitVec
        have h3 : (a :: ps).length = ps.length + 1 := rfl
        by_cases heq : i.val + 1 = idx.val
        · have h1 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (a :: (ps ++ l)).length) = idx := Fin.ext heq
          have h2 : i = ⟨idx.val - 1, hidx_lt⟩ := Fin.ext (by dsimp; omega)
          rw [h1, h2, beq_self_eq_true, beq_self_eq_true]
        · have h1 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (a :: (ps ++ l)).length) ≠ idx :=
            fun h => heq (congrArg Fin.val h)
          have h2 : i ≠ ⟨idx.val - 1, hidx_lt⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          rw [beq_false_of_ne h1, beq_false_of_ne h2]
      have hlt' : ps.length ≤ (⟨idx.val - 1, hidx_lt⟩ : Fin (ps ++ l).length).val := by
        have h3 : (a :: ps).length = ps.length + 1 := rfl
        dsimp; omega
      rw [htail, ih ⟨idx.val - 1, hidx_lt⟩ hlt']
      congr 2; apply Fin.ext
      have h3 : (a :: ps).length = ps.length + 1 := rfl
      dsimp; omega
  have hφ_i0 : φ.eval (unitVec i0) = v0 := by
    have hgen : ∀ (B1 B2 : List (Fin n → Bool)) (heq : B1 = B2) (idx1 : Fin B1.length) (idx2 : Fin B2.length),
        idx1.val = idx2.val → linComb B1 (unitVec idx1) = linComb B2 (unitVec idx2) := by
      intro B1 B2 heq idx1 idx2 hv; subst heq; have : idx1 = idx2 := Fin.ext hv; rw [this]
    have h1 := hgen B (pref ++ B0) hpref i0 ⟨pref.length, by rw [List.length_append]; simp [B0]⟩ rfl
    change linComb B (unitVec i0) = v0
    rw [h1, hlin_unit B0 pref ⟨pref.length, by rw [List.length_append]; simp [B0]⟩ (Nat.le_refl _)]
    have hsub : pref.length - pref.length = 0 := Nat.sub_self pref.length
    have : (⟨pref.length - pref.length, by simp [B0]⟩ : Fin B0.length) = ⟨0, by simp [B0]⟩ := Fin.ext hsub
    rw [this]; simp [B0, linComb, unitVec, xorVec_zero]
  have hφ_i1 : φ.eval (unitVec i1) = v1 := by
    have hgen : ∀ (B1 B2 : List (Fin n → Bool)) (heq : B1 = B2) (idx1 : Fin B1.length) (idx2 : Fin B2.length),
        idx1.val = idx2.val → linComb B1 (unitVec idx1) = linComb B2 (unitVec idx2) := by
      intro B1 B2 heq idx1 idx2 hv; subst heq; have : idx1 = idx2 := Fin.ext hv; rw [this]
    have h1 := hgen B (pref ++ B0) hpref i1 ⟨pref.length + 1, by rw [List.length_append]; simp [B0]⟩ rfl
    change linComb B (unitVec i1) = v1
    rw [h1, hlin_unit B0 pref ⟨pref.length + 1, by rw [List.length_append]; simp [B0]⟩ (by dsimp; omega)]
    have hsub : pref.length + 1 - pref.length = 1 := by omega
    have : (⟨pref.length + 1 - pref.length, by simp [B0]⟩ : Fin B0.length) = ⟨1, by simp [B0]⟩ := Fin.ext hsub
    rw [this]; simp [B0, linComb, unitVec, xorVec_zero]
  -- Apply `hR` at dimension `B.length ≥ n` and pair `(i0, i1)`!
  rcases (hR B.length (by omega) φ i0 i1 hi01).2 with ⟨y, hpar⟩
  let c00 := set2 y i0 i1 false false
  have hc01 : set2 y i0 i1 false true = xorVec c00 (unitVec i1) := by
    funext r; unfold xorVec unitVec c00
    by_cases h1 : r = i1
    · subst h1; simp [set2_j]
    · by_cases h0 : r = i0
      · subst h0; simp [set2_i y hi01, h1]
      · simp [set2_other y h0 h1, beq_false_of_ne h1]
  have hc10 : set2 y i0 i1 true false = xorVec c00 (unitVec i0) := by
    funext r; unfold xorVec unitVec c00
    by_cases h0 : r = i0
    · subst h0; simp [set2_i y hi01]
    · by_cases h1 : r = i1
      · subst h1; simp [set2_j, h0]
      · simp [set2_other y h0 h1, beq_false_of_ne h0]
  have hc11 : set2 y i0 i1 true true = xorVec (xorVec c00 (unitVec i0)) (unitVec i1) := by
    funext r; unfold xorVec unitVec c00
    by_cases h0 : r = i0
    · subst h0; simp [set2_i y hi01, hi01]
    · by_cases h1 : r = i1
      · subst h1; simp [set2_j, h0]
      · simp [set2_other y h0 h1, beq_false_of_ne h0, beq_false_of_ne h1]
  refine ⟨φ.eval c00, ?_⟩
  have h01' : φ.eval (set2 y i0 i1 false true) = xorVec (φ.eval c00) v1 := by
    rw [hc01]
    change linComb B (fun i => c00 i ^^ unitVec i1 i) = xorVec (φ.eval c00) v1
    rw [linComb_xor B c00 (unitVec i1)]
    exact congrArg (xorVec (φ.eval c00)) hφ_i1
  have h10' : φ.eval (set2 y i0 i1 true false) = xorVec (φ.eval c00) v0 := by
    rw [hc10]
    change linComb B (fun i => c00 i ^^ unitVec i0 i) = xorVec (φ.eval c00) v0
    rw [linComb_xor B c00 (unitVec i0)]
    exact congrArg (xorVec (φ.eval c00)) hφ_i0
  have h11' : φ.eval (set2 y i0 i1 true true) = xorVec (xorVec (φ.eval c00) v0) v1 := by
    rw [hc11]
    change linComb B (fun i => (xorVec c00 (unitVec i0)) i ^^ unitVec i1 i) = xorVec (xorVec (φ.eval c00) v0) v1
    rw [linComb_xor B (xorVec c00 (unitVec i0)) (unitVec i1)]
    change xorVec (linComb B (fun i => c00 i ^^ unitVec i0 i)) (φ.eval (unitVec i1)) = xorVec (xorVec (φ.eval c00) v0) v1
    rw [linComb_xor B c00 (unitVec i0)]
    change xorVec (xorVec (φ.eval c00) (φ.eval (unitVec i0))) (φ.eval (unitVec i1)) = _
    rw [hφ_i0, hφ_i1]
  rw [← h11', ← h10', ← h01']
  exact hpar

/-! ### Double Counting `A_w` and `B_w` Without Quotients -/

private theorem nodup_filter {α : Type} (p : α → Bool) (l : List α) (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, ih hnd.2⟩

/-- Fixed-point-free involution on a `Nodup` list forces its length to be even (`2 * m`). -/
private theorem exists_double_of_fpf_involution {α : Type} [DecidableEq α]
    (inv : α → α) (hinv : ∀ x, inv (inv x) = x) (hfpf : ∀ x, inv x ≠ x) :
    ∀ (k : Nat) (l : List α), l.length ≤ k → l.Nodup → (∀ x, x ∈ l → inv x ∈ l) →
      ∃ m, l.length = 2 * m := by
  intro k
  induction k with
  | zero =>
    intro l hle _ _
    exact ⟨0, by omega⟩
  | succ k ih =>
    intro l hle hnd hcl
    cases l with
    | nil => exact ⟨0, rfl⟩
    | cons a tl =>
      rw [List.nodup_cons] at hnd
      have hia_mem : inv a ∈ a :: tl := hcl a List.mem_cons_self
      have hia_tl : inv a ∈ tl := by
        rcases List.mem_cons.mp hia_mem with heq | htl
        · exact absurd heq (hfpf a)
        · exact htl
      rcases list_split_mem (inv a) tl hia_tl with ⟨lA, lB, rfl⟩
      have hnd_tl := (nodup_append_iff lA (inv a :: lB)).mp hnd.2
      have hia_not_B := (List.nodup_cons.mp hnd_tl.2.1).1
      have hB_nd := (List.nodup_cons.mp hnd_tl.2.1).2
      have hia_not_A : inv a ∉ lA := fun h => hnd_tl.2.2 (inv a) h List.mem_cons_self
      have hAB_nd : (lA ++ lB).Nodup := (nodup_append_iff lA lB).mpr
        ⟨hnd_tl.1, hB_nd, fun z hz hzb => hnd_tl.2.2 z hz (List.mem_cons_of_mem _ hzb)⟩
      have hAB_len : (lA ++ lB).length + 2 = (a :: (lA ++ inv a :: lB)).length := by
        simp only [List.length_cons, List.length_append]; omega
      have hAB_cl : ∀ x, x ∈ lA ++ lB → inv x ∈ lA ++ lB := by
        intro x hx
        have hx_in : x ∈ a :: (lA ++ inv a :: lB) := by
          rcases List.mem_append.mp hx with hA | hB
          · exact List.mem_cons_of_mem a (List.mem_append_left _ hA)
          · exact List.mem_cons_of_mem a (List.mem_append_right _ (List.mem_cons_of_mem _ hB))
        have hx_ne_a : x ≠ a := fun h => by
          subst h; apply hnd.1
          rcases List.mem_append.mp hx with hA | hB
          · exact List.mem_append_left _ hA
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)
        have hx_ne_ia : x ≠ inv a := fun h => by
          subst h; rcases List.mem_append.mp hx with hA | hB
          · exact hia_not_A hA
          · exact hia_not_B hB
        have hix_in := hcl x hx_in
        rcases List.mem_cons.mp hix_in with h1 | hrest
        · exfalso; apply hx_ne_ia; rw [← hinv x, h1]
        · rcases List.mem_append.mp hrest with hA | hB'
          · exact List.mem_append_left lB hA
          · rcases List.mem_cons.mp hB' with h2 | hB
            · exfalso; apply hx_ne_a; rw [← hinv x, h2, hinv]
            · exact List.mem_append_right lA hB
      rcases ih (lA ++ lB) (by omega) hAB_nd hAB_cl with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩

/-- General analytic impossibility criterion: if `M = 2^(n-1)` satisfies the quadratic
    pigeonhole bound `b * (M - k + b) < M - 1` for all `k ≤ M`, then NO `n`-input function
    satisfies full `R_0(f)`. -/
theorem no_R0_of_pigeonhole_bound (n : Nat) (hn : 2 ≤ n)
    (hcheck : ∀ k : Nat, k ≤ 2 ^ (n - 1) →
      let b := k * (k - 1) / (2 * (2 ^ n - 1))
      b * (2 ^ (n - 1) - k + b) < 2 ^ (n - 1) - 1) :
    ∀ f : (Fin n → Bool) → Bool, ¬ R_t 0 f := by
  -- Helper: assume WLOG `wt f ≤ 2^(n - 1)` by complementing `f` if needed!
  have hmain : ∀ f : (Fin n → Bool) → Bool,
      ((allAssignments n).filter f).length ≤ 2 ^ (n - 1) → ¬ R_t 0 f := by
    intro f hwt hR
    let U := allAssignments n
    have hU_len : U.length = 2 ^ n := allAssignments_length n
    have hU_nd : U.Nodup := nodup_allAssignments n
    have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
      omega
    let k := (U.filter f).length
    let A (w : Fin n → Bool) := U.filter (fun x => !(f x) && !(f (xorVec x w)))
    let B (w : Fin n → Bool) := U.filter (fun x => f x && f (xorVec x w))
    -- 1. Bijection `x ↦ xorVec x w` preserves filter lengths on `U`
    have hwt_shift : ∀ w : Fin n → Bool,
        (U.filter (fun x => f (xorVec x w))).length = k := by
      intro w
      let Uw := U.map (fun x => xorVec x w)
      have hUw_nd : Uw.Nodup := by
        have hgen : ∀ l : List (Fin n → Bool), l.Nodup → (l.map (fun x => xorVec x w)).Nodup := by
          intro l hnd; induction l with
          | nil => simp
          | cons a tl ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons, List.mem_map]
            refine ⟨fun ⟨y, hy, heq⟩ => hnd.1 (?_), ih hnd.2⟩
            have : y = a := by
              have := congrArg (fun z => xorVec z w) heq
              simpa [xorVec_cancel_right] using this
            exact this ▸ hy
        exact hgen U hU_nd
      have hUw_eq : ∀ x, x ∈ U ↔ x ∈ Uw := fun x => by
        simp only [Uw, List.mem_map]
        exact ⟨fun _ => ⟨xorVec x w, mem_allAssignments n _, xorVec_cancel_right x w⟩,
               fun _ => mem_allAssignments n x⟩
      have hlen_eq := filter_length_eq_of_nodup_equiv f U Uw hU_nd hUw_nd hUw_eq
      have hmap_f : ∀ l : List (Fin n → Bool),
          ((l.map (fun x => xorVec x w)).filter f).length = (l.filter (fun x => f (xorVec x w))).length := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih => simp only [List.map_cons, List.filter_cons]; cases f (xorVec a w) <;> simp [ih]
      rw [hmap_f U] at hlen_eq
      exact hlen_eq.symm
    -- 2. Exact identity: `|A w| + 2 * k = 2^n + |B w|` for every `w`
    have hAB_rel : ∀ w : Fin n → Bool, (A w).length + 2 * k = 2 ^ n + (B w).length := by
      intro w
      have hsum : ∀ l : List (Fin n → Bool),
          (l.filter (fun x => !(f x) && !(f (xorVec x w)))).length +
          (l.filter f).length +
          (l.filter (fun x => f (xorVec x w))).length =
          l.length + (l.filter (fun x => f x && f (xorVec x w))).length := by
        intro l; induction l with
        | nil => rfl
        | cons x tl ih =>
          simp only [List.filter_cons, List.length_cons]
          cases f x <;> cases f (xorVec x w) <;> simp <;> omega
      have h1 := hsum U
      rw [hU_len, hwt_shift w] at h1
      dsimp [A, B, k]
      omega
    -- 3. Sum over all nonzero `w`: `∑_{w ≠ 0} |B w| = k * (k - 1)`
    let nonZero := U.filter (fun w => w != zeroVec n)
    have hnz_len : nonZero.length = 2 ^ n - 1 := by
      have hz_mem : zeroVec n ∈ U := mem_allAssignments n (zeroVec n)
      rcases list_split_mem (zeroVec n) U hz_mem with ⟨lA, lB, hsplit⟩
      have hnd := (nodup_append_iff lA (zeroVec n :: lB)).mp (hsplit ▸ hU_nd)
      have hnotB := (List.nodup_cons.mp hnd.2.1).1
      have hnotA : zeroVec n ∉ lA := fun h => hnd.2.2 (zeroVec n) h List.mem_cons_self
      have hfA : lA.filter (fun w => w != zeroVec n) = lA := List.filter_eq_self.mpr (fun z hz => by
        simp [bne_iff_ne]; exact fun h => hnotA (h ▸ hz))
      have hfB : lB.filter (fun w => w != zeroVec n) = lB := List.filter_eq_self.mpr (fun z hz => by
        simp [bne_iff_ne]; exact fun h => hnotB (h ▸ hz))
      have h1 : nonZero = lA ++ lB := by
        simp only [nonZero, hsplit, List.filter_append, List.filter_cons, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hfA, hfB]
      have h2 : lA.length + lB.length + 1 = 2 ^ n := by
        rw [← hU_len, hsplit, List.length_append, List.length_cons]; omega
      rw [h1, List.length_append]; omega
    have hsum_B : nonZero.foldl (fun acc w => acc + (B w).length) 0 = k * (k - 1) := by
      -- Swap sums: `∑_{w ∈ nonZero} ∑_{x ∈ U} [f x ∧ f (x ⊕ w)] = ∑_{x ∈ U} [f x] * (k - 1)`
      have hswap : ∀ (ws xs : List (Fin n → Bool)),
          ws.foldl (fun acc w => acc + (xs.filter (fun x => f x && f (xorVec x w))).length) 0 =
          xs.foldl (fun acc x => acc + (ws.filter (fun w => f x && f (xorVec x w))).length) 0 := by
        intro ws
        induction ws with
        | nil =>
          intro xs; induction xs with
          | nil => rfl
          | cons _ _ ihx => simpa using ihx
        | cons w ws ih =>
          intro xs
          simp only [List.foldl_cons, Nat.zero_add]
          rw [Circuit.foldl_add_shift ws, ih xs]
          clear ih
          induction xs with
          | nil => rfl
          | cons x xs ihx =>
            rw [List.filter_cons, List.foldl_cons, List.foldl_cons, Nat.zero_add, Nat.zero_add]
            rw [Circuit.foldl_add_shift xs (fun y => (ws.filter (fun w' => f y && f (xorVec y w'))).length),
                Circuit.foldl_add_shift xs (fun y => ((w :: ws).filter (fun w' => f y && f (xorVec y w'))).length)]
            have hhead : ((w :: ws).filter (fun w' => f x && f (xorVec x w'))).length =
                (if f x && f (xorVec x w) then 1 else 0) +
                (ws.filter (fun w' => f x && f (xorVec x w'))).length := by
              rw [List.filter_cons]; cases f x && f (xorVec x w) <;> simp <;> omega
            rw [hhead]
            cases f x && f (xorVec x w) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      rw [hswap nonZero U]
      -- For each `x ∈ U`, `(nonZero.filter (fun w => f x && f (x ⊕ w))).length = if f x then k - 1 else 0`
      have hinner : ∀ x ∈ U, (nonZero.filter (fun w => f x && f (xorVec x w))).length =
          if f x then k - 1 else 0 := by
        intro x _
        cases hfx : f x
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have h0 : ∀ l : List (Fin n → Bool), (l.filter (fun _ => false)).length = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
          exact h0 nonZero
        · simp only [Bool.true_and, ↓reduceIte]
          -- `(U.filter (fun w => f (x ⊕ w))).length = k` and `w = 0` gives `f x = true`, so removing `0` gives `k - 1`!
          have hfx_shift : (U.filter (fun w => f (xorVec x w))).length = k := by
            have : (fun w => f (xorVec x w)) = (fun w => f (xorVec w x)) := funext (fun w => by rw [xorVec_comm])
            rw [this]; exact hwt_shift x
          have hnz_f : ∀ l : List (Fin n → Bool),
              (l.filter (fun w => w != zeroVec n)).filter (fun w => f (xorVec x w)) =
              (l.filter (fun w => f (xorVec x w))).filter (fun w => w != zeroVec n) := by
            intro l; induction l with
            | nil => rfl
            | cons a tl ih =>
              rw [List.filter_cons, List.filter_cons]
              cases h1 : a != zeroVec n <;> cases h2 : f (xorVec x a) <;>
                simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, h1, h2, ih]
          rw [hnz_f U]
          let L := U.filter (fun w => f (xorVec x w))
          have hL_nd : L.Nodup := nodup_filter _ U hU_nd
          have h0_mem : zeroVec n ∈ L :=
            List.mem_filter.mpr ⟨mem_allAssignments n _, by rw [xorVec_zero]; exact hfx⟩
          rcases list_split_mem (zeroVec n) L h0_mem with ⟨lA, lB, hsplit⟩
          have hndL := (nodup_append_iff lA (zeroVec n :: lB)).mp (hsplit ▸ hL_nd)
          have hnotB := (List.nodup_cons.mp hndL.2.1).1
          have hnotA : zeroVec n ∉ lA := fun h => hndL.2.2 (zeroVec n) h List.mem_cons_self
          have hfA : lA.filter (fun w => w != zeroVec n) = lA := List.filter_eq_self.mpr (fun z hz => by
            simp [bne_iff_ne]; exact fun h => hnotA (h ▸ hz))
          have hfB : lB.filter (fun w => w != zeroVec n) = lB := List.filter_eq_self.mpr (fun z hz => by
            simp [bne_iff_ne]; exact fun h => hnotB (h ▸ hz))
          have hL_len : lA.length + lB.length + 1 = k := by
            have : L.length = k := hfx_shift
            rw [hsplit, List.length_append, List.length_cons] at this; omega
          change (L.filter (fun w => w != zeroVec n)).length = k - 1
          rw [hsplit, List.filter_append, List.filter_cons, bne_self_eq_false]
          simp only [Bool.false_eq_true, ↓reduceIte, hfA, hfB, List.length_append]
          omega
      have hfold_eq : ∀ (l : List (Fin n → Bool)) (g1 g2 : (Fin n → Bool) → Nat),
          (∀ x ∈ l, g1 x = g2 x) →
          l.foldl (fun acc x => acc + g1 x) 0 = l.foldl (fun acc x => acc + g2 x) 0 := by
        intro l g1 g2 heq; induction l with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [Circuit.foldl_add_shift tl g1, Circuit.foldl_add_shift tl g2,
              heq a List.mem_cons_self, ih (fun z hz => heq z (List.mem_cons_of_mem a hz))]
      rw [hfold_eq U _ (fun x => if f x then k - 1 else 0) hinner]
      have hconst_sum : ∀ (l : List (Fin n → Bool)) (c : Nat),
          l.foldl (fun acc x => acc + (if f x then c else 0)) 0 = (l.filter f).length * c := by
        intro l c; induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.foldl_cons, Nat.zero_add, List.filter_cons]
          rw [Circuit.foldl_add_shift tl, ih]
          cases f a <;> simp [Nat.add_mul] <;> omega
      exact hconst_sum U (k - 1)
    -- 4. Pigeonhole: some `w ∈ nonZero` has `(2^n - 1) * |B w| ≤ k * (k - 1)`
    have hex_w : ∃ w ∈ nonZero, (2 ^ n - 1) * (B w).length ≤ k * (k - 1) := by
      have hpig : ∀ (l : List (Fin n → Bool)) (val : (Fin n → Bool) → Nat), l ≠ [] →
          ∃ w ∈ l, l.length * val w ≤ l.foldl (fun acc x => acc + val x) 0 := by
        intro l val hne
        induction l with
        | nil => exact absurd rfl hne
        | cons a tl ih =>
          cases tl with
          | nil => exact ⟨a, List.mem_cons_self, by simp⟩
          | cons b bs =>
            rcases ih (List.cons_ne_nil b bs) with ⟨w, hw_mem, hw_le⟩
            have hfold_a : (a :: b :: bs).foldl (fun acc x => acc + val x) 0 =
                val a + (b :: bs).foldl (fun acc x => acc + val x) 0 := by
              rw [List.foldl_cons, Nat.zero_add, Circuit.foldl_add_shift]
            rw [hfold_a]
            have hlen_a : (a :: b :: bs).length = (b :: bs).length + 1 := rfl
            rw [hlen_a]
            by_cases hcmp : val a ≤ val w
            · refine ⟨a, List.mem_cons_self, ?_⟩
              have hmul : (b :: bs).length * val a ≤ (b :: bs).length * val w :=
                Nat.mul_le_mul_left _ hcmp
              rw [Nat.add_mul, Nat.one_mul]; omega
            · refine ⟨w, List.mem_cons_of_mem a hw_mem, ?_⟩
              rw [Nat.add_mul, Nat.one_mul]; omega
      have hne : nonZero ≠ [] := by
        intro hemp; rw [hemp] at hnz_len
        have : 4 ≤ 2 ^ n := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
          simpa using this
        simp at hnz_len; omega
      rcases hpig nonZero (fun w => (B w).length) hne with ⟨w, hw_mem, hw_le⟩
      rw [hnz_len, hsum_B] at hw_le
      exact ⟨w, hw_mem, hw_le⟩
    rcases hex_w with ⟨w, hw_nz, hw_pig⟩
    have hw_ne0 : w ≠ zeroVec n := by
      have := (List.mem_filter.mp hw_nz).2
      simpa [bne_iff_ne] using this
    -- 5. `|B w|` is even (`|B w| = 2 * b`) via the fixed-point-free involution `x ↦ xorVec x w`
    have hB_nd : (B w).Nodup := nodup_filter _ U hU_nd
    have hB_cl : ∀ x, x ∈ B w → xorVec x w ∈ B w := fun x hx => by
      have hfx := (List.mem_filter.mp hx).2
      simp only [Bool.and_eq_true] at hfx
      exact List.mem_filter.mpr ⟨mem_allAssignments n _, by
        rw [xorVec_cancel_right]; simp [hfx.1, hfx.2]⟩
    have hfpf : ∀ x, xorVec x w ≠ x := fun x heq => by
      have := congrArg (fun z => xorVec x z) heq
      rw [← xorVec_assoc, xorVec_self, zero_xorVec] at this
      exact hw_ne0 this
    rcases exists_double_of_fpf_involution (fun x => xorVec x w) (fun x => xorVec_cancel_right x w)
        hfpf (B w).length (B w) (Nat.le_refl _) hB_nd hB_cl with ⟨b, hb_eq⟩
    -- 6. Coverage bound: `2 * (2^n - 2) ≤ |A w| * |B w|`!
    -- For every `u ∈ U` with `u ≠ 0` and `u ≠ w`, `R_0` supplies `a ∈ A w, b_v ∈ B w` with `a ^^ b_v = u`,
    -- AND `(a ^^ w, b_v ^^ w)` is a SECOND distinct pair in `A w × B w` with the same XOR `u`!
    let targets := U.filter (fun u => u != zeroVec n && u != w)
    have htarg_nd : targets.Nodup := nodup_filter _ U hU_nd
    have htarg_len : targets.length = 2 ^ n - 2 := by
      have hfilter_eq : targets = nonZero.filter (fun u => u != w) := by
        unfold targets nonZero
        have hgen : ∀ l : List (Fin n → Bool),
            l.filter (fun u => u != zeroVec n && u != w) =
            (l.filter (fun u => u != zeroVec n)).filter (fun u => u != w) := by
          intro l; induction l with
          | nil => rfl
          | cons a tl ih =>
            rw [List.filter_cons, List.filter_cons]
            cases h1 : a != zeroVec n <;> cases h2 : a != w
            · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
            · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
            · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.filter_cons, h2, ih]
            · simp only [Bool.true_and, ↓reduceIte, List.filter_cons, h2, ih]
        exact hgen U
      rw [hfilter_eq]
      have hnz_nd : nonZero.Nodup := nodup_filter _ U hU_nd
      rcases list_split_mem w nonZero hw_nz with ⟨lA, lB, hsplit⟩
      have hnd := (nodup_append_iff lA (w :: lB)).mp (hsplit ▸ hnz_nd)
      have hnotB := (List.nodup_cons.mp hnd.2.1).1
      have hnotA : w ∉ lA := fun h => hnd.2.2 w h List.mem_cons_self
      have hfA : lA.filter (fun z => z != w) = lA := List.filter_eq_self.mpr (fun z hz => by
        simp [bne_iff_ne]; exact fun h => hnotA (h ▸ hz))
      have hfB : lB.filter (fun z => z != w) = lB := List.filter_eq_self.mpr (fun z hz => by
        simp [bne_iff_ne]; exact fun h => hnotB (h ▸ hz))
      have hlen1 : lA.length + lB.length + 1 = 2 ^ n - 1 := by
        rw [← hnz_len, hsplit, List.length_append, List.length_cons]; omega
      rw [hsplit, List.filter_append, List.filter_cons, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hfA, hfB, List.length_append]
      omega
    -- Build Cartesian product `pairs := A w × B w` with length `|A w| * |B w|`
    let pairs : List ((Fin n → Bool) × (Fin n → Bool)) :=
      (A w).flatMap (fun a => (B w).map (fun bv => (a, bv)))
    have hpairs_len : pairs.length = (A w).length * (B w).length := by
      have hgen : ∀ (l1 l2 : List (Fin n → Bool)),
          (l1.flatMap (fun a => l2.map (fun bv => (a, bv)))).length = l1.length * l2.length := by
        intro l1 l2; induction l1 with
        | nil => simp
        | cons a tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
          rw [Nat.add_mul, Nat.one_mul]; omega
      exact hgen (A w) (B w)
    -- Every `u ∈ targets` hits TWO distinct pairs in `pairs` with XOR = `u`!
    have hhit2 : ∀ u ∈ targets,
        2 ≤ (pairs.filter (fun p => decide (xorVec p.1 p.2 = u))).length := by
      intro u hu
      have hu_p := (List.mem_filter.mp hu).2
      simp only [Bool.and_eq_true, bne_iff_ne] at hu_p
      have hu_ne0 : u ≠ zeroVec n := hu_p.1
      have hu_new : u ≠ w := hu_p.2
      have huw_ne0 : xorVec u w ≠ zeroVec n := fun h => hu_new ((xorVec_eq_zero_iff u w).mp h)
      have hu_ne_uw : u ≠ xorVec u w := fun h => hfpf u h.symm
      rcases exists_parity_square_of_R0 hR u (xorVec u w) hu_ne0 huw_ne0 hu_ne_uw with ⟨x, hpar⟩
      have hdiag : xorVec (xorVec x u) (xorVec u w) = xorVec x w := by
        rw [xorVec_assoc, ← xorVec_assoc u u w, xorVec_self, zero_xorVec]
      rw [hdiag] at hpar
      -- Extract `a ∈ A w, bv ∈ B w` with `xorVec a bv = u`!
      have hex_ab : ∃ a bv, a ∈ A w ∧ bv ∈ B w ∧ xorVec a bv = u := by
        unfold isParity at hpar
        cases h0 : f x <;> cases h1 : f (xorVec x (xorVec u w)) <;>
          cases h2 : f (xorVec x u) <;> cases h3 : f (xorVec x w) <;>
          simp [h0, h1, h2, h3] at hpar
        · -- f x = false, f (x ⊕ w) = false, f (x ⊕ u) = true, f (x ⊕ u ⊕ w) = true!
          refine ⟨x, xorVec x u, ?_, ?_, ?_⟩
          · exact List.mem_filter.mpr ⟨mem_allAssignments n _, by simp [h0, h3]⟩
          · exact List.mem_filter.mpr ⟨mem_allAssignments n _, by
              rw [xorVec_assoc]; simp [h2, h1]⟩
          · rw [← xorVec_assoc, xorVec_self, zero_xorVec]
        · -- f x = true, f (x ⊕ w) = true, f (x ⊕ u) = false, f (x ⊕ u ⊕ w) = false!
          refine ⟨xorVec x u, x, ?_, ?_, ?_⟩
          · exact List.mem_filter.mpr ⟨mem_allAssignments n _, by
              rw [xorVec_assoc]; simp [h2, h1]⟩
          · exact List.mem_filter.mpr ⟨mem_allAssignments n _, by simp [h0, h3]⟩
          · rw [xorVec_comm (xorVec x u), ← xorVec_assoc, xorVec_self, zero_xorVec]
      rcases hex_ab with ⟨a, bv, haA, hbvB, hab_u⟩
      have ha'A : xorVec a w ∈ A w := by
        have hfa := (List.mem_filter.mp haA).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfa
        exact List.mem_filter.mpr ⟨mem_allAssignments n _, by
          rw [xorVec_cancel_right]; simp [hfa.1, hfa.2]⟩
      have hbv'B : xorVec bv w ∈ B w := hB_cl bv hbvB
      have hab'_u : xorVec (xorVec a w) (xorVec bv w) = u := by
        rw [xorVec_assoc, xorVec_comm w (xorVec bv w), xorVec_assoc, xorVec_self, xorVec_zero, hab_u]
      let p1 : (Fin n → Bool) × (Fin n → Bool) := (a, bv)
      let p2 : (Fin n → Bool) × (Fin n → Bool) := (xorVec a w, xorVec bv w)
      have hp12 : p1 ≠ p2 := fun h => hfpf a (congrArg Prod.fst h).symm
      have hp1_mem : p1 ∈ pairs.filter (fun p => decide (xorVec p.1 p.2 = u)) :=
        List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, haA, List.mem_map.mpr ⟨bv, hbvB, rfl⟩⟩, by simp [p1, hab_u]⟩
      have hp2_mem : p2 ∈ pairs.filter (fun p => decide (xorVec p.1 p.2 = u)) :=
        List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨xorVec a w, ha'A, List.mem_map.mpr ⟨xorVec bv w, hbv'B, rfl⟩⟩, by simp [p2, hab'_u]⟩
      rcases list_split_mem p1 _ hp1_mem with ⟨lA, lB, hsplit⟩
      have hp2_in : p2 ∈ lA ++ lB := by
        rw [hsplit] at hp2_mem
        rcases List.mem_append.mp hp2_mem with hA | hB
        · exact List.mem_append_left _ hA
        · rcases List.mem_cons.mp hB with heq | hB'
          · exact absurd heq.symm hp12
          · exact List.mem_append_right _ hB'
      have hpos_AB : 1 ≤ (lA ++ lB).length := List.length_pos_of_mem hp2_in
      rw [hsplit, List.length_append, List.length_cons]
      rw [List.length_append] at hpos_AB
      omega
    -- Sum fiber sizes over `targets`: `2 * |targets| ≤ ∑_{u ∈ targets} |fiber u| ≤ |pairs|`!
    have hfiber_sum_le : ∀ (ts : List (Fin n → Bool)), ts.Nodup →
        ts.foldl (fun acc u => acc + (pairs.filter (fun p => decide (xorVec p.1 p.2 = u))).length) 0 ≤ pairs.length := by
      have hgen : ∀ (ps : List ((Fin n → Bool) × (Fin n → Bool))) (ts : List (Fin n → Bool)), ts.Nodup →
          ts.foldl (fun acc u => acc + (ps.filter (fun p => decide (xorVec p.1 p.2 = u))).length) 0 ≤ ps.length := by
        intro ps
        induction ps with
        | nil =>
          intro ts hnd; clear hnd; induction ts with
          | nil => exact Nat.le_refl 0
          | cons _ _ iht => simpa using iht
        | cons p ps ih =>
          intro ts hnd
          have hstep : ∀ (l : List (Fin n → Bool)), l.Nodup →
              l.foldl (fun acc u => acc + ((p :: ps).filter (fun q => decide (xorVec q.1 q.2 = u))).length) 0 ≤
              l.foldl (fun acc u => acc + (ps.filter (fun q => decide (xorVec q.1 q.2 = u))).length) 0 +
              (if xorVec p.1 p.2 ∈ l then 1 else 0) := by
            intro l hndl
            induction l with
            | nil => simp
            | cons u us ihl =>
              rw [List.nodup_cons] at hndl
              rw [List.foldl_cons, List.foldl_cons, Nat.zero_add, Nat.zero_add]
              rw [Circuit.foldl_add_shift us (fun v => ((p :: ps).filter (fun q => decide (xorVec q.1 q.2 = v))).length),
                  Circuit.foldl_add_shift us (fun v => (ps.filter (fun q => decide (xorVec q.1 q.2 = v))).length)]
              have hhead : ((p :: ps).filter (fun q => decide (xorVec q.1 q.2 = u))).length =
                  (if xorVec p.1 p.2 = u then 1 else 0) +
                  (ps.filter (fun q => decide (xorVec q.1 q.2 = u))).length := by
                rw [List.filter_cons]
                by_cases hpu : xorVec p.1 p.2 = u
                · simp [hpu]; omega
                · simp [hpu]
              rw [hhead]
              have hrec := ihl hndl.2
              simp only [List.mem_cons]
              by_cases hu : xorVec p.1 p.2 = u
              · subst hu
                have hnot : xorVec p.1 p.2 ∉ us := hndl.1
                simp only [↓reduceIte, true_or]
                simp only [hnot, ↓reduceIte] at hrec
                omega
              · simp only [hu, ↓reduceIte, false_or]
                omega
          have h1 := hstep ts hnd
          have h2 := ih ts hnd
          have h3 : (if xorVec p.1 p.2 ∈ ts then 1 else 0) ≤ 1 := by split <;> omega
          simp only [List.length_cons]; omega
      exact hgen pairs
    have h2_le_sum : 2 * targets.length ≤
        targets.foldl (fun acc u => acc + (pairs.filter (fun p => decide (xorVec p.1 p.2 = u))).length) 0 := by
      have hgen : ∀ (ts : List (Fin n → Bool)) (g : (Fin n → Bool) → Nat),
          (∀ u ∈ ts, 2 ≤ g u) → 2 * ts.length ≤ ts.foldl (fun acc u => acc + g u) 0 := by
        intro ts g h2; induction ts with
        | nil => simp
        | cons u us ih =>
          simp only [List.length_cons, List.foldl_cons, Nat.zero_add]
          rw [Circuit.foldl_add_shift us g]
          have h1 := h2 u List.mem_cons_self
          have hrec := ih (fun z hz => h2 z (List.mem_cons_of_mem u hz))
          omega
      exact hgen targets _ hhit2
    have hcov_bound : 2 * (2 ^ n - 2) ≤ (A w).length * (B w).length := by
      have h1 := hfiber_sum_le targets htarg_nd
      rw [hpairs_len] at h1
      rw [htarg_len] at h2_le_sum
      omega
    -- 7. Translate into `b` and `M = 2^(n-1)` and contradict `hcheck k hwt`!
    let M := 2 ^ (n - 1)
    have hk_le : k ≤ M := hwt
    have hpow2' : 2 ^ n = 2 * M := hpow2
    have hA_eq : (A w).length = 2 * (M - k + b) := by
      have h1 := hAB_rel w
      omega
    have hprod : M - 1 ≤ b * (M - k + b) := by
      rw [hA_eq, hb_eq] at hcov_bound
      have hmul : 2 * (M - k + b) * (2 * b) = 4 * (b * (M - k + b)) := by
        rw [Nat.mul_comm (2 * (M - k + b)) (2 * b), Nat.mul_assoc, ← Nat.mul_assoc b 2,
            Nat.mul_comm b 2, Nat.mul_assoc 2, ← Nat.mul_assoc 2 2]
      rw [hmul] at hcov_bound
      have : 2 * (2 ^ n - 2) = 4 * (M - 1) := by omega
      omega
    have hb_le : b ≤ k * (k - 1) / (2 * (2 ^ n - 1)) := by
      rw [hb_eq] at hw_pig
      have hpos : 0 < 2 * (2 ^ n - 1) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
        simp at this; omega
      have hmul : 2 * (2 ^ n - 1) * b ≤ k * (k - 1) := by
        have : (2 ^ n - 1) * (2 * b) = 2 * (2 ^ n - 1) * b := by
          rw [Nat.mul_comm (2 ^ n - 1) (2 * b), Nat.mul_assoc, Nat.mul_comm b, ← Nat.mul_assoc]
        omega
      exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hmul)
    have hmono : b * (M - k + b) ≤
        (k * (k - 1) / (2 * (2 ^ n - 1))) * (M - k + k * (k - 1) / (2 * (2 ^ n - 1))) :=
      Nat.mul_le_mul hb_le (Nat.add_le_add_left hb_le (M - k))
    have hlt := hcheck k hwt
    dsimp [M] at hprod hmono
    omega
  intro f hR
  by_cases hwt : ((allAssignments n).filter f).length ≤ 2 ^ (n - 1)
  · exact hmain f hwt hR
  · have hcompl_wt : ((allAssignments n).filter (fun x => !(f x))).length ≤ 2 ^ (n - 1) := by
      have hsum : ∀ l : List (Fin n → Bool),
          (l.filter f).length + (l.filter (fun x => !(f x))).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons x tl ih => simp only [List.filter_cons, List.length_cons]; cases f x <;> simp <;> omega
      have h1 := hsum (allAssignments n)
      rw [allAssignments_length n] at h1
      have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
        omega
      omega
    exact hmain (fun x => !(f x)) hcompl_wt (R_t_zero_compl hR)

/-- **v17 Theorem (4-Input Full `R_0` Impossibility):**
    No 4-input Boolean truth table passes the full affine pair test `R_0`. -/
theorem no_four_input_R0 : ∀ f : (Fin 4 → Bool) → Bool, ¬ R_t 0 f := by
  apply no_R0_of_pigeonhole_bound 4 (by omega)
  intro k hk
  have hdec : ∀ k : Fin 9,
      let b := k.val * (k.val - 1) / (2 * (2 ^ 4 - 1))
      b * (2 ^ 3 - k.val + b) < 2 ^ 3 - 1 := by decide
  exact hdec ⟨k, by omega⟩

/-- **v17 Theorem (5-Input Full `R_0` Impossibility):**
    All `2^32` five-input Boolean truth tables fail the full affine pair test `R_0`. -/
theorem no_five_input_R0 : ∀ f : (Fin 5 → Bool) → Bool, ¬ R_t 0 f := by
  apply no_R0_of_pigeonhole_bound 5 (by omega)
  intro k hk
  have hdec : ∀ k : Fin 17,
      let b := k.val * (k.val - 1) / (2 * (2 ^ 5 - 1))
      b * (2 ^ 4 - k.val + b) < 2 ^ 4 - 1 := by decide
  exact hdec ⟨k, by omega⟩

end McspLean
