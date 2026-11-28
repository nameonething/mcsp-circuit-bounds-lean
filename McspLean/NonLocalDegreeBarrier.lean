import McspLean.B2Circuit
import McspLean.CircuitCounting

/-!
# Unconditional Non-Local Polynomial & Affine Reduction Barriers for Exact Total $B_2$-MCSP

Zero-dependency Lean 4 formalization of MCSP v21 §4 (Lemma 4, Theorem 4, Affine Circuit-Budget
Lower Bound, and Fixed-Count Deduplicated Slice Strengthening):

1. **Finite-List XOR & Involution Cancellation (`xorOver_involution_eq_fixed`):**
   For any involution `τ` preserving a duplicate-free finite domain and a Boolean predicate `f`,
   all non-fixed orbits cancel in `⊕`, reducing `xorOver l f` to fixed points.
2. **Multilinear $\mathbb F_2$-Polynomials & Degree Composition (`theorem_4_feature_degree_bound`):**
   Every Boolean function factoring through `r` Boolean features of multilinear $\mathbb F_2$-degree
   at most `D` has degree at most `D * r`; hence any function with nonzero top-degree coefficient
   (`topCoeff M f = true`) satisfies `M ≤ D * r`.
3. **Full 3-CNF Clause-Mask Top Degree (`lemma_4_topCoeff_satMask`, `lemma_4_sat_degree_ge`):**
   Iterating the `v` commuting coordinate sign-flip involutions shows that the empty formula `0^M`
   is the unique sign-flip-fixed satisfiable clause mask on `M = 8 * choose3 v` clauses, proving
   `topCoeff (clauseCount v) (satMask v) = true` and `deg(satMask v) = 8 * choose3 v`.
4. **Unconditional Non-Local $B_2$-MCSP Reduction Barriers (`theorem_4_mcsp_degree_rank`,
   `theorem_4_mcsp_table_length`, `theorem_4_affine_circuit_count`, `theorem_4_affine_budget_linear_log`):**
   Modulo output complementation (which preserves `Circuit.SizeLe`), any exact fixed-parameter
   reduction to `B₂`-MCSP whose normalized output differences lie in the affine span of `r`
   degree-`≤ D` features satisfies `8 * choose3 v ≤ D * r` and `8 * choose3 v ≤ D * (2^q - 1)` —
   with **zero locality** and **zero complexity assumptions**. For affine (`D = 1`) maps, the
   normalized map is injective and maps the `2^(7 * choose3 v)` subsets of clauses satisfied by
   `0^v` into distinct YES tables, forcing `2^(7 * choose3 v) ≤ circuitCountBound q s` and
   `7 * choose3 v ≤ (2 * q + 4) * s + 2 * q + 1` (i.e., `s = Ω(v³ / log v)`).
5. **Fixed-Count Deduplicated Slice Strengthening (`padMask_weight_eq`, `padMask_all_vars_occur`,
   `satMask_padMask_iff`, `theorem_4_fixed_count_degree_rank`, `theorem_4_fixed_count_affine_circuit_count`):**
   For all `v ≥ 3`, an explicit degree-preserving affine embedding maps the `2^M` clause cube into
   formulas on exactly `3 * v` occurring variables and `8 * choose3 v + v` distinct clauses,
   transferring all degree, rank, and affine circuit-budget bounds to reductions whose parameters
   `(q, s)` depend on `(numVars, numClauses)`.
-/

namespace McspLean

/-! ### 0. Zero-Dependency `List.Nodup` Helpers -/

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (l : List α) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2⟩
    rintro ⟨x, hx, hfx⟩
    exact hnd.1 ((hinj x a hfx) ▸ hx)

theorem nodup_filter {α : Type} (p : α → Bool) (l : List α) (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩

private theorem filter_eq_nil_of_false {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, h a List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

/-! ### 1. Finite-List XOR & Involution Cancellation -/

/-- Fold XOR of a Boolean function `f` across a list `l`. -/
def xorOver {α : Type} (l : List α) (f : α → Bool) : Bool :=
  l.foldr (fun x acc => f x ^^ acc) false

@[simp] theorem xorOver_nil {α : Type} (f : α → Bool) : xorOver [] f = false := rfl

@[simp] theorem xorOver_cons {α : Type} (a : α) (l : List α) (f : α → Bool) :
    xorOver (a :: l) f = (f a ^^ xorOver l f) := rfl

theorem xorOver_append {α : Type} (l1 l2 : List α) (f : α → Bool) :
    xorOver (l1 ++ l2) f = (xorOver l1 f ^^ xorOver l2 f) := by
  induction l1 with
  | nil => simp [xorOver]
  | cons a rest ih =>
    simp only [List.cons_append, xorOver_cons, ih, Bool.xor_assoc]

theorem xorOver_congr {α : Type} (l : List α) (f g : α → Bool) (h : ∀ x ∈ l, f x = g x) :
    xorOver l f = xorOver l g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [xorOver_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem xorOver_false {α : Type} (l : List α) (f : α → Bool) (h : ∀ x ∈ l, f x = false) :
    xorOver l f = false := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [xorOver_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    rfl

theorem xorOver_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorOver l (fun x => f x ^^ g x) = (xorOver l f ^^ xorOver l g) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [xorOver_cons, ih]
    cases f a <;> cases g a <;> cases xorOver rest f <;> cases xorOver rest g <;> rfl

theorem xorOver_split {α : Type} (l1 l2 : List α) (a : α) (f : α → Bool) :
    xorOver (l1 ++ a :: l2) f = (f a ^^ xorOver (l1 ++ l2) f) := by
  rw [xorOver_append, xorOver_cons, xorOver_append]
  cases xorOver l1 f <;> cases f a <;> cases xorOver l2 f <;> rfl

/-- If `f` is `true` at a unique element `x0` of a `Nodup` list `l`, then `xorOver l f = true`. -/
theorem xorOver_single_true {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (x0 : α) (hx0 : x0 ∈ l) (f : α → Bool) (ht : f x0 = true)
    (hf : ∀ x ∈ l, x ≠ x0 → f x = false) :
    xorOver l f = true := by
  rcases list_split_mem x0 l hx0 with ⟨l1, l2, rfl⟩
  rw [xorOver_split, ht]
  have hrest : xorOver (l1 ++ l2) f = false := by
    apply xorOver_false
    intro x hx
    have hne : x ≠ x0 := by
      intro heq
      subst heq
      rw [nodup_append_iff] at hnd
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hnd.2.2 x hx1 List.mem_cons_self
      · rw [List.nodup_cons] at hnd
        exact hnd.2.1.1 hx2
    have hmem : x ∈ l1 ++ x0 :: l2 := by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact List.mem_append_left _ hx1
      · exact List.mem_append_right _ (List.mem_cons_of_mem x0 hx2)
    exact hf x hmem hne
  rw [hrest]; rfl

/-- Strong-induction helper for involution cancellation on `Nodup` lists. -/
private theorem xorOver_involution_aux {α : Type} [DecidableEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.Nodup →
      ∀ (τ : α → α) (f : α → Bool),
        (∀ x ∈ l, τ (τ x) = x) →
        (∀ x ∈ l, τ x ∈ l) →
        (∀ x ∈ l, f (τ x) = f x) →
        xorOver l f = xorOver (l.filter (fun x => decide (τ x = x))) f
  | 0, l, hlen, _, _, _, _, _, _ => by
    cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | n + 1, l, hlen, hnd, τ, f, hinv, hclosed, hpres => by
    cases l with
    | nil => rfl
    | cons a rest =>
      rw [List.nodup_cons] at hnd
      by_cases hfix : τ a = a
      · have hclosed_rest : ∀ x ∈ rest, τ x ∈ rest := by
          intro x hx
          have hmem := hclosed x (List.mem_cons_of_mem a hx)
          rcases List.mem_cons.mp hmem with heq | hrest
          · have hxa : x = a := by
              have h1 := hinv x (List.mem_cons_of_mem a hx)
              rw [heq, hfix] at h1
              exact h1.symm
            exact absurd (hxa ▸ hx) hnd.1
          · exact hrest
        have hrec := xorOver_involution_aux n rest (by simp at hlen; omega) hnd.2 τ f
          (fun x hx => hinv x (List.mem_cons_of_mem a hx))
          hclosed_rest
          (fun x hx => hpres x (List.mem_cons_of_mem a hx))
        have hda : decide (τ a = a) = true := decide_eq_true hfix
        rw [List.filter_cons, hda]
        simp only [↓reduceIte, xorOver_cons, hrec]
      · have hta_mem : τ a ∈ rest := by
          have hmem := hclosed a List.mem_cons_self
          rcases List.mem_cons.mp hmem with heq | hrest
          · exact absurd heq hfix
          · exact hrest
        rcases list_split_mem (τ a) rest hta_mem with ⟨l1, l2, hrest_eq⟩
        subst hrest_eq
        let rest' := l1 ++ l2
        have hnd_rest' : rest'.Nodup := by
          have hnd1 := hnd.2
          rw [nodup_append_iff] at hnd1 ⊢
          rw [List.nodup_cons] at hnd1
          refine ⟨hnd1.1, hnd1.2.1.2, ?_⟩
          intro x hx1 hx2
          exact hnd1.2.2 x hx1 (List.mem_cons_of_mem (τ a) hx2)
        have hsub : ∀ x ∈ rest', x ∈ a :: (l1 ++ τ a :: l2) := by
          intro x hx
          apply List.mem_cons_of_mem
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem (τ a) h2)
        have hta_not_rest' : τ a ∉ rest' := by
          have hnd1 := hnd.2
          rw [nodup_append_iff] at hnd1
          rw [List.nodup_cons] at hnd1
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hnd1.2.2 (τ a) h1 List.mem_cons_self
          · exact hnd1.2.1.1 h2
        have ha_not_rest' : a ∉ rest' := fun hmem =>
          hnd.1 (by
            rcases List.mem_append.mp hmem with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem (τ a) h2))
        have hclosed' : ∀ x ∈ rest', τ x ∈ rest' := by
          intro x hx
          have hmem := hclosed x (hsub x hx)
          rcases List.mem_cons.mp hmem with heq | hrest
          · have : x = τ a := by
              have h1 := hinv x (hsub x hx)
              rw [heq] at h1
              exact h1.symm
            exact absurd (this ▸ hx) hta_not_rest'
          · rcases List.mem_append.mp hrest with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_cons.mp h2 with heq | h2'
              · have : x = a := by
                  have h1 := hinv x (hsub x hx)
                  rw [heq, hinv a List.mem_cons_self] at h1
                  exact h1.symm
                exact absurd (this ▸ hx) ha_not_rest'
              · exact List.mem_append_right _ h2'
        have hlen' : rest'.length ≤ n := by
          simp only [rest', List.length_cons, List.length_append] at hlen ⊢
          omega
        have hrec := xorOver_involution_aux n rest' hlen' hnd_rest' τ f
          (fun x hx => hinv x (hsub x hx))
          hclosed'
          (fun x hx => hpres x (hsub x hx))
        have hlhs : xorOver (a :: (l1 ++ τ a :: l2)) f = xorOver rest' f := by
          rw [xorOver_cons, xorOver_split, hpres a List.mem_cons_self]
          cases f a <;> cases xorOver rest' f <;> rfl
        have hnotfix_ta : ¬ (τ (τ a) = τ a) := by
          rw [hinv a List.mem_cons_self]
          exact fun h => hfix h.symm
        have hda : decide (τ a = a) = false := decide_eq_false hfix
        have hdta : decide (τ (τ a) = τ a) = false := decide_eq_false hnotfix_ta
        have hfilt : (a :: (l1 ++ τ a :: l2)).filter (fun x => decide (τ x = x)) =
            rest'.filter (fun x => decide (τ x = x)) := by
          simp only [rest', List.filter_cons, List.filter_append, hda, hdta,
            Bool.false_eq_true, ↓reduceIte]
        rw [hlhs, hfilt]
        exact hrec

/-- **Involution Cancellation Lemma:** Any `f`-preserving involution `τ` on a `Nodup` list `l`
    cancels all non-fixed orbits in `xorOver l f`. -/
theorem xorOver_involution_eq_fixed {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (τ : α → α) (f : α → Bool)
    (hinv : ∀ x ∈ l, τ (τ x) = x)
    (hclosed : ∀ x ∈ l, τ x ∈ l)
    (hpres : ∀ x ∈ l, f (τ x) = f x) :
    xorOver l f = xorOver (l.filter (fun x => decide (τ x = x))) f :=
  xorOver_involution_aux l.length l (Nat.le_refl _) hnd τ f hinv hclosed hpres

/-- Fixed-point-free involution cancellation: `xorOver l f = false`. -/
theorem xorOver_fpf_involution {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (τ : α → α) (f : α → Bool)
    (hinv : ∀ x ∈ l, τ (τ x) = x)
    (hclosed : ∀ x ∈ l, τ x ∈ l)
    (hpres : ∀ x ∈ l, f (τ x) = f x)
    (hfpf : ∀ x ∈ l, τ x ≠ x) :
    xorOver l f = false := by
  rw [xorOver_involution_eq_fixed l hnd τ f hinv hclosed hpres]
  have hempty : l.filter (fun x => decide (τ x = x)) = [] :=
    filter_eq_nil_of_false _ l (fun x hx => decide_eq_false (hfpf x hx))
  rw [hempty]; rfl

/-! ### 2. Multilinear $\mathbb F_2$-Polynomials, Top Coefficient, & Composition Bound -/

/-- Evaluate a monomial (list of coordinate indices, possibly with repeats since `x_i² = x_i`). -/
def evalMonomial {M : Nat} (S : List (Fin M)) (x : Fin M → Bool) : Bool :=
  S.all (fun i => x i)

theorem evalMonomial_congr {M : Nat} (S : List (Fin M)) (x y : Fin M → Bool)
    (h : ∀ i ∈ S, x i = y i) : evalMonomial S x = evalMonomial S y := by
  induction S with
  | nil => rfl
  | cons a rest ih =>
    simp only [evalMonomial, List.all_cons] at ih ⊢
    rw [h a List.mem_cons_self, ih (fun i hi => h i (List.mem_cons_of_mem a hi))]

/-- Evaluate a multilinear $\mathbb F_2$-polynomial given as an XOR of monomials. -/
def evalPoly {M : Nat} (P : List (List (Fin M))) (x : Fin M → Bool) : Bool :=
  xorOver P (fun S => evalMonomial S x)

/-- Boolean function `f : (Fin M → Bool) → Bool` has $\mathbb F_2$-multilinear degree at most `D`. -/
def HasDegLe (M D : Nat) (f : (Fin M → Bool) → Bool) : Prop :=
  ∃ P : List (List (Fin M)), (∀ S ∈ P, S.length ≤ D) ∧ (∀ x, evalPoly P x = f x)

/-- Coefficient of the full degree-`M` monomial in the unique ANF of `f`: XOR over all `2^M` inputs. -/
def topCoeff (M : Nat) (f : (Fin M → Bool) → Bool) : Bool :=
  xorOver (allAssignments M) f

theorem hasDegLe_mono {M D1 D2 : Nat} {f : (Fin M → Bool) → Bool}
    (hle : D1 ≤ D2) (h : HasDegLe M D1 f) : HasDegLe M D2 f := by
  rcases h with ⟨P, hdeg, heval⟩
  exact ⟨P, fun S hS => Nat.le_trans (hdeg S hS) hle, heval⟩

theorem hasDegLe_congr {M D : Nat} {f g : (Fin M → Bool) → Bool}
    (heq : ∀ x, f x = g x) (h : HasDegLe M D f) : HasDegLe M D g := by
  rcases h with ⟨P, hdeg, heval⟩
  exact ⟨P, hdeg, fun x => (heval x).trans (heq x)⟩

theorem hasDegLe_const (M : Nat) (c : Bool) : HasDegLe M 0 (fun _ => c) := by
  cases c
  · exact ⟨[], fun _ h => by simp at h, fun _ => rfl⟩
  · exact ⟨[[]], fun S h => by simp at h; subst h; exact Nat.le_refl 0, fun _ => rfl⟩

theorem hasDegLe_coord {M : Nat} (i : Fin M) : HasDegLe M 1 (fun x => x i) :=
  ⟨[[i]], fun S h => by simp at h; subst h; exact Nat.le_refl 1,
   fun x => by simp [evalPoly, evalMonomial, xorOver]⟩

theorem hasDegLe_xor {M D : Nat} {f g : (Fin M → Bool) → Bool}
    (hf : HasDegLe M D f) (hg : HasDegLe M D g) :
    HasDegLe M D (fun x => f x ^^ g x) := by
  rcases hf with ⟨P, hP, hPe⟩
  rcases hg with ⟨Q, hQ, hQe⟩
  refine ⟨P ++ Q, ?_, ?_⟩
  · intro S hS
    rcases List.mem_append.mp hS with h1 | h2
    · exact hP S h1
    · exact hQ S h2
  · intro x
    change xorOver (P ++ Q) (fun S => evalMonomial S x) = (f x ^^ g x)
    rw [xorOver_append]
    have h1 : xorOver P (fun S => evalMonomial S x) = f x := hPe x
    have h2 : xorOver Q (fun S => evalMonomial S x) = g x := hQe x
    rw [h1, h2]

theorem hasDegLe_not {M D : Nat} {f : (Fin M → Bool) → Bool}
    (hf : HasDegLe M D f) : HasDegLe M D (fun x => !f x) := by
  have h1 : HasDegLe M D (fun _ => true) := hasDegLe_mono (Nat.zero_le D) (hasDegLe_const M true)
  exact hasDegLe_congr (fun x => by cases f x <;> rfl) (hasDegLe_xor h1 hf)

theorem evalPoly_map_append {M : Nat} (S1 : List (Fin M)) (Q : List (List (Fin M)))
    (x : Fin M → Bool) :
    evalPoly (Q.map (fun S2 => S1 ++ S2)) x = (evalMonomial S1 x && evalPoly Q x) := by
  induction Q with
  | nil => simp [evalPoly]
  | cons S2 rest ih =>
    simp only [List.map_cons, evalPoly, xorOver_cons] at ih ⊢
    rw [ih]
    have hm : evalMonomial (S1 ++ S2) x = (evalMonomial S1 x && evalMonomial S2 x) := by
      simp [evalMonomial, List.all_append]
    rw [hm]
    cases evalMonomial S1 x <;> cases evalMonomial S2 x <;> cases xorOver rest (fun S => evalMonomial S x) <;> rfl

theorem evalPoly_flatMap_append {M : Nat} (P Q : List (List (Fin M))) (x : Fin M → Bool) :
    evalPoly (P.flatMap (fun S1 => Q.map (fun S2 => S1 ++ S2))) x =
      (evalPoly P x && evalPoly Q x) := by
  induction P with
  | nil => simp [evalPoly]
  | cons S1 rest ih =>
    simp only [List.flatMap_cons, evalPoly, xorOver_append, xorOver_cons] at ih ⊢
    have h1 := evalPoly_map_append S1 Q x
    unfold evalPoly at h1
    rw [h1, ih]
    cases evalMonomial S1 x <;> cases xorOver rest (fun S => evalMonomial S x) <;>
      cases xorOver Q (fun S => evalMonomial S x) <;> rfl

theorem hasDegLe_and {M D1 D2 : Nat} {f g : (Fin M → Bool) → Bool}
    (hf : HasDegLe M D1 f) (hg : HasDegLe M D2 g) :
    HasDegLe M (D1 + D2) (fun x => f x && g x) := by
  rcases hf with ⟨P, hP, hPe⟩
  rcases hg with ⟨Q, hQ, hQe⟩
  refine ⟨P.flatMap (fun S1 => Q.map (fun S2 => S1 ++ S2)), ?_, ?_⟩
  · intro S hS
    rcases List.mem_flatMap.mp hS with ⟨S1, hS1, hmem⟩
    rcases List.mem_map.mp hmem with ⟨S2, hS2, rfl⟩
    rw [List.length_append]
    exact Nat.add_le_add (hP S1 hS1) (hQ S2 hS2)
  · intro x
    rw [evalPoly_flatMap_append, hPe x, hQe x]

theorem hasDegLe_xorOver {α : Type} {M D : Nat} (l : List α)
    (F : α → (Fin M → Bool) → Bool) (hF : ∀ a ∈ l, HasDegLe M D (F a)) :
    HasDegLe M D (fun x => xorOver l (fun a => F a x)) := by
  induction l with
  | nil => exact hasDegLe_mono (Nat.zero_le D) (hasDegLe_const M false)
  | cons a rest ih =>
    have h1 := hF a List.mem_cons_self
    have h2 := ih (fun b hb => hF b (List.mem_cons_of_mem a hb))
    exact hasDegLe_congr (fun _ => rfl) (hasDegLe_xor h1 h2)

theorem hasDegLe_all_features {α : Type} {M D : Nat} (l : List α)
    (F : α → (Fin M → Bool) → Bool) (hF : ∀ a ∈ l, HasDegLe M D (F a)) :
    HasDegLe M (D * l.length) (fun x => l.all (fun a => F a x)) := by
  induction l with
  | nil =>
    simpa [Nat.mul_zero] using hasDegLe_const M true
  | cons a rest ih =>
    have h1 := hF a List.mem_cons_self
    have h2 := ih (fun b hb => hF b (List.mem_cons_of_mem a hb))
    have h3 := hasDegLe_and h1 h2
    have hdeg : D + D * rest.length = D * (a :: rest).length := by
      simp only [List.length_cons, Nat.mul_succ]; omega
    rw [hdeg] at h3
    exact hasDegLe_congr (fun _ => by simp) h3

/-- **Composition Degree Bound:** Any Boolean function `Δ(B_0(x), ..., B_{r-1}(x))` factoring
    through `r` Boolean features each of degree `≤ D` has multilinear degree `≤ D * r`. -/
theorem hasDegLe_of_factor {M r D : Nat}
    (B : Fin r → (Fin M → Bool) → Bool) (hB : ∀ j, HasDegLe M D (B j))
    (Δ : (Fin r → Bool) → Bool) :
    HasDegLe M (D * r) (fun x => Δ (fun j => B j x)) := by
  let ind : (Fin r → Bool) → (Fin M → Bool) → Bool := fun u x =>
    (List.finRange r).all (fun j => if u j then B j x else !(B j x))
  have hind_deg : ∀ u, HasDegLe M (D * r) (ind u) := by
    intro u
    have h := hasDegLe_all_features (List.finRange r)
      (fun j x => if u j then B j x else !(B j x))
      (fun j _ => by cases u j; exact hasDegLe_not (hB j); exact hB j)
    simpa [List.length_finRange] using h
  have hterm_deg : ∀ u ∈ allAssignments r,
      HasDegLe M (D * r) (fun x => if Δ u then ind u x else false) := by
    intro u _
    cases Δ u
    · exact hasDegLe_mono (Nat.zero_le _) (hasDegLe_const M false)
    · exact hind_deg u
  have hsum := hasDegLe_xorOver (allAssignments r)
    (fun u x => if Δ u then ind u x else false) hterm_deg
  apply hasDegLe_congr _ hsum
  intro x
  let y : Fin r → Bool := fun j => B j x
  have hind_eq : ∀ u : Fin r → Bool, ind u x = decide (u = y) := by
    intro u
    by_cases huy : u = y
    · subst huy
      simp only [ind, decide_true, List.all_eq_true]
      intro j _
      dsimp only [y]
      by_cases hb : B j x = true <;> simp [hb]
    · simp only [ind, huy, decide_false]
      cases h : (List.finRange r).all (fun j => if u j then B j x else !B j x)
      · rfl
      · exfalso; apply huy; funext j
        have hj := (List.all_eq_true.mp h) j (List.mem_finRange j)
        dsimp only [y]
        cases hu : u j <;> cases hb : B j x <;> simp [hu, hb] at hj ⊢
  change xorOver (allAssignments r) (fun u => if Δ u then ind u x else false) = Δ y
  cases hΔy : Δ y
  · apply xorOver_false
    intro u _
    rw [hind_eq u]
    by_cases huy : u = y
    · subst huy; simp [hΔy]
    · simp [huy]
  · apply xorOver_single_true (allAssignments r) (nodup_allAssignments r) y (mem_allAssignments r y)
    · rw [hΔy, hind_eq y]; simp
    · intro u _ hne
      rw [hind_eq u]; simp [hne]

/-- Any monomial of length `< M` misses some coordinate and therefore has `topCoeff = false`. -/
theorem topCoeff_evalMonomial_false {M : Nat} (S : List (Fin M)) (hlt : S.length < M) :
    topCoeff M (evalMonomial S) = false := by
  have hex : ∃ j : Fin M, j ∉ S := by
    exact Classical.byContradiction (fun hno => by
      have hcov : ∀ j ∈ List.finRange M, ∃ s ∈ S, s = j := by
        intro j _
        exact Classical.byContradiction (fun hnot => hno ⟨j, fun hmem => hnot ⟨j, hmem, rfl⟩⟩)
      have hle := nodup_length_le_of_cover' (fun s : Fin M => s) (List.finRange M) S
        (List.nodup_finRange M) hcov
      rw [List.length_finRange] at hle
      omega)
  rcases hex with ⟨j, hj⟩
  let τ : (Fin M → Bool) → (Fin M → Bool) := fun x i => if i = j then !x i else x i
  unfold topCoeff
  apply xorOver_fpf_involution (allAssignments M) (nodup_allAssignments M) τ (evalMonomial S)
  · intro x _
    funext i
    by_cases hij : i = j
    · subst hij; simp [τ]
    · simp [τ, hij]
  · intro x _; exact mem_allAssignments M (τ x)
  · intro x _
    apply evalMonomial_congr
    intro i hi
    have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    simp [τ, hne]
  · intro x _ heq
    have h1 := congrFun heq j
    simp only [τ, ↓reduceIte] at h1
    cases hx : x j <;> simp [hx] at h1

theorem topCoeff_evalPoly_false {M : Nat} (P : List (List (Fin M)))
    (hdeg : ∀ S ∈ P, S.length < M) :
    topCoeff M (evalPoly P) = false := by
  induction P with
  | nil =>
    unfold topCoeff evalPoly
    exact xorOver_false _ _ (fun _ _ => rfl)
  | cons S rest ih =>
    unfold topCoeff evalPoly
    simp only [xorOver_cons]
    rw [xorOver_xor]
    have h1 := topCoeff_evalMonomial_false S (hdeg S List.mem_cons_self)
    have h2 := ih (fun S' hS' => hdeg S' (List.mem_cons_of_mem S hS'))
    unfold topCoeff at h1 h2
    unfold evalPoly at h2
    rw [h1, h2]; rfl

/-- If `f` has `topCoeff M f = true` and `HasDegLe M D f`, then `M ≤ D`. -/
theorem degree_ge_of_topCoeff {M D : Nat} {f : (Fin M → Bool) → Bool}
    (htop : topCoeff M f = true) (hdeg : HasDegLe M D f) : M ≤ D := by
  rcases hdeg with ⟨P, hP, hPe⟩
  exact Classical.byContradiction (fun hlt => by
    have hDM : D < M := by omega
    have hfalse := topCoeff_evalPoly_false P (fun S hS => Nat.lt_of_le_of_lt (hP S hS) hDM)
    have hcongr : topCoeff M (evalPoly P) = topCoeff M f :=
      xorOver_congr (allAssignments M) _ _ (fun x _ => hPe x)
    rw [hcongr, htop] at hfalse
    cases hfalse)

/-- **Abstract Feature Degree–Rank Bound (v21 Theorem 4 Core):**
    If `topCoeff M f = true` and `f` factors through `r` Boolean features of degree `≤ D`
    with **any** decoder `Δ`, then `M ≤ D * r`. -/
theorem theorem_4_feature_degree_bound {M r D : Nat} {f : (Fin M → Bool) → Bool}
    (htop : topCoeff M f = true)
    (B : Fin r → (Fin M → Bool) → Bool) (hB : ∀ j, HasDegLe M D (B j))
    (Δ : (Fin r → Bool) → Bool) (hfac : ∀ x, f x = Δ (fun j => B j x)) :
    M ≤ D * r := by
  have hdeg : HasDegLe M (D * r) f :=
    hasDegLe_congr (fun x => (hfac x).symm) (hasDegLe_of_factor B hB Δ)
  exact degree_ge_of_topCoeff htop hdeg

/-! ### 3. Full 3-CNF Clause-Mask Cube (`8 * choose3 v`) & Exact Top Degree (Lemma 4) -/

/-- Exact binomial coefficients `C(v, 2)` and `C(v, 3)` in pure `Nat`. -/
def choose2 (v : Nat) : Nat := v * (v - 1) / 2
def choose3 (v : Nat) : Nat := v * (v - 1) * (v - 2) / 6

private theorem mul_succ_pred (k : Nat) : (k + 1) * k = k * (k - 1) + 2 * k := by
  cases k with
  | zero => decide
  | succ m =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    calc (m + 1 + 1) * (m + 1)
        = (m + 2) * (m + 1) := rfl
      _ = m * (m + 1) + 2 * (m + 1) := Nat.add_mul m 2 (m + 1)
      _ = (m + 1) * m + 2 * (m + 1) := by rw [Nat.mul_comm m (m + 1)]

private theorem two_mul_choose2 (v : Nat) : 2 * choose2 v = v * (v - 1) := by
  unfold choose2
  induction v with
  | zero => decide
  | succ k ih =>
    have hdiv : 2 ∣ k * (k - 1) := ⟨k * (k - 1) / 2, ih.symm⟩
    have hdiv' : 2 ∣ (k + 1) * k := by
      rcases hdiv with ⟨q, hq⟩
      refine ⟨q + k, ?_⟩
      rw [mul_succ_pred k, hq, Nat.mul_add]
    simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' hdiv'

private theorem choose2_succ (v : Nat) : choose2 (v + 1) = choose2 v + v := by
  have h1 := two_mul_choose2 (v + 1)
  have h2 := two_mul_choose2 v
  have h3 := mul_succ_pred v
  simp only [Nat.add_sub_cancel] at h1
  omega

private theorem triple_prod_step (k : Nat) :
    (k + 1) * k * (k - 1) = k * (k - 1) * (k - 2) + 3 * (k * (k - 1)) := by
  cases k with
  | zero => decide
  | succ m =>
    cases m with
    | zero => decide
    | succ r =>
      have h1 : r + 1 + 1 - 1 = r + 1 := by omega
      have h2 : r + 1 + 1 - 2 = r := by omega
      rw [h1, h2]
      calc (r + 1 + 1 + 1) * (r + 1 + 1) * (r + 1)
          = (r + 3) * ((r + 2) * (r + 1)) := Nat.mul_assoc (r + 3) (r + 2) (r + 1)
        _ = r * ((r + 2) * (r + 1)) + 3 * ((r + 2) * (r + 1)) := Nat.add_mul r 3 _
        _ = (r + 2) * (r + 1) * r + 3 * ((r + 2) * (r + 1)) := by rw [Nat.mul_comm r]

private theorem six_mul_choose3 (v : Nat) : 6 * choose3 v = v * (v - 1) * (v - 2) := by
  unfold choose3
  induction v with
  | zero => decide
  | succ k ih =>
    have hdiv : 6 ∣ k * (k - 1) * (k - 2) := ⟨k * (k - 1) * (k - 2) / 6, ih.symm⟩
    have hdiv2 : 2 ∣ k * (k - 1) := ⟨choose2 k, (two_mul_choose2 k).symm⟩
    have hdiv' : 6 ∣ (k + 1) * k * (k - 1) := by
      rcases hdiv with ⟨q1, hq1⟩
      rcases hdiv2 with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      rw [triple_prod_step k, hq1, hq2]; omega
    have hsub : k + 1 - 2 = k - 1 := by omega
    simpa [Nat.add_sub_cancel, hsub] using Nat.mul_div_cancel' hdiv'

theorem choose3_succ (v : Nat) : choose3 (v + 1) = choose3 v + choose2 v := by
  have h1 := six_mul_choose3 (v + 1)
  have h2 := six_mul_choose3 v
  have h3 := two_mul_choose2 v
  have h4 := triple_prod_step v
  have hsub : v + 1 - 2 = v - 1 := by omega
  simp only [Nat.add_sub_cancel, hsub] at h1
  omega

/-- Key combinatorial inequality for fixed-count padding: `8 * C(v, 3) ≤ C(2v, 3)` for all `v ≥ 3`. -/
theorem eight_mul_choose3_le_choose3_two_mul (v : Nat) (hv : 3 ≤ v) :
    8 * choose3 v ≤ choose3 (2 * v) := by
  have h1 := six_mul_choose3 v
  have h2 := six_mul_choose3 (2 * v)
  have h2v : 2 * v - 2 = 2 * (v - 1) := by omega
  have hlt : 2 * (v - 2) ≤ 2 * v - 1 := by omega
  have hlhs : 8 * (v * (v - 1) * (v - 2)) = 4 * (v * (v - 1)) * (2 * (v - 2)) := by
    calc 8 * (v * (v - 1) * (v - 2))
        = (4 * 2) * (v * (v - 1) * (v - 2)) := rfl
      _ = 4 * (2 * ((v * (v - 1)) * (v - 2))) := Nat.mul_assoc 4 2 _
      _ = 4 * ((v * (v - 1)) * (2 * (v - 2))) := by rw [Nat.mul_left_comm 2]
      _ = 4 * (v * (v - 1)) * (2 * (v - 2)) := (Nat.mul_assoc 4 _ _).symm
  have hrhs : 2 * v * (2 * v - 1) * (2 * (v - 1)) = 4 * (v * (v - 1)) * (2 * v - 1) := by
    calc 2 * v * (2 * v - 1) * (2 * (v - 1))
        = (2 * v * (2 * (v - 1))) * (2 * v - 1) := by rw [Nat.mul_right_comm]
      _ = (2 * (v * (2 * (v - 1)))) * (2 * v - 1) := by rw [Nat.mul_assoc 2 v]
      _ = (2 * (2 * (v * (v - 1)))) * (2 * v - 1) := by rw [Nat.mul_left_comm v 2]
      _ = ((2 * 2) * (v * (v - 1))) * (2 * v - 1) := by rw [← Nat.mul_assoc 2 2]
      _ = 4 * (v * (v - 1)) * (2 * v - 1) := rfl
  have hstep : 8 * (v * (v - 1) * (v - 2)) ≤ 2 * v * (2 * v - 1) * (2 * v - 2) := by
    rw [h2v, hlhs, hrhs]
    exact Nat.mul_le_mul_left _ hlt
  omega

/-- Ordered pairs `(a, b)` with `a < b < v`. -/
structure Pair (v : Nat) where
  a : Fin v
  b : Fin v
  hab : a.val < b.val
  deriving DecidableEq

/-- Ordered triples `(a, b, c)` with `a < b < c < v`. -/
structure Triple (v : Nat) where
  a : Fin v
  b : Fin v
  c : Fin v
  hab : a.val < b.val
  hbc : b.val < c.val
  deriving DecidableEq

def allPairs : (v : Nat) → List (Pair v)
  | 0 => []
  | v + 1 =>
    (allPairs v).map (fun p => ⟨⟨p.a.val, by omega⟩, ⟨p.b.val, by omega⟩, p.hab⟩) ++
    (List.finRange v).map (fun a => ⟨⟨a.val, by omega⟩, ⟨v, by omega⟩, a.isLt⟩)

theorem length_allPairs (v : Nat) : (allPairs v).length = choose2 v := by
  induction v with
  | zero => decide
  | succ k ih =>
    simp only [allPairs, List.length_append, List.length_map, List.length_finRange, ih, choose2_succ]

theorem nodup_allPairs (v : Nat) : (allPairs v).Nodup := by
  induction v with
  | zero => simp [allPairs]
  | succ k ih =>
    unfold allPairs
    rw [nodup_append_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply nodup_map_of_inj _ _ _ ih
      intro p1 p2 h
      rcases p1 with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, hab1⟩
      rcases p2 with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩, hab2⟩
      simp only [Pair.mk.injEq, Fin.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · apply nodup_map_of_inj _ _ _ (List.nodup_finRange k)
      intro a1 a2 h
      simp only [Pair.mk.injEq, Fin.mk.injEq] at h
      exact Fin.ext h.1
    · intro p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨p1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨a2, _, heq⟩
      simp only [Pair.mk.injEq, Fin.mk.injEq] at heq
      have := p1.b.isLt
      omega

theorem mem_allPairs {v : Nat} (p : Pair v) : p ∈ allPairs v := by
  induction v with
  | zero => exact Fin.elim0 p.a
  | succ k ih =>
    unfold allPairs
    by_cases hb : p.b.val < k
    · apply List.mem_append_left
      have ha : p.a.val < k := Nat.lt_trans p.hab hb
      refine List.mem_map.mpr ⟨⟨⟨p.a.val, ha⟩, ⟨p.b.val, hb⟩, p.hab⟩, ih _, ?_⟩
      cases p; rfl
    · apply List.mem_append_right
      have hbk : p.b.val = k := by have := p.b.isLt; omega
      have ha : p.a.val < k := by have := p.hab; omega
      refine List.mem_map.mpr ⟨⟨p.a.val, ha⟩, List.mem_finRange _, ?_⟩
      rcases p with ⟨⟨av, hav⟩, ⟨bv, hbv⟩, hab⟩
      dsimp only at hbk
      simp [hbk]

/-- Complete duplicate-free enumeration of all `C(v, 3)` ordered triples on `Fin v`. -/
def allTriples : (v : Nat) → List (Triple v)
  | 0 => []
  | v + 1 =>
    (allTriples v).map (fun t =>
      ⟨⟨t.a.val, by omega⟩, ⟨t.b.val, by omega⟩, ⟨t.c.val, by omega⟩, t.hab, t.hbc⟩) ++
    (allPairs v).map (fun p =>
      ⟨⟨p.a.val, by omega⟩, ⟨p.b.val, by omega⟩, ⟨v, by omega⟩, p.hab, p.b.isLt⟩)

theorem length_allTriples (v : Nat) : (allTriples v).length = choose3 v := by
  induction v with
  | zero => decide
  | succ k ih =>
    simp only [allTriples, List.length_append, List.length_map, ih, length_allPairs, choose3_succ]

theorem nodup_allTriples (v : Nat) : (allTriples v).Nodup := by
  induction v with
  | zero => simp [allTriples]
  | succ k ih =>
    unfold allTriples
    rw [nodup_append_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply nodup_map_of_inj _ _ _ ih
      intro t1 t2 h
      rcases t1 with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩, hab1, hbc1⟩
      rcases t2 with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩, ⟨c2, hc2⟩, hab2, hbc2⟩
      simp only [Triple.mk.injEq, Fin.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · apply nodup_map_of_inj _ _ _ (nodup_allPairs k)
      intro p1 p2 h
      rcases p1 with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, hab1⟩
      rcases p2 with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩, hab2⟩
      simp only [Triple.mk.injEq, Fin.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩; rfl
    · intro t ht1 ht2
      rcases List.mem_map.mp ht1 with ⟨t1, _, rfl⟩
      rcases List.mem_map.mp ht2 with ⟨p2, _, heq⟩
      simp only [Triple.mk.injEq, Fin.mk.injEq] at heq
      have := t1.c.isLt
      omega

theorem mem_allTriples {v : Nat} (t : Triple v) : t ∈ allTriples v := by
  induction v with
  | zero => exact Fin.elim0 t.a
  | succ k ih =>
    unfold allTriples
    by_cases hc : t.c.val < k
    · apply List.mem_append_left
      have hb : t.b.val < k := Nat.lt_trans t.hbc hc
      have ha : t.a.val < k := Nat.lt_trans t.hab hb
      refine List.mem_map.mpr ⟨⟨⟨t.a.val, ha⟩, ⟨t.b.val, hb⟩, ⟨t.c.val, hc⟩, t.hab, t.hbc⟩, ih _, ?_⟩
      cases t; rfl
    · apply List.mem_append_right
      have hck : t.c.val = k := by have := t.c.isLt; omega
      have hb : t.b.val < k := by have := t.hbc; omega
      have ha : t.a.val < k := Nat.lt_trans t.hab hb
      refine List.mem_map.mpr ⟨⟨⟨t.a.val, ha⟩, ⟨t.b.val, hb⟩, t.hab⟩, mem_allPairs _, ?_⟩
      rcases t with ⟨⟨av, hav⟩, ⟨bv, hbv⟩, ⟨cv, hcv⟩, hab, hbc⟩
      dsimp only at hck
      simp [hck]

/-- All 8 forbidden-assignment sign triples `(s0, s1, s2)` for a 3-clause. -/
def allSigns : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false),  (true, false, true),  (true, true, false),  (true, true, true)]

theorem length_allSigns : allSigns.length = 8 := by decide
theorem nodup_allSigns : allSigns.Nodup := by decide
theorem mem_allSigns (s : Bool × Bool × Bool) : s ∈ allSigns := by
  rcases s with ⟨s0, s1, s2⟩
  cases s0 <;> cases s1 <;> cases s2 <;> decide

/-- A signed 3-clause on `Fin v`: an ordered triple `t` paired with its unique forbidden
    3-bit truth assignment `(s0, s1, s2)` (so `(false, false, false)` is the all-positive clause). -/
abbrev Clause3 (v : Nat) := Triple v × (Bool × Bool × Bool)

/-- Evaluate a signed 3-clause on assignment `a : Fin v → Bool`. -/
def evalClause {v : Nat} (cl : Clause3 v) (a : Fin v → Bool) : Bool :=
  let (t, (s0, s1, s2)) := cl
  (a t.a != s0) || (a t.b != s1) || (a t.c != s2)

/-- Complete duplicate-free enumeration of all `8 * C(v, 3)` signed 3-clauses on `Fin v`. -/
def allClauses (v : Nat) : List (Clause3 v) :=
  (allTriples v).flatMap (fun t => allSigns.map (fun s => (t, s)))

/-- Exact number of signed 3-clauses on `v` variables (`= 8 * choose3 v`). -/
def clauseCount (v : Nat) : Nat := (allClauses v).length

theorem clauseCount_eq (v : Nat) : clauseCount v = 8 * choose3 v := by
  unfold clauseCount allClauses
  rw [length_flatMap_const (allTriples v) _ 8 (fun t _ => by rw [List.length_map, length_allSigns])]
  rw [length_allTriples, Nat.mul_comm]

theorem mem_allClauses {v : Nat} (cl : Clause3 v) : cl ∈ allClauses v := by
  rcases cl with ⟨t, s⟩
  unfold allClauses
  exact List.mem_flatMap.mpr ⟨t, mem_allTriples t, List.mem_map.mpr ⟨s, mem_allSigns s, rfl⟩⟩

theorem nodup_allClauses (v : Nat) : (allClauses v).Nodup := by
  unfold allClauses
  have hgen : ∀ (ts : List (Triple v)), ts.Nodup →
      (ts.flatMap (fun t => allSigns.map (fun s => (t, s)))).Nodup := by
    intro ts hnd
    induction ts with
    | nil => simp
    | cons t rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      rw [nodup_append_iff]
      refine ⟨?_, ih hnd.2, ?_⟩
      · apply nodup_map_of_inj _ _ _ nodup_allSigns
        intro s1 s2 h; cases h; rfl
      · intro cl h1 h2
        rcases List.mem_map.mp h1 with ⟨s1, _, rfl⟩
        rcases List.mem_flatMap.mp h2 with ⟨t2, ht2, hm2⟩
        rcases List.mem_map.mp hm2 with ⟨s2, _, heq⟩
        cases heq
        exact hnd.1 ht2
  exact hgen (allTriples v) (nodup_allTriples v)

/-- Clause indexed by `m : Fin (clauseCount v)`. -/
def clauseOf (v : Nat) (m : Fin (clauseCount v)) : Clause3 v :=
  (allClauses v).get m

/-- Computable inverse index lookup into a list. -/
def findIdxIn {α : Type} [DecidableEq α] : (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, h => absurd h (by simp)
  | a :: rest, x, h =>
    if hax : x = a then ⟨0, by simp⟩
    else
      have hx : x ∈ rest := by
        rcases List.mem_cons.mp h with rfl | hrest
        · exact absurd rfl hax
        · exact hrest
      let idx := findIdxIn rest x hx
      ⟨idx.val + 1, by simp⟩

theorem get_findIdxIn {α : Type} [DecidableEq α] (l : List α) (x : α) (hx : x ∈ l) :
    l.get (findIdxIn l x hx) = x := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    unfold findIdxIn
    by_cases hax : x = a
    · simp [hax]
    · simp only [hax, ↓reduceDIte, List.get_eq_getElem, List.getElem_cons_succ]
      exact ih _

theorem findIdxIn_get {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (i : Fin l.length) (hx : l.get i ∈ l) :
    findIdxIn l (l.get i) hx = i := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases i using Fin.cases with
    | zero => simp [findIdxIn]
    | succ j =>
      have hget : (a :: rest).get j.succ = rest.get j := rfl
      have hne : (a :: rest).get j.succ ≠ a := by
        rw [hget]; intro heq; exact hnd.1 (heq ▸ List.get_mem rest j)
      unfold findIdxIn
      simp only [hne, ↓reduceDIte]
      have hrec := ih hnd.2 j (List.get_mem rest j)
      have hstep : ∀ (y : α) (hy1 : y ∈ rest), y = rest.get j →
          findIdxIn rest y hy1 = j := by
        intro y hy1 hy; subst hy; exact hrec
      exact Fin.ext (congrArg (fun k : Fin rest.length => k.val + 1)
        (hstep ((a :: rest).get j.succ) _ hget))

/-- Bijection inverse `Clause3 v → Fin (clauseCount v)`. -/
def idxOf (v : Nat) (cl : Clause3 v) : Fin (clauseCount v) :=
  findIdxIn (allClauses v) cl (mem_allClauses cl)

@[simp] theorem clauseOf_idxOf (v : Nat) (cl : Clause3 v) :
    clauseOf v (idxOf v cl) = cl :=
  get_findIdxIn (allClauses v) cl (mem_allClauses cl)

@[simp] theorem idxOf_clauseOf (v : Nat) (m : Fin (clauseCount v)) :
    idxOf v (clauseOf v m) = m :=
  findIdxIn_get (allClauses v) (nodup_allClauses v) m (mem_allClauses _)

/-- Satisfiability of a clause mask `x : Fin (clauseCount v) → Bool`. -/
def satMask (v : Nat) (x : Fin (clauseCount v) → Bool) : Bool :=
  (allAssignments v).any (fun a =>
    (List.finRange (clauseCount v)).all (fun m =>
      !x m || evalClause (clauseOf v m) a))

theorem satMask_eq_true_iff (v : Nat) (x : Fin (clauseCount v) → Bool) :
    satMask v x = true ↔
      ∃ a : Fin v → Bool, ∀ m : Fin (clauseCount v), x m = true → evalClause (clauseOf v m) a = true := by
  unfold satMask
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, _, hall⟩
    refine ⟨a, fun m hxm => ?_⟩
    have hm := (List.all_eq_true.mp hall) m (List.mem_finRange m)
    simpa [hxm] using hm
  · rintro ⟨a, hsat⟩
    refine ⟨a, mem_allAssignments v a, List.all_eq_true.mpr (fun m _ => ?_)⟩
    cases hxm : x m
    · simp
    · simp [hsat m hxm]

/-- Coordinate sign flip on variable `r : Fin v` acting on clauses. -/
def flipClause {v : Nat} (r : Fin v) (cl : Clause3 v) : Clause3 v :=
  let (t, (s0, s1, s2)) := cl
  (t, (if t.a = r then !s0 else s0,
       if t.b = r then !s1 else s1,
       if t.c = r then !s2 else s2))

def flipVar {v : Nat} (r : Fin v) (a : Fin v → Bool) : Fin v → Bool :=
  fun i => if i = r then !a i else a i

private theorem flipBit_comm (p1 p2 : Prop) [Decidable p1] [Decidable p2] (b : Bool) :
    (if p1 then !(if p2 then !b else b) else (if p2 then !b else b)) =
    (if p2 then !(if p1 then !b else b) else (if p1 then !b else b)) := by
  by_cases h1 : p1 <;> by_cases h2 : p2 <;> simp [h1, h2]

theorem flipClause_invol {v : Nat} (r : Fin v) (cl : Clause3 v) :
    flipClause r (flipClause r cl) = cl := by
  rcases cl with ⟨t, ⟨s0, s1, s2⟩⟩
  unfold flipClause
  by_cases ha : t.a = r <;> by_cases hb : t.b = r <;> by_cases hc : t.c = r <;>
    simp [ha, hb, hc]

theorem flipClause_comm {v : Nat} (r1 r2 : Fin v) (cl : Clause3 v) :
    flipClause r1 (flipClause r2 cl) = flipClause r2 (flipClause r1 cl) := by
  rcases cl with ⟨t, ⟨s0, s1, s2⟩⟩
  unfold flipClause
  simp only [Prod.mk.injEq, true_and]
  exact ⟨flipBit_comm (t.a = r1) (t.a = r2) s0,
         flipBit_comm (t.b = r1) (t.b = r2) s1,
         flipBit_comm (t.c = r1) (t.c = r2) s2⟩

theorem evalClause_flip {v : Nat} (r : Fin v) (cl : Clause3 v) (a : Fin v → Bool) :
    evalClause (flipClause r cl) (flipVar r a) = evalClause cl a := by
  rcases cl with ⟨t, ⟨s0, s1, s2⟩⟩
  unfold evalClause flipClause flipVar
  by_cases ha : t.a = r <;> by_cases hb : t.b = r <;> by_cases hc : t.c = r <;>
    simp [ha, hb, hc] <;>
    cases a t.a <;> cases a t.b <;> cases a t.c <;> cases s0 <;> cases s1 <;> cases s2 <;> rfl

/-- Coordinate sign-flip involution on the full `2^M` clause-mask cube. -/
def flipMask {v : Nat} (r : Fin v) (x : Fin (clauseCount v) → Bool) :
    Fin (clauseCount v) → Bool :=
  fun m => x (idxOf v (flipClause r (clauseOf v m)))

theorem flipMask_invol {v : Nat} (r : Fin v) (x : Fin (clauseCount v) → Bool) :
    flipMask r (flipMask r x) = x := by
  funext m
  simp only [flipMask, clauseOf_idxOf, flipClause_invol, idxOf_clauseOf]

theorem flipMask_comm {v : Nat} (r1 r2 : Fin v) (x : Fin (clauseCount v) → Bool) :
    flipMask r1 (flipMask r2 x) = flipMask r2 (flipMask r1 x) := by
  funext m
  simp only [flipMask, clauseOf_idxOf, flipClause_comm]

theorem satMask_flipMask {v : Nat} (r : Fin v) (x : Fin (clauseCount v) → Bool) :
    satMask v (flipMask r x) = satMask v x := by
  have hiff : satMask v (flipMask r x) = true ↔ satMask v x = true := by
    rw [satMask_eq_true_iff, satMask_eq_true_iff]
    constructor
    · rintro ⟨a, hsat⟩
      refine ⟨flipVar r a, fun m hxm => ?_⟩
      let m' := idxOf v (flipClause r (clauseOf v m))
      have hxm' : flipMask r x m' = true := by
        simp only [flipMask, m', clauseOf_idxOf, flipClause_invol, idxOf_clauseOf, hxm]
      have hev := hsat m' hxm'
      simp only [m', clauseOf_idxOf] at hev
      have hfl := evalClause_flip r (clauseOf v m) (flipVar r a)
      have hinv_a : flipVar r (flipVar r a) = a := by
        funext i; unfold flipVar; by_cases h : i = r <;> simp [h]
      rw [hinv_a] at hfl
      rw [← hfl]; exact hev
    · rintro ⟨a, hsat⟩
      refine ⟨flipVar r a, fun m hxm => ?_⟩
      let m' := idxOf v (flipClause r (clauseOf v m))
      have hev := hsat m' hxm
      simp only [m', clauseOf_idxOf] at hev
      have hfl' := evalClause_flip r (flipClause r (clauseOf v m)) a
      rw [flipClause_invol] at hfl'
      rw [hfl']; exact hev
  cases h1 : satMask v (flipMask r x) <;> cases h2 : satMask v x
  · rfl
  · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
  · exact absurd (hiff.mp h1) (by rw [h2]; decide)
  · rfl

/-- Predicate checking that mask `x` is fixed by the first `k` variable sign flips. -/
private def fixedUpTo (v k : Nat) (x : Fin (clauseCount v) → Bool) : Bool :=
  (List.finRange v).all (fun r => if r.val < k then decide (flipMask r x = x) else true)

private theorem fixedUpTo_eq_true_iff (v k : Nat) (x : Fin (clauseCount v) → Bool) :
    fixedUpTo v k x = true ↔ ∀ r : Fin v, r.val < k → flipMask r x = x := by
  unfold fixedUpTo
  rw [List.all_eq_true]
  constructor
  · intro hall r hr
    have h := hall r (List.mem_finRange r)
    simpa [hr] using h
  · intro h r _
    by_cases hr : r.val < k
    · simp [hr, h r hr]
    · simp [hr]

private theorem filter_fixedUpTo_succ (v k : Nat) (hk : k < v)
    (l : List (Fin (clauseCount v) → Bool)) :
    l.filter (fixedUpTo v (k + 1)) =
      (l.filter (fixedUpTo v k)).filter (fun x => decide (flipMask ⟨k, hk⟩ x = x)) := by
  rw [List.filter_filter]
  have hfun : (fun x => decide (flipMask ⟨k, hk⟩ x = x) && fixedUpTo v k x) =
      fixedUpTo v (k + 1) := by
    funext x
    cases h1 : fixedUpTo v (k + 1) x <;> cases h2 : (decide (flipMask ⟨k, hk⟩ x = x) && fixedUpTo v k x)
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq, fixedUpTo_eq_true_iff] at h2
      have hsucc : fixedUpTo v (k + 1) x = true := by
        rw [fixedUpTo_eq_true_iff]
        intro r hr
        by_cases hlt : r.val < k
        · exact h2.2 r hlt
        · have heq : r = ⟨k, hk⟩ := Fin.ext (show r.val = k by omega)
          exact heq ▸ h2.1
      rw [hsucc] at h1; cases h1
    · exfalso
      rw [fixedUpTo_eq_true_iff] at h1
      have hlow : fixedUpTo v k x = true :=
        (fixedUpTo_eq_true_iff v k x).mpr (fun r hr => h1 r (by omega))
      have hcur : flipMask ⟨k, hk⟩ x = x := h1 ⟨k, hk⟩ (show k < k + 1 by omega)
      simp [hlow, hcur] at h2
    · rfl
  rw [← hfun]

private theorem xor_eq_fixedUpTo (v : Nat) :
    ∀ k ≤ v,
      xorOver (allAssignments (clauseCount v)) (satMask v) =
        xorOver ((allAssignments (clauseCount v)).filter (fixedUpTo v k)) (satMask v) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hall : (allAssignments (clauseCount v)).filter (fixedUpTo v 0) =
        allAssignments (clauseCount v) := by
      apply List.filter_eq_self.mpr
      intro x _
      rw [fixedUpTo_eq_true_iff]; intro r hr; omega
    rw [hall]
  | succ k ih =>
    intro hkv
    have hk : k < v := by omega
    rw [ih (by omega), filter_fixedUpTo_succ v k hk]
    let L := (allAssignments (clauseCount v)).filter (fixedUpTo v k)
    have hndL : L.Nodup := nodup_filter _ _ (nodup_allAssignments (clauseCount v))
    apply xorOver_involution_eq_fixed L hndL (flipMask ⟨k, hk⟩) (satMask v)
    · intro x _; exact flipMask_invol ⟨k, hk⟩ x
    · intro x hx
      rw [List.mem_filter] at hx ⊢
      refine ⟨mem_allAssignments _ _, ?_⟩
      rw [fixedUpTo_eq_true_iff] at hx ⊢
      intro r hr
      rw [flipMask_comm, hx.2 r hr]
    · intro x _; exact satMask_flipMask ⟨k, hk⟩ x

private theorem bool_not_eq_of_ne {b1 b2 : Bool} (h : b1 ≠ b2) : (!b1) = b2 := by
  cases b1 <;> cases b2 <;> first | rfl | exact absurd rfl h

/-- **v21 Lemma 4 (Exact Top-Degree Parity):**
    On the full 3-CNF clause-mask cube `F₂^M` (`M = 8 * choose3 v`), the empty formula `0^M`
    is the unique sign-flip-fixed satisfiable clause mask, so `topCoeff M (satMask v) = true`. -/
theorem lemma_4_topCoeff_satMask (v : Nat) :
    topCoeff (clauseCount v) (satMask v) = true := by
  unfold topCoeff
  rw [xor_eq_fixedUpTo v v (Nat.le_refl v)]
  let L := (allAssignments (clauseCount v)).filter (fixedUpTo v v)
  have hndL : L.Nodup := nodup_filter _ _ (nodup_allAssignments (clauseCount v))
  let emptyMask : Fin (clauseCount v) → Bool := fun _ => false
  have hempty_mem : emptyMask ∈ L := by
    rw [List.mem_filter]
    refine ⟨mem_allAssignments _ _, ?_⟩
    rw [fixedUpTo_eq_true_iff]
    intro r _; funext m; rfl
  have hempty_sat : satMask v emptyMask = true := by
    rw [satMask_eq_true_iff]
    exact ⟨fun _ => false, fun m h => by cases h⟩
  apply xorOver_single_true L hndL emptyMask hempty_mem (satMask v) hempty_sat
  intro x hx hne
  have hfix : ∀ r : Fin v, flipMask r x = x := by
    rw [List.mem_filter] at hx
    exact fun r => (fixedUpTo_eq_true_iff v v x).mp hx.2 r r.isLt
  have hex_one : ∃ m0 : Fin (clauseCount v), x m0 = true := by
    exact Classical.byContradiction (fun hno => hne (funext (fun m => by
      cases hm : x m
      · rfl
      · exact absurd ⟨m, hm⟩ hno)))
  rcases hex_one with ⟨m0, hm0⟩
  cases hsat : satMask v x
  · rfl
  · exfalso
    rcases (satMask_eq_true_iff v x).mp hsat with ⟨a, ha⟩
    rcases hcl : clauseOf v m0 with ⟨t, ⟨s0, s1, s2⟩⟩
    have hstep : ∀ (r : Fin v) (cl : Clause3 v),
        x (idxOf v (flipClause r cl)) = x (idxOf v cl) := by
      intro r cl
      have h := congrFun (hfix r) (idxOf v cl)
      simpa [flipMask, clauseOf_idxOf] using h
    have hab_ne : t.a ≠ t.b := fun h => by have := t.hab; rw [h] at this; omega
    have hbc_ne : t.b ≠ t.c := fun h => by have := t.hbc; rw [h] at this; omega
    have hac_ne : t.a ≠ t.c := fun h => by have := Nat.lt_trans t.hab t.hbc; rw [h] at this; omega
    have h1 : x (idxOf v (t, (a t.a, s1, s2))) = true := by
      by_cases eq0 : s0 = a t.a
      · rw [← eq0, ← hcl, idxOf_clauseOf]; exact hm0
      · have hnot : (!s0) = a t.a := bool_not_eq_of_ne eq0
        have hfl : flipClause t.a (t, (s0, s1, s2)) = (t, (a t.a, s1, s2)) := by
          unfold flipClause
          simp only [↓reduceIte, hab_ne.symm, hac_ne.symm, hnot]
        rw [← hfl, hstep t.a, ← hcl, idxOf_clauseOf]; exact hm0
    have h2 : x (idxOf v (t, (a t.a, a t.b, s2))) = true := by
      by_cases eq1 : s1 = a t.b
      · rw [← eq1]; exact h1
      · have hnot : (!s1) = a t.b := bool_not_eq_of_ne eq1
        have hfl : flipClause t.b (t, (a t.a, s1, s2)) = (t, (a t.a, a t.b, s2)) := by
          unfold flipClause
          simp only [↓reduceIte, hab_ne, hbc_ne.symm, hnot]
        rw [← hfl, hstep t.b]; exact h1
    have h3 : x (idxOf v (t, (a t.a, a t.b, a t.c))) = true := by
      by_cases eq2 : s2 = a t.c
      · rw [← eq2]; exact h2
      · have hnot : (!s2) = a t.c := bool_not_eq_of_ne eq2
        have hfl : flipClause t.c (t, (a t.a, a t.b, s2)) = (t, (a t.a, a t.b, a t.c)) := by
          unfold flipClause
          simp only [↓reduceIte, hac_ne, hbc_ne, hnot]
        rw [← hfl, hstep t.c]; exact h2
    have hfalse := ha (idxOf v (t, (a t.a, a t.b, a t.c))) h3
    simp only [clauseOf_idxOf, evalClause, bne_self_eq_false, Bool.or_false] at hfalse
    cases hfalse

/-- **v21 Lemma 4 (Degree Lower Bound):** Any multilinear $\mathbb F_2$-polynomial computing
    `satMask v` has degree at least `8 * choose3 v` (exact since `clauseCount v = 8 * choose3 v`). -/
theorem lemma_4_sat_degree_ge (v D : Nat) (hdeg : HasDegLe (clauseCount v) D (satMask v)) :
    8 * choose3 v ≤ D := by
  rw [← clauseCount_eq v]
  exact degree_ge_of_topCoeff (lemma_4_topCoeff_satMask v) hdeg

/-! ### 4. Unconditional Non-Local Reduction Barriers for Exact Total $B_2$-MCSP (Theorem 4) -/

/-- Negate the output of a `B₂` circuit without changing gate count. -/
def Circuit.negateOut {q g : Nat} (c : Circuit q g) : Circuit q g where
  gates := c.gates
  out := match c.out with
    | OutRef.const b => OutRef.const (!b)
    | OutRef.wire w neg => OutRef.wire w (!neg)

private theorem Circuit.evalWire_eq_of_gates_eq {q g : Nat}
    (gs : (k : Fin g) → Gate q k.val) (o1 o2 : OutRef q g)
    (x : Fin q → Bool) (w : Fin (q + g)) :
    (Circuit.mk gs o1).evalWire x w = (Circuit.mk gs o2).evalWire x w := by
  rw [Circuit.evalWire, Circuit.evalWire]
  by_cases hlt : w.val < q
  · simp [hlt]
  · simp only [hlt, ↓reduceDIte]
    have hl := Circuit.evalWire_eq_of_gates_eq gs o1 o2 x
      ⟨(gs ⟨w.val - q, by omega⟩).lhs.val, by omega⟩
    have hr := Circuit.evalWire_eq_of_gates_eq gs o1 o2 x
      ⟨(gs ⟨w.val - q, by omega⟩).rhs.val, by omega⟩
    rw [hl, hr]
termination_by w.val
decreasing_by
  · have hlt_l : (gs ⟨w.val - q, by omega⟩).lhs.val < q + (w.val - q) :=
      (gs ⟨w.val - q, by omega⟩).lhs.isLt
    omega
  · have hlt_r : (gs ⟨w.val - q, by omega⟩).rhs.val < q + (w.val - q) :=
      (gs ⟨w.val - q, by omega⟩).rhs.isLt
    omega

theorem Circuit.eval_negateOut {q g : Nat} (c : Circuit q g) (x : Fin q → Bool) :
    c.negateOut.eval x = !(c.eval x) := by
  rcases c with ⟨gs, o⟩
  unfold Circuit.eval Circuit.negateOut
  cases o with
  | const b => rfl
  | wire w neg =>
    dsimp only
    rw [Circuit.evalWire_eq_of_gates_eq gs (OutRef.wire w (!neg)) (OutRef.wire w neg) x w]
    generalize (Circuit.mk gs (OutRef.wire w neg)).evalWire x w = val
    cases neg <;> cases val <;> rfl

/-- Output complementation preserves `Circuit.SizeLe`. -/
theorem sizeLe_not_iff {q s : Nat} (f : (Fin q → Bool) → Bool) :
    Circuit.SizeLe (fun y => !f y) s ↔ Circuit.SizeLe f s := by
  constructor
  · rintro ⟨g, hgs, c, hcomp⟩
    exact ⟨g, hgs, c.negateOut, fun y => by rw [c.eval_negateOut, hcomp y, Bool.not_not]⟩
  · rintro ⟨g, hgs, c, hcomp⟩
    exact ⟨g, hgs, c.negateOut, fun y => by rw [c.eval_negateOut, hcomp y]⟩

/-- Canonical all-false input row `0^q`. -/
def zeroRow (q : Nat) : Fin q → Bool := fun _ => false

/-- Normalize a truth table modulo complementation by XORing with its value at `0^q`. -/
def normTable {q : Nat} (f : (Fin q → Bool) → Bool) : (Fin q → Bool) → Bool :=
  fun y => f y ^^ f (zeroRow q)

theorem sizeLe_normTable_iff {q s : Nat} (f : (Fin q → Bool) → Bool) :
    Circuit.SizeLe (normTable f) s ↔ Circuit.SizeLe f s := by
  unfold normTable
  cases h0 : f (zeroRow q)
  · simp
  · have heq : (fun y => f y ^^ true) = (fun y => !f y) := by
      funext y; cases f y <;> rfl
    rw [heq]
    exact sizeLe_not_iff f

/-- **v21 Theorem 4 (Unconditional Non-Local Degree–Rank Barrier for $B_2$-MCSP):**
    Suppose `R` is ANY exact reduction (even uncomputable, globally non-local!) from the full
    `v`-variable 3-CNF clause-mask cube to `(q, s)` Exact Total `B₂`-MCSP whose normalized
    output rows `normTable (R x) y` are $\mathbb F_2$-affine combinations of `r` basis functions
    `B_0, ..., B_{r-1}` each of multilinear degree `≤ D`. Then `8 * choose3 v ≤ D * r`. -/
theorem theorem_4_mcsp_degree_rank {v q s r D : Nat}
    (R : (Fin (clauseCount v) → Bool) → ((Fin q → Bool) → Bool))
    (hred : ∀ x, Circuit.SizeLe (R x) s ↔ satMask v x = true)
    (B : Fin r → (Fin (clauseCount v) → Bool) → Bool)
    (hB : ∀ j, HasDegLe (clauseCount v) D (B j))
    (coeff : (Fin q → Bool) → (Fin r → Bool))
    (bias : (Fin q → Bool) → Bool)
    (hspan : ∀ x y, normTable (R x) y =
      (bias y ^^ xorOver (List.finRange r) (fun j => coeff y j && B j x))) :
    8 * choose3 v ≤ D * r := by
  let recon : (Fin r → Bool) → ((Fin q → Bool) → Bool) := fun u y =>
    bias y ^^ xorOver (List.finRange r) (fun j => coeff y j && u j)
  let Δ : (Fin r → Bool) → Bool := fun u => decideMCSP q s (recon u)
  have hfac : ∀ x, satMask v x = Δ (fun j => B j x) := by
    intro x
    have hnorm : recon (fun j => B j x) = normTable (R x) := by
      funext y; exact (hspan x y).symm
    have hiff : satMask v x = true ↔ Δ (fun j => B j x) = true := by
      unfold Δ
      rw [hnorm, decideMCSP_eq_true_iff, sizeLe_normTable_iff]
      exact (hred x).symm
    cases h1 : satMask v x <;> cases h2 : Δ (fun j => B j x)
    · rfl
    · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
    · exact absurd (hiff.mp h1) (by rw [h2]; decide)
    · rfl
  rw [← clauseCount_eq v]
  exact theorem_4_feature_degree_bound (lemma_4_topCoeff_satMask v) B hB Δ hfac

/-- **v21 Theorem 4 (Unconditional Output Table-Length Barrier):**
    If every raw output bit `x ↦ R x y` of an exact `(q, s)` `B₂`-MCSP reduction has
    multilinear $\mathbb F_2$-degree `≤ D`, then `8 * choose3 v ≤ D * (2 ^ q - 1)`. -/
theorem theorem_4_mcsp_table_length {v q s D : Nat}
    (R : (Fin (clauseCount v) → Bool) → ((Fin q → Bool) → Bool))
    (hred : ∀ x, Circuit.SizeLe (R x) s ↔ satMask v x = true)
    (hdeg : ∀ y, HasDegLe (clauseCount v) D (fun x => R x y)) :
    8 * choose3 v ≤ D * (2 ^ q - 1) := by
  let nonzeroRows := (allAssignments q).filter (fun y => decide (y ≠ zeroRow q))
  have hnd_nz : nonzeroRows.Nodup := nodup_filter _ _ (nodup_allAssignments q)
  have hlen_nz : nonzeroRows.length = 2 ^ q - 1 := by
    rcases list_split_mem (zeroRow q) (allAssignments q) (mem_allAssignments q (zeroRow q)) with
      ⟨l1, l2, hsplit⟩
    have hnd := nodup_allAssignments q
    rw [hsplit, nodup_append_iff] at hnd
    rw [List.nodup_cons] at hnd
    have hfilt1 : l1.filter (fun y => decide (y ≠ zeroRow q)) = l1 := by
      apply List.filter_eq_self.mpr
      intro y hy
      have hne : y ≠ zeroRow q := fun h => hnd.2.2 y hy (h ▸ List.mem_cons_self)
      simp [hne]
    have hfilt2 : l2.filter (fun y => decide (y ≠ zeroRow q)) = l2 := by
      apply List.filter_eq_self.mpr
      intro y hy
      have hne : y ≠ zeroRow q := fun h => hnd.2.1.1 (h ▸ hy)
      simp [hne]
    have htot := allAssignments_length q
    rw [hsplit, List.length_append, List.length_cons] at htot
    have hdz : decide (zeroRow q ≠ zeroRow q) = false := decide_eq_false (fun h => h rfl)
    unfold nonzeroRows
    rw [hsplit, List.filter_append, List.filter_cons, hdz, hfilt1, hfilt2]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append]
    omega
  let r := nonzeroRows.length
  let B : Fin r → (Fin (clauseCount v) → Bool) → Bool := fun j x =>
    normTable (R x) (nonzeroRows.get j)
  have hB : ∀ j, HasDegLe (clauseCount v) D (B j) := by
    intro j
    exact hasDegLe_xor (hdeg (nonzeroRows.get j)) (hdeg (zeroRow q))
  let coeff : (Fin q → Bool) → (Fin r → Bool) := fun y j =>
    decide (nonzeroRows.get j = y)
  have hspan : ∀ x y, normTable (R x) y =
      (false ^^ xorOver (List.finRange r) (fun j => coeff y j && B j x)) := by
    intro x y
    rw [Bool.false_xor]
    by_cases hy : y = zeroRow q
    · subst hy
      have h0 : normTable (R x) (zeroRow q) = false := by
        simp [normTable]
      rw [h0]
      symm
      apply xorOver_false
      intro j _
      have hmem : nonzeroRows.get j ∈ nonzeroRows := List.get_mem _ _
      rw [List.mem_filter] at hmem
      have hne : nonzeroRows.get j ≠ zeroRow q := of_decide_eq_true hmem.2
      have hcf : coeff (zeroRow q) j = false := decide_eq_false hne
      rw [hcf]; rfl
    · have hymem : y ∈ nonzeroRows := by
        rw [List.mem_filter]
        exact ⟨mem_allAssignments q y, decide_eq_true hy⟩
      let j0 : Fin r := findIdxIn nonzeroRows y hymem
      have hj0_eq : nonzeroRows.get j0 = y := get_findIdxIn nonzeroRows y hymem
      have hne_of_ne : ∀ j : Fin r, j ≠ j0 → nonzeroRows.get j ≠ y := by
        intro j hjj heq
        have h1 := findIdxIn_get nonzeroRows hnd_nz j (List.get_mem _ _)
        have h2 : findIdxIn nonzeroRows y hymem = j := by
          have hcongr : ∀ (y1 y2 : Fin q → Bool) (h1' : y1 ∈ nonzeroRows) (h2' : y2 ∈ nonzeroRows),
              y1 = y2 → findIdxIn nonzeroRows y1 h1' = findIdxIn nonzeroRows y2 h2' := by
            intro y1 y2 h1' h2' h; subst h; rfl
          exact (hcongr y (nonzeroRows.get j) hymem (List.get_mem _ _) heq.symm).trans h1
        exact hjj h2.symm
      cases hval : normTable (R x) y
      · symm
        apply xorOver_false
        intro j _
        by_cases hjj : j = j0
        · subst hjj
          have hBj : B j0 x = false := by dsimp only [B]; rw [hj0_eq, hval]
          rw [hBj, Bool.and_false]
        · have hcf : coeff y j = false := decide_eq_false (hne_of_ne j hjj)
          rw [hcf]; rfl
      · symm
        apply xorOver_single_true (List.finRange r) (List.nodup_finRange r) j0 (List.mem_finRange j0)
        · have hcf : coeff y j0 = true := decide_eq_true hj0_eq
          have hBj : B j0 x = true := by dsimp only [B]; rw [hj0_eq, hval]
          rw [hcf, hBj]; rfl
        · intro j _ hne_j
          have hcf : coeff y j = false := decide_eq_false (hne_of_ne j hne_j)
          rw [hcf]; rfl
  have hres := theorem_4_mcsp_degree_rank R hred B hB coeff (fun _ => false) hspan
  rwa [show r = 2 ^ q - 1 from hlen_nz] at hres

/-! ### 5. Unconditional Affine ($D = 1$) Injectivity & Exact Circuit-Budget Lower Bound -/

/-- A map `R : (Fin M → Bool) → ((Fin q → Bool) → Bool)` is $\mathbb F_2$-affine iff every output
    row is an $\mathbb F_2$-linear combination of the `M` input bits plus a constant bias. -/
def IsAffineMap {M q : Nat} (R : (Fin M → Bool) → ((Fin q → Bool) → Bool)) : Prop :=
  ∃ (A : (Fin q → Bool) → (Fin M → Bool)) (b0 : (Fin q → Bool) → Bool),
    ∀ x y, R x y = (b0 y ^^ xorOver (List.finRange M) (fun i => A y i && x i))

/-- **Affine Injectivity Modulo Complementation:**
    Any exact affine reduction `R` from the full 3-CNF clause-mask cube to `(q, s)` `B₂`-MCSP
    is injective on normalized tables `normTable (R x)`. -/
theorem theorem_4_affine_norm_injective {v q s : Nat}
    (R : (Fin (clauseCount v) → Bool) → ((Fin q → Bool) → Bool))
    (haff : IsAffineMap R)
    (hred : ∀ x, Circuit.SizeLe (R x) s ↔ satMask v x = true) :
    ∀ x1 x2, normTable (R x1) = normTable (R x2) → x1 = x2 := by
  rcases haff with ⟨A, b0, hA⟩
  intro x1 x2 hnorm_eq
  exact Classical.byContradiction (fun hne => by
    let δ : Fin (clauseCount v) → Bool := fun i => x1 i ^^ x2 i
    have hδ_ne : ∃ i0, δ i0 = true := by
      exact Classical.byContradiction (fun hno => hne (funext (fun i => by
        cases h1 : x1 i <;> cases h2 : x2 i
        · rfl
        · exfalso; exact hno ⟨i, by simp [δ, h1, h2]⟩
        · exfalso; exact hno ⟨i, by simp [δ, h1, h2]⟩
        · rfl)))
    let M := clauseCount v
    have hnorm_formula : ∀ z y, normTable (R z) y =
        ((b0 y ^^ b0 (zeroRow q)) ^^
          xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && z i)) := by
      intro z y
      unfold normTable
      rw [hA z y, hA z (zeroRow q)]
      have hxor : (xorOver (List.finRange M) (fun i => A y i && z i) ^^
          xorOver (List.finRange M) (fun i => A (zeroRow q) i && z i)) =
          xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && z i) := by
        rw [← xorOver_xor]
        apply xorOver_congr
        intro i _; cases A y i <;> cases A (zeroRow q) i <;> cases z i <;> rfl
      rw [← hxor]
      cases b0 y <;> cases b0 (zeroRow q) <;>
        cases xorOver (List.finRange M) (fun i => A y i && z i) <;>
        cases xorOver (List.finRange M) (fun i => A (zeroRow q) i && z i) <;> rfl
    have hlin_zero : ∀ y,
        xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && δ i) = false := by
      intro y
      have heq_y := congrFun hnorm_eq y
      rw [hnorm_formula x1 y, hnorm_formula x2 y] at heq_y
      have hsum : xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && δ i) =
          (xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && x1 i) ^^
          xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && x2 i)) := by
        rw [← xorOver_xor]
        apply xorOver_congr
        intro i _; simp only [δ]; cases A y i ^^ A (zeroRow q) i <;> cases x1 i <;> cases x2 i <;> rfl
      rw [hsum]
      cases b0 y ^^ b0 (zeroRow q) <;>
        cases h1 : xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && x1 i) <;>
        cases h2 : xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && x2 i) <;>
        simp [h1, h2] at heq_y ⊢
    let τ : (Fin M → Bool) → (Fin M → Bool) := fun x i => x i ^^ δ i
    have hnorm_pres : ∀ x, normTable (R (τ x)) = normTable (R x) := by
      intro x; funext y
      rw [hnorm_formula (τ x) y, hnorm_formula x y]
      have hsplit : xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && τ x i) =
          (xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && x i) ^^
          xorOver (List.finRange M) (fun i => (A y i ^^ A (zeroRow q) i) && δ i)) := by
        rw [← xorOver_xor]
        apply xorOver_congr
        intro i _; simp only [τ]; cases A y i ^^ A (zeroRow q) i <;> cases x i <;> cases δ i <;> rfl
      rw [hsplit, hlin_zero y, Bool.xor_false]
    have hsat_pres : ∀ x, satMask v (τ x) = satMask v x := by
      intro x
      have hiff : satMask v (τ x) = true ↔ satMask v x = true := by
        rw [← hred (τ x), ← hred x, ← sizeLe_normTable_iff (R (τ x)), ← sizeLe_normTable_iff (R x), hnorm_pres x]
      cases h1 : satMask v (τ x) <;> cases h2 : satMask v x
      · rfl
      · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
      · exact absurd (hiff.mp h1) (by rw [h2]; decide)
      · rfl
    have hfalse : topCoeff M (satMask v) = false := by
      unfold topCoeff
      apply xorOver_fpf_involution (allAssignments M) (nodup_allAssignments M) τ (satMask v)
      · intro x _; funext i; simp only [τ]; cases x i <;> cases δ i <;> rfl
      · intro x _; exact mem_allAssignments M (τ x)
      · intro x _; exact hsat_pres x
      · intro x _ heq
        rcases hδ_ne with ⟨i0, hi0⟩
        have h := congrFun heq i0
        simp only [τ, hi0] at h
        cases hx : x i0 <;> simp [hx] at h
    have htrue := lemma_4_topCoeff_satMask v
    rw [htrue] at hfalse
    cases hfalse)

/-- Clauses satisfied by the all-false assignment `0^v` (exact count `7 * choose3 v`). -/
def satByAllFalse (v : Nat) : List (Fin (clauseCount v)) :=
  (List.finRange (clauseCount v)).filter (fun m => evalClause (clauseOf v m) (fun _ => false))

theorem nodup_satByAllFalse (v : Nat) : (satByAllFalse v).Nodup :=
  nodup_filter _ _ (List.nodup_finRange _)

private theorem length_filter_get {α : Type} (l : List α) (p : α → Bool) :
    ((List.finRange l.length).filter (fun i => p (l.get i))).length = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have hfr : List.finRange (a :: rest).length =
        ⟨0, by simp⟩ :: (List.finRange rest.length).map Fin.succ := List.finRange_succ
    rw [hfr, List.filter_cons, List.filter_map]
    have h0 : (a :: rest).get ⟨0, by simp⟩ = a := rfl
    have hcomp : ((fun i : Fin (a :: rest).length => p ((a :: rest).get i)) ∘ Fin.succ) =
        (fun i : Fin rest.length => p (rest.get i)) := by
      funext i; rfl
    rw [h0, hcomp, List.filter_cons]
    cases pa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
      exact ih
    · simp only [↓reduceIte, List.length_cons, List.length_map]
      exact congrArg (· + 1) ih

theorem length_satByAllFalse (v : Nat) : (satByAllFalse v).length = 7 * choose3 v := by
  unfold satByAllFalse clauseOf clauseCount
  rw [length_filter_get (allClauses v) (fun cl => evalClause cl (fun _ => false))]
  unfold allClauses
  have hflat : ∀ (ts : List (Triple v)),
      ((ts.flatMap (fun t => allSigns.map (fun s => (t, s)))).filter
        (fun cl => evalClause cl (fun _ => false))).length = ts.length * 7 := by
    intro ts
    induction ts with
    | nil => simp
    | cons t rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons, ih]
      have h7 : ((allSigns.map (fun s => (t, s))).filter
          (fun cl => evalClause cl (fun _ => false))).length = 7 := by
        simp [allSigns, evalClause]
      rw [h7, Nat.add_mul, Nat.one_mul]; omega
  rw [hflat (allTriples v), length_allTriples, Nat.mul_comm]

/-- **v21 Theorem 4 (Unconditional Affine Circuit-Counting Lower Bound):**
    Every exact affine reduction `R` from the `v`-variable 3-CNF clause cube to `(q, s)`
    `B₂`-MCSP satisfies `2 ^ (7 * choose3 v) ≤ circuitCountBound q s`. -/
theorem theorem_4_affine_circuit_count {v q s : Nat}
    (R : (Fin (clauseCount v) → Bool) → ((Fin q → Bool) → Bool))
    (haff : IsAffineMap R)
    (hred : ∀ x, Circuit.SizeLe (R x) s ↔ satMask v x = true) :
    2 ^ (7 * choose3 v) ≤ circuitCountBound q s := by
  have hinj := theorem_4_affine_norm_injective R haff hred
  let dom := satByAllFalse v
  let satFuns := allFunsOn dom
  let imgs := satFuns.map (fun x => normTable (R x))
  have hnd_imgs : imgs.Nodup :=
    nodup_map_of_inj _ hinj satFuns (nodup_allFunsOn dom (nodup_satByAllFalse v))
  have hsmall : ∀ f ∈ imgs, Circuit.SizeLe f s := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨x, hx, rfl⟩
    rw [sizeLe_normTable_iff, hred x, satMask_eq_true_iff]
    refine ⟨fun _ => false, fun m hxm => ?_⟩
    have hm_dom : m ∈ dom := by
      exact Classical.byContradiction (fun hnot => by
        have h0 := allFunsOn_default dom x hx m hnot
        rw [h0] at hxm; cases hxm)
    exact (List.mem_filter.mp hm_dom).2
  have hcard := card_sizeLe_funcs_le imgs hnd_imgs hsmall
  have hlen : imgs.length = 2 ^ (7 * choose3 v) := by
    simp only [imgs, satFuns, dom, List.length_map, length_allFunsOn, length_satByAllFalse]
  rwa [hlen] at hcard

/-- **Explicit Closed-Form Affine Budget Bound (`s = Ω(v³ / q)`):**
    Whenever `q + s + 1 ≤ 2 ^ q`, any exact affine reduction from the `v`-variable 3-CNF clause
    cube to `(q, s)` `B₂`-MCSP obeys `7 * choose3 v ≤ (2 * q + 4) * s + 2 * q + 1`. -/
theorem theorem_4_affine_budget_linear_log {v q s : Nat}
    (R : (Fin (clauseCount v) → Bool) → ((Fin q → Bool) → Bool))
    (haff : IsAffineMap R)
    (hred : ∀ x, Circuit.SizeLe (R x) s ↔ satMask v x = true)
    (hsmall : q + s + 1 ≤ 2 ^ q) :
    7 * choose3 v ≤ (2 * q + 4) * s + 2 * q + 1 := by
  have h1 := theorem_4_affine_circuit_count R haff hred
  have h2 := circuitCountBound_le_pow2 q s hsmall
  have hpow : 2 ^ (7 * choose3 v) ≤ 2 ^ ((2 * q + 4) * s + 2 * q + 1) := Nat.le_trans h1 h2
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

/-! ### 6. Fixed-Count Deduplicated Slice Strengthening (`3v` Variables, `8*C(v,3) + v` Clauses) -/

/-- Embed an original clause on `Fin v` into `Fin (3 * v)` using variables `0 .. v-1`. -/
def embedOrigClause (v : Nat) (cl : Clause3 v) : Clause3 (3 * v) :=
  let (t, s) := cl
  (⟨⟨t.a.val, by have := t.a.isLt; omega⟩,
    ⟨t.b.val, by have := t.b.isLt; omega⟩,
    ⟨t.c.val, by have := t.c.isLt; omega⟩, t.hab, t.hbc⟩, s)

/-- Restrict a clause on `Fin (3 * v)` whose largest variable is `< v` back to `Clause3 v`. -/
def restrictOrigClause {v : Nat} (cl : Clause3 (3 * v)) (hc : cl.1.c.val < v) : Clause3 v :=
  (⟨⟨cl.1.a.val, Nat.lt_trans (Nat.lt_trans cl.1.hab cl.1.hbc) hc⟩,
    ⟨cl.1.b.val, Nat.lt_trans cl.1.hbc hc⟩,
    ⟨cl.1.c.val, hc⟩, cl.1.hab, cl.1.hbc⟩, cl.2)

theorem restrictOrigClause_embedOrigClause {v : Nat} (cl : Clause3 v)
    (hc : (embedOrigClause v cl).1.c.val < v) :
    restrictOrigClause (embedOrigClause v cl) hc = cl := by
  rcases cl with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc'⟩, hab, hbc⟩, s⟩
  rfl

theorem embedOrigClause_restrictOrigClause {v : Nat} (cl : Clause3 (3 * v))
    (hc : cl.1.c.val < v) :
    embedOrigClause v (restrictOrigClause cl hc) = cl := by
  rcases cl with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc'⟩, hab, hbc⟩, s⟩
  rfl

private theorem clauseIdx_lt_allTriples_two_mul (v : Nat) (hv : 3 ≤ v) (i : Fin (clauseCount v)) :
    i.val < (allTriples (2 * v)).length := by
  rw [length_allTriples]
  have h1 : i.val < 8 * choose3 v := clauseCount_eq v ▸ i.isLt
  exact Nat.lt_of_lt_of_le h1 (eight_mul_choose3_le_choose3_two_mul v hv)

/-- Map index `i : Fin (clauseCount v)` to the `i`-th all-positive dummy clause on auxiliaries `v .. 3v-1`. -/
def dummyAuxClause (v : Nat) (hv : 3 ≤ v) (i : Fin (clauseCount v)) : Clause3 (3 * v) :=
  let t := (allTriples (2 * v)).get ⟨i.val, clauseIdx_lt_allTriples_two_mul v hv i⟩
  (⟨⟨v + t.a.val, by have := t.a.isLt; omega⟩,
    ⟨v + t.b.val, by have := t.b.isLt; omega⟩,
    ⟨v + t.c.val, by have := t.c.isLt; omega⟩,
    by show v + t.a.val < v + t.b.val; have := t.hab; omega,
    by show v + t.b.val < v + t.c.val; have := t.hbc; omega⟩,
   (false, false, false))

/-- Anchor clause `(x_j ∨ u_{2j} ∨ u_{2j+1})` ensuring all `3 * v` variables occur in every formula. -/
def anchorClause (v : Nat) (j : Fin v) : Clause3 (3 * v) :=
  (⟨⟨j.val, by have := j.isLt; omega⟩,
    ⟨v + 2 * j.val, by have := j.isLt; omega⟩,
    ⟨v + 2 * j.val + 1, by have := j.isLt; omega⟩,
    by show j.val < v + 2 * j.val; have := j.isLt; omega,
    by show v + 2 * j.val < v + 2 * j.val + 1; omega⟩,
   (false, false, false))

theorem embedOrigClause_inj (v : Nat) (c1 c2 : Clause3 v)
    (h : embedOrigClause v c1 = embedOrigClause v c2) : c1 = c2 := by
  rcases c1 with ⟨⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1v, hc1⟩, hab1, hbc1⟩, s1⟩
  rcases c2 with ⟨⟨⟨a2, ha2⟩, ⟨b2, hb2⟩, ⟨c2v, hc2⟩, hab2, hbc2⟩, s2⟩
  simp only [embedOrigClause, Prod.mk.injEq, Triple.mk.injEq, Fin.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl⟩; rfl

theorem dummyAuxClause_inj (v : Nat) (hv : 3 ≤ v) (i1 i2 : Fin (clauseCount v))
    (h : dummyAuxClause v hv i1 = dummyAuxClause v hv i2) : i1 = i2 := by
  unfold dummyAuxClause at h
  simp only [Prod.mk.injEq, Triple.mk.injEq, Fin.mk.injEq] at h
  have h1 := clauseIdx_lt_allTriples_two_mul v hv i1
  have h2 := clauseIdx_lt_allTriples_two_mul v hv i2
  have ht_eq : (allTriples (2 * v)).get ⟨i1.val, h1⟩ = (allTriples (2 * v)).get ⟨i2.val, h2⟩ := by
    rcases h with ⟨⟨ha, hb, hc⟩, _⟩
    have ha' : ((allTriples (2 * v)).get ⟨i1.val, h1⟩).a.val =
        ((allTriples (2 * v)).get ⟨i2.val, h2⟩).a.val := by omega
    have hb' : ((allTriples (2 * v)).get ⟨i1.val, h1⟩).b.val =
        ((allTriples (2 * v)).get ⟨i2.val, h2⟩).b.val := by omega
    have hc' : ((allTriples (2 * v)).get ⟨i1.val, h1⟩).c.val =
        ((allTriples (2 * v)).get ⟨i2.val, h2⟩).c.val := by omega
    cases ht1 : (allTriples (2 * v)).get ⟨i1.val, h1⟩
    cases ht2 : (allTriples (2 * v)).get ⟨i2.val, h2⟩
    rw [ht1, ht2] at ha' hb' hc'
    dsimp only at ha' hb' hc'
    congr 1
    · exact Fin.ext ha'
    · exact Fin.ext hb'
    · exact Fin.ext hc'
  have hidx1 := findIdxIn_get (allTriples (2 * v)) (nodup_allTriples (2 * v)) ⟨i1.val, h1⟩ (List.get_mem _ _)
  have hidx2 := findIdxIn_get (allTriples (2 * v)) (nodup_allTriples (2 * v)) ⟨i2.val, h2⟩ (List.get_mem _ _)
  have hcongr : findIdxIn (allTriples (2 * v)) ((allTriples (2 * v)).get ⟨i1.val, h1⟩) (List.get_mem _ _) =
      findIdxIn (allTriples (2 * v)) ((allTriples (2 * v)).get ⟨i2.val, h2⟩) (List.get_mem _ _) := by
    have haux : ∀ (x y : Triple (2 * v)) (hx : x ∈ allTriples (2 * v)) (hy : y ∈ allTriples (2 * v)),
        x = y → findIdxIn (allTriples (2 * v)) x hx = findIdxIn (allTriples (2 * v)) y hy := by
      intro x y hx hy hxy; subst hxy; rfl
    exact haux _ _ _ _ ht_eq
  rw [hidx1, hidx2] at hcongr
  have hval : i1.val = i2.val :=
    congrArg (fun k : Fin (allTriples (2 * v)).length => k.val) hcongr
  exact Fin.ext hval

theorem anchorClause_inj (v : Nat) (j1 j2 : Fin v)
    (h : anchorClause v j1 = anchorClause v j2) : j1 = j2 := by
  unfold anchorClause at h
  simp only [Prod.mk.injEq, Triple.mk.injEq, Fin.mk.injEq] at h
  exact Fin.ext h.1.1

/-- Disjointness of the three clause classes: `(3 orig, 0 aux)`, `(0 orig, 3 aux)`, `(1 orig, 2 aux)`. -/
theorem orig_ne_dummy (v : Nat) (hv : 3 ≤ v) (c : Clause3 v) (i : Fin (clauseCount v)) :
    embedOrigClause v c ≠ dummyAuxClause v hv i := by
  intro h
  unfold embedOrigClause dummyAuxClause at h
  simp only [Prod.mk.injEq, Triple.mk.injEq, Fin.mk.injEq] at h
  have := c.1.a.isLt
  omega

theorem orig_ne_anchor (v : Nat) (c : Clause3 v) (j : Fin v) :
    embedOrigClause v c ≠ anchorClause v j := by
  intro h
  unfold embedOrigClause anchorClause at h
  simp only [Prod.mk.injEq, Triple.mk.injEq, Fin.mk.injEq] at h
  have := c.1.b.isLt
  omega

theorem dummy_ne_anchor (v : Nat) (hv : 3 ≤ v) (i : Fin (clauseCount v)) (j : Fin v) :
    dummyAuxClause v hv i ≠ anchorClause v j := by
  intro h
  unfold dummyAuxClause anchorClause at h
  simp only [Prod.mk.injEq, Triple.mk.injEq, Fin.mk.injEq] at h
  have := j.isLt
  omega

/-- Single-bit affine coordinate descriptor for the fixed-count padded clause mask on `3 * v` variables. -/
def padMask (v : Nat) (hv : 3 ≤ v) (x : Fin (clauseCount v) → Bool) :
    Fin (clauseCount (3 * v)) → Bool := fun m =>
  let cl := clauseOf (3 * v) m
  if h1 : cl.1.c.val < v then
    x (idxOf v (restrictOrigClause cl h1))
  else if v ≤ cl.1.a.val then
    match (List.finRange (clauseCount v)).find? (fun i => decide (dummyAuxClause v hv i = cl)) with
    | some i => !x i
    | none   => false
  else
    (List.finRange v).any (fun j => decide (anchorClause v j = cl))

/-- Explicit characterization of `padMask` on every clause index `m`. -/
theorem padMask_at_orig (v : Nat) (hv : 3 ≤ v) (x : Fin (clauseCount v) → Bool)
    (i : Fin (clauseCount v)) :
    padMask v hv x (idxOf (3 * v) (embedOrigClause v (clauseOf v i))) = x i := by
  unfold padMask
  simp only [clauseOf_idxOf]
  have hc : (embedOrigClause v (clauseOf v i)).1.c.val < v := (clauseOf v i).1.c.isLt
  simp only [hc, ↓reduceDIte, restrictOrigClause_embedOrigClause, idxOf_clauseOf]

theorem padMask_at_dummy (v : Nat) (hv : 3 ≤ v) (x : Fin (clauseCount v) → Bool)
    (i : Fin (clauseCount v)) :
    padMask v hv x (idxOf (3 * v) (dummyAuxClause v hv i)) = !x i := by
  unfold padMask
  simp only [clauseOf_idxOf]
  have hnc : ¬ ((dummyAuxClause v hv i).1.c.val < v) := by
    unfold dummyAuxClause; dsimp only; omega
  have ha : v ≤ (dummyAuxClause v hv i).1.a.val := by
    unfold dummyAuxClause; dsimp only; omega
  simp only [hnc, ha, ↓reduceDIte, ↓reduceIte]
  cases hfind : (List.finRange (clauseCount v)).find?
      (fun i' => decide (dummyAuxClause v hv i' = dummyAuxClause v hv i)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp at hnone
  | some i' =>
    have hsome := List.find?_some hfind
    have heq := dummyAuxClause_inj v hv i' i (of_decide_eq_true hsome)
    subst heq; rfl

theorem padMask_at_anchor (v : Nat) (hv : 3 ≤ v) (x : Fin (clauseCount v) → Bool) (j : Fin v) :
    padMask v hv x (idxOf (3 * v) (anchorClause v j)) = true := by
  unfold padMask
  simp only [clauseOf_idxOf]
  have hnc : ¬ ((anchorClause v j).1.c.val < v) := by unfold anchorClause; dsimp only; omega
  have hna : ¬ (v ≤ (anchorClause v j).1.a.val) := by
    unfold anchorClause; dsimp only; have := j.isLt; omega
  simp only [hnc, hna, ↓reduceDIte, ↓reduceIte]
  rw [List.any_eq_true]
  exact ⟨j, List.mem_finRange j, decide_eq_true rfl⟩

/-- Every coordinate `m` of `padMask v hv x` is an $\mathbb F_2$-affine single-literal function
    of `x` (degree `≤ 1`): either `x i`, `!x i`, `true`, or `false`. -/
theorem padMask_coord_cases (v : Nat) (hv : 3 ≤ v) (m : Fin (clauseCount (3 * v))) :
    (∃ i : Fin (clauseCount v), ∀ x, padMask v hv x m = x i) ∨
    (∃ i : Fin (clauseCount v), ∀ x, padMask v hv x m = !x i) ∨
    (∀ x, padMask v hv x m = true) ∨
    (∀ x, padMask v hv x m = false) := by
  let cl := clauseOf (3 * v) m
  by_cases h1 : cl.1.c.val < v
  · left
    refine ⟨idxOf v (restrictOrigClause cl h1), fun x => ?_⟩
    unfold padMask
    simp only [cl, h1, ↓reduceDIte]
  · by_cases h2 : v ≤ cl.1.a.val
    · cases hfind : (List.finRange (clauseCount v)).find?
          (fun i => decide (dummyAuxClause v hv i = cl)) with
      | some i =>
        right; left
        refine ⟨i, fun x => ?_⟩
        unfold padMask
        simp only [cl, h1, h2, ↓reduceDIte, ↓reduceIte, hfind]
      | none =>
        right; right; right
        intro x
        unfold padMask
        simp only [cl, h1, h2, ↓reduceDIte, ↓reduceIte, hfind]
    · cases hany : (List.finRange v).any (fun j => decide (anchorClause v j = cl))
      · right; right; right
        intro x
        unfold padMask
        simp only [cl, h1, h2, ↓reduceDIte, ↓reduceIte, hany]
      · right; right; left
        intro x
        unfold padMask
        simp only [cl, h1, h2, ↓reduceDIte, ↓reduceIte, hany]

/-- **Exact Active Clause Count (`8 * choose3 v + v`) of the Padded Formula:**
    For every mask `x`, `padMask v hv x` activates exactly `8 * choose3 v + v` distinct clauses. -/
theorem padMask_weight_eq (v : Nat) (hv : 3 ≤ v) (x : Fin (clauseCount v) → Bool) :
    ((List.finRange (clauseCount (3 * v))).filter (padMask v hv x)).length =
      8 * choose3 v + v := by
  let chosen : List (Fin (clauseCount (3 * v))) :=
    (List.finRange (clauseCount v)).map (fun i =>
      if x i then idxOf (3 * v) (embedOrigClause v (clauseOf v i))
      else idxOf (3 * v) (dummyAuxClause v hv i)) ++
    (List.finRange v).map (fun j => idxOf (3 * v) (anchorClause v j))
  have hnd_chosen : chosen.Nodup := by
    unfold chosen
    rw [nodup_append_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply nodup_map_of_inj _ _ _ (List.nodup_finRange _)
      intro i1 i2 h
      have hcl := congrArg (clauseOf (3 * v)) h
      cases hx1 : x i1 <;> cases hx2 : x i2 <;>
        simp only [hx1, hx2, Bool.false_eq_true, ↓reduceIte, clauseOf_idxOf] at hcl
      · exact dummyAuxClause_inj v hv i1 i2 hcl
      · exact absurd hcl.symm (orig_ne_dummy v hv _ _)
      · exact absurd hcl (orig_ne_dummy v hv _ _)
      · have h1 := embedOrigClause_inj v _ _ hcl
        have h2 := congrArg (idxOf v) h1
        simpa using h2
    · apply nodup_map_of_inj _ _ _ (List.nodup_finRange v)
      intro j1 j2 h
      have hcl := congrArg (clauseOf (3 * v)) h
      simp only [clauseOf_idxOf] at hcl
      exact anchorClause_inj v j1 j2 hcl
    · intro m hm1 hm2
      rcases List.mem_map.mp hm1 with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hm2 with ⟨j, _, heq⟩
      have hcl := congrArg (clauseOf (3 * v)) heq
      cases hx : x i <;>
        simp only [hx, Bool.false_eq_true, ↓reduceIte, clauseOf_idxOf] at hcl
      · exact dummy_ne_anchor v hv i j hcl.symm
      · exact orig_ne_anchor v (clauseOf v i) j hcl.symm
  have hmem_iff : ∀ m, m ∈ (List.finRange (clauseCount (3 * v))).filter (padMask v hv x) ↔ m ∈ chosen := by
    intro m
    rw [List.mem_filter]
    constructor
    · rintro ⟨_, hpm⟩
      let cl := clauseOf (3 * v) m
      unfold padMask at hpm
      by_cases h1 : cl.1.c.val < v
      · simp only [cl, h1, ↓reduceDIte] at hpm
        let orig := restrictOrigClause cl h1
        let i := idxOf v orig
        have hxi : x i = true := hpm
        apply List.mem_append_left
        refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
        simp only [hxi, ↓reduceIte, i, clauseOf_idxOf, orig, embedOrigClause_restrictOrigClause]
        exact idxOf_clauseOf (3 * v) m
      · by_cases h2 : v ≤ cl.1.a.val
        · simp only [cl, h1, h2, ↓reduceDIte, ↓reduceIte] at hpm
          cases hfind : (List.finRange (clauseCount v)).find?
              (fun i => decide (dummyAuxClause v hv i = cl)) with
          | none => rw [hfind] at hpm; cases hpm
          | some i =>
            rw [hfind] at hpm
            have hxi : x i = false := by cases hx : x i <;> simp [hx] at hpm ⊢
            have hsome := List.find?_some hfind
            have hdum : dummyAuxClause v hv i = cl := of_decide_eq_true hsome
            apply List.mem_append_left
            refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
            simp only [hxi, Bool.false_eq_true, ↓reduceIte, hdum]
            exact idxOf_clauseOf (3 * v) m
        · simp only [cl, h1, h2, ↓reduceDIte, ↓reduceIte] at hpm
          rcases List.any_eq_true.mp hpm with ⟨j, _, hj⟩
          have hanc : anchorClause v j = cl := of_decide_eq_true hj
          apply List.mem_append_right
          refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
          rw [hanc]; exact idxOf_clauseOf (3 * v) m
    · intro hm
      refine ⟨List.mem_finRange m, ?_⟩
      rcases List.mem_append.mp hm with hm1 | hm2
      · rcases List.mem_map.mp hm1 with ⟨i, _, rfl⟩
        cases hxi : x i
        · simp only [Bool.false_eq_true, ↓reduceIte, padMask_at_dummy, hxi]; rfl
        · simp only [↓reduceIte, padMask_at_orig, hxi]
      · rcases List.mem_map.mp hm2 with ⟨j, _, rfl⟩
        exact padMask_at_anchor v hv x j
  have hle1 : ((List.finRange (clauseCount (3 * v))).filter (padMask v hv x)).length ≤ chosen.length :=
    nodup_length_le_of_cover' id _ chosen
      (nodup_filter _ _ (List.nodup_finRange _))
      (fun m hm => ⟨m, (hmem_iff m).mp hm, rfl⟩)
  have hle2 : chosen.length ≤ ((List.finRange (clauseCount (3 * v))).filter (padMask v hv x)).length :=
    nodup_length_le_of_cover' id chosen _ hnd_chosen
      (fun m hm => ⟨m, (hmem_iff m).mpr hm, rfl⟩)
  have hlen_c : chosen.length = 8 * choose3 v + v := by
    simp only [chosen, List.length_append, List.length_map, List.length_finRange, clauseCount_eq]
  omega

/-- Every single one of the `3 * v` variables occurs in some active clause of `padMask v hv x`. -/
theorem padMask_all_vars_occur (v : Nat) (hv : 3 ≤ v) (x : Fin (clauseCount v) → Bool)
    (w : Fin (3 * v)) :
    ∃ m : Fin (clauseCount (3 * v)), padMask v hv x m = true ∧
      ((clauseOf (3 * v) m).1.a = w ∨ (clauseOf (3 * v) m).1.b = w ∨ (clauseOf (3 * v) m).1.c = w) := by
  by_cases hw : w.val < v
  · let j : Fin v := ⟨w.val, hw⟩
    refine ⟨idxOf (3 * v) (anchorClause v j), padMask_at_anchor v hv x j, Or.inl ?_⟩
    simp only [clauseOf_idxOf, anchorClause]
    exact Fin.ext rfl
  · let k := w.val - v
    have hk : k < 2 * v := by have := w.isLt; omega
    let j : Fin v := ⟨k / 2, by omega⟩
    refine ⟨idxOf (3 * v) (anchorClause v j), padMask_at_anchor v hv x j, ?_⟩
    by_cases heven : k % 2 = 0
    · right; left
      simp only [clauseOf_idxOf, anchorClause]
      exact Fin.ext (by dsimp only [j, k]; omega)
    · right; right
      simp only [clauseOf_idxOf, anchorClause]
      exact Fin.ext (by dsimp only [j, k]; omega)

/-- **Exact Satisfiability Preservation of Fixed-Count Padding:**
    `satMask (3 * v) (padMask v hv x) = satMask v x` for every `x`. -/
theorem satMask_padMask_iff (v : Nat) (hv : 3 ≤ v) (x : Fin (clauseCount v) → Bool) :
    satMask (3 * v) (padMask v hv x) = satMask v x := by
  have hiff : satMask (3 * v) (padMask v hv x) = true ↔ satMask v x = true := by
    rw [satMask_eq_true_iff, satMask_eq_true_iff]
    constructor
    · rintro ⟨A, hA⟩
      refine ⟨fun j => A ⟨j.val, by have := j.isLt; omega⟩, fun i hxi => ?_⟩
      let m := idxOf (3 * v) (embedOrigClause v (clauseOf v i))
      have hm : padMask v hv x m = true := by rw [padMask_at_orig]; exact hxi
      have hev := hA m hm
      simp only [m, clauseOf_idxOf, embedOrigClause, evalClause] at hev ⊢
      exact hev
    · rintro ⟨a, ha⟩
      let A : Fin (3 * v) → Bool := fun w => if h : w.val < v then a ⟨w.val, h⟩ else true
      refine ⟨A, fun m hpm => ?_⟩
      let cl := clauseOf (3 * v) m
      unfold padMask at hpm
      by_cases h1 : cl.1.c.val < v
      · simp only [cl, h1, ↓reduceDIte] at hpm
        let orig := restrictOrigClause cl h1
        have hev := ha (idxOf v orig) hpm
        simp only [clauseOf_idxOf] at hev
        have hlt_a : cl.1.a.val < v := Nat.lt_trans (Nat.lt_trans cl.1.hab cl.1.hbc) h1
        have hlt_b : cl.1.b.val < v := Nat.lt_trans cl.1.hbc h1
        change evalClause cl A = true
        simp only [evalClause, A, hlt_a, hlt_b, h1, ↓reduceDIte]
        exact hev
      · by_cases h2 : v ≤ cl.1.a.val
        · simp only [cl, h1, h2, ↓reduceDIte, ↓reduceIte] at hpm
          cases hfind : (List.finRange (clauseCount v)).find?
              (fun i => decide (dummyAuxClause v hv i = cl)) with
          | none => rw [hfind] at hpm; cases hpm
          | some i =>
            have hsome := List.find?_some hfind
            have hdum : dummyAuxClause v hv i = cl := of_decide_eq_true hsome
            change evalClause cl A = true
            rw [← hdum]
            unfold dummyAuxClause evalClause
            simp only [A]
            simp
            left; left; intro h; omega
        · simp only [cl, h1, h2, ↓reduceDIte, ↓reduceIte] at hpm
          rcases List.any_eq_true.mp hpm with ⟨j, _, hj⟩
          have hanc : anchorClause v j = cl := of_decide_eq_true hj
          change evalClause cl A = true
          rw [← hanc]
          unfold anchorClause evalClause
          have hnb : ¬ (v + 2 * j.val < v) := by omega
          simp [A, hnb]
  cases h1 : satMask (3 * v) (padMask v hv x) <;> cases h2 : satMask v x
  · rfl
  · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
  · exact absurd (hiff.mp h1) (by rw [h2]; decide)
  · rfl

/-- Pulling back a degree-`≤ D` function through `padMask` preserves degree `≤ D`. -/
theorem hasDegLe_comp_padMask {v D : Nat} (hv : 3 ≤ v)
    {g : (Fin (clauseCount (3 * v)) → Bool) → Bool}
    (hg : HasDegLe (clauseCount (3 * v)) D g) :
    HasDegLe (clauseCount v) D (fun x => g (padMask v hv x)) := by
  rcases hg with ⟨P, hP, hPe⟩
  have hmono : ∀ S : List (Fin (clauseCount (3 * v))), S.length ≤ D →
      HasDegLe (clauseCount v) D (fun x => evalMonomial S (padMask v hv x)) := by
    intro S hS
    have hcoord : ∀ m ∈ S, HasDegLe (clauseCount v) 1 (fun x => padMask v hv x m) := by
      intro m _
      rcases padMask_coord_cases v hv m with ⟨i, hi⟩ | ⟨i, hi⟩ | ht | hf
      · exact hasDegLe_congr (fun x => (hi x).symm) (hasDegLe_coord i)
      · exact hasDegLe_congr (fun x => (hi x).symm) (hasDegLe_not (hasDegLe_coord i))
      · exact hasDegLe_congr (fun x => (ht x).symm) (hasDegLe_mono (Nat.zero_le 1) (hasDegLe_const _ true))
      · exact hasDegLe_congr (fun x => (hf x).symm) (hasDegLe_mono (Nat.zero_le 1) (hasDegLe_const _ false))
    have hall := hasDegLe_all_features S (fun m x => padMask v hv x m) hcoord
    rw [Nat.one_mul] at hall
    exact hasDegLe_mono hS hall
  have hsum := hasDegLe_xorOver P (fun S x => evalMonomial S (padMask v hv x))
    (fun S hS => hmono S (hP S hS))
  exact hasDegLe_congr (fun x => hPe (padMask v hv x)) hsum

/-- Pulling back an affine map through `padMask` produces an affine map. -/
theorem isAffineMap_comp_padMask {v q : Nat} (hv : 3 ≤ v)
    {R : (Fin (clauseCount (3 * v)) → Bool) → ((Fin q → Bool) → Bool)}
    (haff : IsAffineMap R) :
    IsAffineMap (fun x => R (padMask v hv x)) := by
  rcases haff with ⟨A, b0, hA⟩
  have hex_row : ∀ y : Fin q → Bool,
      ∃ (a' : Fin (clauseCount v) → Bool) (b' : Bool),
        ∀ x, R (padMask v hv x) y =
          (b' ^^ xorOver (List.finRange (clauseCount v)) (fun i => a' i && x i)) := by
    intro y
    have hgen : ∀ (ms : List (Fin (clauseCount (3 * v)))),
        ∃ (a' : Fin (clauseCount v) → Bool) (b' : Bool),
          ∀ x, xorOver ms (fun m => A y m && padMask v hv x m) =
            (b' ^^ xorOver (List.finRange (clauseCount v)) (fun i => a' i && x i)) := by
      intro ms
      induction ms with
      | nil =>
        refine ⟨fun _ => false, false, fun _ => ?_⟩
        simp [xorOver_false]
      | cons m rest ih =>
        rcases ih with ⟨a1, b1, h1⟩
        have hstep : ∃ (a0 : Fin (clauseCount v) → Bool) (b0' : Bool),
            ∀ x, (A y m && padMask v hv x m) =
              (b0' ^^ xorOver (List.finRange (clauseCount v)) (fun i => a0 i && x i)) := by
          cases hAm : A y m
          · refine ⟨fun _ => false, false, fun _ => ?_⟩
            simp [xorOver_false]
          · simp only [Bool.true_and]
            rcases padMask_coord_cases v hv m with ⟨i0, hi0⟩ | ⟨i0, hi0⟩ | ht | hf
            · refine ⟨fun i => decide (i = i0), false, fun x => ?_⟩
              rw [hi0 x, Bool.false_xor]
              cases hxi : x i0
              · symm; apply xorOver_false; intro i _
                by_cases hi : i = i0
                · subst hi; simp [hxi]
                · simp [hi]
              · symm
                apply xorOver_single_true (List.finRange _) (List.nodup_finRange _) i0 (List.mem_finRange i0)
                · simp [hxi]
                · intro i _ hne; simp [hne]
            · refine ⟨fun i => decide (i = i0), true, fun x => ?_⟩
              rw [hi0 x, Bool.true_xor]
              have hlin : xorOver (List.finRange (clauseCount v)) (fun i => decide (i = i0) && x i) = x i0 := by
                cases hxi : x i0
                · apply xorOver_false; intro i _
                  by_cases hi : i = i0
                  · subst hi; simp [hxi]
                  · simp [hi]
                · apply xorOver_single_true (List.finRange _) (List.nodup_finRange _) i0 (List.mem_finRange i0)
                  · simp [hxi]
                  · intro i _ hne; simp [hne]
              rw [hlin]
            · refine ⟨fun _ => false, true, fun x => ?_⟩
              rw [ht x]; simp [xorOver_false]
            · refine ⟨fun _ => false, false, fun x => ?_⟩
              rw [hf x]; simp [xorOver_false]
        rcases hstep with ⟨a0, b0', h0⟩
        refine ⟨fun i => a0 i ^^ a1 i, b0' ^^ b1, fun x => ?_⟩
        simp only [xorOver_cons, h0 x, h1 x]
        have hxor : xorOver (List.finRange (clauseCount v)) (fun i => (a0 i ^^ a1 i) && x i) =
            (xorOver (List.finRange (clauseCount v)) (fun i => a0 i && x i) ^^
            xorOver (List.finRange (clauseCount v)) (fun i => a1 i && x i)) := by
          rw [← xorOver_xor]
          apply xorOver_congr
          intro i _; cases a0 i <;> cases a1 i <;> cases x i <;> rfl
        rw [hxor]
        cases b0' <;> cases b1 <;>
          cases xorOver (List.finRange (clauseCount v)) (fun i => a0 i && x i) <;>
          cases xorOver (List.finRange (clauseCount v)) (fun i => a1 i && x i) <;> rfl
    rcases hgen (List.finRange (clauseCount (3 * v))) with ⟨a', b', hb'⟩
    refine ⟨a', b0 y ^^ b', fun x => ?_⟩
    rw [hA (padMask v hv x) y, hb' x, Bool.xor_assoc]
  exact ⟨fun y => Classical.choose (hex_row y),
         fun y => Classical.choose (Classical.choose_spec (hex_row y)),
         fun x y => Classical.choose_spec (Classical.choose_spec (hex_row y)) x⟩

/-- **v21 Theorem 4 (Fixed-Count Deduplicated Slice — Non-Local Degree–Rank Barrier):**
    Even if a reduction's output arity `q` and budget `s` depend arbitrarily on `(numVars, numClauses)`,
    on the single fixed-count slice `(3 * v variables, 8 * choose3 v + v distinct clauses)`
    any exact reduction whose normalized rows lie in the affine span of `r` degree-`≤ D` features
    satisfies `8 * choose3 v ≤ D * r`. -/
theorem theorem_4_fixed_count_degree_rank {v q s r D : Nat} (hv : 3 ≤ v)
    (R : (Fin (clauseCount (3 * v)) → Bool) → ((Fin q → Bool) → Bool))
    (hred : ∀ z, ((List.finRange (clauseCount (3 * v))).filter z).length = 8 * choose3 v + v →
      (Circuit.SizeLe (R z) s ↔ satMask (3 * v) z = true))
    (B : Fin r → (Fin (clauseCount (3 * v)) → Bool) → Bool)
    (hB : ∀ j, HasDegLe (clauseCount (3 * v)) D (B j))
    (coeff : (Fin q → Bool) → (Fin r → Bool))
    (bias : (Fin q → Bool) → Bool)
    (hspan : ∀ z y, ((List.finRange (clauseCount (3 * v))).filter z).length = 8 * choose3 v + v →
      normTable (R z) y = (bias y ^^ xorOver (List.finRange r) (fun j => coeff y j && B j z))) :
    8 * choose3 v ≤ D * r := by
  let R' : (Fin (clauseCount v) → Bool) → ((Fin q → Bool) → Bool) := fun x => R (padMask v hv x)
  have hred' : ∀ x, Circuit.SizeLe (R' x) s ↔ satMask v x = true := by
    intro x
    rw [hred (padMask v hv x) (padMask_weight_eq v hv x), satMask_padMask_iff v hv x]
  let B' : Fin r → (Fin (clauseCount v) → Bool) → Bool := fun j x => B j (padMask v hv x)
  have hB' : ∀ j, HasDegLe (clauseCount v) D (B' j) := fun j => hasDegLe_comp_padMask hv (hB j)
  have hspan' : ∀ x y, normTable (R' x) y =
      (bias y ^^ xorOver (List.finRange r) (fun j => coeff y j && B' j x)) :=
    fun x y => hspan (padMask v hv x) y (padMask_weight_eq v hv x)
  exact theorem_4_mcsp_degree_rank R' hred' B' hB' coeff bias hspan'

/-- **v21 Theorem 4 (Fixed-Count Deduplicated Slice — Unconditional Affine Circuit-Budget Barrier):**
    On the single fixed-count slice `(3 * v variables, 8 * choose3 v + v distinct clauses)`,
    any exact affine reduction to `(q, s)` `B₂`-MCSP satisfies `2 ^ (7 * choose3 v) ≤ circuitCountBound q s`
    (hence `7 * choose3 v ≤ (2 * q + 4) * s + 2 * q + 1` whenever `q + s + 1 ≤ 2 ^ q`). -/
theorem theorem_4_fixed_count_affine_circuit_count {v q s : Nat} (hv : 3 ≤ v)
    (R : (Fin (clauseCount (3 * v)) → Bool) → ((Fin q → Bool) → Bool))
    (haff : IsAffineMap R)
    (hred : ∀ z, ((List.finRange (clauseCount (3 * v))).filter z).length = 8 * choose3 v + v →
      (Circuit.SizeLe (R z) s ↔ satMask (3 * v) z = true)) :
    2 ^ (7 * choose3 v) ≤ circuitCountBound q s := by
  let R' : (Fin (clauseCount v) → Bool) → ((Fin q → Bool) → Bool) := fun x => R (padMask v hv x)
  have hred' : ∀ x, Circuit.SizeLe (R' x) s ↔ satMask v x = true := by
    intro x
    rw [hred (padMask v hv x) (padMask_weight_eq v hv x), satMask_padMask_iff v hv x]
  exact theorem_4_affine_circuit_count R' (isAffineMap_comp_padMask hv haff) hred'

end McspLean
