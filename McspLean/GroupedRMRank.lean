import McspLean.B2Circuit
import McspLean.AffinePairTest
import McspLean.AffineMaps
import McspLean.AffineGateElim
import McspLean.FiniteR0Impossibility
import McspLean.CircuitCounting
import McspLean.ParamSpaceElim

/-!
# Reed–Muller Rank Certificates, Variety Dispersers, v21 Soundness, & v18 Griesmer Blocking Bound

Zero-dependency Lean 4 formalization connecting Reed–Muller column rank over `𝔽₂`, algebraic
variety dispersion, v21 Theorem I-v15's $k$-space grouped RM rank certificate, and v18
Theorem I-v12B's pure-algebraic Griesmer blocking ceiling for `R_t`:

1. **Reed–Muller $\mathrm{RM}(m, t)$ Polynomials & Möbius Uniqueness (`FullRMRank`):**
   - Exact multilinear evaluation `evalRM`, formal polynomial algebra `Poly m` (`polyMul`,
     `polyProd`, `polyAff`, `polyCoordEq`), Möbius uniqueness (`rm_eval_zero_iff_coeff_zero`),
     and exact equivalence `fullRMRank_iff_poly`.
2. **Constructive Algebraic Variety Disperser Bridge (`fullRMRank_implies_polyDisp`):**
   - `FullRMRank n D f ∧ FullRMRank n D (!f)` implies `f` is non-constant on every nonempty
     algebraic variety $\{x : p_1(x) = \dots = p_r(x) = 0\}$ with $\sum \deg(p_j) \le D$
     (100% constructive, zero `Classical.choice`).
   - Corollary (`fullRMRank_implies_affineDisperser`, `fullRMRank_implies_sizeGe`):
     implies `AffineDisperser (n - D) f` and hence `C_{B_2}(f) ≥ 4D + 1 - n`.
3. **Complete Soundness of v21 Theorem I-v15 (`groupedRMRank_implies_Rt`,
   `groupedRMRank_implies_sizeGe`):**
   - Simultaneous full $\mathrm{RM}(n - 2 - k, t)$ column rank on all linear $k$-space fiber-OR
     quotients (`fiberOdd`, `fiberPar`) implies `R_t t f` and unconditionally
     **`Circuit.SizeGe f (2 * n + t - 2)`** via `theorem_I_v8A`.
4. **Pure-Algebraic v18 Theorem I-v12B Griesmer Blocking Ceiling (`sparse_checkerboard_orientation`,
   `binary_griesmer_bound`, `theorem_v18_griesmer_blocking`, `no_R3_le_ten`):**
   - Pure `Nat` double-counting proof that every `f` ($n \ge 2$) admits an independent direction
     pair with parity-square density strictly $< 1/8$.
   - Complete inductive binary Griesmer bound `griesmerSum k d ≤ P.length`.
   - Unconditional pure-algebraic theorem: **`R_t t f → 2 ≤ t → t + 2 ≤ n → 8 ≤ n - t`**,
     ruling out `R_3(f)` for all `n ≤ 10` with zero computer search.

**Scope:** items 2 and 3 are SOUNDNESS theorems for certificates. This library exhibits no
function carrying a `FullRMRank` pair or a `GroupedRMRankCert`, so non-vacuity of those
hypotheses is not formalized here; the circuit bounds they imply are conditional on a
certificate being supplied.
-/

namespace McspLean

/-! ### Minimal Natural Number & List Helpers -/

private theorem exists_min_nat_rm (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  have haux : ∀ k, (∃ n, n ≤ k ∧ P n) → ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
    intro k
    induction k with
    | zero =>
      rintro ⟨n, hle, hn⟩
      have h0 : n = 0 := by omega
      subst h0
      exact ⟨0, hn, fun _ _ => Nat.zero_le _⟩
    | succ k ih =>
      rintro ⟨n, hle, hn⟩
      by_cases hprev : ∃ m, m ≤ k ∧ P m
      · exact ih hprev
      · refine ⟨n, hn, fun m hm => Classical.byContradiction (fun hlt => hprev ⟨m, by omega, hm⟩)⟩
  rcases hex with ⟨n, hn⟩
  exact haux n ⟨n, Nat.le_refl n, hn⟩

private theorem nodup_filter_any {α : Type} (p : α → Bool) (l : List α) (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, ih hnd.2⟩

private theorem nodup_map_inj {α β : Type} (g : α → β) (l : List α) (hnd : l.Nodup)
    (hinj : ∀ x y, g x = g y → x = y) : (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨b, hb, heq⟩ => hnd.1 (hinj b a heq ▸ hb), ih hnd.2⟩

private theorem nodup_getElem_inj {α : Type} :
    ∀ (l : List α), l.Nodup →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
        l[i] = l[j] → i = j := by
  intro l
  induction l with
  | nil => intro _ i _ hi; cases hi
  | cons a tl ih =>
    intro hnd i j hi hj heq
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso; apply hnd.1
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : tl[j']'(Nat.lt_of_succ_lt_succ hj) ∈ tl := List.getElem_mem _
        exact heq ▸ hmem
    | succ i' =>
      cases j with
      | zero =>
        exfalso; apply hnd.1
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : tl[i']'(Nat.lt_of_succ_lt_succ hi) ∈ tl := List.getElem_mem _
        exact heq.symm ▸ hmem
      | succ j' =>
        exact congrArg Nat.succ (ih hnd.2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

/-! ### Part 1: Reed–Muller `RM(m, t)` Polynomials, Möbius Uniqueness, & `FullRMRank` -/

/-- Evaluate squarefree monomial `M : Fin m → Bool` (`∏_{M i = true} x_i`) at `x : Fin m → Bool`. -/
def evalMonom {m : Nat} (M x : Fin m → Bool) : Bool :=
  (List.finRange m).all (fun i => !M i || x i)

theorem evalMonom_eq_true_iff {m : Nat} (M x : Fin m → Bool) :
    evalMonom M x = true ↔ ∀ i : Fin m, M i = true → x i = true := by
  unfold evalMonom
  rw [List.all_eq_true]
  constructor
  · intro h i hmi
    have hi := h i (List.mem_finRange i)
    simp [hmi] at hi; exact hi
  · intro h i _
    cases hmi : M i
    · simp
    · simp [h i hmi]

theorem evalMonom_zero {m : Nat} (x : Fin m → Bool) : evalMonom (zeroVec m) x = true := by
  rw [evalMonom_eq_true_iff]; intro i h; simp [zeroVec] at h

theorem evalMonom_self {m : Nat} (M : Fin m → Bool) : evalMonom M M = true := by
  rw [evalMonom_eq_true_iff]; intro _ h; exact h

theorem evalMonom_unitVec {m : Nat} (j : Fin m) (x : Fin m → Bool) :
    evalMonom (unitVec j) x = x j := by
  cases hxj : x j
  · cases hev : evalMonom (unitVec j) x
    · rfl
    · have := (evalMonom_eq_true_iff (unitVec j) x).mp hev j (by simp [unitVec])
      rw [hxj] at this; cases this
  · rw [evalMonom_eq_true_iff]
    intro i hi
    simp only [unitVec, beq_iff_eq] at hi
    subst hi; exact hxj

theorem evalMonom_and {m : Nat} (M1 M2 x : Fin m → Bool) :
    (evalMonom M1 x && evalMonom M2 x) = evalMonom (fun i => M1 i || M2 i) x := by
  cases h : evalMonom (fun i => M1 i || M2 i) x
  · cases h1 : evalMonom M1 x <;> cases h2 : evalMonom M2 x
    · rfl
    · rfl
    · rfl
    · exfalso
      have htrue : evalMonom (fun i => M1 i || M2 i) x = true := by
        rw [evalMonom_eq_true_iff]
        intro i hor
        rcases Bool.or_eq_true_iff.mp hor with hm1 | hm2
        · exact (evalMonom_eq_true_iff M1 x).mp h1 i hm1
        · exact (evalMonom_eq_true_iff M2 x).mp h2 i hm2
      rw [h] at htrue; cases htrue
  · have hall := (evalMonom_eq_true_iff _ x).mp h
    have h1 : evalMonom M1 x = true := (evalMonom_eq_true_iff M1 x).mpr (fun i hi => hall i (by simp [hi]))
    have h2 : evalMonom M2 x = true := (evalMonom_eq_true_iff M2 x).mpr (fun i hi => hall i (by simp [hi]))
    simp [h1, h2]

theorem popcount_or_le {m : Nat} (M1 M2 : Fin m → Bool) :
    popcount (fun i => M1 i || M2 i) ≤ popcount M1 + popcount M2 := by
  unfold popcount
  have hgen : ∀ l : List (Fin m),
      (l.filter (fun i => M1 i || M2 i)).length ≤
      (l.filter (fun i => M1 i)).length + (l.filter (fun i => M2 i)).length := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons]
      cases M1 a <;> cases M2 a <;> simp <;> omega
  exact hgen (List.finRange m)

theorem popcount_le_of_subset {m : Nat} (M1 M2 : Fin m → Bool)
    (hsub : ∀ i : Fin m, M1 i = true → M2 i = true) : popcount M1 ≤ popcount M2 := by
  unfold popcount
  have hgen : ∀ l : List (Fin m), (l.filter M1).length ≤ (l.filter M2).length := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons]
      cases h1 : M1 a
      · cases M2 a <;> simp <;> omega
      · have h2 := hsub a h1; simp [h2]; omega
  exact hgen (List.finRange m)

theorem eq_of_subset_eq_popcount {m : Nat} (M1 M2 : Fin m → Bool)
    (hsub : ∀ i : Fin m, M1 i = true → M2 i = true)
    (heq : popcount M1 = popcount M2) : M1 = M2 := by
  funext i
  cases h1 : M1 i
  · cases h2 : M2 i
    · rfl
    · exfalso
      have hlt : ∀ l : List (Fin m), i ∈ l → (l.filter M1).length < (l.filter M2).length := by
        intro l hi; induction l with
        | nil => simp at hi
        | cons a tl ih =>
          simp only [List.filter_cons]
          rcases List.mem_cons.mp hi with rfl | htl
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have hle : ∀ ys : List (Fin m), (ys.filter M1).length ≤ (ys.filter M2).length := by
              intro ys; induction ys with
              | nil => simp
              | cons b bs ihb =>
                simp only [List.filter_cons]
                cases hb1 : M1 b
                · cases M2 b <;> simp <;> omega
                · simp [hsub b hb1]; omega
            have := hle tl; omega
          · have hrec := ih htl
            cases ha1 : M1 a
            · cases M2 a <;> simp <;> omega
            · simp [hsub a ha1]; omega
      have := hlt (List.finRange m) (List.mem_finRange i)
      change ((List.finRange m).filter M1).length = ((List.finRange m).filter M2).length at heq
      omega
  · exact (hsub i h1).symm

/-- Evaluate an `RM(m, ·)` coefficient vector `c : (Fin m → Bool) → Bool` at `x : Fin m → Bool`. -/
def evalRM {m : Nat} (c : (Fin m → Bool) → Bool) (x : Fin m → Bool) : Bool :=
  listXor (allAssignments m) (fun M => if c M then evalMonom M x else false)

/-- **Möbius Uniqueness over `𝔽₂ᵐ` (`rm_eval_zero_iff_coeff_zero`):**
    A multilinear polynomial evaluates to `0` everywhere iff every coefficient is `0`. -/
theorem rm_eval_zero_iff_coeff_zero {m : Nat} (c : (Fin m → Bool) → Bool) :
    (∀ x : Fin m → Bool, evalRM c x = false) ↔ (∀ M : Fin m → Bool, c M = false) := by
  constructor
  · intro hall M_any
    cases hc : c M_any
    · rfl
    · exfalso
      -- Pick a minimum-`popcount` active monomial `M0` constructively via searching `0..m`
      have hex_min : ∃ M0 : Fin m → Bool, c M0 = true ∧
          ∀ M : Fin m → Bool, c M = true → popcount M0 ≤ popcount M := by
        have hfind : ∀ k : Nat, (∃ M, c M = true ∧ popcount M ≤ k) →
            ∃ M0, c M0 = true ∧ ∀ M, c M = true → popcount M0 ≤ popcount M := by
          intro k; induction k with
          | zero =>
            rintro ⟨M, hcm, h0⟩
            exact ⟨M, hcm, fun _ _ => by omega⟩
          | succ k' ih =>
            rintro ⟨M, hcm, hle⟩
            cases hf : (allAssignments m).find? (fun N => c N && decide (popcount N ≤ k')) with
            | some N =>
              have hN := List.find?_some hf
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
              exact ih ⟨N, hN.1, hN.2⟩
            | none =>
              refine ⟨M, hcm, fun N hcn => ?_⟩
              have hnot := List.find?_eq_none.mp hf N (mem_allAssignments m N)
              simp only [hcn, Bool.true_and, decide_eq_true_eq] at hnot
              omega
        have hpc_le : popcount M_any ≤ m := by
          unfold popcount
          have := List.length_filter_le M_any (List.finRange m)
          rw [List.length_finRange] at this; exact this
        exact hfind m ⟨M_any, hc, hpc_le⟩
      rcases hex_min with ⟨M0, hM0_c, hM0_min⟩
      -- Evaluate `evalRM c M0`: ONLY `M = M0` contributes `true`!
      have hterm : ∀ M : Fin m → Bool,
          (if c M = true then evalMonom M M0 else false) = (if M = M0 then true else false) := by
        intro M
        by_cases hM : M = M0
        · subst hM; simp [hM0_c, evalMonom_self]
        · simp only [hM, ↓reduceIte]
          cases hcM : c M
          · rfl
          · simp only [↓reduceIte]
            cases hev : evalMonom M M0
            · rfl
            · exfalso
              have hsub := (evalMonom_eq_true_iff M M0).mp hev
              have hle := popcount_le_of_subset M M0 hsub
              have hge := hM0_min M hcM
              exact hM (eq_of_subset_eq_popcount M M0 hsub (by omega))
      have heval_true : evalRM c M0 = true := by
        unfold evalRM
        rw [show (fun M => if c M = true then evalMonom M M0 else false) =
              (fun M => if M = M0 then true else false) from funext hterm]
        have hsingle : ∀ l : List (Fin m → Bool), l.Nodup →
            listXor l (fun M => if M = M0 then true else false) = decide (M0 ∈ l) := by
          intro l hnd; induction l with
          | nil => rfl
          | cons a tl ih =>
            rw [List.nodup_cons] at hnd
            rw [listXor_cons, ih hnd.2]
            by_cases ha : a = M0
            · subst ha; simp [hnd.1]
            · have hne : M0 ≠ a := fun h => ha h.symm
              simp [ha, hne]
        rw [hsingle (allAssignments m) (nodup_allAssignments m)]
        simp [mem_allAssignments]
      have h0 := hall M0
      rw [heval_true] at h0; cases h0
  · intro hall x
    unfold evalRM
    have hfn : (fun M => if c M = true then evalMonom M x else false) = (fun _ => false) :=
      funext (fun M => by simp [hall M])
    rw [hfn, listXor_false]

/-- **Full Reed–Muller Column Rank (`FullRMRank m t S`):**
    The evaluation matrix of $\mathrm{RM}(m, t)$ on rows `S ⊆ 𝔽₂ᵐ` has full column rank
    (its kernel over `𝔽₂` is `{0}`). -/
def FullRMRank (m t : Nat) (S : (Fin m → Bool) → Bool) : Prop :=
  ∀ (c : (Fin m → Bool) → Bool),
    (∀ M, c M = true → popcount M ≤ t) →
    (∀ x, S x = true → evalRM c x = false) →
    ∀ M, c M = false

/-- Formal multilinear polynomial over `𝔽₂ᵐ` represented as an XOR-list of monomial masks. -/
abbrev Poly (m : Nat) := List (Fin m → Bool)

def evalRMPoly {m : Nat} (p : Poly m) (x : Fin m → Bool) : Bool :=
  listXor p (fun M => evalMonom M x)

def degLe {m : Nat} (t : Nat) (p : Poly m) : Prop :=
  ∀ M ∈ p, popcount M ≤ t

/-- Coefficient of monomial `M` in formal polynomial `p` (parity of occurrences). -/
def polyCoeff {m : Nat} (p : Poly m) (M : Fin m → Bool) : Bool :=
  listXor p (fun M' => decide (M' = M))

theorem polyCoeff_degLe {m t : Nat} (p : Poly m) (hdeg : degLe t p) (M : Fin m → Bool)
    (hc : polyCoeff p M = true) : popcount M ≤ t := by
  induction p with
  | nil => simp [polyCoeff, listXor_nil] at hc
  | cons a tl ih =>
    simp only [polyCoeff, listXor_cons] at hc
    by_cases ha : a = M
    · subst ha; exact hdeg a List.mem_cons_self
    · simp only [ha, decide_false, bool_false_xor] at hc
      exact ih (fun N hN => hdeg N (List.mem_cons_of_mem a hN)) hc

theorem evalRM_polyCoeff {m : Nat} (p : Poly m) (x : Fin m → Bool) :
    evalRM (polyCoeff p) x = evalRMPoly p x := by
  induction p with
  | nil =>
    unfold evalRM evalRMPoly polyCoeff
    simp only [listXor_nil, Bool.false_eq_true, ↓reduceIte, listXor_false]
  | cons a tl ih =>
    have hpc : polyCoeff (a :: tl) = fun M => decide (a = M) ^^ polyCoeff tl M :=
      funext (fun M => listXor_cons a tl _)
    unfold evalRMPoly at ih ⊢
    rw [listXor_cons, ← ih, hpc]
    unfold evalRM
    have hsplit : (fun M => if (decide (a = M) ^^ polyCoeff tl M) = true then evalMonom M x else false) =
        (fun M => (if decide (a = M) = true then evalMonom M x else false) ^^
                  (if polyCoeff tl M = true then evalMonom M x else false)) := by
      funext M; cases decide (a = M) <;> cases polyCoeff tl M <;> cases evalMonom M x <;> rfl
    rw [hsplit, listXor_xor]
    have hsingle : ∀ l : List (Fin m → Bool), l.Nodup →
        listXor l (fun M => if decide (a = M) = true then evalMonom M x else false) =
        if a ∈ l then evalMonom a x else false := by
      intro l hnd; induction l with
      | nil => rfl
      | cons b bs ihb =>
        rw [List.nodup_cons] at hnd
        rw [listXor_cons, ihb hnd.2]
        by_cases hab : a = b
        · subst hab; simp [hnd.1]
        · simp [hab]
    rw [hsingle (allAssignments m) (nodup_allAssignments m)]
    simp [mem_allAssignments]

/-- Exact polynomial characterization of `FullRMRank m t S`. -/
theorem fullRMRank_iff_poly {m t : Nat} (S : (Fin m → Bool) → Bool) :
    FullRMRank m t S ↔
      ∀ (p : Poly m), degLe t p →
        (∀ x, S x = true → evalRMPoly p x = false) →
        ∀ x, evalRMPoly p x = false := by
  constructor
  · intro hrank p hdeg hvan x
    have h0 := hrank (polyCoeff p) (polyCoeff_degLe p hdeg) (fun z hz => by
      rw [evalRM_polyCoeff]; exact hvan z hz)
    rw [← evalRM_polyCoeff]
    exact (rm_eval_zero_iff_coeff_zero (polyCoeff p)).mpr h0 x
  · intro hpoly c hcdeg hvan
    let p : Poly m := (allAssignments m).filter c
    have hpdeg : degLe t p := fun M hM => hcdeg M (List.mem_filter.mp hM).2
    have hpeval : ∀ x, evalRMPoly p x = evalRM c x := fun x => by
      unfold evalRMPoly evalRM p
      have hgen : ∀ l : List (Fin m → Bool),
          listXor (l.filter c) (fun M => evalMonom M x) =
          listXor l (fun M => if c M then evalMonom M x else false) := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.filter_cons]
          cases hca : c a
          · simp only [hca, Bool.false_eq_true, ↓reduceIte, listXor_cons, bool_false_xor]; exact ih
          · simp only [hca, ↓reduceIte, listXor_cons]; rw [ih]
      exact hgen (allAssignments m)
    have hall0 : ∀ x, evalRM c x = false := fun x => by
      rw [← hpeval x]
      exact hpoly p hpdeg (fun z hz => by rw [hpeval z]; exact hvan z hz) x
    exact (rm_eval_zero_iff_coeff_zero c).mp hall0

/-! ### Constructive Polynomial Operations (`polyOnePlus`, `polyMul`, `polyProd`, `polyAff`) -/

def polyOne (m : Nat) : Poly m := [zeroVec m]

def polyOnePlus {m : Nat} (p : Poly m) : Poly m := zeroVec m :: p

def polyMul {m : Nat} (p q : Poly m) : Poly m :=
  p.flatMap (fun M1 => q.map (fun M2 => fun i => M1 i || M2 i))

def polyProd {m : Nat} : List (Poly m) → Poly m
  | []      => polyOne m
  | p :: ps => polyMul p (polyProd ps)

def polyAff {m : Nat} (mask : Fin m → Bool) (bias : Bool) : Poly m :=
  (if bias then [zeroVec m] else []) ++
  ((List.finRange m).filter (fun i => mask i)).map unitVec

def polyCoordEq {m : Nat} (j : Fin m) (b : Bool) : Poly m :=
  polyOnePlus (polyAff (unitVec j) b)

theorem degLe_mono {m d1 d2 : Nat} (h : d1 ≤ d2) {p : Poly m} (hp : degLe d1 p) : degLe d2 p :=
  fun M hM => Nat.le_trans (hp M hM) h

theorem degLe_polyOne (m : Nat) : degLe 0 (polyOne m) := by
  intro M hM
  simp only [polyOne, List.mem_singleton] at hM
  subst hM
  have h0 : popcount (zeroVec m) = 0 := (popcount_eq_zero_iff _).mpr (fun _ => rfl)
  omega

theorem evalRMPoly_polyOne (m : Nat) (x : Fin m → Bool) : evalRMPoly (polyOne m) x = true := by
  simp [evalRMPoly, polyOne, listXor_cons, listXor_nil, evalMonom_zero]

theorem degLe_polyOnePlus {m d : Nat} {p : Poly m} (hp : degLe d p) : degLe d (polyOnePlus p) := by
  intro M hM
  rcases List.mem_cons.mp hM with rfl | htl
  · have h0 : popcount (zeroVec m) = 0 := (popcount_eq_zero_iff _).mpr (fun _ => rfl)
    omega
  · exact hp M htl

theorem evalRMPoly_polyOnePlus {m : Nat} (p : Poly m) (x : Fin m → Bool) :
    evalRMPoly (polyOnePlus p) x = !(evalRMPoly p x) := by
  simp [evalRMPoly, polyOnePlus, listXor_cons, evalMonom_zero]

theorem degLe_polyMul {m d1 d2 : Nat} {p q : Poly m} (hp : degLe d1 p) (hq : degLe d2 q) :
    degLe (d1 + d2) (polyMul p q) := by
  intro M hM
  unfold polyMul at hM
  rcases List.mem_flatMap.mp hM with ⟨M1, hM1, hM2_mem⟩
  rcases List.mem_map.mp hM2_mem with ⟨M2, hM2, rfl⟩
  have h1 := hp M1 hM1
  have h2 := hq M2 hM2
  have h3 := popcount_or_le M1 M2
  omega

theorem evalRMPoly_polyMul {m : Nat} (p q : Poly m) (x : Fin m → Bool) :
    evalRMPoly (polyMul p q) x = (evalRMPoly p x && evalRMPoly q x) := by
  induction p with
  | nil => simp [evalRMPoly, polyMul, listXor_nil]
  | cons M1 tl ih =>
    unfold evalRMPoly polyMul at ih ⊢
    simp only [List.flatMap_cons, listXor_append, listXor_cons, listXor_map]
    rw [ih]
    have hinner : ∀ q' : Poly m,
        listXor q' (fun M2 => evalMonom (fun i => M1 i || M2 i) x) =
        (evalMonom M1 x && listXor q' (fun M2 => evalMonom M2 x)) := by
      intro q'; induction q' with
      | nil => simp [listXor_nil]
      | cons M2 qs ihq =>
        rw [listXor_cons, listXor_cons, ← evalMonom_and, ihq]
        cases evalMonom M1 x <;> cases evalMonom M2 x <;> cases listXor qs (fun M => evalMonom M x) <;> rfl
    rw [hinner q]
    cases evalMonom M1 x <;> cases listXor tl (fun M => evalMonom M x) <;>
      cases listXor q (fun M => evalMonom M x) <;> rfl

theorem evalRMPoly_polyProd {m : Nat} (ps : List (Poly m)) (x : Fin m → Bool) :
    evalRMPoly (polyProd ps) x = ps.all (fun p => evalRMPoly p x) := by
  induction ps with
  | nil => simp [polyProd, evalRMPoly_polyOne]
  | cons p tl ih =>
    simp only [polyProd, evalRMPoly_polyMul, ih, List.all_cons]

theorem degLe_polyProd_pairs {m : Nat} (eqs : List (Nat × Poly m))
    (hdeg : ∀ e ∈ eqs, degLe e.1 e.2) :
    degLe (eqs.foldl (fun acc e => acc + e.1) 0) (polyProd (eqs.map Prod.snd)) := by
  induction eqs with
  | nil => exact degLe_polyOne m
  | cons e tl ih =>
    simp only [List.map_cons, polyProd, List.foldl_cons, Nat.zero_add]
    rw [Circuit.foldl_add_shift tl (fun e => e.1) e.1]
    exact degLe_polyMul (hdeg e List.mem_cons_self)
      (ih (fun e' he' => hdeg e' (List.mem_cons_of_mem e he')))

theorem degLe_polyAff {m : Nat} (mask : Fin m → Bool) (bias : Bool) :
    degLe 1 (polyAff mask bias) := by
  intro M hM
  unfold polyAff at hM
  rcases List.mem_append.mp hM with hb | hlin
  · cases bias
    · simp at hb
    · simp only [↓reduceIte, List.mem_singleton] at hb; subst hb
      have h0 : popcount (zeroVec m) = 0 := (popcount_eq_zero_iff _).mpr (fun _ => rfl)
      omega
  · rcases List.mem_map.mp hlin with ⟨j, _, rfl⟩
    unfold unitVec; rw [popcount_single]; exact Nat.le_refl 1

theorem evalRMPoly_polyAff {m : Nat} (mask : Fin m → Bool) (bias : Bool) (x : Fin m → Bool) :
    evalRMPoly (polyAff mask bias) x = (bias ^^ xorMask mask x) := by
  unfold evalRMPoly polyAff
  rw [listXor_append, listXor_map]
  have hb : listXor (if bias = true then [zeroVec m] else []) (fun M => evalMonom M x) = bias := by
    cases bias <;> simp [listXor_nil, listXor_cons, evalMonom_zero]
  have hlin : listXor ((List.finRange m).filter (fun i => mask i)) (fun j => evalMonom (unitVec j) x) =
      xorMask mask x := by
    unfold xorMask
    have hgen : ∀ l : List (Fin m),
        listXor (l.filter (fun i => mask i)) (fun j => evalMonom (unitVec j) x) =
        listXor l (fun i => if mask i = true then x i else false) := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.filter_cons]
        cases hma : mask a
        · simp only [hma, Bool.false_eq_true, ↓reduceIte, listXor_cons, bool_false_xor]; exact ih
        · simp only [hma, ↓reduceIte, listXor_cons]; rw [evalMonom_unitVec, ih]
    exact hgen (List.finRange m)
  rw [hb, hlin]

theorem degLe_polyCoordEq {m : Nat} (j : Fin m) (b : Bool) : degLe 1 (polyCoordEq j b) :=
  degLe_polyOnePlus (degLe_polyAff (unitVec j) b)

theorem evalRMPoly_polyCoordEq {m : Nat} (j : Fin m) (b : Bool) (x : Fin m → Bool) :
    evalRMPoly (polyCoordEq j b) x = (x j == b) := by
  unfold polyCoordEq unitVec
  rw [evalRMPoly_polyOnePlus, evalRMPoly_polyAff, xorMask_single]
  cases b <;> cases x j <;> rfl

/-! ### Part 2: Constructive Degree-`D` Algebraic Variety Disperser Bridge -/

/-- `f` is non-constant on every nonempty algebraic variety cut out by polynomials of total
    degree at most `D`. -/
def VarietyNonConst (n D : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (eqs : List (Nat × Poly n)),
    (∀ e ∈ eqs, degLe e.1 e.2) →
    eqs.foldl (fun acc e => acc + e.1) 0 ≤ D →
    (∃ x0 : Fin n → Bool, ∀ e ∈ eqs, evalRMPoly e.2 x0 = false) →
    (∃ x1 : Fin n → Bool, (∀ e ∈ eqs, evalRMPoly e.2 x1 = false) ∧ f x1 = true) ∧
    (∃ x2 : Fin n → Bool, (∀ e ∈ eqs, evalRMPoly e.2 x2 = false) ∧ f x2 = false)

/-- **Constructive Degree-`D` Algebraic Variety Disperser Theorem (`fullRMRank_implies_polyDisp`):**
    If BOTH `f` and `!f` have full $\mathrm{RM}(n, D)$ column rank, then `f` is non-constant on
    every nonempty algebraic variety $\{x : p_1(x) = \dots = p_r(x) = 0\}$ of total degree `≤ D`
    (100% constructive, zero `Classical.choice`). -/
theorem fullRMRank_implies_polyDisp {n D : Nat} {f : (Fin n → Bool) → Bool}
    (hR1 : FullRMRank n D f) (hR0 : FullRMRank n D (fun x => !(f x))) :
    VarietyNonConst n D f := by
  intro eqs hdeg hsum ⟨x0, hx0⟩
  let eqs1 : List (Nat × Poly n) := eqs.map (fun e => (e.1, polyOnePlus e.2))
  let indV : Poly n := polyProd (eqs1.map Prod.snd)
  have hind_deg : degLe D indV := by
    have hsum1 : eqs1.foldl (fun acc e => acc + e.1) 0 = eqs.foldl (fun acc e => acc + e.1) 0 := by
      have hgen : ∀ (l : List (Nat × Poly n)) (a : Nat),
          (l.map (fun e => (e.1, polyOnePlus e.2))).foldl (fun acc e => acc + e.1) a =
          l.foldl (fun acc e => acc + e.1) a := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons e tl ih => intro a; simp only [List.map_cons, List.foldl_cons]; exact ih (a + e.1)
      exact hgen eqs 0
    have hd1 : ∀ e ∈ eqs1, degLe e.1 e.2 := by
      intro e he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact degLe_polyOnePlus (hdeg e0 he0)
    have hdp := degLe_polyProd_pairs eqs1 hd1
    rw [hsum1] at hdp
    exact degLe_mono hsum hdp
  have hind_iff : ∀ x : Fin n → Bool,
      evalRMPoly indV x = true ↔ ∀ e ∈ eqs, evalRMPoly e.2 x = false := by
    intro x
    dsimp only [indV, eqs1]
    rw [evalRMPoly_polyProd, List.all_eq_true]
    constructor
    · intro h e he
      have hm : polyOnePlus e.2 ∈ (eqs.map (fun e => (e.1, polyOnePlus e.2))).map Prod.snd :=
        List.mem_map.mpr ⟨(e.1, polyOnePlus e.2), List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
      have hv := h (polyOnePlus e.2) hm
      rw [evalRMPoly_polyOnePlus] at hv
      cases hval : evalRMPoly e.2 x
      · rfl
      · rw [hval] at hv; cases hv
    · intro h p hp
      rcases List.mem_map.mp hp with ⟨e1, he1, rfl⟩
      rcases List.mem_map.mp he1 with ⟨e, he, rfl⟩
      dsimp only
      rw [evalRMPoly_polyOnePlus, h e he]; rfl
  have hind_x0 : evalRMPoly indV x0 = true := (hind_iff x0).mpr hx0
  constructor
  · -- Constructive witness `x1 ∈ V` with `f x1 = true`
    cases hf : (allAssignments n).find? (fun x => f x && evalRMPoly indV x) with
    | some x1 =>
      have hx1 := List.find?_some hf
      simp only [Bool.and_eq_true] at hx1
      exact ⟨x1, (hind_iff x1).mp hx1.2, hx1.1⟩
    | none =>
      exfalso
      have hvan : ∀ x, f x = true → evalRMPoly indV x = false := fun x hfx => by
        have h := List.find?_eq_none.mp hf x (mem_allAssignments n x)
        rw [hfx, Bool.true_and] at h
        cases hv : evalRMPoly indV x
        · rfl
        · exact absurd hv h
      have h0 := (fullRMRank_iff_poly f).mp hR1 indV hind_deg hvan x0
      rw [hind_x0] at h0; cases h0
  · -- Constructive witness `x2 ∈ V` with `f x2 = false`
    cases hf : (allAssignments n).find? (fun x => !(f x) && evalRMPoly indV x) with
    | some x2 =>
      have hx2 := List.find?_some hf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx2
      exact ⟨x2, (hind_iff x2).mp hx2.2, hx2.1⟩
    | none =>
      exfalso
      have hvan : ∀ x, (!f x) = true → evalRMPoly indV x = false := fun x hfx => by
        have h := List.find?_eq_none.mp hf x (mem_allAssignments n x)
        rw [hfx, Bool.true_and] at h
        cases hv : evalRMPoly indV x
        · rfl
        · exact absurd hv h
      have h0 := (fullRMRank_iff_poly (fun x => !(f x))).mp hR0 indV hind_deg hvan x0
      rw [hind_x0] at h0; cases h0

/-! #### Linear Functional & Basis-Extension Utilities -/

/-- Every `𝔽₂`-linear map `ℓ : 𝔽₂ⁿ → Bool` equals `xorMask (fun i => ℓ (unitVec i))`. -/
theorem linear_func_eq_xorMask {n : Nat} (ℓ : (Fin n → Bool) → Bool)
    (h0 : ℓ (zeroVec n) = false)
    (hxor : ∀ x y, ℓ (xorVec x y) = (ℓ x ^^ ℓ y)) (x : Fin n → Bool) :
    ℓ x = xorMask (fun i => ℓ (unitVec i)) x := by
  have hgen : ∀ l : List (Fin n), l.Nodup →
      ℓ (fun r => if r ∈ l then x r else false) =
      listXor l (fun i => if ℓ (unitVec i) then x i else false) := by
    intro l hnd; induction l with
    | nil =>
      have : (fun _ : Fin n => false) = zeroVec n := rfl
      simp only [List.not_mem_nil, ↓reduceIte, listXor_nil]; exact h0
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      rw [listXor_cons, ← ih hnd.2]
      cases hxa : x a
      · have heq : (fun r : Fin n => if r ∈ a :: tl then x r else false) =
            (fun r : Fin n => if r ∈ tl then x r else false) := funext (fun r => by
          by_cases hra : r = a
          · subst hra; simp [hxa, hnd.1]
          · simp [hra])
        rw [heq]; cases ℓ (unitVec a) <;> simp
      · have heq : (fun r : Fin n => if r ∈ a :: tl then x r else false) =
            xorVec (unitVec a) (fun r : Fin n => if r ∈ tl then x r else false) := funext (fun r => by
          by_cases hra : r = a
          · subst hra; simp [xorVec, unitVec, hxa, hnd.1]
          · simp [xorVec, unitVec, hra, beq_false_of_ne hra])
        rw [heq, hxor]; cases ℓ (unitVec a) <;> simp
  have hfull : (fun r : Fin n => if r ∈ List.finRange n then x r else false) = x :=
    funext (fun r => by simp [List.mem_finRange])
  unfold xorMask
  dsimp only
  conv => lhs; rw [← hfull]
  exact hgen (List.finRange n) (List.nodup_finRange n)

/-- Any linearly independent list `B0` in `𝔽₂ⁿ` extends via `greedyExtend` to a full basis
    `B = pref ++ B0` of exact length `n` spanning all of `𝔽₂ⁿ`. -/
theorem greedyExtend_full_basis {n : Nat} (B0 : List (Fin n → Bool)) (hB0 : LinIndep B0) :
    let stdBasis := (List.finRange n).map unitVec
    let B := greedyExtend B0 stdBasis
    LinIndep B ∧ B.length = n ∧ (∀ x : Fin n → Bool, ∃ c : Fin B.length → Bool, linComb B c = x) := by
  intro stdBasis B
  have hB_ind : LinIndep B := greedyExtend_indep B0 stdBasis hB0
  have hB_span : ∀ x : Fin n → Bool, inSpan B x = true := by
    have hunit : ∀ j : Fin n, inSpan B (unitVec j) = true := fun j =>
      greedyExtend_covers B0 stdBasis (unitVec j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    intro x
    have hgen : ∀ l : List (Fin n), inSpan B (fun i => if i ∈ l then x i else false) = true := by
      intro l; induction l with
      | nil =>
        simp only [List.not_mem_nil, ↓reduceIte]
        exact (inSpan_iff_exists_linComb B _).mpr ⟨fun _ => false, by
          have hz : ∀ bs : List (Fin n → Bool), linComb bs (fun _ => false) = zeroVec n := by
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
              · subst hij; simp [xorVec, unitVec, hxj, hj]
              · simp [xorVec, unitVec, hij, beq_false_of_ne hij])
            rw [heq]; exact inSpan_xor B _ _ (hunit j) ih
    have hfin : (fun i : Fin n => if i ∈ List.finRange n then x i else false) = x :=
      funext (fun i => by simp [List.mem_finRange])
    rw [← hfin]; exact hgen (List.finRange n)
  have hge : n ≤ B.length := by
    have hpow : 2 ^ n ≤ 2 ^ B.length := by
      rw [← allAssignments_length n, ← allAssignments_length B.length]
      apply nodup_length_le_of_cover' (linComb B) (allAssignments n) (allAssignments B.length)
        (nodup_allAssignments n)
      intro y _
      rcases (inSpan_iff_exists_linComb B y).mp (hB_span y) with ⟨c, hc⟩
      exact ⟨c, mem_allAssignments B.length c, hc⟩
    exact Classical.byContradiction (fun hlt => by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) (show B.length < n by omega)
      omega)
  have hle : B.length ≤ n := by
    have hpow : 2 ^ B.length ≤ 2 ^ n := by
      have hnd := nodup_map_inj (linComb B) (allAssignments B.length)
        (nodup_allAssignments B.length) (linComb_inj_of_linIndep B hB_ind)
      have hcov := nodup_length_le_of_cover' id ((allAssignments B.length).map (linComb B))
        (allAssignments n) hnd (fun z _ => ⟨z, mem_allAssignments n z, rfl⟩)
      rw [List.length_map, allAssignments_length, allAssignments_length] at hcov
      exact hcov
    exact Classical.byContradiction (fun hgt => by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) (show n < B.length by omega)
      omega)
  refine ⟨hB_ind, by omega, fun x => (inSpan_iff_exists_linComb B x).mp (hB_span x)⟩

theorem linIndep_of_linComb_inj {n : Nat} :
    ∀ (B : List (Fin n → Bool)),
      (∀ c1 c2 : Fin B.length → Bool, linComb B c1 = linComb B c2 → c1 = c2) →
      LinIndep B := by
  intro B
  induction B with
  | nil => intro _; trivial
  | cons v vs ih =>
    intro hinj
    refine ⟨?_, ?_⟩
    · cases hsp : inSpan vs v
      · rfl
      · exfalso
        rcases (inSpan_iff_exists_linComb vs v).mp hsp with ⟨c, hc⟩
        let c1 : Fin (v :: vs).length → Bool := fun i =>
          if i.val = 0 then true else false
        let c2 : Fin (v :: vs).length → Bool := fun i =>
          if h : i.val = 0 then false
          else c ⟨i.val - 1, by have := i.isLt; have : (v :: vs).length = vs.length + 1 := rfl; omega⟩
        have hlc1 : linComb (v :: vs) c1 = v := by
          simp only [linComb, c1, ↓reduceIte]
          have hz : ∀ (l : List (Fin n → Bool)), linComb l (fun _ => false) = zeroVec n := by
            intro l; induction l with | nil => rfl | cons _ _ ihl => simp [linComb, ihl]
          have hsub : (fun i : Fin vs.length => if i.val + 1 = 0 then true else false) = fun _ => false :=
            funext (fun _ => rfl)
          rw [hsub, hz vs, xorVec_zero]
        have hlc2 : linComb (v :: vs) c2 = v := by
          simp only [linComb, c2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          have hsub : (fun i : Fin vs.length =>
              if h : i.val + 1 = 0 then false
              else c ⟨i.val + 1 - 1, by have := i.isLt; omega⟩) = c :=
            funext (fun i => by simp)
          rw [hsub, hc]
        have heq := hinj c1 c2 (hlc1.trans hlc2.symm)
        have h0 := congrFun heq ⟨0, Nat.zero_lt_succ _⟩
        simp [c1, c2] at h0
    · apply ih
      intro c1 c2 hlc
      let e1 : Fin (v :: vs).length → Bool := fun i =>
        if h : i.val = 0 then false
        else c1 ⟨i.val - 1, by have := i.isLt; have : (v :: vs).length = vs.length + 1 := rfl; omega⟩
      let e2 : Fin (v :: vs).length → Bool := fun i =>
        if h : i.val = 0 then false
        else c2 ⟨i.val - 1, by have := i.isLt; have : (v :: vs).length = vs.length + 1 := rfl; omega⟩
      have he : linComb (v :: vs) e1 = linComb (v :: vs) e2 := by
        simp only [linComb, e1, e2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        have h1 : (fun i : Fin vs.length => if h : i.val + 1 = 0 then false else c1 ⟨i.val + 1 - 1, by have := i.isLt; omega⟩) = c1 :=
          funext (fun i => by simp)
        have h2 : (fun i : Fin vs.length => if h : i.val + 1 = 0 then false else c2 ⟨i.val + 1 - 1, by have := i.isLt; omega⟩) = c2 :=
          funext (fun i => by simp)
        rw [h1, h2, hlc]
      have heq := hinj e1 e2 he
      funext i
      have hi := congrFun heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      simpa [e1, e2] using hi

theorem linComb_append {n : Nat} :
    ∀ (l1 l2 : List (Fin n → Bool)) (c : Fin (l1 ++ l2).length → Bool),
      linComb (l1 ++ l2) c =
        xorVec (linComb l1 (fun i => c ⟨i.val, by have := i.isLt; rw [List.length_append]; omega⟩))
               (linComb l2 (fun j => c ⟨l1.length + j.val, by have := j.isLt; rw [List.length_append]; omega⟩)) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 c
    simp only [List.nil_append, linComb, zero_xorVec, List.length_nil, Nat.zero_add]
    congr 1
  | cons a tl ih =>
    intro l2 c
    simp only [List.cons_append, linComb, List.length_cons]
    let c' : Fin (tl ++ l2).length → Bool := fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hrec := ih l2 c'
    have h1 : (fun i : Fin tl.length => c' ⟨i.val, by have := i.isLt; rw [List.length_append]; omega⟩) =
        (fun i : Fin tl.length => c ⟨i.val + 1, by have := i.isLt; rw [List.length_append, List.length_cons]; omega⟩) := rfl
    have h2 : (fun j : Fin l2.length => c' ⟨tl.length + j.val, by have := j.isLt; rw [List.length_append]; omega⟩) =
        (fun j : Fin l2.length => c ⟨tl.length + 1 + j.val, by have := j.isLt; rw [List.length_append, List.length_cons]; omega⟩) := by
      funext j; dsimp only [c']; congr 1; apply Fin.ext; simp; omega
    rw [h1, h2] at hrec
    rw [hrec]
    cases c ⟨0, Nat.zero_lt_succ _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, xorVec_assoc]

theorem linComb_zero_coeffs {n : Nat} :
    ∀ (l : List (Fin n → Bool)), linComb l (fun _ => false) = zeroVec n := by
  intro l; induction l with
  | nil => rfl
  | cons _ _ ih => simp [linComb, ih]

/-- **Corollary (`fullRMRank_implies_affineDisperser`):**
    Full $\mathrm{RM}(n, n - d)$ column rank on both `f` and `!f` implies `AffineDisperser d f`. -/
theorem fullRMRank_implies_affineDisperser {n d : Nat} (hd : d ≤ n)
    {f : (Fin n → Bool) → Bool}
    (hR1 : FullRMRank n (n - d) f) (hR0 : FullRMRank n (n - d) (fun x => !(f x))) :
    AffineDisperser d f := by
  intro ψ
  let x0 := ψ.eval (zeroVec d)
  let B0 : List (Fin n → Bool) := (List.finRange d).map (fun i => xorVec (ψ.eval (unitVec i)) x0)
  have ⟨hB0_len, hψ_eq⟩ := affineEmb_eq_shift_linComb ψ
  change B0.length = d at hB0_len
  have hB0_ind : LinIndep B0 := by
    apply linIndep_of_linComb_inj B0
    intro c1 c2 hlc
    let y1 : Fin d → Bool := fun i => c1 ⟨i.val, by have := i.isLt; omega⟩
    let y2 : Fin d → Bool := fun i => c2 ⟨i.val, by have := i.isLt; omega⟩
    have hy : ψ.eval y1 = ψ.eval y2 := by
      rw [hψ_eq y1, hψ_eq y2]
      have h1 : (fun i : Fin B0.length => y1 ⟨i.val, by have := i.isLt; omega⟩) = c1 := funext (fun i => rfl)
      have h2 : (fun i : Fin B0.length => y2 ⟨i.val, by have := i.isLt; omega⟩) = c2 := funext (fun i => rfl)
      rw [h1, h2, hlc]
    have hyeq := ψ.inj y1 y2 hy
    funext i
    have := congrFun hyeq ⟨i.val, by have := i.isLt; omega⟩
    exact this
  let stdBasis := (List.finRange n).map unitVec
  let B := greedyExtend B0 stdBasis
  rcases greedyExtend_suffix B0 stdBasis with ⟨pref, hpref⟩
  have hB_eq : B = pref ++ B0 := hpref
  have ⟨hB_ind, hB_len, hB_span⟩ := greedyExtend_full_basis B0 hB0_ind
  change LinIndep B at hB_ind
  change B.length = n at hB_len
  change ∀ x : Fin n → Bool, ∃ c : Fin B.length → Bool, linComb B c = x at hB_span
  have hpref_len : pref.length = n - d := by
    have : B.length = pref.length + B0.length := by rw [hB_eq, List.length_append]
    omega
  -- Construct inverse coordinate extraction `coordOf x : Fin B.length → Bool` with `linComb B (coordOf x) = x`
  let coordOf : (Fin n → Bool) → (Fin B.length → Bool) := fun x =>
    match (allAssignments B.length).find? (fun c => decide (linComb B c = x)) with
    | some c => c
    | none   => zeroVec B.length
  have hcoord_spec : ∀ x : Fin n → Bool, linComb B (coordOf x) = x := by
    intro x
    dsimp only [coordOf]
    cases hf : (allAssignments B.length).find? (fun c => decide (linComb B c = x)) with
    | some c =>
      have h := List.find?_some hf
      exact of_decide_eq_true h
    | none =>
      exfalso
      rcases hB_span x with ⟨c, hc⟩
      have hnot := List.find?_eq_none.mp hf c (mem_allAssignments B.length c)
      simp [hc] at hnot
  have hcoord_inj_val : ∀ (c : Fin B.length → Bool), coordOf (linComb B c) = c := fun c =>
    linComb_inj_of_linIndep B hB_ind _ _ (hcoord_spec (linComb B c))
  have hcoord_xor : ∀ x y, coordOf (xorVec x y) = xorVec (coordOf x) (coordOf y) := by
    intro x y
    apply linComb_inj_of_linIndep B hB_ind
    rw [hcoord_spec]
    change xorVec x y = linComb B (fun i => coordOf x i ^^ coordOf y i)
    rw [linComb_xor, hcoord_spec, hcoord_spec]
  have hcoord_zero : coordOf (zeroVec n) = zeroVec B.length := by
    apply linComb_inj_of_linIndep B hB_ind
    rw [hcoord_spec]
    exact (linComb_zero_coeffs B).symm
  -- Build the `pref.length = n - d` defining degree-1 equations `coordOf (x ⊕ x0) s = false`!
  let eqOf : Fin pref.length → Nat × Poly n := fun s =>
    let idx : Fin B.length := ⟨s.val, by have := s.isLt; rw [hB_eq, List.length_append]; omega⟩
    let mask : Fin n → Bool := fun i => coordOf (unitVec i) idx
    let bias : Bool := coordOf x0 idx
    (1, polyAff mask bias)
  let eqs : List (Nat × Poly n) := (List.finRange pref.length).map eqOf
  have heqs_deg : ∀ e ∈ eqs, degLe e.1 e.2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨s, _, rfl⟩
    exact degLe_polyAff _ _
  have heqs_sum : eqs.foldl (fun acc e => acc + e.1) 0 ≤ n - d := by
    have hgen : ∀ l : List (Fin pref.length),
        (l.map eqOf).foldl (fun acc e => acc + e.1) 0 = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons, eqOf]
        rw [Circuit.foldl_add_shift (tl.map eqOf) (fun e => e.1) 1, ih]; omega
    dsimp only [eqs]
    rw [hgen, List.length_finRange, hpref_len]
    exact Nat.le_refl _
  have heval_eqOf : ∀ (s : Fin pref.length) (x : Fin n → Bool),
      evalRMPoly (eqOf s).2 x = coordOf (xorVec x x0) ⟨s.val, by have := s.isLt; rw [hB_eq, List.length_append]; omega⟩ := by
    intro s x
    dsimp only [eqOf]
    rw [evalRMPoly_polyAff]
    let idx : Fin B.length := ⟨s.val, by have := s.isLt; rw [hB_eq, List.length_append]; omega⟩
    have hlin := linear_func_eq_xorMask (fun z => coordOf z idx)
      (by rw [hcoord_zero]; rfl) (fun u v => by rw [hcoord_xor]; rfl) x
    rw [← hlin, hcoord_xor]; dsimp only [xorVec]; exact bool_xor_comm _ _
  -- Variety `{x : ∀ e ∈ eqs, evalRMPoly e.2 x = false}` equals `im(ψ)`!
  have hx0_in : ∀ e ∈ eqs, evalRMPoly e.2 x0 = false := by
    intro e he
    rcases List.mem_map.mp he with ⟨s, _, rfl⟩
    rw [heval_eqOf, xorVec_self, hcoord_zero]; rfl
  have hmem_im : ∀ x : Fin n → Bool, (∀ e ∈ eqs, evalRMPoly e.2 x = false) →
      ∃ y : Fin d → Bool, ψ.eval y = x := by
    intro x hvan
    let c := coordOf (xorVec x x0)
    have hc_eq : linComb (pref ++ B0) (fun i => c ⟨i.val, by rw [hB_eq]; exact i.isLt⟩) = xorVec x x0 := by
      have hspec := hcoord_spec (xorVec x x0)
      have hcast : ∀ (l1 l2 : List (Fin n → Bool)) (h : l1 = l2) (v : Fin l1.length → Bool),
          linComb l2 (fun i => v ⟨i.val, h ▸ i.isLt⟩) = linComb l1 v := by
        intro l1 l2 h v; subst h; rfl
      exact (hcast B (pref ++ B0) hB_eq c).trans hspec
    rw [linComb_append] at hc_eq
    have hpref0 : (fun i : Fin pref.length =>
        c ⟨i.val, by have := i.isLt; rw [hB_eq, List.length_append]; omega⟩) = (fun _ => false) := by
      funext s
      have he : eqOf s ∈ eqs := List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
      have hvs := hvan (eqOf s) he
      rw [heval_eqOf s x] at hvs
      exact hvs
    rw [hpref0, linComb_zero_coeffs, zero_xorVec] at hc_eq
    let y : Fin d → Bool := fun j =>
      c ⟨pref.length + j.val, by have := j.isLt; rw [hB_eq, List.length_append]; omega⟩
    refine ⟨y, ?_⟩
    rw [hψ_eq y]
    have hB0_match : (fun i : Fin B0.length => y ⟨i.val, by have := i.isLt; omega⟩) =
        (fun j : Fin B0.length => c ⟨pref.length + j.val, by have := j.isLt; rw [hB_eq, List.length_append]; omega⟩) :=
      funext (fun _ => rfl)
    rw [hB0_match, hc_eq, xorVec_comm x0, xorVec_cancel_right]
  have hdisp := fullRMRank_implies_polyDisp hR1 hR0 eqs heqs_deg heqs_sum ⟨x0, hx0_in⟩
  rcases hdisp with ⟨⟨x1, hx1_in, hx1_t⟩, ⟨x2, hx2_in, hx2_f⟩⟩
  rcases hmem_im x1 hx1_in with ⟨y1, hy1⟩
  rcases hmem_im x2 hx2_in with ⟨y2, hy2⟩
  refine ⟨y1, y2, ?_⟩
  dsimp only
  rw [hy1, hy2, hx1_t, hx2_f]; decide

/-- Composing `fullRMRank_implies_affineDisperser` with `theorem_affine_disperser_3n_sizeGe`:
    full `RM(n, D)` rank on both `f` and `!f` certifies `C_{B_2}(f) ≥ 4D + 1 - n`.
    (Soundness only: no function with such a rank pair is exhibited in this library.) -/
theorem fullRMRank_implies_sizeGe {n D : Nat} (hD : D ≤ n)
    {f : (Fin n → Bool) → Bool}
    (hR1 : FullRMRank n D f) (hR0 : FullRMRank n D (fun x => !(f x))) :
    Circuit.SizeGe f (4 * D + 1 - n) := by
  have hdisp : AffineDisperser (n - D) f := by
    have hsub : n - (n - D) = D := by omega
    rw [← hsub] at hR1 hR0
    exact fullRMRank_implies_affineDisperser (by omega) hR1 hR0
  have hge := theorem_affine_disperser_3n_sizeGe (by omega) hdisp
  intro g c hcomp
  have := hge g c hcomp
  omega

/-! ### Part 3: Complete Soundness of v21 Theorem I-v15 ($k$-Space Grouped RM Rank Certificate) -/

/-- Assemble coordinates `(a, b, w, z) ∈ 𝔽₂ × 𝔽₂ × 𝔽₂ᵏ × 𝔽₂ᵐ` into `Fin (2 + k + m) → Bool`. -/
def joinSplit {k m : Nat} (a b : Bool) (w : Fin k → Bool) (z : Fin m → Bool) :
    Fin (2 + k + m) → Bool := fun idx =>
  if h0 : idx.val = 0 then a
  else if h1 : idx.val = 1 then b
  else if hk : idx.val < 2 + k then w ⟨idx.val - 2, by omega⟩
  else z ⟨idx.val - (2 + k), by have := idx.isLt; omega⟩

/-- Evaluate a linear split `B : AffineEmb (2 + k + m) n` at `(a, b, w, z)`. -/
def evalSplit {n k m : Nat} (B : AffineEmb (2 + k + m) n)
    (a b : Bool) (w : Fin k → Bool) (z : Fin m → Bool) : Fin n → Bool :=
  B.eval (joinSplit a b w z)

/-- Fiber-OR marked set in `Q / U ≅ 𝔽₂ᵐ` for odd-weight squares along `(u, v)`. -/
def fiberOdd {n k m : Nat} (f : (Fin n → Bool) → Bool)
    (B : AffineEmb (2 + k + m) n) (z : Fin m → Bool) : Bool :=
  (allAssignments k).any (fun w =>
    isOddWeight (f (evalSplit B false false w z)) (f (evalSplit B false true w z))
                (f (evalSplit B true  false w z)) (f (evalSplit B true  true w z)))

/-- Fiber-OR marked set in `Q / U ≅ 𝔽₂ᵐ` for parity (checkerboard) squares along `(u, v)`. -/
def fiberPar {n k m : Nat} (f : (Fin n → Bool) → Bool)
    (B : AffineEmb (2 + k + m) n) (z : Fin m → Bool) : Bool :=
  (allAssignments k).any (fun w =>
    isParity    (f (evalSplit B false false w z)) (f (evalSplit B false true w z))
                (f (evalSplit B true  false w z)) (f (evalSplit B true  true w z)))

/-- **v21 Theorem I-v15 $k$-Space Grouped Reed–Muller Rank Certificate:**
    On every linear split `B : 𝔽₂^{2 + k + m} → 𝔽₂ⁿ` (`B(0) = 0`, `m = n - 2 - k`),
    both fiber-OR marked sets `fiberOdd f B` and `fiberPar f B` have full $\mathrm{RM}(m, t)$
    column rank. (No function satisfying this certificate is exhibited in this library; the
    theorems below prove that the certificate is sound, not that it is attainable.) -/
def GroupedRMRankCert {n : Nat} (k t : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (B : AffineEmb (2 + k + (n - 2 - k)) n),
    B.eval (zeroVec (2 + k + (n - 2 - k))) = zeroVec n →
    FullRMRank (n - 2 - k) t (fiberOdd f B) ∧ FullRMRank (n - 2 - k) t (fiberPar f B)

private theorem isOddWeight_klein4_rm (a0 b0 f00 f01 f10 f11 : Bool) :
    isOddWeight
      (match a0, b0 with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)
      (match a0, !b0 with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)
      (match !a0, b0 with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)
      (match !a0, !b0 with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) =
    isOddWeight f00 f01 f10 f11 := by
  cases a0 <;> cases b0 <;> cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> rfl

private theorem isParity_klein4_rm (a0 b0 f00 f01 f10 f11 : Bool) :
    isParity
      (match a0, b0 with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)
      (match a0, !b0 with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)
      (match !a0, b0 with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)
      (match !a0, !b0 with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) =
    isParity f00 f01 f10 f11 := by
  cases a0 <;> cases b0 <;> cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> rfl

/-- **Complete Soundness of v21 Theorem I-v15 (`groupedRMRank_implies_Rt`):**
    Whenever `t + k + 2 ≤ n`, the $k$-space grouped $\mathrm{RM}(n - 2 - k, t)$ rank certificate
    unconditionally implies `R_t t f`. -/
theorem groupedRMRank_implies_Rt {n k t : Nat} (htk : t + k + 2 ≤ n)
    {f : (Fin n → Bool) → Bool} (hcert : GroupedRMRankCert k t f) :
    R_t t f := by
  intro r hr φ i j hij
  -- First show `r ≤ n` (from injectivity of `φ`)
  have hr_le_n : r ≤ n := by
    have hpow : 2 ^ r ≤ 2 ^ n := by
      have hnd := nodup_map_inj φ.eval (allAssignments r) (nodup_allAssignments r) φ.inj
      have hcov := nodup_length_le_of_cover' id ((allAssignments r).map φ.eval)
        (allAssignments n) hnd (fun z _ => ⟨z, mem_allAssignments n z, rfl⟩)
      rw [List.length_map, allAssignments_length, allAssignments_length] at hcov
      exact hcov
    exact Classical.byContradiction (fun hgt => by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) (show n < r by omega)
      omega)
  have hr_ge : 2 + k ≤ r := by omega
  let m := n - 2 - k
  have hnm : 2 + k + m = n := by omega
  let x0 := φ.eval (zeroVec r)
  let Lφ : (Fin r → Bool) → (Fin n → Bool) := fun y => xorVec (φ.eval y) x0
  have hLφ_xor : ∀ y1 y2, Lφ (xorVec y1 y2) = xorVec (Lφ y1) (Lφ y2) := by
    intro y1 y2; funext s
    have haff := φ.affine y1 y2 (zeroVec r) s
    have harg : (fun q => (y1 q ^^ y2 q) ^^ zeroVec r q) = xorVec y1 y2 :=
      funext (fun _ => bool_xor_false _)
    rw [harg] at haff
    dsimp only [Lφ, x0, xorVec]; rw [haff]
    cases φ.eval y1 s <;> cases φ.eval y2 s <;> cases φ.eval (zeroVec r) s <;> rfl
  have hLφ_inj : ∀ y1 y2, Lφ y1 = Lφ y2 → y1 = y2 := by
    intro y1 y2 heq; apply φ.inj
    have := congrArg (fun v => xorVec v x0) heq
    simpa [Lφ, xorVec_cancel_right] using this
  -- Reorder `Fin r` so `i` is index `0`, `j` is index `1`, followed by `rest` (`length = r - 2`)
  let rest : List (Fin r) := (List.finRange r).filter (fun q => (q != i) && (q != j))
  let ordR : List (Fin r) := i :: j :: rest
  have hrest_nd : rest.Nodup := nodup_filter_any _ _ (List.nodup_finRange r)
  have hi_not_rest : i ∉ rest := by
    intro h; have := (List.mem_filter.mp h).2; simp at this
  have hj_not_rest : j ∉ rest := by
    intro h; have := (List.mem_filter.mp h).2; simp at this
  have hordR_nd : ordR.Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, (List.nodup_cons.mpr ⟨hj_not_rest, hrest_nd⟩)⟩
    rcases List.mem_cons.mp h with rfl | hmem
    · exact hij rfl
    · exact hi_not_rest hmem
  have hordR_mem : ∀ q : Fin r, q ∈ ordR := by
    intro q
    by_cases hqi : q = i
    · subst hqi; exact List.mem_cons_self
    · by_cases hqj : q = j
      · subst hqj; exact List.mem_cons_of_mem i List.mem_cons_self
      · exact List.mem_cons_of_mem i (List.mem_cons_of_mem j
          (List.mem_filter.mpr ⟨List.mem_finRange q, by simp [bne_iff_ne, hqi, hqj]⟩))
  have hordR_len : ordR.length = r := by
    have h1 := nodup_length_le_of_cover' id ordR (List.finRange r) hordR_nd
      (fun q _ => ⟨q, List.mem_finRange q, rfl⟩)
    have h2 := nodup_length_le_of_cover' id (List.finRange r) ordR (List.nodup_finRange r)
      (fun q _ => ⟨q, hordR_mem q, rfl⟩)
    rw [List.length_finRange] at h1 h2; omega
  -- Construct linearly independent list `B0 = ordR.map (Lφ ∘ unitVec)` of length `r`!
  let B0 : List (Fin n → Bool) := ordR.map (fun q => Lφ (unitVec q))
  have hB0_len : B0.length = r := by simp [B0, hordR_len]
  have hlinComb_ordR : ∀ (c : Fin B0.length → Bool),
      linComb B0 c = Lφ (fun q => listXor (List.finRange ordR.length)
        (fun idx => if c ⟨idx.val, by simp only [B0, List.length_map]; exact idx.isLt⟩ && (q == ordR[idx]) then true else false)) := by
    have hgen : ∀ (l : List (Fin r)) (c : Fin (l.map (fun q => Lφ (unitVec q))).length → Bool),
        linComb (l.map (fun q => Lφ (unitVec q))) c =
        Lφ (fun q => listXor (List.finRange l.length)
          (fun idx => if c ⟨idx.val, by rw [List.length_map]; exact idx.isLt⟩ && (q == l[idx]) then true else false)) := by
      intro l; induction l with
      | nil =>
        intro c
        change zeroVec n = Lφ (fun q => listXor (List.finRange 0) _)
        simp only [List.finRange_zero, listXor_nil]
        exact (xorVec_self x0).symm
      | cons a tl ih =>
        intro c
        dsimp only [List.map, linComb]
        let c_tl : Fin (tl.map (fun q => Lφ (unitVec q))).length → Bool :=
          fun idx => c ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩
        have hrec := ih c_tl
        have harg : (fun q : Fin r => listXor (List.finRange (a :: tl).length)
            (fun idx => if c ⟨idx.val, by rw [List.length_map]; exact idx.isLt⟩ && (q == (a :: tl)[idx]) then true else false)) =
            xorVec (if c ⟨0, Nat.zero_lt_succ _⟩ then unitVec a else zeroVec r)
              (fun q => listXor (List.finRange tl.length)
                (fun idx => if c_tl ⟨idx.val, by rw [List.length_map]; exact idx.isLt⟩ && (q == tl[idx]) then true else false)) := by
          funext q
          have hfr : List.finRange (a :: tl).length =
              ⟨0, Nat.zero_lt_succ _⟩ :: (List.finRange tl.length).map Fin.succ := List.finRange_succ
          rw [hfr, listXor_cons, listXor_map]
          dsimp only [xorVec, unitVec, zeroVec, c_tl]
          cases c ⟨0, Nat.zero_lt_succ _⟩
          · simp [zeroVec]
          · by_cases hqa : q = a
            · subst hqa; simp [unitVec]
            · simp [unitVec, beq_false_of_ne hqa]
        rw [harg, hLφ_xor]
        cases hc0 : c ⟨0, Nat.zero_lt_succ _⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz : Lφ (zeroVec r) = zeroVec n := xorVec_self x0
          rw [hz, zero_xorVec]; exact hrec
        · simp only [↓reduceIte]; rw [hrec]
    exact hgen ordR
  have hB0_ind : LinIndep B0 := by
    apply linIndep_of_linComb_inj B0
    intro c1 c2 hlc
    rw [hlinComb_ordR c1, hlinComb_ordR c2] at hlc
    have hy := hLφ_inj _ _ hlc
    funext idx
    let q := ordR[idx.val]'(by have := idx.isLt; simp only [B0, List.length_map] at this; exact this)
    have hq := congrFun hy q
    -- Evaluate the listXor at `q = ordR[idx]` (unique occurrence by `ordR.Nodup`!)
    have heval_at : ∀ (c : Fin B0.length → Bool),
        listXor (List.finRange ordR.length)
          (fun t => if c ⟨t.val, by simp only [B0, List.length_map]; exact t.isLt⟩ && (q == ordR[t]) then true else false) =
        c idx := by
      intro c
      let idxR : Fin ordR.length := ⟨idx.val, by have := idx.isLt; simp only [B0, List.length_map] at this; exact this⟩
      have huniq : ∀ t : Fin ordR.length, (q == ordR[t]) = (t == idxR) := by
        intro t
        by_cases ht : t = idxR
        · subst ht; simp [q, idxR]
        · have hne : q ≠ ordR[t] := by
            intro heq
            have hidx_eq := nodup_getElem_inj ordR hordR_nd idx.val t.val _ t.isLt heq
            exact ht (Fin.ext hidx_eq.symm)
          rw [beq_false_of_ne hne, beq_false_of_ne ht]
      have hfn : (fun t : Fin ordR.length =>
          if c ⟨t.val, by simp only [B0, List.length_map]; exact t.isLt⟩ && (q == ordR[t]) then true else false) =
          (fun t : Fin ordR.length => if t == idxR then c idx else false) := by
        funext t; rw [huniq t]
        by_cases ht : t = idxR
        · subst ht
          have heq_idx : (⟨idxR.val, by simp only [B0, List.length_map]; exact idxR.isLt⟩ : Fin B0.length) = idx :=
            Fin.ext rfl
          rw [heq_idx]; simp
        · simp [beq_false_of_ne ht]
      rw [hfn]
      have hsing := xorMask_single idxR (fun _ => c idx)
      unfold xorMask at hsing
      simpa using hsing
    rw [heval_at c1, heval_at c2] at hq
    exact hq
  -- Extend `B0` to a full basis `B_raw = pref ++ B0`, then reorder to `B_ord = B0 ++ pref`!
  let stdBasis := (List.finRange n).map unitVec
  let B_raw := greedyExtend B0 stdBasis
  rcases greedyExtend_suffix B0 stdBasis with ⟨pref, hpref⟩
  have hBraw_eq : B_raw = pref ++ B0 := hpref
  have ⟨hBraw_ind, hBraw_len, hBraw_span⟩ := greedyExtend_full_basis B0 hB0_ind
  change LinIndep B_raw at hBraw_ind
  change B_raw.length = n at hBraw_len
  change ∀ x : Fin n → Bool, ∃ c : Fin B_raw.length → Bool, linComb B_raw c = x at hBraw_span
  let B_ord := B0 ++ pref
  have hBord_len : B_ord.length = 2 + k + m := by
    have : B_raw.length = pref.length + B0.length := by rw [hBraw_eq, List.length_append]
    simp only [B_ord, List.length_append]; omega
  have hpref_len : pref.length = n - r := by
    have : B_raw.length = pref.length + B0.length := by rw [hBraw_eq, List.length_append]
    omega
  -- `linComb B_ord` is injective and surjective (just swaps the two halves of `B_raw = pref ++ B0`!)
  have hBord_inj : ∀ c1 c2 : Fin B_ord.length → Bool, linComb B_ord c1 = linComb B_ord c2 → c1 = c2 := by
    intro c1 c2 hlc
    let sw : (Fin B_ord.length → Bool) → (Fin B_raw.length → Bool) := fun c s =>
      if hs : s.val < pref.length then c ⟨B0.length + s.val, by simp [B_ord]; omega⟩
      else c ⟨s.val - pref.length, by have := s.isLt; simp only [B_ord, List.length_append]; omega⟩
    have hsw_lc : ∀ c, linComb B_raw (sw c) = linComb B_ord c := by
      intro c
      have hcast : ∀ (l1 l2 : List (Fin n → Bool)) (h : l1 = l2) (v : Fin l1.length → Bool),
          linComb l1 v = linComb l2 (fun s => v ⟨s.val, h ▸ s.isLt⟩) := by
        intro l1 l2 h v; subst h; rfl
      rw [hcast B_raw (pref ++ B0) hBraw_eq (sw c), linComb_append, linComb_append, xorVec_comm]
      congr 1
      · congr 1; funext s; dsimp only [sw]
        have hs : ¬ (pref.length + s.val < pref.length) := by omega
        simp only [hs, ↓reduceDIte]
        congr 1; apply Fin.ext; simp
      · congr 1; funext s; dsimp only [sw]
        have hs : s.val < pref.length := s.isLt
        simp only [hs, ↓reduceDIte]
    have hsw_eq := linComb_inj_of_linIndep B_raw hBraw_ind (sw c1) (sw c2)
      ((hsw_lc c1).trans (hlc.trans (hsw_lc c2).symm))
    funext s
    by_cases hs : s.val < B0.length
    · have h := congrFun hsw_eq ⟨pref.length + s.val, by omega⟩
      dsimp only [sw] at h
      simp only [show ¬ (pref.length + s.val < pref.length) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left] at h
      exact h
    · have h := congrFun hsw_eq ⟨s.val - B0.length, by have := s.isLt; simp only [B_ord, List.length_append] at this; omega⟩
      dsimp only [sw] at h
      have hlt : s.val - B0.length < pref.length := by have := s.isLt; simp [B_ord] at this; omega
      simp only [hlt, ↓reduceDIte] at h
      have hseq : (⟨B0.length + (s.val - B0.length), by simp [B_ord]; omega⟩ : Fin B_ord.length) = s :=
        Fin.ext (by simp; omega)
      rw [hseq] at h; exact h
  -- Build the linear `AffineEmb (2 + k + m) n` from `B_ord`!
  let B_emb : AffineEmb (2 + k + m) n :=
    { eval := fun c => linComb B_ord (fun s => c ⟨s.val, by have := s.isLt; omega⟩)
      affine := fun c1 c2 c3 coord => by
        have h1 := linComb_xor B_ord
          (fun s => c1 ⟨s.val, by have := s.isLt; omega⟩ ^^ c2 ⟨s.val, by have := s.isLt; omega⟩)
          (fun s => c3 ⟨s.val, by have := s.isLt; omega⟩)
        have h2 := linComb_xor B_ord
          (fun s => c1 ⟨s.val, by have := s.isLt; omega⟩)
          (fun s => c2 ⟨s.val, by have := s.isLt; omega⟩)
        rw [h2] at h1
        exact congrFun h1 coord
      inj := fun c1 c2 h => by
        have heq := hBord_inj _ _ h
        funext s
        exact congrFun heq ⟨s.val, by have := s.isLt; omega⟩ }
  have hB_emb_0 : B_emb.eval (zeroVec (2 + k + m)) = zeroVec n := linComb_zero_coeffs B_ord
  have ⟨hRankOdd, hRankPar⟩ := hcert B_emb hB_emb_0
  -- Express `x0` in `B_emb` coordinates: `x0 = B_emb.eval (joinSplit a0 b0 w0 z0)`!
  have hx0_coord : ∃ c0 : Fin (2 + k + m) → Bool, B_emb.eval c0 = x0 := by
    rcases hBraw_span x0 with ⟨cr, hcr⟩
    let c0 : Fin (2 + k + m) → Bool := fun s =>
      if hs : s.val < B0.length then cr ⟨pref.length + s.val, by omega⟩
      else cr ⟨s.val - B0.length, by have := s.isLt; omega⟩
    refine ⟨c0, ?_⟩
    dsimp only [B_emb]
    have hcast : ∀ (l1 l2 : List (Fin n → Bool)) (h : l1 = l2) (v : Fin l1.length → Bool),
        linComb l1 v = linComb l2 (fun s => v ⟨s.val, h ▸ s.isLt⟩) := by
      intro l1 l2 h v; subst h; rfl
    rw [← hcr, hcast B_raw (pref ++ B0) hBraw_eq cr, linComb_append, linComb_append, xorVec_comm]
    congr 1
    · congr 1; funext s; dsimp only [c0]
      have hs : ¬ (B0.length + s.val < B0.length) := by omega
      simp only [hs, ↓reduceDIte]
      congr 1; apply Fin.ext; simp
    · congr 1; funext s; dsimp only [c0]
      have hs : s.val < B0.length := s.isLt
      simp only [hs, ↓reduceDIte]
  rcases hx0_coord with ⟨c0, hc0⟩
  let a0 : Bool := c0 ⟨0, by omega⟩
  let b0 : Bool := c0 ⟨1, by omega⟩
  let w0 : Fin k → Bool := fun s => c0 ⟨2 + s.val, by have := s.isLt; omega⟩
  let z0 : Fin m → Bool := fun s => c0 ⟨2 + k + s.val, by have := s.isLt; omega⟩
  have hc0_join : joinSplit a0 b0 w0 z0 = c0 := by
    funext idx; unfold joinSplit
    by_cases h0 : idx.val = 0
    · simp only [h0, ↓reduceDIte]; dsimp only [a0]; congr 1; exact Fin.ext h0.symm
    · by_cases h1 : idx.val = 1
      · simp only [h0, ↓reduceDIte]; simp only [h1, ↓reduceDIte]; dsimp only [b0]; congr 1; exact Fin.ext h1.symm
      · by_cases hk : idx.val < 2 + k
        · simp only [h0, h1, hk, ↓reduceDIte]; dsimp only [w0]; congr 1; exact Fin.ext (by simp; omega)
        · simp only [h0, h1, hk, ↓reduceDIte]; dsimp only [z0]; congr 1; exact Fin.ext (by simp; omega)
  -- Key geometric lemma: whenever `z : Fin m → Bool` agrees with `z0` on the last `n - r` coords (`r - 2 - k ≤ s.val`),
  -- EVERY 4-bit corner `evalSplit B_emb a b w z` equals `φ.eval (set2 y i j (a ^^ a0) (b ^^ b0))`!
  let cutIdx := r - (2 + k)
  have hlift_square : ∀ (w : Fin k → Bool) (z : Fin m → Bool),
      (∀ s : Fin m, cutIdx ≤ s.val → z s = z0 s) →
      ∃ y : Fin r → Bool, ∀ a b : Bool,
        evalSplit B_emb a b w z = φ.eval (set2 y i j (a ^^ a0) (b ^^ b0)) := by
    intro w z hzagree
    -- Compute the `B_ord` difference vector `d := joinSplit a b w z ⊕ joinSplit a0 b0 w0 z0`!
    -- Its `pref` part vanishes identically, so `evalSplit B_emb a b w z = x0 ⊕ linComb B0 d_head`!
    let baseC : Fin B0.length → Bool := fun s =>
      let idx : Fin (2 + k + m) := ⟨s.val, by have := s.isLt; omega⟩
      if s.val = 0 then false
      else if s.val = 1 then false
      else joinSplit false false w z idx ^^ c0 idx
    let y : Fin r → Bool := fun q =>
      listXor (List.finRange ordR.length)
        (fun idx => if baseC ⟨idx.val, by simp only [B0, List.length_map]; exact idx.isLt⟩ && (q == ordR[idx]) then true else false)
    refine ⟨y, fun a b => ?_⟩
    have hdiff : evalSplit B_emb a b w z = xorVec x0 (B_emb.eval (xorVec (joinSplit a b w z) c0)) := by
      unfold evalSplit
      rw [← hc0]
      have hBxor : ∀ u v, B_emb.eval (xorVec u v) = xorVec (B_emb.eval u) (B_emb.eval v) := by
        intro u v; funext coord
        have haff := B_emb.affine u v (zeroVec (2 + k + m)) coord
        have harg : (fun s => (u s ^^ v s) ^^ zeroVec (2 + k + m) s) = xorVec u v :=
          funext (fun _ => bool_xor_false _)
        rw [harg, hB_emb_0] at haff
        dsimp only [xorVec, zeroVec] at haff ⊢
        rw [haff, bool_xor_false]
      rw [hBxor, xorVec_comm (B_emb.eval c0), xorVec_cancel_right]
    rw [hdiff]
    -- Show `B_emb.eval (xorVec (joinSplit a b w z) c0) = Lφ (set2 y i j (a ^^ a0) (b ^^ b0))`!
    let fullD := xorVec (joinSplit a b w z) c0
    have hpref_zero : ∀ s : Fin pref.length,
        fullD ⟨B0.length + s.val, by have := s.isLt; omega⟩ = false := by
      intro s
      dsimp only [fullD, xorVec]
      rw [← hc0_join]
      unfold joinSplit
      have hs := s.isLt
      simp only [show B0.length + s.val ≠ 0 by omega, show B0.length + s.val ≠ 1 by omega,
        show ¬ (B0.length + s.val < 2 + k) by omega, ↓reduceDIte]
      have hcut : cutIdx ≤ B0.length + s.val - (2 + k) := by dsimp only [cutIdx]; omega
      rw [hzagree ⟨B0.length + s.val - (2 + k), by omega⟩ hcut, bool_xor_self]
    have hB_eq_B0 : B_emb.eval fullD =
        linComb B0 (fun s => fullD ⟨s.val, by have := s.isLt; omega⟩) := by
      dsimp only [B_emb]
      rw [linComb_append]
      have htail : (fun s : Fin pref.length => fullD ⟨B0.length + s.val, by have := s.isLt; omega⟩) =
          (fun _ => false) := funext hpref_zero
      rw [htail, linComb_zero_coeffs, xorVec_zero]
    rw [hB_eq_B0, hlinComb_ordR]
    have hvec_eq : (fun q : Fin r => listXor (List.finRange ordR.length)
        (fun idx => if fullD ⟨idx.val, by have := idx.isLt; omega⟩ && (q == ordR[idx]) then true else false)) =
        set2 y i j (a ^^ a0) (b ^^ b0) := by
      funext q
      have hval_at : ∀ (c : Fin B0.length → Bool) (idxR : Fin ordR.length),
          listXor (List.finRange ordR.length)
            (fun t => if c ⟨t.val, by simp only [B0, List.length_map]; exact t.isLt⟩ && (ordR[idxR] == ordR[t]) then true else false) =
          c ⟨idxR.val, by simp only [B0, List.length_map]; exact idxR.isLt⟩ := by
        intro c idxR
        have huniq : ∀ t : Fin ordR.length, (ordR[idxR] == ordR[t]) = (t == idxR) := by
          intro t
          by_cases ht : t = idxR
          · subst ht; simp
          · have hne : ordR[idxR] ≠ ordR[t] := fun h =>
              ht (Fin.ext (nodup_getElem_inj ordR hordR_nd idxR.val t.val idxR.isLt t.isLt h).symm)
            rw [beq_false_of_ne hne, beq_false_of_ne ht]
        have hfn : (fun t : Fin ordR.length =>
            if c ⟨t.val, by simp only [B0, List.length_map]; exact t.isLt⟩ && (ordR[idxR] == ordR[t]) then true else false) =
            (fun t : Fin ordR.length => if t == idxR then c ⟨idxR.val, by simp only [B0, List.length_map]; exact idxR.isLt⟩ else false) := by
          funext t; rw [huniq t]
          by_cases ht : t = idxR
          · subst ht; simp
          · simp [beq_false_of_ne ht]
        rw [hfn]
        have hsing := xorMask_single idxR (fun _ => c ⟨idxR.val, by simp only [B0, List.length_map]; exact idxR.isLt⟩)
        unfold xorMask at hsing; simpa using hsing
      -- Find unique index `idxQ : Fin ordR.length` with `ordR[idxQ] = q`
      rcases List.getElem_of_mem (hordR_mem q) with ⟨idxVal, hidxLt, hq_eq⟩
      let idxQ : Fin ordR.length := ⟨idxVal, hidxLt⟩
      have hord_q : ordR[idxQ] = q := hq_eq
      rw [← hord_q]
      have h1 := hval_at (fun s => fullD ⟨s.val, by have := s.isLt; omega⟩) idxQ
      have h2 := hval_at baseC idxQ
      by_cases h0 : idxVal = 0
      · have hqi : ordR[idxQ] = i := by simp [idxQ, h0, ordR]
        rw [h1, hqi, set2_i y hij]
        dsimp only [fullD, xorVec, joinSplit, idxQ, a0]
        simp only [h0, ↓reduceDIte]
      · by_cases h1v : idxVal = 1
        · have hqj : ordR[idxQ] = j := by simp [idxQ, h1v, ordR]
          rw [h1, hqj, set2_j]
          dsimp only [fullD, xorVec, joinSplit, idxQ, b0]
          simp only [h1v, show (1 : Nat) ≠ 0 by omega, ↓reduceDIte]
        · have hqi : ordR[idxQ] ≠ i := by
            intro h
            exact h0 (nodup_getElem_inj ordR hordR_nd idxVal 0 hidxLt (by omega) h)
          have hqj : ordR[idxQ] ≠ j := by
            intro h
            exact h1v (nodup_getElem_inj ordR hordR_nd idxVal 1 hidxLt (by omega) h)
          rw [h1, set2_other y hqi hqj]
          change fullD ⟨idxVal, by omega⟩ =
            listXor (List.finRange ordR.length)
              (fun idx => if baseC ⟨idx.val, by simp only [B0, List.length_map]; exact idx.isLt⟩ && (ordR[idxQ] == ordR[idx]) then true else false)
          rw [h2]
          dsimp only [fullD, baseC, xorVec, joinSplit, idxQ]
          simp only [h0, h1v, ↓reduceIte, ↓reduceDIte]
    rw [hvec_eq]
    dsimp only [Lφ]
    rw [xorVec_comm x0, xorVec_cancel_right]
  -- Build the degree-`(n - r)` indicator polynomial `ind` fixing `z s = z0 s` for all `cutIdx ≤ s.val`!
  let cutCoords : List (Fin m) := (List.finRange m).filter (fun s => decide (cutIdx ≤ s.val))
  let indPairs : List (Nat × Poly m) := cutCoords.map (fun s => (1, polyCoordEq s (z0 s)))
  let ind : Poly m := polyProd (indPairs.map Prod.snd)
  have hcut_len : cutCoords.length = n - r := by
    have hgen : ∀ (M c : Nat), c ≤ M →
        ((List.finRange M).filter (fun s : Fin M => decide (c ≤ s.val))).length = M - c := by
      intro M c hc
      have haux : ∀ (k : Nat), k ≤ M →
          (((List.finRange M).take k).filter (fun s : Fin M => decide (c ≤ s.val))).length =
          if c ≤ k then k - c else 0 := by
        intro k hk; induction k with
        | zero => simp
        | succ k' ih =>
          have ht := List.take_succ_eq_append_getElem (l := List.finRange M) (i := k') (by rw [List.length_finRange]; omega)
          rw [ht, List.filter_append, List.length_append, ih (by omega)]
          simp only [List.getElem_finRange, List.filter_cons, List.filter_nil]
          by_cases hck : c ≤ k'
          · simp [hck]
            have : c ≤ k' + 1 := by omega
            simp [this]; omega
          · simp [hck]
            by_cases hck1 : c ≤ k' + 1 <;> simp [hck1] <;> omega
      have hfull := haux M (Nat.le_refl M)
      rw [List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl M)] at hfull
      simpa [hc] using hfull
    have hcm : cutIdx ≤ m := by dsimp only [cutIdx, m]; omega
    rw [hgen m cutIdx hcm]
    dsimp only [cutIdx, m]; omega
  have hind_deg : degLe t ind := by
    have h1 := degLe_polyProd_pairs indPairs (fun e he => by
      rcases List.mem_map.mp he with ⟨s, _, rfl⟩
      exact degLe_polyCoordEq s (z0 s))
    have hsum : indPairs.foldl (fun acc e => acc + e.1) 0 = cutCoords.length := by
      have hgen : ∀ l : List (Fin m),
          (l.map (fun s => (1, polyCoordEq s (z0 s)))).foldl (fun acc e => acc + e.1) 0 = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
          rw [Circuit.foldl_add_shift (tl.map (fun s => (1, polyCoordEq s (z0 s)))) (fun e => e.1) 1, ih]; omega
      exact hgen cutCoords
    rw [hsum, hcut_len] at h1
    exact degLe_mono (by omega) h1
  have hind_iff : ∀ z : Fin m → Bool,
      evalRMPoly ind z = true ↔ ∀ s : Fin m, cutIdx ≤ s.val → z s = z0 s := by
    intro z
    dsimp only [ind, indPairs]
    rw [evalRMPoly_polyProd, List.all_eq_true]
    constructor
    · intro h s hs
      have hmem : polyCoordEq s (z0 s) ∈ (cutCoords.map (fun q => (1, polyCoordEq q (z0 q)))).map Prod.snd :=
        List.mem_map.mpr ⟨(1, polyCoordEq s (z0 s)),
          List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨List.mem_finRange s, decide_eq_true hs⟩, rfl⟩, rfl⟩
      have hv := h (polyCoordEq s (z0 s)) hmem
      rw [evalRMPoly_polyCoordEq] at hv
      exact eq_of_beq hv
    · intro h p hp
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
      have hcut := of_decide_eq_true (List.mem_filter.mp hs).2
      dsimp only
      rw [evalRMPoly_polyCoordEq, h s hcut]; exact beq_self_eq_true _
  have hind_z0 : evalRMPoly ind z0 = true := (hind_iff z0).mpr (fun _ _ => rfl)
  -- Extract BOTH an odd-weight square AND a parity square inside `φ` via `hRankOdd` and `hRankPar`!
  constructor
  · cases hf : (allAssignments m).find? (fun z => fiberOdd f B_emb z && evalRMPoly ind z) with
    | none =>
      exfalso
      have hvan : ∀ z, fiberOdd f B_emb z = true → evalRMPoly ind z = false := fun z hfz => by
        have h := List.find?_eq_none.mp hf z (mem_allAssignments m z)
        rw [hfz, Bool.true_and] at h
        cases hv : evalRMPoly ind z
        · rfl
        · exact absurd hv h
      have h0 := (fullRMRank_iff_poly (fiberOdd f B_emb)).mp hRankOdd ind hind_deg hvan z0
      rw [hind_z0] at h0; cases h0
    | some z1 =>
      have hz1 := List.find?_some hf
      simp only [Bool.and_eq_true] at hz1
      rcases List.any_eq_true.mp hz1.1 with ⟨w1, _, hodd1⟩
      rcases hlift_square w1 z1 ((hind_iff z1).mp hz1.2) with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [hy false false, hy false true, hy true false, hy true true] at hodd1
      have hkl := isOddWeight_klein4_rm a0 b0
        (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
        (f (φ.eval (set2 y i j true false)))  (f (φ.eval (set2 y i j true true)))
      rw [← hkl]
      cases ha0 : a0 <;> cases hb0 : b0 <;>
        simp only [ha0, hb0, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] at hodd1 ⊢ <;>
        exact hodd1
  · cases hf : (allAssignments m).find? (fun z => fiberPar f B_emb z && evalRMPoly ind z) with
    | none =>
      exfalso
      have hvan : ∀ z, fiberPar f B_emb z = true → evalRMPoly ind z = false := fun z hfz => by
        have h := List.find?_eq_none.mp hf z (mem_allAssignments m z)
        rw [hfz, Bool.true_and] at h
        cases hv : evalRMPoly ind z
        · rfl
        · exact absurd hv h
      have h0 := (fullRMRank_iff_poly (fiberPar f B_emb)).mp hRankPar ind hind_deg hvan z0
      rw [hind_z0] at h0; cases h0
    | some z2 =>
      have hz2 := List.find?_some hf
      simp only [Bool.and_eq_true] at hz2
      rcases List.any_eq_true.mp hz2.1 with ⟨w2, _, hpar2⟩
      rcases hlift_square w2 z2 ((hind_iff z2).mp hz2.2) with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [hy false false, hy false true, hy true false, hy true true] at hpar2
      have hkl := isParity_klein4_rm a0 b0
        (f (φ.eval (set2 y i j false false))) (f (φ.eval (set2 y i j false true)))
        (f (φ.eval (set2 y i j true false)))  (f (φ.eval (set2 y i j true true)))
      rw [← hkl]
      cases ha0 : a0 <;> cases hb0 : b0 <;>
        simp only [ha0, hb0, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] at hpar2 ⊢ <;>
        exact hpar2

/-- **End-to-End Circuit Lower Bound from v21 Theorem I-v15 (`groupedRMRank_implies_sizeGe`):**
    Composing `groupedRMRank_implies_Rt` with Lean-verified `theorem_I_v8A`:
    whenever `t + k + 2 ≤ n`, `GroupedRMRankCert k t f` certifies **`C_{B_2}(f) ≥ 2n + t - 2`**! -/
theorem groupedRMRank_implies_sizeGe {n k t : Nat} (htk : t + k + 2 ≤ n)
    {f : (Fin n → Bool) → Bool} (hcert : GroupedRMRankCert k t f) :
    Circuit.SizeGe f (2 * n + t - 2) :=
  theorem_I_v8A t n (by omega) f (groupedRMRank_implies_Rt htk hcert)

/-! ### Part 4: Pure-Algebraic v18 Theorem I-v12B Griesmer Blocking Bound (`R_t → 2 ≤ t → 8 ≤ n - t`) -/

private def sumNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

private theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  unfold sumNat; simp only [List.foldl_cons, Nat.zero_add]
  exact Circuit.foldl_add_shift xs f (f x)

private theorem sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a tl ih =>
    rw [sumNat_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [sumNat_cons, ih]; omega

private theorem sumNat_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    sumNat la (fun a => sumNat lb (fun b => f a b)) =
    sumNat lb (fun b => sumNat la (fun a => f a b)) := by
  induction la with
  | nil =>
    have hz : sumNat lb (fun _ => 0) = 0 := by rw [sumNat_const]; omega
    exact hz.symm
  | cons a tl ih =>
    rw [sumNat_cons, ih]
    have hfn : (fun b => sumNat (a :: tl) (fun x => f x b)) =
        (fun b => f a b + sumNat tl (fun x => f x b)) := funext (fun b => sumNat_cons a tl _)
    rw [hfn, sumNat_add]

private theorem sumNat_filter_eq {α : Type} (l : List α) (p : α → Bool) :
    sumNat l (fun x => if p x then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [sumNat_cons, ih, List.filter_cons]
    cases p a <;> simp <;> omega

private theorem exists_le_avg_nat {α : Type} (l : List α) (hne : l ≠ []) (f : α → Nat) :
    ∃ x ∈ l, l.length * f x ≤ sumNat l f := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      simp [sumNat]
    | cons b bs =>
      rcases ih (List.cons_ne_nil b bs) with ⟨y, hy_mem, hy_le⟩
      by_cases hfa : f a ≤ f y
      · refine ⟨a, List.mem_cons_self, ?_⟩
        rw [sumNat_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 : (b :: bs).length * f a ≤ (b :: bs).length * f y := Nat.mul_le_mul_left _ hfa
        omega
      · refine ⟨y, List.mem_cons_of_mem a hy_mem, ?_⟩
        rw [sumNat_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

private theorem filter_length_xor_shift {n : Nat} (p : (Fin n → Bool) → Bool) (w : Fin n → Bool) :
    ((allAssignments n).filter (fun x => p (xorVec x w))).length = ((allAssignments n).filter p).length := by
  let shifted := (allAssignments n).map (fun x => xorVec x w)
  have hsh_nd : shifted.Nodup := nodup_map_inj (fun x => xorVec x w) (allAssignments n)
    (nodup_allAssignments n) (fun x y h => by
      have := congrArg (fun z => xorVec z w) h
      simpa [xorVec_cancel_right] using this)
  have hsh_eq : ∀ z, z ∈ allAssignments n ↔ z ∈ shifted := fun z =>
    ⟨fun _ => List.mem_map.mpr ⟨xorVec z w, mem_allAssignments n _, xorVec_cancel_right z w⟩,
     fun _ => mem_allAssignments n z⟩
  have h1 := filter_length_eq_of_nodup_equiv p (allAssignments n) shifted (nodup_allAssignments n) hsh_nd hsh_eq
  have hmap : (shifted.filter p).length = ((allAssignments n).filter (fun x => p (xorVec x w))).length := by
    have hgen : ∀ l : List (Fin n → Bool),
        ((l.map (fun x => xorVec x w)).filter p).length = (l.filter (fun x => p (xorVec x w))).length := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih => simp only [List.map_cons, List.filter_cons]; cases p (xorVec a w) <;> simp [ih]
    exact hgen (allAssignments n)
  omega

/-- **v18 Theorem I-v12B Part 1 (`sparse_checkerboard_orientation`):**
    Every `n`-input Boolean function (`n ≥ 2`) admits linearly independent directions `(u, v)`
    whose parity-square density is strictly below `1/8` (`8 * count < 2 ^ n`). -/
theorem sparse_checkerboard_orientation {n : Nat} (hn : 2 ≤ n) (f : (Fin n → Bool) → Bool) :
    ∃ u v : Fin n → Bool,
      u ≠ zeroVec n ∧ v ≠ zeroVec n ∧ u ≠ v ∧
      8 * ((allAssignments n).filter (fun x =>
        isParity (f x) (f (xorVec x v)) (f (xorVec x u)) (f (xorVec (xorVec x u) v)))).length < 2 ^ n := by
  let M := 2 ^ (n - 1)
  have h2M : 2 * M = 2 ^ n := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv => rhs; rw [hn1, Nat.pow_succ, Nat.mul_comm]
  have hM_ge2 : 2 ≤ M := by
    have : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [M] using this
  let k := ((allAssignments n).filter f).length
  have hk_le : k ≤ 2 * M := by
    have := List.length_filter_le f (allAssignments n)
    rw [allAssignments_length] at this; omega
  -- Trivial cases `k = 0` or `k = 2 * M` (`f` constant): every direction pair has `count = 0`!
  by_cases hconst : k = 0 ∨ k = 2 * M
  · let u0 := unitVec (⟨0, by omega⟩ : Fin n)
    let v0 := unitVec (⟨1, by omega⟩ : Fin n)
    have hu0 : u0 ≠ zeroVec n := fun h => by
      have := congrFun h ⟨0, by omega⟩; simp [u0, unitVec, zeroVec] at this
    have hv0 : v0 ≠ zeroVec n := fun h => by
      have := congrFun h ⟨1, by omega⟩; simp [v0, unitVec, zeroVec] at this
    have huv0 : u0 ≠ v0 := fun h => by
      have := congrFun h ⟨0, by omega⟩; simp [u0, v0, unitVec] at this
    refine ⟨u0, v0, hu0, hv0, huv0, ?_⟩
    have hf_const : ∃ cb : Bool, ∀ x, f x = cb := by
      rcases hconst with h0 | hfull
      · refine ⟨false, fun x => ?_⟩
        cases hfx : f x
        · rfl
        · exfalso
          have hmem : x ∈ (allAssignments n).filter f := List.mem_filter.mpr ⟨mem_allAssignments n x, hfx⟩
          have hnil := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hmem; simp at hmem
      · refine ⟨true, fun x => ?_⟩
        cases hfx : f x
        · exfalso
          have hsplit : (allAssignments n).length =
              ((allAssignments n).filter f).length + ((allAssignments n).filter (fun z => !(f z))).length := by
            have hgen : ∀ l : List (Fin n → Bool),
                l.length = (l.filter f).length + (l.filter (fun z => !(f z))).length := by
              intro l; induction l with | nil => rfl | cons a tl ih =>
                simp only [List.length_cons, List.filter_cons]; cases f a <;> simp <;> omega
            exact hgen (allAssignments n)
          rw [allAssignments_length] at hsplit
          have h0 : ((allAssignments n).filter (fun z => !(f z))).length = 0 := by omega
          have hmem : x ∈ (allAssignments n).filter (fun z => !(f z)) :=
            List.mem_filter.mpr ⟨mem_allAssignments n x, by simp [hfx]⟩
          rw [List.eq_nil_of_length_eq_zero h0] at hmem; simp at hmem
        · rfl
    rcases hf_const with ⟨cb, hcb⟩
    have hzero : ((allAssignments n).filter (fun x =>
        isParity (f x) (f (xorVec x v0)) (f (xorVec x u0)) (f (xorVec (xorVec x u0) v0)))).length = 0 := by
      have hfn : (fun x => isParity (f x) (f (xorVec x v0)) (f (xorVec x u0)) (f (xorVec (xorVec x u0) v0))) =
          (fun _ => false) := funext (fun x => by rw [hcb, hcb, hcb, hcb]; cases cb <;> rfl)
      rw [hfn]
      have hgen : ∀ l : List (Fin n → Bool), l.filter (fun _ => false) = [] := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
      rw [hgen]; rfl
    rw [hzero]; omega
  -- Main case: `1 ≤ k ≤ 2 * M - 1`
  have hk1 : 1 ≤ k := by omega
  have hk_lt : k < 2 * M := by omega
  let nz := (allAssignments n).filter (fun w => decide (w ≠ zeroVec n))
  have hnz_len : nz.length = 2 * M - 1 := by
    have hsplit : (allAssignments n).length =
        ((allAssignments n).filter (fun w => decide (w = zeroVec n))).length + nz.length := by
      have hgen : ∀ l : List (Fin n → Bool),
          l.length = (l.filter (fun w => decide (w = zeroVec n))).length +
                     (l.filter (fun w => decide (w ≠ zeroVec n))).length := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.length_cons, List.filter_cons]
          by_cases ha : a = zeroVec n
          · have hne : ¬ (a ≠ zeroVec n) := fun h => h ha
            simp only [decide_eq_true ha, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have hne : a ≠ zeroVec n := ha
            simp only [decide_eq_false ha, decide_eq_true hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      exact hgen (allAssignments n)
    have h1 : ((allAssignments n).filter (fun w => decide (w = zeroVec n))).length = 1 := by
      have hgen : ∀ l : List (Fin n → Bool), l.Nodup →
          (l.filter (fun w => decide (w = zeroVec n))).length = if zeroVec n ∈ l then 1 else 0 := by
        intro l hnd; induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.mem_cons]
          by_cases ha : a = zeroVec n
          · subst ha; simp [hnd.1, ih hnd.2]
          · have hne : zeroVec n ≠ a := fun h => ha h.symm
            simp [ha, hne, ih hnd.2]
      rw [hgen (allAssignments n) (nodup_allAssignments n)]
      simp [mem_allAssignments]
    rw [allAssignments_length] at hsplit; omega
  -- Define `B_w = #{x : f x = true ∧ f (x ⊕ w) = true}` and `A_w = #{x : f x = false ∧ f (x ⊕ w) = false}`
  let Bw : (Fin n → Bool) → Nat := fun w =>
    ((allAssignments n).filter (fun x => f x && f (xorVec x w))).length
  let Aw : (Fin n → Bool) → Nat := fun w =>
    ((allAssignments n).filter (fun x => !(f x) && !(f (xorVec x w)))).length
  -- Double-counting: `∑_{w ≠ 0} B_w = k * (k - 1)`!
  have hsum_Bw : sumNat nz Bw = k * (k - 1) := by
    have h1 : sumNat nz Bw =
        sumNat nz (fun w => sumNat (allAssignments n) (fun x => if f x && f (xorVec x w) then 1 else 0)) := by
      congr 1; funext w; exact (sumNat_filter_eq (allAssignments n) _).symm
    rw [h1, sumNat_swap]
    have hinner : ∀ x : Fin n → Bool,
        sumNat nz (fun w => if f x && f (xorVec x w) then 1 else 0) =
        if f x then k - 1 else 0 := by
      intro x
      cases hfx : f x
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [sumNat_const]; omega
      · simp only [Bool.true_and, ↓reduceIte]
        rw [sumNat_filter_eq]
        -- `#{w ≠ 0 : f (x ⊕ w) = true} = #{y ≠ x : f y = true} = k - 1`!
        let sh := nz.map (fun w => xorVec x w)
        have hsh_nd : sh.Nodup := nodup_map_inj (fun w => xorVec x w) nz
          (nodup_filter_any _ _ (nodup_allAssignments n)) (fun w1 w2 h => by
            have := congrArg (fun z => xorVec z x) h
            simpa [xorVec_comm x, xorVec_cancel_right] using this)
        have hnx_nd : ((allAssignments n).filter (fun y => decide (y ≠ x))).Nodup :=
          nodup_filter_any _ _ (nodup_allAssignments n)
        have heq_mem : ∀ y, y ∈ sh ↔ y ∈ (allAssignments n).filter (fun y => decide (y ≠ x)) := by
          intro y
          simp only [sh, List.mem_map, nz, List.mem_filter, mem_allAssignments, true_and, decide_eq_true_eq]
          constructor
          · rintro ⟨w, hwnz, rfl⟩
            intro heq
            have : w = zeroVec n := by
              have := congrArg (fun z => xorVec z x) heq
              simpa [xorVec_comm x, xorVec_cancel_right, xorVec_self] using this
            exact hwnz this
          · intro hyx
            refine ⟨xorVec x y, fun h0 => hyx ((xorVec_eq_zero_iff x y).mp h0).symm, ?_⟩
            rw [← xorVec_assoc, xorVec_self, zero_xorVec]
        have hfilt_sh : (nz.filter (fun w => f (xorVec x w))).length = (sh.filter f).length := by
          have hgen : ∀ l : List (Fin n → Bool),
              (l.filter (fun w => f (xorVec x w))).length = ((l.map (fun w => xorVec x w)).filter f).length := by
            intro l; induction l with
            | nil => rfl
            | cons a tl ih => simp only [List.map_cons, List.filter_cons]; cases f (xorVec x a) <;> simp [ih]
          exact hgen nz
        rw [hfilt_sh, filter_length_eq_of_nodup_equiv f sh _ hsh_nd hnx_nd heq_mem]
        have hdrop_x : (((allAssignments n).filter (fun y => decide (y ≠ x))).filter f).length + 1 = k := by
          have hgen : ∀ l : List (Fin n → Bool), l.Nodup → x ∈ l →
              ((l.filter (fun y => decide (y ≠ x))).filter f).length + 1 = (l.filter f).length := by
            intro l hnd hxmem; induction l with
            | nil => simp at hxmem
            | cons a tl ih =>
              rw [List.nodup_cons] at hnd
              rcases List.mem_cons.mp hxmem with rfl | htl
              · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                  Bool.false_eq_true, ↓reduceIte, hfx, List.length_cons]
                have hsame : tl.filter (fun y => decide (y ≠ x)) = tl :=
                  List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun h => hnd.1 (h ▸ hy)))
                rw [hsame]
              · have hne : a ≠ x := fun h => hnd.1 (h ▸ htl)
                simp only [List.filter_cons, decide_eq_true hne, ↓reduceIte]
                have hrec := ih hnd.2 htl
                cases f a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
          exact hgen (allAssignments n) (nodup_allAssignments n) (mem_allAssignments n x)
        omega
    rw [show (fun x => sumNat nz (fun w => if f x && f (xorVec x w) then 1 else 0)) =
          (fun x => if f x then k - 1 else 0) from funext hinner]
    have hmul : ∀ l : List (Fin n → Bool),
        sumNat l (fun x => if f x then k - 1 else 0) = (l.filter f).length * (k - 1) := by
      intro l; induction l with
      | nil => simp [sumNat]
      | cons a tl ih =>
        rw [sumNat_cons, ih, List.filter_cons]
        cases f a <;> simp [Nat.add_mul] <;> omega
    exact hmul (allAssignments n)
  -- Pick `w0 ∈ nz` with `(2 * M - 1) * Bw w0 ≤ k * (k - 1)`!
  have hnz_ne : nz ≠ [] := fun h => by rw [h] at hnz_len; simp at hnz_len; omega
  rcases exists_le_avg_nat nz hnz_ne Bw with ⟨w0, hw0_mem, hw0_le⟩
  have hw0_nz : w0 ≠ zeroVec n := of_decide_eq_true (List.mem_filter.mp hw0_mem).2
  rw [hnz_len, hsum_Bw] at hw0_le
  -- Exact identity `Aw w0 + 2 * k = 2 * M + Bw w0`!
  have hAw_id : Aw w0 + 2 * k = 2 * M + Bw w0 := by
    have hpart : ∀ l : List (Fin n → Bool),
        (l.filter (fun x => !(f x) && !(f (xorVec x w0)))).length +
        (l.filter f).length + (l.filter (fun x => f (xorVec x w0))).length =
        l.length + (l.filter (fun x => f x && f (xorVec x w0))).length := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.filter_cons, List.length_cons]
        cases f a <;> cases f (xorVec a w0) <;> simp <;> omega
    have h := hpart (allAssignments n)
    rw [allAssignments_length, filter_length_xor_shift f w0] at h
    dsimp only [Aw, Bw, k]; omega
  -- Hence `(2 * M - 1) * Aw w0 ≤ (2 * M - k) * (2 * M - k - 1)`!
  have hAw_le : (2 * M - 1) * Aw w0 ≤ (2 * M - k) * (2 * M - k - 1) := by
    have h1 : (2 * M - 1) * (Aw w0 + 2 * k) = (2 * M - 1) * (2 * M + Bw w0) :=
      congrArg ((2 * M - 1) * ·) hAw_id
    rw [Nat.mul_add, Nat.mul_add] at h1
    have halg : (2 * M - 1) * (2 * M) + k * (k - 1) =
        (2 * M - k) * (2 * M - k - 1) + (2 * M - 1) * (2 * k) := by
      -- Pure `Nat` substitution: `a = 2M - k - 1`, `b = k - 1` removes all subtractions!
      let a := 2 * M - k - 1
      let b := k - 1
      have h2m : 2 * M = a + b + 2 := by omega
      have h2m1 : 2 * M - 1 = a + b + 1 := by omega
      have h2mk : 2 * M - k = a + 1 := by omega
      have hk_eq : k = b + 1 := by omega
      have ha_eq : 2 * M - k - 1 = a := rfl
      have hb_eq : k - 1 = b := rfl
      rw [ha_eq, h2mk, hb_eq, h2m1, h2m, hk_eq]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm b a]
      have h2b : (a + b + 1) * (2 * b) = 2 * (a * b) + 2 * (b * b) + 2 * b := by
        simp only [Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_left_comm a 2 b, Nat.mul_left_comm b 2 b]
      have h2a : (a + b + 1) * 2 = 2 * a + 2 * b + 2 := by omega
      have hba : a * (2 * b) = 2 * (a * b) := Nat.mul_left_comm a 2 b
      have hbb : b * (2 * b) = 2 * (b * b) := Nat.mul_left_comm b 2 b
      omega
    omega
  -- Sum parity counts along `(u, u ⊕ w0)` over all `u ∉ {0, w0}` (count `2 * M - 2`!):
  let uList := (allAssignments n).filter (fun u => decide (u ≠ zeroVec n ∧ u ≠ w0))
  have huList_len : uList.length = 2 * M - 2 := by
    have hsplit : nz.length =
        (nz.filter (fun u => decide (u = w0))).length +
        (nz.filter (fun u => decide (u ≠ w0))).length := by
      have hgen : ∀ l : List (Fin n → Bool),
          l.length = (l.filter (fun u => decide (u = w0))).length +
                     (l.filter (fun u => decide (u ≠ w0))).length := by
        intro l; induction l with | nil => rfl | cons a tl ih =>
          simp only [List.length_cons, List.filter_cons]
          by_cases ha : a = w0
          · have hne : ¬ (a ≠ w0) := fun h => h ha
            simp only [decide_eq_true ha, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have hne : a ≠ w0 := ha
            simp only [decide_eq_false ha, decide_eq_true hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      exact hgen nz
    have h1 : (nz.filter (fun u => decide (u = w0))).length = 1 := by
      have hgen : ∀ l : List (Fin n → Bool), l.Nodup →
          (l.filter (fun u => decide (u = w0))).length = if w0 ∈ l then 1 else 0 := by
        intro l hnd; induction l with | nil => simp | cons a tl ih =>
          rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.mem_cons]
          by_cases ha : a = w0
          · subst ha; simp [hnd.1, ih hnd.2]
          · have hne : w0 ≠ a := fun h => ha h.symm
            simp [ha, hne, ih hnd.2]
      rw [hgen nz (nodup_filter_any _ _ (nodup_allAssignments n))]
      simp [hw0_mem]
    have hsame : nz.filter (fun u => decide (u ≠ w0)) = uList := by
      dsimp only [nz, uList]; rw [List.filter_filter]
      congr 1; funext u
      by_cases h1 : u = zeroVec n <;> by_cases h2 : u = w0 <;> simp [h1, h2]
    rw [hsame] at hsplit; omega
  let countU : (Fin n → Bool) → Nat := fun u =>
    ((allAssignments n).filter (fun x =>
      isParity (f x) (f (xorVec x (xorVec u w0))) (f (xorVec x u)) (f (xorVec (xorVec x u) (xorVec u w0))))).length
  have hsum_u : sumNat uList countU = 2 * (Aw w0 * Bw w0) := by
    have hsimp : ∀ u x,
        isParity (f x) (f (xorVec x (xorVec u w0))) (f (xorVec x u)) (f (xorVec (xorVec x u) (xorVec u w0))) =
        ((!(f x) && !(f (xorVec x w0)) && f (xorVec x u) && f (xorVec (xorVec x u) w0)) ||
         (f x && f (xorVec x w0) && !(f (xorVec x u)) && !(f (xorVec (xorVec x u) w0)))) := by
      intro u x
      have h1 : xorVec (xorVec x u) (xorVec u w0) = xorVec x w0 := by
        rw [← xorVec_assoc, xorVec_cancel_right]
      have h2 : xorVec x (xorVec u w0) = xorVec (xorVec x u) w0 := (xorVec_assoc x u w0).symm
      rw [h1, h2]
      cases f x <;> cases f (xorVec x w0) <;> cases f (xorVec x u) <;> cases f (xorVec (xorVec x u) w0) <;> rfl
    have h1 : sumNat uList countU =
        sumNat uList (fun u => sumNat (allAssignments n) (fun x =>
          if (!(f x) && !(f (xorVec x w0)) && f (xorVec x u) && f (xorVec (xorVec x u) w0)) ||
             (f x && f (xorVec x w0) && !(f (xorVec x u)) && !(f (xorVec (xorVec x u) w0))) then 1 else 0)) := by
      congr 1; funext u; dsimp only [countU]
      rw [← sumNat_filter_eq]; congr 1; funext x; rw [hsimp u x]
    rw [h1, sumNat_swap]
    -- For each `x`, summing over `u ∈ uList` is the SAME as summing over ALL `u ∈ allAssignments n`
    -- (because `u = 0` and `u = w0` make the predicate identically `false`!)
    have hinner : ∀ x : Fin n → Bool,
        sumNat uList (fun u =>
          if (!(f x) && !(f (xorVec x w0)) && f (xorVec x u) && f (xorVec (xorVec x u) w0)) ||
             (f x && f (xorVec x w0) && !(f (xorVec x u)) && !(f (xorVec (xorVec x u) w0))) then 1 else 0) =
        (if !(f x) && !(f (xorVec x w0)) then Bw w0 else 0) +
        (if f x && f (xorVec x w0) then Aw w0 else 0) := by
      intro x
      let pred : (Fin n → Bool) → Bool := fun u =>
        (!(f x) && !(f (xorVec x w0)) && f (xorVec x u) && f (xorVec (xorVec x u) w0)) ||
        (f x && f (xorVec x w0) && !(f (xorVec x u)) && !(f (xorVec (xorVec x u) w0)))
      have hp0 : pred (zeroVec n) = false := by
        dsimp only [pred]; rw [xorVec_zero]
        cases f x <;> cases f (xorVec x w0) <;> rfl
      have hpw : pred w0 = false := by
        dsimp only [pred]; rw [xorVec_cancel_right]
        cases f x <;> cases f (xorVec x w0) <;> rfl
      rw [sumNat_filter_eq]
      have hall_eq : (uList.filter pred).length = ((allAssignments n).filter pred).length := by
        dsimp only [uList]; rw [List.filter_filter]
        congr 1; congr 1; funext u
        by_cases hu0 : u = zeroVec n
        · subst hu0; simp [hp0]
        · by_cases huw : u = w0
          · subst huw; simp [hpw]
          · simp [hu0, huw]
      rw [hall_eq]
      cases hfx : f x <;> cases hfxw : f (xorVec x w0)
      · -- `00` case: `pred u = f (x ⊕ u) && f ((x ⊕ u) ⊕ w0)`, count = `Bw w0`!
        simp only [Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hfn : pred = fun u => f (xorVec u x) && f (xorVec (xorVec u x) w0) := by
          funext u; dsimp only [pred]; rw [hfx, hfxw, xorVec_comm x u]; simp
        rw [hfn, filter_length_xor_shift (fun y => f y && f (xorVec y w0)) x]
      · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hfn : pred = fun _ => false := by funext u; dsimp only [pred]; rw [hfx, hfxw]; rfl
        rw [hfn]
        have hgen : ∀ l : List (Fin n → Bool), l.filter (fun _ => false) = [] := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
        rw [hgen]; rfl
      · simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hfn : pred = fun _ => false := by funext u; dsimp only [pred]; rw [hfx, hfxw]; rfl
        rw [hfn]
        have hgen : ∀ l : List (Fin n → Bool), l.filter (fun _ => false) = [] := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
        rw [hgen]; rfl
      · -- `11` case: `pred u = !(f (x ⊕ u)) && !(f ((x ⊕ u) ⊕ w0))`, count = `Aw w0`!
        simp only [Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hfn : pred = fun u => !(f (xorVec u x)) && !(f (xorVec (xorVec u x) w0)) := by
          funext u; dsimp only [pred]; rw [hfx, hfxw, xorVec_comm x u]; simp
        rw [hfn, filter_length_xor_shift (fun y => !(f y) && !(f (xorVec y w0))) x]
    rw [show (fun x => sumNat uList (fun u =>
          if (!(f x) && !(f (xorVec x w0)) && f (xorVec x u) && f (xorVec (xorVec x u) w0)) ||
             (f x && f (xorVec x w0) && !(f (xorVec x u)) && !(f (xorVec (xorVec x u) w0))) then 1 else 0)) =
          (fun x => (if !(f x) && !(f (xorVec x w0)) then Bw w0 else 0) +
                    (if f x && f (xorVec x w0) then Aw w0 else 0)) from funext hinner]
    rw [sumNat_add]
    have hmul : ∀ (p : (Fin n → Bool) → Bool) (c : Nat),
        sumNat (allAssignments n) (fun x => if p x then c else 0) = ((allAssignments n).filter p).length * c := by
      intro p c
      have hgen : ∀ l : List (Fin n → Bool), sumNat l (fun x => if p x then c else 0) = (l.filter p).length * c := by
        intro l; induction l with
        | nil => simp [sumNat]
        | cons a tl ih => rw [sumNat_cons, ih, List.filter_cons]; cases p a <;> simp [Nat.add_mul] <;> omega
      exact hgen (allAssignments n)
    rw [hmul, hmul]
    change Aw w0 * Bw w0 + Bw w0 * Aw w0 = 2 * (Aw w0 * Bw w0)
    rw [Nat.mul_comm (Bw w0) (Aw w0)]; omega
  -- Pick `u0 ∈ uList` with `(2 * M - 2) * countU u0 ≤ 2 * (Aw w0 * Bw w0)`!
  have huList_ne : uList ≠ [] := fun h => by rw [h] at huList_len; simp at huList_len; omega
  rcases exists_le_avg_nat uList huList_ne countU with ⟨u0, hu0_mem, hu0_le⟩
  have ⟨hu0_nz, hu0_new⟩ := of_decide_eq_true (List.mem_filter.mp hu0_mem).2
  rw [huList_len, hsum_u] at hu0_le
  let v0 := xorVec u0 w0
  have hv0_nz : v0 ≠ zeroVec n := fun h => hu0_new ((xorVec_eq_zero_iff u0 w0).mp h)
  have huv0 : u0 ≠ v0 := fun h => hw0_nz (by
    have := congrArg (fun z => xorVec u0 z) h
    simpa [v0, xorVec_self, xorVec_comm u0, xorVec_cancel_right] using this.symm)
  refine ⟨u0, v0, hu0_nz, hv0_nz, huv0, ?_⟩
  -- Pure `Nat` inequality chain: `8 * countU u0 < 2 * M = 2 ^ n`!
  let C := countU u0
  have hC1 : (M - 1) * C ≤ Aw w0 * Bw w0 := by
    have : 2 * ((M - 1) * C) ≤ 2 * (Aw w0 * Bw w0) := by
      have heq : 2 * ((M - 1) * C) = (2 * M - 2) * C := by
        rw [← Nat.mul_assoc]; congr 1; omega
      rw [heq]; exact hu0_le
    omega
  -- `(2M - 1)^2 * (M - 1) * C ≤ (k * (2M - k)) * ((k - 1) * (2M - k - 1)) ≤ M^2 * (M - 1)^2`
  have hC2 : (2 * M - 1) * (2 * M - 1) * ((M - 1) * C) ≤
      (k * (2 * M - k)) * ((k - 1) * (2 * M - k - 1)) := by
    have hmul := Nat.mul_le_mul hAw_le hw0_le
    have hlhs : (2 * M - 1) * Aw w0 * ((2 * M - 1) * Bw w0) =
        (2 * M - 1) * (2 * M - 1) * (Aw w0 * Bw w0) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (Aw w0), ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hrhs : (2 * M - k) * (2 * M - k - 1) * (k * (k - 1)) =
        (k * (2 * M - k)) * ((k - 1) * (2 * M - k - 1)) := by
      have h4mul : ∀ a b c d : Nat, a * b * (c * d) = (c * a) * (d * b) := fun a b c d => by
        rw [Nat.mul_assoc a b (c * d), Nat.mul_left_comm b c d, ← Nat.mul_assoc a c (b * d),
            Nat.mul_comm a c, Nat.mul_comm b d]
      exact h4mul (2 * M - k) (2 * M - k - 1) k (k - 1)
    rw [hlhs, hrhs] at hmul
    exact Nat.le_trans (Nat.mul_le_mul_left _ hC1) hmul
  -- AM-GM in pure `Nat`: `a * (2 * B - a) ≤ B * B` for all `a ≤ 2 * B`!
  have hamgm : ∀ a B : Nat, a ≤ 2 * B → a * (2 * B - a) ≤ B * B := by
    intro a B ha
    by_cases hle : a ≤ B
    · let d := B - a
      have hB : B = a + d := by omega
      have h2B : 2 * B - a = a + 2 * d := by omega
      rw [h2B, hB]
      have hsq : d * d + a * (a + 2 * d) = (a + d) * (a + d) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d a, Nat.mul_left_comm a 2 d]; omega
      omega
    · let d := a - B
      let c := 2 * B - a
      have hB : B = c + d := by omega
      have ha_eq : a = c + 2 * d := by omega
      have h2B : 2 * B - a = c := rfl
      rw [h2B, ha_eq, hB]
      have hsq : d * d + (c + 2 * d) * c = (c + d) * (c + d) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d c, Nat.mul_assoc]; omega
      omega
  have hq1 : k * (2 * M - k) ≤ M * M := hamgm k M hk_le
  have hq2 : (k - 1) * (2 * M - k - 1) ≤ (M - 1) * (M - 1) := by
    have heq : 2 * M - k - 1 = 2 * (M - 1) - (k - 1) := by omega
    rw [heq]; exact hamgm (k - 1) (M - 1) (by omega)
  have hC3 : (2 * M - 1) * (2 * M - 1) * ((M - 1) * C) ≤ (M * M) * ((M - 1) * (M - 1)) :=
    Nat.le_trans hC2 (Nat.mul_le_mul hq1 hq2)
  -- Cancel `(M - 1) > 0`!
  have hC4 : (2 * M - 1) * (2 * M - 1) * C ≤ M * M * (M - 1) := by
    have hpos : 0 < M - 1 := by omega
    apply Nat.le_of_mul_le_mul_right _ hpos
    have hL : (2 * M - 1) * (2 * M - 1) * C * (M - 1) = (2 * M - 1) * (2 * M - 1) * ((M - 1) * C) := by
      rw [Nat.mul_assoc, Nat.mul_comm C (M - 1)]
    have hR : M * M * (M - 1) * (M - 1) = (M * M) * ((M - 1) * (M - 1)) := Nat.mul_assoc _ _ _
    rw [hL, hR]; exact hC3
  -- Now `8 * (2M - 1)^2 * C ≤ 8 * M^2 * (M - 1) < 2 * M * (2M - 1)^2`!
  have hstrict : 8 * (M * M * (M - 1)) < 2 * M * ((2 * M - 1) * (2 * M - 1)) := by
    let a := M - 1
    have hM_eq : M = a + 1 := by omega
    have h2M1_eq : 2 * M - 1 = 2 * a + 1 := by omega
    have hMa : M - 1 = a := rfl
    have heq : 8 * ((a + 1) * (a + 1) * a) + 2 * (a + 1) = 2 * (a + 1) * ((2 * a + 1) * (2 * a + 1)) := by
      have hsq : (2 * a + 1) * (2 * a + 1) = 4 * (a * a) + 4 * a + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have : 2 * a * (2 * a) = 4 * (a * a) := by
          rw [Nat.mul_assoc 2 a (2 * a), Nat.mul_left_comm a 2 a, ← Nat.mul_assoc 2 2 (a * a)]
        omega
      have hlhs : (a + 1) * (a + 1) * a = a * (a * a) + 2 * (a * a) + a := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]; omega
      rw [hsq, hlhs]
      have h1 : 2 * (a + 1) * (4 * (a * a) + 4 * a + 1) =
          8 * (a * (a * a)) + 16 * (a * a) + 10 * a + 2 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
        have p1 : 2 * a * (4 * (a * a)) = 8 * (a * (a * a)) := by
          rw [Nat.mul_assoc 2 a (4 * (a * a)), Nat.mul_left_comm a 4 (a * a), ← Nat.mul_assoc 2 4]
        have p2 : 2 * a * (4 * a) = 8 * (a * a) := by
          rw [Nat.mul_assoc 2 a (4 * a), Nat.mul_left_comm a 4 a, ← Nat.mul_assoc 2 4]
        have p3 : 2 * (4 * (a * a)) = 8 * (a * a) := by rw [← Nat.mul_assoc]
        have p4 : 2 * (4 * a) = 8 * a := by rw [← Nat.mul_assoc]
        omega
      rw [h1]; omega
    rw [hMa, h2M1_eq, hM_eq]; omega
  have hC5 : (2 * M - 1) * (2 * M - 1) * (8 * C) < (2 * M - 1) * (2 * M - 1) * (2 * M) := by
    have hL : (2 * M - 1) * (2 * M - 1) * (8 * C) = 8 * ((2 * M - 1) * (2 * M - 1) * C) := by
      rw [Nat.mul_comm 8 C, ← Nat.mul_assoc, Nat.mul_comm _ 8]
    have hR : (2 * M - 1) * (2 * M - 1) * (2 * M) = 2 * M * ((2 * M - 1) * (2 * M - 1)) := Nat.mul_comm _ _
    rw [hL, hR]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hC4) hstrict
  have hlt_2M : 8 * C < 2 * M := Nat.lt_of_mul_lt_mul_left hC5
  rw [← h2M]; exact hlt_2M

/-! #### Binary Griesmer Bound (`griesmerSum`, `binary_griesmer_bound`) -/

/-- Binary Griesmer bound sum $\sum_{i=0}^{k-1} \lceil d / 2^i \rceil$. -/
def griesmerSum : Nat → Nat → Nat
  | 0, _     => 0
  | k + 1, d => d + griesmerSum k ((d + 1) / 2)

/-- **Inductive Binary Griesmer Bound (`binary_griesmer_bound`):**
    If every nonzero linear functional `ℓ : Fin k → Bool` evaluates to `true` on at least `d`
    points of `P : List (Fin k → Bool)`, then `griesmerSum k d ≤ P.length`. -/
theorem binary_griesmer_bound :
    ∀ (k d : Nat) (P : List (Fin k → Bool)),
      (∀ ℓ : Fin k → Bool, ℓ ≠ zeroVec k → d ≤ (P.filter (fun x => xorMask ℓ x)).length) →
      griesmerSum k d ≤ P.length := by
  intro k
  induction k with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ k' ih =>
    intro d P hmin_d
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : ∀ n, griesmerSum n 0 = 0 := by
        intro n; induction n with | zero => rfl | succ n' ihn => simp [griesmerSum, ihn]
      rw [h0]; exact Nat.zero_le _
    · -- Pick a nonzero functional `ℓ0` minimizing `wt(ℓ) = (P.filter (xorMask ℓ)).length`!
      have hex_nz : ∃ ℓ : Fin (k' + 1) → Bool, ℓ ≠ zeroVec (k' + 1) :=
        ⟨unitVec ⟨0, Nat.zero_lt_succ k'⟩, fun h => by
          have := congrFun h ⟨0, Nat.zero_lt_succ k'⟩; simp [unitVec, zeroVec] at this⟩
      rcases exists_min_nat_rm
          (fun w => ∃ ℓ : Fin (k' + 1) → Bool, ℓ ≠ zeroVec (k' + 1) ∧ (P.filter (fun x => xorMask ℓ x)).length = w)
          (by rcases hex_nz with ⟨ℓ, hℓ⟩; exact ⟨_, ℓ, hℓ, rfl⟩) with
        ⟨w0, ⟨ℓ0, hℓ0_nz, hℓ0_wt⟩, hw0_min⟩
      have hd_le_w0 : d ≤ w0 := hℓ0_wt ▸ hmin_d ℓ0 hℓ0_nz
      have hw0_le_P : w0 ≤ P.length := hℓ0_wt ▸ List.length_filter_le _ P
      -- Find a pivot coordinate `p` with `ℓ0 p = true`
      have hp_ex : ∃ p : Fin (k' + 1), ℓ0 p = true :=
        Classical.byContradiction (fun hno => hℓ0_nz (funext (fun p => by
          cases h : ℓ0 p
          · rfl
          · exact absurd ⟨p, h⟩ hno)))
      rcases hp_ex with ⟨p, hp⟩
      -- Residual points `P_off` (where `xorMask ℓ0 x = false`), projected by dropping `p`
      let P_off := P.filter (fun x => !(xorMask ℓ0 x))
      let P' : List (Fin k' → Bool) := P_off.map (fun x i => x (skipIdx p i))
      have hP'_len : P'.length + w0 = P.length := by
        have hsplit : ∀ l : List (Fin (k' + 1) → Bool),
            (l.filter (fun x => !(xorMask ℓ0 x))).length + (l.filter (fun x => xorMask ℓ0 x)).length = l.length := by
          intro l; induction l with | nil => rfl | cons a tl ih =>
            simp only [List.filter_cons, List.length_cons]; cases xorMask ℓ0 a <;> simp <;> omega
        dsimp only [P', P_off]; rw [List.length_map, ← hℓ0_wt]; exact hsplit P
      -- Every nonzero `ℓ' : Fin k' → Bool` hits at least `(d + 1) / 2` points of `P'`!
      have hres_d : ∀ ℓ' : Fin k' → Bool, ℓ' ≠ zeroVec k' →
          (d + 1) / 2 ≤ (P'.filter (fun z => xorMask ℓ' z)).length := by
        intro ℓ' hℓ'_nz
        let ℓ1 : Fin (k' + 1) → Bool := fun r =>
          if hr : r = p then false else ℓ' (unskipIdx p r hr)
        let ℓ2 : Fin (k' + 1) → Bool := xorVec ℓ1 ℓ0
        have hℓ1_nz : ℓ1 ≠ zeroVec (k' + 1) := by
          intro h; apply hℓ'_nz; funext i
          have := congrFun h (skipIdx p i)
          simpa [ℓ1, skipIdx_ne p i, unskipIdx_skipIdx, zeroVec] using this
        have hℓ2_nz : ℓ2 ≠ zeroVec (k' + 1) := by
          intro h
          have := congrFun h p
          simp [ℓ2, ℓ1, xorVec, hp, zeroVec] at this
        have hw1 : w0 ≤ (P.filter (fun x => xorMask ℓ1 x)).length := hw0_min _ ⟨ℓ1, hℓ1_nz, rfl⟩
        have hw2 : w0 ≤ (P.filter (fun x => xorMask ℓ2 x)).length := hw0_min _ ⟨ℓ2, hℓ2_nz, rfl⟩
        have hℓ1_eval : ∀ x : Fin (k' + 1) → Bool,
            xorMask ℓ1 x = xorMask ℓ' (fun i => x (skipIdx p i)) := by
          intro x
          rw [xorMask_split p ℓ1 x]
          have hp0 : ℓ1 p = false := by simp [ℓ1]
          have hsk : (fun i : Fin k' => ℓ1 (skipIdx p i)) = ℓ' :=
            funext (fun i => by simp [ℓ1, skipIdx_ne p i, unskipIdx_skipIdx])
          rw [hp0, hsk]; simp
        have hℓ2_eval : ∀ x : Fin (k' + 1) → Bool,
            xorMask ℓ2 x = (xorMask ℓ1 x ^^ xorMask ℓ0 x) := fun x => xorMask_xor_mask ℓ1 ℓ0 x
        -- Exact weight-sum identity: `wt(ℓ1) + wt(ℓ2) = w0 + 2 * wt_{P'}(ℓ')`!
        have hsum_id : (P.filter (fun x => xorMask ℓ1 x)).length +
            (P.filter (fun x => xorMask ℓ2 x)).length =
            w0 + 2 * (P'.filter (fun z => xorMask ℓ' z)).length := by
          have hP'_eq : (P'.filter (fun z => xorMask ℓ' z)).length =
              (P.filter (fun x => !(xorMask ℓ0 x) && xorMask ℓ1 x)).length := by
            dsimp only [P', P_off]
            have hgen : ∀ l : List (Fin (k' + 1) → Bool),
                ((l.map (fun x i => x (skipIdx p i))).filter (fun z => xorMask ℓ' z)).length =
                (l.filter (fun x => xorMask ℓ1 x)).length := by
              intro l; induction l with | nil => rfl | cons a tl ih =>
                simp only [List.map_cons, List.filter_cons, hℓ1_eval a]; cases xorMask ℓ' _ <;> simp [ih]
            rw [hgen, List.filter_filter]
            congr 1; congr 1; funext x; exact Bool.and_comm _ _
          rw [hP'_eq, ← hℓ0_wt]
          have hgen : ∀ l : List (Fin (k' + 1) → Bool),
              (l.filter (fun x => xorMask ℓ1 x)).length + (l.filter (fun x => xorMask ℓ2 x)).length =
              (l.filter (fun x => xorMask ℓ0 x)).length +
              2 * (l.filter (fun x => !(xorMask ℓ0 x) && xorMask ℓ1 x)).length := by
            intro l; induction l with | nil => rfl | cons a tl ih =>
              simp only [List.filter_cons, hℓ2_eval a]
              cases xorMask ℓ0 a <;> cases xorMask ℓ1 a <;> simp <;> omega
          exact hgen P
        omega
      have hrec := ih ((d + 1) / 2) P' hres_d
      unfold griesmerSum
      omega

/-- Any set `S ⊆ 𝔽₂ᵐ` (`m ≥ 2`) hitting every codimension-2 affine flat satisfies
    `griesmerSum m m + 1 ≤ |S|`. -/
theorem codim2_blocking_griesmer_lb {m : Nat} (hm : 2 ≤ m) (S : (Fin m → Bool) → Bool)
    (hhit : ∀ (ℓ1 ℓ2 : Fin m → Bool), ℓ1 ≠ zeroVec m → ℓ2 ≠ zeroVec m → ℓ1 ≠ ℓ2 →
      ∀ (b1 b2 : Bool), ∃ x : Fin m → Bool, S x = true ∧ xorMask ℓ1 x = b1 ∧ xorMask ℓ2 x = b2) :
    griesmerSum m m + 1 ≤ ((allAssignments m).filter S).length := by
  -- Pick `s0` with `S s0 = true` using the standard pair `(e_0, e_1)`
  let e0 : Fin m → Bool := unitVec ⟨0, by omega⟩
  let e1 : Fin m → Bool := unitVec ⟨1, by omega⟩
  have he0 : e0 ≠ zeroVec m := fun h => by have := congrFun h ⟨0, by omega⟩; simp [e0, unitVec, zeroVec] at this
  have he1 : e1 ≠ zeroVec m := fun h => by have := congrFun h ⟨1, by omega⟩; simp [e1, unitVec, zeroVec] at this
  have he01 : e0 ≠ e1 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [e0, e1, unitVec] at this
  rcases hhit e0 e1 he0 he1 he01 false false with ⟨s0, hs0, _, _⟩
  let S_sh : (Fin m → Bool) → Bool := fun z => S (xorVec z s0)
  have hS_sh_0 : S_sh (zeroVec m) = true := by dsimp only [S_sh]; rw [zero_xorVec]; exact hs0
  let P : List (Fin m → Bool) := (allAssignments m).filter (fun z => S_sh z && decide (z ≠ zeroVec m))
  have hP_len : P.length + 1 = ((allAssignments m).filter S).length := by
    rw [← filter_length_xor_shift S s0]
    have hgen : ∀ l : List (Fin m → Bool), l.Nodup → zeroVec m ∈ l →
        (l.filter (fun z => S_sh z && decide (z ≠ zeroVec m))).length + 1 = (l.filter S_sh).length := by
      intro l hnd hzmem; induction l with
      | nil => simp at hzmem
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rcases List.mem_cons.mp hzmem with rfl | htl
        · simp only [List.filter_cons, hS_sh_0, ne_eq, not_true_eq_false, decide_false,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hsame : tl.filter (fun z => S_sh z && decide (z ≠ zeroVec m)) = tl.filter S_sh := by
            have hcon : ∀ l' : List (Fin m → Bool), zeroVec m ∉ l' →
                l'.filter (fun z => S_sh z && decide (z ≠ zeroVec m)) = l'.filter S_sh := by
              intro l' hnot; induction l' with | nil => rfl | cons b bs ihb =>
                simp only [List.mem_cons, not_or] at hnot
                have hne : b ≠ zeroVec m := fun h => hnot.1 h.symm
                simp only [List.filter_cons, decide_eq_true hne, Bool.and_true]
                rw [ihb hnot.2]
            exact hcon tl hnd.1
          rw [hsame]
        · have hne : a ≠ zeroVec m := fun h => hnd.1 (h ▸ htl)
          simp only [List.filter_cons, decide_eq_true hne, Bool.and_true]
          have hrec := ih hnd.2 htl
          cases S_sh a <;> simp <;> omega
    exact hgen (allAssignments m) (nodup_allAssignments m) (mem_allAssignments m (zeroVec m))
  -- Show every nonzero `ℓ : Fin m → Bool` has weight `≥ m` on `P`!
  have hmin_m : ∀ ℓ : Fin m → Bool, ℓ ≠ zeroVec m → m ≤ (P.filter (fun z => xorMask ℓ z)).length := by
    intro ℓ hℓ_nz
    refine Classical.byContradiction (fun hlt => ?_)
    let Q := P.filter (fun z => xorMask ℓ z)
    have hQ_lt : Q.length < m := by dsimp only [Q]; omega
    -- Find `ℓ' ≠ 0, ℓ' ≠ ℓ` vanishing on ALL of `Q`!
    have hex_orth : ∃ ℓ' : Fin m → Bool, ℓ' ≠ zeroVec m ∧ ℓ' ≠ ℓ ∧
        ∀ z ∈ Q, xorMask ℓ' z = false := by
      cases hQ : Q with
      | nil =>
        -- Pick any `ℓ' ∉ {0, ℓ}` (exists since `2 ^ m ≥ 4 > 2`)
        have hex2 : ∃ ℓ' : Fin m → Bool, ℓ' ≠ zeroVec m ∧ ℓ' ≠ ℓ := by
          by_cases h0 : ℓ = e0
          · exact ⟨e1, he1, fun h => he01 (h0 ▸ h.symm)⟩
          · exact ⟨e0, he0, fun h => h0 h.symm⟩
        rcases hex2 with ⟨ℓ', h1, h2⟩
        exact ⟨ℓ', h1, h2, fun _ hz => by simp at hz⟩
      | cons z0 zs =>
        have hz0_in : z0 ∈ Q := by rw [hQ]; exact List.mem_cons_self
        have hz0_ℓ : xorMask ℓ z0 = true := (List.mem_filter.mp hz0_in).2
        -- Linear map `evQ : (Fin m → Bool) → (Fin Q.length → Bool)` has `2^Q.length < 2^m`, so nontrivial kernel!
        let evQ : (Fin m → Bool) → (Fin Q.length → Bool) := fun u idx => xorMask u Q[idx]
        have hpow : 2 ^ Q.length < 2 ^ m := Nat.pow_lt_pow_right (by omega) hQ_lt
        have hdup : ∃ u1 u2 : Fin m → Bool, u1 ≠ u2 ∧ evQ u1 = evQ u2 := by
          refine Classical.byContradiction (fun hinj => ?_)
          have hnd := nodup_map_inj evQ (allAssignments m) (nodup_allAssignments m)
            (fun a b heq => Classical.byContradiction (fun hne => hinj ⟨a, b, hne, heq⟩))
          have hcov := nodup_length_le_of_cover' id ((allAssignments m).map evQ)
            (allAssignments Q.length) hnd (fun z _ => ⟨z, mem_allAssignments _ z, rfl⟩)
          rw [List.length_map, allAssignments_length, allAssignments_length] at hcov
          omega
        rcases hdup with ⟨u1, u2, h12, hev⟩
        let ℓ' := xorVec u1 u2
        have hℓ'_nz : ℓ' ≠ zeroVec m := fun h => h12 ((xorVec_eq_zero_iff u1 u2).mp h)
        have hℓ'_van : ∀ z ∈ Q, xorMask ℓ' z = false := by
          intro z hz
          rcases List.getElem_of_mem hz with ⟨idx, hidx, rfl⟩
          have h := congrFun hev ⟨idx, hidx⟩
          dsimp only [evQ] at h
          change xorMask u1 Q[idx] = xorMask u2 Q[idx] at h
          rw [show xorMask ℓ' Q[idx] = (xorMask u1 Q[idx] ^^ xorMask u2 Q[idx]) from xorMask_xor_mask u1 u2 _]
          rw [h, bool_xor_self]
        have hℓ'_ne : ℓ' ≠ ℓ := by
          intro heq
          have hv := hℓ'_van z0 hz0_in
          rw [heq, hz0_ℓ] at hv; cases hv
        exact ⟨ℓ', hℓ'_nz, hℓ'_ne, fun z hz => hℓ'_van z (hQ.symm ▸ hz)⟩
    rcases hex_orth with ⟨ℓ', hℓ'_nz, hℓ'_ne, hℓ'_van⟩
    -- Codim-2 flat `{xorMask ℓ (x ⊕ s0) = true, xorMask ℓ' (x ⊕ s0) = true}` MUST meet `S`!
    rcases hhit ℓ ℓ' hℓ_nz hℓ'_nz (fun h => hℓ'_ne h.symm)
        (true ^^ xorMask ℓ s0) (true ^^ xorMask ℓ' s0) with ⟨x, hxS, hx1, hx2⟩
    let z := xorVec x s0
    have hz_ℓ : xorMask ℓ z = true := by
      dsimp only [z]; unfold xorVec; rw [xorMask_xor_input, hx1]
      cases xorMask ℓ s0 <;> rfl
    have hz_ℓ' : xorMask ℓ' z = true := by
      dsimp only [z]; unfold xorVec; rw [xorMask_xor_input, hx2]
      cases xorMask ℓ' s0 <;> rfl
    have hz_nz : z ≠ zeroVec m := by
      intro h; rw [h] at hz_ℓ
      have hz0 : xorMask ℓ (zeroVec m) = false := by
        unfold xorMask
        have hfn : (fun i : Fin m => if ℓ i = true then zeroVec m i else false) = (fun _ => false) :=
          funext (fun i => by cases ℓ i <;> rfl)
        rw [hfn, listXor_false]
      rw [hz0] at hz_ℓ; cases hz_ℓ
    have hz_Ssh : S_sh z = true := by
      dsimp only [S_sh, z]; rw [xorVec_cancel_right]; exact hxS
    have hz_P : z ∈ P := List.mem_filter.mpr ⟨mem_allAssignments m z, by simp [hz_Ssh, hz_nz]⟩
    have hz_Q : z ∈ Q := List.mem_filter.mpr ⟨hz_P, hz_ℓ⟩
    have hcontra := hℓ'_van z hz_Q
    rw [hz_ℓ'] at hcontra; cases hcontra
  have hgr := binary_griesmer_bound m m P hmin_m
  omega

/-- Every codimension-2 affine flat `{a : xorMask ℓ1 a = b1 ∧ xorMask ℓ2 a = b2}` (`ℓ1, ℓ2`
    linearly independent) in `𝔽₂ᵐ` (`m ≥ 2`) is parametrized by an `AffineEmb (m - 2) m`. -/
private theorem codim2_flat_emb {m : Nat} (hm : 2 ≤ m)
    (ℓ1 ℓ2 : Fin m → Bool) (h1 : ℓ1 ≠ zeroVec m) (h2 : ℓ2 ≠ zeroVec m) (h12 : ℓ1 ≠ ℓ2)
    (b1 b2 : Bool) :
    ∃ ψ : AffineEmb (m - 2) m, ∀ z : Fin (m - 2) → Bool,
      xorMask ℓ1 (ψ.eval z) = b1 ∧ xorMask ℓ2 (ψ.eval z) = b2 := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => omega
    | succ m2 =>
      -- Step 1: Solve `xorMask ℓ1 x = b1` using `substEmb p1`
      have hp1 : ∃ p1 : Fin (m2 + 2), ℓ1 p1 = true :=
        Classical.byContradiction (fun hno => h1 (funext (fun p => by
          cases h : ℓ1 p
          · rfl
          · exact absurd ⟨p, h⟩ hno)))
      rcases hp1 with ⟨p1, hp1_t⟩
      let a1 : AffForm (m2 + 2) := ⟨ℓ1, false⟩
      let a2 : AffForm (m2 + 2) := ⟨ℓ2, false⟩
      let sm1 : Fin (m2 + 1) → Bool := fun i => ℓ1 (skipIdx p1 i)
      let ψ1 : AffineEmb (m2 + 1) (m2 + 2) := substEmb p1 sm1 b1
      -- Pull back `a2` along `ψ1`: its mask is STILL nonzero since `ℓ2 ≠ 0` and `ℓ2 ≠ ℓ1`!
      let a2' : AffForm (m2 + 1) := a2.pullbackSubst p1 sm1 b1
      have ha2'_nz : a2'.mask ≠ zeroVec (m2 + 1) := by
        intro hz
        cases h2p1 : ℓ2 p1
        · apply h2; funext r
          by_cases hr : r = p1
          · subst hr; exact h2p1
          · have hi := congrFun hz (unskipIdx p1 r hr)
            dsimp only [a2', AffForm.pullbackSubst, a2, zeroVec] at hi
            simp only [skipIdx_unskipIdx, h2p1, Bool.false_eq_true, ↓reduceIte, bool_xor_false] at hi
            exact hi
        · apply h12; funext r
          by_cases hr : r = p1
          · subst hr; rw [hp1_t, h2p1]
          · have hi := congrFun hz (unskipIdx p1 r hr)
            dsimp only [a2', AffForm.pullbackSubst, a2, sm1, zeroVec] at hi
            simp only [skipIdx_unskipIdx, h2p1, ↓reduceIte] at hi
            cases h1r : ℓ1 r <;> cases h2r : ℓ2 r <;> simp [h1r, h2r] at hi ⊢
      have hp2 : ∃ p2 : Fin (m2 + 1), a2'.mask p2 = true :=
        Classical.byContradiction (fun hno => ha2'_nz (funext (fun p => by
          cases h : a2'.mask p
          · rfl
          · exact absurd ⟨p, h⟩ hno)))
      rcases hp2 with ⟨p2, hp2_t⟩
      let sm2 : Fin m2 → Bool := fun i => a2'.mask (skipIdx p2 i)
      let sb2 : Bool := a2'.bias ^^ b2
      let ψ2 : AffineEmb m2 (m2 + 1) := substEmb p2 sm2 sb2
      refine ⟨ψ2.comp ψ1, fun z => ⟨?_, ?_⟩⟩
      · have h := AffForm.eval_pullbackSubst_fix a1 p1 hp1_t b1 (ψ2.eval z)
        rw [AffForm.eval_pullbackSubst] at h
        simpa [a1, AffForm.eval, ψ1, AffineEmb.comp, substEmb, sm1, bool_false_xor] using h
      · have h := AffForm.eval_pullbackSubst_fix a2' p2 hp2_t b2 z
        rw [AffForm.eval_pullbackSubst, AffForm.eval_pullbackSubst] at h
        simpa [a2, AffForm.eval, ψ1, ψ2, AffineEmb.comp, substEmb, sm2, sb2, bool_false_xor] using h

/-- **Pure-Algebraic v18 Theorem I-v12B Griesmer Blocking Bound (`theorem_v18_griesmer_blocking`):**
    For every `t ≥ 2`, `t + 2 ≤ n`, and `f : 𝔽₂ⁿ → {0, 1}`, **`R_t t f → 8 ≤ n - t`**
    (zero computer search, capping Theorem I-v8A at `3n - 10` for all `t ≥ 2`). -/
theorem theorem_v18_griesmer_blocking {n t : Nat} (ht : 2 ≤ t) (htn : t + 2 ≤ n)
    {f : (Fin n → Bool) → Bool} (hR : R_t t f) : 8 ≤ n - t := by
  let m := n - t
  have hm2 : 2 ≤ m := by omega
  -- Step 1: Pick a sparse parity-square direction pair `(u, v)` with `8 * count < 2 ^ n`
  rcases sparse_checkerboard_orientation (by omega : 2 ≤ n) f with ⟨u, v, hu, hv, huv, hsparse⟩
  -- Step 2: Extend `[u, v]` to a full basis `B = pref ++ [u, v]` of length `n` (`pref.length = m + (t - 2)`)
  have hB0_ind : LinIndep [u, v] := by
    refine ⟨?_, ?_, trivial⟩
    · simp only [inSpan, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨hu, fun h => huv ((xorVec_eq_zero_iff u v).mp h)⟩
    · simp only [inSpan, decide_eq_false_iff_not]; exact hv
  let stdBasis := (List.finRange n).map unitVec
  let B := greedyExtend [u, v] stdBasis
  rcases greedyExtend_suffix [u, v] stdBasis with ⟨pref, hpref⟩
  have hB_eq0 : B = pref ++ [u, v] := hpref
  have ⟨hB_ind, hB_len, hB_span⟩ := greedyExtend_full_basis [u, v] hB0_ind
  change LinIndep B at hB_ind
  change B.length = n at hB_len
  change ∀ x : Fin n → Bool, ∃ c : Fin B.length → Bool, linComb B c = x at hB_span
  have hpref_len : pref.length = m + (t - 2) := by
    have : B.length = pref.length + 2 := by rw [hB_eq0, List.length_append]; rfl
    omega
  -- Split `pref` into `A_part` (length `m`) and `C_part` (length `t - 2`)
  let A_part := pref.take m
  let C_part := pref.drop m
  have hA_len : A_part.length = m := by simp [A_part, List.length_take]; omega
  have hC_len : C_part.length = t - 2 := by simp [C_part, List.length_drop]; omega
  have hpref_split : pref = A_part ++ C_part := (List.take_append_drop m pref).symm
  let parAt : (Fin n → Bool) → Bool := fun x =>
    isParity (f x) (f (xorVec x v)) (f (xorVec x u)) (f (xorVec (xorVec x u) v))
  -- Klein-4 invariance of `parAt` under shifting by `u` and/or `v`!
  have hparAt_uv : ∀ x (a b : Bool),
      parAt (xorVec x (xorVec (if a then u else zeroVec n) (if b then v else zeroVec n))) = parAt x := by
    intro x a b
    dsimp only [parAt]
    cases a <;> cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, xorVec_zero]
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_xorVec]
      have h1 : xorVec (xorVec x v) v = x := xorVec_cancel_right x v
      have h2 : xorVec (xorVec x v) u = xorVec (xorVec x u) v := by
        rw [xorVec_assoc, xorVec_comm v u, ← xorVec_assoc]
      rw [h1, h2, xorVec_cancel_right]
      cases f x <;> cases f (xorVec x v) <;> cases f (xorVec x u) <;> cases f (xorVec (xorVec x u) v) <;> rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, xorVec_zero]
      have h1 : xorVec (xorVec x u) u = x := xorVec_cancel_right x u
      rw [h1]
      cases f x <;> cases f (xorVec x v) <;> cases f (xorVec x u) <;> cases f (xorVec (xorVec x u) v) <;> rfl
    · simp only [↓reduceIte]
      have h0 : xorVec x (xorVec u v) = xorVec (xorVec x u) v := (xorVec_assoc x u v).symm
      have h1 : xorVec (xorVec (xorVec x u) v) v = xorVec x u := xorVec_cancel_right _ v
      have h2 : xorVec (xorVec (xorVec x u) v) u = xorVec x v := by
        rw [xorVec_assoc, xorVec_comm v u, ← xorVec_assoc, xorVec_cancel_right]
      rw [h0, h1, h2, xorVec_cancel_right]
      cases f x <;> cases f (xorVec x v) <;> cases f (xorVec x u) <;> cases f (xorVec (xorVec x u) v) <;> rfl
  -- Define slice `S_c : (Fin m → Bool) → Bool` for each `c : Fin (t - 2) → Bool`!
  let ptOf (a : Fin m → Bool) (c : Fin (t - 2) → Bool) (b0 b1 : Bool) : Fin n → Bool :=
    xorVec (xorVec (linComb A_part (fun i => a ⟨i.val, by have := i.isLt; omega⟩))
                   (linComb C_part (fun j => c ⟨j.val, by have := j.isLt; omega⟩)))
           (xorVec (if b0 then u else zeroVec n) (if b1 then v else zeroVec n))
  let Sc (c : Fin (t - 2) → Bool) (a : Fin m → Bool) : Bool := parAt (ptOf a c false false)
  -- Averaging: `4 * ∑_c #{a : Sc c a} = #{x : parAt x} < 2^n / 8`, so some `c0` has `8 * #{a : Sc c0 a} < 2^m`!
  have hsum_Sc : 4 * sumNat (allAssignments (t - 2)) (fun c => ((allAssignments m).filter (Sc c)).length) =
      ((allAssignments n).filter parAt).length := by
    -- Biject `allAssignments n` with `allAssignments (t - 2) × allAssignments m × allBools × allBools` via `ptOf`!
    let prodList : List (Fin n → Bool) :=
      (allAssignments (t - 2)).flatMap (fun c =>
        (allAssignments m).flatMap (fun a =>
          allBools.flatMap (fun b0 =>
            allBools.map (fun b1 => ptOf a c b0 b1))))
    -- Show `ptOf a c b0 b1 = linComb B (pack a c b0 b1)`!
    let pack (a : Fin m → Bool) (c : Fin (t - 2) → Bool) (b0 b1 : Bool) : Fin B.length → Bool := fun s =>
      if h1 : s.val < m then a ⟨s.val, h1⟩
      else if h2 : s.val < m + (t - 2) then c ⟨s.val - m, by omega⟩
      else if s.val = m + (t - 2) then b0
      else b1
    have hpt_eq : ∀ a c b0 b1, ptOf a c b0 b1 = linComb B (pack a c b0 b1) := by
      intro a c b0 b1
      have hB_eq : B = (A_part ++ C_part) ++ [u, v] := by rw [hB_eq0, ← hpref_split]
      have hcast : ∀ (l1 l2 : List (Fin n → Bool)) (h : l1 = l2) (w : Fin l1.length → Bool),
          linComb l1 w = linComb l2 (fun s => w ⟨s.val, h ▸ s.isLt⟩) := by
        intro l1 l2 h w; subst h; rfl
      rw [hcast B ((A_part ++ C_part) ++ [u, v]) hB_eq (pack a c b0 b1), linComb_append, linComb_append]
      dsimp only [ptOf]
      congr 1
      · congr 1
        · congr 1; funext i; dsimp only [pack]; simp [show i.val < m by have := i.isLt; omega]
        · congr 1; funext j; dsimp only [pack]
          simp only [show ¬ (A_part.length + j.val < m) by omega,
                     show A_part.length + j.val < m + (t - 2) by have := j.isLt; omega, ↓reduceDIte]
          congr 1; apply Fin.ext; simp [hA_len]
      · simp only [linComb, List.length_append, hA_len, hC_len, pack, Nat.add_zero]
        have hn1 : ¬ (m + (t - 2) < m) := by omega
        have hn2 : ¬ (m + (t - 2) < m + (t - 2)) := by omega
        have hn3 : ¬ (m + (t - 2) + 1 < m) := by omega
        have hn4 : ¬ (m + (t - 2) + 1 < m + (t - 2)) := by omega
        have hn5 : m + (t - 2) + 1 ≠ m + (t - 2) := by omega
        simp only [hn1, hn2, hn3, hn4, hn5, ↓reduceDIte, ↓reduceIte]
        cases b0 <;> cases b1 <;> simp [xorVec_zero, zero_xorVec]
    have hpt_inj : ∀ a1 c1 b01 b11 a2 c2 b02 b12,
        ptOf a1 c1 b01 b11 = ptOf a2 c2 b02 b12 → a1 = a2 ∧ c1 = c2 ∧ b01 = b02 ∧ b11 = b12 := by
      intro a1 c1 b01 b11 a2 c2 b02 b12 heq
      rw [hpt_eq, hpt_eq] at heq
      have hp := linComb_inj_of_linIndep B hB_ind _ _ heq
      refine ⟨funext (fun i => ?_), funext (fun j => ?_), ?_, ?_⟩
      · have h := congrFun hp ⟨i.val, by have := i.isLt; omega⟩; dsimp only [pack] at h; simpa [i.isLt] using h
      · have h := congrFun hp ⟨m + j.val, by have := j.isLt; omega⟩; dsimp only [pack] at h
        have hj := j.isLt
        simp only [show ¬ (m + j.val < m) by omega, show m + j.val < m + (t - 2) by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left] at h
        exact h
      · have h := congrFun hp ⟨m + (t - 2), by omega⟩; dsimp only [pack] at h
        simpa [show ¬ (m + (t - 2) < m) by omega, show ¬ (m + (t - 2) < m + (t - 2)) by omega] using h
      · have h := congrFun hp ⟨m + (t - 2) + 1, by omega⟩; dsimp only [pack] at h
        simpa [show ¬ (m + (t - 2) + 1 < m) by omega, show ¬ (m + (t - 2) + 1 < m + (t - 2)) by omega,
               show m + (t - 2) + 1 ≠ m + (t - 2) by omega] using h
    have hprod_nd : prodList.Nodup := by
      have hfm_nd : ∀ {α β : Type} (l : List α) (g : α → List β),
          l.Nodup → (∀ x ∈ l, (g x).Nodup) →
          (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ g x → z ∉ g y) → (l.flatMap g).Nodup := by
        intro α β l g hnd hinner hdisj; induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.flatMap_cons, List.nodup_append]
          refine ⟨hinner x List.mem_cons_self,
            ih hnd.2 (fun y hy => hinner y (List.mem_cons_of_mem x hy))
              (fun y1 hy1 y2 hy2 hne => hdisj y1 (List.mem_cons_of_mem x hy1) y2 (List.mem_cons_of_mem x hy2) hne),
            fun z hz1 w hw2 heq => ?_⟩
          subst heq
          rcases List.mem_flatMap.mp hw2 with ⟨y, hy, hzy⟩
          have hxy : x ≠ y := fun h => hnd.1 (h ▸ hy)
          exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hxy z hz1 hzy
      have hbool_nd : allBools.Nodup := by decide
      apply hfm_nd _ _ (nodup_allAssignments (t - 2))
      · intro c _
        apply hfm_nd _ _ (nodup_allAssignments m)
        · intro a _
          apply hfm_nd _ _ hbool_nd
          · intro b0 _
            exact nodup_map_inj (fun b1 => ptOf a c b0 b1) allBools hbool_nd
              (fun x y h => (hpt_inj a c b0 x a c b0 y h).2.2.2)
          · intro b01 _ b02 _ hne z hz1 hz2
            rcases List.mem_map.mp hz1 with ⟨b11, _, rfl⟩
            rcases List.mem_map.mp hz2 with ⟨b12, _, heq⟩
            exact hne (hpt_inj a c b02 b12 a c b01 b11 heq).2.2.1.symm
        · intro a1 _ a2 _ hne z hz1 hz2
          rcases List.mem_flatMap.mp hz1 with ⟨b01, _, h1⟩
          rcases List.mem_map.mp h1 with ⟨b11, _, rfl⟩
          rcases List.mem_flatMap.mp hz2 with ⟨b02, _, h2⟩
          rcases List.mem_map.mp h2 with ⟨b12, _, heq⟩
          exact hne (hpt_inj a2 c b02 b12 a1 c b01 b11 heq).1.symm
      · intro c1 _ c2 _ hne z hz1 hz2
        rcases List.mem_flatMap.mp hz1 with ⟨a1, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨b01, _, h1'⟩
        rcases List.mem_map.mp h1' with ⟨b11, _, rfl⟩
        rcases List.mem_flatMap.mp hz2 with ⟨a2, _, h2⟩
        rcases List.mem_flatMap.mp h2 with ⟨b02, _, h2'⟩
        rcases List.mem_map.mp h2' with ⟨b12, _, heq⟩
        exact hne (hpt_inj a2 c2 b02 b12 a1 c1 b01 b11 heq).2.1.symm
    have hprod_mem : ∀ x, x ∈ allAssignments n ↔ x ∈ prodList := by
      intro x
      constructor
      · intro _
        rcases hB_span x with ⟨cx, hcx⟩
        let a : Fin m → Bool := fun i => cx ⟨i.val, by have := i.isLt; omega⟩
        let c : Fin (t - 2) → Bool := fun j => cx ⟨m + j.val, by have := j.isLt; omega⟩
        let b0 : Bool := cx ⟨m + (t - 2), by omega⟩
        let b1 : Bool := cx ⟨m + (t - 2) + 1, by omega⟩
        have hpack : pack a c b0 b1 = cx := by
          funext s; dsimp only [pack]
          by_cases h1 : s.val < m
          · simp only [h1, ↓reduceDIte]; dsimp only [a]
          · by_cases h2 : s.val < m + (t - 2)
            · simp only [h1, h2, ↓reduceDIte]; dsimp only [c]; congr 1; exact Fin.ext (by simp; omega)
            · by_cases h3 : s.val = m + (t - 2)
              · simp only [h1, h2, ↓reduceDIte]; simp only [h3, ↓reduceIte]; dsimp only [b0]; congr 1; exact Fin.ext h3.symm
              · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]; dsimp only [b1]
                have hs4 : s.val = m + (t - 2) + 1 := by have := s.isLt; omega
                congr 1; exact Fin.ext hs4.symm
        refine List.mem_flatMap.mpr ⟨c, mem_allAssignments _ c, ?_⟩
        refine List.mem_flatMap.mpr ⟨a, mem_allAssignments _ a, ?_⟩
        refine List.mem_flatMap.mpr ⟨b0, mem_allBools b0, ?_⟩
        refine List.mem_map.mpr ⟨b1, mem_allBools b1, ?_⟩
        rw [hpt_eq, hpack, hcx]
      · intro _; exact mem_allAssignments n x
    rw [filter_length_eq_of_nodup_equiv parAt (allAssignments n) prodList
        (nodup_allAssignments n) hprod_nd hprod_mem]
    -- Compute `(prodList.filter parAt).length = 4 * ∑_c #{a : Sc c a}`!
    have hflt_fm : ∀ {α β : Type} (l : List α) (g : α → List β) (p : β → Bool),
        ((l.flatMap g).filter p).length = sumNat l (fun x => ((g x).filter p).length) := by
      intro α β l g p; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, sumNat_cons, ih]
    dsimp only [prodList]
    rw [hflt_fm]
    have hinner_c : ∀ c : Fin (t - 2) → Bool,
        (((allAssignments m).flatMap (fun a =>
          allBools.flatMap (fun b0 => allBools.map (fun b1 => ptOf a c b0 b1)))).filter parAt).length =
        4 * ((allAssignments m).filter (Sc c)).length := by
      intro c
      rw [hflt_fm]
      have hinner_a : ∀ a : Fin m → Bool,
          ((allBools.flatMap (fun b0 => allBools.map (fun b1 => ptOf a c b0 b1))).filter parAt).length =
          if Sc c a then 4 else 0 := by
        intro a
        have h4 : ∀ b0 b1, parAt (ptOf a c b0 b1) = Sc c a := fun b0 b1 => by
          dsimp only [Sc, ptOf]
          have h0 : xorVec (xorVec (linComb A_part (fun i => a ⟨i.val, by have := i.isLt; omega⟩))
                                   (linComb C_part (fun j => c ⟨j.val, by have := j.isLt; omega⟩)))
                           (xorVec (if false then u else zeroVec n) (if false then v else zeroVec n)) =
                    xorVec (linComb A_part (fun i => a ⟨i.val, by have := i.isLt; omega⟩))
                           (linComb C_part (fun j => c ⟨j.val, by have := j.isLt; omega⟩)) := by
            simp [xorVec_zero]
          rw [h0]; exact hparAt_uv _ b0 b1
        simp only [allBools, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.filter_cons,
          List.filter_nil, h4]
        cases Sc c a <;> rfl
      rw [show (fun a => ((allBools.flatMap (fun b0 => allBools.map (fun b1 => ptOf a c b0 b1))).filter parAt).length) =
            (fun a => if Sc c a then 4 else 0) from funext hinner_a]
      have hmul4 : ∀ l : List (Fin m → Bool),
          sumNat l (fun a => if Sc c a then 4 else 0) = 4 * (l.filter (Sc c)).length := by
        intro l; induction l with | nil => rfl | cons x xs ih =>
          rw [sumNat_cons, ih, List.filter_cons]; cases Sc c x <;> simp <;> omega
      exact hmul4 (allAssignments m)
    rw [show (fun c => (((allAssignments m).flatMap (fun a =>
          allBools.flatMap (fun b0 => allBools.map (fun b1 => ptOf a c b0 b1)))).filter parAt).length) =
          (fun c => 4 * ((allAssignments m).filter (Sc c)).length) from funext hinner_c]
    have hpull4 : ∀ (l : List (Fin (t - 2) → Bool)) (g : (Fin (t - 2) → Bool) → Nat),
        sumNat l (fun c => 4 * g c) = 4 * sumNat l g := by
      intro l g; induction l with | nil => rfl | cons x xs ih =>
        rw [sumNat_cons, sumNat_cons, ih, Nat.mul_add]
    rw [hpull4]
  -- Pick `c0` with `8 * #{a : Sc c0 a} < 2 ^ m`!
  have hall_ne : allAssignments (t - 2) ≠ [] := by
    intro h
    have := allAssignments_length (t - 2)
    rw [h] at this; simp at this
    have : 1 ≤ 2 ^ (t - 2) := Nat.one_le_pow (t - 2) 2 (by omega)
    omega
  rcases exists_le_avg_nat (allAssignments (t - 2)) hall_ne
      (fun c => ((allAssignments m).filter (Sc c)).length) with ⟨c0, _, hc0_le⟩
  rw [allAssignments_length] at hc0_le
  have hc0_sparse : 8 * ((allAssignments m).filter (Sc c0)).length < 2 ^ m := by
    have h4 : 2 ^ (t - 2) * (8 * ((allAssignments m).filter (Sc c0)).length) < 2 ^ (t - 2) * 2 ^ m := by
      have h2n : 2 ^ n = 4 * (2 ^ (t - 2) * 2 ^ m) := by
        have hexp : n = 2 + ((t - 2) + m) := by omega
        conv => lhs; rw [hexp, Nat.pow_add, Nat.pow_add]
      have h1 : 4 * (2 ^ (t - 2) * ((allAssignments m).filter (Sc c0)).length) ≤
          ((allAssignments n).filter parAt).length := by
        rw [← hsum_Sc]; exact Nat.mul_le_mul_left 4 hc0_le
      have h2 : 8 * (4 * (2 ^ (t - 2) * ((allAssignments m).filter (Sc c0)).length)) <
          4 * (2 ^ (t - 2) * 2 ^ m) := by
        rw [← h2n]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 h1) hsparse
      have hL : 8 * (4 * (2 ^ (t - 2) * ((allAssignments m).filter (Sc c0)).length)) =
          4 * (2 ^ (t - 2) * (8 * ((allAssignments m).filter (Sc c0)).length)) := by
        rw [Nat.mul_left_comm 8 4, Nat.mul_left_comm 8 (2 ^ (t - 2))]
      rw [hL] at h2
      exact Nat.lt_of_mul_lt_mul_left h2
    exact Nat.lt_of_mul_lt_mul_left h4
  -- Step 3: Show `Sc c0` hits EVERY codimension-2 affine flat inside `𝔽₂ᵐ` using `R_t t f`!
  have hhit : ∀ (ℓ1 ℓ2 : Fin m → Bool), ℓ1 ≠ zeroVec m → ℓ2 ≠ zeroVec m → ℓ1 ≠ ℓ2 →
      ∀ (b1 b2 : Bool), ∃ a : Fin m → Bool, Sc c0 a = true ∧ xorMask ℓ1 a = b1 ∧ xorMask ℓ2 a = b2 := by
    intro ℓ1 ℓ2 h1 h2 h12 b1 b2
    rcases codim2_flat_emb hm2 ℓ1 ℓ2 h1 h2 h12 b1 b2 with ⟨ψ_sub, hψ_sub⟩
    -- Lift `ψ_sub` + `(u, v)` + shift `linComb C_part c0` into an `AffineEmb m n`!
    let cShift := linComb C_part (fun j => c0 ⟨j.val, by have := j.isLt; omega⟩)
    let liftMap : (Fin m → Bool) → (Fin n → Bool) := fun y =>
      let b0 := y ⟨0, by omega⟩
      let b1 := y ⟨1, by omega⟩
      let z : Fin (m - 2) → Bool := fun s => y ⟨s.val + 2, by have := s.isLt; omega⟩
      ptOf (ψ_sub.eval z) c0 b0 b1
    let hlift_emb : AffineEmb m n :=
      { eval := liftMap
        affine := fun y1 y2 y3 coord => by
          let z1 : Fin (m - 2) → Bool := fun s => y1 ⟨s.val + 2, by have := s.isLt; omega⟩
          let z2 : Fin (m - 2) → Bool := fun s => y2 ⟨s.val + 2, by have := s.isLt; omega⟩
          let z3 : Fin (m - 2) → Bool := fun s => y3 ⟨s.val + 2, by have := s.isLt; omega⟩
          have hz_aff : ψ_sub.eval (fun s => (z1 s ^^ z2 s) ^^ z3 s) =
              fun i => (ψ_sub.eval z1 i ^^ ψ_sub.eval z2 i) ^^ ψ_sub.eval z3 i :=
            funext (ψ_sub.affine z1 z2 z3)
          dsimp only [liftMap, ptOf]
          have hlc1 := linComb_xor A_part
            (fun i => ψ_sub.eval z1 ⟨i.val, by have := i.isLt; omega⟩ ^^
                      ψ_sub.eval z2 ⟨i.val, by have := i.isLt; omega⟩)
            (fun i => ψ_sub.eval z3 ⟨i.val, by have := i.isLt; omega⟩)
          have hlc2 := linComb_xor A_part
            (fun i => ψ_sub.eval z1 ⟨i.val, by have := i.isLt; omega⟩)
            (fun i => ψ_sub.eval z2 ⟨i.val, by have := i.isLt; omega⟩)
          rw [hlc2] at hlc1
          have hA_eq : linComb A_part (fun i => ψ_sub.eval (fun s => (z1 s ^^ z2 s) ^^ z3 s) ⟨i.val, by have := i.isLt; omega⟩) =
              xorVec (xorVec (linComb A_part (fun i => ψ_sub.eval z1 ⟨i.val, by have := i.isLt; omega⟩))
                             (linComb A_part (fun i => ψ_sub.eval z2 ⟨i.val, by have := i.isLt; omega⟩)))
                     (linComb A_part (fun i => ψ_sub.eval z3 ⟨i.val, by have := i.isLt; omega⟩)) := by
            rw [hz_aff]; exact hlc1
          have harg_z : (fun s : Fin (m - 2) => (y1 ⟨s.val + 2, by have := s.isLt; omega⟩ ^^
              y2 ⟨s.val + 2, by have := s.isLt; omega⟩) ^^ y3 ⟨s.val + 2, by have := s.isLt; omega⟩) =
              (fun s => (z1 s ^^ z2 s) ^^ z3 s) := rfl
          rw [harg_z, hA_eq]
          dsimp only [xorVec]
          have hif_xor : ∀ (b1 b2 b3 : Bool) (w : Fin n → Bool),
              ((if ((b1 ^^ b2) ^^ b3) = true then w else zeroVec n) coord) =
              ((((if b1 = true then w else zeroVec n) coord) ^^
                ((if b2 = true then w else zeroVec n) coord)) ^^
               ((if b3 = true then w else zeroVec n) coord)) := by
            intro b1 b2 b3 w
            cases b1 <;> cases b2 <;> cases b3 <;> simp [zeroVec]
          have h3pair : ∀ (x1 x2 x3 c u1 u2 u3 v1 v2 v3 : Bool),
              ((((x1 ^^ x2) ^^ x3) ^^ c) ^^ (((u1 ^^ u2) ^^ u3) ^^ ((v1 ^^ v2) ^^ v3))) =
              ((((x1 ^^ c) ^^ (u1 ^^ v1)) ^^ ((x2 ^^ c) ^^ (u2 ^^ v2))) ^^ ((x3 ^^ c) ^^ (u3 ^^ v3))) := by
            intro x1 x2 x3 c u1 u2 u3 v1 v2 v3
            have huv : (((u1 ^^ u2) ^^ u3) ^^ ((v1 ^^ v2) ^^ v3)) =
                (((u1 ^^ v1) ^^ (u2 ^^ v2)) ^^ (u3 ^^ v3)) := by
              cases u1 <;> cases u2 <;> cases u3 <;> cases v1 <;> cases v2 <;> cases v3 <;> rfl
            have h3 : ∀ (a1 a2 a3 d p1 p2 p3 : Bool),
                ((((a1 ^^ a2) ^^ a3) ^^ d) ^^ ((p1 ^^ p2) ^^ p3)) =
                ((((a1 ^^ d) ^^ p1) ^^ ((a2 ^^ d) ^^ p2)) ^^ ((a3 ^^ d) ^^ p3)) := by
              intro a1 a2 a3 d p1 p2 p3
              cases a1 <;> cases a2 <;> cases a3 <;> cases d <;> cases p1 <;> cases p2 <;> cases p3 <;> rfl
            rw [huv]
            exact h3 x1 x2 x3 c (u1 ^^ v1) (u2 ^^ v2) (u3 ^^ v3)
          rw [hif_xor _ _ _ u, hif_xor _ _ _ v]
          exact h3pair _ _ _ _ _ _ _ _ _ _
        inj := fun y1 y2 heq => by
          -- Unpack `ptOf` via `linComb B` injectivity (`hB_ind`)!
          have hB_eq : B = (A_part ++ C_part) ++ [u, v] := by rw [hB_eq0, ← hpref_split]
          have hpack_inj : ∀ a1 b01 b11 a2 b02 b12,
              ptOf a1 c0 b01 b11 = ptOf a2 c0 b02 b12 → a1 = a2 ∧ b01 = b02 ∧ b11 = b12 := by
            intro a1 b01 b11 a2 b02 b12 hpt
            let pk (a : Fin m → Bool) (b0 b1 : Bool) : Fin B.length → Bool := fun s =>
              if h1 : s.val < m then a ⟨s.val, h1⟩
              else if h2 : s.val < m + (t - 2) then c0 ⟨s.val - m, by omega⟩
              else if s.val = m + (t - 2) then b0
              else b1
            have hpk : ∀ a b0 b1, ptOf a c0 b0 b1 = linComb B (pk a b0 b1) := by
              intro a b0 b1
              have hcast : ∀ (l1 l2 : List (Fin n → Bool)) (h : l1 = l2) (w : Fin l1.length → Bool),
                  linComb l1 w = linComb l2 (fun s => w ⟨s.val, h ▸ s.isLt⟩) := by
                intro l1 l2 h w; subst h; rfl
              rw [hcast B ((A_part ++ C_part) ++ [u, v]) hB_eq (pk a b0 b1), linComb_append, linComb_append]
              dsimp only [ptOf]
              congr 1
              · congr 1
                · congr 1; funext i; dsimp only [pk]; simp [show i.val < m by have := i.isLt; omega]
                · congr 1; funext j; dsimp only [pk]
                  simp only [show ¬ (A_part.length + j.val < m) by omega,
                             show A_part.length + j.val < m + (t - 2) by have := j.isLt; omega, ↓reduceDIte]
                  congr 1; apply Fin.ext; simp [hA_len]
              · simp only [linComb, List.length_append, hA_len, hC_len, pk, Nat.add_zero]
                simp only [show ¬ (m + (t - 2) < m) by omega, show ¬ (m + (t - 2) < m + (t - 2)) by omega,
                  show ¬ (m + (t - 2) + 1 < m) by omega, show ¬ (m + (t - 2) + 1 < m + (t - 2)) by omega,
                  show m + (t - 2) + 1 ≠ m + (t - 2) by omega, ↓reduceDIte, ↓reduceIte]
                cases b0 <;> cases b1 <;> simp [xorVec_zero, zero_xorVec]
            rw [hpk, hpk] at hpt
            have hp := linComb_inj_of_linIndep B hB_ind _ _ hpt
            refine ⟨funext (fun i => ?_), ?_, ?_⟩
            · have h := congrFun hp ⟨i.val, by have := i.isLt; omega⟩; dsimp only [pk] at h; simpa [i.isLt] using h
            · have h := congrFun hp ⟨m + (t - 2), by omega⟩; dsimp only [pk] at h
              simpa [show ¬ (m + (t - 2) < m) by omega, show ¬ (m + (t - 2) < m + (t - 2)) by omega] using h
            · have h := congrFun hp ⟨m + (t - 2) + 1, by omega⟩; dsimp only [pk] at h
              simpa [show ¬ (m + (t - 2) + 1 < m) by omega, show ¬ (m + (t - 2) + 1 < m + (t - 2)) by omega,
                     show m + (t - 2) + 1 ≠ m + (t - 2) by omega] using h
          have ⟨ha_eq, hb0_eq, hb1_eq⟩ := hpack_inj _ _ _ _ _ _ heq
          have hz_eq := ψ_sub.inj _ _ ha_eq
          funext s
          by_cases h0 : s.val = 0
          · have : s = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact hb0_eq
          · by_cases h1 : s.val = 1
            · have : s = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; exact hb1_eq
            · have h := congrFun hz_eq ⟨s.val - 2, by have := s.isLt; omega⟩
              have hs_eq : (⟨s.val - 2 + 2, by have := s.isLt; omega⟩ : Fin m) = s := Fin.ext (by simp; omega)
              simpa [hs_eq] using h }
    -- Apply `R_t t f` to `hlift_emb : AffineEmb m n` (`m = n - t`) at pair `(0, 1)`!
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    rcases (hR m (by omega) hlift_emb i0 i1 hi01).2 with ⟨y, hpar⟩
    let z : Fin (m - 2) → Bool := fun s => y ⟨s.val + 2, by have := s.isLt; omega⟩
    have hset : ∀ a0 b0 : Bool,
        hlift_emb.eval (set2 y i0 i1 a0 b0) = ptOf (ψ_sub.eval z) c0 a0 b0 := by
      intro a0 b0
      dsimp only [hlift_emb, liftMap]
      have h0 : set2 y i0 i1 a0 b0 i0 = a0 := set2_i y hi01 a0 b0
      have h1 : set2 y i0 i1 a0 b0 i1 = b0 := set2_j y i0 i1 a0 b0
      have hrem : (fun s : Fin (m - 2) => set2 y i0 i1 a0 b0 ⟨s.val + 2, by have := s.isLt; omega⟩) = z := by
        funext s
        exact set2_other y (fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega) a0 b0
      rw [h0, h1, hrem]
    dsimp only at hpar
    rw [hset false false, hset false true, hset true false, hset true true] at hpar
    have hpar_eq : Sc c0 (ψ_sub.eval z) = true := by
      dsimp only [Sc, parAt, ptOf] at hpar ⊢
      have heq0 : xorVec (xorVec (linComb A_part (fun i => ψ_sub.eval z ⟨i.val, by have := i.isLt; omega⟩))
                                 (linComb C_part (fun j => c0 ⟨j.val, by have := j.isLt; omega⟩)))
                         (xorVec (if false then u else zeroVec n) (if false then v else zeroVec n)) =
                  xorVec (linComb A_part (fun i => ψ_sub.eval z ⟨i.val, by have := i.isLt; omega⟩))
                         (linComb C_part (fun j => c0 ⟨j.val, by have := j.isLt; omega⟩)) := by
        simp [xorVec_zero]
      have heq01 : xorVec (xorVec (linComb A_part (fun i => ψ_sub.eval z ⟨i.val, by have := i.isLt; omega⟩))
                                  (linComb C_part (fun j => c0 ⟨j.val, by have := j.isLt; omega⟩)))
                          (xorVec (if false then u else zeroVec n) (if true then v else zeroVec n)) =
                   xorVec (xorVec (linComb A_part (fun i => ψ_sub.eval z ⟨i.val, by have := i.isLt; omega⟩))
                                  (linComb C_part (fun j => c0 ⟨j.val, by have := j.isLt; omega⟩))) v := by
        simp [zero_xorVec]
      have heq10 : xorVec (xorVec (linComb A_part (fun i => ψ_sub.eval z ⟨i.val, by have := i.isLt; omega⟩))
                                  (linComb C_part (fun j => c0 ⟨j.val, by have := j.isLt; omega⟩)))
                          (xorVec (if true then u else zeroVec n) (if false then v else zeroVec n)) =
                   xorVec (xorVec (linComb A_part (fun i => ψ_sub.eval z ⟨i.val, by have := i.isLt; omega⟩))
                                  (linComb C_part (fun j => c0 ⟨j.val, by have := j.isLt; omega⟩))) u := by
        simp [xorVec_zero]
      have heq11 : xorVec (xorVec (linComb A_part (fun i => ψ_sub.eval z ⟨i.val, by have := i.isLt; omega⟩))
                                  (linComb C_part (fun j => c0 ⟨j.val, by have := j.isLt; omega⟩)))
                          (xorVec (if true then u else zeroVec n) (if true then v else zeroVec n)) =
                   xorVec (xorVec (xorVec (linComb A_part (fun i => ψ_sub.eval z ⟨i.val, by have := i.isLt; omega⟩))
                                          (linComb C_part (fun j => c0 ⟨j.val, by have := j.isLt; omega⟩))) u) v := by
        simp [xorVec_assoc]
      rw [heq0]
      rw [heq0, heq01, heq10, heq11] at hpar
      exact hpar
    exact ⟨ψ_sub.eval z, hpar_eq, (hψ_sub z).1, (hψ_sub z).2⟩
  -- Step 4: Griesmer lower bound vs `< 1/8` density rules out ALL `m ∈ {2, 3, 4, 5, 6, 7}`!
  have hlb := codim2_blocking_griesmer_lb hm2 (Sc c0) hhit
  have hlt : 8 * (griesmerSum m m + 1) < 2 ^ m := by omega
  refine Classical.byContradiction (fun hnot8 => ?_)
  have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hm_cases with hm | hm | hm | hm | hm | hm <;> rw [hm] at hlt <;> simp [griesmerSum] at hlt

/-- **Pure-Algebraic Slope-Two `R_3` Impossibility for All `n ≤ 10` (`no_R3_le_ten`):**
    No Boolean function on `5 ≤ n ≤ 10` variables satisfies `R_3(f)` (zero computer search). -/
theorem no_R3_le_ten {n : Nat} (hn5 : 5 ≤ n) (hn10 : n ≤ 10)
    (f : (Fin n → Bool) → Bool) : ¬ R_t 3 f := by
  intro hR
  have h8 := theorem_v18_griesmer_blocking (by omega) (by omega) hR
  omega

end McspLean
