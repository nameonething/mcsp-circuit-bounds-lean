import McspLean.B2Circuit
import McspLean.AffineMaps
import McspLean.LevinHardness
import McspLean.FiniteR0Impossibility
import McspLean.CircuitCounting
import McspLean.LocalReductionBarrier

/-!
# Two-Sided Uniform-Parameter Karp Dichotomy, Linear Hash Compression, & Trivial-Reduction Converse

Zero-dependency Lean 4 formalization completing both sides of the complexity barrier
surrounding Levin's 50-Year Question ("Is Explicit Total $B_2$-MCSP NP-Complete?"):

1. **Exact $\mathbb{F}_2$ Linear Hash Isolation Theorem (`linear_hash_collision_bound`):**
   For any target set `Y ⊆ {0,1}^N` and any `x ∉ Y`, among all `2^(L * N)` Boolean linear
   hash matrices `A : Fin L → (Fin N → Bool)`, the number of matrices where `A x ∈ A(Y)` is
   at most `|Y| * (2^(N - 1))^L` (hence `2^L * badCount ≤ |Y| * totalMatrices`, giving
   one-sided error `≤ 1/4` whenever `4 * |Y| ≤ 2^L`).
2. **Complete Unconditional Uniform-Parameter Karp Dichotomy (`uniform_karp_exact_dichotomy`):**
   For EVERY `UniformParamKarpReduction` `R` from 3-SAT to Exact Total `B₂`-MCSP, every bin
   `(v, m)` (`v ≥ 3, m ≥ 8`), and every target threshold `T`:
   - **Either (A)** the explicit single-formula truth table `R.toTable v m (trivUnsat3CNF v m)`
     (and every combined family `L_R` realizing it) unconditionally requires `> T` gates in `B₂`;
   - **Or (B)** `R.outBudget v m < T`, the entire YES-set of `MCSP[q, s]` has cardinality
     `≤ circuitCountBound q (T - 1)`, and every `L`-bit linear hash with
     `4 * circuitCountBound q (T - 1) ≤ 2^L` yields a one-sided-error `L`-bit compression
     of `(v, m)` 3-SAT (error `0` on SAT, `≤ 1/4` on UNSAT).
   Case (A) is an immediate unfolding of `R.sound` on one UNSAT formula; the mathematical content
   is the counting and hashing bound of Case (B). The complexity-theoretic reading of Case (B)
   (a `coNP ⊆ NP/poly` collapse for sub-cubic `T` via Dell–van Melkebeek) is informal commentary
   and is NOT formalized here.
3. **Trivial Reductions from Deciders (`decidable_3sat_implies_mcsp_karp_complete`,
   `uniformParamKarpReduction_exists`):**
   Any decider for 3-SAT yields a `UniformParamKarpReduction` to Exact Total `B₂`-MCSP with
   constant parameters `(q = 2, s = 0)`. `UniformParamKarpReduction` carries NO efficiency
   constraint, so classically such a reduction always exists (`uniformParamKarpReduction_exists`);
   the Lean statements contain no notion of polynomial time. The familiar remark "`P = NP` makes
   MCSP NP-complete, so refuting its NP-completeness would separate `P` from `NP`" is the informal
   specialisation to polynomial-time deciders and is NOT formalized here.
-/

namespace McspLean

/-! ### Part 1: Exact `𝔽₂` Linear Hash Collision Counting -/

/-- `𝔽₂` inner product of two length-`N` Boolean vectors. -/
def dotVec {N : Nat} (r x : Fin N → Bool) : Bool :=
  listXor (List.finRange N) (fun i => r i && x i)

theorem dotVec_xor_right {N : Nat} (r x y : Fin N → Bool) :
    dotVec r (xorVec x y) = (dotVec r x ^^ dotVec r y) := by
  unfold dotVec xorVec
  have hfn : (fun i : Fin N => r i && (x i ^^ y i)) =
             (fun i : Fin N => (r i && x i) ^^ (r i && y i)) := by
    funext i; cases r i <;> cases x i <;> cases y i <;> rfl
  rw [hfn, listXor_xor]

theorem dotVec_flipCoord {N : Nat} (r d : Fin N → Bool) (i0 : Fin N) (hd : d i0 = true) :
    dotVec (flipCoord r i0) d = !(dotVec r d) := by
  unfold dotVec
  have hgen : ∀ l : List (Fin N), l.Nodup → i0 ∈ l →
      listXor l (fun i => flipCoord r i0 i && d i) = !(listXor l (fun i => r i && d i)) := by
    intro l hnd hi0
    induction l with
    | nil => simp at hi0
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      rw [listXor_cons, listXor_cons]
      rcases List.mem_cons.mp hi0 with rfl | htl
      · have hrest : listXor tl (fun i => flipCoord r i0 i && d i) = listXor tl (fun i => r i && d i) := by
          have hcongr : ∀ ls : List (Fin N), i0 ∉ ls →
              listXor ls (fun i => flipCoord r i0 i && d i) = listXor ls (fun i => r i && d i) := by
            intro ls hno; induction ls with
            | nil => rfl
            | cons b bs ihb =>
              simp only [List.mem_cons, not_or] at hno
              rw [listXor_cons, listXor_cons, ihb hno.2]
              have hbi : b ≠ i0 := fun h => hno.1 h.symm
              simp [flipCoord, setCoord, hbi]
          exact hcongr tl hnd.1
        rw [hrest]
        simp only [flipCoord, setCoord, ↓reduceIte, hd, Bool.and_true]
        cases r i0 <;> cases listXor tl (fun i => r i && d i) <;> rfl
      · have hai : a ≠ i0 := fun h => hnd.1 (h ▸ htl)
        rw [ih hnd.2 htl]
        simp only [flipCoord, setCoord, hai, ↓reduceIte]
        cases (r a && d a) <;> cases listXor tl (fun i => r i && d i) <;> rfl
  exact hgen (List.finRange N) (List.nodup_finRange N) (List.mem_finRange i0)

/-- For any two distinct `x ≠ y : Fin N → Bool`, exactly `2^(N - 1)` vectors `r` satisfy
    `dotVec r x = dotVec r y`. -/
theorem dotVec_eq_count {N : Nat} (x y : Fin N → Bool) (hxy : x ≠ y) :
    ((allAssignments N).filter (fun r => dotVec r x == dotVec r y)).length = 2 ^ (N - 1) := by
  let d := xorVec x y
  have hd_ne0 : d ≠ zeroVec N := fun h => hxy ((xorVec_eq_zero_iff x y).mp h)
  have hex_i0 : ∃ i0 : Fin N, d i0 = true := Classical.byContradiction (fun hno =>
    hd_ne0 (funext (fun i => by
      cases hdi : d i
      · rfl
      · exact absurd ⟨i, hdi⟩ hno)))
  rcases hex_i0 with ⟨i0, hdi0⟩
  have hN_pos : 1 ≤ N := by have := i0.isLt; omega
  have hpred_eq : ∀ r : Fin N → Bool, (dotVec r x == dotVec r y) = !(dotVec r d) := by
    intro r
    have h1 := dotVec_xor_right r x y
    change (dotVec r x == dotVec r y) = !(dotVec r (xorVec x y))
    rw [h1]
    cases dotVec r x <;> cases dotVec r y <;> rfl
  have hfilt_eq : (allAssignments N).filter (fun r => dotVec r x == dotVec r y) =
                  (allAssignments N).filter (fun r => !(dotVec r d)) := by
    congr 1; funext r; exact hpred_eq r
  rw [hfilt_eq]
  let U := allAssignments N
  have hU_nd : U.Nodup := nodup_allAssignments N
  let Uf := U.map (fun r => flipCoord r i0)
  have hUf_nd : Uf.Nodup := by
    have hgen : ∀ ls : List (Fin N → Bool), ls.Nodup → (ls.map (fun r => flipCoord r i0)).Nodup := by
      intro ls hls; induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hls
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨fun ⟨w, hw, heq⟩ => hls.1 (?_), ih hls.2⟩
        have : w = a := by
          have := congrArg (fun z => flipCoord z i0) heq
          simpa [flipCoord_inv] using this
        exact this ▸ hw
    exact hgen U hU_nd
  have hUf_eq : ∀ r, r ∈ U ↔ r ∈ Uf := fun r => by
    simp only [Uf, List.mem_map]
    exact ⟨fun _ => ⟨flipCoord r i0, mem_allAssignments N _, flipCoord_inv r i0⟩,
           fun _ => mem_allAssignments N r⟩
  have hlen_eq := filter_length_eq_of_nodup_equiv (fun r => !(dotVec r d)) U Uf hU_nd hUf_nd hUf_eq
  have hmap_f : ∀ ls : List (Fin N → Bool),
      ((ls.map (fun r => flipCoord r i0)).filter (fun r => !(dotVec r d))).length =
      (ls.filter (fun r => dotVec r d)).length := by
    intro ls; induction ls with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons, dotVec_flipCoord a d i0 hdi0, Bool.not_not]
      cases dotVec a d <;> simp [ih]
  rw [hmap_f U] at hlen_eq
  have hsum : ∀ ls : List (Fin N → Bool),
      (ls.filter (fun r => !(dotVec r d))).length + (ls.filter (fun r => dotVec r d)).length = ls.length := by
    intro ls; induction ls with
    | nil => rfl
    | cons a tl ih => simp only [List.filter_cons, List.length_cons]; cases dotVec a d <;> simp <;> omega
  have htot := hsum U
  rw [allAssignments_length N] at htot
  have hpow2 : 2 ^ N = 2 * 2 ^ (N - 1) := by
    have : N = (N - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    omega
  dsimp only [U] at hlen_eq htot
  omega

/-- Apply an `L × N` Boolean linear hash matrix `A` to input vector `x`. -/
def applyHash {L N : Nat} (A : Fin L → (Fin N → Bool)) (x : Fin N → Bool) : Fin L → Bool :=
  fun row => dotVec (A row) x

/-- Complete enumeration of all `2^(L * N)` Boolean linear hash matrices `Fin L → (Fin N → Bool)`. -/
def allHashMatrices : (L N : Nat) → List (Fin L → (Fin N → Bool))
  | 0, _ => [fun i => Fin.elim0 i]
  | L + 1, N =>
    (allHashMatrices L N).flatMap (fun A =>
      (allAssignments N).map (fun r row =>
        if h : row.val < L then A ⟨row.val, h⟩ else r))

theorem length_allHashMatrices (L N : Nat) : (allHashMatrices L N).length = 2 ^ (L * N) := by
  induction L with
  | zero => simp [allHashMatrices]
  | succ L ih =>
    unfold allHashMatrices
    rw [length_flatMap_const (allHashMatrices L N) _ (2 ^ N), ih]
    · rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul]
    · intro A _; rw [List.length_map, allAssignments_length]

/-- Exact collision count for a single pair `x ≠ y` across all `L × N` linear hashes:
    `(2^(N - 1))^L`. -/
theorem linear_hash_pair_collisions (L N : Nat) (x y : Fin N → Bool) (hxy : x ≠ y) :
    ((allHashMatrices L N).filter (fun A => applyHash A x == applyHash A y)).length =
      (2 ^ (N - 1)) ^ L := by
  induction L with
  | zero =>
    unfold allHashMatrices
    simp only [List.filter_cons, List.filter_nil, Nat.pow_zero]
    have heq : applyHash (fun i : Fin 0 => Fin.elim0 i) x = applyHash (fun i : Fin 0 => Fin.elim0 i) y := by
      funext i; exact Fin.elim0 i
    simp [heq]
  | succ L ih =>
    unfold allHashMatrices
    have hsplit : ∀ (As : List (Fin L → (Fin N → Bool))),
        ((As.flatMap (fun A => (allAssignments N).map (fun r (row : Fin (L + 1)) =>
          if h : row.val < L then A ⟨row.val, h⟩ else r))).filter
          (fun M => applyHash M x == applyHash M y)).length =
        (As.filter (fun A => applyHash A x == applyHash A y)).length *
          ((allAssignments N).filter (fun r => dotVec r x == dotVec r y)).length := by
      intro As
      induction As with
      | nil => simp
      | cons A rest ihr =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, ihr, List.filter_cons]
        have hmap_filt : ∀ (rs : List (Fin N → Bool)),
            ((rs.map (fun r (row : Fin (L + 1)) => if h : row.val < L then A ⟨row.val, h⟩ else r)).filter
              (fun M => applyHash M x == applyHash M y)).length =
            if applyHash A x == applyHash A y then
              (rs.filter (fun r => dotVec r x == dotVec r y)).length
            else 0 := by
          intro rs
          induction rs with
          | nil => simp
          | cons r rtl ihrs =>
            simp only [List.map_cons, List.filter_cons]
            have hpred : (applyHash (fun row : Fin (L + 1) => if h : row.val < L then A ⟨row.val, h⟩ else r) x ==
                          applyHash (fun row : Fin (L + 1) => if h : row.val < L then A ⟨row.val, h⟩ else r) y) =
                         ((applyHash A x == applyHash A y) && (dotVec r x == dotVec r y)) := by
              have hiff :
                  (applyHash (fun row : Fin (L + 1) => if h : row.val < L then A ⟨row.val, h⟩ else r) x =
                   applyHash (fun row : Fin (L + 1) => if h : row.val < L then A ⟨row.val, h⟩ else r) y) ↔
                  (applyHash A x = applyHash A y ∧ dotVec r x = dotVec r y) := by
                constructor
                · intro h
                  refine ⟨funext (fun row => ?_), ?_⟩
                  · have hrow := congrFun h ⟨row.val, by omega⟩
                    simpa [applyHash, row.isLt] using hrow
                  · have hlast := congrFun h ⟨L, by omega⟩
                    simpa [applyHash] using hlast
                · rintro ⟨hA, hr⟩
                  funext row
                  unfold applyHash
                  by_cases hlt : row.val < L
                  · simp only [hlt, ↓reduceDIte]; exact congrFun hA ⟨row.val, hlt⟩
                  · simp only [hlt, ↓reduceDIte]; exact hr
              cases h1 : (applyHash (fun row : Fin (L + 1) => if h : row.val < L then A ⟨row.val, h⟩ else r) x ==
                          applyHash (fun row : Fin (L + 1) => if h : row.val < L then A ⟨row.val, h⟩ else r) y) <;>
                cases h2 : (applyHash A x == applyHash A y) <;>
                cases h3 : (dotVec r x == dotVec r y) <;>
                simp only [Bool.and_false, Bool.and_true] at *
              all_goals try rfl
              all_goals exfalso
              · have := hiff.mpr ⟨eq_of_beq h2, eq_of_beq h3⟩
                rw [this, beq_self_eq_true] at h1; cases h1
              · have ⟨hA, _⟩ := hiff.mp (eq_of_beq h1)
                rw [hA, beq_self_eq_true] at h2; cases h2
              · have ⟨hA, _⟩ := hiff.mp (eq_of_beq h1)
                rw [hA, beq_self_eq_true] at h2; cases h2
              · have ⟨_, hr⟩ := hiff.mp (eq_of_beq h1)
                rw [hr, beq_self_eq_true] at h3; cases h3
            rw [hpred]
            cases hA : (applyHash A x == applyHash A y) <;> cases (dotVec r x == dotVec r y) <;>
              simp [hA, ihrs] <;> omega
        rw [hmap_filt]
        cases (applyHash A x == applyHash A y) <;> simp [Nat.add_mul] <;> omega
    rw [hsplit (allHashMatrices L N), ih, dotVec_eq_count x y hxy, Nat.pow_succ]

/-- **Universal Linear Hash Isolation Theorem (`linear_hash_collision_bound`):**
    For any `Y : List (Fin N → Bool)` (`1 ≤ N`) and any `x ∉ Y`, the number of `L × N` Boolean
    linear hash matrices `A` for which `A x ∈ A(Y)` satisfies
    `2^L * badCount ≤ Y.length * (allHashMatrices L N).length`. -/
theorem linear_hash_collision_bound {L N : Nat} (hN : 1 ≤ N)
    (Y : List (Fin N → Bool)) (x : Fin N → Bool) (hx : x ∉ Y) :
    2 ^ L * ((allHashMatrices L N).filter (fun A => Y.any (fun y => applyHash A x == applyHash A y))).length ≤
      Y.length * (allHashMatrices L N).length := by
  have hunion : ∀ (ys : List (Fin N → Bool)), x ∉ ys →
      ((allHashMatrices L N).filter (fun A => ys.any (fun y => applyHash A x == applyHash A y))).length ≤
        ys.length * (2 ^ (N - 1)) ^ L := by
    intro ys hnot
    induction ys with
    | nil =>
      simp only [List.any_nil, List.length_nil, Nat.zero_mul]
      have h0 : ∀ l : List (Fin L → (Fin N → Bool)), (l.filter (fun _ => false)).length = 0 := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
      rw [h0]; exact Nat.le_refl 0
    | cons y rest ih =>
      simp only [List.mem_cons, not_or] at hnot
      have hsub : ∀ (Ms : List (Fin L → (Fin N → Bool))) (p q : (Fin L → (Fin N → Bool)) → Bool),
          (Ms.filter (fun A => p A || q A)).length ≤ (Ms.filter p).length + (Ms.filter q).length := by
        intro Ms p q; induction Ms with
        | nil => simp
        | cons M tl ihm =>
          simp only [List.filter_cons]; cases p M <;> cases q M <;> simp <;> omega
      have h1 := hsub (allHashMatrices L N) (fun A => applyHash A x == applyHash A y)
        (fun A => rest.any (fun z => applyHash A x == applyHash A z))
      have hpair := linear_hash_pair_collisions L N x y hnot.1
      have hrec := ih hnot.2
      simp only [List.any_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have h1 := hunion Y hx
  have hmul := Nat.mul_le_mul_left (2 ^ L) h1
  have hrhs : 2 ^ L * (Y.length * (2 ^ (N - 1)) ^ L) = Y.length * (allHashMatrices L N).length := by
    rw [length_allHashMatrices]
    have hpow : 2 ^ L * (2 ^ (N - 1)) ^ L = 2 ^ (L * N) := by
      rw [← Nat.mul_pow]
      have h2N : 2 * 2 ^ (N - 1) = 2 ^ N := by
        have : N = (N - 1) + 1 := by omega
        conv => rhs; rw [this, Nat.pow_succ]
        omega
      rw [h2N, ← Nat.pow_mul, Nat.mul_comm]
    calc 2 ^ L * (Y.length * (2 ^ (N - 1)) ^ L)
        = Y.length * (2 ^ L * (2 ^ (N - 1)) ^ L) := by simp only [Nat.mul_left_comm]
      _ = Y.length * 2 ^ (L * N) := by rw [hpow]
  omega

/-! ### Part 2: Complete Unconditional Uniform-Parameter Karp Dichotomy -/

/-- Pack a `q`-input Boolean truth table `f` into its canonical bitvector of length `2^q`. -/
def packTable {q : Nat} (f : (Fin q → Bool) → Bool) : Fin (2 ^ q) → Bool :=
  fun idx => f ((allAssignments q)[idx.val]'(by rw [allAssignments_length]; exact idx.isLt))

theorem packTable_inj {q : Nat} {f g : (Fin q → Bool) → Bool} (h : packTable f = packTable g) :
    f = g := by
  funext x
  have hx : x ∈ allAssignments q := mem_allAssignments q x
  rcases List.getElem_of_mem hx with ⟨k, hk, hget⟩
  have hk_lt : k < 2 ^ q := by rw [← allAssignments_length q]; exact hk
  have hpk := congrFun h ⟨k, hk_lt⟩
  unfold packTable at hpk
  simpa [hget] using hpk

/-- Exact YES-set of `MCSP[q, s]` as a duplicate-free list of truth tables. -/
def mcspYesSet (q s : Nat) : List ((Fin q → Bool) → Bool) :=
  (allBoolFuns q).filter (decideMCSP q s)

theorem mem_mcspYesSet_iff (q s : Nat) (f : (Fin q → Bool) → Bool) :
    f ∈ mcspYesSet q s ↔ Circuit.SizeLe f s := by
  unfold mcspYesSet
  simp only [List.mem_filter, mem_allBoolFuns, true_and, decideMCSP_eq_true_iff]

theorem length_mcspYesSet_le (q s : Nat) :
    (mcspYesSet q s).length ≤ circuitCountBound q s := by
  apply card_sizeLe_funcs_le (mcspYesSet q s)
  · exact nodup_filter_gen _ (allBoolFuns q) (nodup_allBoolFuns q)
  · intro f hf; exact (mem_mcspYesSet_iff q s f).mp hf

/-- **Complete Unconditional Uniform-Parameter Karp Dichotomy (`uniform_karp_exact_dichotomy`):**
    For EVERY uniform-parameter exact Karp reduction `R` from 3-SAT to Exact Total `B₂`-MCSP,
    every bin `(v, m)` (`3 ≤ v`, `8 ≤ m`), and every target threshold `T ≥ 1`:
    - **Case A (`T ≤ R.outBudget v m`):** The single explicit UNSAT truth table
      `f_triv := R.toTable v m (trivUnsat3CNF v m hv)` — and every combined family `L_R`
      realizing it via `fixPrefix` — unconditionally satisfies `Circuit.SizeGe · (T + 1)`.
    - **Case B (`R.outBudget v m < T`):** The entire YES-set `Y := mcspYesSet q s` has
      cardinality `≤ circuitCountBound q (T - 1)`, every SAT `(v, m)` 3-CNF hashes into `A(Y)`
      with probability `1`, and for every UNSAT `(v, m)` 3-CNF and every hash length `L` with
      `4 * circuitCountBound q (T - 1) ≤ 2^L`, at most `1/4` of all `L`-bit linear hashes
      collide with `A(Y)` (`4 * badCount ≤ totalMatrices`).

    **Scope:** Case A is a direct unfolding of `R.sound` on the fixed UNSAT formula
    `trivUnsat3CNF` (see `uniform_param_karp_forces_explicit_lower_bound`); the substantive part
    is Case B. `R` ranges over ALL exact reductions with `(v, m)`-uniform parameters, with no
    efficiency constraint (`uniformParamKarpReduction_exists`). -/
theorem uniform_karp_exact_dichotomy
    (R : UniformParamKarpReduction) (v m T : Nat) (hv : 3 ≤ v) (hm : 8 ≤ m) (hT_pos : 1 ≤ T) :
    let q := R.outArity v m
    let s := R.outBudget v m
    let f_triv := R.toTable v m (trivUnsat3CNF v m hv)
    let Y := mcspYesSet q s
    (Circuit.SizeGe f_triv (T + 1) ∧
      ∀ (r : Nat) (pref : Fin r → Bool) (L_R : (Fin (r + q) → Bool) → Bool),
        fixPrefix pref L_R = f_triv → Circuit.SizeGe L_R (T + 1)) ∨
    (s < T ∧
      Y.length ≤ circuitCountBound q (T - 1) ∧
      (∀ φ : DCNF v 3, φ.length = m → IsSatDCNF φ → R.toTable v m φ ∈ Y) ∧
      (∀ φ : DCNF v 3, φ.length = m → ¬ IsSatDCNF φ →
        ∀ L : Nat, 4 * circuitCountBound q (T - 1) ≤ 2 ^ L →
          4 * ((allHashMatrices L (2 ^ q)).filter (fun A =>
            (Y.map packTable).any (fun y => applyHash A (packTable (R.toTable v m φ)) == applyHash A y))).length ≤
          (allHashMatrices L (2 ^ q)).length)) := by
  intro q s f_triv Y
  by_cases hcmp : T ≤ s
  · left
    exact uniform_param_karp_forces_explicit_lower_bound R v m T hv hm hcmp
  · right
    have hs_lt : s < T := by omega
    have hY_le : Y.length ≤ circuitCountBound q (T - 1) :=
      Nat.le_trans (length_mcspYesSet_le q s) (circuitCountBound_mono_s (by omega))
    refine ⟨hs_lt, hY_le, ?_, ?_⟩
    · intro φ hlen hsat
      exact (mem_mcspYesSet_iff q s (R.toTable v m φ)).mpr ((R.sound v m φ hlen).mp hsat)
    · intro φ hlen hunsat L hL
      have hnotY : packTable (R.toTable v m φ) ∉ Y.map packTable := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨g, hgY, hpg⟩
        have hgf : g = R.toTable v m φ := packTable_inj hpg
        have hle : Circuit.SizeLe (R.toTable v m φ) s := hgf ▸ (mem_mcspYesSet_iff q s g).mp hgY
        exact hunsat ((R.sound v m φ hlen).mpr hle)
      have h2q_pos : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
      have hcol := linear_hash_collision_bound (L := L) h2q_pos (Y.map packTable)
        (packTable (R.toTable v m φ)) hnotY
      rw [List.length_map] at hcol
      -- `4 * circuitCountBound q (T - 1) ≤ 2^L` and `2^L * bad ≤ Y.length * total ≤ bound * total`!
      let bad := ((allHashMatrices L (2 ^ q)).filter (fun A =>
        (Y.map packTable).any (fun y => applyHash A (packTable (R.toTable v m φ)) == applyHash A y))).length
      let tot := (allHashMatrices L (2 ^ q)).length
      have h1 : 4 * circuitCountBound q (T - 1) * bad ≤ 2 ^ L * bad :=
        Nat.mul_le_mul_right bad hL
      have h2 : 2 ^ L * bad ≤ circuitCountBound q (T - 1) * tot :=
        Nat.le_trans hcol (Nat.mul_le_mul_right tot hY_le)
      have h3 : 4 * bad * circuitCountBound q (T - 1) ≤ tot * circuitCountBound q (T - 1) := by
        have ha : 4 * circuitCountBound q (T - 1) * bad = 4 * bad * circuitCountBound q (T - 1) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hb : circuitCountBound q (T - 1) * tot = tot * circuitCountBound q (T - 1) := Nat.mul_comm _ _
        omega
      have hbound_pos : 0 < circuitCountBound q (T - 1) := by
        unfold circuitCountBound
        have hbase_pos : 0 < 16 * (q + (T - 1)) ^ 2 := by
          have hq1 := R.arity_pos v m
          have : 1 ≤ (q + (T - 1)) ^ 2 := Nat.one_le_pow 2 (q + (T - 1)) (by omega)
          omega
        exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.pow_pos hbase_pos))
      exact Nat.le_of_mul_le_mul_right h3 hbound_pos

/-! ### Part 3: Trivial Reductions from Deciders (Informal `P = NP` Converse) -/

/-- Canonical YES instance of `B₂`-MCSP (`q = 2, s = 0`): constant `false`. -/
def yesTable2 : (Fin 2 → Bool) → Bool := fun _ => false

/-- Canonical NO instance of `B₂`-MCSP (`q = 2, s = 0`): 2-input XOR `x₀ ⊕ x₁`. -/
def noTable2 : (Fin 2 → Bool) → Bool := fun x => x ⟨0, by omega⟩ ^^ x ⟨1, by omega⟩

theorem yesTable2_sizeLe_zero : Circuit.SizeLe yesTable2 0 :=
  ⟨0, Nat.le_refl 0, ⟨fun k => Fin.elim0 k, OutRef.const false⟩, fun _ => rfl⟩

theorem noTable2_sizeGe_one : Circuit.SizeGe noTable2 1 := by
  intro g c hcomp
  cases g with
  | succ _ => omega
  | zero =>
    exfalso
    cases hout : c.out with
    | const b =>
      have h00 := hcomp (fun _ => false)
      have h01 := hcomp (fun i => i.val == 1)
      simp only [Circuit.eval, hout, noTable2] at h00 h01
      cases b <;> simp at h00 h01
    | wire w neg =>
      have hw : w.val < 2 := by have := w.isLt; omega
      have hcev : ∀ x, noTable2 x = Op2.applyNeg neg (x ⟨w.val, hw⟩) := fun x => by
        rw [← hcomp x]; simp only [Circuit.eval, hout]
        exact congrArg (Op2.applyNeg neg) (Circuit.evalWire_input_of_lt c x w hw)
      have h00 := hcev (fun _ => false)
      have h10 := hcev (fun i => i.val == 0)
      have h01 := hcev (fun i => i.val == 1)
      cases hw0 : w.val with
      | zero =>
        simp [hw0, noTable2] at h00 h01
        rw [h00] at h01; cases h01
      | succ k =>
        have hk : k = 0 := by omega
        subst hk
        simp [hw0, noTable2] at h00 h10
        rw [h00] at h10; cases h10

/-- **Trivial Reduction from a Decider (`decidable_3sat_implies_mcsp_karp_complete`):**
    If `dec` is ANY function deciding 3-SAT, then Exact Total `B₂`-MCSP admits a constant-parameter
    (`q = 2, s = 0`) `UniformParamKarpReduction` from 3-SAT (SAT formulas map to the constant
    table, UNSAT formulas to 2-input XOR).

    **Scope:** this statement has no complexity content. `dec` is an arbitrary function and
    `UniformParamKarpReduction` has no running-time field, so the hypothesis is always satisfiable
    classically (`uniformParamKarpReduction_exists`). Instantiating `dec` with a polynomial-time
    decider gives the standard informal remark that `P = NP` makes MCSP NP-complete under
    polynomial-time reductions; polynomial time is not formalized in this library. -/
theorem decidable_3sat_implies_mcsp_karp_complete
    (dec : ∀ v _m : Nat, DCNF v 3 → Bool)
    (hdec : ∀ v m (φ : DCNF v 3), φ.length = m → (dec v m φ = true ↔ IsSatDCNF φ)) :
    ∃ R : UniformParamKarpReduction,
      (∀ v m, R.outArity v m = 2) ∧ (∀ v m, R.outBudget v m = 0) := by
  let R : UniformParamKarpReduction :=
    { outArity  := fun _ _ => 2
      outBudget := fun _ _ => 0
      arity_pos := fun _ _ => by omega
      toTable   := fun v m φ => if dec v m φ then yesTable2 else noTable2
      sound     := fun v m φ hlen => by
        cases hd : dec v m φ
        · simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hsat; have := (hdec v m φ hlen).mpr hsat; rw [hd] at this; cases this
          · rintro ⟨g, hg0, c, hc⟩
            have hge := noTable2_sizeGe_one g c hc
            omega
        · simp only [↓reduceIte]
          exact ⟨fun _ => yesTable2_sizeLe_zero, fun _ => (hdec v m φ hlen).mp hd⟩ }
  exact ⟨R, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **`UniformParamKarpReduction` Is Unconditionally Inhabited (`uniformParamKarpReduction_exists`):**
    Classically 3-SAT has a decider, so a constant-parameter `UniformParamKarpReduction` exists
    outright. This records inside Lean that the reduction structure imposes no efficiency
    requirement: every theorem in this library that quantifies over `UniformParamKarpReduction`
    is a statement about ALL exact reductions with `(v, m)`-uniform parameters (even uncomputable
    ones), and none of them can by itself single out polynomial-time reductions. -/
theorem uniformParamKarpReduction_exists :
    ∃ R : UniformParamKarpReduction,
      (∀ v m, R.outArity v m = 2) ∧ (∀ v m, R.outBudget v m = 0) := by
  classical
  exact decidable_3sat_implies_mcsp_karp_complete
    (fun _ _ φ => decide (IsSatDCNF φ)) (fun _ _ _ _ => by simp)

end McspLean
