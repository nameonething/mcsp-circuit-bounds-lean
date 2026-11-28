import McspLean.B2Circuit
import McspLean.CircuitCounting
import McspLean.NonLocalDegreeBarrier

/-!
# Unconditional High-Degree & Formula-Dependent Non-Local Barriers via 3-SAT Set Disjointness

Zero-dependency Lean 4 formalization of MCSP v22 §3 (Lemma 3, Theorem 4, Theorem 5, Separated
High-Degree Encoder Exclusion, Cheap-UNSAT Impossibility, and Formula-Dependent Extension):

1. **Exact $\mathbb F_2$ Communication-Matrix Rank & Explicit Tensor Inverse (`rank_disjMat_ge`,
   `hasRankLe_comp_bool`):**
   Models $\mathbb F_2$-rank via outer-product decompositions (`HasRankLe`), proves subadditivity,
   Hadamard-product multiplicativity, and the exact Shannon-expansion rank bound
   `∏_j (1 + r_j)` for any Boolean function of `m` matrices. Uses the explicit 1-line tensor
   inverse `((0, 1), (1, 1))^{\otimes K}` of `DISJ_K = ((1, 1), (1, 0))^{\otimes K}` over
   $\mathbb F_2$ together with `allBoolFuns K ↪ allAssignments r` to prove `2^K ≤ r` with zero
   Gaussian elimination.
2. **Fixed-Count Deduplicated 3-SAT Set-Disjointness Gadget (`disjFormula_length`,
   `disjFormula_nodup`, `disjFormula_all_vars_occur`, `disjFormula_sat_iff`):**
   For every `t ≥ 3`, embeds Set Disjointness on `K = t^3` bits into a single fixed-count
   3-CNF slice on `v = 8 * t - 8` occurring variables and `m = 2 * t^3 + 8 * t - 6` distinct
   clauses (`v22 Lemma 3`).
3. **Unconditional High-Degree Output-Row Rank Tradeoff (`theorem_v22_4_row_rank_prod`,
   `theorem_v22_4_uniform_rank`):**
   For any exact `(q, s)` `B₂`-MCSP reduction on the fixed-count slice (allowing arbitrarily high
   algebraic degree inside `A` and `B`, and arbitrary global dependence), normalized row ranks
   obey `2 ^ (t ^ 3) ≤ ∏_{y ≠ 0} (1 + r_y)`.
4. **Unconditional Mixed-Difference vs. Circuit-Budget Tradeoff (`theorem_v22_5_mixed_diff_budget`,
   `theorem_v22_5_mixed_rank_budget`, `theorem_v22_5_separated_budget`,
   `theorem_v22_5_cheap_unsat_impossible`):**
   Every exact reduction obeys `2 ^ (t ^ 3) - 1 ≤ P * circuitCountBound q s` (and
   `2 ^ (t ^ 3) - 1 ≤ 2 ^ R_mix * circuitCountBound q s`), forcing `s = Ω(v³ / log v)`
   unconditionally for separated high-degree encoders `Z(A, B) = U(A) ⊕ V(B) ⊕ offset` and
   refuting any common threshold whenever `(0^K, 0^K)` has small circuit size.
5. **Unconditional Formula-Dependent Extension (`sizeLe_padTable_iff`,
   `theorem_v22_5_formula_dependent_bound`):**
   Padding tables to `q_star` preserves exact `B₂` complexity; concatenating capped threshold
   values yields `2 ^ (t ^ 3) - 1 ≤ P_aug * (S_max + 1) * circuitCountBound q_star S_max`
   even when both `q(φ)` and `s(φ)` depend arbitrarily on the individual formula.
-/

namespace McspLean

/-! ### 1. Exact $\mathbb F_2$ Matrix Rank, Shannon Composition, & Explicit Tensor Inverse of `DISJ_K` -/

/-- Product of a `Nat`-valued function across a list. -/
def listProd {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x * acc) 1

@[simp] theorem listProd_nil {α : Type} (f : α → Nat) : listProd [] f = 1 := rfl
@[simp] theorem listProd_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    listProd (a :: l) f = f a * listProd l f := rfl

theorem listProd_const {α : Type} (l : List α) (c : Nat) :
    listProd l (fun _ => c) = c ^ l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [listProd_cons, List.length_cons, ih, Nat.pow_succ, Nat.mul_comm]

theorem listProd_le_of_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    listProd l f ≤ listProd l g := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons a rest ih =>
    simp only [listProd_cons]
    exact Nat.mul_le_mul (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem listProd_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    listProd (l.map g) f = listProd l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, listProd_cons, ih]

theorem xorOver_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Bool) :
    xorOver la (fun a => xorOver lb (fun b => f a b)) =
    xorOver lb (fun b => xorOver la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [xorOver_nil]
    symm; exact xorOver_false lb _ (fun _ _ => rfl)
  | cons a rest ih =>
    simp only [xorOver_cons, ih, xorOver_xor]

theorem xorOver_and_left {α : Type} (l : List α) (c : Bool) (f : α → Bool) :
    xorOver l (fun x => c && f x) = (c && xorOver l f) := by
  cases c
  · exact xorOver_false l _ (fun _ _ => rfl)
  · exact xorOver_congr l _ _ (fun _ _ => rfl)

theorem xorOver_and_right {α : Type} (l : List α) (f : α → Bool) (c : Bool) :
    xorOver l (fun x => f x && c) = (xorOver l f && c) := by
  cases c
  · simp only [Bool.and_false]; exact xorOver_false l _ (fun _ _ => rfl)
  · simp only [Bool.and_true]

theorem xorOver_map {α β : Type} (l : List α) (g : α → β) (f : β → Bool) :
    xorOver (l.map g) f = xorOver l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, xorOver_cons, ih]

/-- Two `Nodup` lists with identical membership have identical `xorOver`. -/
theorem xorOver_eq_of_nodup_equiv {α : Type} [DecidableEq α]
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2)
    (f : α → Bool) : xorOver l1 f = xorOver l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ =>
      have hb : b ∈ ([] : List α) := (heq b).mpr List.mem_cons_self
      simp at hb
  | cons a rest ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := (heq a).mp List.mem_cons_self
    rcases list_split_mem a l2 ha2 with ⟨lA, lB, rfl⟩
    rw [xorOver_cons, xorOver_split]
    have hnd2 : (lA ++ lB).Nodup := by
      rw [nodup_append_iff] at h2 ⊢
      rw [List.nodup_cons] at h2
      refine ⟨h2.1, h2.2.1.2, ?_⟩
      intro x hxA hxB
      exact h2.2.2 x hxA (List.mem_cons_of_mem a hxB)
    have heq' : ∀ x, x ∈ rest ↔ x ∈ lA ++ lB := by
      intro x
      constructor
      · intro hxr
        have hne : x ≠ a := fun h => h1.1 (h ▸ hxr)
        have hx2 : x ∈ lA ++ a :: lB := (heq x).mp (List.mem_cons_of_mem a hxr)
        rcases List.mem_append.mp hx2 with hxA | hxB
        · exact List.mem_append_left _ hxA
        · rcases List.mem_cons.mp hxB with rfl | hxB'
          · exact absurd rfl hne
          · exact List.mem_append_right _ hxB'
      · intro hxAB
        have hne : x ≠ a := by
          intro h; subst h
          rw [nodup_append_iff] at h2
          rw [List.nodup_cons] at h2
          rcases List.mem_append.mp hxAB with hxA | hxB
          · exact h2.2.2 x hxA List.mem_cons_self
          · exact h2.2.1.1 hxB
        have hx1 : x ∈ a :: rest := (heq x).mpr (by
          rcases List.mem_append.mp hxAB with hxA | hxB
          · exact List.mem_append_left _ hxA
          · exact List.mem_append_right _ (List.mem_cons_of_mem a hxB))
        rcases List.mem_cons.mp hx1 with rfl | hxr
        · exact absurd rfl hne
        · exact hxr
    rw [ih (lA ++ lB) h1.2 hnd2 heq']

/-- Binary matrix `M : α → β → Bool` has $\mathbb F_2$-rank at most `r`. -/
def HasRankLe {α β : Type} (r : Nat) (M : α → β → Bool) : Prop :=
  ∃ (U : Fin r → α → Bool) (V : Fin r → β → Bool),
    ∀ a b, M a b = xorOver (List.finRange r) (fun i => U i a && V i b)

theorem hasRankLe_zero_false {α β : Type} : HasRankLe 0 (fun (_ : α) (_ : β) => false) :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ _ => rfl⟩

theorem hasRankLe_const {α β : Type} (c : Bool) : HasRankLe 1 (fun (_ : α) (_ : β) => c) :=
  ⟨fun _ _ => c, fun _ _ => true, fun _ _ => by cases c <;> rfl⟩

private theorem finRange_add (r1 r2 : Nat) :
    List.finRange (r1 + r2) =
      (List.finRange r1).map (fun i => ⟨i.val, by omega⟩) ++
      (List.finRange r2).map (fun j => ⟨r1 + j.val, by omega⟩) := by
  apply List.ext_getElem
  · simp [List.length_finRange]
  · intro idx h1 h2
    simp only [List.getElem_finRange]
    by_cases hlt : idx < r1
    · rw [List.getElem_append_left (by simp [List.length_finRange]; omega)]
      simp [List.getElem_finRange]
    · rw [List.getElem_append_right (by simp [List.length_finRange]; omega)]
      apply Fin.ext
      simp [List.getElem_finRange]
      omega

/-- Subadditivity of $\mathbb F_2$-rank under matrix XOR. -/
theorem hasRankLe_xor {α β : Type} {r1 r2 : Nat} {M1 M2 : α → β → Bool}
    (h1 : HasRankLe r1 M1) (h2 : HasRankLe r2 M2) :
    HasRankLe (r1 + r2) (fun a b => M1 a b ^^ M2 a b) := by
  rcases h1 with ⟨U1, V1, hM1⟩
  rcases h2 with ⟨U2, V2, hM2⟩
  let U : Fin (r1 + r2) → α → Bool := fun i a =>
    if h : i.val < r1 then U1 ⟨i.val, h⟩ a else U2 ⟨i.val - r1, by omega⟩ a
  let V : Fin (r1 + r2) → β → Bool := fun i b =>
    if h : i.val < r1 then V1 ⟨i.val, h⟩ b else V2 ⟨i.val - r1, by omega⟩ b
  refine ⟨U, V, fun a b => ?_⟩
  dsimp only
  rw [finRange_add, xorOver_append, xorOver_map, xorOver_map, hM1 a b, hM2 a b]
  have hp1 : xorOver (List.finRange r1) (fun i => U ⟨i.val, by omega⟩ a && V ⟨i.val, by omega⟩ b) =
      xorOver (List.finRange r1) (fun i => U1 i a && V1 i b) := by
    apply xorOver_congr; intro i _
    simp only [U, V, i.isLt, ↓reduceDIte]
  have hp2 : xorOver (List.finRange r2) (fun j => U ⟨r1 + j.val, by omega⟩ a && V ⟨r1 + j.val, by omega⟩ b) =
      xorOver (List.finRange r2) (fun j => U2 j a && V2 j b) := by
    apply xorOver_congr; intro j _
    have hge : ¬ (r1 + j.val < r1) := by omega
    simp only [U, V, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [hp1, hp2]

/-- Entrywise (Hadamard) product rank bound: `rank(M1 ∘ M2) ≤ r1 * r2`. -/
theorem hasRankLe_and {α β : Type} {r1 r2 : Nat} {M1 M2 : α → β → Bool}
    (h1 : HasRankLe r1 M1) (h2 : HasRankLe r2 M2) :
    HasRankLe (r1 * r2) (fun a b => M1 a b && M2 a b) := by
  rcases h1 with ⟨U1, V1, hM1⟩
  induction r1 generalizing M1 with
  | zero =>
    have hzero : (fun a b => M1 a b && M2 a b) = (fun _ _ => false) := by
      funext a b; rw [hM1 a b]; rfl
    rw [Nat.zero_mul, hzero]; exact hasRankLe_zero_false
  | succ k ih =>
    let U1' : Fin k → α → Bool := fun i => U1 i.succ
    let V1' : Fin k → β → Bool := fun i => V1 i.succ
    let M1' : α → β → Bool := fun a b => xorOver (List.finRange k) (fun i => U1' i a && V1' i b)
    have hsplit : ∀ a b, M1 a b = ((U1 0 a && V1 0 b) ^^ M1' a b) := by
      intro a b
      rw [hM1 a b, List.finRange_succ, xorOver_cons, xorOver_map]
    rcases h2 with ⟨U2, V2, hM2⟩
    have hhead : HasRankLe r2 (fun a b => (U1 0 a && V1 0 b) && M2 a b) := by
      refine ⟨fun j a => U1 0 a && U2 j a, fun j b => V1 0 b && V2 j b, fun a b => ?_⟩
      dsimp only
      rw [hM2 a b, ← xorOver_and_left]
      apply xorOver_congr; intro j _
      cases U1 0 a <;> cases V1 0 b <;> cases U2 j a <;> cases V2 j b <;> rfl
    have htail : HasRankLe (k * r2) (fun a b => M1' a b && M2 a b) :=
      ih U1' V1' (fun _ _ => rfl)
    have hsum := hasRankLe_xor hhead htail
    have hmul : r2 + k * r2 = (k + 1) * r2 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul] at hsum
    have heq : (fun a b => ((U1 0 a && V1 0 b) && M2 a b) ^^ (M1' a b && M2 a b)) =
        (fun a b => M1 a b && M2 a b) := by
      funext a b; rw [hsplit a b]
      cases U1 0 a && V1 0 b <;> cases M1' a b <;> cases M2 a b <;> rfl
    rwa [heq] at hsum

/-- **Exact Shannon-Expansion Rank Bound for Arbitrary Boolean Functions of `m` Matrices:**
    For any `Δ : (Fin m → Bool) → Bool` and any `m` matrices `Z j` of rank `≤ R j`,
    `Δ(Z_0, ..., Z_{m-1})` has $\mathbb F_2$-rank at most `∏_{j < m} (1 + R j)`. -/
theorem hasRankLe_comp_bool {α β : Type} :
    ∀ (m : Nat) (Z : Fin m → α → β → Bool) (R : Fin m → Nat)
      (_hZ : ∀ j, HasRankLe (R j) (Z j)) (Δ : (Fin m → Bool) → Bool),
      HasRankLe (listProd (List.finRange m) (fun j => 1 + R j))
        (fun a b => Δ (fun j => Z j a b))
  | 0, Z, _, _, Δ => by
    have hconst : (fun a b => Δ (fun j => Z j a b)) = (fun _ _ => Δ Fin.elim0) := by
      funext a b; congr 1; funext j; exact Fin.elim0 j
    rw [hconst]; exact hasRankLe_const (Δ Fin.elim0)
  | m + 1, Z, R, hZ, Δ => by
    let Z' : Fin m → α → β → Bool := fun j => Z j.succ
    let R' : Fin m → Nat := fun j => R j.succ
    let P := listProd (List.finRange m) (fun j => 1 + R' j)
    let Δ0 : (Fin m → Bool) → Bool := fun z => Δ (Fin.cases false z)
    let Δ1 : (Fin m → Bool) → Bool := fun z => Δ (Fin.cases true z)
    have h0 : HasRankLe P (fun a b => Δ0 (fun j => Z' j a b)) :=
      hasRankLe_comp_bool m Z' R' (fun j => hZ j.succ) Δ0
    have hdiff : HasRankLe P (fun a b => (Δ0 (fun j => Z' j a b)) ^^ (Δ1 (fun j => Z' j a b))) :=
      hasRankLe_comp_bool m Z' R' (fun j => hZ j.succ) (fun z => Δ0 z ^^ Δ1 z)
    have hprod : HasRankLe (R 0 * P)
        (fun a b => Z 0 a b && ((Δ0 (fun j => Z' j a b)) ^^ (Δ1 (fun j => Z' j a b)))) :=
      hasRankLe_and (hZ 0) hdiff
    have hsum := hasRankLe_xor h0 hprod
    have hsz : P + R 0 * P = listProd (List.finRange (m + 1)) (fun j => 1 + R j) := by
      rw [List.finRange_succ, listProd_cons, listProd_map]
      have hmap : listProd (List.finRange m) (fun j => 1 + R j.succ) = P := rfl
      rw [hmap, Nat.add_mul, Nat.one_mul]
    rw [hsz] at hsum
    have heq : (fun a b => Δ0 (fun j => Z' j a b) ^^
        (Z 0 a b && (Δ0 (fun j => Z' j a b) ^^ Δ1 (fun j => Z' j a b)))) =
        (fun a b => Δ (fun j => Z j a b)) := by
      funext a b
      have hvec : (fun j : Fin (m + 1) => Z j a b) = Fin.cases (Z 0 a b) (fun j => Z' j a b) := by
        funext j; cases j using Fin.cases <;> rfl
      rw [hvec]
      cases hz : Z 0 a b
      · simp [Δ0]
      · simp only [Bool.true_and, Δ0, Δ1]
        cases Δ (Fin.cases false fun j => Z' j a b) <;>
          cases Δ (Fin.cases true fun j => Z' j a b) <;> rfl
    rwa [heq] at hsum

/-- Set-Disjointness matrix on `K` bits: `true` iff `A` and `B` have no common `1`. -/
def disjMat (K : Nat) (A B : Fin K → Bool) : Bool :=
  (List.finRange K).all (fun h => !(A h && B h))

/-- Explicit $\mathbb F_2$ tensor inverse of `disjMat K`: `((0, 1), (1, 1))^{\otimes K}`. -/
def disjInv (K : Nat) (B C : Fin K → Bool) : Bool :=
  (List.finRange K).all (fun h => B h || C h)

/-- Matrix product `disjMat K * disjInv K = I_{2^K}` over $\mathbb F_2$. -/
theorem disjMat_mul_disjInv (K : Nat) (A C : Fin K → Bool) :
    xorOver (allAssignments K) (fun B => disjMat K A B && disjInv K B C) = decide (A = C) := by
  induction K with
  | zero =>
    have hAC : A = C := funext (fun j => Fin.elim0 j)
    have hall : allAssignments 0 = [Fin.elim0] := by
      have hlen := allAssignments_length 0
      cases h : allAssignments 0 with
      | nil => simp [h] at hlen
      | cons x rest =>
        cases rest with
        | nil =>
          have hx : x = Fin.elim0 := funext (fun j => Fin.elim0 j)
          rw [hx]
        | cons _ _ => simp [h] at hlen
    rw [hall, hAC]
    simp [disjMat, disjInv]
  | succ k ih =>
    let splitList : List (Fin (k + 1) → Bool) :=
      (allAssignments k).map (fun x => Fin.cases false x) ++
      (allAssignments k).map (fun x => Fin.cases true x)
    have hnd_split : splitList.Nodup := by
      unfold splitList
      rw [nodup_append_iff]
      refine ⟨?_, ?_, ?_⟩
      · apply nodup_map_of_inj _ _ _ (nodup_allAssignments k)
        intro x1 x2 h; funext j
        have := congrFun h j.succ; simpa using this
      · apply nodup_map_of_inj _ _ _ (nodup_allAssignments k)
        intro x1 x2 h; funext j
        have := congrFun h j.succ; simpa using this
      · intro z hz1 hz2
        rcases List.mem_map.mp hz1 with ⟨x1, _, rfl⟩
        rcases List.mem_map.mp hz2 with ⟨x2, _, heq⟩
        have h0 := congrFun heq 0; simp at h0
    have hequiv : ∀ B, B ∈ allAssignments (k + 1) ↔ B ∈ splitList := by
      intro B
      constructor
      · intro _
        have hB : B = Fin.cases (B 0) (fun j => B j.succ) := by
          funext j; cases j using Fin.cases <;> rfl
        cases hb0 : B 0
        · apply List.mem_append_left
          refine List.mem_map.mpr ⟨fun j => B j.succ, mem_allAssignments k _, ?_⟩
          rw [← hb0]; exact hB.symm
        · apply List.mem_append_right
          refine List.mem_map.mpr ⟨fun j => B j.succ, mem_allAssignments k _, ?_⟩
          rw [← hb0]; exact hB.symm
      · intro _; exact mem_allAssignments (k + 1) B
    rw [xorOver_eq_of_nodup_equiv (allAssignments (k + 1)) splitList
        (nodup_allAssignments (k + 1)) hnd_split hequiv]
    unfold splitList
    rw [xorOver_append, xorOver_map, xorOver_map]
    let A' : Fin k → Bool := fun j => A j.succ
    let C' : Fin k → Bool := fun j => C j.succ
    have hstep : ∀ (b0 : Bool) (B' : Fin k → Bool),
        (disjMat (k + 1) A (Fin.cases b0 B') && disjInv (k + 1) (Fin.cases b0 B') C) =
          ((!(A 0 && b0) && (b0 || C 0)) && (disjMat k A' B' && disjInv k B' C')) := by
      intro b0 B'
      unfold disjMat disjInv
      rw [List.finRange_succ, List.all_cons, List.all_cons]
      have h1 : ((List.finRange k).map Fin.succ).all (fun h => !(A h && Fin.cases b0 B' h)) =
          (List.finRange k).all (fun j => !(A' j && B' j)) := by
        induction (List.finRange k) with
        | nil => rfl
        | cons x xs ihx => simp only [List.map_cons, List.all_cons, ihx]; rfl
      have h2 : ((List.finRange k).map Fin.succ).all (fun h => Fin.cases b0 B' h || C h) =
          (List.finRange k).all (fun j => B' j || C' j) := by
        induction (List.finRange k) with
        | nil => rfl
        | cons x xs ihx => simp only [List.map_cons, List.all_cons, ihx]; rfl
      rw [h1, h2]
      simp only [Fin.cases_zero]
      cases !(A 0 && b0) <;> cases (b0 || C 0) <;>
        cases (List.finRange k).all (fun j => !(A' j && B' j)) <;>
        cases (List.finRange k).all (fun j => B' j || C' j) <;> rfl
    have hleft : xorOver (allAssignments k) (fun B' => disjMat (k + 1) A (Fin.cases false B') &&
        disjInv (k + 1) (Fin.cases false B') C) =
        ((!(A 0 && false) && (false || C 0)) && decide (A' = C')) := by
      rw [xorOver_congr _ _ _ (fun B' _ => hstep false B'), xorOver_and_left, ih A' C']
    have hright : xorOver (allAssignments k) (fun B' => disjMat (k + 1) A (Fin.cases true B') &&
        disjInv (k + 1) (Fin.cases true B') C) =
        ((!(A 0 && true) && (true || C 0)) && decide (A' = C')) := by
      rw [xorOver_congr _ _ _ (fun B' _ => hstep true B'), xorOver_and_left, ih A' C']
    rw [hleft, hright]
    have hiff : A = C ↔ (A 0 = C 0 ∧ A' = C') := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩; funext j
        cases j using Fin.cases with
        | zero => exact h0
        | succ i => exact congrFun ht i
    by_cases h0 : A 0 = C 0 <;> by_cases ht : A' = C'
    · have hAC : A = C := hiff.mpr ⟨h0, ht⟩
      rw [decide_eq_true hAC, decide_eq_true ht]
      cases ha0 : A 0 <;> cases hc0 : C 0 <;> simp [ha0, hc0] at h0 ⊢
    · have hne : A ≠ C := fun h => ht (hiff.mp h).2
      rw [decide_eq_false hne, decide_eq_false ht]
      simp
    · have hne : A ≠ C := fun h => h0 (hiff.mp h).1
      rw [decide_eq_false hne, decide_eq_true ht]
      cases ha0 : A 0 <;> cases hc0 : C 0 <;> simp [ha0, hc0] at h0 ⊢
    · have hne : A ≠ C := fun h => h0 (hiff.mp h).1
      rw [decide_eq_false hne, decide_eq_false ht]
      simp

/-- **Identity-Matrix Rank Lower Bound via Pigeonhole (`allBoolFuns K ↪ allAssignments r`):**
    If the `2^K × 2^K` identity matrix over $\mathbb F_2$ has rank `≤ r`, then `2 ^ K ≤ r`. -/
theorem id_hasRankLe_implies_ge {K r : Nat}
    (h : HasRankLe r (fun (A C : Fin K → Bool) => decide (A = C))) :
    2 ^ K ≤ r := by
  rcases h with ⟨U, W, hUW⟩
  let Φ : ((Fin K → Bool) → Bool) → (Fin r → Bool) := fun f i =>
    xorOver (allAssignments K) (fun A => f A && U i A)
  have hinj : ∀ f1 f2, Φ f1 = Φ f2 → f1 = f2 := by
    intro f1 f2 hΦ
    have hrec : ∀ f C, xorOver (List.finRange r) (fun i => Φ f i && W i C) = f C := by
      intro f C
      have h1 : xorOver (List.finRange r) (fun i => Φ f i && W i C) =
          xorOver (List.finRange r) (fun i => xorOver (allAssignments K) (fun A => (f A && U i A) && W i C)) := by
        apply xorOver_congr; intro i _
        exact (xorOver_and_right (allAssignments K) _ (W i C)).symm
      rw [h1, xorOver_swap]
      have h2 : xorOver (allAssignments K) (fun A => xorOver (List.finRange r) (fun i => (f A && U i A) && W i C)) =
          xorOver (allAssignments K) (fun A => f A && decide (A = C)) := by
        apply xorOver_congr; intro A _
        have hassoc : xorOver (List.finRange r) (fun i => (f A && U i A) && W i C) =
            xorOver (List.finRange r) (fun i => f A && (U i A && W i C)) := by
          apply xorOver_congr; intro i _; exact Bool.and_assoc _ _ _
        rw [hassoc, xorOver_and_left, ← hUW A C]
      rw [h2]
      cases hfC : f C
      · apply xorOver_false; intro A _
        by_cases hAC : A = C
        · subst hAC; simp [hfC]
        · simp [hAC]
      · apply xorOver_single_true (allAssignments K) (nodup_allAssignments K) C (mem_allAssignments K C)
        · simp [hfC]
        · intro A _ hne; simp [hne]
    funext C
    rw [← hrec f1 C, ← hrec f2 C, hΦ]
  let imgs := (allBoolFuns K).map Φ
  have hnd_imgs : imgs.Nodup := nodup_map_of_inj Φ hinj (allBoolFuns K) (nodup_allBoolFuns K)
  have hcov : ∀ v ∈ imgs, ∃ w ∈ allAssignments r, w = v :=
    fun v _ => ⟨v, mem_allAssignments r v, rfl⟩
  have hle := nodup_length_le_of_cover' id imgs (allAssignments r) hnd_imgs hcov
  rw [List.length_map, length_allBoolFuns, allAssignments_length] at hle
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle

/-- **Full $\mathbb F_2$-Rank of Set Disjointness:**
    Any rank-`r` outer-product factorization of `disjMat K` satisfies `2 ^ K ≤ r`. -/
theorem rank_disjMat_ge {K r : Nat} (h : HasRankLe r (disjMat K)) : 2 ^ K ≤ r := by
  rcases h with ⟨U, V, hUV⟩
  let W : Fin r → (Fin K → Bool) → Bool := fun i C =>
    xorOver (allAssignments K) (fun B => V i B && disjInv K B C)
  have hid : HasRankLe r (fun (A C : Fin K → Bool) => decide (A = C)) := by
    refine ⟨U, W, fun A C => ?_⟩
    dsimp only
    rw [← disjMat_mul_disjInv K A C]
    have h1 : xorOver (allAssignments K) (fun B => disjMat K A B && disjInv K B C) =
        xorOver (allAssignments K) (fun B => xorOver (List.finRange r) (fun i => (U i A && V i B) && disjInv K B C)) := by
      apply xorOver_congr; intro B _
      rw [hUV A B, ← xorOver_and_right]
    rw [h1, xorOver_swap]
    apply xorOver_congr; intro i _
    have hassoc : xorOver (allAssignments K) (fun B => (U i A && V i B) && disjInv K B C) =
        xorOver (allAssignments K) (fun B => U i A && (V i B && disjInv K B C)) := by
      apply xorOver_congr; intro B _; exact Bool.and_assoc _ _ _
    rw [hassoc, xorOver_and_left]
  exact id_hasRankLe_implies_ge hid

/-! ### 2. Fixed-Count Deduplicated 3-SAT Set-Disjointness Gadget (`v22 Lemma 3`, all `t ≥ 3`) -/

/-- Exact number of occurring variables in the `t`-parameter disjointness 3-SAT gadget (`8t - 8`). -/
def disjVars (t : Nat) : Nat := 8 * t - 8

/-- Exact number of distinct clauses in the `t`-parameter disjointness 3-SAT gadget (`2t^3 + 8t - 6`). -/
def disjClauses (t : Nat) : Nat := 2 * t ^ 3 + 8 * t - 6

/-- Flatten a triple `(i, j, k) : Fin t × Fin t × Fin t` into `Fin (t ^ 3)`. -/
def tripleIdx {t : Nat} (i j k : Fin t) : Fin (t ^ 3) :=
  ⟨i.val * (t * t) + j.val * t + k.val, by
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    have h1 : j.val * t + k.val < (j.val + 1) * t := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (j.val + 1) * t ≤ t * t := Nat.mul_le_mul_right t hj
    have h3 : i.val * (t * t) + (j.val * t + k.val) < (i.val + 1) * (t * t) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : (i.val + 1) * (t * t) ≤ t * (t * t) := Nat.mul_le_mul_right (t * t) hi
    have hpow : t ^ 3 = t * (t * t) := by
      rw [show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
    omega⟩

theorem tripleIdx_inj {t : Nat} (i1 j1 k1 i2 j2 k2 : Fin t)
    (h : tripleIdx i1 j1 k1 = tripleIdx i2 j2 k2) :
    i1 = i2 ∧ j1 = j2 ∧ k1 = k2 := by
  have hv : i1.val * (t * t) + j1.val * t + k1.val = i2.val * (t * t) + j2.val * t + k2.val :=
    congrArg Fin.val h
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) i1.isLt
  have hk1 := k1.isLt; have hk2 := k2.isLt
  have hj1 := j1.isLt; have hj2 := j2.isLt
  have hmod1 : (i1.val * (t * t) + j1.val * t + k1.val) % t = k1.val := by
    have hq : i1.val * (t * t) + j1.val * t = (i1.val * t + j1.val) * t := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk1]
  have hmod2 : (i2.val * (t * t) + j2.val * t + k2.val) % t = k2.val := by
    have hq : i2.val * (t * t) + j2.val * t = (i2.val * t + j2.val) * t := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk2]
  have hk_eq : k1.val = k2.val := by rw [← hmod1, hv, hmod2]
  have hdiv1 : (i1.val * (t * t) + j1.val * t) / t = i1.val * t + j1.val := by
    have hq : i1.val * (t * t) + j1.val * t = (i1.val * t + j1.val) * t := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hq, Nat.mul_div_cancel _ ht]
  have hdiv2 : (i2.val * (t * t) + j2.val * t) / t = i2.val * t + j2.val := by
    have hq : i2.val * (t * t) + j2.val * t = (i2.val * t + j2.val) * t := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hq, Nat.mul_div_cancel _ ht]
  have hij : i1.val * t + j1.val = i2.val * t + j2.val := by
    have hsub : i1.val * (t * t) + j1.val * t = i2.val * (t * t) + j2.val * t := by omega
    rw [← hdiv1, hsub, hdiv2]
  have hj_eq : j1.val = j2.val := by
    have hm1 : (i1.val * t + j1.val) % t = j1.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj1]
    have hm2 : (i2.val * t + j2.val) % t = j2.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj2]
    rw [← hm1, hij, hm2]
  have hi_eq : i1.val = i2.val := by
    have hmul : i1.val * t = i2.val * t := by omega
    exact Nat.eq_of_mul_eq_mul_right ht hmul
  exact ⟨Fin.ext hi_eq, Fin.ext hj_eq, Fin.ext hk_eq⟩

theorem tripleIdx_surj {t : Nat} (ht : 0 < t) (idx : Fin (t ^ 3)) :
    ∃ i j k : Fin t, tripleIdx i j k = idx := by
  have hpow : t ^ 3 = t * (t * t) := by
    rw [show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
  have htt : 0 < t * t := Nat.mul_pos ht ht
  have hlt : idx.val < t * (t * t) := hpow ▸ idx.isLt
  let i : Fin t := ⟨idx.val / (t * t), (Nat.div_lt_iff_lt_mul htt).mpr hlt⟩
  let rem := idx.val % (t * t)
  have hrem : rem < t * t := Nat.mod_lt _ htt
  let j : Fin t := ⟨rem / t, (Nat.div_lt_iff_lt_mul ht).mpr hrem⟩
  let k : Fin t := ⟨rem % t, Nat.mod_lt _ ht⟩
  refine ⟨i, j, k, Fin.ext ?_⟩
  change i.val * (t * t) + j.val * t + k.val = idx.val
  have h1 : j.val * t + k.val = rem := by
    have := Nat.div_add_mod rem t
    rw [Nat.mul_comm] at this; exact this
  have h2 : i.val * (t * t) + rem = idx.val := by
    have := Nat.div_add_mod idx.val (t * t)
    rw [Nat.mul_comm] at this; exact this
  omega

/-- Variable group constructors inside `Fin (disjVars t)` for `t ≥ 3`, strictly ordered
    `X < X' < Y < Z < U < p < HX < HY < HZ`. -/
def varX  (t : Nat) (ht : 3 ≤ t) (i : Fin t) : Fin (disjVars t) := ⟨i.val, by unfold disjVars; have := i.isLt; omega⟩
def varXp (t : Nat) (ht : 3 ≤ t) (i : Fin t) : Fin (disjVars t) := ⟨t + i.val, by unfold disjVars; have := i.isLt; omega⟩
def varY  (t : Nat) (ht : 3 ≤ t) (j : Fin t) : Fin (disjVars t) := ⟨2 * t + j.val, by unfold disjVars; have := j.isLt; omega⟩
def varZ  (t : Nat) (ht : 3 ≤ t) (k : Fin t) : Fin (disjVars t) := ⟨3 * t + k.val, by unfold disjVars; have := k.isLt; omega⟩
def varU  (t : Nat) (ht : 3 ≤ t) (i : Fin t) : Fin (disjVars t) := ⟨4 * t + i.val, by unfold disjVars; have := i.isLt; omega⟩
def varP  (t : Nat) (ht : 3 ≤ t) : Fin (disjVars t) := ⟨5 * t, by unfold disjVars; omega⟩
def varHX (t : Nat) (ht : 3 ≤ t) (j : Fin (t - 3)) : Fin (disjVars t) := ⟨5 * t + 1 + j.val, by unfold disjVars; have := j.isLt; omega⟩
def varHY (t : Nat) (ht : 3 ≤ t) (j : Fin (t - 3)) : Fin (disjVars t) := ⟨6 * t - 2 + j.val, by unfold disjVars; have := j.isLt; omega⟩
def varHZ (t : Nat) (ht : 3 ≤ t) (j : Fin (t - 3)) : Fin (disjVars t) := ⟨7 * t - 5 + j.val, by unfold disjVars; have := j.isLt; omega⟩

/-- Generic equisatisfiable 3-CNF OR-chain of length `t - 2` on `t ≥ 3` strictly increasing
    variables `b` and `t - 3` strictly increasing private helpers `h` with `b r < h j`. -/
def orChainClauses {v : Nat} (t : Nat) (ht : 3 ≤ t)
    (b : Fin t → Fin v) (h : Fin (t - 3) → Fin v)
    (hb : ∀ r1 r2 : Fin t, r1.val < r2.val → (b r1).val < (b r2).val)
    (hh : ∀ j1 j2 : Fin (t - 3), j1.val < j2.val → (h j1).val < (h j2).val)
    (hbh : ∀ (r : Fin t) (j : Fin (t - 3)), (b r).val < (h j).val) : List (Clause3 v) :=
  if h3 : t = 3 then
    [(⟨b ⟨0, by omega⟩, b ⟨1, by omega⟩, b ⟨2, by omega⟩,
       hb _ _ (by show 0 < 1; omega), hb _ _ (by show 1 < 2; omega)⟩, (false, false, false))]
  else
    let head : Clause3 v :=
      (⟨b ⟨0, by omega⟩, b ⟨1, by omega⟩, h ⟨0, by omega⟩,
        hb _ _ (by show 0 < 1; omega), hbh _ _⟩, (false, false, false))
    let mid : List (Clause3 v) :=
      (List.finRange (t - 4)).map (fun j =>
        (⟨b ⟨j.val + 2, by have := j.isLt; omega⟩,
          h ⟨j.val, by have := j.isLt; omega⟩,
          h ⟨j.val + 1, by have := j.isLt; omega⟩,
          hbh _ _, hh _ _ (by show j.val < j.val + 1; omega)⟩, (false, true, false)))
    let tail : Clause3 v :=
      (⟨b ⟨t - 2, by omega⟩, b ⟨t - 1, by omega⟩, h ⟨t - 4, by omega⟩,
        hb _ _ (by show t - 2 < t - 1; omega), hbh _ _⟩, (false, false, true))
    head :: (mid ++ [tail])

theorem length_orChainClauses {v : Nat} (t : Nat) (ht : 3 ≤ t)
    (b : Fin t → Fin v) (h : Fin (t - 3) → Fin v) (hb hh hbh) :
    (orChainClauses t ht b h hb hh hbh).length = t - 2 := by
  unfold orChainClauses
  by_cases h3 : t = 3
  · simp [h3]
  · simp only [h3, ↓reduceDIte, List.length_cons, List.length_append, List.length_map,
      List.length_finRange, List.length_nil]
    omega

theorem nodup_orChainClauses {v : Nat} (t : Nat) (ht : 3 ≤ t)
    (b : Fin t → Fin v) (h : Fin (t - 3) → Fin v) (hb hh hbh) :
    (orChainClauses t ht b h hb hh hbh).Nodup := by
  have hb_inj : ∀ r1 r2 : Fin t, b r1 = b r2 → r1 = r2 := by
    intro r1 r2 heq
    apply Fin.ext
    by_cases hlt : r1.val < r2.val
    · have := hb r1 r2 hlt; rw [heq] at this; omega
    · by_cases hgt : r2.val < r1.val
      · have := hb r2 r1 hgt; rw [heq] at this; omega
      · omega
  unfold orChainClauses
  by_cases h3 : t = 3
  · simp [h3]
  · simp only [h3, ↓reduceDIte, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_append.mp hmem with hm | ht'
      · rcases List.mem_map.mp hm with ⟨j, _, heq⟩
        simp at heq
      · simp at ht'
    · rw [nodup_append_iff]
      refine ⟨?_, by simp, ?_⟩
      · apply nodup_map_of_inj _ _ _ (List.nodup_finRange (t - 4))
        intro j1 j2 heq
        simp only [Prod.mk.injEq, Triple.mk.injEq] at heq
        have h1 := hb_inj _ _ heq.1.1
        exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
      · intro cl hm ht'
        rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
        simp at ht'

theorem orChainClauses_sat_forward {v : Nat} (t : Nat) (ht : 3 ≤ t)
    (b : Fin t → Fin v) (h : Fin (t - 3) → Fin v) (hb hh hbh)
    (α : Fin v → Bool)
    (hsat : ∀ cl ∈ orChainClauses t ht b h hb hh hbh, evalClause cl α = true) :
    ∃ r : Fin t, α (b r) = true := by
  exact Classical.byContradiction (fun hno => by
    have hall_f : ∀ r : Fin t, α (b r) = false := fun r => by
      cases hr : α (b r)
      · rfl
      · exact absurd ⟨r, hr⟩ hno
    unfold orChainClauses at hsat
    by_cases h3 : t = 3
    · simp only [h3, ↓reduceDIte, List.mem_singleton] at hsat
      have hcl := hsat _ rfl
      unfold evalClause at hcl
      dsimp only at hcl
      rw [hall_f _, hall_f _, hall_f _] at hcl
      cases hcl
    · simp only [h3, ↓reduceDIte] at hsat
      have hhead := hsat _ List.mem_cons_self
      have hmid : ∀ j : Fin (t - 4),
          evalClause (⟨b ⟨j.val + 2, by have := j.isLt; omega⟩,
            h ⟨j.val, by have := j.isLt; omega⟩,
            h ⟨j.val + 1, by have := j.isLt; omega⟩,
            hbh _ _, hh _ _ (by show j.val < j.val + 1; omega)⟩, (false, true, false)) α = true := by
        intro j
        apply hsat
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
      have htail := hsat _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      have hforced : ∀ k (hk : k < t - 3), α (h ⟨k, hk⟩) = true := by
        intro k
        induction k with
        | zero =>
          intro hk
          unfold evalClause at hhead; dsimp only at hhead
          rw [hall_f _, hall_f _] at hhead
          simpa using hhead
        | succ k ih =>
          intro hk
          have hk4 : k < t - 4 := by omega
          have hm := hmid ⟨k, hk4⟩
          unfold evalClause at hm; dsimp only at hm
          rw [hall_f _, ih (by omega)] at hm
          simpa using hm
      unfold evalClause at htail; dsimp only at htail
      rw [hall_f _, hall_f _, hforced (t - 4) (by omega)] at htail
      cases htail)

theorem orChainClauses_sat_backward {v : Nat} (t : Nat) (ht : 3 ≤ t)
    (b : Fin t → Fin v) (h : Fin (t - 3) → Fin v) (hb hh hbh)
    (α : Fin v → Bool) (r0 : Fin t) (hr0 : α (b r0) = true)
    (hhelper : ∀ j : Fin (t - 3), α (h j) = decide (j.val + 2 ≤ r0.val)) :
    ∀ cl ∈ orChainClauses t ht b h hb hh hbh, evalClause cl α = true := by
  intro cl hcl
  unfold orChainClauses at hcl
  by_cases h3 : t = 3
  · simp only [h3, ↓reduceDIte, List.mem_singleton] at hcl
    subst hcl
    unfold evalClause; dsimp only
    have hrlt : r0.val < 3 := by have := r0.isLt; omega
    have hcases : r0 = ⟨0, by omega⟩ ∨ r0 = ⟨1, by omega⟩ ∨ r0 = ⟨2, by omega⟩ := by
      rcases r0 with ⟨rv, hrv⟩
      have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    rcases hcases with h | h | h <;> (rw [h] at hr0; simp [hr0])
  · simp only [h3, ↓reduceDIte, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | ⟨j, _, rfl⟩ | rfl
    · unfold evalClause; dsimp only
      rw [hhelper ⟨0, by omega⟩]
      by_cases hr2 : 2 ≤ r0.val
      · simp [hr2]
      · have h01 : r0 = ⟨0, by omega⟩ ∨ r0 = ⟨1, by omega⟩ := by
          have : r0.val = 0 ∨ r0.val = 1 := by omega
          rcases this with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h
        rcases h01 with h | h <;> (rw [h] at hr0; simp [hr0])
    · unfold evalClause; dsimp only
      rw [hhelper ⟨j.val, by have := j.isLt; omega⟩, hhelper ⟨j.val + 1, by have := j.isLt; omega⟩]
      by_cases hlt : j.val + 2 < r0.val
      · have hsucc : j.val + 1 + 2 ≤ r0.val := by omega
        simp [hsucc]
      · by_cases heq : j.val + 2 = r0.val
        · have hr : (⟨j.val + 2, by have := j.isLt; omega⟩ : Fin t) = r0 := Fin.ext heq
          rw [hr, hr0]; simp
        · have hgt : ¬ (j.val + 2 ≤ r0.val) := by omega
          simp [hgt]
    · unfold evalClause; dsimp only
      rw [hhelper ⟨t - 4, by omega⟩]
      by_cases hge : t - 2 ≤ r0.val
      · have hlast : r0 = ⟨t - 2, by omega⟩ ∨ r0 = ⟨t - 1, by omega⟩ := by
          have : r0.val = t - 2 ∨ r0.val = t - 1 := by have := r0.isLt; omega
          rcases this with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h
        rcases hlast with h | h <;> (rw [h] at hr0; simp [hr0])
      · have hlt : ¬ (t - 4 + 2 ≤ r0.val) := by omega
        simp [hlt]

theorem orChainClauses_b_occurs {v : Nat} (t : Nat) (ht : 3 ≤ t)
    (b : Fin t → Fin v) (h : Fin (t - 3) → Fin v) (hb hh hbh) (r : Fin t) :
    ∃ cl ∈ orChainClauses t ht b h hb hh hbh,
      cl.1.a = b r ∨ cl.1.b = b r ∨ cl.1.c = b r := by
  unfold orChainClauses
  by_cases h3 : t = 3
  · simp only [h3, ↓reduceDIte]
    refine ⟨_, List.mem_cons_self, ?_⟩
    rcases r with ⟨rv, hrv⟩
    have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  · simp only [h3, ↓reduceDIte]
    by_cases h0 : r.val = 0
    · refine ⟨_, List.mem_cons_self, Or.inl (congrArg b (Fin.ext h0.symm))⟩
    · by_cases h1 : r.val = 1
      · refine ⟨_, List.mem_cons_self, Or.inr (Or.inl (congrArg b (Fin.ext h1.symm)))⟩
      · by_cases hlt : r.val < t - 2
        · let j : Fin (t - 4) := ⟨r.val - 2, by omega⟩
          refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)), Or.inl ?_⟩
          exact congrArg b (Fin.ext (by dsimp only [j]; omega))
        · by_cases h2 : r.val = t - 2
          · refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self),
              Or.inl (congrArg b (Fin.ext h2.symm))⟩
          · have hlast : r.val = t - 1 := by have := r.isLt; omega
            refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self),
              Or.inr (Or.inl (congrArg b (Fin.ext hlast.symm)))⟩

theorem orChainClauses_h_occurs {v : Nat} (t : Nat) (ht : 3 ≤ t)
    (b : Fin t → Fin v) (h : Fin (t - 3) → Fin v) (hb hh hbh) (j : Fin (t - 3)) :
    ∃ cl ∈ orChainClauses t ht b h hb hh hbh,
      cl.1.a = h j ∨ cl.1.b = h j ∨ cl.1.c = h j := by
  unfold orChainClauses
  by_cases h3 : t = 3
  · have := j.isLt; omega
  · simp only [h3, ↓reduceDIte]
    by_cases hj0 : j.val = 0
    · refine ⟨_, List.mem_cons_self, Or.inr (Or.inr (congrArg h (Fin.ext hj0.symm)))⟩
    · let j' : Fin (t - 4) := ⟨j.val - 1, by have := j.isLt; omega⟩
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j', List.mem_finRange j', rfl⟩)), Or.inr (Or.inr ?_)⟩
      exact congrArg h (Fin.ext (by dsimp only [j']; omega))

/-- All 4 equality clauses forcing `X_i = X'_i` via both signs of `p`. -/
def eqClauses (t : Nat) (ht : 3 ≤ t) : List (Clause3 (disjVars t)) :=
  (List.finRange t).flatMap (fun i =>
    let tr : Triple (disjVars t) :=
      ⟨varX t ht i, varXp t ht i, varP t ht,
       by unfold varX varXp; dsimp only; omega,
       by unfold varXp varP; dsimp only; have := i.isLt; omega⟩
    [(tr, (true, false, false)), (tr, (true, false, true)),
     (tr, (false, true, false)), (tr, (false, true, true))])

/-- All `t` anchor clauses `(Y_0 ∨ Y_1 ∨ U_i)` ensuring every `U_i` occurs. -/
def anchorDisjClauses (t : Nat) (ht : 3 ≤ t) : List (Clause3 (disjVars t)) :=
  (List.finRange t).map (fun i =>
    (⟨varY t ht ⟨0, by omega⟩, varY t ht ⟨1, by omega⟩, varU t ht i,
      by unfold varY; dsimp only; omega,
      by unfold varY varU; dsimp only; omega⟩, (false, false, false)))

/-- The three fixed OR-chains for `X`, `Y`, `Z`. -/
def chainX (t : Nat) (ht : 3 ≤ t) : List (Clause3 (disjVars t)) :=
  orChainClauses t ht (varX t ht) (varHX t ht)
    (fun _ _ h => by unfold varX; exact h)
    (fun _ _ h => by unfold varHX; dsimp only; omega)
    (fun r j => by unfold varX varHX; dsimp only; have := r.isLt; omega)

def chainY (t : Nat) (ht : 3 ≤ t) : List (Clause3 (disjVars t)) :=
  orChainClauses t ht (varY t ht) (varHY t ht)
    (fun _ _ h => by unfold varY; dsimp only; omega)
    (fun _ _ h => by unfold varHY; dsimp only; omega)
    (fun r j => by unfold varY varHY; dsimp only; have := r.isLt; omega)

def chainZ (t : Nat) (ht : 3 ≤ t) : List (Clause3 (disjVars t)) :=
  orChainClauses t ht (varZ t ht) (varHZ t ht)
    (fun _ _ h => by unfold varZ; dsimp only; omega)
    (fun _ _ h => by unfold varHZ; dsimp only; omega)
    (fun r j => by unfold varZ varHZ; dsimp only; have := r.isLt; omega)

/-- Alice's `t^3` data/filler clauses (one per triple `(i, j, k)`). -/
def aliceClause (t : Nat) (ht : 3 ≤ t) (A : Fin (t ^ 3) → Bool)
    (i j k : Fin t) : Clause3 (disjVars t) :=
  if A (tripleIdx i j k) then
    (⟨varY t ht j, varZ t ht k, varU t ht i,
      by unfold varY varZ; dsimp only; have := j.isLt; omega,
      by unfold varZ varU; dsimp only; have := k.isLt; omega⟩, (false, false, false))
  else
    (⟨varX t ht i, varY t ht j, varZ t ht k,
      by unfold varX varY; dsimp only; have := i.isLt; omega,
      by unfold varY varZ; dsimp only; have := j.isLt; omega⟩, (true, true, true))

/-- Bob's `t^3` data/filler clauses (one per triple `(i, j, k)`). -/
def bobClause (t : Nat) (ht : 3 ≤ t) (B : Fin (t ^ 3) → Bool)
    (i j k : Fin t) : Clause3 (disjVars t) :=
  if B (tripleIdx i j k) then
    (⟨varY t ht j, varZ t ht k, varU t ht i,
      by unfold varY varZ; dsimp only; have := j.isLt; omega,
      by unfold varZ varU; dsimp only; have := k.isLt; omega⟩, (true, false, false))
  else
    (⟨varXp t ht i, varY t ht j, varZ t ht k,
      by unfold varXp varY; dsimp only; have := i.isLt; omega,
      by unfold varY varZ; dsimp only; have := j.isLt; omega⟩, (true, true, true))

def allIndexTriples (t : Nat) : List (Fin t × Fin t × Fin t) :=
  (List.finRange t).flatMap (fun i =>
    (List.finRange t).flatMap (fun j =>
      (List.finRange t).map (fun k => (i, j, k))))

theorem length_allIndexTriples (t : Nat) : (allIndexTriples t).length = t ^ 3 := by
  unfold allIndexTriples
  rw [length_flatMap_const (List.finRange t) _ (t * t)]
  · rw [List.length_finRange, show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
  · intro i _
    rw [length_flatMap_const (List.finRange t) _ t]
    · rw [List.length_finRange]
    · intro j _; rw [List.length_map, List.length_finRange]

theorem mem_allIndexTriples {t : Nat} (i j k : Fin t) : (i, j, k) ∈ allIndexTriples t :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩⟩

theorem nodup_allIndexTriples (t : Nat) : (allIndexTriples t).Nodup := by
  unfold allIndexTriples
  have hgen1 : ∀ (ls : List (Fin t)), ls.Nodup →
      (ls.flatMap (fun i => (List.finRange t).flatMap (fun j =>
        (List.finRange t).map (fun k => (i, j, k))))).Nodup := by
    intro ls hnd
    induction ls with
    | nil => simp
    | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      rw [nodup_append_iff]
      refine ⟨?_, ih hnd.2, ?_⟩
      · have hgen2 : ∀ (js : List (Fin t)), js.Nodup →
            (js.flatMap (fun j => (List.finRange t).map (fun k => (i, j, k)))).Nodup := by
          intro js hndj
          induction js with
          | nil => simp
          | cons j jrest ihj =>
            rw [List.nodup_cons] at hndj
            simp only [List.flatMap_cons]
            rw [nodup_append_iff]
            refine ⟨nodup_map_of_inj _ (fun k1 k2 h => by cases h; rfl) _ (List.nodup_finRange t),
                    ihj hndj.2, ?_⟩
            intro x hx1 hx2
            rcases List.mem_map.mp hx1 with ⟨k1, _, rfl⟩
            rcases List.mem_flatMap.mp hx2 with ⟨j2, hj2, hm2⟩
            rcases List.mem_map.mp hm2 with ⟨k2, _, heq⟩
            cases heq; exact hndj.1 hj2
        exact hgen2 (List.finRange t) (List.nodup_finRange t)
      · intro x hx1 hx2
        rcases List.mem_flatMap.mp hx1 with ⟨j1, _, hm1⟩
        rcases List.mem_map.mp hm1 with ⟨k1, _, rfl⟩
        rcases List.mem_flatMap.mp hx2 with ⟨i2, hi2, hm2⟩
        rcases List.mem_flatMap.mp hm2 with ⟨j2, _, hm3⟩
        rcases List.mem_map.mp hm3 with ⟨k2, _, heq⟩
        cases heq; exact hnd.1 hi2
  exact hgen1 (List.finRange t) (List.nodup_finRange t)

/-- Complete fixed-count deduplicated 3-CNF disjointness formula `Φ(A, B)` (v22 Lemma 3). -/
def disjFormula (t : Nat) (ht : 3 ≤ t) (A B : Fin (t ^ 3) → Bool) : List (Clause3 (disjVars t)) :=
  eqClauses t ht ++
  anchorDisjClauses t ht ++
  chainX t ht ++
  chainY t ht ++
  chainZ t ht ++
  (allIndexTriples t).map (fun p => aliceClause t ht A p.1 p.2.1 p.2.2) ++
  (allIndexTriples t).map (fun p => bobClause t ht B p.1 p.2.1 p.2.2)

/-- Exact clause count of `disjFormula`: `2 * t ^ 3 + 8 * t - 6` for every `t ≥ 3`. -/
theorem disjFormula_length (t : Nat) (ht : 3 ≤ t) (A B : Fin (t ^ 3) → Bool) :
    (disjFormula t ht A B).length = disjClauses t := by
  unfold disjFormula disjClauses
  have heq_len : (eqClauses t ht).length = 4 * t := by
    unfold eqClauses
    rw [length_flatMap_const (List.finRange t) _ 4 (fun _ _ => rfl), List.length_finRange, Nat.mul_comm]
  have hanc_len : (anchorDisjClauses t ht).length = t := by
    unfold anchorDisjClauses; rw [List.length_map, List.length_finRange]
  have hcx : (chainX t ht).length = t - 2 := length_orChainClauses t ht _ _ _ _ _
  have hcy : (chainY t ht).length = t - 2 := length_orChainClauses t ht _ _ _ _ _
  have hcz : (chainZ t ht).length = t - 2 := length_orChainClauses t ht _ _ _ _ _
  simp only [List.length_append, List.length_map, heq_len, hanc_len, hcx, hcy, hcz,
    length_allIndexTriples]
  omega

/-- Variable-range invariants separating the 7 clause groups of `disjFormula`. -/
private theorem orChain_mem_bounds {v : Nat} (t : Nat) (ht : 3 ≤ t)
    (b : Fin t → Fin v) (h : Fin (t - 3) → Fin v) (hb hh hbh)
    (loB hiB loH hiH : Nat)
    (hB : ∀ r, loB ≤ (b r).val ∧ (b r).val < hiB)
    (hH : ∀ j, loH ≤ (h j).val ∧ (h j).val < hiH)
    (cl : Clause3 v) (hcl : cl ∈ orChainClauses t ht b h hb hh hbh) :
    (loB ≤ cl.1.a.val ∧ cl.1.a.val < hiB) ∧
    ((loB ≤ cl.1.c.val ∧ cl.1.c.val < hiB) ∨ (loH ≤ cl.1.c.val ∧ cl.1.c.val < hiH)) := by
  unfold orChainClauses at hcl
  by_cases h3 : t = 3
  · simp only [h3, ↓reduceDIte, List.mem_singleton] at hcl
    subst hcl; exact ⟨hB _, Or.inl (hB _)⟩
  · simp only [h3, ↓reduceDIte, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | ⟨j, _, rfl⟩ | rfl
    · exact ⟨hB _, Or.inr (hH _)⟩
    · exact ⟨hB _, Or.inr (hH _)⟩
    · exact ⟨hB _, Or.inr (hH _)⟩

/-- Tag each clause in `disjFormula` by its unique group index in `0..6`. -/
private def clauseGroupTag (t : Nat) (cl : Clause3 (disjVars t)) : Nat :=
  if cl.1.c.val = 5 * t then 0
  else if cl.1.b.val < 3 * t ∧ 4 * t ≤ cl.1.c.val ∧ cl.1.c.val < 5 * t then 1
  else if cl.1.a.val < t ∧ (cl.1.c.val < t ∨ 5 * t < cl.1.c.val) then 2
  else if 2 * t ≤ cl.1.a.val ∧ cl.1.a.val < 3 * t ∧ (cl.1.c.val < 3 * t ∨ 5 * t < cl.1.c.val) then 3
  else if 3 * t ≤ cl.1.a.val ∧ cl.1.a.val < 4 * t then 4
  else if (cl.1.a.val < t ∧ 3 * t ≤ cl.1.c.val ∧ cl.1.c.val < 4 * t) ∨
          (3 * t ≤ cl.1.b.val ∧ 4 * t ≤ cl.1.c.val ∧ cl.1.c.val < 5 * t ∧ cl.2.1 = false) then 5
  else 6

private theorem nodup_append_disjoint_tag {α : Type} (tag : α → Nat) (k : Nat)
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (ht1 : ∀ x ∈ l1, tag x < k) (ht2 : ∀ x ∈ l2, tag x = k) :
    (l1 ++ l2).Nodup := by
  rw [nodup_append_iff]
  refine ⟨h1, h2, fun x hx1 hx2 => ?_⟩
  have a := ht1 x hx1
  have b := ht2 x hx2
  omega

/-- Every clause in `disjFormula t ht A B` is distinct (`Nodup`). -/
theorem disjFormula_nodup (t : Nat) (ht : 3 ≤ t) (A B : Fin (t ^ 3) → Bool) :
    (disjFormula t ht A B).Nodup := by
  have hnd_eq : (eqClauses t ht).Nodup := by
    unfold eqClauses
    have hgen : ∀ (ls : List (Fin t)), ls.Nodup →
        (ls.flatMap (fun i =>
          let tr : Triple (disjVars t) :=
            ⟨varX t ht i, varXp t ht i, varP t ht,
             by unfold varX varXp; dsimp only; omega,
             by unfold varXp varP; dsimp only; have := i.isLt; omega⟩
          [(tr, (true, false, false)), (tr, (true, false, true)),
           (tr, (false, true, false)), (tr, (false, true, true))])).Nodup := by
      intro ls hnd
      induction ls with
      | nil => simp
      | cons i rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.flatMap_cons]
        rw [nodup_append_iff]
        refine ⟨?_, ih hnd.2, ?_⟩
        · simp [List.nodup_cons]
        · intro cl h1 h2
          rcases List.mem_flatMap.mp h2 with ⟨i2, hi2, hm2⟩
          have ha1 : cl.1.a.val = i.val := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl <;> rfl
          have ha2 : cl.1.a.val = i2.val := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
            rcases hm2 with rfl | rfl | rfl | rfl <;> rfl
          have heq : i = i2 := Fin.ext (ha1.symm.trans ha2)
          exact hnd.1 (heq ▸ hi2)
    exact hgen (List.finRange t) (List.nodup_finRange t)
  have hnd_anc : (anchorDisjClauses t ht).Nodup := by
    unfold anchorDisjClauses
    apply nodup_map_of_inj _ _ _ (List.nodup_finRange t)
    intro i1 i2 h
    simp only [Prod.mk.injEq, Triple.mk.injEq, varU, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  have hnd_cx : (chainX t ht).Nodup := nodup_orChainClauses t ht _ _ _ _ _
  have hnd_cy : (chainY t ht).Nodup := nodup_orChainClauses t ht _ _ _ _ _
  have hnd_cz : (chainZ t ht).Nodup := nodup_orChainClauses t ht _ _ _ _ _
  let aliceList := (allIndexTriples t).map (fun p => aliceClause t ht A p.1 p.2.1 p.2.2)
  let bobList   := (allIndexTriples t).map (fun p => bobClause t ht B p.1 p.2.1 p.2.2)
  have hnd_alice : aliceList.Nodup := by
    apply nodup_map_of_inj _ _ _ (nodup_allIndexTriples t)
    rintro ⟨i1, j1, k1⟩ ⟨i2, j2, k2⟩ h
    unfold aliceClause at h
    cases h1 : A (tripleIdx i1 j1 k1) <;> cases h2 : A (tripleIdx i2 j2 k2) <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Triple.mk.injEq,
        varX, varY, varZ, varU, Fin.mk.injEq] at h
    · have hi : i1 = i2 := Fin.ext h.1.1
      have hj : j1 = j2 := Fin.ext (by omega)
      have hk : k1 = k2 := Fin.ext (by omega)
      subst hi; subst hj; subst hk; rfl
    · simp at h
    · simp at h
    · have hj : j1 = j2 := Fin.ext (by omega)
      have hk : k1 = k2 := Fin.ext (by omega)
      have hi : i1 = i2 := Fin.ext (by omega)
      subst hi; subst hj; subst hk; rfl
  have hnd_bob : bobList.Nodup := by
    apply nodup_map_of_inj _ _ _ (nodup_allIndexTriples t)
    rintro ⟨i1, j1, k1⟩ ⟨i2, j2, k2⟩ h
    unfold bobClause at h
    cases h1 : B (tripleIdx i1 j1 k1) <;> cases h2 : B (tripleIdx i2 j2 k2) <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Triple.mk.injEq,
        varXp, varY, varZ, varU, Fin.mk.injEq] at h
    · have hi : i1 = i2 := Fin.ext (by omega)
      have hj : j1 = j2 := Fin.ext (by omega)
      have hk : k1 = k2 := Fin.ext (by omega)
      subst hi; subst hj; subst hk; rfl
    · simp at h
    · simp at h
    · have hj : j1 = j2 := Fin.ext (by omega)
      have hk : k1 = k2 := Fin.ext (by omega)
      have hi : i1 = i2 := Fin.ext (by omega)
      subst hi; subst hj; subst hk; rfl
  have htag0 : ∀ cl ∈ eqClauses t ht, clauseGroupTag t cl = 0 := by
    intro cl hcl
    rcases List.mem_flatMap.mp hcl with ⟨i, _, hm⟩
    have hc : cl.1.c.val = 5 * t := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> rfl
    unfold clauseGroupTag; simp [hc]
  have htag1 : ∀ cl ∈ anchorDisjClauses t ht, clauseGroupTag t cl = 1 := by
    intro cl hcl
    rcases List.mem_map.mp hcl with ⟨i, _, rfl⟩
    have hi := i.isLt
    unfold clauseGroupTag varY varU; dsimp only
    have h0 : ¬ (4 * t + i.val = 5 * t) := by omega
    have h1 : 2 * t + 1 < 3 * t ∧ 4 * t ≤ 4 * t + i.val ∧ 4 * t + i.val < 5 * t := by omega
    simp [h0, h1]
  have htag2 : ∀ cl ∈ chainX t ht, clauseGroupTag t cl = 2 := by
    intro cl hcl
    have hb := orChain_mem_bounds t ht (varX t ht) (varHX t ht) _ _ _ 0 t (5 * t + 1) (6 * t - 2)
      (fun r => by unfold varX; dsimp only; have := r.isLt; omega)
      (fun j => by unfold varHX; dsimp only; have := j.isLt; omega) cl hcl
    unfold clauseGroupTag
    have h0 : ¬ (cl.1.c.val = 5 * t) := by omega
    have h1 : ¬ (cl.1.b.val < 3 * t ∧ 4 * t ≤ cl.1.c.val ∧ cl.1.c.val < 5 * t) := by omega
    have h2 : cl.1.a.val < t ∧ (cl.1.c.val < t ∨ 5 * t < cl.1.c.val) := by omega
    simp [h0, h1, h2]
  have htag3 : ∀ cl ∈ chainY t ht, clauseGroupTag t cl = 3 := by
    intro cl hcl
    have hb := orChain_mem_bounds t ht (varY t ht) (varHY t ht) _ _ _ (2 * t) (3 * t) (6 * t - 2) (7 * t - 5)
      (fun r => by unfold varY; dsimp only; have := r.isLt; omega)
      (fun j => by unfold varHY; dsimp only; have := j.isLt; omega) cl hcl
    unfold clauseGroupTag
    have h0 : ¬ (cl.1.c.val = 5 * t) := by omega
    have h1 : ¬ (cl.1.b.val < 3 * t ∧ 4 * t ≤ cl.1.c.val ∧ cl.1.c.val < 5 * t) := by omega
    have h2 : ¬ (cl.1.a.val < t ∧ (cl.1.c.val < t ∨ 5 * t < cl.1.c.val)) := by omega
    have h3 : 2 * t ≤ cl.1.a.val ∧ cl.1.a.val < 3 * t ∧ (cl.1.c.val < 3 * t ∨ 5 * t < cl.1.c.val) := by omega
    simp [h0, h1, h2, h3]
  have htag4 : ∀ cl ∈ chainZ t ht, clauseGroupTag t cl = 4 := by
    intro cl hcl
    have hb := orChain_mem_bounds t ht (varZ t ht) (varHZ t ht) _ _ _ (3 * t) (4 * t) (7 * t - 5) (8 * t - 8)
      (fun r => by unfold varZ; dsimp only; have := r.isLt; omega)
      (fun j => by unfold varHZ; dsimp only; have := j.isLt; omega) cl hcl
    unfold clauseGroupTag
    have h0 : ¬ (cl.1.c.val = 5 * t) := by omega
    have h1 : ¬ (cl.1.b.val < 3 * t ∧ 4 * t ≤ cl.1.c.val ∧ cl.1.c.val < 5 * t) := by omega
    have h2 : ¬ (cl.1.a.val < t ∧ (cl.1.c.val < t ∨ 5 * t < cl.1.c.val)) := by omega
    have h3 : ¬ (2 * t ≤ cl.1.a.val ∧ cl.1.a.val < 3 * t ∧ (cl.1.c.val < 3 * t ∨ 5 * t < cl.1.c.val)) := by omega
    have h4 : 3 * t ≤ cl.1.a.val ∧ cl.1.a.val < 4 * t := by omega
    simp [h0, h1, h2, h3, h4]
  have htag5 : ∀ cl ∈ aliceList, clauseGroupTag t cl = 5 := by
    intro cl hcl
    rcases List.mem_map.mp hcl with ⟨⟨i, j, k⟩, _, rfl⟩
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    cases hA : A (tripleIdx i j k)
    · have ha : (aliceClause t ht A i j k).1.a.val = i.val := by simp [aliceClause, hA, varX]
      have hb : (aliceClause t ht A i j k).1.b.val = 2 * t + j.val := by simp [aliceClause, hA, varY]
      have hc : (aliceClause t ht A i j k).1.c.val = 3 * t + k.val := by simp [aliceClause, hA, varZ]
      have hp : (aliceClause t ht A i j k).2.1 = true := by simp [aliceClause, hA]
      unfold clauseGroupTag; dsimp only; rw [ha, hb, hc, hp]
      have h0 : ¬ (3 * t + k.val = 5 * t) := by omega
      have h1 : ¬ (2 * t + j.val < 3 * t ∧ 4 * t ≤ 3 * t + k.val ∧ 3 * t + k.val < 5 * t) := by omega
      have h2 : ¬ (i.val < t ∧ (3 * t + k.val < t ∨ 5 * t < 3 * t + k.val)) := by omega
      have h3 : ¬ (2 * t ≤ i.val ∧ i.val < 3 * t ∧ (3 * t + k.val < 3 * t ∨ 5 * t < 3 * t + k.val)) := by omega
      have h4 : ¬ (3 * t ≤ i.val ∧ i.val < 4 * t) := by omega
      have h5 : (i.val < t ∧ 3 * t ≤ 3 * t + k.val ∧ 3 * t + k.val < 4 * t) ∨
          (3 * t ≤ 2 * t + j.val ∧ 4 * t ≤ 3 * t + k.val ∧ 3 * t + k.val < 5 * t ∧ true = false) := Or.inl (by omega)
      simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
    · have ha : (aliceClause t ht A i j k).1.a.val = 2 * t + j.val := by simp [aliceClause, hA, varY]
      have hb : (aliceClause t ht A i j k).1.b.val = 3 * t + k.val := by simp [aliceClause, hA, varZ]
      have hc : (aliceClause t ht A i j k).1.c.val = 4 * t + i.val := by simp [aliceClause, hA, varU]
      have hp : (aliceClause t ht A i j k).2.1 = false := by simp [aliceClause, hA]
      unfold clauseGroupTag; dsimp only; rw [ha, hb, hc, hp]
      have h0 : ¬ (4 * t + i.val = 5 * t) := by omega
      have h1 : ¬ (3 * t + k.val < 3 * t ∧ 4 * t ≤ 4 * t + i.val ∧ 4 * t + i.val < 5 * t) := by omega
      have h2 : ¬ (2 * t + j.val < t ∧ (4 * t + i.val < t ∨ 5 * t < 4 * t + i.val)) := by omega
      have h3 : ¬ (2 * t ≤ 2 * t + j.val ∧ 2 * t + j.val < 3 * t ∧ (4 * t + i.val < 3 * t ∨ 5 * t < 4 * t + i.val)) := by omega
      have h4 : ¬ (3 * t ≤ 2 * t + j.val ∧ 2 * t + j.val < 4 * t) := by omega
      have h5 : (2 * t + j.val < t ∧ 3 * t ≤ 4 * t + i.val ∧ 4 * t + i.val < 4 * t) ∨
          (3 * t ≤ 3 * t + k.val ∧ 4 * t ≤ 4 * t + i.val ∧ 4 * t + i.val < 5 * t ∧ True) :=
        Or.inr ⟨by omega, by omega, by omega, trivial⟩
      simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
  have htag6 : ∀ cl ∈ bobList, clauseGroupTag t cl = 6 := by
    intro cl hcl
    rcases List.mem_map.mp hcl with ⟨⟨i, j, k⟩, _, rfl⟩
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    cases hB : B (tripleIdx i j k)
    · have ha : (bobClause t ht B i j k).1.a.val = t + i.val := by simp [bobClause, hB, varXp]
      have hb : (bobClause t ht B i j k).1.b.val = 2 * t + j.val := by simp [bobClause, hB, varY]
      have hc : (bobClause t ht B i j k).1.c.val = 3 * t + k.val := by simp [bobClause, hB, varZ]
      have hp : (bobClause t ht B i j k).2.1 = true := by simp [bobClause, hB]
      unfold clauseGroupTag; dsimp only; rw [ha, hb, hc, hp]
      have h0 : ¬ (3 * t + k.val = 5 * t) := by omega
      have h1 : ¬ (2 * t + j.val < 3 * t ∧ 4 * t ≤ 3 * t + k.val ∧ 3 * t + k.val < 5 * t) := by omega
      have h2 : ¬ (t + i.val < t ∧ (3 * t + k.val < t ∨ 5 * t < 3 * t + k.val)) := by omega
      have h3 : ¬ (2 * t ≤ t + i.val ∧ t + i.val < 3 * t ∧ (3 * t + k.val < 3 * t ∨ 5 * t < 3 * t + k.val)) := by omega
      have h4 : ¬ (3 * t ≤ t + i.val ∧ t + i.val < 4 * t) := by omega
      have h5 : ¬ ((t + i.val < t ∧ 3 * t ≤ 3 * t + k.val ∧ 3 * t + k.val < 4 * t) ∨
          (3 * t ≤ 2 * t + j.val ∧ 4 * t ≤ 3 * t + k.val ∧ 3 * t + k.val < 5 * t ∧ true = false)) := by
        rintro (⟨ha', _⟩ | ⟨_, _, _, hf⟩)
        · omega
        · cases hf
      simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
    · have ha : (bobClause t ht B i j k).1.a.val = 2 * t + j.val := by simp [bobClause, hB, varY]
      have hb : (bobClause t ht B i j k).1.b.val = 3 * t + k.val := by simp [bobClause, hB, varZ]
      have hc : (bobClause t ht B i j k).1.c.val = 4 * t + i.val := by simp [bobClause, hB, varU]
      have hp : (bobClause t ht B i j k).2.1 = true := by simp [bobClause, hB]
      unfold clauseGroupTag; dsimp only; rw [ha, hb, hc, hp]
      have h0 : ¬ (4 * t + i.val = 5 * t) := by omega
      have h1 : ¬ (3 * t + k.val < 3 * t ∧ 4 * t ≤ 4 * t + i.val ∧ 4 * t + i.val < 5 * t) := by omega
      have h2 : ¬ (2 * t + j.val < t ∧ (4 * t + i.val < t ∨ 5 * t < 4 * t + i.val)) := by omega
      have h3 : ¬ (2 * t ≤ 2 * t + j.val ∧ 2 * t + j.val < 3 * t ∧ (4 * t + i.val < 3 * t ∨ 5 * t < 4 * t + i.val)) := by omega
      have h4 : ¬ (3 * t ≤ 2 * t + j.val ∧ 2 * t + j.val < 4 * t) := by omega
      have h5 : ¬ ((2 * t + j.val < t ∧ 3 * t ≤ 4 * t + i.val ∧ 4 * t + i.val < 4 * t) ∨
          (3 * t ≤ 3 * t + k.val ∧ 4 * t ≤ 4 * t + i.val ∧ 4 * t + i.val < 5 * t ∧ true = false)) := by
        rintro (⟨ha', _⟩ | ⟨_, _, _, hf⟩)
        · omega
        · cases hf
      simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
  have h01 : (eqClauses t ht ++ anchorDisjClauses t ht).Nodup :=
    nodup_append_disjoint_tag (clauseGroupTag t) 1 _ _ hnd_eq hnd_anc
      (fun x hx => by rw [htag0 x hx]; decide) htag1
  have h012 : (eqClauses t ht ++ anchorDisjClauses t ht ++ chainX t ht).Nodup :=
    nodup_append_disjoint_tag (clauseGroupTag t) 2 _ _ h01 hnd_cx
      (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · rw [htag0 x h]; decide
        · rw [htag1 x h]; decide) htag2
  have h0123 : (eqClauses t ht ++ anchorDisjClauses t ht ++ chainX t ht ++ chainY t ht).Nodup :=
    nodup_append_disjoint_tag (clauseGroupTag t) 3 _ _ h012 hnd_cy
      (fun x hx => by
        rcases List.mem_append.mp hx with hx' | h
        · rcases List.mem_append.mp hx' with h | h
          · rw [htag0 x h]; decide
          · rw [htag1 x h]; decide
        · rw [htag2 x h]; decide) htag3
  have h01234 : (eqClauses t ht ++ anchorDisjClauses t ht ++ chainX t ht ++ chainY t ht ++ chainZ t ht).Nodup :=
    nodup_append_disjoint_tag (clauseGroupTag t) 4 _ _ h0123 hnd_cz
      (fun x hx => by
        rcases List.mem_append.mp hx with hx' | h
        · rcases List.mem_append.mp hx' with hx'' | h
          · rcases List.mem_append.mp hx'' with h | h
            · rw [htag0 x h]; decide
            · rw [htag1 x h]; decide
          · rw [htag2 x h]; decide
        · rw [htag3 x h]; decide) htag4
  have h012345 : (eqClauses t ht ++ anchorDisjClauses t ht ++ chainX t ht ++ chainY t ht ++ chainZ t ht ++ aliceList).Nodup :=
    nodup_append_disjoint_tag (clauseGroupTag t) 5 _ _ h01234 hnd_alice
      (fun x hx => by
        rcases List.mem_append.mp hx with hx1 | h
        · rcases List.mem_append.mp hx1 with hx2 | h
          · rcases List.mem_append.mp hx2 with hx3 | h
            · rcases List.mem_append.mp hx3 with h | h
              · rw [htag0 x h]; decide
              · rw [htag1 x h]; decide
            · rw [htag2 x h]; decide
          · rw [htag3 x h]; decide
        · rw [htag4 x h]; decide) htag5
  unfold disjFormula
  exact nodup_append_disjoint_tag (clauseGroupTag t) 6 _ _ h012345 hnd_bob
    (fun x hx => by
      rcases List.mem_append.mp hx with hx0 | h
      · rcases List.mem_append.mp hx0 with hx1 | h
        · rcases List.mem_append.mp hx1 with hx2 | h
          · rcases List.mem_append.mp hx2 with hx3 | h
            · rcases List.mem_append.mp hx3 with h | h
              · rw [htag0 x h]; decide
              · rw [htag1 x h]; decide
            · rw [htag2 x h]; decide
          · rw [htag3 x h]; decide
        · rw [htag4 x h]; decide
      · rw [htag5 x h]; decide) htag6

/-- Every single one of the `8 * t - 8` variables occurs in a fixed base clause of `disjFormula`. -/
theorem disjFormula_all_vars_occur (t : Nat) (ht : 3 ≤ t) (A B : Fin (t ^ 3) → Bool)
    (w : Fin (disjVars t)) :
    ∃ cl ∈ disjFormula t ht A B, cl.1.a = w ∨ cl.1.b = w ∨ cl.1.c = w := by
  have hmem_base : ∀ cl,
      (cl ∈ eqClauses t ht ∨ cl ∈ anchorDisjClauses t ht ∨
       cl ∈ chainX t ht ∨ cl ∈ chainY t ht ∨ cl ∈ chainZ t ht) →
      cl ∈ disjFormula t ht A B := by
    intro cl h
    unfold disjFormula
    rcases h with h | h | h | h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ h))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ h)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have hwlt : w.val < 8 * t - 8 := w.isLt
  by_cases h1 : w.val < t
  · let i : Fin t := ⟨w.val, h1⟩
    rcases orChainClauses_b_occurs t ht (varX t ht) (varHX t ht) _ _ _ i with ⟨cl, hcl, hocc⟩
    exact ⟨cl, hmem_base cl (Or.inr (Or.inr (Or.inl hcl))), by
      have : varX t ht i = w := Fin.ext rfl; rwa [this] at hocc⟩
  · by_cases h2 : w.val < 2 * t
    · let i : Fin t := ⟨w.val - t, by omega⟩
      have hm : (⟨varX t ht i, varXp t ht i, varP t ht,
          by unfold varX varXp; dsimp only; omega,
          by unfold varXp varP; dsimp only; have := i.isLt; omega⟩, (true, false, false)) ∈ eqClauses t ht := by
        unfold eqClauses
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩
      refine ⟨_, hmem_base _ (Or.inl hm), Or.inr (Or.inl (Fin.ext ?_))⟩
      unfold varXp; dsimp only [i]; omega
    · by_cases h3 : w.val < 3 * t
      · let j : Fin t := ⟨w.val - 2 * t, by omega⟩
        rcases orChainClauses_b_occurs t ht (varY t ht) (varHY t ht) _ _ _ j with ⟨cl, hcl, hocc⟩
        exact ⟨cl, hmem_base cl (Or.inr (Or.inr (Or.inr (Or.inl hcl)))), by
          have : varY t ht j = w := Fin.ext (by unfold varY; dsimp only [j]; omega)
          rwa [this] at hocc⟩
      · by_cases h4 : w.val < 4 * t
        · let k : Fin t := ⟨w.val - 3 * t, by omega⟩
          rcases orChainClauses_b_occurs t ht (varZ t ht) (varHZ t ht) _ _ _ k with ⟨cl, hcl, hocc⟩
          exact ⟨cl, hmem_base cl (Or.inr (Or.inr (Or.inr (Or.inr hcl)))), by
            have : varZ t ht k = w := Fin.ext (by unfold varZ; dsimp only [k]; omega)
            rwa [this] at hocc⟩
        · by_cases h5 : w.val < 5 * t
          · let i : Fin t := ⟨w.val - 4 * t, by omega⟩
            have hm : (⟨varY t ht ⟨0, by omega⟩, varY t ht ⟨1, by omega⟩, varU t ht i,
                by unfold varY; dsimp only; omega, by unfold varY varU; dsimp only; omega⟩, (false, false, false)) ∈
                anchorDisjClauses t ht := by
              unfold anchorDisjClauses
              exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
            refine ⟨_, hmem_base _ (Or.inr (Or.inl hm)), Or.inr (Or.inr (Fin.ext ?_))⟩
            unfold varU; dsimp only [i]; omega
          · by_cases h6 : w.val = 5 * t
            · let i : Fin t := ⟨0, by omega⟩
              have hm : (⟨varX t ht i, varXp t ht i, varP t ht,
                  by unfold varX varXp; dsimp only; omega,
                  by unfold varXp varP; dsimp only; have := i.isLt; omega⟩, (true, false, false)) ∈ eqClauses t ht := by
                unfold eqClauses
                exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩
              refine ⟨_, hmem_base _ (Or.inl hm), Or.inr (Or.inr (Fin.ext ?_))⟩
              unfold varP; dsimp only; omega
            · by_cases h7 : w.val < 6 * t - 2
              · let j : Fin (t - 3) := ⟨w.val - (5 * t + 1), by omega⟩
                rcases orChainClauses_h_occurs t ht (varX t ht) (varHX t ht) _ _ _ j with ⟨cl, hcl, hocc⟩
                exact ⟨cl, hmem_base cl (Or.inr (Or.inr (Or.inl hcl))), by
                  have : varHX t ht j = w := Fin.ext (by unfold varHX; dsimp only [j]; omega)
                  rwa [this] at hocc⟩
              · by_cases h8 : w.val < 7 * t - 5
                · let j : Fin (t - 3) := ⟨w.val - (6 * t - 2), by omega⟩
                  rcases orChainClauses_h_occurs t ht (varY t ht) (varHY t ht) _ _ _ j with ⟨cl, hcl, hocc⟩
                  exact ⟨cl, hmem_base cl (Or.inr (Or.inr (Or.inr (Or.inl hcl)))), by
                    have : varHY t ht j = w := Fin.ext (by unfold varHY; dsimp only [j]; omega)
                    rwa [this] at hocc⟩
                · let j : Fin (t - 3) := ⟨w.val - (7 * t - 5), by omega⟩
                  rcases orChainClauses_h_occurs t ht (varZ t ht) (varHZ t ht) _ _ _ j with ⟨cl, hcl, hocc⟩
                  exact ⟨cl, hmem_base cl (Or.inr (Or.inr (Or.inr (Or.inr hcl)))), by
                    have : varHZ t ht j = w := Fin.ext (by unfold varHZ; dsimp only [j]; omega)
                    rwa [this] at hocc⟩

/-- **v22 Lemma 3 (Exact Set-Disjointness Equisatisfiability):**
    `disjFormula t ht A B` is satisfiable iff `A` and `B` share a common `1` coordinate
    (i.e. iff `disjMat (t ^ 3) A B = false`). -/
theorem disjFormula_sat_iff (t : Nat) (ht : 3 ≤ t) (A B : Fin (t ^ 3) → Bool) :
    (∃ α : Fin (disjVars t) → Bool, ∀ cl ∈ disjFormula t ht A B, evalClause cl α = true) ↔
    disjMat (t ^ 3) A B = false := by
  have hdisj_iff : disjMat (t ^ 3) A B = false ↔ ∃ h : Fin (t ^ 3), A h = true ∧ B h = true := by
    unfold disjMat
    constructor
    · intro hf
      exact Classical.byContradiction (fun hno => by
        have hall : (List.finRange (t ^ 3)).all (fun h => !(A h && B h)) = true := by
          rw [List.all_eq_true]; intro h _
          cases ha : A h <;> cases hb : B h
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨h, ha, hb⟩ hno
        rw [hall] at hf; cases hf)
    · rintro ⟨h, ha, hb⟩
      cases hval : (List.finRange (t ^ 3)).all (fun h => !(A h && B h))
      · rfl
      · exfalso
        have hm := (List.all_eq_true.mp hval) h (List.mem_finRange h)
        simp [ha, hb] at hm
  rw [hdisj_iff]
  constructor
  · rintro ⟨α, hsat⟩
    have hsat_eq : ∀ cl ∈ eqClauses t ht, evalClause cl α = true := fun cl h =>
      hsat cl (by unfold disjFormula; exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))))
    have hsat_cx : ∀ cl ∈ chainX t ht, evalClause cl α = true := fun cl h =>
      hsat cl (by unfold disjFormula; exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
    have hsat_cy : ∀ cl ∈ chainY t ht, evalClause cl α = true := fun cl h =>
      hsat cl (by unfold disjFormula; exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ h))))
    have hsat_cz : ∀ cl ∈ chainZ t ht, evalClause cl α = true := fun cl h =>
      hsat cl (by unfold disjFormula; exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ h)))
    have hsat_al : ∀ i j k : Fin t, evalClause (aliceClause t ht A i j k) α = true := fun i j k =>
      hsat _ (by unfold disjFormula; exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨(i, j, k), mem_allIndexTriples i j k, rfl⟩)))
    have hsat_bo : ∀ i j k : Fin t, evalClause (bobClause t ht B i j k) α = true := fun i j k =>
      hsat _ (by
        unfold disjFormula
        exact List.mem_append_right _ (List.mem_map.mpr ⟨(i, j, k), mem_allIndexTriples i j k, rfl⟩))
    have hXeq : ∀ i : Fin t, α (varX t ht i) = α (varXp t ht i) := by
      intro i
      let tr : Triple (disjVars t) :=
        ⟨varX t ht i, varXp t ht i, varP t ht,
         by unfold varX varXp; dsimp only; omega,
         by unfold varXp varP; dsimp only; have := i.isLt; omega⟩
      have hc1 : evalClause (tr, (true, false, false)) α = true :=
        hsat_eq _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩)
      have hc2 : evalClause (tr, (true, false, true)) α = true :=
        hsat_eq _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      have hc3 : evalClause (tr, (false, true, false)) α = true :=
        hsat_eq _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
      have hc4 : evalClause (tr, (false, true, true)) α = true :=
        hsat_eq _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
      unfold evalClause at hc1 hc2 hc3 hc4; dsimp only [tr] at hc1 hc2 hc3 hc4
      cases hx : α (varX t ht i) <;> cases hxp : α (varXp t ht i) <;> cases hp : α (varP t ht) <;>
        simp [hx, hxp, hp] at hc1 hc2 hc3 hc4 ⊢
    rcases orChainClauses_sat_forward t ht (varX t ht) (varHX t ht) _ _ _ α hsat_cx with ⟨i0, hi0⟩
    rcases orChainClauses_sat_forward t ht (varY t ht) (varHY t ht) _ _ _ α hsat_cy with ⟨j0, hj0⟩
    rcases orChainClauses_sat_forward t ht (varZ t ht) (varHZ t ht) _ _ _ α hsat_cz with ⟨k0, hk0⟩
    refine ⟨tripleIdx i0 j0 k0, ?_, ?_⟩
    · have ha := hsat_al i0 j0 k0
      unfold aliceClause at ha
      cases hA : A (tripleIdx i0 j0 k0)
      · simp only [hA, Bool.false_eq_true, ↓reduceIte, evalClause, hi0, hj0, hk0] at ha
        cases ha
      · rfl
    · have hb := hsat_bo i0 j0 k0
      unfold bobClause at hb
      cases hB : B (tripleIdx i0 j0 k0)
      · have hi0' : α (varXp t ht i0) = true := (hXeq i0).symm.trans hi0
        simp only [hB, Bool.false_eq_true, ↓reduceIte, evalClause, hi0', hj0, hk0] at hb
        cases hb
      · rfl
  · rintro ⟨idx, hA, hB⟩
    rcases tripleIdx_surj (by omega : 0 < t) idx with ⟨i0, j0, k0, rfl⟩
    let α : Fin (disjVars t) → Bool := fun w =>
      if w.val < t then decide (w.val = i0.val)
      else if w.val < 2 * t then decide (w.val - t = i0.val)
      else if w.val < 3 * t then decide (w.val - 2 * t = j0.val)
      else if w.val < 4 * t then decide (w.val - 3 * t = k0.val)
      else if w.val < 5 * t then true
      else if w.val = 5 * t then false
      else if w.val < 6 * t - 2 then decide ((w.val - (5 * t + 1)) + 2 ≤ i0.val)
      else if w.val < 7 * t - 5 then decide ((w.val - (6 * t - 2)) + 2 ≤ j0.val)
      else decide ((w.val - (7 * t - 5)) + 2 ≤ k0.val)
    have hαX : ∀ i : Fin t, α (varX t ht i) = decide (i = i0) := fun i => by
      have hi := i.isLt
      simp only [α, varX, hi, ↓reduceIte]
      by_cases h : i = i0
      · subst h; simp
      · have hne : i.val ≠ i0.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    have hαXp : ∀ i : Fin t, α (varXp t ht i) = decide (i = i0) := fun i => by
      have hi := i.isLt
      have h1 : ¬ (t + i.val < t) := by omega
      have h2 : t + i.val < 2 * t := by omega
      simp only [α, varXp, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      by_cases h : i = i0
      · subst h; simp
      · have hne : i.val ≠ i0.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    have hαY : ∀ j : Fin t, α (varY t ht j) = decide (j = j0) := fun j => by
      have hj := j.isLt
      have h1 : ¬ (2 * t + j.val < t) := by omega
      have h2 : ¬ (2 * t + j.val < 2 * t) := by omega
      have h3 : 2 * t + j.val < 3 * t := by omega
      simp only [α, varY, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
      by_cases h : j = j0
      · subst h; simp
      · have hne : j.val ≠ j0.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    have hαZ : ∀ k : Fin t, α (varZ t ht k) = decide (k = k0) := fun k => by
      have hk := k.isLt
      have h1 : ¬ (3 * t + k.val < t) := by omega
      have h2 : ¬ (3 * t + k.val < 2 * t) := by omega
      have h3 : ¬ (3 * t + k.val < 3 * t) := by omega
      have h4 : 3 * t + k.val < 4 * t := by omega
      simp only [α, varZ, h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]
      by_cases h : k = k0
      · subst h; simp
      · have hne : k.val ≠ k0.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    have hαU : ∀ i : Fin t, α (varU t ht i) = true := fun i => by
      have hi := i.isLt
      have h1 : ¬ (4 * t + i.val < t) := by omega
      have h2 : ¬ (4 * t + i.val < 2 * t) := by omega
      have h3 : ¬ (4 * t + i.val < 3 * t) := by omega
      have h4 : ¬ (4 * t + i.val < 4 * t) := by omega
      have h5 : 4 * t + i.val < 5 * t := by omega
      simp only [α, varU, h1, h2, h3, h4, h5, ↓reduceIte]
    have hαHX : ∀ j : Fin (t - 3), α (varHX t ht j) = decide (j.val + 2 ≤ i0.val) := fun j => by
      have hj := j.isLt
      have h1 : ¬ (5 * t + 1 + j.val < t) := by omega
      have h2 : ¬ (5 * t + 1 + j.val < 2 * t) := by omega
      have h3 : ¬ (5 * t + 1 + j.val < 3 * t) := by omega
      have h4 : ¬ (5 * t + 1 + j.val < 4 * t) := by omega
      have h5 : ¬ (5 * t + 1 + j.val < 5 * t) := by omega
      have h6 : ¬ (5 * t + 1 + j.val = 5 * t) := by omega
      have h7 : 5 * t + 1 + j.val < 6 * t - 2 := by omega
      simp only [α, varHX, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Nat.add_sub_cancel_left]
    have hαHY : ∀ j : Fin (t - 3), α (varHY t ht j) = decide (j.val + 2 ≤ j0.val) := fun j => by
      have hj := j.isLt
      have h1 : ¬ (6 * t - 2 + j.val < t) := by omega
      have h2 : ¬ (6 * t - 2 + j.val < 2 * t) := by omega
      have h3 : ¬ (6 * t - 2 + j.val < 3 * t) := by omega
      have h4 : ¬ (6 * t - 2 + j.val < 4 * t) := by omega
      have h5 : ¬ (6 * t - 2 + j.val < 5 * t) := by omega
      have h6 : ¬ (6 * t - 2 + j.val = 5 * t) := by omega
      have h7 : ¬ (6 * t - 2 + j.val < 6 * t - 2) := by omega
      have h8 : 6 * t - 2 + j.val < 7 * t - 5 := by omega
      simp only [α, varHY, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Nat.add_sub_cancel_left]
    have hαHZ : ∀ j : Fin (t - 3), α (varHZ t ht j) = decide (j.val + 2 ≤ k0.val) := fun j => by
      have hj := j.isLt
      have h1 : ¬ (7 * t - 5 + j.val < t) := by omega
      have h2 : ¬ (7 * t - 5 + j.val < 2 * t) := by omega
      have h3 : ¬ (7 * t - 5 + j.val < 3 * t) := by omega
      have h4 : ¬ (7 * t - 5 + j.val < 4 * t) := by omega
      have h5 : ¬ (7 * t - 5 + j.val < 5 * t) := by omega
      have h6 : ¬ (7 * t - 5 + j.val = 5 * t) := by omega
      have h7 : ¬ (7 * t - 5 + j.val < 6 * t - 2) := by omega
      have h8 : ¬ (7 * t - 5 + j.val < 7 * t - 5) := by omega
      simp only [α, varHZ, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Nat.add_sub_cancel_left]
    refine ⟨α, fun cl hcl => ?_⟩
    unfold disjFormula at hcl
    simp only [List.mem_append] at hcl
    rcases hcl with (((((heq | hanc) | hcx) | hcy) | hcz) | hal) | hbo
    · rcases List.mem_flatMap.mp heq with ⟨i, _, hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;>
        (unfold evalClause; dsimp only; rw [hαX i, hαXp i]; cases decide (i = i0) <;> simp)
    · rcases List.mem_map.mp hanc with ⟨i, _, rfl⟩
      unfold evalClause; dsimp only; rw [hαU i]; simp
    · exact orChainClauses_sat_backward t ht (varX t ht) (varHX t ht) _ _ _ α i0
        (by rw [hαX i0]; simp) hαHX cl hcx
    · exact orChainClauses_sat_backward t ht (varY t ht) (varHY t ht) _ _ _ α j0
        (by rw [hαY j0]; simp) hαHY cl hcy
    · exact orChainClauses_sat_backward t ht (varZ t ht) (varHZ t ht) _ _ _ α k0
        (by rw [hαZ k0]; simp) hαHZ cl hcz
    · rcases List.mem_map.mp hal with ⟨⟨i, j, k⟩, _, rfl⟩
      unfold aliceClause
      cases hAv : A (tripleIdx i j k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold evalClause; dsimp only; rw [hαX i, hαY j, hαZ k]
        by_cases hi : i = i0 <;> by_cases hj : j = j0 <;> by_cases hk : k = k0
        · subst hi; subst hj; subst hk; rw [hA] at hAv; cases hAv
        · simp [hk]
        · simp [hj]
        · simp [hj]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      · simp only [↓reduceIte]
        unfold evalClause; dsimp only; rw [hαU i]; simp
    · rcases List.mem_map.mp hbo with ⟨⟨i, j, k⟩, _, rfl⟩
      unfold bobClause
      cases hBv : B (tripleIdx i j k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold evalClause; dsimp only; rw [hαXp i, hαY j, hαZ k]
        by_cases hi : i = i0 <;> by_cases hj : j = j0 <;> by_cases hk : k = k0
        · subst hi; subst hj; subst hk; rw [hB] at hBv; cases hBv
        · simp [hk]
        · simp [hj]
        · simp [hj]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      · simp only [↓reduceIte]
        unfold evalClause; dsimp only; rw [hαU i]; simp

/-- Presence-mask representation of `disjFormula t ht A B` inside `Fin (clauseCount (disjVars t)) → Bool`. -/
def disjClauseMask (t : Nat) (ht : 3 ≤ t) (A B : Fin (t ^ 3) → Bool) :
    Fin (clauseCount (disjVars t)) → Bool :=
  fun m => decide (clauseOf (disjVars t) m ∈ disjFormula t ht A B)

theorem disjClauseMask_weight_eq (t : Nat) (ht : 3 ≤ t) (A B : Fin (t ^ 3) → Bool) :
    ((List.finRange (clauseCount (disjVars t))).filter (disjClauseMask t ht A B)).length =
      disjClauses t := by
  let idxs := (disjFormula t ht A B).map (idxOf (disjVars t))
  have hnd_idxs : idxs.Nodup :=
    nodup_map_of_inj (idxOf (disjVars t))
      (fun c1 c2 h => by have := congrArg (clauseOf (disjVars t)) h; simpa using this)
      (disjFormula t ht A B) (disjFormula_nodup t ht A B)
  have hmem_iff : ∀ m, m ∈ (List.finRange (clauseCount (disjVars t))).filter (disjClauseMask t ht A B) ↔ m ∈ idxs := by
    intro m
    rw [List.mem_filter]
    constructor
    · rintro ⟨_, hm⟩
      unfold disjClauseMask at hm
      exact List.mem_map.mpr ⟨clauseOf (disjVars t) m, of_decide_eq_true hm, idxOf_clauseOf _ m⟩
    · intro hm
      rcases List.mem_map.mp hm with ⟨cl, hcl, rfl⟩
      refine ⟨List.mem_finRange _, ?_⟩
      unfold disjClauseMask; simp [hcl]
  have hle1 := nodup_length_le_of_cover' id _ idxs
    (nodup_filter _ _ (List.nodup_finRange _))
    (fun m hm => ⟨m, (hmem_iff m).mp hm, rfl⟩)
  have hle2 := nodup_length_le_of_cover' id idxs _ hnd_idxs
    (fun m hm => ⟨m, (hmem_iff m).mpr hm, rfl⟩)
  have hlen : idxs.length = disjClauses t := by
    rw [List.length_map, disjFormula_length]
  omega

theorem satMask_disjClauseMask (t : Nat) (ht : 3 ≤ t) (A B : Fin (t ^ 3) → Bool) :
    satMask (disjVars t) (disjClauseMask t ht A B) = !disjMat (t ^ 3) A B := by
  have hiff : satMask (disjVars t) (disjClauseMask t ht A B) = true ↔
      disjMat (t ^ 3) A B = false := by
    rw [satMask_eq_true_iff, ← disjFormula_sat_iff t ht A B]
    constructor
    · rintro ⟨α, hα⟩
      refine ⟨α, fun cl hcl => ?_⟩
      have hm : disjClauseMask t ht A B (idxOf (disjVars t) cl) = true := by
        unfold disjClauseMask; simp [hcl]
      have hev := hα (idxOf (disjVars t) cl) hm
      simpa using hev
    · rintro ⟨α, hα⟩
      refine ⟨α, fun m hm => ?_⟩
      unfold disjClauseMask at hm
      exact hα (clauseOf (disjVars t) m) (of_decide_eq_true hm)
  cases h1 : satMask (disjVars t) (disjClauseMask t ht A B) <;> cases h2 : disjMat (t ^ 3) A B
  · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
  · rfl
  · rfl
  · exact absurd (hiff.mp h1) (by rw [h2]; decide)

/-! ### 3. Unconditional High-Degree Output-Row Rank Tradeoff (`v22 Theorem 4`) -/

/-- The list of `2^q - 1` nonzero truth-table row indices on `Fin q → Bool`. -/
def nonzeroRowList (q : Nat) : List (Fin q → Bool) :=
  (allAssignments q).filter (fun y => decide (y ≠ zeroRow q))

theorem nodup_nonzeroRowList (q : Nat) : (nonzeroRowList q).Nodup :=
  nodup_filter _ _ (nodup_allAssignments q)

theorem length_nonzeroRowList (q : Nat) : (nonzeroRowList q).length = 2 ^ q - 1 := by
  rcases list_split_mem (zeroRow q) (allAssignments q) (mem_allAssignments q (zeroRow q)) with
    ⟨l1, l2, hsplit⟩
  have hnd := nodup_allAssignments q
  rw [hsplit, nodup_append_iff] at hnd
  rw [List.nodup_cons] at hnd
  have hfilt1 : l1.filter (fun y => decide (y ≠ zeroRow q)) = l1 :=
    List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun h => hnd.2.2 y hy (h ▸ List.mem_cons_self)))
  have hfilt2 : l2.filter (fun y => decide (y ≠ zeroRow q)) = l2 :=
    List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun h => hnd.2.1.1 (h ▸ hy)))
  have htot := allAssignments_length q
  rw [hsplit, List.length_append, List.length_cons] at htot
  have hdz : decide (zeroRow q ≠ zeroRow q) = false := decide_eq_false (fun h => h rfl)
  unfold nonzeroRowList
  rw [hsplit, List.filter_append, List.filter_cons, hdz, hfilt1, hfilt2]
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_append]
  omega

/-- **v22 Theorem 4 (Unconditional Output-Row Communication-Matrix Rank Tradeoff):**
    For ANY exact fixed-parameter `(q, s)` `B₂`-MCSP reduction `R` on the fixed-count 3-SAT slice
    `(8t - 8 variables, 2t^3 + 8t - 6 distinct clauses)` — with ZERO locality, ZERO complexity
    assumptions, and ARBITRARILY HIGH algebraic degree inside `A` and `B` — if every nonzero
    normalized output row `Z_y(A, B) = normTable (R (Φ(A, B))) y` has $\mathbb F_2$-rank at most
    `r y`, then `2 ^ (t ^ 3) ≤ ∏_{y ≠ 0} (1 + r y)`. -/
theorem theorem_v22_4_row_rank_prod {t q s : Nat} (ht : 3 ≤ t)
    (R : (Fin (clauseCount (disjVars t)) → Bool) → ((Fin q → Bool) → Bool))
    (hred : ∀ z, ((List.finRange (clauseCount (disjVars t))).filter z).length = disjClauses t →
      (Circuit.SizeLe (R z) s ↔ satMask (disjVars t) z = true))
    (r : (Fin q → Bool) → Nat)
    (hrank : ∀ y ∈ nonzeroRowList q,
      HasRankLe (r y) (fun A B => normTable (R (disjClauseMask t ht A B)) y)) :
    2 ^ (t ^ 3) ≤ listProd (nonzeroRowList q) (fun y => 1 + r y) := by
  let nz := nonzeroRowList q
  have hnd_nz : nz.Nodup := nodup_nonzeroRowList q
  let m := nz.length
  let Z : Fin m → (Fin (t ^ 3) → Bool) → (Fin (t ^ 3) → Bool) → Bool :=
    fun j A B => normTable (R (disjClauseMask t ht A B)) (nz.get j)
  let Rvec : Fin m → Nat := fun j => r (nz.get j)
  have hZ : ∀ j, HasRankLe (Rvec j) (Z j) := fun j => hrank (nz.get j) (List.get_mem nz j)
  let recon : (Fin m → Bool) → ((Fin q → Bool) → Bool) := fun bits y =>
    if hy : y ∈ nz then bits (findIdxIn nz y hy) else false
  let Δ : (Fin m → Bool) → Bool := fun bits => !decideMCSP q s (recon bits)
  have hfac : ∀ A B, disjMat (t ^ 3) A B = Δ (fun j => Z j A B) := by
    intro A B
    have hrec_eq : recon (fun j => Z j A B) = normTable (R (disjClauseMask t ht A B)) := by
      funext y
      unfold recon
      by_cases hy : y ∈ nz
      · simp only [hy, ↓reduceDIte, Z, get_findIdxIn]
      · simp only [hy, ↓reduceDIte]
        have hy0 : y = zeroRow q := by
          exact Classical.byContradiction (fun hne => hy (List.mem_filter.mpr
            ⟨mem_allAssignments q y, decide_eq_true hne⟩))
        subst hy0; simp [normTable]
    unfold Δ
    rw [hrec_eq]
    have hiff : decideMCSP q s (normTable (R (disjClauseMask t ht A B))) = true ↔
        disjMat (t ^ 3) A B = false := by
      rw [decideMCSP_eq_true_iff, sizeLe_normTable_iff,
          hred _ (disjClauseMask_weight_eq t ht A B), satMask_disjClauseMask]
      cases disjMat (t ^ 3) A B <;> simp
    cases h1 : disjMat (t ^ 3) A B <;> cases h2 : decideMCSP q s (normTable (R (disjClauseMask t ht A B)))
    · exact absurd (hiff.mpr h1) (by rw [h2]; decide)
    · rfl
    · rfl
    · exact absurd (hiff.mp h2) (by rw [h1]; decide)
  have hcomp := hasRankLe_comp_bool m Z Rvec hZ Δ
  have hdisj_rank : HasRankLe (listProd (List.finRange m) (fun j => 1 + Rvec j)) (disjMat (t ^ 3)) := by
    have heq : (fun A B => Δ (fun j => Z j A B)) = disjMat (t ^ 3) := by
      funext A B; exact (hfac A B).symm
    rwa [heq] at hcomp
  have hge := rank_disjMat_ge hdisj_rank
  have hprod_eq : listProd (List.finRange m) (fun j => 1 + Rvec j) =
      listProd nz (fun y => 1 + r y) := by
    have hgen : ∀ (l : List (Fin q → Bool)),
        listProd (List.finRange l.length) (fun j => 1 + r (l.get j)) =
          listProd l (fun y => 1 + r y) := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih =>
        have hfr : List.finRange (a :: rest).length =
            ⟨0, by simp⟩ :: (List.finRange rest.length).map Fin.succ := List.finRange_succ
        rw [hfr, listProd_cons, listProd_map, listProd_cons]
        have h0 : (a :: rest).get ⟨0, by simp⟩ = a := rfl
        have ht' : listProd (List.finRange rest.length) (fun j => 1 + r ((a :: rest).get j.succ)) =
            listProd (List.finRange rest.length) (fun j => 1 + r (rest.get j)) := rfl
        rw [h0, ht', ih]
    exact hgen nz
  rwa [hprod_eq] at hge

/-- **v22 Theorem 4 Uniform-Rank Corollary:**
    If every normalized output row is an XOR of at most `R_max` arbitrary-degree products
    `u(A) && v(B)`, then `2 ^ (t ^ 3) ≤ (1 + R_max) ^ (2 ^ q - 1)`. -/
theorem theorem_v22_4_uniform_rank {t q s R_max : Nat} (ht : 3 ≤ t)
    (R : (Fin (clauseCount (disjVars t)) → Bool) → ((Fin q → Bool) → Bool))
    (hred : ∀ z, ((List.finRange (clauseCount (disjVars t))).filter z).length = disjClauses t →
      (Circuit.SizeLe (R z) s ↔ satMask (disjVars t) z = true))
    (hrank : ∀ y ∈ nonzeroRowList q,
      HasRankLe R_max (fun A B => normTable (R (disjClauseMask t ht A B)) y)) :
    2 ^ (t ^ 3) ≤ (1 + R_max) ^ (2 ^ q - 1) := by
  have h := theorem_v22_4_row_rank_prod ht R hred (fun _ => R_max) hrank
  rwa [listProd_const, length_nonzeroRowList] at h

/-! ### 4. Unconditional Mixed-Difference vs. Circuit-Budget Tradeoff (`v22 Theorem 5`) -/

/-- Baseline inputs `A0 = 0^K` and `B0 = 1^K`. -/
def allFalseVec (K : Nat) : Fin K → Bool := fun _ => false
def allTrueVec (K : Nat) : Fin K → Bool := fun _ => true

/-- Mixed difference `D(A, B) = Z(A, B) ⊕ Z(A, B0) ⊕ Z(A0, B) ⊕ Z(A0, B0)`. -/
def mixedDiff {K q : Nat}
    (Z : (Fin K → Bool) → (Fin K → Bool) → ((Fin q → Bool) → Bool))
    (A B : Fin K → Bool) : (Fin q → Bool) → Bool :=
  fun y => Z A B y ^^ Z A (allTrueVec K) y ^^ Z (allFalseVec K) B y ^^ Z (allFalseVec K) (allTrueVec K) y

private theorem length_nonzero_assignments (K : Nat) :
    ((allAssignments K).filter (fun A => decide (A ≠ allFalseVec K))).length = 2 ^ K - 1 := by
  rcases list_split_mem (allFalseVec K) (allAssignments K) (mem_allAssignments K (allFalseVec K)) with
    ⟨l1, l2, hsplit⟩
  have hnd := nodup_allAssignments K
  rw [hsplit, nodup_append_iff] at hnd
  rw [List.nodup_cons] at hnd
  have hfilt1 : l1.filter (fun A => decide (A ≠ allFalseVec K)) = l1 :=
    List.filter_eq_self.mpr (fun A hA => decide_eq_true (fun h => hnd.2.2 A hA (h ▸ List.mem_cons_self)))
  have hfilt2 : l2.filter (fun A => decide (A ≠ allFalseVec K)) = l2 :=
    List.filter_eq_self.mpr (fun A hA => decide_eq_true (fun h => hnd.2.1.1 (h ▸ hA)))
  have htot := allAssignments_length K
  rw [hsplit, List.length_append, List.length_cons] at htot
  have hdz : decide (allFalseVec K ≠ allFalseVec K) = false := decide_eq_false (fun h => h rfl)
  rw [hsplit, List.filter_append, List.filter_cons, hdz, hfilt1, hfilt2]
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_append]
  omega

/-- **v22 Theorem 5 (Unconditional Mixed-Difference vs. Circuit-Budget Tradeoff):**
    If the mixed-difference functions `B ↦ mixedDiff Z A B` (as `A` varies) all belong to a list
    `P_list` of size `P`, then EVERY exact `(q, s)` `B₂`-MCSP reduction on the fixed-count
    disjointness slice obeys `2 ^ (t ^ 3) - 1 ≤ P_list.length * circuitCountBound q s`. -/
theorem theorem_v22_5_mixed_diff_budget {t q s : Nat} (ht : 3 ≤ t)
    (R : (Fin (clauseCount (disjVars t)) → Bool) → ((Fin q → Bool) → Bool))
    (hred : ∀ z, ((List.finRange (clauseCount (disjVars t))).filter z).length = disjClauses t →
      (Circuit.SizeLe (R z) s ↔ satMask (disjVars t) z = true))
    (P_list : List ((Fin (t ^ 3) → Bool) → ((Fin q → Bool) → Bool)))
    (hP : ∀ A : Fin (t ^ 3) → Bool,
      mixedDiff (fun A' B' => normTable (R (disjClauseMask t ht A' B'))) A ∈ P_list) :
    2 ^ (t ^ 3) - 1 ≤ P_list.length * circuitCountBound q s := by
  let K := t ^ 3
  let Z : (Fin K → Bool) → (Fin K → Bool) → ((Fin q → Bool) → Bool) :=
    fun A B => normTable (R (disjClauseMask t ht A B))
  let nonzeros := (allAssignments K).filter (fun A => decide (A ≠ allFalseVec K))
  have hnd_nz : nonzeros.Nodup := nodup_filter _ _ (nodup_allAssignments K)
  have hbase_yes : ∀ A ∈ nonzeros, Circuit.SizeLe (Z A (allTrueVec K)) s := by
    intro A hA
    have hne : A ≠ allFalseVec K := of_decide_eq_true (List.mem_filter.mp hA).2
    have hex : ∃ h0 : Fin K, A h0 = true := by
      exact Classical.byContradiction (fun hno => hne (funext (fun h => by
        cases hv : A h
        · rfl
        · exact absurd ⟨h, hv⟩ hno)))
    rcases hex with ⟨h0, hh0⟩
    rw [sizeLe_normTable_iff, hred _ (disjClauseMask_weight_eq t ht A (allTrueVec K)),
        satMask_disjClauseMask]
    have hdisj_f : disjMat K A (allTrueVec K) = false := by
      cases hval : disjMat K A (allTrueVec K)
      · rfl
      · exfalso
        unfold disjMat at hval
        have hm := (List.all_eq_true.mp hval) h0 (List.mem_finRange h0)
        simp [hh0, allTrueVec] at hm
    rw [hdisj_f]; rfl
  let pairOf : (Fin K → Bool) → (((Fin q → Bool) → Bool) × ((Fin K → Bool) → (Fin q → Bool) → Bool)) :=
    fun A => (Z A (allTrueVec K), mixedDiff Z A)
  have hinj : ∀ A1 A2, pairOf A1 = pairOf A2 → A1 = A2 := by
    intro A1 A2 heq
    have hbase_eq : Z A1 (allTrueVec K) = Z A2 (allTrueVec K) := congrArg Prod.fst heq
    have hdiff_eq : mixedDiff Z A1 = mixedDiff Z A2 := congrArg Prod.snd heq
    have hZ_all : ∀ B, Z A1 B = Z A2 B := by
      intro B; funext y
      have hd := congrFun (congrFun hdiff_eq B) y
      have hb := congrFun hbase_eq y
      unfold mixedDiff at hd
      rw [hb] at hd
      cases h1 : Z A1 B y <;> cases h2 : Z A2 B y <;>
        cases h3 : Z A2 (allTrueVec K) y <;> cases h4 : Z (allFalseVec K) B y <;>
        cases h5 : Z (allFalseVec K) (allTrueVec K) y <;>
        simp [h1, h2, h3, h4, h5] at hd ⊢
    funext h0
    let e_h : Fin K → Bool := fun h => decide (h = h0)
    have hsat_eq : satMask (disjVars t) (disjClauseMask t ht A1 e_h) =
        satMask (disjVars t) (disjClauseMask t ht A2 e_h) := by
      have hiff : satMask (disjVars t) (disjClauseMask t ht A1 e_h) = true ↔
          satMask (disjVars t) (disjClauseMask t ht A2 e_h) = true := by
        rw [← hred _ (disjClauseMask_weight_eq t ht A1 e_h),
            ← hred _ (disjClauseMask_weight_eq t ht A2 e_h),
            ← sizeLe_normTable_iff (R (disjClauseMask t ht A1 e_h)),
            ← sizeLe_normTable_iff (R (disjClauseMask t ht A2 e_h))]
        change Circuit.SizeLe (Z A1 e_h) s ↔ Circuit.SizeLe (Z A2 e_h) s
        rw [hZ_all e_h]
      cases hs1 : satMask (disjVars t) (disjClauseMask t ht A1 e_h) <;>
        cases hs2 : satMask (disjVars t) (disjClauseMask t ht A2 e_h)
      · rfl
      · exact absurd (hiff.mpr hs2) (by rw [hs1]; decide)
      · exact absurd (hiff.mp hs1) (by rw [hs2]; decide)
      · rfl
    have heval : ∀ A, satMask (disjVars t) (disjClauseMask t ht A e_h) = A h0 := by
      intro A
      rw [satMask_disjClauseMask]
      cases hAh : A h0
      · have hdt : disjMat K A e_h = true := by
          unfold disjMat; rw [List.all_eq_true]; intro h _
          by_cases hh : h = h0
          · subst hh; simp [hAh]
          · simp [e_h, hh]
        rw [hdt]; rfl
      · have hdf : disjMat K A e_h = false := by
          cases hv : disjMat K A e_h
          · rfl
          · exfalso; unfold disjMat at hv
            have hm := (List.all_eq_true.mp hv) h0 (List.mem_finRange h0)
            simp [hAh, e_h] at hm
        rw [hdf]; rfl
    rw [heval A1, heval A2] at hsat_eq
    exact hsat_eq
  let yesList := (allBoolFuns q).filter (fun f => decideMCSP q s f)
  have hyes_le : yesList.length ≤ circuitCountBound q s :=
    card_sizeLe_funcs_le yesList (nodup_filter _ _ (nodup_allBoolFuns q))
      (fun f hf => (decideMCSP_eq_true_iff q s f).mp (List.mem_filter.mp hf).2)
  let prodCover := P_list.flatMap (fun d => yesList.map (fun f => (f, d)))
  have hcov_len : prodCover.length = P_list.length * yesList.length := by
    unfold prodCover
    exact length_flatMap_const P_list _ yesList.length (fun _ _ => List.length_map _)
  have hcov : ∀ A ∈ nonzeros, ∃ p ∈ prodCover, p = pairOf A := by
    intro A hA
    have hf_yes : Z A (allTrueVec K) ∈ yesList :=
      List.mem_filter.mpr ⟨mem_allBoolFuns q _, (decideMCSP_eq_true_iff q s _).mpr (hbase_yes A hA)⟩
    exact ⟨pairOf A, List.mem_flatMap.mpr ⟨mixedDiff Z A, hP A,
      List.mem_map.mpr ⟨Z A (allTrueVec K), hf_yes, rfl⟩⟩, rfl⟩
  classical
  have hnd_imgs : (nonzeros.map pairOf).Nodup := nodup_map_of_inj pairOf hinj nonzeros hnd_nz
  have hle := nodup_length_le_of_cover' id (nonzeros.map pairOf) prodCover hnd_imgs
    (fun p hp => by
      rcases List.mem_map.mp hp with ⟨A, hA, rfl⟩
      exact hcov A hA)
  rw [List.length_map, length_nonzero_assignments, hcov_len] at hle
  exact Nat.le_trans hle (Nat.mul_le_mul_left P_list.length hyes_le)

/-- **v22 Theorem 5 (Mixed-Difference Binary Rank Corollary):**
    If the mixed-difference tensor `D(A, B)_y` has $\mathbb F_2$-rank at most `R_mix`
    between row `A` and column `(B, y)`, then `2 ^ (t ^ 3) - 1 ≤ 2 ^ R_mix * circuitCountBound q s`. -/
theorem theorem_v22_5_mixed_rank_budget {t q s R_mix : Nat} (ht : 3 ≤ t)
    (R : (Fin (clauseCount (disjVars t)) → Bool) → ((Fin q → Bool) → Bool))
    (hred : ∀ z, ((List.finRange (clauseCount (disjVars t))).filter z).length = disjClauses t →
      (Circuit.SizeLe (R z) s ↔ satMask (disjVars t) z = true))
    (U : Fin R_mix → (Fin (t ^ 3) → Bool) → Bool)
    (W : Fin R_mix → (Fin (t ^ 3) → Bool) → (Fin q → Bool) → Bool)
    (hmix : ∀ A B y,
      mixedDiff (fun A' B' => normTable (R (disjClauseMask t ht A' B'))) A B y =
        xorOver (List.finRange R_mix) (fun i => U i A && W i B y)) :
    2 ^ (t ^ 3) - 1 ≤ 2 ^ R_mix * circuitCountBound q s := by
  let P_list := (allAssignments R_mix).map (fun c B y =>
    xorOver (List.finRange R_mix) (fun i => c i && W i B y))
  have hP : ∀ A : Fin (t ^ 3) → Bool,
      mixedDiff (fun A' B' => normTable (R (disjClauseMask t ht A' B'))) A ∈ P_list := by
    intro A
    refine List.mem_map.mpr ⟨fun i => U i A, mem_allAssignments R_mix _, ?_⟩
    funext B y; exact (hmix A B y).symm
  have h := theorem_v22_5_mixed_diff_budget ht R hred P_list hP
  rwa [List.length_map, allAssignments_length] at h

/-- **v22 Theorem 5 (Separated High-Degree Encoder Budget Floor):**
    For ANY separated / XOR-additive encoder `normTable (R (Φ(A, B))) y = U A y ⊕ V B y ⊕ offset y`
    where `U` and `V` may have **arbitrarily high algebraic degree**, `P = 1` and hence
    `2 ^ (t ^ 3) - 1 ≤ circuitCountBound q s`. -/
theorem theorem_v22_5_separated_budget {t q s : Nat} (ht : 3 ≤ t)
    (R : (Fin (clauseCount (disjVars t)) → Bool) → ((Fin q → Bool) → Bool))
    (hred : ∀ z, ((List.finRange (clauseCount (disjVars t))).filter z).length = disjClauses t →
      (Circuit.SizeLe (R z) s ↔ satMask (disjVars t) z = true))
    (U V : (Fin (t ^ 3) → Bool) → ((Fin q → Bool) → Bool))
    (offset : (Fin q → Bool) → Bool)
    (hsep : ∀ A B y, normTable (R (disjClauseMask t ht A B)) y = (U A y ^^ V B y ^^ offset y)) :
    2 ^ (t ^ 3) - 1 ≤ circuitCountBound q s := by
  let P_list : List ((Fin (t ^ 3) → Bool) → ((Fin q → Bool) → Bool)) := [fun _ _ => false]
  have hP : ∀ A, mixedDiff (fun A' B' => normTable (R (disjClauseMask t ht A' B'))) A ∈ P_list := by
    intro A
    simp only [P_list, List.mem_singleton]
    funext B y
    unfold mixedDiff; dsimp only
    rw [hsep A B y, hsep A (allTrueVec _) y, hsep (allFalseVec _) B y, hsep (allFalseVec _) (allTrueVec _) y]
    cases U A y <;> cases U (allFalseVec _) y <;> cases V B y <;> cases V (allTrueVec _) y <;> cases offset y <;> rfl
  have h := theorem_v22_5_mixed_diff_budget ht R hred P_list hP
  simpa [P_list] using h

/-- **Closed-Form Separated High-Degree Budget Lower Bound (`s = Ω(v³ / q)`):**
    Whenever `q + s + 1 ≤ 2 ^ q`, any separated high-degree encoder on the fixed-count slice
    obeys `t ^ 3 ≤ (2 * q + 4) * s + 2 * q + 1`. -/
theorem theorem_v22_5_separated_linear_log {t q s : Nat} (ht : 3 ≤ t)
    (R : (Fin (clauseCount (disjVars t)) → Bool) → ((Fin q → Bool) → Bool))
    (hred : ∀ z, ((List.finRange (clauseCount (disjVars t))).filter z).length = disjClauses t →
      (Circuit.SizeLe (R z) s ↔ satMask (disjVars t) z = true))
    (U V : (Fin (t ^ 3) → Bool) → ((Fin q → Bool) → Bool))
    (offset : (Fin q → Bool) → Bool)
    (hsep : ∀ A B y, normTable (R (disjClauseMask t ht A B)) y = (U A y ^^ V B y ^^ offset y))
    (hsmall : q + s + 1 ≤ 2 ^ q) :
    t ^ 3 ≤ (2 * q + 4) * s + 2 * q + 1 := by
  have h1 := theorem_v22_5_separated_budget ht R hred U V offset hsep
  have h2 := circuitCountBound_le_pow2 q s hsmall
  have h3 : 2 ^ (t ^ 3) - 1 ≤ 2 ^ ((2 * q + 4) * s + 2 * q + 1) := Nat.le_trans h1 h2
  have ht3 : 2 ≤ t ^ 3 := by
    have h9 : 9 ≤ t * t := Nat.mul_le_mul ht ht
    have h27 : 27 ≤ t * (t * t) := Nat.mul_le_mul ht h9
    have hpow : t ^ 3 = t * (t * t) := by
      rw [show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
    omega
  exact Classical.byContradiction (fun hlt => by
    have hle : (2 * q + 4) * s + 2 * q + 1 ≤ t ^ 3 - 1 := by omega
    have hpow1 : 2 ^ ((2 * q + 4) * s + 2 * q + 1) ≤ 2 ^ (t ^ 3 - 1) :=
      Nat.pow_le_pow_right (by omega) hle
    have hdouble : 2 ^ (t ^ 3) = 2 * 2 ^ (t ^ 3 - 1) := by
      have : t ^ 3 = (t ^ 3 - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpos : 2 ≤ 2 ^ (t ^ 3 - 1) := by
      have : 1 ≤ t ^ 3 - 1 := by omega
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) this
      simpa using this
    omega)

/-- **v22 Theorem 5 (Unconditional Exclusion at Every Common Threshold via One Cheap UNSAT Input):**
    If a separated encoder (of arbitrary internal degree) produces an explicit UNSAT output
    `R (Φ(0^K, 0^K))` of circuit size `≤ s_unsat` where `circuitCountBound q s_unsat < 2 ^ (t ^ 3) - 1`,
    then **no** common threshold `s` makes `R` sound on the fixed-count slice! -/
theorem theorem_v22_5_cheap_unsat_impossible {t q s s_unsat : Nat} (ht : 3 ≤ t)
    (R : (Fin (clauseCount (disjVars t)) → Bool) → ((Fin q → Bool) → Bool))
    (hred : ∀ z, ((List.finRange (clauseCount (disjVars t))).filter z).length = disjClauses t →
      (Circuit.SizeLe (R z) s ↔ satMask (disjVars t) z = true))
    (U V : (Fin (t ^ 3) → Bool) → ((Fin q → Bool) → Bool))
    (offset : (Fin q → Bool) → Bool)
    (hsep : ∀ A B y, normTable (R (disjClauseMask t ht A B)) y = (U A y ^^ V B y ^^ offset y))
    (hcheap : Circuit.SizeLe (R (disjClauseMask t ht (allFalseVec (t ^ 3)) (allFalseVec (t ^ 3)))) s_unsat)
    (hgap : circuitCountBound q s_unsat < 2 ^ (t ^ 3) - 1) : False := by
  have hnotle : ¬ Circuit.SizeLe (R (disjClauseMask t ht (allFalseVec (t ^ 3)) (allFalseVec (t ^ 3)))) s := by
    intro hle
    have hsat := (hred _ (disjClauseMask_weight_eq t ht _ _)).mp hle
    rw [satMask_disjClauseMask] at hsat
    have hdt : disjMat (t ^ 3) (allFalseVec (t ^ 3)) (allFalseVec (t ^ 3)) = true := by
      unfold disjMat; rw [List.all_eq_true]; intro _ _; rfl
    rw [hdt] at hsat; cases hsat
  have hs_lt : s < s_unsat := by
    exact Classical.byContradiction (fun hge => by
      have hle : s_unsat ≤ s := by omega
      rcases hcheap with ⟨g, hgs, c, hcomp⟩
      exact hnotle ⟨g, Nat.le_trans hgs hle, c, hcomp⟩)
  have hmono := circuitCountBound_mono_s (q := q) (Nat.le_of_lt hs_lt)
  have hlb := theorem_v22_5_separated_budget ht R hred U V offset hsep
  omega

/-! ### 5. Exact Padding Invariance & Formula-Dependent `(q(φ), s(φ))` Extension -/

/-- Pad a `q`-input Boolean table to `q_star ≥ q` inputs by ignoring the extra dummy coordinates. -/
def padTable {q q_star : Nat} (hq : q ≤ q_star) (f : (Fin q → Bool) → Bool) :
    (Fin q_star → Bool) → Bool :=
  fun y => f (fun i => y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hq⟩)

private theorem evalWire_gate_aux {q g : Nat} (c : Circuit q g) (x : Fin q → Bool)
    (k1 k2 : Fin g) (hk : k1 = k2) :
    (c.gates k1).op.eval
      (c.evalWire x ⟨(c.gates k1).lhs.val, by have := (c.gates k1).lhs.isLt; have := k1.isLt; omega⟩)
      (c.evalWire x ⟨(c.gates k1).rhs.val, by have := (c.gates k1).rhs.isLt; have := k1.isLt; omega⟩) =
    (c.gates k2).op.eval
      (c.evalWire x ⟨(c.gates k2).lhs.val, by have := (c.gates k2).lhs.isLt; have := k2.isLt; omega⟩)
      (c.evalWire x ⟨(c.gates k2).rhs.val, by have := (c.gates k2).rhs.isLt; have := k2.isLt; omega⟩) := by
  subst hk; rfl

private theorem evalWire_gate {q g : Nat} (c : Circuit q g) (x : Fin q → Bool) (k : Fin g) :
    c.evalWire x ⟨q + k.val, by have := k.isLt; omega⟩ =
      (c.gates k).op.eval
        (c.evalWire x ⟨(c.gates k).lhs.val, by have := (c.gates k).lhs.isLt; have := k.isLt; omega⟩)
        (c.evalWire x ⟨(c.gates k).rhs.val, by have := (c.gates k).rhs.isLt; have := k.isLt; omega⟩) := by
  rw [Circuit.evalWire]
  have hge : ¬ (q + k.val < q) := by omega
  simp only [hge, ↓reduceDIte]
  exact evalWire_gate_aux c x ⟨q + k.val - q, by have := k.isLt; omega⟩ k
    (Fin.ext (Nat.add_sub_cancel_left q k.val))

private def liftWire {q q_star k : Nat} (hq : q ≤ q_star) (w : Fin (q + k)) : Fin (q_star + k) :=
  if h : w.val < q then ⟨w.val, by omega⟩
  else ⟨q_star + (w.val - q), by have := w.isLt; omega⟩

private def liftCircuit {q q_star g : Nat} (hq : q ≤ q_star) (c : Circuit q g) : Circuit q_star g where
  gates := fun k =>
    let gt := c.gates k
    ⟨gt.op, liftWire hq gt.lhs, liftWire hq gt.rhs⟩
  out := match c.out with
    | OutRef.const b => OutRef.const b
    | OutRef.wire w neg => OutRef.wire (liftWire hq w) neg

private theorem evalWire_liftCircuit {q q_star g : Nat} (hq : q ≤ q_star)
    (c : Circuit q g) (y : Fin q_star → Bool) (w : Fin (q + g)) :
    (liftCircuit hq c).evalWire y (liftWire hq w) =
      c.evalWire (fun i => y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hq⟩) w := by
  by_cases hlt : w.val < q
  · have hlw : (liftWire hq w).val < q_star := by unfold liftWire; simp only [hlt, ↓reduceDIte]; omega
    rw [Circuit.evalWire, Circuit.evalWire]
    simp only [hlt, hlw, ↓reduceDIte]
    unfold liftWire; simp only [hlt, ↓reduceDIte]
  · let k : Fin g := ⟨w.val - q, by have := w.isLt; omega⟩
    have hw_eq : w = ⟨q + k.val, by have := k.isLt; omega⟩ := Fin.ext (by dsimp only [k]; omega)
    have hlw_eq : liftWire hq w = ⟨q_star + k.val, by have := k.isLt; omega⟩ := by
      apply Fin.ext; unfold liftWire; simp only [hlt, ↓reduceDIte]; rfl
    rw [hlw_eq, evalWire_gate]
    conv => rhs; rw [hw_eq, evalWire_gate]
    change (c.gates k).op.eval
        ((liftCircuit hq c).evalWire y ⟨(liftWire hq (c.gates k).lhs).val, by have := (liftWire hq (c.gates k).lhs).isLt; have := k.isLt; omega⟩)
        ((liftCircuit hq c).evalWire y ⟨(liftWire hq (c.gates k).rhs).val, by have := (liftWire hq (c.gates k).rhs).isLt; have := k.isLt; omega⟩) = _
    have hl_eq : (⟨(liftWire hq (c.gates k).lhs).val, by have := (liftWire hq (c.gates k).lhs).isLt; have := k.isLt; omega⟩ : Fin (q_star + g)) =
        liftWire hq ⟨(c.gates k).lhs.val, by have := (c.gates k).lhs.isLt; have := k.isLt; omega⟩ := by
      apply Fin.ext; unfold liftWire
      by_cases h1 : (c.gates k).lhs.val < q <;> simp [h1]
    have hr_eq : (⟨(liftWire hq (c.gates k).rhs).val, by have := (liftWire hq (c.gates k).rhs).isLt; have := k.isLt; omega⟩ : Fin (q_star + g)) =
        liftWire hq ⟨(c.gates k).rhs.val, by have := (c.gates k).rhs.isLt; have := k.isLt; omega⟩ := by
      apply Fin.ext; unfold liftWire
      by_cases h1 : (c.gates k).rhs.val < q <;> simp [h1]
    rw [hl_eq, hr_eq]
    have hl := evalWire_liftCircuit hq c y ⟨(c.gates k).lhs.val, by have := (c.gates k).lhs.isLt; have := k.isLt; omega⟩
    have hr := evalWire_liftCircuit hq c y ⟨(c.gates k).rhs.val, by have := (c.gates k).rhs.isLt; have := k.isLt; omega⟩
    rw [hl, hr]
termination_by w.val
decreasing_by
  · have hlt_l : (c.gates k).lhs.val < q + k.val := (c.gates k).lhs.isLt
    dsimp only [k] at hlt_l; omega
  · have hlt_r : (c.gates k).rhs.val < q + k.val := (c.gates k).rhs.isLt
    dsimp only [k] at hlt_r; omega

private def restrictDummyCircuit {q q_star g : Nat} (hq_pos : 0 < q)
    (c : Circuit q_star g) : Circuit q g where
  gates := fun k =>
    let gt := c.gates k
    let (op1, l1) : Op2 × Fin (q + k.val) :=
      if h1 : gt.lhs.val < q then (gt.op, ⟨gt.lhs.val, by omega⟩)
      else if h2 : gt.lhs.val < q_star then (gt.op.fixLeftOp false, ⟨0, by omega⟩)
      else (gt.op, ⟨q + (gt.lhs.val - q_star), by have := gt.lhs.isLt; omega⟩)
    let (op2, r2) : Op2 × Fin (q + k.val) :=
      if h1 : gt.rhs.val < q then (op1, ⟨gt.rhs.val, by omega⟩)
      else if h2 : gt.rhs.val < q_star then (op1.fixRightOp false, ⟨0, by omega⟩)
      else (op1, ⟨q + (gt.rhs.val - q_star), by have := gt.rhs.isLt; omega⟩)
    ⟨op2, l1, r2⟩
  out := match c.out with
    | OutRef.const b => OutRef.const b
    | OutRef.wire w neg =>
      if h1 : w.val < q then OutRef.wire ⟨w.val, by omega⟩ neg
      else if h2 : w.val < q_star then OutRef.const (Op2.applyNeg neg false)
      else OutRef.wire ⟨q + (w.val - q_star), by have := w.isLt; omega⟩ neg

private def padInput {q q_star : Nat} (x : Fin q → Bool) : Fin q_star → Bool :=
  fun i => if h : i.val < q then x ⟨i.val, h⟩ else false

private theorem evalWire_restrictDummy {q q_star g : Nat} (hq_pos : 0 < q) (hq : q ≤ q_star)
    (c : Circuit q_star g) (x : Fin q → Bool) (w : Fin (q_star + g)) :
    (if h1 : w.val < q then
       (restrictDummyCircuit hq_pos c).evalWire x ⟨w.val, by omega⟩
     else if h2 : w.val < q_star then false
     else
       (restrictDummyCircuit hq_pos c).evalWire x ⟨q + (w.val - q_star), by have := w.isLt; omega⟩) =
    c.evalWire (padInput x) w := by
  by_cases h1 : w.val < q
  · simp only [h1, ↓reduceDIte]
    rw [Circuit.evalWire, Circuit.evalWire]
    have hlt_qs : w.val < q_star := Nat.lt_of_lt_of_le h1 hq
    simp only [h1, hlt_qs, ↓reduceDIte, padInput]
  · by_cases h2 : w.val < q_star
    · simp only [h1, h2, ↓reduceDIte]
      rw [Circuit.evalWire]
      simp only [h2, ↓reduceDIte, padInput, h1]
    · simp only [h1, h2, ↓reduceDIte]
      let k : Fin g := ⟨w.val - q_star, by have := w.isLt; omega⟩
      have hw_eq : w = ⟨q_star + k.val, by have := k.isLt; omega⟩ := Fin.ext (by dsimp only [k]; omega)
      have hl_eq : (⟨q + (w.val - q_star), by have := w.isLt; omega⟩ : Fin (q + g)) =
          ⟨q + k.val, by have := k.isLt; omega⟩ := rfl
      rw [hl_eq, evalWire_gate]
      conv => rhs; rw [hw_eq, evalWire_gate]
      let gt := c.gates k
      have hl_rec := evalWire_restrictDummy hq_pos hq c x ⟨gt.lhs.val, by have := gt.lhs.isLt; have := k.isLt; omega⟩
      have hr_rec := evalWire_restrictDummy hq_pos hq c x ⟨gt.rhs.val, by have := gt.rhs.isLt; have := k.isLt; omega⟩
      rw [← hl_rec, ← hr_rec]
      change ((restrictDummyCircuit hq_pos c).gates k).op.eval _ _ = _
      by_cases hl1 : gt.lhs.val < q <;> by_cases hl2 : gt.lhs.val < q_star <;>
        by_cases hr1 : gt.rhs.val < q <;> by_cases hr2 : gt.rhs.val < q_star <;>
        simp [restrictDummyCircuit, hl1, hl2, hr1, hr2, gt]
termination_by w.val
decreasing_by
  · have hlt_l : gt.lhs.val < q_star + k.val := gt.lhs.isLt
    dsimp only [k] at hlt_l; omega
  · have hlt_r : gt.rhs.val < q_star + k.val := gt.rhs.isLt
    dsimp only [k] at hlt_r; omega

/-- **Padding with Dummy Primary Inputs Preserves Exact $B_2$ Circuit Size (`sizeLe_padTable_iff`):** -/
theorem sizeLe_padTable_iff {q q_star s : Nat} (hq : q ≤ q_star)
    (f : (Fin q → Bool) → Bool) :
    Circuit.SizeLe (padTable hq f) s ↔ Circuit.SizeLe f s := by
  constructor
  · intro hpad
    by_cases hq0 : q = 0
    · subst hq0
      refine ⟨0, Nat.zero_le s, ⟨fun k => Fin.elim0 k, OutRef.const (f Fin.elim0)⟩, fun x => ?_⟩
      have hx : x = Fin.elim0 := funext (fun j => Fin.elim0 j)
      rw [hx]; rfl
    · have hq_pos : 0 < q := by omega
      rcases hpad with ⟨g, hgs, c, hcomp⟩
      refine ⟨g, hgs, restrictDummyCircuit hq_pos c, fun x => ?_⟩
      have hfx : f x = padTable hq f (padInput x) := by
        unfold padTable padInput
        congr 1; funext i; simp [i.isLt]
      rw [hfx, ← hcomp (padInput x)]
      rw [Circuit.eval, Circuit.eval]
      cases hout : c.out with
      | const b =>
        have hout' : (restrictDummyCircuit hq_pos c).out = OutRef.const b := by
          simp [restrictDummyCircuit, hout]
        rw [hout']
      | wire w neg =>
        have hw := evalWire_restrictDummy hq_pos hq c x w
        by_cases h1 : w.val < q
        · have hout' : (restrictDummyCircuit hq_pos c).out = OutRef.wire ⟨w.val, by omega⟩ neg := by
            simp [restrictDummyCircuit, hout, h1]
          rw [hout']
          simp only [h1, ↓reduceDIte] at hw
          dsimp only; rw [hw]
        · by_cases h2 : w.val < q_star
          · have hout' : (restrictDummyCircuit hq_pos c).out = OutRef.const (Op2.applyNeg neg false) := by
              simp [restrictDummyCircuit, hout, h1, h2]
            rw [hout']
            simp only [h1, h2, ↓reduceDIte] at hw
            dsimp only; rw [← hw]
          · have hout' : (restrictDummyCircuit hq_pos c).out =
                OutRef.wire ⟨q + (w.val - q_star), by have := w.isLt; omega⟩ neg := by
              simp [restrictDummyCircuit, hout, h1, h2]
            rw [hout']
            simp only [h1, h2, ↓reduceDIte] at hw
            dsimp only; rw [hw]
  · rintro ⟨g, hgs, c, hcomp⟩
    refine ⟨g, hgs, liftCircuit hq c, fun y => ?_⟩
    unfold padTable
    rw [Circuit.eval]
    cases hout : c.out with
    | const b =>
      have hout' : (liftCircuit hq c).out = OutRef.const b := by simp [liftCircuit, hout]
      rw [hout']
      have := hcomp (fun i => y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hq⟩)
      unfold Circuit.eval at this; rw [hout] at this; exact this
    | wire w neg =>
      have hout' : (liftCircuit hq c).out = OutRef.wire (liftWire hq w) neg := by
        simp [liftCircuit, hout]
      rw [hout']
      dsimp only
      rw [evalWire_liftCircuit hq c y w]
      have := hcomp (fun i => y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hq⟩)
      unfold Circuit.eval at this; rw [hout] at this; exact this

/-- **v22 Theorem 5 (Clean Unconditional Formula-Dependent `(q(φ), s(φ))` Theorem):**
    Given arbitrary formula-dependent `(q_of, s_of, R_of)` exact on the fixed-count disjointness
    slice with `q_of A B ≤ q_star` and baseline cap `s_of A B0 ≤ S_max` (for `A ≠ 0^K`),
    define `Z_pad A B := normTable (padTable (hq_le A B) (R_of A B))` and XOR-mixed threshold
    difference `sDiff A B := (s_of A B ^^^ s_of A B0) ^^^ (s_of A0 B ^^^ s_of A0 B0)`.
    If `P_aug` covers `B ↦ (mixedDiff Z_pad A B, sDiff A B)` across all `A`, then:
    `2 ^ (t ^ 3) - 1 ≤ P_aug.length * ((S_max + 1) * circuitCountBound q_star S_max)`. -/
theorem theorem_v22_5_formula_dependent_bound {t q_star S_max : Nat} (ht : 3 ≤ t)
    (q_of : (Fin (t ^ 3) → Bool) → (Fin (t ^ 3) → Bool) → Nat)
    (hq_le : ∀ A B, q_of A B ≤ q_star)
    (s_of : (Fin (t ^ 3) → Bool) → (Fin (t ^ 3) → Bool) → Nat)
    (hs_base : ∀ A, A ≠ allFalseVec (t ^ 3) → s_of A (allTrueVec (t ^ 3)) ≤ S_max)
    (R_of : (A B : Fin (t ^ 3) → Bool) → ((Fin (q_of A B) → Bool) → Bool))
    (hred : ∀ A B, Circuit.SizeLe (R_of A B) (s_of A B) ↔
      satMask (disjVars t) (disjClauseMask t ht A B) = true)
    (P_aug : List ((Fin (t ^ 3) → Bool) → (((Fin q_star → Bool) → Bool) × Nat)))
    (hP_aug : ∀ A : Fin (t ^ 3) → Bool,
      (fun B => (mixedDiff (fun A' B' => normTable (padTable (hq_le A' B') (R_of A' B'))) A B,
                 (s_of A B ^^^ s_of A (allTrueVec (t ^ 3))) ^^^
                 (s_of (allFalseVec (t ^ 3)) B ^^^ s_of (allFalseVec (t ^ 3)) (allTrueVec (t ^ 3))))) ∈ P_aug) :
    2 ^ (t ^ 3) - 1 ≤ P_aug.length * ((S_max + 1) * circuitCountBound q_star S_max) := by
  let K := t ^ 3
  let Z_pad : (Fin K → Bool) → (Fin K → Bool) → ((Fin q_star → Bool) → Bool) :=
    fun A B => normTable (padTable (hq_le A B) (R_of A B))
  let sDiff : (Fin K → Bool) → (Fin K → Bool) → Nat := fun A B =>
    (s_of A B ^^^ s_of A (allTrueVec K)) ^^^
    (s_of (allFalseVec K) B ^^^ s_of (allFalseVec K) (allTrueVec K))
  let nonzeros := (allAssignments K).filter (fun A => decide (A ≠ allFalseVec K))
  have hnd_nz : nonzeros.Nodup := nodup_filter _ _ (nodup_allAssignments K)
  have hbase_yes : ∀ A ∈ nonzeros, Circuit.SizeLe (Z_pad A (allTrueVec K)) S_max := by
    intro A hA
    have hne : A ≠ allFalseVec K := of_decide_eq_true (List.mem_filter.mp hA).2
    have hex : ∃ h0 : Fin K, A h0 = true := by
      exact Classical.byContradiction (fun hno => hne (funext (fun h => by
        cases hv : A h
        · rfl
        · exact absurd ⟨h, hv⟩ hno)))
    rcases hex with ⟨h0, hh0⟩
    have hle_s : Circuit.SizeLe (Z_pad A (allTrueVec K)) (s_of A (allTrueVec K)) := by
      rw [sizeLe_normTable_iff, sizeLe_padTable_iff, hred A (allTrueVec K), satMask_disjClauseMask]
      have hdisj_f : disjMat K A (allTrueVec K) = false := by
        cases hval : disjMat K A (allTrueVec K)
        · rfl
        · exfalso; unfold disjMat at hval
          have hm := (List.all_eq_true.mp hval) h0 (List.mem_finRange h0)
          simp [hh0, allTrueVec] at hm
      rw [hdisj_f]; rfl
    rcases hle_s with ⟨g, hgs, c, hcomp⟩
    exact ⟨g, Nat.le_trans hgs (hs_base A hne), c, hcomp⟩
  let tripleOf : (Fin K → Bool) →
      (((Fin q_star → Bool) → Bool) × Fin (S_max + 1) × ((Fin K → Bool) → (((Fin q_star → Bool) → Bool) × Nat))) :=
    fun A =>
      if hne : A ≠ allFalseVec K then
        (Z_pad A (allTrueVec K), ⟨s_of A (allTrueVec K), Nat.lt_succ_of_le (hs_base A hne)⟩,
         fun B => (mixedDiff Z_pad A B, sDiff A B))
      else
        (Z_pad A (allTrueVec K), ⟨0, Nat.zero_lt_succ S_max⟩,
         fun B => (mixedDiff Z_pad A B, sDiff A B))
  have hnat_xor_cancel : ∀ a b c : Nat, (a ^^^ c) = (b ^^^ c) → a = b := by
    intro a b c h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_xor, Nat.testBit_xor] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;>
      simp [ha, hb, hc] at hi ⊢
  have hinj : ∀ A1 ∈ nonzeros, ∀ A2 ∈ nonzeros, tripleOf A1 = tripleOf A2 → A1 = A2 := by
    intro A1 hA1 A2 hA2 heq
    have hne1 : A1 ≠ allFalseVec K := of_decide_eq_true (List.mem_filter.mp hA1).2
    have hne2 : A2 ≠ allFalseVec K := of_decide_eq_true (List.mem_filter.mp hA2).2
    dsimp only [tripleOf] at heq
    rw [dite_eq_left hne1, dite_eq_left hne2] at heq
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    rcases heq with ⟨hbase_eq, hs_base_eq, hdiff_eq⟩
    have hZ_all : ∀ B, Z_pad A1 B = Z_pad A2 B := by
      intro B; funext y
      have hd := congrFun (congrArg Prod.fst (congrFun hdiff_eq B)) y
      have hb := congrFun hbase_eq y
      unfold mixedDiff at hd; dsimp only at hd
      rw [hb] at hd
      cases h1 : Z_pad A1 B y <;> cases h2 : Z_pad A2 B y <;>
        cases h3 : Z_pad A2 (allTrueVec K) y <;> cases h4 : Z_pad (allFalseVec K) B y <;>
        cases h5 : Z_pad (allFalseVec K) (allTrueVec K) y <;>
        simp [h1, h2, h3, h4, h5] at hd ⊢
    have hs_all : ∀ B, s_of A1 B = s_of A2 B := by
      intro B
      have hd := congrArg Prod.snd (congrFun hdiff_eq B)
      dsimp only [sDiff] at hd
      rw [hs_base_eq] at hd
      have h1 := hnat_xor_cancel _ _ _ hd
      exact hnat_xor_cancel _ _ _ h1
    funext h0
    let e_h : Fin K → Bool := fun h => decide (h = h0)
    have hsat_eq : satMask (disjVars t) (disjClauseMask t ht A1 e_h) =
        satMask (disjVars t) (disjClauseMask t ht A2 e_h) := by
      have hiff : satMask (disjVars t) (disjClauseMask t ht A1 e_h) = true ↔
          satMask (disjVars t) (disjClauseMask t ht A2 e_h) = true := by
        rw [← hred A1 e_h, ← hred A2 e_h,
            ← sizeLe_padTable_iff (hq_le A1 e_h), ← sizeLe_padTable_iff (hq_le A2 e_h),
            ← sizeLe_normTable_iff (padTable (hq_le A1 e_h) (R_of A1 e_h)),
            ← sizeLe_normTable_iff (padTable (hq_le A2 e_h) (R_of A2 e_h))]
        change Circuit.SizeLe (Z_pad A1 e_h) (s_of A1 e_h) ↔ Circuit.SizeLe (Z_pad A2 e_h) (s_of A2 e_h)
        rw [hZ_all e_h, hs_all e_h]
      cases hs1 : satMask (disjVars t) (disjClauseMask t ht A1 e_h) <;>
        cases hs2 : satMask (disjVars t) (disjClauseMask t ht A2 e_h)
      · rfl
      · exact absurd (hiff.mpr hs2) (by rw [hs1]; decide)
      · exact absurd (hiff.mp hs1) (by rw [hs2]; decide)
      · rfl
    have heval : ∀ A, satMask (disjVars t) (disjClauseMask t ht A e_h) = A h0 := by
      intro A
      rw [satMask_disjClauseMask]
      cases hAh : A h0
      · have hdt : disjMat K A e_h = true := by
          unfold disjMat; rw [List.all_eq_true]; intro h _
          by_cases hh : h = h0
          · subst hh; simp [hAh]
          · simp [e_h, hh]
        rw [hdt]; rfl
      · have hdf : disjMat K A e_h = false := by
          cases hv : disjMat K A e_h
          · rfl
          · exfalso; unfold disjMat at hv
            have hm := (List.all_eq_true.mp hv) h0 (List.mem_finRange h0)
            simp [hAh, e_h] at hm
        rw [hdf]; rfl
    rw [heval A1, heval A2] at hsat_eq
    exact hsat_eq
  let yesList := (allBoolFuns q_star).filter (fun f => decideMCSP q_star S_max f)
  have hyes_le : yesList.length ≤ circuitCountBound q_star S_max :=
    card_sizeLe_funcs_le yesList (nodup_filter _ _ (nodup_allBoolFuns q_star))
      (fun f hf => (decideMCSP_eq_true_iff q_star S_max f).mp (List.mem_filter.mp hf).2)
  let cover := P_aug.flatMap (fun d =>
    (List.finRange (S_max + 1)).flatMap (fun b =>
      yesList.map (fun f => (f, b, d))))
  have hcov_len : cover.length = P_aug.length * ((S_max + 1) * yesList.length) := by
    unfold cover
    rw [length_flatMap_const P_aug _ ((S_max + 1) * yesList.length)]
    intro d _
    rw [length_flatMap_const (List.finRange (S_max + 1)) _ yesList.length (fun _ _ => List.length_map _),
        List.length_finRange]
  -- Prove nodup of mapped nonzeros using restricted injectivity on `nonzeros`
  have hnd_imgs : (nonzeros.map tripleOf).Nodup := by
    have hgen : ∀ (l : List (Fin K → Bool)), l.Nodup →
        (∀ x ∈ l, ∀ y ∈ l, tripleOf x = tripleOf y → x = y) → (l.map tripleOf).Nodup := by
      intro l hnd hloc
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, ih hnd.2 (fun x hx y hy => hloc x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
        rintro ⟨x, hx, htx⟩
        have hxa := hloc x (List.mem_cons_of_mem a hx) a List.mem_cons_self htx
        exact hnd.1 (hxa ▸ hx)
    exact hgen nonzeros hnd_nz hinj
  classical
  have hle := nodup_length_le_of_cover' id (nonzeros.map tripleOf) cover hnd_imgs
    (fun p hp => by
      rcases List.mem_map.mp hp with ⟨A, hA, rfl⟩
      have hne : A ≠ allFalseVec K := of_decide_eq_true (List.mem_filter.mp hA).2
      have hf_yes : Z_pad A (allTrueVec K) ∈ yesList :=
        List.mem_filter.mpr ⟨mem_allBoolFuns q_star _, (decideMCSP_eq_true_iff q_star S_max _).mpr (hbase_yes A hA)⟩
      refine ⟨tripleOf A, ?_, rfl⟩
      dsimp only [tripleOf]
      rw [dite_eq_left hne]
      exact List.mem_flatMap.mpr ⟨_, hP_aug A,
        List.mem_flatMap.mpr ⟨⟨s_of A (allTrueVec K), Nat.lt_succ_of_le (hs_base A hne)⟩,
          List.mem_finRange _,
          List.mem_map.mpr ⟨Z_pad A (allTrueVec K), hf_yes, rfl⟩⟩⟩)
  rw [List.length_map, length_nonzero_assignments, hcov_len] at hle
  exact Nat.le_trans hle (Nat.mul_le_mul_left P_aug.length (Nat.mul_le_mul_left (S_max + 1) hyes_le))

end McspLean

