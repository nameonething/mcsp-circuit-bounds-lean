import McspLean.B2Circuit
import McspLean.AffineMaps
import McspLean.LevinHardness
import McspLean.FiniteR0Impossibility
import McspLean.CircuitCounting

/-!
# Unconditional Impossibility of Local Reductions to Exact Total $B_2$-MCSP

Zero-dependency Lean 4 formalization of an unconditional Murray–Williams-style barrier
against local reductions to **Exact Total $B_2$-MCSP** (without any approximation gap!):

1. **Pure-`Nat` AM-GM Inequality (`am_gm_nat`):** `l.length ^ l.length * natProd l ≤ natSum l ^ l.length`.
2. **Exact Binary Decision-Tree Forced-Bit Identity (`forcedCount_sum_eq`):**
   `∑_{x ∈ F} 2^(forcedCount ord F x) = 2^(ord.length)` for every nonempty `Nodup` set `F`.
3. **Paturi–Pudlák–Zane (PPZ) Satisfiability Coding Lemma (`ppz_isolated_bound`):**
   Every `d`-locally isolated set `F ⊆ {0,1}ⁿ` (`d ≥ 1`) satisfies `|F|^d ≤ 2^(n * (d - 1))`.
4. **Unconditional `d`-Local Image Lower Bound for `PARITY_n` (`d_local_parity_image_lb`):**
   Every `d`-local map separating `PARITY_n = true` from `PARITY_n = false` produces at least
   `M` distinct YES outputs with `2^(n - d) ≤ M^d`.
5. **Unconditional Local-Reduction Barrier for Exact Total `B₂`-MCSP (`local_reduction_parity_to_mcsp_barrier`):**
   For any reduction `x ↦ (f_x, s(x))` from `PARITY_n` to Exact Total `B₂`-MCSP where every
   truth-table bit is `d`-local and `s(x)` depends on at most `L` coordinates, if `f_{0ⁿ}` has
   circuit size `≤ U`, then `2^(n - L - d) ≤ (circuitCountBound q (U - 1))^d`.
   This rules out every local reduction whose parameters satisfy `d · U · log(q + U) ≪ n - L`.
   The baseline bound `U` on `f_{0ⁿ}` is a HYPOTHESIS of the theorem: in the Murray–Williams
   setting it is supplied by the reduction's own uniformity (an `NC⁰` or `O(n^(1/2 - ε))`-time
   reduction outputs a low-complexity table on a fixed input), and that step is not formalized.
6. **1-Local Tseitin Reduction (`parityTo3SAT`) & 3-SAT Barrier (`local_reduction_3sat_to_mcsp_barrier`):**
   Lifts the unconditional barrier directly from `PARITY_n` to `3-SAT` (`DCNF (n + 1) 3`).
-/

namespace McspLean

/-! ### Part 1: Pure-`Nat` Sums, Products, Power Monotonicity, & AM-GM Inequality -/

def natSum : List Nat → Nat
  | [] => 0
  | a :: as => a + natSum as

def natProd : List Nat → Nat
  | [] => 1
  | a :: as => a * natProd as

theorem natSum_append (l1 l2 : List Nat) : natSum (l1 ++ l2) = natSum l1 + natSum l2 := by
  induction l1 with
  | nil => simp [natSum]
  | cons a tl ih => simp [natSum, ih]; omega

theorem natProd_append (l1 l2 : List Nat) : natProd (l1 ++ l2) = natProd l1 * natProd l2 := by
  induction l1 with
  | nil => simp [natProd]
  | cons a tl ih => simp [natProd, ih, Nat.mul_assoc]

theorem natSum_map_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : natSum (l.map f) = natSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, natSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem natSum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : natSum (l.map f) ≤ natSum (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    simp only [List.map_cons, natSum]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem natSum_map_const {α : Type} (l : List α) (c : Nat) :
    natSum (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [natSum]
  | cons _ tl ih =>
    simp only [List.map_cons, natSum, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem natSum_map_mul (l : List Nat) (c : Nat) :
    natSum (l.map (fun x => c * x)) = c * natSum l := by
  induction l with
  | nil => simp [natSum]
  | cons a tl ih => simp [natSum, ih, Nat.mul_add]

theorem natProd_map_mul (l : List Nat) (c : Nat) :
    natProd (l.map (fun x => c * x)) = c ^ l.length * natProd l := by
  induction l with
  | nil => simp [natProd]
  | cons a tl ih =>
    simp only [List.map_cons, natProd, List.length_cons, ih, Nat.pow_succ]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem natProd_map_pow2 {α : Type} (l : List α) (f : α → Nat) :
    natProd (l.map (fun x => 2 ^ f x)) = 2 ^ natSum (l.map f) := by
  induction l with
  | nil => simp [natProd, natSum]
  | cons a tl ih =>
    simp only [List.map_cons, natProd, natSum, ih, Nat.pow_add]

theorem natSum_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    natSum (l.map f) = natSum ((l.filter p).map f) + natSum ((l.filter (fun x => !(p x))).map f) := by
  induction l with
  | nil => simp [natSum]
  | cons a tl ih =>
    simp only [List.map_cons, List.filter_cons, natSum]
    cases p a <;> simp [natSum] <;> omega

theorem natSum_map_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    natSum (l1.map (fun a => natSum (l2.map (fun b => f a b)))) =
    natSum (l2.map (fun b => natSum (l1.map (fun a => f a b)))) := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, natSum]
    symm
    have h0 : natSum (l2.map (fun _ => 0)) = l2.length * 0 := natSum_map_const l2 0
    simpa using h0
  | cons a tl ih =>
    simp only [List.map_cons, natSum, ih]
    clear ih
    induction l2 with
    | nil => simp [natSum]
    | cons b bs ihb =>
      simp only [List.map_cons, natSum] at ihb ⊢
      omega

theorem natSum_eq_filter_length {α : Type} (l : List α) (p : α → Bool) :
    natSum (l.map (fun x => if p x then 1 else 0)) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.filter_cons, natSum]
    cases p a <;> simp [ih] <;> omega

theorem natSum_map_eq_of_nodup_equiv {α : Type} [DecidableEq α] (f : α → Nat)
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    natSum (l1.map f) = natSum (l2.map f) := by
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
    simp only [List.map_cons, List.map_append, natSum, natSum_append] at hrec ⊢
    omega

theorem pow_lt_pow_left_of_lt {a b k : Nat} (hk : 0 < k) (hab : a < b) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hab
    | succ m' =>
      have hrec := ih (by omega)
      change a ^ (m' + 1) * a < b ^ (m' + 1) * b
      have hpos : 0 < b := by omega
      have h1 : a ^ (m' + 1) * a ≤ a ^ (m' + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      have h2 : a ^ (m' + 1) * b < b ^ (m' + 1) * b := Nat.mul_lt_mul_of_pos_right hrec hpos
      exact Nat.lt_of_le_of_lt h1 h2

theorem le_of_pow_le_pow {a b k : Nat} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  exact Classical.byContradiction (fun hlt => by
    have hba : b < a := by omega
    have := pow_lt_pow_left_of_lt hk hba
    omega)

private def mismatchCount (S : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => (if a = S then 0 else 1) + mismatchCount S as

private theorem mismatchCount_append (S : Nat) (l1 l2 : List Nat) :
    mismatchCount S (l1 ++ l2) = mismatchCount S l1 + mismatchCount S l2 := by
  induction l1 with
  | nil => simp [mismatchCount]
  | cons a tl ih => simp [mismatchCount, ih]; omega

private theorem natSum_gt_of_all_ge_exists_gt (S : Nat) (l : List Nat)
    (hge : ∀ x ∈ l, S ≤ x) (hgt : ∃ x ∈ l, S < x) : l.length * S < natSum l := by
  induction l with
  | nil => rcases hgt with ⟨_, h, _⟩; simp at h
  | cons a tl ih =>
    simp only [List.length_cons, natSum, Nat.add_mul, Nat.one_mul]
    have ha := hge a List.mem_cons_self
    have htl_ge : tl.length * S ≤ natSum tl := by
      have := natSum_map_le tl (fun _ => S) id (fun x hx => hge x (List.mem_cons_of_mem a hx))
      simpa [natSum_map_const, List.map_id] using this
    rcases hgt with ⟨x, hx, hxgt⟩
    rcases List.mem_cons.mp hx with rfl | hxtl
    · omega
    · have hrec := ih (fun y hy => hge y (List.mem_cons_of_mem a hy)) ⟨x, hxtl, hxgt⟩
      omega

private theorem natSum_lt_of_all_le_exists_lt (S : Nat) (l : List Nat)
    (hle : ∀ x ∈ l, x ≤ S) (hlt : ∃ x ∈ l, x < S) : natSum l < l.length * S := by
  induction l with
  | nil => rcases hlt with ⟨_, h, _⟩; simp at h
  | cons a tl ih =>
    simp only [List.length_cons, natSum, Nat.add_mul, Nat.one_mul]
    have ha := hle a List.mem_cons_self
    have htl_le : natSum tl ≤ tl.length * S := by
      have := natSum_map_le tl id (fun _ => S) (fun x hx => hle x (List.mem_cons_of_mem a hx))
      simpa [natSum_map_const, List.map_id] using this
    rcases hlt with ⟨x, hx, hxlt⟩
    rcases List.mem_cons.mp hx with rfl | hxtl
    · omega
    · have hrec := ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) ⟨x, hxtl, hxlt⟩
      omega

private theorem split_two_mem (S a b : Nat) (l : List Nat) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ rest : List Nat,
      l.length = rest.length + 2 ∧
      natSum l = a + b + natSum rest ∧
      natProd l = a * b * natProd rest ∧
      mismatchCount S l = (if a = S then 0 else 1) + (if b = S then 0 else 1) + mismatchCount S rest := by
  rcases list_split_mem a l ha with ⟨l1, l2, rfl⟩
  simp only [List.mem_append, List.mem_cons] at hb
  rcases hb with hb1 | rfl | hb2
  · rcases list_split_mem b l1 hb1 with ⟨p1, p2, rfl⟩
    refine ⟨p1 ++ p2 ++ l2, ?_, ?_, ?_, ?_⟩
    · simp [List.length_append]; omega
    · simp [natSum_append, natSum]; omega
    · simp only [natProd_append, natProd, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · simp [mismatchCount_append, mismatchCount]; omega
  · exact absurd rfl hab
  · rcases list_split_mem b l2 hb2 with ⟨p1, p2, rfl⟩
    refine ⟨l1 ++ p1 ++ p2, ?_, ?_, ?_, ?_⟩
    · simp [List.length_append]; omega
    · simp [natSum_append, natSum]; omega
    · simp only [natProd_append, natProd, Nat.mul_assoc, Nat.mul_left_comm]
    · simp [mismatchCount_append, mismatchCount]; omega

private theorem balanced_prod_le (S : Nat) :
    ∀ (k : Nat) (l : List Nat), mismatchCount S l ≤ k →
      natSum l = l.length * S → natProd l ≤ S ^ l.length := by
  intro k
  induction k with
  | zero =>
    intro l hm _
    have hall : ∀ x ∈ l, x = S := by
      clear ‹natSum l = l.length * S›
      induction l with
      | nil => intro _ h; simp at h
      | cons a tl ih =>
        simp only [mismatchCount] at hm
        have ha : a = S := by by_cases h : a = S; exact h; simp [h] at hm
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ha
        · exact ih (by simp [ha] at hm; omega) x htl
    have hprod : ∀ l0 : List Nat, (∀ x ∈ l0, x = S) → natProd l0 = S ^ l0.length := by
      intro l0 h0; induction l0 with
      | nil => simp [natProd]
      | cons a tl ih0 =>
        simp only [natProd, List.length_cons, Nat.pow_succ]
        rw [h0 a List.mem_cons_self, ih0 (fun x hx => h0 x (List.mem_cons_of_mem a hx)), Nat.mul_comm]
    exact Nat.le_of_eq (hprod l hall)
  | succ k ih =>
    intro l hm hsum
    by_cases h0 : mismatchCount S l = 0
    · exact ih l (by omega) hsum
    · have hex_ne : ∃ x ∈ l, x ≠ S := by
        exact Classical.byContradiction (fun hno => by
          have hall : ∀ x ∈ l, x = S := fun x hx => Classical.byContradiction (fun hne => hno ⟨x, hx, hne⟩)
          have hmc : ∀ l0 : List Nat, (∀ x ∈ l0, x = S) → mismatchCount S l0 = 0 := by
            intro l0 h; induction l0 with
            | nil => rfl
            | cons a tl ih0 =>
              simp [mismatchCount, h a List.mem_cons_self, ih0 (fun x hx => h x (List.mem_cons_of_mem a hx))]
          exact h0 (hmc l hall))
      have hex_lt : ∃ a ∈ l, a < S := by
        exact Classical.byContradiction (fun hno => by
          have hge : ∀ x ∈ l, S ≤ x := fun x hx => Classical.byContradiction (fun hlt => hno ⟨x, hx, by omega⟩)
          rcases hex_ne with ⟨x, hx, hne⟩
          have hxgt : S < x := by have := hge x hx; omega
          have := natSum_gt_of_all_ge_exists_gt S l hge ⟨x, hx, hxgt⟩
          omega)
      have hex_gt : ∃ b ∈ l, S < b := by
        exact Classical.byContradiction (fun hno => by
          have hle : ∀ x ∈ l, x ≤ S := fun x hx => Classical.byContradiction (fun hgt => hno ⟨x, hx, by omega⟩)
          rcases hex_lt with ⟨a, ha, halt⟩
          have := natSum_lt_of_all_le_exists_lt S l hle ⟨a, ha, halt⟩
          omega)
      rcases hex_lt with ⟨a, ha, halt⟩
      rcases hex_gt with ⟨b, hb, hbgt⟩
      have hab : a ≠ b := by omega
      rcases split_two_mem S a b l ha hb hab with ⟨rest, hlen, hsum_r, hprod_r, hmis_r⟩
      let l' : List Nat := S :: (a + b - S) :: rest
      have hlen' : l'.length = l.length := by simp [l', hlen]
      have hsum' : natSum l' = l'.length * S := by
        simp only [l', natSum, hlen']; omega
      have hmis' : mismatchCount S l' ≤ k := by
        have ha_ne : a ≠ S := by omega
        have hb_ne : b ≠ S := by omega
        simp only [ha_ne, hb_ne, ↓reduceIte] at hmis_r
        simp only [l', mismatchCount, ↓reduceIte]
        by_cases hmid : a + b - S = S <;> simp [hmid] <;> omega
      have hstep_mul : a * b ≤ S * (a + b - S) := by
        let d1 := S - a
        let d2 := b - S
        have hS : S = a + d1 := by dsimp [d1]; omega
        have hb' : b = a + d1 + d2 := by dsimp [d1, d2]; omega
        have hmid : a + b - S = a + d2 := by dsimp [d1, d2]; omega
        rw [hmid]
        conv => lhs; rw [hb']
        conv => rhs; rw [hS]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d1 a]
        omega
      have hprod_le : natProd l ≤ natProd l' := by
        rw [hprod_r]
        simp only [l', natProd, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (natProd rest) hstep_mul
      have hrec := ih l' hmis' hsum'
      rw [hlen'] at hrec
      exact Nat.le_trans hprod_le hrec

/-- **Pure-`Nat` AM-GM Inequality:**
    For any list `l : List Nat`, `l.length ^ l.length * natProd l ≤ natSum l ^ l.length`. -/
theorem am_gm_nat (l : List Nat) :
    l.length ^ l.length * natProd l ≤ natSum l ^ l.length := by
  let N := l.length
  let S := natSum l
  let lScaled := l.map (fun x => N * x)
  have hlen : lScaled.length = N := by simp [lScaled, N]
  have hsum : natSum lScaled = lScaled.length * S := by
    rw [hlen]; exact natSum_map_mul l N
  have hprod : natProd lScaled = N ^ N * natProd l := by
    simpa [N] using natProd_map_mul l N
  have hbal := balanced_prod_le S (mismatchCount S lScaled) lScaled (Nat.le_refl _) hsum
  rw [hprod, hlen] at hbal
  exact hbal

/-! ### Part 2: Exact Binary Decision-Tree Identity & Forced-Variable Bound -/

/-- Number of forced variables along ordering `ord` for element `x` inside set `F`. -/
def forcedCount {n : Nat} : List (Fin n) → List (Fin n → Bool) → (Fin n → Bool) → Nat
  | [], _, _ => 0
  | v :: rest, F, x =>
    let Fsame := F.filter (fun y => y v == x v)
    let Fopp  := F.filter (fun y => y v == !(x v))
    (if Fopp = [] then 1 else 0) + forcedCount rest Fsame x

theorem nodup_filter_gen {α : Type} (p : α → Bool) (l : List α) (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, ih hnd.2⟩

/-- **Exact Binary Decision-Tree Identity (`forcedCount_sum_eq`):**
    For any nonempty duplicate-free set `F ⊆ {0,1}ⁿ` whose elements are separated by `ord`,
    `∑_{x ∈ F} 2^(forcedCount ord F x) = 2^(ord.length)`. -/
theorem forcedCount_sum_eq {n : Nat} :
    ∀ (ord : List (Fin n)) (F : List (Fin n → Bool)),
      F.Nodup → F ≠ [] →
      (∀ x ∈ F, ∀ y ∈ F, (∀ i ∈ ord, x i = y i) → x = y) →
      natSum (F.map (fun x => 2 ^ forcedCount ord F x)) = 2 ^ ord.length := by
  intro ord
  induction ord with
  | nil =>
    intro F hnd hne hsep
    cases F with
    | nil => exact absurd rfl hne
    | cons x xs =>
      cases xs with
      | nil => simp [forcedCount, natSum]
      | cons y ys =>
        rw [List.nodup_cons] at hnd
        have hxy : x = y := hsep x List.mem_cons_self y
          (List.mem_cons_of_mem x List.mem_cons_self) (fun _ h => by simp at h)
        exact absurd (hxy ▸ List.mem_cons_self) hnd.1
  | cons v rest ih =>
    intro F hnd hne hsep
    let F1 := F.filter (fun y => y v)
    let F0 := F.filter (fun y => !(y v))
    have hF1_eq : ∀ x ∈ F1, (F.filter (fun y => y v == x v) = F1 ∧
                              F.filter (fun y => y v == !(x v)) = F0) := by
      intro x hx
      have hxv : x v = true := (List.mem_filter.mp hx).2
      constructor <;> (congr 1; funext y; cases y v <;> simp [hxv])
    have hF0_eq : ∀ x ∈ F0, (F.filter (fun y => y v == x v) = F0 ∧
                              F.filter (fun y => y v == !(x v)) = F1) := by
      intro x hx
      have hxv : x v = false := by
        have := (List.mem_filter.mp hx).2; cases hv : x v <;> simp [hv] at this ⊢
      constructor <;> (congr 1; funext y; cases y v <;> simp [hxv])
    have hsep1 : ∀ x ∈ F1, ∀ y ∈ F1, (∀ i ∈ rest, x i = y i) → x = y := by
      intro x hx y hy hrest
      apply hsep x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hir
      · rw [(List.mem_filter.mp hx).2, (List.mem_filter.mp hy).2]
      · exact hrest i hir
    have hsep0 : ∀ x ∈ F0, ∀ y ∈ F0, (∀ i ∈ rest, x i = y i) → x = y := by
      intro x hx y hy hrest
      apply hsep x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hir
      · have h1 := (List.mem_filter.mp hx).2
        have h2 := (List.mem_filter.mp hy).2
        simp only [Bool.not_eq_true'] at h1 h2
        rw [h1, h2]
      · exact hrest i hir
    rw [natSum_filter_split F (fun y => y v)]
    change natSum (F1.map (fun x => 2 ^ forcedCount (v :: rest) F x)) +
           natSum (F0.map (fun x => 2 ^ forcedCount (v :: rest) F x)) = 2 ^ (v :: rest).length
    simp only [List.length_cons, Nat.pow_succ]
    by_cases h1 : F1 = [] <;> by_cases h0 : F0 = []
    · exfalso
      cases F with
      | nil => exact hne rfl
      | cons a tl =>
        cases ha : a v
        · have : a ∈ F0 := List.mem_filter.mpr ⟨List.mem_cons_self, by simp [ha]⟩
          rw [h0] at this; simp at this
        · have : a ∈ F1 := List.mem_filter.mpr ⟨List.mem_cons_self, by simp [ha]⟩
          rw [h1] at this; simp at this
    · -- Only F0 is nonempty: every x ∈ F0 has Fopp = F1 = [], gaining +1 forced bit!
      have hsum1 : natSum (F1.map (fun x => 2 ^ forcedCount (v :: rest) F x)) = 0 := by
        rw [h1]; rfl
      have hcongr0 : natSum (F0.map (fun x => 2 ^ forcedCount (v :: rest) F x)) =
          natSum (F0.map (fun x => 2 * 2 ^ forcedCount rest F0 x)) := by
        apply natSum_map_congr F0
        intro x hx
        rcases hF0_eq x hx with ⟨hsame, hopp⟩
        change 2 ^ ((if F.filter (fun y => y v == !(x v)) = [] then 1 else 0) +
                    forcedCount rest (F.filter (fun y => y v == x v)) x) =
               2 * 2 ^ forcedCount rest F0 x
        rw [hsame, hopp, h1]
        simp only [↓reduceIte, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
      have hmul2 : natSum (F0.map (fun x => 2 * 2 ^ forcedCount rest F0 x)) =
          2 * natSum (F0.map (fun x => 2 ^ forcedCount rest F0 x)) := by
        have := natSum_map_mul (F0.map (fun x => 2 ^ forcedCount rest F0 x)) 2
        rw [List.map_map] at this; exact this
      rw [hsum1, hcongr0, hmul2, ih F0 (nodup_filter_gen _ F hnd) h0 hsep0]
      omega
    · -- Only F1 is nonempty: every x ∈ F1 has Fopp = F0 = [], gaining +1 forced bit!
      have hsum0 : natSum (F0.map (fun x => 2 ^ forcedCount (v :: rest) F x)) = 0 := by
        rw [h0]; rfl
      have hcongr1 : natSum (F1.map (fun x => 2 ^ forcedCount (v :: rest) F x)) =
          natSum (F1.map (fun x => 2 * 2 ^ forcedCount rest F1 x)) := by
        apply natSum_map_congr F1
        intro x hx
        rcases hF1_eq x hx with ⟨hsame, hopp⟩
        change 2 ^ ((if F.filter (fun y => y v == !(x v)) = [] then 1 else 0) +
                    forcedCount rest (F.filter (fun y => y v == x v)) x) =
               2 * 2 ^ forcedCount rest F1 x
        rw [hsame, hopp, h0]
        simp only [↓reduceIte, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
      have hmul2 : natSum (F1.map (fun x => 2 * 2 ^ forcedCount rest F1 x)) =
          2 * natSum (F1.map (fun x => 2 ^ forcedCount rest F1 x)) := by
        have := natSum_map_mul (F1.map (fun x => 2 ^ forcedCount rest F1 x)) 2
        rw [List.map_map] at this; exact this
      rw [hsum0, hcongr1, hmul2, ih F1 (nodup_filter_gen _ F hnd) h1 hsep1]
      omega
    · -- Both F1 and F0 are nonempty: branching step!
      have hcongr1 : natSum (F1.map (fun x => 2 ^ forcedCount (v :: rest) F x)) =
          natSum (F1.map (fun x => 2 ^ forcedCount rest F1 x)) := by
        apply natSum_map_congr F1
        intro x hx
        rcases hF1_eq x hx with ⟨hsame, hopp⟩
        change 2 ^ ((if F.filter (fun y => y v == !(x v)) = [] then 1 else 0) +
                    forcedCount rest (F.filter (fun y => y v == x v)) x) =
               2 ^ forcedCount rest F1 x
        rw [hsame, hopp]; simp [h0]
      have hcongr0 : natSum (F0.map (fun x => 2 ^ forcedCount (v :: rest) F x)) =
          natSum (F0.map (fun x => 2 ^ forcedCount rest F0 x)) := by
        apply natSum_map_congr F0
        intro x hx
        rcases hF0_eq x hx with ⟨hsame, hopp⟩
        change 2 ^ ((if F.filter (fun y => y v == !(x v)) = [] then 1 else 0) +
                    forcedCount rest (F.filter (fun y => y v == x v)) x) =
               2 ^ forcedCount rest F0 x
        rw [hsame, hopp]; simp [h1]
      rw [hcongr1, hcongr0, ih F1 (nodup_filter_gen _ F hnd) h1 hsep1,
          ih F0 (nodup_filter_gen _ F hnd) h0 hsep0]
      omega

/-- Check whether `i` appears LAST among elements of `S` in ordering `ord`. -/
def isLastInOrd {n : Nat} (S : List (Fin n)) (i : Fin n) : List (Fin n) → Bool
  | [] => false
  | v :: rest =>
    if v = i then S.all (fun j => j == i || !(rest.contains j))
    else isLastInOrd S i rest

/-- Number of coordinates `v ∈ ord` that appear last in `crit v` under `ord`. -/
def critForcedCount {n : Nat} (crit : Fin n → List (Fin n)) : List (Fin n) → Nat
  | [] => 0
  | v :: rest =>
    (if (crit v).all (fun j => j == v || !(rest.contains j)) then 1 else 0) +
    critForcedCount crit rest

theorem critForcedCount_eq_sum_isLast {n : Nat} (crit : Fin n → List (Fin n))
    (ord : List (Fin n)) (hnd : ord.Nodup) :
    critForcedCount crit ord = natSum (ord.map (fun i => if isLastInOrd (crit i) i ord then 1 else 0)) := by
  induction ord with
  | nil => rfl
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [critForcedCount, List.map_cons, natSum, isLastInOrd, ↓reduceIte]
    rw [ih hnd.2]
    congr 1
    apply natSum_map_congr rest
    intro i hi
    have hiv : v ≠ i := fun h => hnd.1 (h ▸ hi)
    simp only [hiv, ↓reduceIte]

theorem forcedCount_ge_critForcedCount {n : Nat} (crit : Fin n → List (Fin n))
    (x : Fin n → Bool) :
    ∀ (ord : List (Fin n)) (F : List (Fin n → Bool)),
      (∀ y ∈ F, ∀ j : Fin n, j ∉ ord → y j = x j) →
      (∀ i : Fin n, ∀ y ∈ F, (∀ j ∈ crit i, j ≠ i → y j = x j) → y i = x i) →
      critForcedCount crit ord ≤ forcedCount ord F x := by
  intro ord
  induction ord with
  | nil => intro _ _ _; exact Nat.le_refl 0
  | cons v rest ih =>
    intro F hagree hcrit
    simp only [critForcedCount, forcedCount]
    have hrec := ih (F.filter (fun y => y v == x v))
      (fun y hy j hj => by
        have ⟨hyF, hyv⟩ := List.mem_filter.mp hy
        by_cases hjv : j = v
        · subst hjv; exact eq_of_beq hyv
        · exact hagree y hyF j (fun hmem => by
            rcases List.mem_cons.mp hmem with rfl | hr
            · exact hjv rfl
            · exact hj hr))
      (fun i y hy hci => hcrit i y (List.mem_filter.mp hy).1 hci)
    cases hall : (crit v).all (fun j => j == v || !(rest.contains j))
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have hFopp : F.filter (fun y => y v == !(x v)) = [] := by
        cases hf : F.filter (fun y => y v == !(x v)) with
        | nil => rfl
        | cons y ys =>
          exfalso
          have hymem : y ∈ F.filter (fun y => y v == !(x v)) := by rw [hf]; exact List.mem_cons_self
          have ⟨hyF, hyv_opp⟩ := List.mem_filter.mp hymem
          have hyv_eq : y v = x v := by
            apply hcrit v y hyF
            intro j hj hjne
            have hpred := List.all_eq_true.mp hall j hj
            simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpred
            rcases hpred with rfl | hnot_rest
            · exact absurd rfl hjne
            · have hnotin : j ∉ v :: rest := by
                intro hmem
                rcases List.mem_cons.mp hmem with rfl | hr
                · exact hjne rfl
                · have hc : rest.contains j = true := List.contains_iff_mem.mpr hr
                  rw [hc] at hnot_rest; cases hnot_rest
              exact hagree y hyF j hnotin
          have hopp := eq_of_beq hyv_opp
          rw [hyv_eq] at hopp
          cases hxv : x v <;> simp [hxv] at hopp
      simp only [hFopp, ↓reduceIte]; omega

/-! ### Part 3: All Permutations & Transposition Symmetry for PPZ -/

def insertEverywhere {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertEverywhere a bs).map (b :: ·)

def allPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: tl => (allPerms tl).flatMap (insertEverywhere a)

private theorem mem_insertEverywhere_iff {α : Type} (a : α) :
    ∀ (l π : List α), π ∈ insertEverywhere a l ↔ ∃ p1 p2, l = p1 ++ p2 ∧ π = p1 ++ a :: p2 := by
  intro l
  induction l with
  | nil =>
    intro π
    simp only [insertEverywhere, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨p1, p2, h1, h2⟩
      have hp1 : p1 = [] := by cases p1 <;> simp at h1 ⊢
      have hp2 : p2 = [] := by subst hp1; simpa using h1.symm
      subst hp1; subst hp2; exact h2
  | cons b bs ih =>
    intro π
    simp only [insertEverywhere, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨π', hπ', rfl⟩)
      · exact ⟨[], b :: bs, rfl, rfl⟩
      · rcases (ih π').mp hπ' with ⟨p1, p2, rfl, rfl⟩
        exact ⟨b :: p1, p2, rfl, rfl⟩
    · rintro ⟨p1, p2, h1, h2⟩
      cases p1 with
      | nil =>
        simp only [List.nil_append] at h1 h2
        left; rw [h2, h1]
      | cons c cs =>
        simp only [List.cons_append, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        right
        exact ⟨cs ++ a :: p2, (ih _).mpr ⟨cs, p2, rfl, rfl⟩, by simpa using h2.symm⟩

private theorem allPerms_complete {α : Type} [DecidableEq α] :
    ∀ (l π : List α), l.Nodup → π.Nodup → (∀ x, x ∈ π ↔ x ∈ l) → π ∈ allPerms l := by
  intro l
  induction l with
  | nil =>
    intro π _ _ heq
    cases π with
    | nil => simp [allPerms]
    | cons a _ => have := (heq a).mp List.mem_cons_self; simp at this
  | cons a tl ih =>
    intro π hlnd hπnd heq
    rw [List.nodup_cons] at hlnd
    have ha : a ∈ π := (heq a).mpr List.mem_cons_self
    rcases list_split_mem a π ha with ⟨p1, p2, rfl⟩
    have hnd_sp := (nodup_append_iff p1 (a :: p2)).mp hπnd
    have ha_p2 := (List.nodup_cons.mp hnd_sp.2.1).1
    have hp2_nd := (List.nodup_cons.mp hnd_sp.2.1).2
    have ha_p1 : a ∉ p1 := fun h => hnd_sp.2.2 a h List.mem_cons_self
    have hp12_nd : (p1 ++ p2).Nodup := (nodup_append_iff p1 p2).mpr
      ⟨hnd_sp.1, hp2_nd, fun z hz1 hz2 => hnd_sp.2.2 z hz1 (List.mem_cons_of_mem a hz2)⟩
    have heq' : ∀ x, x ∈ p1 ++ p2 ↔ x ∈ tl := by
      intro x
      have hx := heq x
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      constructor
      · intro h12
        have hxa : x ≠ a := by rintro rfl; rcases h12 with h | h; exact ha_p1 h; exact ha_p2 h
        have hm : x ∈ p1 ∨ x = a ∨ x ∈ p2 := by rcases h12 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
        rcases hx.mp hm with rfl | htl
        · exact absurd rfl hxa
        · exact htl
      · intro htl
        have hxa : x ≠ a := fun h => hlnd.1 (h ▸ htl)
        rcases hx.mpr (Or.inr htl) with h1 | rfl | h2
        · exact Or.inl h1
        · exact absurd rfl hxa
        · exact Or.inr h2
    unfold allPerms
    refine List.mem_flatMap.mpr ⟨p1 ++ p2, ih (p1 ++ p2) hlnd.2 hp12_nd heq', ?_⟩
    exact (mem_insertEverywhere_iff a (p1 ++ p2) (p1 ++ a :: p2)).mpr ⟨p1, p2, rfl, rfl⟩

private theorem allPerms_sound {α : Type} :
    ∀ (l π : List α), l.Nodup → π ∈ allPerms l → π.Nodup ∧ (∀ x, x ∈ π ↔ x ∈ l) := by
  intro l
  induction l with
  | nil =>
    intro π _ hmem
    simp only [allPerms, List.mem_singleton] at hmem
    subst hmem; exact ⟨List.nodup_nil, fun _ => Iff.rfl⟩
  | cons a tl ih =>
    intro π hlnd hmem
    rw [List.nodup_cons] at hlnd
    rcases List.mem_flatMap.mp hmem with ⟨π0, hπ0, hins⟩
    rcases ih π0 hlnd.2 hπ0 with ⟨hπ0_nd, hπ0_eq⟩
    rcases (mem_insertEverywhere_iff a π0 π).mp hins with ⟨p1, p2, rfl, rfl⟩
    have hnd12 := (nodup_append_iff p1 p2).mp hπ0_nd
    have ha_not : a ∉ p1 ++ p2 := fun h => hlnd.1 ((hπ0_eq a).mp h)
    have ha_p1 : a ∉ p1 := fun h => ha_not (List.mem_append_left p2 h)
    have ha_p2 : a ∉ p2 := fun h => ha_not (List.mem_append_right p1 h)
    refine ⟨(nodup_append_iff p1 (a :: p2)).mpr ⟨hnd12.1, List.nodup_cons.mpr ⟨ha_p2, hnd12.2.1⟩, ?_⟩, ?_⟩
    · intro z hz1 hz2
      rcases List.mem_cons.mp hz2 with rfl | hz2'
      · exact ha_p1 hz1
      · exact hnd12.2.2 z hz1 hz2'
    · intro x
      have hx0 := hπ0_eq x
      simp only [List.mem_append, List.mem_cons] at hx0 ⊢
      constructor
      · rintro (h1 | rfl | h2)
        · exact Or.inr (hx0.mp (Or.inl h1))
        · exact Or.inl rfl
        · exact Or.inr (hx0.mp (Or.inr h2))
      · rintro (rfl | htl)
        · exact Or.inr (Or.inl rfl)
        · rcases hx0.mpr htl with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)

private theorem nodup_insertEverywhere {α : Type} (a : α) :
    ∀ (l : List α), a ∉ l → (insertEverywhere a l).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp [insertEverywhere]
  | cons b bs ih =>
    intro hnot
    simp only [List.mem_cons, not_or] at hnot
    simp only [insertEverywhere, List.nodup_cons, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨π', _, heq⟩
      have := (List.cons.injEq a (b :: bs) b π').mp heq.symm
      exact hnot.1 this.1
    · have hnd := ih hnot.2
      have hmap : ∀ (ls : List (List α)), ls.Nodup → (ls.map (b :: ·)).Nodup := by
        intro ls hls; induction ls with
        | nil => simp
        | cons x xs ihx =>
          rw [List.nodup_cons] at hls
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨fun ⟨y, hy, heq⟩ => hls.1 (((List.cons.injEq b y b x).mp heq).2 ▸ hy), ihx hls.2⟩
      exact hmap _ hnd

private theorem nodup_allPerms {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → (allPerms l).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp [allPerms]
  | cons a tl ih =>
    intro hlnd
    rw [List.nodup_cons] at hlnd
    unfold allPerms
    have hrec := ih hlnd.2
    have hflat : ∀ (ps : List (List α)), ps.Nodup →
        (∀ π ∈ ps, a ∉ π) → (ps.flatMap (insertEverywhere a)).Nodup := by
      intro ps hps hnoa
      induction ps with
      | nil => simp
      | cons p rest ihr =>
        rw [List.nodup_cons] at hps
        simp only [List.flatMap_cons]
        rw [nodup_append_iff]
        refine ⟨nodup_insertEverywhere a p (hnoa p List.mem_cons_self),
                ihr hps.2 (fun q hq => hnoa q (List.mem_cons_of_mem p hq)), ?_⟩
        intro π hπ1 hπ2
        rcases List.mem_flatMap.mp hπ2 with ⟨q, hq, hπq⟩
        rcases (mem_insertEverywhere_iff a p π).mp hπ1 with ⟨p1, p2, rfl, rfl⟩
        rcases (mem_insertEverywhere_iff a q (p1 ++ a :: p2)).mp hπq with ⟨q1, q2, rfl, heq⟩
        -- Since `a ∉ p1 ++ p2` and `a ∉ q1 ++ q2`, `p1 = q1` and `p2 = q2`, so `p = q`!
        have hap : a ∉ p1 ++ p2 := hnoa _ List.mem_cons_self
        have haq : a ∉ q1 ++ q2 := hnoa _ (List.mem_cons_of_mem _ hq)
        have hsplit_eq : ∀ (x1 x2 y1 y2 : List α), a ∉ x1 → a ∉ y1 →
            x1 ++ a :: x2 = y1 ++ a :: y2 → x1 = y1 ∧ x2 = y2 := by
          intro x1
          induction x1 with
          | nil =>
            intro x2 y1 y2 _ hay1 h
            cases y1 with
            | nil => simp at h; exact ⟨rfl, h⟩
            | cons c cs =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
              exact absurd (h.1 ▸ List.mem_cons_self) hay1
          | cons c cs ihx =>
            intro x2 y1 y2 hax1 hay1 h
            cases y1 with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
              exact absurd (h.1.symm ▸ List.mem_cons_self) hax1
            | cons d ds =>
              simp only [List.cons_append, List.cons.injEq] at h
              rcases h with ⟨rfl, htail⟩
              have ⟨h1, h2⟩ := ihx x2 ds y2 (fun hh => hax1 (List.mem_cons_of_mem c hh))
                (fun hh => hay1 (List.mem_cons_of_mem c hh)) htail
              exact ⟨congrArg (c :: ·) h1, h2⟩
        have ⟨h1, h2⟩ := hsplit_eq p1 p2 q1 q2
          (fun h => hap (List.mem_append_left p2 h))
          (fun h => haq (List.mem_append_left q2 h)) heq
        subst h1; subst h2
        exact hps.1 hq
    exact hflat (allPerms tl) hrec (fun π hπ ha => hlnd.1 (((allPerms_sound tl π hlnd.2 hπ).2 a).mp ha))

private def swapFn {n : Nat} (u v x : Fin n) : Fin n :=
  if x = u then v else if x = v then u else x

/-- Transposition of two coordinates `u, v` inside a permutation `π`. -/
def swapElems {n : Nat} (u v : Fin n) (π : List (Fin n)) : List (Fin n) :=
  π.map (swapFn u v)

private theorem swapFn_inv {n : Nat} (u v x : Fin n) : swapFn u v (swapFn u v x) = x := by
  unfold swapFn
  by_cases h1 : x = u
  · rw [h1]; by_cases huv : v = u <;> simp [huv]
  · by_cases h2 : x = v
    · rw [h2]; simp
    · simp [h1, h2]

private theorem swapElems_inv {n : Nat} (u v : Fin n) (π : List (Fin n)) :
    swapElems u v (swapElems u v π) = π := by
  unfold swapElems
  rw [List.map_map]
  have : (swapFn u v ∘ swapFn u v) = id := funext (swapFn_inv u v)
  rw [this, List.map_id]

private theorem swapElems_mem_allPerms {n : Nat} (u v : Fin n) (π : List (Fin n))
    (hπ : π ∈ allPerms (List.finRange n)) :
    swapElems u v π ∈ allPerms (List.finRange n) := by
  rcases allPerms_sound (List.finRange n) π (List.nodup_finRange n) hπ with ⟨hnd, hcov⟩
  apply allPerms_complete (List.finRange n) (swapElems u v π) (List.nodup_finRange n)
  · have hmap_nd : ∀ l : List (Fin n), l.Nodup → (l.map (swapFn u v)).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨fun ⟨y, hy, heq⟩ => hl.1 (?_), ih hl.2⟩
        have : y = a := by
          have := congrArg (swapFn u v) heq
          simpa [swapFn_inv] using this
        exact this ▸ hy
    exact hmap_nd π hnd
  · intro x
    simp only [swapElems, List.mem_map, List.mem_finRange, iff_true]
    exact ⟨swapFn u v x, (hcov _).mpr (List.mem_finRange _), swapFn_inv u v x⟩

private theorem isLastInOrd_swap {n : Nat} (S : List (Fin n)) (u v : Fin n)
    (hu : u ∈ S) (hv : v ∈ S) :
    ∀ (π : List (Fin n)), isLastInOrd S u π = isLastInOrd S v (swapElems u v π) := by
  intro π
  induction π with
  | nil => rfl
  | cons a rest ih =>
    simp only [swapElems, List.map_cons, isLastInOrd]
    by_cases hau : a = u
    · rw [hau]
      have hsw_u : swapFn u v u = v := by simp [swapFn]
      simp only [hsw_u, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
      constructor
      · intro h j hj
        have hsw_mem : swapFn u v j ∈ S := by
          unfold swapFn
          by_cases h1 : j = u
          · simp [h1, hv]
          · by_cases h2 : j = v
            · have hvu : v ≠ u := fun h => h1 (h2.trans h)
              simp [h2, hvu, hu]
            · simp [h1, h2, hj]
        rcases h (swapFn u v j) hsw_mem with heq | hnot
        · left
          have := congrArg (swapFn u v) heq
          rw [swapFn_inv, hsw_u] at this; exact this
        · right; rintro ⟨w, hw, hwj⟩
          have hw_eq : w = swapFn u v j := by
            have := congrArg (swapFn u v) hwj; simpa [swapFn_inv] using this
          exact hnot (hw_eq ▸ hw)
      · intro h j hj
        have hsw_mem : swapFn u v j ∈ S := by
          unfold swapFn
          by_cases h1 : j = u
          · simp [h1, hv]
          · by_cases h2 : j = v
            · have hvu : v ≠ u := fun h => h1 (h2.trans h)
              simp [h2, hvu, hu]
            · simp [h1, h2, hj]
        rcases h (swapFn u v j) hsw_mem with heq | hnot
        · left
          have := congrArg (swapFn u v) heq
          rw [swapFn_inv] at this
          have hsw_v : swapFn u v v = u := by unfold swapFn; by_cases hvu : v = u <;> simp [hvu]
          rw [hsw_v] at this; exact this
        · right; intro hjr
          exact hnot ⟨j, hjr, rfl⟩
    · have hsw_ne : swapFn u v a ≠ v := by
        intro h
        have := congrArg (swapFn u v) h
        rw [swapFn_inv] at this
        have hsw_v : swapFn u v v = u := by unfold swapFn; by_cases hvu : v = u <;> simp [hvu]
        rw [hsw_v] at this; exact hau this
      simp only [hau, hsw_ne, ↓reduceIte]
      exact ih

/-- Deduplicate a list preserving membership and never increasing length. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: tl => if a ∈ tl then dedupList tl else a :: dedupList tl

theorem mem_dedupList {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a tl ih =>
    unfold dedupList
    by_cases ha : a ∈ tl
    · simp only [ha, ↓reduceIte, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => by rcases h with rfl | htl; exact ha; exact htl⟩
    · simp only [ha, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons a tl ih =>
    unfold dedupList
    by_cases ha : a ∈ tl
    · simp only [ha, ↓reduceIte]; exact ih
    · simp only [ha, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun h => ha ((mem_dedupList tl a).mp h), ih⟩

theorem length_dedupList_le {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    unfold dedupList
    by_cases ha : a ∈ tl
    · simp only [ha, ↓reduceIte, List.length_cons]; omega
    · simp only [ha, ↓reduceIte, List.length_cons]; omega

/-- **Permutation Symmetry Lemma:**
    In `allPerms (List.finRange n)`, any element `i ∈ S` (with `S.length ≤ d`) appears LAST
    among `S` in at least `(allPerms (List.finRange n)).length / d` permutations. -/
theorem perm_last_count_ge {n d : Nat} (S : List (Fin n)) (i : Fin n)
    (hi : i ∈ S) (hSd : S.length ≤ d) :
    (allPerms (List.finRange n)).length ≤
      d * ((allPerms (List.finRange n)).filter (isLastInOrd S i)).length := by
  let P := allPerms (List.finRange n)
  let S' := dedupList S
  have hP_nd : P.Nodup := nodup_allPerms (List.finRange n) (List.nodup_finRange n)
  have hi' : i ∈ S' := (mem_dedupList S i).mpr hi
  have hS'_len : S'.length ≤ d := Nat.le_trans (length_dedupList_le S) hSd
  -- `isLastInOrd S i π = isLastInOrd S' i π` since S and S' have identical membership!
  have hlast_eq : ∀ (u : Fin n) (π : List (Fin n)), isLastInOrd S u π = isLastInOrd S' u π := by
    intro u π; induction π with
    | nil => rfl
    | cons v rest ih =>
      simp only [isLastInOrd]
      by_cases hvu : v = u
      · simp only [hvu, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, S', mem_dedupList]
      · simp only [hvu, ↓reduceIte]; exact ih
  -- For every `u ∈ S'`, `count(isLastInOrd S' u) = count(isLastInOrd S' i)` via `swapElems u i`!
  have hsym : ∀ u ∈ S', (P.filter (isLastInOrd S' u)).length = (P.filter (isLastInOrd S' i)).length := by
    intro u hu
    let Psw := P.map (swapElems u i)
    have hPsw_nd : Psw.Nodup := by
      have hgen : ∀ ls : List (List (Fin n)), ls.Nodup → (ls.map (swapElems u i)).Nodup := by
        intro ls hls; induction ls with
        | nil => simp
        | cons a tl ih =>
          rw [List.nodup_cons] at hls
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨fun ⟨y, hy, heq⟩ => hls.1 (?_), ih hls.2⟩
          have : y = a := by
            have := congrArg (swapElems u i) heq
            simpa [swapElems_inv] using this
          exact this ▸ hy
      exact hgen P hP_nd
    have hPsw_eq : ∀ π, π ∈ P ↔ π ∈ Psw := fun π => by
      simp only [Psw, List.mem_map]
      exact ⟨fun hπ => ⟨swapElems u i π, swapElems_mem_allPerms u i π hπ, swapElems_inv u i π⟩,
             fun ⟨π0, hπ0, heq⟩ => heq ▸ swapElems_mem_allPerms u i π0 hπ0⟩
    have hlen_eq := filter_length_eq_of_nodup_equiv (isLastInOrd S' i) P Psw hP_nd hPsw_nd hPsw_eq
    have hmap_f : ∀ ls : List (List (Fin n)),
        ((ls.map (swapElems u i)).filter (isLastInOrd S' i)).length =
        (ls.filter (isLastInOrd S' u)).length := by
      intro ls; induction ls with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.map_cons, List.filter_cons]
        rw [← isLastInOrd_swap S' u i hu hi' a]
        cases isLastInOrd S' u a <;> simp [ih]
    rw [hmap_f P] at hlen_eq
    exact hlen_eq.symm
  -- Every `π ∈ P` has SOME `u ∈ S'` with `isLastInOrd S' u π = true`!
  have hex_last : ∀ π ∈ P, ∃ u ∈ S', isLastInOrd S' u π = true := by
    intro π hπ
    have hπ_cov := (allPerms_sound (List.finRange n) π (List.nodup_finRange n) hπ).2
    have hgen_nd : ∀ l : List (Fin n), l.Nodup → (∃ w ∈ S', w ∈ l) →
        ∃ u ∈ S', isLastInOrd S' u l = true := by
      intro l
      induction l with
      | nil => rintro _ ⟨_, _, h⟩; simp at h
      | cons v rest ih =>
        intro hnd hex
        rw [List.nodup_cons] at hnd
        by_cases hrest : ∃ w ∈ S', w ∈ rest
        · rcases ih hnd.2 hrest with ⟨u, huS, hulast⟩
          have hu_in_rest : u ∈ rest := by
            have hmem : ∀ ls : List (Fin n), isLastInOrd S' u ls = true → u ∈ ls := by
              intro ls; induction ls with
              | nil => simp [isLastInOrd]
              | cons a tl ihl =>
                simp only [isLastInOrd]
                by_cases hau : a = u
                · subst hau; intro _; exact List.mem_cons_self
                · simp only [hau, ↓reduceIte]; intro h; exact List.mem_cons_of_mem a (ihl h)
            exact hmem rest hulast
          have hvu : v ≠ u := fun h => hnd.1 (h ▸ hu_in_rest)
          exact ⟨u, huS, by simp [isLastInOrd, hvu, hulast]⟩
        · rcases hex with ⟨w, hwS, hwl⟩
          rcases List.mem_cons.mp hwl with rfl | hwr
          · refine ⟨w, hwS, ?_⟩
            simp only [isLastInOrd, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
              Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
            intro j hj
            right; intro hjr; exact hrest ⟨j, hj, hjr⟩
          · exact absurd ⟨w, hwS, hwr⟩ hrest
    exact hgen_nd π (allPerms_sound (List.finRange n) π (List.nodup_finRange n) hπ).1
      ⟨i, hi', (hπ_cov i).mpr (List.mem_finRange i)⟩
  -- Sum over `π ∈ P` and `u ∈ S'`:
  have h1 : P.length ≤ natSum (P.map (fun π => natSum (S'.map (fun u => if isLastInOrd S' u π then 1 else 0)))) := by
    have hconst : P.length = natSum (P.map (fun _ => 1)) := by rw [natSum_map_const]; omega
    rw [hconst]
    apply natSum_map_le P
    intro π hπ
    rcases hex_last π hπ with ⟨u, huS, hulast⟩
    have h1_le : ∀ (ls : List (Fin n)), u ∈ ls →
        1 ≤ natSum (ls.map (fun w => if isLastInOrd S' w π then 1 else 0)) := by
      intro ls hu; induction ls with
      | nil => simp at hu
      | cons a tl ih =>
        simp only [List.map_cons, natSum]
        rcases List.mem_cons.mp hu with rfl | htl
        · simp [hulast]
        · have := ih htl; omega
    exact h1_le S' huS
  rw [natSum_map_swap] at h1
  have h2 : natSum (S'.map (fun u => natSum (P.map (fun π => if isLastInOrd S' u π then 1 else 0)))) =
      S'.length * (P.filter (isLastInOrd S' i)).length := by
    have hcongr : natSum (S'.map (fun u => natSum (P.map (fun π => if isLastInOrd S' u π then 1 else 0)))) =
        natSum (S'.map (fun _ => (P.filter (isLastInOrd S' i)).length)) := by
      apply natSum_map_congr S'
      intro u hu
      rw [natSum_eq_filter_length P (isLastInOrd S' u), hsym u hu]
    rw [hcongr, natSum_map_const]
  rw [h2] at h1
  have hfilt_eq : P.filter (isLastInOrd S' i) = P.filter (isLastInOrd S i) := by
    congr 1; funext π; exact (hlast_eq i π).symm
  rw [hfilt_eq] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hS'_len)

/-! ### Part 4: The Paturi–Pudlák–Zane (PPZ) Satisfiability Coding Lemma -/

/-- **PPZ Satisfiability Coding Lemma for `d`-Locally Isolated Sets (`ppz_isolated_bound`):**
    If `F ⊆ {0,1}ⁿ` is duplicate-free and every `x ∈ F` has, for every coordinate `i`, a
    dependency set `crit i` of size `≤ d` (`d ≥ 1`) containing `i` such that no `y ∈ F` agrees
    with `x ⊕ e_i` on `crit i`, then `F.length ^ d ≤ 2 ^ (n * (d - 1))`. -/
theorem ppz_isolated_bound {n d : Nat} (hd : 1 ≤ d) (F : List (Fin n → Bool)) (hnd : F.Nodup)
    (hisol : ∀ x ∈ F, ∃ crit : Fin n → List (Fin n),
      (∀ i : Fin n, i ∈ crit i ∧ (crit i).length ≤ d) ∧
      (∀ i : Fin n, ∀ y ∈ F, (∀ j ∈ crit i, j ≠ i → y j = x j) → y i = x i)) :
    F.length ^ d ≤ 2 ^ (n * (d - 1)) := by
  by_cases hemp : F = []
  · subst hemp
    have : 0 ^ d = 0 := Nat.zero_pow (by omega)
    simp [this]
  · let P := allPerms (List.finRange n)
    have hP_pos : 0 < P.length := by
      have hmem : List.finRange n ∈ P :=
        allPerms_complete (List.finRange n) (List.finRange n) (List.nodup_finRange n)
          (List.nodup_finRange n) (fun _ => Iff.rfl)
      exact List.length_pos_of_mem hmem
    -- Step 1: For EVERY `x ∈ F`, `((P.length)^d) * 2^n ≤ (∑_{π ∈ P} 2^(forcedCount π F x))^d`!
    let S (x : Fin n → Bool) : Nat := natSum (P.map (fun π => 2 ^ forcedCount π F x))
    have hS_lb : ∀ x ∈ F, P.length ^ d * 2 ^ n ≤ S x ^ d := by
      intro x hx
      rcases hisol x hx with ⟨crit, hcrit_sz, hcrit_ok⟩
      -- Lower bound `∑_{π ∈ P} forcedCount π F x` via `critForcedCount`:
      have hsum_fc : P.length * n ≤ d * natSum (P.map (fun π => forcedCount π F x)) := by
        have h1 : natSum (P.map (fun π => critForcedCount crit π)) ≤
            natSum (P.map (fun π => forcedCount π F x)) := by
          apply natSum_map_le P
          intro π hπ
          have hcov := (allPerms_sound (List.finRange n) π (List.nodup_finRange n) hπ).2
          exact forcedCount_ge_critForcedCount crit x π F
            (fun _ _ j hj => absurd ((hcov j).mpr (List.mem_finRange j)) hj) hcrit_ok
        have h2 : natSum (P.map (fun π => critForcedCount crit π)) =
            natSum ((List.finRange n).map (fun i => (P.filter (isLastInOrd (crit i) i)).length)) := by
          have hcongr : natSum (P.map (fun π => critForcedCount crit π)) =
              natSum (P.map (fun π => natSum ((List.finRange n).map (fun i => if isLastInOrd (crit i) i π then 1 else 0)))) := by
            apply natSum_map_congr P
            intro π hπ
            rcases allPerms_sound (List.finRange n) π (List.nodup_finRange n) hπ with ⟨hπnd, hπcov⟩
            rw [critForcedCount_eq_sum_isLast crit π hπnd]
            exact natSum_map_eq_of_nodup_equiv (fun i => if isLastInOrd (crit i) i π then 1 else 0)
              π (List.finRange n) hπnd (List.nodup_finRange n) hπcov
          rw [hcongr, natSum_map_swap]
          apply natSum_map_congr (List.finRange n)
          intro i _
          exact natSum_eq_filter_length P (isLastInOrd (crit i) i)
        have h3 : P.length * n ≤
            d * natSum ((List.finRange n).map (fun i => (P.filter (isLastInOrd (crit i) i)).length)) := by
          rw [← natSum_map_mul]
          have hlhs : P.length * n = natSum ((List.finRange n).map (fun _ => P.length)) := by
            rw [natSum_map_const, List.length_finRange, Nat.mul_comm]
          rw [hlhs, List.map_map]
          apply natSum_map_le (List.finRange n)
          intro i _
          exact perm_last_count_ge (crit i) i (hcrit_sz i).1 (hcrit_sz i).2
        have h4 : d * natSum (P.map (fun π => critForcedCount crit π)) ≤
            d * natSum (P.map (fun π => forcedCount π F x)) := Nat.mul_le_mul_left d h1
        rw [h2] at h4
        omega
      -- Apply AM-GM to `P.map (fun π => 2 ^ forcedCount π F x)`:
      have hamgm := am_gm_nat (P.map (fun π => 2 ^ forcedCount π F x))
      rw [List.length_map, natProd_map_pow2] at hamgm
      -- Raise AM-GM to the `d`-th power!
      have hpow_d := Nat.pow_le_pow_left hamgm d
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow_d
      -- Note `2 ^ (natSum * d) ≥ 2 ^ (P.length * n)`:
      have h2_le : 2 ^ (P.length * n) ≤ 2 ^ (natSum (P.map (fun π => forcedCount π F x)) * d) := by
        apply Nat.pow_le_pow_right (by omega)
        rw [Nat.mul_comm _ d]; exact hsum_fc
      have hcomb : (P.length ^ d * 2 ^ n) ^ P.length ≤ (S x ^ d) ^ P.length := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
        have hswap1 : d * P.length = P.length * d := Nat.mul_comm d P.length
        have hswap2 : n * P.length = P.length * n := Nat.mul_comm n P.length
        rw [hswap1, hswap2]
        exact Nat.le_trans (Nat.mul_le_mul_left _ h2_le) hpow_d
      exact le_of_pow_le_pow hP_pos hcomb
    -- Step 2: Total sum `∑_{x ∈ F} S x = P.length * 2^n` via `forcedCount_sum_eq`!
    have htotal : natSum (F.map S) = P.length * 2 ^ n := by
      dsimp only [S]
      rw [natSum_map_swap]
      have hcongr : natSum (P.map (fun π => natSum (F.map (fun x => 2 ^ forcedCount π F x)))) =
          natSum (P.map (fun _ => 2 ^ n)) := by
        apply natSum_map_congr P
        intro π hπ
        rcases allPerms_sound (List.finRange n) π (List.nodup_finRange n) hπ with ⟨hπnd, hπcov⟩
        have hlen_π : π.length = n := by
          have hft : ∀ ls : List (Fin n), ls.filter (fun _ => true) = ls := by
            intro ls; induction ls with | nil => rfl | cons _ _ ih => simp [ih]
          have := filter_length_eq_of_nodup_equiv (fun _ => true) π (List.finRange n) hπnd
            (List.nodup_finRange n) hπcov
          rw [hft π, hft (List.finRange n), List.length_finRange] at this
          exact this
        have hsep : ∀ x ∈ F, ∀ y ∈ F, (∀ i ∈ π, x i = y i) → x = y := by
          intro x _ y _ hall; funext i
          exact hall i ((hπcov i).mpr (List.mem_finRange i))
        rw [forcedCount_sum_eq π F hnd hemp hsep, hlen_π]
      rw [hcongr, natSum_map_const]
    -- Step 3: Pick `x* ∈ F` minimizing `S x`, so `F.length * S x* ≤ P.length * 2^n`!
    have hex_min : ∃ x ∈ F, F.length * S x ≤ natSum (F.map S) := by
      have hgen : ∀ l : List (Fin n → Bool), l ≠ [] → ∃ x ∈ l, l.length * S x ≤ natSum (l.map S) := by
        intro l hne
        induction l with
        | nil => exact absurd rfl hne
        | cons a tl ih =>
          cases tl with
          | nil => exact ⟨a, List.mem_cons_self, by simp [natSum]⟩
          | cons b bs =>
            rcases ih (List.cons_ne_nil b bs) with ⟨w, hw, hle⟩
            simp only [List.length_cons, List.map_cons, natSum, Nat.add_mul, Nat.one_mul] at hle ⊢
            by_cases hcmp : S a ≤ S w
            · refine ⟨a, List.mem_cons_self, ?_⟩
              have hmul : (bs.length + 1) * S a ≤ (bs.length + 1) * S w := Nat.mul_le_mul_left _ hcmp
              simp only [Nat.add_mul, Nat.one_mul] at hmul
              omega
            · exact ⟨w, List.mem_cons_of_mem a hw, by omega⟩
      exact hgen F hemp
    rcases hex_min with ⟨xstar, hxstar, hmin_le⟩
    rw [htotal] at hmin_le
    -- Step 4: Raise `F.length * S xstar ≤ P.length * 2^n` to `d` and cancel `P.length^d * 2^n`!
    have hpow_tot : F.length ^ d * S xstar ^ d ≤ P.length ^ d * (2 ^ n) ^ d := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hmin_le d
    have hstep_lb := hS_lb xstar hxstar
    have hcomb2 : F.length ^ d * (P.length ^ d * 2 ^ n) ≤ P.length ^ d * (2 ^ n) ^ d :=
      Nat.le_trans (Nat.mul_le_mul_left _ hstep_lb) hpow_tot
    have hrhs_eq : P.length ^ d * (2 ^ n) ^ d = 2 ^ (n * (d - 1)) * (P.length ^ d * 2 ^ n) := by
      rw [← Nat.pow_mul]
      have hd_eq : n * d = n * (d - 1) + n := by
        have : d = (d - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.mul_add, Nat.mul_one]
      rw [hd_eq, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_comm]
    rw [hrhs_eq] at hcomb2
    have hpos_fac : 0 < P.length ^ d * 2 ^ n :=
      Nat.mul_pos (Nat.pow_pos hP_pos) (Nat.pow_pos (by omega))
    exact Nat.le_of_mul_le_mul_right hcomb2 hpos_fac

/-! ### Part 5: `d`-Local Image Lower Bound for `PARITY_n` & Exact Total `B₂`-MCSP Barrier -/

/-- Parity of all `n` input bits. -/
def parityBool {n : Nat} (x : Fin n → Bool) : Bool :=
  listXor (List.finRange n) x

/-- Flip coordinate `i` of `x`. -/
def flipCoord {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  setCoord x i (!(x i))

theorem flipCoord_inv {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    flipCoord (flipCoord x i) i = x := by
  funext j
  unfold flipCoord setCoord
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem parityBool_flipCoord {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    parityBool (flipCoord x i) = !(parityBool x) := by
  unfold parityBool
  have hgen : ∀ l : List (Fin n), l.Nodup → i ∈ l →
      listXor l (flipCoord x i) = !(listXor l x) := by
    intro l hnd hi
    induction l with
    | nil => simp at hi
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      rw [listXor_cons, listXor_cons]
      rcases List.mem_cons.mp hi with rfl | htl
      · have hrest : listXor tl (flipCoord x i) = listXor tl x := by
          have hcongr : ∀ ls : List (Fin n), i ∉ ls → listXor ls (flipCoord x i) = listXor ls x := by
            intro ls hno; induction ls with
            | nil => rfl
            | cons b bs ihb =>
              simp only [List.mem_cons, not_or] at hno
              rw [listXor_cons, listXor_cons, ihb hno.2]
              have hbi : b ≠ i := fun h => hno.1 h.symm
              simp [flipCoord, setCoord, hbi]
          exact hcongr tl hnd.1
        rw [hrest]
        simp only [flipCoord, setCoord, ↓reduceIte]
        cases x i <;> cases listXor tl x <;> rfl
      · have hai : a ≠ i := fun h => hnd.1 (h ▸ htl)
        rw [ih hnd.2 htl]
        simp only [flipCoord, setCoord, hai, ↓reduceIte]
        cases x a <;> cases listXor tl x <;> rfl
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

theorem parityBool_zeroVec (n : Nat) : parityBool (zeroVec n) = false := by
  unfold parityBool zeroVec
  exact listXor_false (List.finRange n)

theorem parityBool_true_count (n : Nat) (hn : 1 ≤ n) :
    ((allAssignments n).filter parityBool).length = 2 ^ (n - 1) := by
  let U := allAssignments n
  have hU_nd : U.Nodup := nodup_allAssignments n
  let i0 : Fin n := ⟨0, by omega⟩
  let Uf := U.map (fun x => flipCoord x i0)
  have hUf_nd : Uf.Nodup := by
    have hgen : ∀ ls : List (Fin n → Bool), ls.Nodup → (ls.map (fun x => flipCoord x i0)).Nodup := by
      intro ls hls; induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hls
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨fun ⟨y, hy, heq⟩ => hls.1 (?_), ih hls.2⟩
        have : y = a := by
          have := congrArg (fun z => flipCoord z i0) heq
          simpa [flipCoord_inv] using this
        exact this ▸ hy
    exact hgen U hU_nd
  have hUf_eq : ∀ x, x ∈ U ↔ x ∈ Uf := fun x => by
    simp only [Uf, List.mem_map]
    exact ⟨fun _ => ⟨flipCoord x i0, mem_allAssignments n _, flipCoord_inv x i0⟩,
           fun _ => mem_allAssignments n x⟩
  have hlen_eq := filter_length_eq_of_nodup_equiv parityBool U Uf hU_nd hUf_nd hUf_eq
  have hmap_f : ∀ ls : List (Fin n → Bool),
      ((ls.map (fun x => flipCoord x i0)).filter parityBool).length =
      (ls.filter (fun x => !(parityBool x))).length := by
    intro ls; induction ls with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons, parityBool_flipCoord]
      cases parityBool a <;> simp [ih]
  rw [hmap_f U] at hlen_eq
  have hsum : ∀ ls : List (Fin n → Bool),
      (ls.filter parityBool).length + (ls.filter (fun x => !(parityBool x))).length = ls.length := by
    intro ls; induction ls with
    | nil => rfl
    | cons a tl ih => simp only [List.filter_cons, List.length_cons]; cases parityBool a <;> simp <;> omega
  have htot := hsum U
  rw [allAssignments_length n] at htot
  have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    omega
  dsimp only [U] at hlen_eq htot
  omega

/-- A truth-table map `R : (Fin n → Bool) → (Fin q → Bool) → Bool` is `d`-local if every
    output bit `y` depends on at most `d` input coordinates of `x`. -/
def IsDLocalTable {n q : Nat} (d : Nat) (R : (Fin n → Bool) → (Fin q → Bool) → Bool) : Prop :=
  ∀ y : Fin q → Bool, ∃ S : List (Fin n), S.length ≤ d ∧
    ∀ x1 x2 : Fin n → Bool, (∀ i ∈ S, x1 i = x2 i) → R x1 y = R x2 y

/-- **Unconditional `d`-Local Image Lower Bound for `PARITY_n` (`d_local_parity_image_lb`):**
    If `R : (Fin n → Bool) → (Fin q → Bool) → Bool` is `d`-local (`d ≥ 1`, `n ≥ 1`) and
    separates `PARITY_n = true` from `PARITY_n = false`, then the deduplicated set of YES
    images `Y` satisfies `2 ^ (n - d) ≤ Y.length ^ d`. -/
theorem d_local_parity_image_lb {n q d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (R : (Fin n → Bool) → (Fin q → Bool) → Bool)
    (hloc : IsDLocalTable d R)
    (hsep : ∀ x1 x2 : Fin n → Bool, parityBool x1 = true → parityBool x2 = false → R x1 ≠ R x2) :
    let Y := dedupList (((allAssignments n).filter parityBool).map R)
    2 ^ (n - d) ≤ Y.length ^ d := by
  intro Y
  let yesIn := (allAssignments n).filter parityBool
  have hyes_nd : yesIn.Nodup := nodup_filter_gen parityBool (allAssignments n) (nodup_allAssignments n)
  have hyes_len : yesIn.length = 2 ^ (n - 1) := parityBool_true_count n hn
  -- Every fiber `F_z = yesIn.filter (fun x => R x == z)` satisfies `F_z.length ^ d ≤ 2 ^ (n * (d - 1))`!
  have hfiber_ub : ∀ z ∈ Y, (yesIn.filter (fun x => R x == z)).length ^ d ≤ 2 ^ (n * (d - 1)) := by
    intro z _
    let Fz := yesIn.filter (fun x => R x == z)
    apply ppz_isolated_bound hd Fz (nodup_filter_gen _ yesIn hyes_nd)
    intro x hx
    have ⟨hx_yes, hRxz⟩ := List.mem_filter.mp hx
    have hx_par : parityBool x = true := (List.mem_filter.mp hx_yes).2
    have hRx_eq : R x = z := eq_of_beq hRxz
    -- For each `i : Fin n`, `flipCoord x i` has parity `false`, so `R x ≠ R (flipCoord x i)`,
    -- hence some `y` differs, supplying a `d`-local set `S` containing `i`!
    have hex_S : ∀ i : Fin n, ∃ S : List (Fin n),
        (i ∈ S ∧ S.length ≤ d) ∧
        (∀ y ∈ Fz, (∀ j ∈ S, j ≠ i → y j = x j) → y i = x i) := by
      intro i
      have hflip_par : parityBool (flipCoord x i) = false := by
        rw [parityBool_flipCoord, hx_par]; rfl
      have hne : R x ≠ R (flipCoord x i) := hsep x (flipCoord x i) hx_par hflip_par
      have hex_y : ∃ y : Fin q → Bool, R x y ≠ R (flipCoord x i) y :=
        Classical.byContradiction (fun hno => hne (funext (fun y => Classical.byContradiction (fun h => hno ⟨y, h⟩))))
      rcases hex_y with ⟨y0, hy0⟩
      rcases hloc y0 with ⟨S, hSlen, hSdep⟩
      have hiS : i ∈ S := Classical.byContradiction (fun hni => hy0 (hSdep x (flipCoord x i) (fun j hj => by
        have hji : j ≠ i := fun h => hni (h ▸ hj)
        simp [flipCoord, setCoord, hji])))
      refine ⟨S, ⟨hiS, hSlen⟩, fun u hu hagree => ?_⟩
      have hRu : R u = z := eq_of_beq (List.mem_filter.mp hu).2
      exact Classical.byContradiction (fun hui => by
        have hsame : ∀ j ∈ S, u j = flipCoord x i j := by
          intro j hj
          by_cases hji : j = i
          · subst hji; unfold flipCoord setCoord; simp only [↓reduceIte]
            cases hux : u j <;> cases hxx : x j <;> simp [hux, hxx] at hui ⊢
          · unfold flipCoord setCoord; simp only [hji, ↓reduceIte]; exact hagree j hj hji
        have heq_y0 := hSdep u (flipCoord x i) hsame
        rw [hRu, ← hRx_eq] at heq_y0
        exact hy0 heq_y0)
    -- Extract Skolem function `crit : Fin n → List (Fin n)` via Classical.choose
    refine ⟨fun i => Classical.choose (hex_S i),
            fun i => (Classical.choose_spec (hex_S i)).1,
            fun i => (Classical.choose_spec (hex_S i)).2⟩
  -- Cover `yesIn` by fibers over `Y`: `yesIn.length ≤ ∑_{z ∈ Y} |F_z|`
  have hY_ne : Y ≠ [] := by
    intro hemp
    have hpos : 0 < yesIn.length := by rw [hyes_len]; exact Nat.pow_pos (by omega)
    cases hy : yesIn with
    | nil => rw [hy] at hpos; simp at hpos
    | cons a _ =>
      have ha_in : a ∈ yesIn := by rw [hy]; exact List.mem_cons_self
      have : R a ∈ Y := (mem_dedupList _ _).mpr (List.mem_map.mpr ⟨a, ha_in, rfl⟩)
      rw [hemp] at this; simp at this
  have hcover_sum : yesIn.length ≤ natSum (Y.map (fun z => (yesIn.filter (fun x => R x == z)).length)) := by
    have h1 : ∀ ls : List (Fin n → Bool), (∀ x ∈ ls, R x ∈ Y) →
        ls.length ≤ natSum (Y.map (fun z => (ls.filter (fun x => R x == z)).length)) := by
      intro ls hls
      induction ls with
      | nil => exact Nat.zero_le _
      | cons a tl ih =>
        have haY : R a ∈ Y := hls a List.mem_cons_self
        have hrec := ih (fun x hx => hls x (List.mem_cons_of_mem a hx))
        have hstep : ∀ zs : List ((Fin q → Bool) → Bool), R a ∈ zs →
            natSum (zs.map (fun z => (tl.filter (fun x => R x == z)).length)) + 1 ≤
            natSum (zs.map (fun z => ((a :: tl).filter (fun x => R x == z)).length)) := by
          intro zs hmem
          induction zs with
          | nil => simp at hmem
          | cons z rest ihz =>
            simp only [List.map_cons, natSum]
            have hhead_len : ((a :: tl).filter (fun x => R x == z)).length =
                (if R a == z then 1 else 0) + (tl.filter (fun x => R x == z)).length := by
              rw [List.filter_cons]; cases (R a == z) <;> simp <;> omega
            rw [hhead_len]
            rcases List.mem_cons.mp hmem with rfl | hrest
            · simp only [beq_self_eq_true, ↓reduceIte]
              have hle_rest : natSum (rest.map (fun z' => (tl.filter (fun x => R x == z')).length)) ≤
                  natSum (rest.map (fun z' => ((a :: tl).filter (fun x => R x == z')).length)) := by
                apply natSum_map_le rest
                intro z' _; rw [List.filter_cons]; cases (R a == z') <;> simp <;> omega
              omega
            · have hr := ihz hrest
              cases (R a == z) <;> simp <;> omega
        have hs := hstep Y haY
        simp only [List.length_cons]; omega
    exact h1 yesIn (fun x hx => (mem_dedupList _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  -- Pick `zmax ∈ Y` maximizing fiber size!
  have hex_max : ∃ z ∈ Y, natSum (Y.map (fun w => (yesIn.filter (fun x => R x == w)).length)) ≤
      Y.length * (yesIn.filter (fun x => R x == z)).length := by
    let fz := fun w => (yesIn.filter (fun x => R x == w)).length
    have hgen : ∀ zs : List ((Fin q → Bool) → Bool), zs ≠ [] →
        ∃ z ∈ zs, natSum (zs.map fz) ≤ zs.length * fz z := by
      intro zs hne
      induction zs with
      | nil => exact absurd rfl hne
      | cons a tl ih =>
        cases tl with
        | nil => exact ⟨a, List.mem_cons_self, by simp [natSum]⟩
        | cons b bs =>
          rcases ih (List.cons_ne_nil b bs) with ⟨w, hw, hle⟩
          simp only [List.length_cons, List.map_cons, natSum, Nat.add_mul, Nat.one_mul] at hle ⊢
          by_cases hcmp : fz w ≤ fz a
          · refine ⟨a, List.mem_cons_self, ?_⟩
            have hmul : (bs.length + 1) * fz w ≤ (bs.length + 1) * fz a := Nat.mul_le_mul_left _ hcmp
            simp only [Nat.add_mul, Nat.one_mul] at hmul
            omega
          · exact ⟨w, List.mem_cons_of_mem a hw, by omega⟩
    exact hgen Y hY_ne
  rcases hex_max with ⟨zmax, hzmax, hmax_le⟩
  have htot : 2 ^ (n - 1) ≤ Y.length * (yesIn.filter (fun x => R x == zmax)).length := by
    rw [← hyes_len]; exact Nat.le_trans hcover_sum hmax_le
  have hpow : (2 ^ (n - 1)) ^ d ≤ Y.length ^ d * 2 ^ (n * (d - 1)) := by
    have h1 := Nat.pow_le_pow_left htot d
    rw [Nat.mul_pow] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (hfiber_ub zmax hzmax))
  by_cases hnd_cmp : d ≤ n
  · have hlhs_eq : (2 ^ (n - 1)) ^ d = 2 ^ (n - d) * 2 ^ (n * (d - 1)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      have h1 : (n - 1) * d = n * d - d := by rw [Nat.sub_mul, Nat.one_mul]
      have h2 : n * (d - 1) = n * d - n := by rw [Nat.mul_sub, Nat.mul_one]
      have h3 : n ≤ n * d := by
        have := Nat.mul_le_mul_left n hd; simpa using this
      omega
    rw [hlhs_eq] at hpow
    exact Nat.le_of_mul_le_mul_right hpow (Nat.pow_pos (by omega))
  · have h0 : n - d = 0 := by omega
    rw [h0, Nat.pow_zero]
    have hYpos : 1 ≤ Y.length := by
      cases hY : Y with
      | nil => exact absurd hY hY_ne
      | cons _ _ => simp
    exact Nat.one_le_pow d Y.length hYpos

/-- **Unconditional Local-Reduction Barrier for Exact Total `B₂`-MCSP (`local_reduction_parity_to_mcsp_barrier`):**
    Suppose `x ↦ (toTable x, toBudget x)` is ANY exact many-one reduction from `PARITY_n` to
    Exact Total `B₂`-MCSP on `q`-input truth tables such that:
    - every output truth-table bit is `d`-local (`d ≥ 1`), and
    - `toBudget x` depends on a set `S_bud` of at most `L` coordinates (`S_bud.length ≤ L`).
    If the baseline UNSAT truth table `toTable (zeroVec n)` has `B₂`-circuit size `≤ U`, then
    `2 ^ (n - L - d) ≤ (circuitCountBound q (U - 1)) ^ d`. -/
theorem local_reduction_parity_to_mcsp_barrier {n q d L U : Nat} (hd : 1 ≤ d)
    (hfree : L + 1 ≤ n)
    (toTable : (Fin n → Bool) → (Fin q → Bool) → Bool)
    (toBudget : (Fin n → Bool) → Nat)
    (hloc : IsDLocalTable d toTable)
    (S_bud : List (Fin n)) (hS_len : S_bud.length ≤ L)
    (hbud_dep : ∀ x1 x2 : Fin n → Bool, (∀ i ∈ S_bud, x1 i = x2 i) → toBudget x1 = toBudget x2)
    (hsound : ∀ x : Fin n → Bool, parityBool x = true ↔ Circuit.SizeLe (toTable x) (toBudget x))
    (hbase : Circuit.SizeLe (toTable (zeroVec n)) U) :
    2 ^ (n - L - d) ≤ (circuitCountBound q (U - 1)) ^ d := by
  -- Extract free coordinates `free := (List.finRange n).filter (fun i => !(S_bud.contains i))`
  let free : List (Fin n) := (List.finRange n).filter (fun i => !(S_bud.contains i))
  have hfree_nd : free.Nodup := nodup_filter_gen _ (List.finRange n) (List.nodup_finRange n)
  have hfree_len : n - L ≤ free.length := by
    have hsplit : free.length + ((List.finRange n).filter (fun i => S_bud.contains i)).length = n := by
      have hgen : ∀ l : List (Fin n),
          (l.filter (fun i => !(S_bud.contains i))).length + (l.filter (fun i => S_bud.contains i)).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
          rw [List.filter_cons, List.filter_cons]
          cases S_bud.contains a <;>
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
            omega
      simpa [free, List.length_finRange] using hgen (List.finRange n)
    have hcov_in : ((List.finRange n).filter (fun i => S_bud.contains i)).length ≤ S_bud.length := by
      apply nodup_length_le_of_cover id _ S_bud (nodup_filter_gen _ _ (List.nodup_finRange n))
      intro x hx
      exact ⟨x, List.contains_iff_mem.mp (List.mem_filter.mp hx).2, rfl⟩
    omega
  let n' := free.length
  have hn'_pos : 1 ≤ n' := by omega
  -- Embed `Fin n' → Bool` into `Fin n → Bool` by setting all coordinates outside `free` to `false`!
  let idxOf (k : Fin n') : Fin n := free.get k
  have hidx_inj : ∀ k1 k2 : Fin n', idxOf k1 = idxOf k2 → k1 = k2 := by
    have hnodup_get : ∀ (l : List (Fin n)), l.Nodup → ∀ (i j : Fin l.length), l.get i = l.get j → i = j := by
      intro l
      induction l with
      | nil => intro _ i; exact Fin.elim0 i
      | cons a tl ih =>
        intro hnd i j hij
        rw [List.nodup_cons] at hnd
        cases i with
        | mk iv hilt =>
          cases j with
          | mk jv hjlt =>
            cases iv with
            | zero =>
              cases jv with
              | zero => rfl
              | succ j' =>
                exfalso; apply hnd.1
                simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at hij
                rw [hij]; exact List.getElem_mem _
            | succ i' =>
              cases jv with
              | zero =>
                exfalso; apply hnd.1
                simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at hij
                rw [← hij]; exact List.getElem_mem _
              | succ j' =>
                simp only [List.get_eq_getElem, List.getElem_cons_succ] at hij
                have heq' := ih hnd.2 ⟨i', by simp at hilt; omega⟩ ⟨j', by simp at hjlt; omega⟩ hij
                exact Fin.ext (by have := congrArg Fin.val heq'; dsimp at this ⊢; omega)
    exact hnodup_get free hfree_nd
  let embed (z : Fin n' → Bool) : Fin n → Bool :=
    fun i =>
      match (List.finRange n').find? (fun k => idxOf k == i) with
      | none => false
      | some k => z k
  have hembed_free : ∀ z (k : Fin n'), embed z (idxOf k) = z k := by
    intro z k
    unfold embed
    cases hf : (List.finRange n').find? (fun k' => idxOf k' == idxOf k) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf k (List.mem_finRange k)
      simp at hnone
    | some k' =>
      have hpred := List.find?_some (p := fun k' => idxOf k' == idxOf k) hf
      have hk' : idxOf k' = idxOf k := eq_of_beq hpred
      have := hidx_inj k' k hk'
      subst this; rfl
  have hembed_fixed : ∀ z (i : Fin n), i ∈ S_bud → embed z i = false := by
    intro z i hi
    unfold embed
    cases hf : (List.finRange n').find? (fun k' => idxOf k' == i) with
    | none => rfl
    | some k' =>
      exfalso
      have hpred := List.find?_some (p := fun k' => idxOf k' == i) hf
      have hk' : idxOf k' = i := eq_of_beq hpred
      have hmem : idxOf k' ∈ free := List.get_mem free k'
      have hnot := (List.mem_filter.mp hmem).2
      rw [hk', List.contains_iff_mem.mpr hi] at hnot
      cases hnot
  have hembed_zero : embed (zeroVec n') = zeroVec n := by
    funext i; unfold embed zeroVec
    cases (List.finRange n').find? (fun k => idxOf k == i) <;> rfl
  -- Parity is preserved by `embed`!
  have hembed_par : ∀ z : Fin n' → Bool, parityBool (embed z) = parityBool z := by
    intro z
    unfold parityBool
    -- Split `finRange n` into `free` and `notFree`
    have hsplit_xor : ∀ (l : List (Fin n)) (p : Fin n → Bool) (f : Fin n → Bool),
        listXor l f = (listXor (l.filter p) f ^^ listXor (l.filter (fun i => !(p i))) f) := by
      intro l p f; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [listXor_cons, List.filter_cons]
        cases p a <;> simp [listXor_cons, ih]
        · cases f a <;> cases listXor (tl.filter p) f <;> cases listXor (tl.filter (fun i => !(p i))) f <;> rfl
    rw [hsplit_xor (List.finRange n) (fun i => !(S_bud.contains i)) (embed z)]
    have hfixed_zero : listXor ((List.finRange n).filter (fun i => !(!(S_bud.contains i)))) (embed z) = false := by
      have hgen : ∀ l : List (Fin n), (∀ i ∈ l, embed z i = false) → listXor l (embed z) = false := by
        intro l h; induction l with
        | nil => rfl
        | cons a tl ih => rw [listXor_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]; rfl
      apply hgen
      intro i hi
      have hsb := (List.mem_filter.mp hi).2
      simp only [Bool.not_not] at hsb
      exact hembed_fixed z i (List.contains_iff_mem.mp hsb)
    rw [hfixed_zero, bool_xor_false]
    change listXor free (embed z) = listXor (List.finRange n') z
    have hfree_map : free = (List.finRange n').map idxOf := by
      apply List.ext_getElem
      · simp [n']
      · intro m hm1 hm2
        simp [idxOf]
    rw [hfree_map, listXor_map]
    have hfn : (fun k => embed z (idxOf k)) = z := funext (hembed_free z)
    rw [hfn]
  -- On the embedded cube, `toBudget (embed z) = s0 := toBudget (zeroVec n)` is CONSTANT!
  let s0 := toBudget (zeroVec n)
  have hbud_const : ∀ z : Fin n' → Bool, toBudget (embed z) = s0 := by
    intro z
    apply hbud_dep (embed z) (zeroVec n)
    intro i hi
    rw [hembed_fixed z i hi]; rfl
  -- Since `zeroVec n` has parity `false`, `toTable (zeroVec n)` is a NO instance, so `s0 + 1 ≤ U`!
  have hs0_lt_U : s0 + 1 ≤ U := by
    rcases hbase with ⟨g, hgU, c, hc⟩
    exact Classical.byContradiction (fun hnot => by
      have hsat : parityBool (zeroVec n) = true :=
        (hsound (zeroVec n)).mpr ⟨g, by omega, c, hc⟩
      rw [parityBool_zeroVec] at hsat; cases hsat)
  -- Restricted reduction `R' z := toTable (embed z)` is STILL `d`-local!
  let R' : (Fin n' → Bool) → (Fin q → Bool) → Bool := fun z => toTable (embed z)
  have hloc' : IsDLocalTable d R' := by
    intro y
    rcases hloc y with ⟨S, hSlen, hSdep⟩
    let S' : List (Fin n') := S.filterMap (fun i => (List.finRange n').find? (fun k => idxOf k == i))
    have hS'_len : S'.length ≤ d := by
      have hfm : ∀ (l : List (Fin n)) (f : Fin n → Option (Fin n')), (l.filterMap f).length ≤ l.length := by
        intro l f; induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.filterMap_cons, List.length_cons]
          cases f a <;> simp <;> omega
      exact Nat.le_trans (hfm S _) hSlen
    refine ⟨S', hS'_len, fun z1 z2 hagree => ?_⟩
    apply hSdep (embed z1) (embed z2)
    intro i hi
    unfold embed
    cases hf : (List.finRange n').find? (fun k => idxOf k == i) with
    | none => rfl
    | some k =>
      have hkS' : k ∈ S' := List.mem_filterMap.mpr ⟨i, hi, hf⟩
      exact hagree k hkS'
  have hsep' : ∀ z1 z2 : Fin n' → Bool, parityBool z1 = true → parityBool z2 = false → R' z1 ≠ R' z2 := by
    intro z1 z2 h1 h2 heq
    have hs1 : Circuit.SizeLe (R' z1) s0 := by
      rw [← hbud_const z1]; exact (hsound (embed z1)).mp (by rw [hembed_par]; exact h1)
    rw [heq, ← hbud_const z2] at hs1
    have h2t := (hsound (embed z2)).mpr hs1
    rw [hembed_par, h2] at h2t; cases h2t
  -- Apply `d_local_parity_image_lb` on the `n'` free variables!
  have hlb := d_local_parity_image_lb hn'_pos hd R' hloc' hsep'
  -- Every `f ∈ Y'` has `Circuit.SizeLe f s0`, so `Y'.length ≤ circuitCountBound q s0 ≤ circuitCountBound q (U - 1)`!
  let Y' := dedupList (((allAssignments n').filter parityBool).map R')
  have hY'_ub : Y'.length ≤ circuitCountBound q (U - 1) := by
    have h1 := card_sizeLe_funcs_le (s := s0) Y' (nodup_dedupList _) (fun f hf => by
      rcases List.mem_map.mp ((mem_dedupList _ f).mp hf) with ⟨z, hz, rfl⟩
      have hzp : parityBool z = true := (List.mem_filter.mp hz).2
      rw [← hbud_const z]
      exact (hsound (embed z)).mp (by rw [hembed_par]; exact hzp))
    exact Nat.le_trans h1 (circuitCountBound_mono_s (by omega))
  have hpow_mono : 2 ^ (n - L - d) ≤ 2 ^ (n' - d) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.le_trans hpow_mono (Nat.le_trans hlb (Nat.pow_le_pow_left hY'_ub d))

/-! ### Part 6: 1-Local Tseitin Reduction (`parityTo3SAT`) & 3-SAT Barrier -/

/-- Explicit 1-local Tseitin reduction from `PARITY_n` to `3-CNF` on `n + 1` variables and
    `2 * n + 2` clauses: `z_0 = 0`, `z_n = 1`, and `z_{i+1} = z_i ⊕ x_i` for each `i < n`. -/
def parityClauseA {n : Nat} (x : Fin n → Bool) (i : Fin n) : DClause (n + 1) 3 :=
  fun j => if j.val = 0 then (⟨i.val, by omega⟩, x i) else (⟨i.val + 1, by omega⟩, true)

def parityClauseB {n : Nat} (x : Fin n → Bool) (i : Fin n) : DClause (n + 1) 3 :=
  fun j => if j.val = 0 then (⟨i.val, by omega⟩, !(x i)) else (⟨i.val + 1, by omega⟩, false)

def parityTo3SAT {n : Nat} (x : Fin n → Bool) : DCNF (n + 1) 3 :=
  let clStart : DClause (n + 1) 3 := fun _ => (⟨0, by omega⟩, false)
  let clEnd   : DClause (n + 1) 3 := fun _ => (⟨n, by omega⟩, true)
  clStart :: clEnd :: (List.finRange n).flatMap (fun i => [parityClauseA x i, parityClauseB x i])

theorem parityTo3SAT_length {n : Nat} (x : Fin n → Bool) :
    (parityTo3SAT x).length = 2 * n + 2 := by
  unfold parityTo3SAT
  simp only [List.length_cons]
  rw [length_flatMap_const (List.finRange n) _ 2 (fun _ _ => rfl), List.length_finRange]
  omega

/-- Helper: `parityTo3SAT x` is satisfied by `α` iff `α 0 = false`, `α n = true`, and
    `α (i+1) = α i ^^ x i` for all `i : Fin n`. -/
theorem parityTo3SAT_iff_parity {n : Nat} (x : Fin n → Bool) :
    IsSatDCNF (parityTo3SAT x) ↔ parityBool x = true := by
  -- Helper: prefix XOR of first `k` bits of `x`
  let prefXor (k : Nat) : Bool :=
    ((List.finRange n).filter (fun i => i.val < k)).foldl (fun acc i => acc ^^ x i) false
  have hpref0 : prefXor 0 = false := by
    have hnil : (List.finRange n).filter (fun i => i.val < 0) = [] := by
      have hgen : ∀ l : List (Fin n), (l.filter (fun i => i.val < 0)) = [] := by
        intro l; induction l with | nil => rfl | cons a tl ih => simp
      exact hgen _
    dsimp only [prefXor]; rw [hnil]; rfl
  have hpref_n : prefXor n = parityBool x := by
    have hall : (List.finRange n).filter (fun i => i.val < n) = List.finRange n :=
      List.filter_eq_self.mpr (fun i _ => by simp [i.isLt])
    dsimp only [prefXor]; rw [hall]; rfl
  have hpref_step : ∀ (i : Fin n), prefXor (i.val + 1) = (prefXor i.val ^^ x i) := by
    intro i
    change listXor ((List.finRange n).filter (fun j => j.val < i.val + 1)) x =
           (listXor ((List.finRange n).filter (fun j => j.val < i.val)) x ^^ x i)
    let L1 := (List.finRange n).filter (fun j => j.val < i.val + 1)
    let L2 := i :: (List.finRange n).filter (fun j => j.val < i.val)
    have hL1_nd : L1.Nodup := nodup_filter_gen _ _ (List.nodup_finRange n)
    have hL2_nd : L2.Nodup := List.nodup_cons.mpr ⟨fun h => by
      have := (List.mem_filter.mp h).2; simp at this, nodup_filter_gen _ _ (List.nodup_finRange n)⟩
    have heq : ∀ j : Fin n, j ∈ L1 ↔ j ∈ L2 := by
      intro j
      simp only [L1, L2, List.mem_filter, List.mem_finRange, true_and, List.mem_cons, decide_eq_true_eq]
      constructor
      · intro hlt
        by_cases hji : j = i
        · exact Or.inl hji
        · right; have : j.val ≠ i.val := fun h => hji (Fin.ext h); omega
      · rintro (rfl | hlt)
        · omega
        · omega
    rw [listXor_eq_of_nodup_equiv x L1 L2 hL1_nd hL2_nd heq, listXor_cons, bool_xor_comm]
  -- Evaluate the two clauses `parityClauseA x i, parityClauseB x i`
  have heval_pair : ∀ (α : Fin (n + 1) → Bool) (i : Fin n),
      (evalDClause (parityClauseA x i) α = true ∧
       evalDClause (parityClauseB x i) α = true) ↔
      α ⟨i.val + 1, by omega⟩ = (α ⟨i.val, by omega⟩ ^^ x i) := by
    intro α i
    unfold evalDClause parityClauseA parityClauseB
    have hfr : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide
    rw [hfr]
    simp only [List.any_cons, List.any_nil, Bool.or_false, ↓reduceIte,
      show ¬ (1 = 0) by decide, show ¬ (2 = 0) by decide]
    generalize α ⟨i.val, by omega⟩ = a0
    generalize α ⟨i.val + 1, by omega⟩ = a1
    generalize x i = xi
    cases a0 <;> cases a1 <;> cases xi <;> decide
  constructor
  · rintro ⟨α, hsat⟩
    unfold parityTo3SAT evalDCNF at hsat
    rw [List.all_eq_true] at hsat
    have h0 : α ⟨0, by omega⟩ = false := by
      have hc := hsat _ List.mem_cons_self
      unfold evalDClause at hc
      have hfr : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide
      rw [hfr] at hc; simp at hc; exact hc
    have hn : α ⟨n, by omega⟩ = true := by
      have hc := hsat _ (List.mem_cons_of_mem _ List.mem_cons_self)
      unfold evalDClause at hc
      have hfr : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide
      rw [hfr] at hc; simp at hc; exact hc
    have hstep : ∀ i : Fin n, α ⟨i.val + 1, by omega⟩ = (α ⟨i.val, by omega⟩ ^^ x i) := by
      intro i
      apply (heval_pair α i).mp
      constructor
      · apply hsat
        apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩
      · apply hsat
        apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_of_mem _ List.mem_cons_self⟩
    have hind : ∀ k (hk : k ≤ n), α ⟨k, by omega⟩ = prefXor k := by
      intro k
      induction k with
      | zero => intro _; rw [h0, hpref0]
      | succ k ih =>
        intro hk
        rw [hstep ⟨k, by omega⟩, ih (by omega), hpref_step ⟨k, by omega⟩]
    have hfin := hind n (Nat.le_refl n)
    rw [hn, hpref_n] at hfin
    exact hfin.symm
  · intro hpar
    let α : Fin (n + 1) → Bool := fun k => prefXor k.val
    refine ⟨α, ?_⟩
    unfold parityTo3SAT evalDCNF
    rw [List.all_eq_true]
    intro cl hcl
    rcases List.mem_cons.mp hcl with rfl | hrest1
    · unfold evalDClause
      have hfr : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide
      rw [hfr]; simp [α, hpref0]
    · rcases List.mem_cons.mp hrest1 with rfl | hrest2
      · unfold evalDClause
        have hfr : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide
        rw [hfr]; simp [α, hpref_n, hpar]
      · rcases List.mem_flatMap.mp hrest2 with ⟨i, _, hmem⟩
        have hboth := (heval_pair α i).mpr (by dsimp [α]; exact hpref_step i)
        rcases List.mem_cons.mp hmem with rfl | hmem2
        · exact hboth.1
        · simp only [List.mem_singleton] at hmem2; rw [hmem2]; exact hboth.2

/-- A map on `m`-clause 3-CNFs is `d`-clause-local if every output truth-table bit `y` depends
    on at most `d` clause positions of the input formula. -/
def IsDClauseLocal3SAT {v m q : Nat} (d : Nat) (R : DCNF v 3 → (Fin q → Bool) → Bool) : Prop :=
  ∀ y : Fin q → Bool, ∃ S : List (Fin m), S.length ≤ d ∧
    ∀ φ1 φ2 : DCNF v 3, (h1 : φ1.length = m) → (h2 : φ2.length = m) →
      (∀ k ∈ S, φ1[k.val]'(by omega) = φ2[k.val]'(by omega)) → R φ1 y = R φ2 y

/-- **Unconditional Local-Reduction Barrier for 3-SAT → Exact Total `B₂`-MCSP
    (`local_reduction_3sat_to_mcsp_barrier`):**
    Any exact many-one reduction `φ ↦ (toTable φ, toBudget φ)` from `3-SAT` on `n + 1` variables
    and `m = 2 * n + 2` clauses to Exact Total `B₂`-MCSP whose truth-table bits are `d`-clause-local
    and whose budget depends on at most `L` clause positions satisfies
    `2 ^ (n - L - d) ≤ (circuitCountBound q (U - 1)) ^ d`
    whenever `toTable (parityTo3SAT (zeroVec n))` has `B₂`-circuit size `≤ U`. -/
theorem local_reduction_3sat_to_mcsp_barrier {n q d L U : Nat} (hd : 1 ≤ d)
    (hfree : L + 1 ≤ n)
    (toTable : DCNF (n + 1) 3 → (Fin q → Bool) → Bool)
    (toBudget : DCNF (n + 1) 3 → Nat)
    (hloc : IsDClauseLocal3SAT (m := 2 * n + 2) d toTable)
    (S_bud : List (Fin (2 * n + 2))) (hS_len : S_bud.length ≤ L)
    (hbud_dep : ∀ φ1 φ2 : DCNF (n + 1) 3, (h1 : φ1.length = 2 * n + 2) → (h2 : φ2.length = 2 * n + 2) →
      (∀ k ∈ S_bud, φ1[k.val]'(by omega) = φ2[k.val]'(by omega)) → toBudget φ1 = toBudget φ2)
    (hsound : ∀ φ : DCNF (n + 1) 3, φ.length = 2 * n + 2 →
      (IsSatDCNF φ ↔ Circuit.SizeLe (toTable φ) (toBudget φ)))
    (hbase : Circuit.SizeLe (toTable (parityTo3SAT (zeroVec n))) U) :
    2 ^ (n - L - d) ≤ (circuitCountBound q (U - 1)) ^ d := by
  -- Map each clause position `k : Fin (2 * n + 2)` to the (at most one) bit of `x` it depends on!
  let clauseVar (k : Fin (2 * n + 2)) : Option (Fin n) :=
    if h : k.val < 2 then none else some ⟨(k.val - 2) / 2, by have := k.isLt; omega⟩
  have hclause_dep : ∀ (x1 x2 : Fin n → Bool) (k : Fin (2 * n + 2)),
      (∀ i : Fin n, clauseVar k = some i → x1 i = x2 i) →
      (parityTo3SAT x1)[k.val]'(by rw [parityTo3SAT_length]; exact k.isLt) =
      (parityTo3SAT x2)[k.val]'(by rw [parityTo3SAT_length]; exact k.isLt) := by
    intro x1 x2 k hagree
    have hflat_get : ∀ (x : Fin n → Bool) (m0 : Nat) (hm0 : m0 < 2 * n),
        ((List.finRange n).flatMap (fun i : Fin n => [parityClauseA x i, parityClauseB x i]))[m0]'(by
            rw [length_flatMap_const (List.finRange n) _ 2 (fun _ _ => rfl), List.length_finRange]; omega) =
        let i : Fin n := ⟨m0 / 2, by omega⟩
        if m0 % 2 = 0 then parityClauseA x i else parityClauseB x i := by
      intro x
      have hgen : ∀ (l : List (Fin n)) (m0 : Nat) (hm0 : m0 < 2 * l.length),
          (l.flatMap (fun i : Fin n => [parityClauseA x i, parityClauseB x i]))[m0]'(by
              rw [length_flatMap_const l _ 2 (fun _ _ => rfl)]; omega) =
          let i : Fin n := l[m0 / 2]'(by omega)
          if m0 % 2 = 0 then parityClauseA x i else parityClauseB x i := by
        intro l
        induction l with
        | nil => intro m0 hm0; simp at hm0
        | cons a tl ih =>
          intro m0 hm0
          simp only [List.flatMap_cons, List.cons_append, List.nil_append]
          cases m0 with
          | zero => simp
          | succ m1 =>
            cases m1 with
            | zero => simp
            | succ m2 =>
              simp only [List.getElem_cons_succ]
              have hm2 : m2 < 2 * tl.length := by simp at hm0; omega
              rw [ih m2 hm2]
              have hdiv : (m2 + 2) / 2 = m2 / 2 + 1 := by omega
              have hmod : (m2 + 2) % 2 = m2 % 2 := by omega
              simp [hdiv, hmod]
      intro m0 hm0
      have := hgen (List.finRange n) m0 (by rw [List.length_finRange]; exact hm0)
      simpa [List.getElem_finRange] using this
    rcases k with ⟨kv, hkv⟩
    unfold parityTo3SAT
    cases kv with
    | zero => simp
    | succ k1 =>
      cases k1 with
      | zero => simp
      | succ k2 =>
        simp only [List.getElem_cons_succ]
        have hk2 : k2 < 2 * n := by omega
        rw [hflat_get x1 k2 hk2, hflat_get x2 k2 hk2]
        have hcv : clauseVar ⟨k2 + 2, hkv⟩ = some ⟨k2 / 2, by omega⟩ := by
          unfold clauseVar
          have hnot : ¬ (k2 + 2 < 2) := by omega
          simp only [hnot, ↓reduceDIte]
          simp
        have hxi := hagree ⟨k2 / 2, by omega⟩ hcv
        dsimp only
        unfold parityClauseA parityClauseB
        rw [hxi]
  -- Lift `hloc` and `hbud_dep` via `clauseVar`:
  have hfm_len : ∀ (S : List (Fin (2 * n + 2))), (S.filterMap clauseVar).length ≤ S.length := by
    intro S; induction S with
    | nil => simp
    | cons a tl ih => simp only [List.filterMap_cons, List.length_cons]; cases clauseVar a <;> simp <;> omega
  apply local_reduction_parity_to_mcsp_barrier hd hfree
    (fun x => toTable (parityTo3SAT x))
    (fun x => toBudget (parityTo3SAT x))
    (fun y => by
      rcases hloc y with ⟨S, hSlen, hSdep⟩
      refine ⟨S.filterMap clauseVar, Nat.le_trans (hfm_len S) hSlen, fun x1 x2 hagree => ?_⟩
      apply hSdep (parityTo3SAT x1) (parityTo3SAT x2) (parityTo3SAT_length x1) (parityTo3SAT_length x2)
      intro k hk
      apply hclause_dep x1 x2 k
      intro i hi
      exact hagree i (List.mem_filterMap.mpr ⟨k, hk, hi⟩))
    (S_bud.filterMap clauseVar)
    (Nat.le_trans (hfm_len S_bud) hS_len)
    (fun x1 x2 hagree => by
      apply hbud_dep (parityTo3SAT x1) (parityTo3SAT x2) (parityTo3SAT_length x1) (parityTo3SAT_length x2)
      intro k hk
      apply hclause_dep x1 x2 k
      intro i hi
      exact hagree i (List.mem_filterMap.mpr ⟨k, hk, hi⟩))
    (fun x => (parityTo3SAT_iff_parity x).symm.trans (hsound (parityTo3SAT x) (parityTo3SAT_length x)))
    hbase

/-- **Explicit Closed-Form Impossibility of Local 3-SAT → Exact Total `B₂`-MCSP Reductions
    (`local_reduction_3sat_impossible`):**
    No `d`-clause-local exact reduction from `(n + 1)`-variable, `(2n + 2)`-clause 3-SAT to
    `q`-input Exact Total `B₂`-MCSP with `L`-clause-local budget and baseline UNSAT complexity `≤ U`
    (`q + U ≤ 2^q`) can exist whenever `L + d + d * (2 * q + 4) * U < n`.

    **Scope:** the baseline bound `hbase` (the image of the fixed UNSAT formula
    `parityTo3SAT 0ⁿ` has circuit size `≤ U`) is a hypothesis, so the theorem excludes exactly
    the local reductions in the regime `L + d + d * (2 * q + 4) * U < n`. Reading this as "no
    uniform `NC⁰` reduction (`d = O(1)`, `L, q = O(log n)`) and no `O(n^(1/2 - ε))`-time local
    reduction exists" additionally uses the Murray–Williams observation that such reductions
    force `U = poly(log n)` resp. `U = Õ(n^(1/2 - ε))`; that observation is not formalized. -/
theorem local_reduction_3sat_impossible {n q d L U : Nat} (hd : 1 ≤ d)
    (hsmall : q + U ≤ 2 ^ q)
    (hgap : L + d + d * (2 * q + 4) * U < n)
    (toTable : DCNF (n + 1) 3 → (Fin q → Bool) → Bool)
    (toBudget : DCNF (n + 1) 3 → Nat)
    (hloc : IsDClauseLocal3SAT (m := 2 * n + 2) d toTable)
    (S_bud : List (Fin (2 * n + 2))) (hS_len : S_bud.length ≤ L)
    (hbud_dep : ∀ φ1 φ2 : DCNF (n + 1) 3, (h1 : φ1.length = 2 * n + 2) → (h2 : φ2.length = 2 * n + 2) →
      (∀ k ∈ S_bud, φ1[k.val]'(by omega) = φ2[k.val]'(by omega)) → toBudget φ1 = toBudget φ2)
    (hsound : ∀ φ : DCNF (n + 1) 3, φ.length = 2 * n + 2 →
      (IsSatDCNF φ ↔ Circuit.SizeLe (toTable φ) (toBudget φ)))
    (hbase : Circuit.SizeLe (toTable (parityTo3SAT (zeroVec n))) U) : False := by
  have hU_pos : 1 ≤ U := by
    -- If U = 0, then `toTable (parityTo3SAT (zeroVec n))` has size 0 ≤ toBudget, contradicting UNSAT!
    exact Classical.byContradiction (fun h0 => by
      have hU0 : U = 0 := by omega
      subst hU0
      rcases hbase with ⟨g, hg0, c, hc⟩
      have hsat : IsSatDCNF (parityTo3SAT (zeroVec n)) :=
        (hsound _ (parityTo3SAT_length _)).mpr ⟨g, by omega, c, hc⟩
      have hpar := (parityTo3SAT_iff_parity (zeroVec n)).mp hsat
      rw [parityBool_zeroVec] at hpar; cases hpar)
  have hbar := local_reduction_3sat_to_mcsp_barrier hd (by omega) toTable toBudget
    hloc S_bud hS_len hbud_dep hsound hbase
  have hcb : circuitCountBound q (U - 1) ≤ 2 ^ ((2 * q + 4) * U) := by
    have h1 := circuitCountBound_le_pow2 q (U - 1) (by omega)
    have hexp : (2 * q + 4) * (U - 1) + 2 * q + 1 ≤ (2 * q + 4) * U := by
      have hU_eq : U = (U - 1) + 1 := by omega
      conv => rhs; rw [hU_eq, Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hexp)
  have hpow : (circuitCountBound q (U - 1)) ^ d ≤ 2 ^ (d * (2 * q + 4) * U) := by
    calc (circuitCountBound q (U - 1)) ^ d
        ≤ (2 ^ ((2 * q + 4) * U)) ^ d := Nat.pow_le_pow_left hcb d
      _ = 2 ^ ((2 * q + 4) * U * d) := (Nat.pow_mul 2 _ d).symm
      _ = 2 ^ (d * (2 * q + 4) * U) := by
            congr 1
            rw [Nat.mul_comm ((2 * q + 4) * U) d, ← Nat.mul_assoc]
  have hlt : 2 ^ (d * (2 * q + 4) * U) < 2 ^ (n - L - d) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end McspLean
