import Std

/-!
# Oppositely ordered cost intervals and one-candidate pruning

An interval contains integers strictly above its lower endpoint and at or below
its upper endpoint. A list of candidates uses one decreasing list of intervals
and one increasing list. At most `δ + 1` candidates can have witnesses whose
integer distance is at most `δ`. The bound applies separately to each pair of
budget classes. The final lemmas track satisfiability through one deletion at a
time, even when the initial list has several satisfiable candidates.
-/

namespace McspLean.IntervalPruning

structure CostInterval where
  lower : Int
  upper : Int

def CostInterval.Contains (interval : CostInterval) (cost : Int) : Prop :=
  interval.lower < cost ∧ cost ≤ interval.upper

def CostInterval.Before (earlier later : CostInterval) : Prop :=
  earlier.upper ≤ later.lower

theorem CostInterval.lt_of_before {earlier later : CostInterval} {x y : Int}
    (ordered : earlier.Before later) (hx : earlier.Contains x) (hy : later.Contains y) :
    x < y :=
  Int.lt_of_le_of_lt (Int.le_trans hx.2 ordered) hy.1

/-- Running maximum over the admitted budgets strictly below the argument. -/
def priorMax (base : Int) (admitted : Nat → Bool) (score : Nat → Int) : Nat → Int
  | 0 => base
  | k + 1 => if admitted k then max (priorMax base admitted score k) (score k)
    else priorMax base admitted score k

def budgetInterval (base : Int) (admitted : Nat → Bool) (score : Nat → Int)
    (k : Nat) : CostInterval :=
  let previous := priorMax base admitted score k
  ⟨previous, max previous (score k)⟩

private theorem priorMax_step (base : Int) (admitted : Nat → Bool) (score : Nat → Int)
    (k : Nat) : priorMax base admitted score k ≤ priorMax base admitted score (k + 1) := by
  cases h : admitted k <;> simp [priorMax, h] <;> omega

private theorem priorMax_mono (base : Int) (admitted : Nat → Bool) (score : Nat → Int)
    {i j : Nat} (h : i ≤ j) :
    priorMax base admitted score i ≤ priorMax base admitted score j := by
  induction h with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans ih (priorMax_step ..)

private theorem priorMax_lt {base cost : Int} {admitted : Nat → Bool} {score : Nat → Int}
    {k : Nat} (hbase : base < cost)
    (hsmall : ∀ j, j < k → admitted j = true → score j < cost) :
    priorMax base admitted score k < cost := by
  induction k with
  | zero => exact hbase
  | succ k ih =>
    have hprev := ih (fun j hj => hsmall j (by omega))
    cases h : admitted k with
    | false => simpa [priorMax, h] using hprev
    | true =>
      have hnow := hsmall k (by omega) h
      simp only [priorMax, h, ite_true]
      omega

/-- At the true optimum, the within-class running interval contains the common cost. -/
theorem true_cost_mem {base cost : Int} {admitted : Nat → Bool} {score : Nat → Int}
    {optimum : Nat} (hbase : base < cost) (hclass : admitted optimum = true)
    (correct : ∀ k, admitted k = true → (optimum ≤ k ↔ cost ≤ score k)) :
    (budgetInterval base admitted score optimum).Contains cost := by
  constructor
  · apply priorMax_lt hbase
    intro j hj hadmit
    have hno := (correct j hadmit).2
    omega
  · have hy := (correct optimum hclass).1 (Nat.le_refl _)
    change cost ≤ max _ _
    omega

/-- Distinct budgets in a class have ordered intervals, including possible empty ones. -/
theorem budgetInterval_before {base : Int} {admitted : Nat → Bool} {score : Nat → Int}
    {i j : Nat} (hij : i < j) (hi : admitted i = true) :
    (budgetInterval base admitted score i).Before (budgetInterval base admitted score j) := by
  have h := priorMax_mono base admitted score (i := i + 1) (j := j) (by omega)
  simpa [budgetInterval, CostInterval.Before, priorMax, hi] using h

/-- The signed difference of the two witness costs lies between `-δ` and `δ`. -/
def Compatible (δ : Nat) (plus minus : CostInterval) : Prop :=
  ∃ x y : Int, plus.Contains x ∧ minus.Contains y ∧ -(δ : Int) ≤ x - y ∧ x - y ≤ (δ : Int)

/-- Closed integer endpoints give an executable test, even if one interval is empty. -/
def compatibleTest (δ : Nat) (plus minus : CostInterval) : Bool :=
  decide (plus.lower < plus.upper ∧ minus.lower < minus.upper ∧
    plus.lower + 1 ≤ minus.upper + (δ : Int) ∧ minus.lower + 1 ≤ plus.upper + (δ : Int))

theorem compatibleTest_spec (δ : Nat) (plus minus : CostInterval) :
    compatibleTest δ plus minus = true ↔ Compatible δ plus minus := by
  simp only [compatibleTest, decide_eq_true_eq, Compatible, CostInterval.Contains]
  constructor
  · rintro ⟨hp, hm, hpm, hmp⟩
    by_cases disjointLeft : plus.upper ≤ minus.lower
    · exact ⟨plus.upper, minus.lower + 1, ⟨hp, by omega⟩, ⟨by omega, by omega⟩,
        by omega, by omega⟩
    by_cases disjointRight : minus.upper ≤ plus.lower
    · exact ⟨plus.lower + 1, minus.upper, ⟨by omega, by omega⟩, ⟨hm, by omega⟩,
        by omega, by omega⟩
    · let x := max plus.lower minus.lower + 1
      exact ⟨x, x, ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩,
        ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩, by omega, by omega⟩
  · rintro ⟨x, y, ⟨hxl, hxu⟩, ⟨hyl, hyu⟩, hlo, hhi⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

def Opposed (plus minus : α → CostInterval) (i j : α) : Prop :=
  (plus j).Before (plus i) ∧ (minus i).Before (minus j)

private theorem difference_range_bound {plus minus : α → CostInterval}
    (rows : List α) (lo hi : Int) (span : lo ≤ hi + 2)
    (ordered : rows.Pairwise (Opposed plus minus))
    (witness : ∀ i ∈ rows, ∃ x y : Int,
      (plus i).Contains x ∧ (minus i).Contains y ∧ lo ≤ x - y ∧ x - y ≤ hi) :
    2 * (rows.length : Int) ≤ hi - lo + 2 := by
  induction rows generalizing hi with
  | nil => simp only [List.length_nil, Int.natCast_zero, Int.mul_zero]; omega
  | cons a tail ih =>
    obtain ⟨x, y, hp, hm, hlow, hhigh⟩ := witness a (List.mem_cons_self ..)
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp ordered
    have step := ih (x - y - 2) (by omega) htail (by
      intro i hi
      obtain ⟨u, v, hu, hv, hmin, _⟩ := witness i (List.mem_cons_of_mem a hi)
      obtain ⟨hp', hm'⟩ := hfirst i hi
      have hleft := CostInterval.lt_of_before hp' hu hp
      have hright := CostInterval.lt_of_before hm' hm hv
      exact ⟨u, v, hu, hv, hmin, by omega⟩)
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

/-- At most `δ + 1` compatible rows survive on one pair of oppositely ordered grids. -/
theorem compatible_count {plus minus : α → CostInterval} (δ : Nat) (rows : List α)
    (ordered : rows.Pairwise (Opposed plus minus))
    (valid : ∀ i ∈ rows, Compatible δ (plus i) (minus i)) :
    rows.length ≤ δ + 1 := by
  have bound := difference_range_bound rows (-(δ : Int)) (δ : Int) (by omega) ordered valid
  omega

/-- The concrete compatibility filter keeps at most `δ + 1` input candidates. -/
theorem compatible_filter_length {plus minus : α → CostInterval} (δ : Nat) (rows : List α)
    (ordered : rows.Pairwise (Opposed plus minus)) :
    (rows.filter (fun i => compatibleTest δ (plus i) (minus i))).length ≤ δ + 1 := by
  apply compatible_count δ _ (ordered.filter _)
  intro i hi
  exact (compatibleTest_spec ..).1 (List.mem_filter.mp hi).2

private theorem filter_length_split (rows : List α) (test : α → Bool) :
    (rows.filter test).length + (rows.filter (fun x => !(test x))).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons a tail ih => cases h : test a <;> simp [List.filter, h] at * <;> omega

private theorem class_count [DecidableEq β] (classes : List β) (rows : List α)
    (key : α → β) (cap : Nat) (covered : ∀ x ∈ rows, key x ∈ classes)
    (bounded : ∀ c ∈ classes, (rows.filter (fun x => decide (key x = c))).length ≤ cap) :
    rows.length ≤ classes.length * cap := by
  induction classes generalizing rows with
  | nil =>
    cases rows with
    | nil => simp
    | cons x xs => simpa using covered x (List.mem_cons_self ..)
  | cons c cs ih =>
    let eqc := fun x => decide (key x = c)
    let rest := rows.filter (fun x => !(eqc x))
    have sub : rest.Sublist rows := List.filter_sublist
    have restBound : rest.length ≤ cs.length * cap := by
      apply ih rest
      · intro x hx
        have h := List.mem_filter.mp hx
        have ne : key x ≠ c := by simpa [eqc] using h.2
        exact (List.mem_cons.mp (covered x h.1)).resolve_left ne
      · intro d hd
        exact Nat.le_trans (sub.filter (fun x => decide (key x = d))).length_le
          (bounded d (List.mem_cons_of_mem _ hd))
    have first := bounded c (List.mem_cons_self ..)
    change (rows.filter eqc).length ≤ cap at first
    have split := filter_length_split rows eqc
    change (rows.filter eqc).length + rest.length = rows.length at split
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The independent plus and minus classes multiply the bound. Class lists may contain
repetitions. Orders across two different class pairs are unrestricted. -/
theorem compatible_count_classes [DecidableEq β] [DecidableEq γ]
    {plus minus : α → CostInterval} (δ : Nat) (rows : List α)
    (pc : α → β) (mc : α → γ) (plusClasses : List β) (minusClasses : List γ)
    (coverP : ∀ i ∈ rows, pc i ∈ plusClasses) (coverM : ∀ i ∈ rows, mc i ∈ minusClasses)
    (ordered : rows.Pairwise (fun i j => pc i = pc j → mc i = mc j → Opposed plus minus i j))
    (valid : ∀ i ∈ rows, Compatible δ (plus i) (minus i)) :
    rows.length ≤ plusClasses.length * minusClasses.length * (δ + 1) := by
  rw [Nat.mul_assoc]
  apply class_count plusClasses rows pc _ coverP
  intro p _
  let first := rows.filter (fun i => decide (pc i = p))
  have pMem {i} (hi : i ∈ first) : i ∈ rows ∧ pc i = p := by simpa [first] using hi
  apply class_count minusClasses first mc _ (fun i hi => coverM i (pMem hi).1)
  intro m _
  let second := first.filter (fun i => decide (mc i = m))
  have same {i} (hi : i ∈ second) : i ∈ rows ∧ pc i = p ∧ mc i = m := by
    have hm : i ∈ first ∧ mc i = m := by simpa [second] using hi
    exact ⟨(pMem hm.1).1, (pMem hm.1).2, hm.2⟩
  apply compatible_count δ second _ (fun i hi => valid i (same hi).1)
  have restricted := (ordered.filter (fun i => decide (pc i = p))).filter (fun i => decide (mc i = m))
  apply restricted.imp_of_mem
  intro i j hi hj h
  exact h ((same hi).2.1.trans (same hj).2.1.symm) ((same hi).2.2.trans (same hj).2.2.symm)

/-- A batch larger than the class-product bound has at least one row that fails the test. -/
theorem exists_excluded_of_long_classes [DecidableEq β] [DecidableEq γ]
    {plus minus : α → CostInterval} (δ : Nat) (rows : List α)
    (pc : α → β) (mc : α → γ) (plusClasses : List β) (minusClasses : List γ)
    (coverP : ∀ i ∈ rows, pc i ∈ plusClasses) (coverM : ∀ i ∈ rows, mc i ∈ minusClasses)
    (ordered : rows.Pairwise (fun i j => pc i = pc j → mc i = mc j → Opposed plus minus i j))
    (long : plusClasses.length * minusClasses.length * (δ + 1) < rows.length) :
    ∃ i ∈ rows, compatibleTest δ (plus i) (minus i) = false := by
  apply Classical.byContradiction
  intro none
  have allValid : ∀ i ∈ rows, Compatible δ (plus i) (minus i) := by
    intro i hi
    cases h : compatibleTest δ (plus i) (minus i) with
    | false => exact False.elim (none ⟨i, hi, h⟩)
    | true => exact (compatibleTest_spec ..).1 h
  exact Nat.not_lt_of_ge
    (compatible_count_classes δ rows pc mc plusClasses minusClasses coverP coverM ordered allValid) long

def HasSolution (sat : α → Prop) (rows : List α) : Prop :=
  ∃ i ∈ rows, sat i

/-- A sole satisfiable occurrence must be retained. Deleting one excluded occurrence
therefore preserves existence, including when several occurrences were satisfiable. -/
theorem delete_one {sat eligible : α → Prop} {left right : List α} {bad : α}
    (keepSole : sat bad → ¬HasSolution sat (left ++ right) → eligible bad)
    (excluded : ¬eligible bad) :
    HasSolution sat (left ++ bad :: right) ↔ HasSolution sat (left ++ right) := by
  constructor
  · intro h
    by_cases survivors : HasSolution sat (left ++ right)
    · exact survivors
    · obtain ⟨i, hi, hsat⟩ := h
      rcases List.mem_append.mp hi with hl | hr
      · exact False.elim (survivors ⟨i, List.mem_append_left _ hl, hsat⟩)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact False.elim (excluded (keepSole hsat survivors))
        · exact False.elim (survivors ⟨i, List.mem_append_right _ hr, hsat⟩)
  · rintro ⟨i, hi, hsat⟩
    rcases List.mem_append.mp hi with hl | hr
    · exact ⟨i, List.mem_append_left _ hl, hsat⟩
    · exact ⟨i, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hsat⟩

/-- Each `erase` constructor carries its own eligibility test for the current list. -/
inductive Pruning (sat : α → Prop) : List α → List α → Prop where
  | stop (rows : List α) : Pruning sat rows rows
  | erase {left right final : List α} {bad : α} (eligible : α → Prop)
      (keepSole : sat bad → ¬HasSolution sat (left ++ right) → eligible bad)
      (excluded : ¬eligible bad) (later : Pruning sat (left ++ right) final) :
      Pruning sat (left ++ bad :: right) final

theorem sequential_deletion_invariant {sat : α → Prop} {initial final : List α}
    (steps : Pruning sat initial final) : HasSolution sat initial ↔ HasSolution sat final := by
  induction steps with
  | stop => exact Iff.rfl
  | erase _ keepSole excluded _ ih => exact (delete_one keepSole excluded).trans ih

end McspLean.IntervalPruning
