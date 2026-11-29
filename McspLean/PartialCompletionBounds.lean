import McspLean.AndPadding
import McspLean.NonLocalDegreeBarrier
import McspLean.PartialMultioutput

/-!
# Completing a partial single-output table with a circuit-size gap

An explicit default assigns every unspecified row a bit. Changing one row costs
at most one gate per input bit. A list of defaults can use this bound with its
covering radius on the unspecified rows. Complementary defaults have covering
radius at most half the number of unspecified rows, rounded down.

Independent fair default bits give a single total query. At radius half the
number of unspecified rows plus a square-root term, at most a quarter of the
random tapes can reject a YES input. A NO input rejects on every tape.
-/

namespace McspLean.Partial

abbrev Completes {q : Nat} (p : PartialTable q 1) (f : Input q → Bool) : Prop :=
  Extends (fun x _ => f x) p

theorem feasible_iff_single_completion {q s : Nat} (p : PartialTable q 1) :
    SizeLe p s ↔ ∃ f, Completes p f ∧ Circuit.SizeLe f s := by
  constructor
  · rintro ⟨g, hgs, c, h⟩
    refine ⟨fun x => c.eval x 0, ?_, g, hgs, c.component 0, fun _ => rfl⟩
    intro x i b hb
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact h x 0 b hb
  · rintro ⟨f, h, g, hgs, c, hc⟩
    let m : MultiCircuit q 1 g := ⟨c.gates, fun _ => c.out⟩
    exact ⟨g, hgs, m, fun x i b hb => (hc x).trans (h x i b hb)⟩

def fillWith {q : Nat} (p : PartialTable q 1) (d : Input q → Bool) (x : Input q) : Bool :=
  (p x 0).getD (d x)

def holeCount {q : Nat} (p : PartialTable q 1) : Nat :=
  ((allAssignments q).filter fun x => (p x 0).isNone).length

theorem fillWith_completes {q : Nat} (p : PartialTable q 1) (d : Input q → Bool) :
    Completes p (fillWith p d) := by
  intro x i b hb
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  subst i
  simp [fillWith, hb]

/-- The two distances partition the unspecified rows for any completing function. -/
theorem complementary_distances {q : Nat} (p : PartialTable q 1)
    (d f : Input q → Bool) (hf : Completes p f) :
    hammingDist f (fillWith p d) + hammingDist f (fillWith p (fun x => !(d x))) =
      holeCount p := by
  let countOn (rows : List (Input q)) (default : Input q → Bool) :=
    (rows.filter fun x => f x != fillWith p default x).length
  have part (rows : List (Input q)) :
      countOn rows d + countOn rows (fun x => !(d x)) =
        (rows.filter fun x => (p x 0).isNone).length := by
    induction rows with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [countOn] at ih ⊢
      cases hp : p x 0 with
      | some b =>
        have hfx := hf x 0 b hp
        simpa [List.filter_cons, fillWith, hp, hfx] using ih
      | none =>
        cases hfx : f x <;> cases hdx : d x <;>
          simp [fillWith, hp, hfx, hdx] at ih ⊢ <;> omega
  exact part (allAssignments q)

/-- Every completing truth table is within radius `r` of a listed completion. -/
def CoversCompletions {q : Nat} (p : PartialTable q 1) (defaults : List (Input q → Bool))
    (r : Nat) : Prop :=
  ∀ f, Completes p f → ∃ d ∈ defaults, hammingDist f (fillWith p d) ≤ r

theorem single_default_covers {q : Nat} (p : PartialTable q 1) (d : Input q → Bool) :
    CoversCompletions p [d] (holeCount p) := by
  intro f hf
  refine ⟨d, by simp, ?_⟩
  have := complementary_distances p d f hf
  omega

theorem complementary_defaults_cover {q : Nat} (p : PartialTable q 1) (d : Input q → Bool) :
    CoversCompletions p [d, fun x => !(d x)] (holeCount p / 2) := by
  intro f hf
  have hsum := complementary_distances p d f hf
  by_cases h : hammingDist f (fillWith p d) ≤ holeCount p / 2
  · exact ⟨d, by simp, h⟩
  · exact ⟨fun x => !(d x), by simp, by omega⟩

/-- Under the gap promise, the disjunction of the listed total MCSP queries is exact. -/
theorem completion_cover_gap_iff {q s r : Nat} (hq : 1 ≤ q) (p : PartialTable q 1)
    (defaults : List (Input q → Bool)) (hcover : CoversCompletions p defaults r)
    (promise : SizeLe p s ∨ ¬ SizeLe p (s + q * r)) :
    SizeLe p s ↔ ∃ d ∈ defaults, Circuit.SizeLe (fillWith p d) (s + q * r) := by
  constructor
  · intro h
    obtain ⟨f, hf, hs⟩ := (feasible_iff_single_completion p).mp h
    obtain ⟨d, hd, hdist⟩ := hcover f hf
    obtain ⟨g, hgs, c, hc⟩ := sizeLe_hamming hq f (fillWith p d) s hs
    exact ⟨d, hd, g, Nat.le_trans hgs (Nat.add_le_add_left (Nat.mul_le_mul_left q hdist) s), c, hc⟩
  · rintro ⟨d, _, hs⟩
    exact promise.resolve_right fun hno =>
      hno ((feasible_iff_single_completion p).mpr ⟨_, fillWith_completes p d, hs⟩)

theorem single_default_gap_iff {q s : Nat} (hq : 1 ≤ q) (p : PartialTable q 1)
    (d : Input q → Bool) (promise : SizeLe p s ∨ ¬ SizeLe p (s + q * holeCount p)) :
    SizeLe p s ↔ Circuit.SizeLe (fillWith p d) (s + q * holeCount p) := by
  simpa using completion_cover_gap_iff hq p _ (single_default_covers p d) promise

theorem complementary_defaults_gap_iff {q s : Nat} (hq : 1 ≤ q) (p : PartialTable q 1)
    (d : Input q → Bool) (promise : SizeLe p s ∨ ¬ SizeLe p (s + q * (holeCount p / 2))) :
    let k := s + q * (holeCount p / 2)
    SizeLe p s ↔ Circuit.SizeLe (fillWith p d) k ∨
      Circuit.SizeLe (fillWith p (fun x => !(d x))) k := by
  simpa [exists_or] using
    completion_cover_gap_iff hq p _ (complementary_defaults_cover p d) promise

theorem one_hole_two_queries {q s : Nat} (hq : 1 ≤ q) (p : PartialTable q 1)
    (d : Input q → Bool) (hh : holeCount p ≤ 1) :
    SizeLe p s ↔ Circuit.SizeLe (fillWith p d) s ∨
      Circuit.SizeLe (fillWith p (fun x => !(d x))) s := by
  have hdiv : holeCount p / 2 = 0 := by omega
  have promise : SizeLe p s ∨ ¬ SizeLe p (s + q * (holeCount p / 2)) := by
    simpa [hdiv] using Classical.em (SizeLe p s)
  simpa [hdiv] using complementary_defaults_gap_iff hq p d promise

/-- Three possible total query tables at the same cutoff. The first is a fixed YES table. -/
def trialTables {q : Nat} (p : PartialTable q 1) (d : Input q → Bool) :
    List (Input q → Bool) :=
  [fun _ => false, fillWith p d, fillWith p (fun x => !(d x))]

private theorem constant_sizeLe {q s : Nat} (b : Bool) :
    Circuit.SizeLe (fun _ : Input q => b) s :=
  ⟨0, Nat.zero_le _, ⟨fun k => Fin.elim0 k, .const b⟩, fun _ => rfl⟩

/-- A uniform choice of one of the three tables succeeds on at least two outcomes.
On a NO instance, exactly the fixed YES query accepts. -/
theorem trialTables_counts {q s : Nat} (hq : 1 ≤ q) (p : PartialTable q 1)
    (d : Input q → Bool) :
    let k := s + q * (holeCount p / 2)
    let accepted := ((trialTables p d).filter (decideMCSP q k)).length
    (SizeLe p s → 2 ≤ accepted) ∧ (¬ SizeLe p k → accepted = 1) := by
  intro k accepted
  have yesConst : decideMCSP q k (fun _ => false) = true :=
    (decideMCSP_eq_true_iff ..).mpr (constant_sizeLe false)
  constructor
  · intro hs
    have hor := (complementary_defaults_gap_iff hq p d (Or.inl hs)).mp hs
    rcases hor with h | h
    · have h0 := (decideMCSP_eq_true_iff ..).mpr h
      change decideMCSP q k (fillWith p d) = true at h0
      cases h1 : decideMCSP q k (fillWith p (fun x => !(d x))) <;>
        simp [accepted, trialTables, yesConst, h0, h1]
    · have h1 := (decideMCSP_eq_true_iff ..).mpr h
      change decideMCSP q k (fillWith p (fun x => !(d x))) = true at h1
      cases h0 : decideMCSP q k (fillWith p d) <;>
        simp [accepted, trialTables, yesConst, h0, h1]
  · intro hno
    have hrej (e : Input q → Bool) : decideMCSP q k (fillWith p e) = false := by
      cases hz : decideMCSP q k (fillWith p e) with
      | false => rfl
      | true =>
        exact False.elim (hno ((feasible_iff_single_completion p).mpr
          ⟨_, fillWith_completes p e, (decideMCSP_eq_true_iff ..).mp hz⟩))
    simp [accepted, trialTables, yesConst, hrej]

/-! ### Independent fair bits on the unspecified rows -/

def holeRows {q : Nat} (p : PartialTable q 1) : List (Input q) :=
  (allAssignments q).filter fun x => (p x 0).isNone

private def setDefault {α : Type} [DecidableEq α] (d : α → Bool) (x : α) (b : Bool) :
    α → Bool := fun y => if y = x then b else d y

/-- Use the last tape bit for the first row, then continue with the shortened tape. -/
def defaultFromTape {α : Type} [DecidableEq α] :
    (rows : List α) → (Fin rows.length → Bool) → α → Bool
  | [], _ => fun _ => false
  | x :: xs, w => setDefault (defaultFromTape xs (fun i => w i.castSucc)) x (w (Fin.last xs.length))

/-- Sampling one tape visits one branch per row. The resulting ensemble is the
repository's enumeration of all Boolean assignments on those rows. -/
theorem allFunsOn_eq_tapes {α : Type} [DecidableEq α] (rows : List α) :
    allFunsOn rows = (allAssignments rows.length).map (defaultFromTape rows) := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    rw [allFunsOn, ih]
    simp only [List.length_cons, allAssignments, List.map_append, List.map_map]
    congr 1 <;> apply List.map_congr_left <;> intro w _ <;> funext y <;>
      simp [defaultFromTape, Fin.last] <;> simp [setDefault]

/-- The complete truth table written on a given fair random tape. -/
def fillFromTape {q : Nat} (p : PartialTable q 1) (w : Fin (holeCount p) → Bool) : Input q → Bool :=
  fillWith p (defaultFromTape (holeRows p) w)

private def disagreements {α : Type} (rows : List α) (f d : α → Bool) : Nat :=
  (rows.filter fun x => f x != d x).length

private def balance {α : Type} (rows : List α) (f d : α → Bool) : Int :=
  2 * (disagreements rows f d : Int) - (rows.length : Int)

private theorem distances_on_holes {q : Nat} (p : PartialTable q 1) (f d : Input q → Bool)
    (hf : Completes p f) : hammingDist f (fillWith p d) = disagreements (holeRows p) f d := by
  unfold hammingDist disagreements holeRows
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  cases hp : p x 0 with
  | none => simp [fillWith, hp]
  | some b => simp [fillWith, hp, hf x 0 b hp]

private theorem balance_setDefault {α : Type} [DecidableEq α] (x : α) (xs : List α)
    (hx : x ∉ xs) (f d : α → Bool) (b : Bool) :
    balance (x :: xs) f (setDefault d x b) =
      balance xs f d + (if f x = b then -1 else 1) := by
  have same : xs.filter (fun y => f y != setDefault d x b y) =
      xs.filter (fun y => f y != d y) := by
    apply List.filter_congr
    intro y hy
    have hyx : y ≠ x := fun h => hx (h ▸ hy)
    simp [setDefault, hyx]
  unfold balance disagreements
  rw [List.filter_cons, same]
  cases f x <;> cases b <;>
    simp [setDefault] <;> omega

/-- The centered error count has second moment equal to the number of fair bits. -/
private theorem independent_second_moment {α : Type} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) (f : α → Bool) :
    ((allFunsOn xs).map fun d => (balance xs f d) ^ 2).sum =
      (xs.length : Int) * ((allFunsOn xs).length : Int) := by
  induction xs with
  | nil => simp [allFunsOn, balance, disagreements]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have pair (d : α → Bool) :
        (balance (x :: xs) f (setDefault d x false)) ^ 2 +
          (balance (x :: xs) f (setDefault d x true)) ^ 2 =
          2 * (balance xs f d) ^ 2 + 2 := by
      rw [balance_setDefault x xs hx, balance_setDefault x xs hx]
      cases f x <;> simp <;> grind
    have sumPair (ds : List (α → Bool)) :
        ((ds.map fun d => (balance (x :: xs) f (setDefault d x false)) ^ 2).sum +
         (ds.map fun d => (balance (x :: xs) f (setDefault d x true)) ^ 2).sum) =
        2 * (ds.map fun d => (balance xs f d) ^ 2).sum + 2 * (ds.length : Int) := by
      induction ds with
      | nil => simp
      | cons d ds ihd =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
          Int.cast_ofNat_Int] at *
        have := pair d
        omega
    rw [allFunsOn, List.map_append, List.sum_append, List.map_map, List.map_map]
    change ((allFunsOn xs).map fun d => (balance (x :: xs) f (setDefault d x false)) ^ 2).sum +
      ((allFunsOn xs).map fun d => (balance (x :: xs) f (setDefault d x true)) ^ 2).sum = _
    rw [sumPair, ih hxs]
    simp only [List.length_cons, List.length_append, List.length_map,
      Int.natCast_add, Int.cast_ofNat_Int]
    grind

private theorem count_weight_bound {α : Type} (outcomes : List α) (fail : α → Bool)
    (val : α → Int) (weight : Int)
    (hweight : ∀ d, fail d = true → weight ≤ (val d)^2) :
    weight * ((outcomes.filter fail).length : Int) ≤
      (outcomes.map fun d => (val d)^2).sum := by
  induction outcomes with
  | nil => simp
  | cons d ds ih =>
    cases hd : fail d
    · have hv := Int.sq_nonneg (val d)
      simpa [hd] using (show weight * ((ds.filter fail).length : Int) ≤
        (val d)^2 + (ds.map fun e => (val e)^2).sum by omega)
    · have hv := hweight d hd
      simp [hd, Int.mul_add]
      omega

/-- A finite Chebyshev bound for one uniformly random total completion. A NO instance
has zero accepting outcomes at the queried budget. On YES, `4h ≤ (2r+2−h)²` and
`h ≤ 2r+1` suffice for failure probability at most one quarter. -/
theorem independent_fill_counts {q s r : Nat} (hq : 1 ≤ q) (p : PartialTable q 1)
    (hpos : 0 < holeCount p) (hr : holeCount p ≤ 2*r + 1)
    (htail : 4 * holeCount p ≤ (2*r + 2 - holeCount p)^2) :
    let ds := allFunsOn (holeRows p)
    let k := s + q*r
    let test := fun d => decideMCSP q k (fillWith p d)
    (SizeLe p s → 4 * (ds.filter (fun d => !(test d))).length ≤ ds.length) ∧
      (¬ SizeLe p k → (ds.filter test).length = 0) := by
  intro ds k test
  constructor
  · intro hyes
    obtain ⟨f, hf, hs⟩ := (feasible_iff_single_completion p).mp hyes
    let rows := holeRows p
    let h := holeCount p
    have hds : ds = allFunsOn rows := rfl
    have hlen : rows.length = h := rfl
    have hnd : rows.Nodup := (nodup_allAssignments q).filter _
    have hmoment := independent_second_moment rows hnd f
    rw [hlen, ← hds] at hmoment
    have hweight (d : Input q → Bool) (hd : !(test d) = true) :
        4 * (h : Int) ≤ (balance rows f d)^2 := by
      have hdist : r < hammingDist f (fillWith p d) := by
        apply Classical.byContradiction
        intro hn
        obtain ⟨g, hg, c, hc⟩ := sizeLe_hamming hq f (fillWith p d) s hs
        have yes : Circuit.SizeLe (fillWith p d) k :=
          ⟨g, Nat.le_trans hg (Nat.add_le_add_left (Nat.mul_le_mul_left q (by omega)) s), c, hc⟩
        have htest := (decideMCSP_eq_true_iff ..).mpr yes
        change !(decideMCSP q k (fillWith p d)) = true at hd
        simp [htest] at hd
      rw [distances_on_holes p f d hf] at hdist
      change r < disagreements rows f d at hdist
      have hfloor : (2*r + 2 - h : Nat) ≤ 2 * disagreements rows f d - h := by omega
      have hnonsub : h ≤ 2 * disagreements rows f d := by dsimp [h]; omega
      have hfit : (2*r+2-h)^2 ≤ (2 * disagreements rows f d - h)^2 :=
        Nat.pow_le_pow_left hfloor 2
      have hb : (balance rows f d) = (↑(2 * disagreements rows f d - h : Nat) : Int) := by
        unfold balance
        rw [hlen, Int.ofNat_sub hnonsub, Int.natCast_mul]
        rfl
      rw [hb, ← Int.natCast_pow]
      change (↑(4*h) : Int) ≤ _
      exact Int.ofNat_le.mpr (Nat.le_trans htail hfit)
    have hw := count_weight_bound ds (fun d => !(test d)) (balance rows f) (4 * (h : Int)) hweight
    rw [hmoment] at hw
    have hmul : h * (4 * (ds.filter (fun d => !(test d))).length) ≤ h * ds.length := by
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul, Int.cast_ofNat_Int]
      exact (show (h : Int) * (4 * ((ds.filter (fun d => !(test d))).length : Int)) ≤
        (h : Int) * (ds.length : Int) by
          rw [← Int.mul_assoc, Int.mul_comm (h : Int) 4]
          exact hw)
    exact Nat.le_of_mul_le_mul_left hmul hpos
  · intro hno
    have allFalse (d : Input q → Bool) : ¬ test d = true := by
      intro hd
      exact hno ((feasible_iff_single_completion p).mpr
        ⟨_, fillWith_completes p d, (decideMCSP_eq_true_iff ..).mp hd⟩)
    rw [List.filter_eq_nil_iff.mpr (fun d _ => allFalse d)]
    rfl

/-- An integer radius satisfying the second-moment criterion for every positive hole count. -/
def fairFillRadius (h : Nat) : Nat := (h + 1) / 2 + h.sqrt

private theorem fairFillRadius_conditions (h : Nat) :
    h ≤ 2 * fairFillRadius h + 1 ∧ 4*h ≤ (2 * fairFillRadius h + 2 - h)^2 := by
  have h₁ : 2 * (h.sqrt + 1) ≤ 2 * fairFillRadius h + 2 - h := by
    unfold fairFillRadius
    omega
  have h₂ := Nat.lt_succ_sqrt h
  have h₃ : 4*h ≤ (2 * (h.sqrt + 1))^2 := by
    calc
      4*h ≤ 4*((h.sqrt + 1)*(h.sqrt + 1)) := Nat.mul_le_mul_left _ (Nat.le_of_lt h₂)
      _ = (2 * (h.sqrt + 1))^2 := by grind
  constructor
  · unfold fairFillRadius
    omega
  · exact Nat.le_trans h₃ (Nat.pow_le_pow_left h₁ 2)

/-- A single total MCSP query with a fair, fixed-length random tape.
The two inequalities count errors among all `2^h` tapes at the shared cutoff. -/
theorem fair_tape_gap {q s : Nat} (hq : 1 ≤ q) (p : PartialTable q 1) :
    let h := holeCount p
    let k := s + q * fairFillRadius h
    let test := fun w => decideMCSP q k (fillFromTape p w)
    (SizeLe p s → 4 * ((allAssignments h).filter (fun w => !(test w))).length ≤ 2^h) ∧
      (¬ SizeLe p k → ((allAssignments h).filter test).length = 0) := by
  intro h k test
  by_cases hzero : h = 0
  · have hk : k = s := by
      dsimp only [k]
      rw [hzero, show fairFillRadius 0 = 0 by decide, Nat.mul_zero, Nat.add_zero]
    constructor
    · intro hs
      have good (w : Fin h → Bool) : test w = true := by
        apply (decideMCSP_eq_true_iff ..).mpr
        rw [hk]
        let d := defaultFromTape (holeRows p) w
        change Circuit.SizeLe (fillWith p d) s
        have hg := (single_default_gap_iff hq p d (Or.inl hs)).mp hs
        change Circuit.SizeLe (fillWith p d) (s + q*h) at hg
        simpa [hzero] using hg
      rw [List.filter_eq_nil_iff.mpr (fun w _ => by simp [good w])]
      exact Nat.zero_le _
    · intro hno
      have allFalse (w : Fin h → Bool) : ¬ test w = true := by
        intro hw
        exact hno ((feasible_iff_single_completion p).mpr
          ⟨_, fillWith_completes p _, (decideMCSP_eq_true_iff ..).mp hw⟩)
      rw [List.filter_eq_nil_iff.mpr (fun w _ => allFalse w)]
      rfl
  · obtain ⟨hr, ht⟩ := fairFillRadius_conditions h
    have hpos : 0 < holeCount p := Nat.pos_of_ne_zero hzero
    have hc := independent_fill_counts (s := s) hq p hpos hr ht
    dsimp only at hc
    rw [allFunsOn_eq_tapes, List.length_map, allAssignments_length] at hc
    simpa only [test, k, h, fillFromTape, holeCount, holeRows,
      ← List.countP_eq_length_filter, List.countP_map, Function.comp_def] using hc

private theorem tape_determined_on_rows {α : Type} [DecidableEq α]
    (rows : List α) (hnd : rows.Nodup) (u v : Fin rows.length → Bool)
    (heq : ∀ x ∈ rows, defaultFromTape rows u x = defaultFromTape rows v x) : u = v := by
  induction rows with
  | nil => exact funext fun i => Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have hlast : u (Fin.last xs.length) = v (Fin.last xs.length) := by
      simpa [defaultFromTape, setDefault] using heq x List.mem_cons_self
    have htail : (fun i : Fin xs.length => u i.castSucc) = (fun i => v i.castSucc) := by
      apply ih hxs
      intro y hy
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      simpa [defaultFromTape, setDefault, hyx] using heq y (List.mem_cons_of_mem x hy)
    exact funext (Fin.lastCases hlast (fun i => congrFun htail i))

theorem fillFromTape_injective {q : Nat} (p : PartialTable q 1)
    (u v : Fin (holeCount p) → Bool) (heq : fillFromTape p u = fillFromTape p v) : u = v := by
  apply tape_determined_on_rows (holeRows p) ((nodup_allAssignments q).filter _)
  intro x hx
  have hnone : p x 0 = none := Option.isNone_iff_eq_none.mp (List.mem_filter.mp hx).2
  simpa [fillFromTape, fillWith, hnone] using congrFun heq x

/-- For any partial table, every accepting random tape gives a distinct small total
function. This bounds the success probability even if the partial minimum is zero. -/
theorem fair_tape_count_upper {q : Nat} (p : PartialTable q 1) (k : Nat) :
    ((allAssignments (holeCount p)).filter (fun w => decideMCSP q k (fillFromTape p w))).length ≤
      circuitCountBound q k := by
  let accepted := (allAssignments (holeCount p)).filter (fun w => decideMCSP q k (fillFromTape p w))
  have hnd : accepted.Nodup := (nodup_allAssignments _).filter _
  have hbound := card_sizeLe_funcs_le (accepted.map (fillFromTape p))
    (nodup_map_of_inj _ (fillFromTape_injective p) _ hnd) (s := k) (by
      intro f hf
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
      exact (decideMCSP_eq_true_iff ..).mp (List.mem_filter.mp hw).2)
  simpa [accepted] using hbound

/-- If the number of holes exceeds the circuit-description bound by `t` bits,
at most a `2^(-t)` fraction of independent fair fills can pass the cutoff. -/
theorem fair_tape_sparse_acceptance {q k t : Nat} (p : PartialTable q 1)
    (hsmall : q + k + 1 ≤ 2^q)
    (hh : t + ((2*q + 4)*k + 2*q + 1) ≤ holeCount p) :
    2^t * ((allAssignments (holeCount p)).filter
      (fun w => decideMCSP q k (fillFromTape p w))).length ≤ 2^(holeCount p) := by
  have h := Nat.le_trans (fair_tape_count_upper p k) (circuitCountBound_le_pow2 q k hsmall)
  exact Nat.le_trans (Nat.mul_le_mul_left (2^t) h)
    (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hh)

private def pointAtOnes (q : Nat) (x : Input q) : Bool :=
  decide (x = fun _ => true)

private theorem pointAtOnes_succ (q : Nat) :
    pointAtOnes (q + 1) = andPad (pointAtOnes q) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [pointAtOnes, andPad, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hfirst, hlast⟩
    funext i
    by_cases hi : i.val < q
    · exact congrFun hfirst ⟨i.val, hi⟩
    · have heq : i = ⟨q, by omega⟩ := Fin.ext (by
        change i.val = q
        have := i.isLt
        omega)
      exact (congrArg x heq).trans hlast

private theorem pointAtOnes_nonconstant (n : Nat) : NonConstant (pointAtOnes (n + 1)) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  have hne : (fun _ : Fin (n + 1) => false) ≠ (fun _ => true) := by
    intro h
    exact Bool.false_ne_true (congrFun h 0)
  simp [pointAtOnes, hne]

private theorem pointAtOnes_sizeGe (n : Nat) : Circuit.SizeGe (pointAtOnes (n + 1)) n := by
  induction n with
  | zero => exact fun g _ _ => Nat.zero_le g
  | succ n ih =>
    rw [pointAtOnes_succ (n + 1)]
    exact Circuit.andPad_sizeGe _ (pointAtOnes_nonconstant n) ih

private theorem pointAtOnes_sizeLe (n : Nat) : Circuit.SizeLe (pointAtOnes (n + 1)) n :=
  ⟨n, Nat.le_refl _, Circuit.pointIndicatorCircuit (by omega) (fun _ => true),
    Circuit.eval_pointIndicatorCircuit (by omega) (fun _ => true)⟩

/-- For every preassigned default there is a one-hole table with a zero-gate completion
whose default filling needs exactly `n` gates on `n+1` inputs. -/
theorem fixed_default_one_hole (n : Nat) (d : Input (n + 1) → Bool) :
    ∃ p : PartialTable (n + 1) 1, holeCount p = 1 ∧ SizeLe p 0 ∧
      Circuit.SizeLe (fillWith p d) n ∧ Circuit.SizeGe (fillWith p d) n := by
  let a : Input (n + 1) := fun _ => true
  let p : PartialTable (n + 1) 1 := fun x _ =>
    if x = a then none else some (!(d a))
  refine ⟨p, ?_, ?_, ?_⟩
  · have pred : (fun x => (p x 0).isNone) = (fun x => x == a) := by
      funext x
      by_cases hx : x = a <;> simp [p, hx]
    rw [holeCount, pred, ← List.count_eq_length_filter]
    exact (nodup_allAssignments _).count_of_mem (mem_allAssignments _ a)
  · apply (feasible_iff_single_completion p).mpr
    refine ⟨fun _ => !(d a), ?_, constant_sizeLe _⟩
    intro x i b hb
    by_cases hx : x = a
    · simp [p, hx] at hb
    · simpa [p, hx] using hb
  · have hfill : fillWith p d =
        (fun x => if d a then pointAtOnes (n + 1) x else !(pointAtOnes (n + 1) x)) := by
      funext x
      change (if x = a then none else some (!(d a))).getD (d x) =
        (if d a then decide (x = a) else !(decide (x = a)))
      by_cases hx : x = a <;> simp_all
    rw [hfill]
    cases hd : d a with
    | true => exact ⟨pointAtOnes_sizeLe n, pointAtOnes_sizeGe n⟩
    | false =>
      refine ⟨(sizeLe_not_iff _).mpr (pointAtOnes_sizeLe n), ?_⟩
      intro g c hc
      have hneg : Circuit.SizeLe (fun x => !(pointAtOnes (n + 1) x)) g :=
        ⟨g, Nat.le_refl _, c, hc⟩
      obtain ⟨g', hg', c', hc'⟩ := (sizeLe_not_iff _).mp hneg
      exact Nat.le_trans (pointAtOnes_sizeGe n g' c' hc') hg'

end McspLean.Partial
