import Std

/-!
# Row evidence for the two-endpoint truth table

`Row n` has two endpoints and `n` disjoint pairs of other rows. The target
accepts both endpoints. The singleton competitors accept one endpoint each.
Each pair competitor accepts both endpoints and the two rows of its pair.

The length bound counts distinct selected rows. For the equality table on
`k + 1` bits there are `2^k - 1` complementary pairs of nonconstant rows.
The circuit realization of the competitors and Schnorr's minimum gate
count for the equality function are separate from these combinatorial proofs.
-/

namespace McspLean.RowEvidence

inductive Row (n : Nat) where
  | endpoint (polarity : Bool)
  | paired (index : Fin n) (polarity : Bool)
  deriving DecidableEq

def target {n : Nat} : Row n → Bool
  | .endpoint _ => true
  | .paired _ _ => false

def singletonCompetitor {n : Nat} (keep : Bool) : Row n → Bool
  | .endpoint polarity => decide (polarity = keep)
  | .paired _ _ => false

def pairCompetitor {n : Nat} (index : Fin n) : Row n → Bool
  | .endpoint _ => true
  | .paired j _ => decide (j = index)

def RulesOut {n : Nat} (rows : List (Row n)) (candidate : Row n → Bool) : Prop :=
  ∃ row ∈ rows, candidate row ≠ target row

def AntiChecker {n : Nat} (rows : List (Row n)) : Prop :=
  (∀ b, RulesOut rows (singletonCompetitor b)) ∧
  (∀ i, RulesOut rows (pairCompetitor i))

theorem singleton_mismatch_iff {n : Nat} {b : Bool} {row : Row n} :
    singletonCompetitor b row ≠ target row ↔ row = .endpoint (!b) := by
  cases row with
  | endpoint t => cases b <;> cases t <;> simp [singletonCompetitor, target]
  | paired i t => simp [singletonCompetitor, target]

theorem pair_mismatch_iff {n : Nat} {i : Fin n} {row : Row n} :
    pairCompetitor i row ≠ target row ↔ ∃ b, row = .paired i b := by
  cases row with
  | endpoint b => simp [pairCompetitor, target]
  | paired j t => simp [pairCompetitor, target]

/-- An anti-checker against the named competitors contains both endpoints and
    at least one row of each pair. These conditions are also sufficient. -/
theorem antiChecker_iff {n : Nat} {rows : List (Row n)} :
    AntiChecker rows ↔
      (∀ b, Row.endpoint b ∈ rows) ∧ (∀ i, ∃ b, Row.paired i b ∈ rows) := by
  constructor
  · rintro ⟨single, pairs⟩
    constructor
    · intro b
      obtain ⟨row, hrow, hm⟩ := single (!b)
      rw [singleton_mismatch_iff.mp hm] at hrow
      simpa using hrow
    · intro i
      obtain ⟨row, hrow, hm⟩ := pairs i
      obtain ⟨b, rfl⟩ := pair_mismatch_iff.mp hm
      exact ⟨b, hrow⟩
  · rintro ⟨ends, pairs⟩
    constructor
    · intro b
      exact ⟨.endpoint (!b), ends (!b), singleton_mismatch_iff.mpr rfl⟩
    · intro i
      obtain ⟨b, hrow⟩ := pairs i
      exact ⟨.paired i b, hrow, pair_mismatch_iff.mpr ⟨b, rfl⟩⟩

private def classCode {n : Nat} : Row n → Nat
  | .endpoint false => 0
  | .endpoint true => 1
  | .paired i _ => i.val + 2

theorem antiChecker_length {n : Nat} {rows : List (Row n)} (h : AntiChecker rows) :
    n + 2 ≤ rows.length := by
  obtain ⟨ends, pairs⟩ := antiChecker_iff.mp h
  have subset : List.range (n + 2) ⊆ rows.map classCode := by
    intro k hk
    have hklt := List.mem_range.mp hk
    cases k with
    | zero => exact List.mem_map.mpr ⟨.endpoint false, ends false, rfl⟩
    | succ k =>
      cases k with
      | zero => exact List.mem_map.mpr ⟨.endpoint true, ends true, rfl⟩
      | succ k =>
        have hkn : k < n := by omega
        obtain ⟨b, hrow⟩ := pairs ⟨k, hkn⟩
        exact List.mem_map.mpr ⟨.paired ⟨k, hkn⟩ b, hrow, rfl⟩
  simpa using List.nodup_range.length_le_of_subset subset

/-- Repetitions in a proposed certificate do not contribute to its row count. -/
theorem antiChecker_distinct_rows {n : Nat} {rows : List (Row n)} (h : AntiChecker rows) :
    n + 2 ≤ rows.eraseDups.length := by
  apply antiChecker_length
  apply antiChecker_iff.mpr
  simpa only [List.mem_eraseDups] using antiChecker_iff.mp h

/-- Apply the count to a larger class once its inclusion of the exhibited
    competitors has been established, for example by circuit constructions. -/
theorem class_distinct_rows {n : Nat} {rows : List (Row n)}
    (eligible : (Row n → Bool) → Prop) (excludes : ∀ f, eligible f → RulesOut rows f)
    (singles : ∀ b, eligible (singletonCompetitor b))
    (pairs : ∀ i, eligible (pairCompetitor i)) : n + 2 ≤ rows.eraseDups.length :=
  antiChecker_distinct_rows ⟨fun b => excludes _ (singles b), fun i => excludes _ (pairs i)⟩

def representatives (n : Nat) : List (Row n) :=
  .endpoint false :: .endpoint true :: (List.finRange n).map (fun i => .paired i false)

/-- The count is sharp for this particular family of competitors. -/
theorem representatives_optimal (n : Nat) :
    AntiChecker (representatives n) ∧ (representatives n).length = n + 2 := by
  constructor
  · apply antiChecker_iff.mpr
    constructor
    · intro b
      cases b <;> simp [representatives]
    · intro i
      exact ⟨false, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))⟩
  · simp [representatives]

/-- Substitute the number of nonconstant complementary pairs on `k + 1` bits. -/
theorem equality_distinct_rows {k : Nat} {rows : List (Row (2 ^ k - 1))}
    (h : AntiChecker rows) : 2 ^ k + 1 ≤ rows.eraseDups.length := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hbound := antiChecker_distinct_rows h
  omega

end McspLean.RowEvidence
