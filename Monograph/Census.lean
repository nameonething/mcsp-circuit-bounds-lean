import Std

/-!
# Recovering a block of one-sided adaptive query transcripts

An oracle node records its actual answer and the continuation for each
reported answer. A positive answer must be certified. A negative answer may
be reported freely. A forced-negative query implements padding. The tree
abstracts witness checking, running time and the surrounding MCSP reduction.
-/

namespace BlockCensus

/-- A block may be empty and may revisit an address. -/
def total {α : Type} (block : List α) (score : α → Nat) : Nat :=
  (block.map score).sum

private theorem total_le {α : Type} (block : List α) (score cap : α → Nat)
    (bound : ∀ i ∈ block, score i ≤ cap i) :
    total block score ≤ total block cap := by
  induction block with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    have head := bound a (by simp)
    have tail := ih (fun i hi => bound i (by simp [hi]))
    exact Nat.add_le_add head tail

/-- If each claimed score is at most its true maximum, matching the total
    forces the claimed score to equal its maximum at every address. -/
theorem scores_exact {α : Type} (block : List α) (score cap : α → Nat)
    (bound : ∀ i ∈ block, score i ≤ cap i)
    (check : total block score = total block cap) :
    ∀ i ∈ block, score i = cap i := by
  induction block with
  | nil => simp
  | cons a rest ih =>
    have head := bound a (by simp)
    have restBound : ∀ i ∈ rest, score i ≤ cap i :=
      fun i hi => bound i (by simp [hi])
    have restSum := total_le rest score cap restBound
    change score a + total rest score = cap a + total rest cap at check
    have headEq : score a = cap a := by omega
    have restEq : total rest score = total rest cap := by omega
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact headEq
    · exact ih restBound restEq i h

def mark (b : Bool) : Nat := if b then 1 else 0

/-- A list of certified membership indicators with the full true count
    determines every positive and negative entry. -/
theorem positive_census {α : Type} (block : List α) (chosen actual : α → Bool)
    (valid : ∀ i ∈ block, chosen i = true → actual i = true)
    (check : total block (fun i => mark (chosen i)) =
      total block (fun i => mark (actual i))) :
    ∀ i ∈ block, chosen i = actual i := by
  have bound (i) (hi : i ∈ block) : mark (chosen i) ≤ mark (actual i) := by
    have h := valid i hi
    cases hc : chosen i <;> cases ha : actual i <;> simp_all [mark]
  have eqs := scores_exact block _ _ bound check
  intro i hi
  have h := eqs i hi
  cases hc : chosen i <;> cases ha : actual i <;> simp_all [mark]

inductive Transcript : Nat → Type where
  | stop : Transcript 0
  | bit {r : Nat} (answer : Bool) (tail : Transcript r) : Transcript (r + 1)

/-- The first query occupies the most significant position. -/
def score : {r : Nat} → Transcript r → Nat
  | 0, .stop => 0
  | r + 1, .bit b tail => (if b then 2 ^ r else 0) + score tail

theorem score_lt_pow {r : Nat} (t : Transcript r) : score t < 2 ^ r := by
  induction t with
  | stop => decide
  | bit b tail ih =>
    cases b <;> simp [score, Nat.pow_succ] <;> omega

inductive QueryTree : Nat → Type where
  | stop : QueryTree 0
  | ask {r : Nat} (positive : Bool) (next : Bool → QueryTree r) : QueryTree (r + 1)

def actual : {r : Nat} → QueryTree r → Transcript r
  | _, .stop => .stop
  | _, .ask positive next => .bit positive (actual (next positive))

def Feasible : {r : Nat} → QueryTree r → Transcript r → Prop
  | _, .stop, .stop => True
  | _, .ask positive next, .bit b tail =>
    (b = true → positive = true) ∧ Feasible (next b) tail

theorem actual_feasible {r : Nat} (tree : QueryTree r) :
    Feasible tree (actual tree) := by
  induction tree with
  | stop => trivial
  | ask positive next ih => exact ⟨fun h => h, ih positive⟩

/-- Every feasible departure from the actual transcript has a strictly
    smaller integer score, including when later queries depend on that departure. -/
theorem feasible_maximal {r : Nat} (tree : QueryTree r) :
    ∀ t, Feasible tree t → t = actual tree ∨ score t < score (actual tree) := by
  induction tree with
  | stop =>
    intro t _
    cases t
    exact Or.inl rfl
  | @ask r positive next ih =>
    have same (b : Bool) {u : Transcript r} (h : Feasible (next b) u) :
        Transcript.bit b u = .bit b (actual (next b)) ∨
        score (.bit b u) < score (.bit b (actual (next b))) := by
      rcases ih b u h with he | hl
      · exact Or.inl (congrArg (Transcript.bit b) he)
      · exact Or.inr (Nat.add_lt_add_left hl _)
    intro t valid
    cases t with
    | bit b tail =>
      obtain ⟨pos, rest⟩ := valid
      cases positive <;> cases b
      · exact same false rest
      · cases (pos rfl)
      · right
        have h := score_lt_pow tail
        simp [actual, score]
        omega
      · exact same true rest

/-- One verified total recovers every complete adaptive transcript on a block. -/
theorem checked_block_exact {α : Type} {r : Nat} (block : List α)
    (tree : α → QueryTree r) (claim : α → Transcript r)
    (valid : ∀ i ∈ block, Feasible (tree i) (claim i))
    (check : total block (fun i => score (claim i)) =
      total block (fun i => score (actual (tree i)))) :
    ∀ i ∈ block, claim i = actual (tree i) := by
  have bound (i) (hi : i ∈ block) : score (claim i) ≤ score (actual (tree i)) := by
    rcases feasible_maximal (tree i) (claim i) (valid i hi) with he | hl
    · exact Nat.le_of_eq (congrArg score he)
    · exact Nat.le_of_lt hl
  have eqs := scores_exact block _ _ bound check
  intro i hi
  rcases feasible_maximal (tree i) (claim i) (valid i hi) with he | hl
  · exact he
  · exact False.elim ((Nat.ne_of_lt hl) (eqs i hi))

#print axioms scores_exact
#print axioms positive_census
#print axioms actual_feasible
#print axioms feasible_maximal
#print axioms checked_block_exact

end BlockCensus
