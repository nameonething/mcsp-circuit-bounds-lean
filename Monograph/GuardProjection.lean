import Std

/-! Correctness of the two-tag ordinary table and its exhaustive proof decoder. -/
namespace GuardProjection

def table {α β : Type} (labels : α → Option Bool) (guard : α → β → Bool)
    (x : α) (w : β) (t : Bool) : Bool := guard x w && (labels x == some t)

/-- An extension on certified rows, a verifier, one equality, and one AND
gate suffice for all entries, including invalid witnesses and holes. -/
theorem small_extension {α β} (f : α → Option Bool) (g : α → β → Bool)
    (ext : α → Bool) (agree : ∀ x w, g x w = true → f x = some (ext x))
    (x w t) :
    table f g x w t = (g x w && (ext x == t)) := by
  cases h : g x w with
  | false => simp [table, h]
  | true => rw [table, h, agree x w h]; cases ext x <;> cases t <;> rfl

def covered {α β} (ws : List β) (g : α → β → Bool) (x : α) : Bool :=
  ws.any (g x)

def present {α β} (ws : List β) (T : α → β → Bool → Bool) (x : α) (t : Bool) : Bool :=
  ws.any fun w => T x w t

theorem tag_present {α β} (ws : List β) (f : α → Option Bool) (g : α → β → Bool)
    (x t) :
    present ws (table f g) x t = (covered ws g x && (f x == some t)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [present, covered, table, List.any_cons] at *
    rw [ih]
    cases g x w <;> cases ws.any (g x) <;> cases f x == some t <;> rfl

/-- Only the printed table and the proof-address range occur in this decoder. -/
def decode {α β} (ws : List β) (T : α → β → Bool → Bool) (d : Bool) (x : α) : Bool :=
  if present ws T x true then true else if present ws T x false then false else d

theorem decode_label {α β} (ws : List β) (f : α → Option Bool) (g : α → β → Bool)
    (x : α) (y d : Bool) (care : f x = some y) :
    decode ws (table f g) d x = if covered ws g x then y else d := by
  simp only [decode, tag_present, care]
  cases covered ws g x <;> cases y <;> rfl

def score {α} (rows : List (α × Bool)) (predict : α → Bool) : Nat :=
  (rows.map fun r => (predict r.1 == r.2).toNat).sum

def countCovered {α} (rows : List (α × Bool)) (c : α → Bool) : Nat :=
  (rows.map fun r => (c r.1).toNat).sum

/-- Repeated rows represent arbitrary rational weights after normalizing
by the list length. Agreement counts are taken with multiplicity. -/
theorem sum_scores {α β} (ws : List β) (f : α → Option Bool) (g : α → β → Bool)
    (rows : List (α × Bool)) (care : ∀ r ∈ rows, f r.1 = some r.2) :
    score rows (decode ws (table f g) false) + score rows (decode ws (table f g) true) =
      rows.length + countCovered rows (covered ws g) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have tail := ih (fun a ha => care a (List.mem_cons_of_mem r ha))
    have val := care r (by simp)
    have head :
        ((decode ws (table f g) false r.1 == r.2).toNat +
         (decode ws (table f g) true r.1 == r.2).toNat) =
          1 + (covered ws g r.1).toNat := by
      rw [decode_label ws f g r.1 r.2 false val, decode_label ws f g r.1 r.2 true val]
      cases covered ws g r.1 <;> cases r.2 <;> rfl
    simp only [score, countCovered, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem better_default {α β} (ws : List β) (f : α → Option Bool) (g : α → β → Bool)
    (rows : List (α × Bool)) (care : ∀ r ∈ rows, f r.1 = some r.2) :
    ∃ d, rows.length + countCovered rows (covered ws g) ≤ 2*score rows (decode ws (table f g) d) := by
  have total := sum_scores ws f g rows care
  by_cases h : score rows (decode ws (table f g) false) ≤ score rows (decode ws (table f g) true)
  · exact ⟨true, by omega⟩
  · exact ⟨false, by omega⟩

#print axioms small_extension
#print axioms tag_present
#print axioms better_default

end GuardProjection
