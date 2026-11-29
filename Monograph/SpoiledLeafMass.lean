import Init.Data.List.Perm
import Init.Data.List.FinRange

/-! A Hamming-mass inequality for balanced leaves on which a predictor is constant. -/

namespace SpoiledLeafMass

structure Cell (α : Type u) where
  rows : List α
  selected : Bool

def selectedMass (cells : List (Cell α)) : Nat :=
  (cells.map (fun c => if c.selected then c.rows.length else 0)).sum

def hamming (rows : List α) (f h : α → Bool) : Nat :=
  rows.countP (fun x => f x != h x)

/-- Each target color occupies the required fraction and the predictor is constant. -/
def Evidence (a b : Nat) (f h : α → Bool) (c : Cell α) : Prop :=
  c.selected = true →
    (∀ color : Bool, a * c.rows.length ≤ b * c.rows.countP (fun x => h x == color)) ∧
    ∃ v : Bool, ∀ x ∈ c.rows, f x = v

private theorem cell_bound (a b : Nat) (f h : α → Bool) (c : Cell α)
    (ev : Evidence a b f h c) :
    a * (if c.selected then c.rows.length else 0) ≤ b * hamming c.rows f h := by
  cases hc : c.selected with
  | false => simp
  | true =>
    obtain ⟨balanced, v, constantOn⟩ := ev hc
    have count : c.rows.countP (fun x => h x == !v) = hamming c.rows f h := by
      apply List.countP_congr
      intro x hx
      rw [constantOn x hx]
      cases v <;> cases h x <;> decide
    simpa only [hc, ite_true, count] using balanced (!v)

private theorem aggregate (a b : Nat) (f h : α → Bool) (cells : List (Cell α))
    (ev : ∀ c ∈ cells, Evidence a b f h c) :
    a * selectedMass cells ≤ b * hamming (cells.map Cell.rows).flatten f h := by
  induction cells with
  | nil => simp [selectedMass, hamming]
  | cons c cs ih =>
    have head := cell_bound a b f h c (ev c (List.mem_cons_self ..))
    have tail := ih (fun d hd => ev d (List.mem_cons_of_mem c hd))
    simpa only [selectedMass, hamming, List.map_cons, List.sum_cons, List.flatten_cons,
      List.countP_append, Nat.mul_add] using Nat.add_le_add head tail

/-- A permutation cover counts each occurrence in the reference rows exactly once. -/
theorem partition_mass_le_hamming (a b : Nat) (rows : List α) (f h : α → Bool)
    (cells : List (Cell α)) (cover : (cells.map Cell.rows).flatten.Perm rows)
    (ev : ∀ c ∈ cells, Evidence a b f h c) :
    a * selectedMass cells ≤ b * hamming rows f h := by
  have eq := cover.countP_eq (fun x => f x != h x)
  simpa only [hamming, eq] using aggregate a b f h cells ev

inductive SplitTree (α : Type u) where
  | leaf (selected : Bool)
  | split (query : α → Bool) (yes no : SplitTree α)

def cellsOf : SplitTree α → List α → List (Cell α)
  | .leaf selected, rows => [⟨rows, selected⟩]
  | .split query yes no, rows =>
    cellsOf yes (rows.filter query) ++ cellsOf no (rows.filter (fun x => !query x))

/-- Splitting on actual Boolean queries constructs the disjoint cover. -/
theorem split_tree_covers (tree : SplitTree α) (rows : List α) :
    ((cellsOf tree rows).map Cell.rows).flatten.Perm rows := by
  induction tree generalizing rows with
  | leaf selected => simp [cellsOf]
  | split query yes no hy hn =>
    simp only [cellsOf, List.map_append, List.flatten_append]
    exact ((hy _).append (hn _)).trans (List.filter_append_perm query rows)

/-- All 2^n addresses are present, identified with the integers from 0 through 2^n−1. -/
theorem finite_truth_table_spoiled_mass (n : Nat) (tree : SplitTree (Fin (2 ^ n)))
    (f h : Fin (2 ^ n) → Bool)
    (ev : ∀ c ∈ cellsOf tree (List.finRange (2 ^ n)), Evidence 3 10 f h c) :
    3 * selectedMass (cellsOf tree (List.finRange (2 ^ n))) ≤
      10 * hamming (List.finRange (2 ^ n)) f h :=
  partition_mass_le_hamming 3 10 _ f h _ (split_tree_covers tree _) ev

/-- One selected ten-row cell on four bits attains the factor 10/3 exactly. -/
theorem sharpness_example :
    let rows := List.finRange 16
    let chosen := fun x : Fin 16 => decide (x.val < 10)
    let h := fun x : Fin 16 => decide (x.val < 3)
    let tree := SplitTree.split chosen (.leaf true) (.leaf false)
    selectedMass (cellsOf tree rows) = 10 ∧ hamming rows (fun _ => false) h = 3 ∧
      (rows.filter chosen).countP h = 3 ∧
      (rows.filter chosen).countP (fun x => !(h x)) = 7 := by decide

#print axioms partition_mass_le_hamming
#print axioms split_tree_covers
#print axioms finite_truth_table_spoiled_mass
#print axioms sharpness_example

end SpoiledLeafMass
