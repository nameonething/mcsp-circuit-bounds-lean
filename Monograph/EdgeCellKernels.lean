import Std

/-!
Finite graph kernels and transfer equalities for connected edge-incidence grids.
The executable graph calculations below use kernel reduction on at most eight
vertices. The support construction and SAT pruning are not assumed as axioms.
-/

namespace McspLean.EdgeCellKernels

abbrev Edge := Nat × Nat

def independentWith (edges : List Edge) (forbidden : List Nat) (mask : Nat) : Bool :=
  edges.all (fun e => !(mask.testBit e.1 && mask.testBit e.2)) &&
  forbidden.all (fun v => !(mask.testBit v))

def selectedCount (n mask : Nat) : Nat :=
  (List.range n).countP (fun v => mask.testBit v)

def independentMaximum (n : Nat) (edges : List Edge) (forbidden : List Nat) : Nat :=
  (List.range (2 ^ n)).foldl
    (fun acc mask =>
      if independentWith edges forbidden mask then max acc (selectedCount n mask)
      else acc) 0

def k33Minus : List Edge :=
  [(0,4), (0,5), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5)]

def cubeMinus : List Edge :=
  [(0,2), (0,4), (1,3), (1,5), (2,3), (2,6), (3,7),
   (4,5), (4,6), (5,7), (6,7)]

def neutralizer : List Edge := k33Minus ++ [(0,6), (3,6)]

def boundaryProfile (n : Nat) (edges : List Edge) (left right : Nat) : List Nat :=
  [independentMaximum n edges [], independentMaximum n edges [left],
   independentMaximum n edges [right], independentMaximum n edges [left,right]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem neutralizer_excluding_port_preserves_optimum :
    independentMaximum 7 neutralizer [] = 3 ∧ independentMaximum 7 neutralizer [6] = 3 := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem k33_replacement_profile :
    boundaryProfile 6 k33Minus 0 3 = [3,3,3,2] := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem cube_replacement_profile :
    boundaryProfile 8 cubeMinus 0 1 = [4,4,4,3] := by
  decide

def insidePrice (sideSize : Nat) (left right : Bool) : Nat :=
  if left && right then sideSize - 1 else sideSize

/-- A projected set with both old endpoints can be repaired by one deletion. -/
theorem replacement_upper (sideSize oldOpt outside : Nat) (left right : Bool)
    (hs : 0 < sideSize)
    (h : outside ≤ oldOpt + (if left && right then 1 else 0)) :
    outside + insidePrice sideSize left right ≤ oldOpt + sideSize := by
  cases left <;> cases right <;> simp_all [insidePrice] <;> omega

theorem replacement_attains (sideSize oldOpt : Nat) (left right : Bool)
    (h : (left && right) = false) :
    oldOpt + insidePrice sideSize left right = oldOpt + sideSize := by
  simp [insidePrice, h]

/-- Two degree-two terminals reserve one outgoing and one incoming incidence. -/
theorem open_cubic_slot_count (internalEdges halfOrder : Nat)
    (hh : 2 * internalEdges + 2 = 3 * (2 * halfOrder)) :
    internalEdges + 1 = 3 * halfOrder := by omega

def tableBlock (rowTag colTag diagonal adjacent : Bool) : Bool :=
  match rowTag, colTag with
  | false, false => diagonal || adjacent
  | false, true => diagonal
  | true, false => adjacent
  | true, true => diagonal

theorem tableBlock_gate_expression (u v d a : Bool) :
    tableBlock u v d a = ((a && !v) || (d && (!u || v))) := by
  cases u <;> cases v <;> cases d <;> cases a <;> rfl

/-- Local cells and the two cyclic bridge orientations in the full adjacency. -/
def gridAdj (sameCell active realAdj dummyAdj toNext fromNext : Bool) : Bool :=
  (sameCell && ((active && realAdj) || (!active && dummyAdj))) || toNext || fromNext

/-- At cell field zero both signs are active, and no selected cells are neighbors. -/
theorem restriction_to_common_row (rowEq realAdj dummyAdj diagonal : Bool) :
    tableBlock true false diagonal (gridAdj rowEq true realAdj dummyAdj false false) =
      (rowEq && realAdj) := by
  cases rowEq <;> cases realAdj <;> rfl

/-- Replacing one row price a+1 by a shifts the union optimum by its weight. -/
theorem one_satisfiable_row_charge (weight price otherCells : Nat) :
    weight * (price + 1) + otherCells = (weight * price + otherCells) + weight := by
  simp [Nat.mul_add]
  omega

/-- Both circuit minima lie in the same one-sided interval about the common core. -/
theorem two_table_cost_gap (core plus minus allowance : Nat)
    (lp : core ≤ plus) (lm : core ≤ minus)
    (up : plus ≤ core + allowance) (um : minus ≤ core + allowance) :
    plus ≤ minus + allowance ∧ minus ≤ plus + allowance := by omega

end McspLean.EdgeCellKernels
