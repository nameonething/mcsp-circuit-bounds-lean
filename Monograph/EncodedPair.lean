import McspLean.LiteralRepair

/-!
# A satisfiable and an unsatisfiable 3-CNF with equal scalar target size at every cutoff

The definitions mirror the two strict 3-CNFs, little-endian signed-literal packing and
GF(64) code in `fixed_mask.py`. The native tagged target has the same 2,507-gate header
for both instances. Its scalar body has 19 address bits. Signed projection of address
bit 2 translates the entire evaluation point by one.
-/

namespace McspLean.EncodedPair

open Partial Repair

abbrev Formula := List (List Int)

def noFormula : Formula :=
  [[-3,1,-2], [3,2,-1], [1,-2,3], [-2,3,-1], [-1,2,-3],
   [2,3,1], [7,6,8], [6,5,4], [-3,-2,-1], [2,-3,1]]

def yesFormula : Formula :=
  [[7,-1,-6], [2,-8,4], [1,-2,-7], [2,5,-4], [3,2,-7],
   [-2,7,4], [4,1,5], [-1,5,4], [-4,2,-1], [4,-3,1]]

private def sameClause (c d : List Int) : Bool :=
  c.all (fun l => d.contains l) && d.all (fun l => c.contains l)

private def distinctClauses : Formula → Bool
  | [] => true
  | c :: cs => !(cs.any (sameClause c)) && distinctClauses cs

private def threeDistinctVars : List Int → Bool
  | [a,b,c] => (a.natAbs != b.natAbs) && (a.natAbs != c.natAbs) && (b.natAbs != c.natAbs)
  | _ => false

/-- Ten different literal sets, three distinct variables per clause, all eight variables
used, and the same positive-occurrence count in the two examples. -/
def strictShape (f : Formula) : Bool :=
  (f.length == 10) && distinctClauses f &&
  (f.all fun c => threeDistinctVars c &&
    c.all (fun lit => decide (1 ≤ lit.natAbs ∧ lit.natAbs ≤ 8))) &&
  ((List.range 8).all fun i => f.flatten.any (fun l => l.natAbs == i+1)) &&
  ((f.flatten.filter fun l => decide (0 < l)).length == 18)

/-- Low bit zero of `w` is the assignment to variable 1. -/
def satisfies (f : Formula) (w : Fin 256) : Bool :=
  f.all fun clause => clause.any fun lit =>
    w.val.testBit (lit.natAbs - 1) == decide (0 < lit)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem strict_pair : strictShape noFormula = true ∧ strictShape yesFormula = true := by decide

theorem no_unsatisfiable : ∀ w : Fin 256, satisfies noFormula w = false := by decide

theorem yes_satisfiable : satisfies yesFormula (10 : Fin 256) = true := by decide

def Satisfiable (f : Formula) : Prop := ∃ w : Fin 256, satisfies f w = true

theorem opposite_sat : ¬ Satisfiable noFormula ∧ Satisfiable yesFormula := by
  constructor
  · rintro ⟨w, hw⟩
    rw [no_unsatisfiable w] at hw
    contradiction
  · exact ⟨10, yes_satisfiable⟩

/-- The magnitude occupies three bits, followed by one sign bit. -/
def literalWord (lit : Int) : Nat :=
  (lit.natAbs - 1) + (if lit < 0 then 8 else 0)

/-- The first literal is the low nibble, including leading zero high bits to width 120. -/
def packed (f : Formula) : Nat :=
  f.flatten.foldr (fun lit acc => literalWord lit + 16 * acc) 0

def coefficients (f : Formula) : List Nat :=
  (List.range 20).map fun i => ((packed f) >>> (6*i)) % 64

def noCoefficients : List Nat :=
  [10,36,18,32,16,10,41,32,24,40,33,0,22,29,5,13,26,34,33,2]

def yesCoefficients : List Nat :=
  [6,54,49,15,16,58,1,45,18,56,41,13,3,16,8,13,27,32,35,2]

theorem packed_no : coefficients noFormula = noCoefficients := by decide
theorem packed_yes : coefficients yesFormula = yesCoefficients := by decide

/-- Tests the nonzero remainders against every monic polynomial of degrees one to three. -/
private def admissibleModulus (p : Nat) : Bool :=
  (List.range 14).all fun n =>
    let d := n + 2
    let rem := (List.range 7).reverse.foldl (fun acc shift =>
      if acc.testBit (d.log2 + shift) then acc ^^^ (d <<< shift) else acc) p
    rem != 0

/-- The Python search visits odd monic degree-six candidates in increasing order. -/
theorem first_modulus : admissibleModulus 65 = false ∧ admissibleModulus 67 = true := by decide

/-- Product of two six-bit binary polynomials, reduced modulo X^6 + X + 1.
The product has degree at most ten, so five descending cancellations suffice. -/
def fieldMul (a b : Nat) : Nat :=
  let raw := (List.range 6).foldl (fun acc i =>
    if b.testBit i then acc ^^^ (a <<< i) else acc) 0
  [4,3,2,1,0].foldl (fun acc shift =>
    if acc.testBit (6 + shift) then acc ^^^ (67 <<< shift) else acc) raw

/-- Horner evaluation with the constant coefficient first. -/
def polyValue (cs : List Nat) (a : Nat) : Nat :=
  cs.foldr (fun c tail => fieldMul tail a ^^^ c) 0

theorem translate_points : ∀ a : Fin 64,
    polyValue (coefficients yesFormula) a.val =
      polyValue (coefficients noFormula) (a.val ^^^ 1) := by
  rw [packed_yes, packed_no]
  decide

def packSix (a b c d e f : Bool) : Fin 64 :=
  Fin.ofNat 64 (a.toNat + 2*(b.toNat + 2*(c.toNat + 2*(d.toNat + 2*(e.toNat + 2*f.toNat)))))

theorem packSix_flip : ∀ a b c d e f : Bool,
    (packSix (!a) b c d e f).val = (packSix a b c d e f).val ^^^ 1 := by decide

def point (x : Input 19) : Fin 64 := packSix (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
def maskWord (x : Input 19) : Fin 64 := packSix (x 8) (x 9) (x 10) (x 11) (x 12) (x 13)

/-- Hadamard mask applied to the six low bits of the computed field value. -/
def maskedParity (value mask : Nat) : Bool :=
  (List.range 6).foldl (fun bit i => bit ^^ (value.testBit i && mask.testBit i)) false

/-- The scalar body of the target always sets the acceptance section to true.
Coordinates 14 through 18 repeat the same period. -/
def targetBody (f : Formula) (x : Input 19) : Bool :=
  !(x 0) && (if x 1 then true else
    maskedParity (polyValue (coefficients f) (point x).val) (maskWord x).val)

/-- Exactly one complemented primary, the low bit of the field evaluation point. -/
def flipPoint : Projection 19 19 := fun i => .wire ⟨i.val, by omega⟩ (decide (i.val = 2))

theorem project_flip (x : Input 19) (i : Fin 19) :
    project flipPoint x i = if i.val = 2 then !(x i) else x i := by
  change Op2.applyNeg (decide (i.val = 2)) (x i) = _
  by_cases h : i.val = 2 <;> simp [h]

theorem project_involution (x : Input 19) :
    project flipPoint (project flipPoint x) = x := by
  funext i
  by_cases h : i.val = 2 <;> simp [project_flip, h]

private theorem point_project (x : Input 19) :
    (point (project flipPoint x)).val = (point x).val ^^^ 1 := by
  exact packSix_flip (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

private theorem mask_project (x : Input 19) : maskWord (project flipPoint x) = maskWord x := by
  rfl

theorem target_translate (x : Input 19) :
    targetBody yesFormula x = targetBody noFormula (project flipPoint x) := by
  simp only [targetBody, mask_project, point_project]
  rw [translate_points (point x)]
  simp [project_flip]

theorem all_cutoffs (s : Nat) :
    Circuit.SizeLe (targetBody yesFormula) s ↔ Circuit.SizeLe (targetBody noFormula) s := by
  have hyes : targetBody yesFormula =
      (fun x => targetBody noFormula (project flipPoint x)) := funext target_translate
  have hno : targetBody noFormula =
      (fun x => targetBody yesFormula (project flipPoint x)) := by
    funext x
    rw [target_translate (project flipPoint x), project_involution]
  constructor
  · intro h
    rw [hno]
    exact sizeLe_project flipPoint h
  · intro h
    rw [hyes]
    exact sizeLe_project flipPoint h

#print axioms strict_pair
#print axioms no_unsatisfiable
#print axioms yes_satisfiable
#print axioms opposite_sat
#print axioms packed_no
#print axioms packed_yes
#print axioms first_modulus
#print axioms translate_points
#print axioms target_translate
#print axioms all_cutoffs

end McspLean.EncodedPair
