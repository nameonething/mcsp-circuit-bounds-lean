import McspLean.WeightedQuadElim

/-!
# Interpolation for the quadratic-variety support bound

Every labeling of the empty, singleton and two-coordinate supports is the
restriction of an actual repository `QuadPoly`. Consequently, arbitrarily
selected vector-valued lifts over this domain can be interpolated by one
quadratic per output coordinate. Extra tag coordinates used to present the
domain algebraically can be ignored by these interpolants.

For the simpler two-block grid, the domain equations below also characterize
the empty-or-singleton support of each block. The dense-coset argument, the
field-tag equations for the larger grid and the final count are paper proofs.
-/

namespace McspLean.CubicSupport

/-- The three possible support sizes, with an increasing pair of indices. -/
inductive Grid (n : Nat) where
  | empty
  | single (i : Fin n)
  | pair (i j : Fin n) (ordered : i.val < j.val)

/-- The actual input bit string associated with a grid row. -/
def Grid.bits {n : Nat} : Grid n → Fin n → Bool
  | .empty => fun _ => false
  | .single i => fun t => t == i
  | .pair i j _ => fun t => (t == i) ^^ (t == j)

private def Grid.sum {n : Nat} (r : Grid n) (f : Fin n → Bool) : Bool :=
  match r with
  | .empty => false
  | .single i => f i
  | .pair i j _ => f i ^^ f j

private theorem mask_comm {n : Nat} (f g : Fin n → Bool) : xorMask f g = xorMask g f := by
  unfold xorMask
  apply congrArg (listXor (List.finRange n))
  funext i
  cases f i <;> cases g i <;> rfl

private theorem mask_grid {n : Nat} (r : Grid n) (f : Fin n → Bool) :
    xorMask r.bits f = r.sum f := by
  cases r with
  | empty => exact xorMask_zero f
  | single i => exact xorMask_single i f
  | pair i j h => simp only [Grid.bits, Grid.sum, xorMask_xor_mask, xorMask_single]

private theorem eval_with_masks {n : Nat} (p : QuadPoly n) (x : Fin n → Bool) :
    p.eval x = ((p.constBit ^^ xorMask x p.lin) ^^
      xorMask x (fun i => xorMask x (p.quad i))) := by
  unfold QuadPoly.eval
  rw [mask_comm p.lin x]
  apply congrArg (fun b => (p.constBit ^^ xorMask x p.lin) ^^ b)
  unfold xorMask
  apply congrArg (listXor (List.finRange n))
  funext i
  cases hi : x i with
  | false => simp [listXor_false]
  | true =>
    simp only [Bool.true_and, ite_true]
    apply congrArg (listXor (List.finRange n))
    funext j
    cases p.quad i j <;> cases x j <;> rfl

private theorem eval_grid {n : Nat} (p : QuadPoly n) (r : Grid n) :
    p.eval r.bits = ((p.constBit ^^ r.sum p.lin) ^^ r.sum (fun i => r.sum (p.quad i))) := by
  rw [eval_with_masks]
  simp only [mask_grid]

/-- Coefficients recovered from the values on sets of size at most two. -/
def interpolate {n : Nat} (label : Grid n → Bool) : QuadPoly n where
  constBit := label .empty
  lin i := label (.single i) ^^ label .empty
  quad i j := if h : i.val < j.val then
    ((label (.pair i j h) ^^ label (.single i)) ^^ label (.single j)) ^^ label .empty
    else false

theorem interpolate_correct {n : Nat} (label : Grid n → Bool) (r : Grid n) :
    (interpolate label).eval r.bits = label r := by
  rw [eval_grid]
  cases r with
  | empty => simp [interpolate, Grid.sum]
  | single i =>
    simp only [interpolate, Grid.sum, Nat.lt_irrefl, ↓reduceDIte]
    cases label .empty <;> cases label (.single i) <;> rfl
  | pair i j hij =>
    have hji : ¬ j.val < i.val := by omega
    simp only [interpolate, Grid.sum, Nat.lt_irrefl, ↓reduceDIte, hij, hji]
    cases label .empty <;> cases label (.single i) <;> cases label (.single j) <;>
      cases label (.pair i j hij) <;> rfl

/-- Distinct tagged supports represent distinct full input strings. -/
theorem grid_bits_injective {n : Nat} {r s : Grid n} (hsame : r.bits = s.bits) : r = s := by
  classical
  let label := fun t : Grid n => decide (t = s)
  have hlabel : label r = label s := by
    rw [← interpolate_correct label r, ← interpolate_correct label s, hsame]
  simpa [label] using hlabel

/-- Each chosen lift coordinate is an ordinary quadratic on the same Boolean
    inputs. The number of lift coordinates and their labels are arbitrary. -/
theorem chosen_lifts_extend {n k : Nat} (lift : Grid n → Fin k → Bool) :
    ∃ polys : Fin k → QuadPoly n, ∀ r i, (polys i).eval r.bits = lift r i :=
  ⟨fun i => interpolate (fun r => lift r i), fun r i => interpolate_correct (fun s => lift s i) r⟩

private def sumPolys {m : Nat} {α : Type} (ids : List α) (f : α → QuadPoly m) : QuadPoly m :=
  ids.foldr (fun i tail => (f i).xor tail) (QuadPoly.const false)

private theorem eval_sumPolys {m : Nat} {α : Type} (ids : List α) (f : α → QuadPoly m)
    (z : Fin m → Bool) :
    (sumPolys ids f).eval z = listXor ids (fun i => (f i).eval z) := by
  induction ids with
  | nil => exact QuadPoly.eval_const false z
  | cons a rest ih =>
    change ((f a).xor (sumPolys rest f)).eval z = _
    rw [QuadPoly.eval_xor, ih, listXor_cons]

/-- Substitute arbitrary affine forms for the inputs of a quadratic. -/
def pullAffine {n m : Nat} (p : QuadPoly n) (coords : Fin n → AffForm m) : QuadPoly m :=
  let lin := sumPolys (List.finRange n) (fun i => QuadPoly.scale (p.lin i) (.ofAff (coords i)))
  let quad := sumPolys (List.finRange n) (fun i => sumPolys (List.finRange n) (fun j =>
    QuadPoly.scale (p.quad i j) (.andAff (coords i) (coords j))))
  ((QuadPoly.const p.constBit).xor lin).xor quad

theorem eval_pullAffine {n m : Nat} (p : QuadPoly n) (coords : Fin n → AffForm m)
    (z : Fin m → Bool) : (pullAffine p coords).eval z = p.eval (fun i => (coords i).eval z) := by
  have hand (b t : Bool) : (b && t) = (if b then t else false) := by cases b <;> rfl
  simp only [pullAffine, QuadPoly.eval_xor, QuadPoly.eval_const, eval_sumPolys, QuadPoly.eval_scale,
    QuadPoly.eval_ofAff, QuadPoly.eval_andAff]
  simp only [QuadPoly.eval, xorMask, hand]

/-- On inputs whose projected base coordinates form a grid row, these `k`
    actual repository equations select exactly its chosen lift. Coordinates
    of the ambient input invisible to both projections remain unrestricted. -/
theorem chosen_graph_variety {n k m : Nat} (base : Fin n → AffForm m)
    (output : Fin k → AffForm m) (lift : Grid n → Fin k → Bool) :
    ∃ ps : List (QuadPoly m), ps.length = k ∧
      ∀ (z : Fin m → Bool) (r : Grid n), (∀ j, (base j).eval z = r.bits j) →
        (inVariety ps z = true ↔ ∀ i, (output i).eval z = lift r i) := by
  let eqs := fun i => (QuadPoly.ofAff (output i)).xor
    (pullAffine (interpolate (fun s => lift s i)) base)
  refine ⟨(List.finRange k).map eqs, by simp, ?_⟩
  intro z r hbase
  have heq : (fun j => (base j).eval z) = r.bits := funext hbase
  have hvalue (i : Fin k) : (eqs i).eval z = ((output i).eval z ^^ lift r i) := by
    simp only [eqs, QuadPoly.eval_xor, QuadPoly.eval_ofAff, eval_pullAffine, heq, interpolate_correct]
  have hzero (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
  simp [inVariety, List.all_eq_true, hvalue, hzero]

/-- The forbidden products in a block, evaluated after any affine projection.
    Zero equations on the diagonal permit a single uniform indexing scheme. -/
def blockEquations {u m : Nat} (coords : Fin u → AffForm m) : List (QuadPoly m) :=
  (List.finRange u).flatMap fun i => (List.finRange u).map fun j =>
    if i = j then .const false else .andAff (coords i) (coords j)

private theorem block_pair_condition {u m : Nat} (coords : Fin u → AffForm m)
    (z : Fin m → Bool) :
    inVariety (blockEquations coords) z = true ↔
      ∀ i j, i ≠ j → ¬ ((coords i).eval z = true ∧ (coords j).eval z = true) := by
  have hsingle (i j : Fin u) :
      (if i = j then QuadPoly.const false else QuadPoly.andAff (coords i) (coords j)).eval z = false ↔
      (i ≠ j → ¬ ((coords i).eval z = true ∧ (coords j).eval z = true)) := by
    by_cases heq : i = j
    · simp [heq, QuadPoly.eval_const]
    · simp only [heq, ↓reduceIte, QuadPoly.eval_andAff]
      cases (coords i).eval z <;> cases (coords j).eval z <;> simp [heq]
  simp [blockEquations, inVariety, List.all_eq_true, hsingle]

def oneHotBits {u : Nat} : Option (Fin u) → Fin u → Bool
  | none, _ => false
  | some i, j => j == i

/-- The block equations cut out exactly the all-zero and unit-vector rows. -/
theorem block_domain {u m : Nat} (coords : Fin u → AffForm m) (z : Fin m → Bool) :
    inVariety (blockEquations coords) z = true ↔
      ∃ a : Option (Fin u), ∀ i, (coords i).eval z = oneHotBits a i := by
  rw [block_pair_condition]
  constructor
  · intro hp
    by_cases hex : ∃ i, (coords i).eval z = true
    · obtain ⟨i, hi⟩ := hex
      refine ⟨some i, fun j => ?_⟩
      by_cases heq : j = i
      · simpa [heq, oneHotBits] using hi
      · have hfalse := Bool.eq_false_iff.mpr (fun h => hp j i heq ⟨h, hi⟩)
        have hb : (j == i) = false := by simp [heq]
        simpa only [oneHotBits, hb] using hfalse
    · exact ⟨none, fun j => Bool.eq_false_iff.mpr (fun h => hex ⟨j, h⟩)⟩
  · rintro ⟨a, ha⟩ i j hne ⟨hi, hj⟩
    rw [ha i] at hi
    rw [ha j] at hj
    cases a with
    | none => contradiction
    | some k =>
      have hik : i = k := by simpa [oneHotBits] using hi
      have hjk : j = k := by simpa [oneHotBits] using hj
      exact hne (hik.trans hjk.symm)

/-- Simultaneous empty-or-singleton support in two independent blocks. -/
theorem two_block_domain {u v m : Nat} (left : Fin u → AffForm m) (right : Fin v → AffForm m)
    (z : Fin m → Bool) :
    inVariety (blockEquations left ++ blockEquations right) z = true ↔
      (∃ a : Option (Fin u), ∀ i, (left i).eval z = oneHotBits a i) ∧
      (∃ b : Option (Fin v), ∀ j, (right j).eval z = oneHotBits b j) := by
  rw [← block_domain left z, ← block_domain right z]
  simp [inVariety]

end McspLean.CubicSupport
