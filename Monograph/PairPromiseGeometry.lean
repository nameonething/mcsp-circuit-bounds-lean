import McspLean.WeightedQuadElim

namespace McspLean.PairPromiseGeometry

private theorem missing_corner_bits :
    ∀ a b xi xj yi yj zi zj : Bool,
      xi = a → yj = b →
      ¬ (xi = a ∧ xj = b) → ¬ (yi = a ∧ yj = b) → ¬ (zi = a ∧ zj = b) →
      ¬ (((xi ^^ yi) ^^ zi) = a ∧ ((xj ^^ yj) ^^ zj) = b) →
      (zi ^^ zj) = !(a ^^ b) := by decide

/-- On any affine flat avoiding one of the four pairs of bits, one coordinate
avoids its forbidden value throughout, or the two coordinates have fixed parity. -/
theorem missing_corner_classification {d n : Nat} (φ : AffineEmb d n)
    (i j : Fin n) (a b : Bool)
    (h : ∀ x, ¬ (φ.eval x i = a ∧ φ.eval x j = b)) :
    (∀ x, φ.eval x i ≠ a) ∨ (∀ x, φ.eval x j ≠ b) ∨
      ∀ x, (φ.eval x i ^^ φ.eval x j) = !(a ^^ b) := by
  classical
  by_cases hi : ∃ x, φ.eval x i = a
  · obtain ⟨x, hx⟩ := hi
    by_cases hj : ∃ y, φ.eval y j = b
    · obtain ⟨y, hy⟩ := hj
      right
      right
      intro z
      have ht := h (fun l => (x l ^^ y l) ^^ z l)
      rw [φ.affine x y z i, φ.affine x y z j] at ht
      exact missing_corner_bits _ _ _ _ _ _ _ _ hx hy (h x) (h y) (h z) ht
    · exact Or.inr (Or.inl (fun y hy => hj ⟨y, hy⟩))
  · exact Or.inl (fun x hx => hi ⟨x, hx⟩)

/-- An exact criterion using the repository's affine-embedding semantics. -/
theorem missing_corner_iff {d n : Nat} (φ : AffineEmb d n)
    (i j : Fin n) (a b : Bool) :
    (∀ x, ¬ (φ.eval x i = a ∧ φ.eval x j = b)) ↔
    (∀ x, φ.eval x i ≠ a) ∨ (∀ x, φ.eval x j ≠ b) ∨
      ∀ x, (φ.eval x i ^^ φ.eval x j) = !(a ^^ b) := by
  constructor
  · exact missing_corner_classification φ i j a b
  · rintro (hi | hj | hp) x ⟨hxi, hxj⟩
    · exact hi x hxi
    · exact hj x hxj
    · have bad := hp x
      rw [hxi, hxj] at bad
      cases a <;> cases b <;> contradiction

/-- A star is compatible on a flat with nonconstant central coordinate exactly
when each leaf either avoids its own forbidden value or is forced to be the
appropriate literal of the central coordinate. The signs may vary by edge. -/
theorem varying_center_star_iff {d n r : Nat} (φ : AffineEmb d n)
    (center : Fin n) (leaf : Fin r → Fin n) (a b : Fin r → Bool)
    (hc : ∀ v : Bool, ∃ x, φ.eval x center = v) :
    (∀ j x, ¬ (φ.eval x center = a j ∧ φ.eval x (leaf j) = b j)) ↔
      ∀ j, (∀ x, φ.eval x (leaf j) ≠ b j) ∨
        ∀ x, (φ.eval x center ^^ φ.eval x (leaf j)) = !(a j ^^ b j) := by
  constructor
  · intro h j
    rcases (missing_corner_iff φ center (leaf j) (a j) (b j)).mp (h j) with h0 | h1
    · obtain ⟨x, hx⟩ := hc (a j)
      exact False.elim (h0 x hx)
    · exact h1
  · intro h j
    exact (missing_corner_iff φ center (leaf j) (a j) (b j)).mpr (Or.inr (h j))

private theorem bool_avoid_eq :
    ∀ a u v : Bool, u ≠ a → v ≠ a → u = v := by decide

private theorem xor_left_unique :
    ∀ c u v : Bool, (c ^^ u) = (c ^^ v) → u = v := by decide

private theorem bool_pigeonhole :
    ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide

/-- A binary cube that injects into one bit has dimension at most one. -/
private theorem dimension_le_one {d : Nat} (f : (Fin d → Bool) → Bool)
    (inj : ∀ x y, f x = f y → x = y) : d ≤ 1 := by
  apply Classical.byContradiction
  intro h
  let zero : Fin d → Bool := fun _ => false
  let first : Fin d → Bool := fun i => i.val == 0
  let second : Fin d → Bool := fun i => i.val == 1
  have i0 : 0 < d := by omega
  have i1 : 1 < d := by omega
  rcases bool_pigeonhole (f zero) (f first) (f second) with h1 | h2 | h3
  · have he := congrFun (inj _ _ h1) ⟨0, i0⟩
    contradiction
  · have he := congrFun (inj _ _ h2) ⟨1, i1⟩
    contradiction
  · have he := congrFun (inj _ _ h3) ⟨0, i0⟩
    contradiction

/-- A signed star with variable center has no flat of dimension two, if its
center and leaves account for all the coordinates. -/
theorem varying_center_star_dimension_le_one {d n r : Nat} (φ : AffineEmb d n)
    (center : Fin n) (leaf : Fin r → Fin n) (a b : Fin r → Bool)
    (hc : ∀ v : Bool, ∃ x, φ.eval x center = v)
    (covers : ∀ i, i = center ∨ ∃ j, leaf j = i)
    (h : ∀ j x, ¬ (φ.eval x center = a j ∧ φ.eval x (leaf j) = b j)) : d ≤ 1 := by
  apply dimension_le_one (fun x => φ.eval x center)
  intro x y hxy
  apply φ.inj
  funext i
  rcases covers i with rfl | ⟨j, rfl⟩
  · exact hxy
  · rcases ((varying_center_star_iff φ center leaf a b hc).mp h) j with hv | hp
    · exact bool_avoid_eq _ _ _ (hv x) (hv y)
    · have hx := hp x
      rw [hxy] at hx
      exact xor_left_unique _ _ _ (hx.trans (hp y).symm)

/-- Give each chosen coordinate its own parameter and fix the other coordinates to zero. -/
def freeCoordinates {d n : Nat} (index : Fin n → Option (Fin d)) (slot : Fin d → Fin n)
    (sectionLaw : ∀ j, index (slot j) = some j) : AffineEmb d n where
  eval := fun x i => match index i with | none => false | some j => x j
  affine := by
    intro x y z i
    cases index i <;> rfl
  inj := by
    intro x y h
    funext j
    have hj := congrFun h (slot j)
    simpa only [sectionLaw] using hj

/-- Selecting no two endpoints of an edge constructs a flat inside the graph
promise x_i x_j = 0, including overlapping unsigned pair promises. -/
theorem independent_coordinates_flat {d n : Nat} (edges : Fin n → Fin n → Prop)
    (index : Fin n → Option (Fin d)) (slot : Fin d → Fin n)
    (sectionLaw : ∀ j, index (slot j) = some j)
    (indep : ∀ i j, edges i j → index i = none ∨ index j = none) :
    ∀ x i j, edges i j →
      ¬ ((freeCoordinates index slot sectionLaw).eval x i = true ∧
         (freeCoordinates index slot sectionLaw).eval x j = true) := by
  intro x i j edge
  rcases indep i j edge with hi | hj
  · simp [freeCoordinates, hi]
  · simp [freeCoordinates, hj]

/-- On a permitted graph promise, d ignored independent free coordinates contradict
that the original function is a d-dimensional affine disperser. This uses the
repository predicate directly and a semantic hypothesis about the surviving output. -/
theorem ignored_coordinates_conflict {d m n : Nat} {f : (Fin n → Bool) → Bool}
    (hD : AffineDisperser d f) (state : AffineEmb m n) (current : (Fin m → Bool) → Bool)
    (edges : Fin m → Fin m → Prop)
    (valid : ∀ y, (∀ i j, edges i j → ¬ (y i = true ∧ y j = true)) →
      f (state.eval y) = current y)
    (index : Fin m → Option (Fin d)) (slot : Fin d → Fin m)
    (sectionLaw : ∀ j, index (slot j) = some j)
    (indep : ∀ i j, edges i j → index i = none ∨ index j = none)
    (ignored : ∀ u v, (∀ i, index i = none → u i = v i) → current u = current v) :
    False := by
  let emb := freeCoordinates index slot sectionLaw
  obtain ⟨x, y, hxy⟩ := hD (emb.comp state)
  have hx := valid (emb.eval x) (independent_coordinates_flat edges index slot sectionLaw indep x)
  have hy := valid (emb.eval y) (independent_coordinates_flat edges index slot sectionLaw indep y)
  apply hxy
  change f (state.eval (emb.eval x)) = f (state.eval (emb.eval y))
  rw [hx, hy]
  apply ignored
  intro i hi
  simp [emb, freeCoordinates, hi]

/-- At least three bottom gates with compatible absorbing values earn at least
one extra gate deletion if every one has a child and child fan-in is two.
The integer hypothesis is the incidence bound on the number of their children.
This is the gate arithmetic; the paper note justifies the graph hypotheses. -/
theorem compatible_gate_surplus {gates children : Nat}
    (hmin : 3 ≤ gates) (hfanin : gates ≤ 2 * children) :
    5 ≤ gates + children := by omega

/-- Two ambient wires are permitted to describe the same original coordinate
when there are no equations. The old semantically represented linear layer
therefore does not by itself specify a basis of independent live parameters. -/
def duplicateWires : SemiCircuit 1 2 0 0 where
  wires := fun _ => AffForm.var 0
  es := Fin.elim0
  core := { gates := fun j => Fin.elim0 j, out := .const false }
  indep := fun _ _ j => Fin.elim0 j

theorem duplicateWires_valid : duplicateWires.ValidOn [] (fun _ => false) := by
  exact ⟨fun _ _ j => Fin.elim0 j, fun _ _ => rfl⟩

theorem duplicateWires_netV_and_missing_point :
    duplicateWires.netV = 2 ∧
      ¬ ∃ x, (duplicateWires.wires 0).eval x = false ∧
             (duplicateWires.wires 1).eval x = true := by
  refine ⟨rfl, ?_⟩
  rintro ⟨x, h0, h1⟩
  exact Bool.noConfusion (h0.symm.trans h1)

end McspLean.PairPromiseGeometry

#print axioms McspLean.PairPromiseGeometry.missing_corner_iff
#print axioms McspLean.PairPromiseGeometry.varying_center_star_iff
#print axioms McspLean.PairPromiseGeometry.varying_center_star_dimension_le_one
#print axioms McspLean.PairPromiseGeometry.independent_coordinates_flat
#print axioms McspLean.PairPromiseGeometry.ignored_coordinates_conflict
#print axioms McspLean.PairPromiseGeometry.compatible_gate_surplus
#print axioms McspLean.PairPromiseGeometry.duplicateWires_valid
#print axioms McspLean.PairPromiseGeometry.duplicateWires_netV_and_missing_point
