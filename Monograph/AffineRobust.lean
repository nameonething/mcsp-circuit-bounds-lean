import McspLean.WeightedQuadElim
import McspLean.SharpR0Boundary

/-!
# Edit distance from a constant affine restriction

Every dimension-`d` affine disperser disagrees with a function constant on
an embedded `d+r` flat on at least `2^r` distinct global rows. A separate
corollary composes this with a stated constant-flat hypothesis for small
circuits, in the form arising from the proof of Theorem 4.1 in revision 1
of ECCC TR26-260. This file proves the composition and the distance statement.
-/

namespace McspLean.AffineRobust

private def slice (d r : Nat) (tag : Fin r → Bool) : AffineEmb d (d+r) where
  eval := fun x => Fin.addCases x tag
  affine := fun x y z i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]
      cases tag j <;> rfl
  inj := fun x y h => by
    funext i
    simpa only [Fin.addCases_left] using congrFun h (Fin.castAdd r i)

private theorem slice_tag_eq {d r : Nat} {a b : Fin r → Bool} {x y : Fin d → Bool}
    (heq : (slice d r a).eval x = (slice d r b).eval y) : a = b := by
  funext i
  simpa only [slice, Fin.addCases_right] using congrFun heq (Fin.natAdd d i)

/-- A constant on the given flat incurs an edit on each disjoint tagged slice. -/
theorem distance_of_constant_flat {n d r : Nat} {f g : (Fin n → Bool) → Bool}
    (hf : AffineDisperser d f) (flat : AffineEmb (d+r) n) (color : Bool)
    (mono : ∀ x, g (flat.eval x) = color) : 2^r ≤ funcHammingDist f g := by
  classical
  have opposite (tag : Fin r → Bool) :
      ∃ x, f (flat.eval ((slice d r tag).eval x)) ≠ color := by
    obtain ⟨x, y, hxy⟩ := hf ((slice d r tag).comp flat)
    by_cases hx : f (flat.eval ((slice d r tag).eval x)) = color
    · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  let pick (t : Fin r → Bool) := Classical.choose (opposite t)
  let point (t : Fin r → Bool) := flat.eval ((slice d r t).eval (pick t))
  have pinj : ∀ a b, point a = point b → a = b :=
    fun _ _ h => slice_tag_eq (flat.inj _ _ h)
  have hn : ((allAssignments r).map point).Nodup :=
    List.pairwise_map.mpr ((nodup_allAssignments r).imp (fun hne he => hne (pinj _ _ he)))
  have hs : (allAssignments r).map point ⊆
      (allAssignments n).filter (fun x => f x != g x) := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
    apply List.mem_filter.mpr
    refine ⟨mem_allAssignments n _, ?_⟩
    have hd : f (point t) ≠ g (point t) := by
      rw [show g (point t) = color from mono _]
      exact Classical.choose_spec (opposite t)
    simpa using hd
  simpa only [funcHammingDist, List.length_map, allAssignments_length] using
    hn.length_le_of_subset hs

/-- Fewer than `2^r` changed global rows preserve dispersal at dimension `d+r`. -/
theorem disperser_under_edits {n d r : Nat} {f g : (Fin n → Bool) → Bool}
    (hf : AffineDisperser d f) (hdist : funcHammingDist f g < 2^r) :
    AffineDisperser (d+r) g := by
  intro flat
  apply Classical.byContradiction
  intro hc
  let zero : Fin (d+r) → Bool := fun _ => false
  have mono (x : Fin (d+r) → Bool) : g (flat.eval x) = g (flat.eval zero) := by
    apply Classical.byContradiction
    intro hne
    exact hc ⟨x, zero, hne⟩
  exact (Nat.not_le_of_lt hdist) (distance_of_constant_flat hf flat _ mono)

/-- Unconditional composition with the affine circuit bound in the pinned repository. -/
theorem size_bound_from_repo {n d r : Nat} {f g : (Fin n → Bool) → Bool}
    (hdim : d+r ≤ n) (hf : AffineDisperser d f) (hdist : funcHammingDist f g < 2^r) :
    Circuit.SizeGe g (3*n + 1 - 4*(d+r)) :=
  theorem_affine_disperser_3n_sizeGe hdim (disperser_under_edits hf hdist)

/-- Explicit structural premise: every circuit below the specified gate count
    has a constant affine restriction of dimension *at least* `k`. -/
def ConstantFlatForSmallCircuits (n k : Nat) : Prop :=
  ∀ s (c : Circuit n s), s + 10*k < 4*n →
    ∃ m, k ≤ m ∧ ∃ (flat : AffineEmb m n) (color : Bool), ∀ x, c.eval (flat.eval x) = color

/-- Every circuit covered by the external constant-flat premise incurs at least
    `2^r` errors against the center. This statement assumes the premise as an argument. -/
theorem circuit_distance_of_constant_flats {n d r s : Nat} {f : (Fin n → Bool) → Bool}
    (small : ConstantFlatForSmallCircuits n (d+r)) (hf : AffineDisperser d f)
    (c : Circuit n s) (hs : s + 10*(d+r) < 4*n) : 2^r ≤ funcHammingDist f c.eval := by
  obtain ⟨m, hdim, flat, color, mono⟩ := small s c hs
  exact distance_of_constant_flat hf ((stdPrefixEmb hdim).comp flat) color
    (fun x => mono ((stdPrefixEmb hdim).eval x))

/-- Conditional `4n-10(d+r)` bound for the entire open ball around the center. -/
theorem size_bound_of_constant_flats {n d r : Nat} {f g : (Fin n → Bool) → Bool}
    (small : ConstantFlatForSmallCircuits n (d+r)) (hf : AffineDisperser d f)
    (hdist : funcHammingDist f g < 2^r) : Circuit.SizeGe g (4*n - 10*(d+r)) := by
  intro s c hcomp
  apply Classical.byContradiction
  intro hsmall
  have hd := circuit_distance_of_constant_flats small hf c (by omega)
  have heq : c.eval = g := funext hcomp
  rw [heq] at hd
  omega

/-- Absolute minimum frequency of either color on an embedded affine `k`-flat. -/
def BothColorsOnFlats {n : Nat} (k amount : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (flat : AffineEmb k n) (b : Bool),
    amount ≤ ((allAssignments k).filter (fun x => f (flat.eval x) == b)).length

/-- Density information for an affine extractor directly converts into global
    Hamming distance against any function constant on one allowed flat. -/
theorem distance_from_color_count {n k amount : Nat} {f g : (Fin n → Bool) → Bool}
    (balanced : BothColorsOnFlats k amount f) (flat : AffineEmb k n) (color : Bool)
    (mono : ∀ x, g (flat.eval x) = color) : amount ≤ funcHammingDist f g := by
  let opposite := (allAssignments k).filter (fun x => f (flat.eval x) == !color)
  have hinj : (opposite.map flat.eval).Nodup :=
    List.pairwise_map.mpr ((List.filter_sublist.nodup (nodup_allAssignments k)).imp
      (fun hne he => hne (flat.inj _ _ he)))
  have hsub : opposite.map flat.eval ⊆ (allAssignments n).filter (fun x => f x != g x) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have hfx := beq_iff_eq.mp (List.mem_filter.mp hx).2
    apply List.mem_filter.mpr
    exact ⟨mem_allAssignments n _, by simp only [hfx, mono]; cases color <;> rfl⟩
  have hlen := hinj.length_le_of_subset hsub
  rw [List.length_map] at hlen
  exact Nat.le_trans (balanced flat (!color)) hlen

/-- If a small circuit always supplies a constant flat, an extractor with a
    known color count certifies the whole open ball of that radius. -/
theorem size_bound_from_color_count {n k amount : Nat} {f g : (Fin n → Bool) → Bool}
    (small : ConstantFlatForSmallCircuits n k) (balanced : BothColorsOnFlats k amount f)
    (hdist : funcHammingDist f g < amount) : Circuit.SizeGe g (4*n - 10*k) := by
  intro s c hcomp
  apply Classical.byContradiction
  intro hsmall
  obtain ⟨m, hdim, flat, color, mono⟩ := small s c (by omega)
  have hd := distance_from_color_count (g := g) balanced ((stdPrefixEmb hdim).comp flat) color
    (fun x => (hcomp _).symm.trans (mono ((stdPrefixEmb hdim).eval x)))
  omega

/-- Each disjoint constant flat contributes its own distinct disagreement
    addresses, even when the flat directions and their constant colors vary. -/
theorem distance_from_disjoint_constant_flats {α : Type} {n k amount : Nat}
    {f g : (Fin n → Bool) → Bool} (balanced : BothColorsOnFlats k amount f)
    (tags : List α) (unique : tags.Nodup) (flat : α → AffineEmb k n) (color : α → Bool)
    (mono : ∀ t x, g ((flat t).eval x) = color t)
    (separate : ∀ a b x y, (flat a).eval x = (flat b).eval y → a = b) :
    amount * tags.length ≤ funcHammingDist f g := by
  let opposite (t : α) := (allAssignments k).filter (fun x => f ((flat t).eval x) == !(color t))
  let marked (t : α) := (opposite t).map (flat t).eval
  have localSize (t : α) : amount ≤ (marked t).length := by
    simpa only [marked, opposite, List.length_map] using balanced (flat t) (!(color t))
  have localUnique (t : α) : (marked t).Nodup :=
    List.pairwise_map.mpr ((List.filter_sublist.nodup (nodup_allAssignments k)).imp
      (fun hn he => hn ((flat t).inj _ _ he)))
  have totalUnique : (tags.flatMap marked).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a _ => localUnique a, unique.imp ?_⟩
    intro a b hne x hx y hy heq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact hne (separate a b i j heq)
  have totalSize (ts : List α) : amount * ts.length ≤ (ts.flatMap marked).length := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.length_cons, Nat.mul_succ, List.flatMap_cons, List.length_append]
      have := localSize t
      omega
  have hs : tags.flatMap marked ⊆ (allAssignments n).filter (fun x => f x != g x) := by
    intro z hz
    obtain ⟨t, _, hm⟩ := List.mem_flatMap.mp hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have hf := beq_iff_eq.mp (List.mem_filter.mp hi).2
    apply List.mem_filter.mpr
    exact ⟨mem_allAssignments n _, by simp only [hf, mono]; cases color t <;> rfl⟩
  exact Nat.le_trans (totalSize tags) (totalUnique.length_le_of_subset hs)

end McspLean.AffineRobust
