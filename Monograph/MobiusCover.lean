import Monograph.MobiusLadder

/-! Exact vertex and rectangle covers of the same numbered 32-vertex graph. -/
namespace Monograph.MobiusLadder

open McspLean.TaggedRectangles

private def side (i : Fin 16) (b : Bool) : Fin 32 :=
  ⟨2*i.val + (if b then 1 else 0), by have h := i.isLt; split <;> omega⟩

private def next (i : Fin 16) : Fin 16 := ⟨(i.val+1)%16, Nat.mod_lt _ (by decide)⟩
private def rim (i : Fin 16) (b : Bool) : Fin 48 := ⟨(side i b).val, by have h := (side i b).isLt; omega⟩

private theorem side_unique : ∀ (i j : Fin 16) (b c : Bool), side i b = side j c → i=j ∧ b=c := by decide
private theorem pairs : ∀ i, graph.left (rim i false) = side i false ∧
    graph.right (rim i false) = side i true := by decide
private theorem gaps : ∀ i, graph.left (rim i true) = side i true ∧
    graph.right (rim i true) = side (next i) false := by decide

private theorem incident {vs : List (Fin 32)} (h : graph.VertexCover vs) (e : Fin 48) :
    graph.left e ∈ vs ∨ graph.right e ∈ vs := by
  obtain ⟨v, hv, rfl | rfl⟩ := h e
  · exact Or.inl hv
  · exact Or.inr hv

private def walk (i : Fin 16) : Nat → Fin 16
  | 0 => i
  | n+1 => next (walk i n)

theorem cover_size_ge_17 {vs : List (Fin 32)} (cover : graph.VertexCover vs) :
    17 ≤ vs.length := by
  apply Nat.le_of_not_gt
  intro small
  have member (i : Fin 16) : side i false ∈ vs ∨ side i true ∈ vs := by
    simpa only [(pairs i).1, (pairs i).2] using incident cover (rim i false)
  let bit (i : Fin 16) : Bool := decide (side i false ∉ vs)
  let pick (i : Fin 16) := side i (bit i)
  let reps := (List.finRange 16).map pick
  have nd : reps.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 16).imp
    (fun ne eq => ne ((side_unique _ _ _ _ eq).1)))
  have sub : reps ⊆ vs := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    by_cases h : side i false ∈ vs
    · simp [pick, bit, h]
    · simpa [pick, bit, h] using (member i).resolve_left h
  have full : vs ⊆ reps := by
    intro v hv
    apply Classical.byContradiction
    intro absent
    have larger := (List.nodup_cons.mpr ⟨absent, nd⟩).length_le_of_subset
      (show v :: reps ⊆ vs from fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq ▸ hv) (fun h => sub h))
    simp [reps] at larger
    omega
  have picked (i : Fin 16) (b : Bool) (h : side i b ∈ vs) : bit i = b := by
    obtain ⟨j, _, hj⟩ := List.mem_map.mp (full h)
    have u := side_unique j i (bit j) b hj
    obtain ⟨rfl, eq⟩ := u
    exact eq
  have step (i : Fin 16) (off : bit i = false) : bit (next i) = false := by
    have h := incident cover (rim i true)
    rw [(gaps i).1, (gaps i).2] at h
    rcases h with h | h
    · have impossible := picked i true h
      simp [off] at impossible
    · exact picked _ _ h
  have reach (i : Fin 16) (off : bit i = false) (n : Nat) : bit (walk i n) = false := by
    induction n with
    | zero => exact off
    | succ n ih => exact step (walk i n) ih
  have evenEdge : side 0 false ∈ vs ∨ side 8 false ∈ vs := incident cover 32
  have either := evenEdge.elim (picked 0 false) (fun h => reach 8 (picked 8 false h) 8)
  have atEight : bit 8 = false := reach 0 either 8
  have oddEdge : side 0 true ∈ vs ∨ side 8 true ∈ vs := incident cover 33
  rcases oddEdge with h | h
  · have := picked 0 true h
    simp [either] at this
  · have := picked 8 true h
    simp [atEight] at this

private def cover17 : List (Fin 32) := [1,3,5,7,9,11,13,15,16,18,20,22,24,26,28,30,31]

private theorem covers17 : graph.VertexCover cover17 := by
  have checks : ∀ e, graph.left e ∈ cover17 ∨ graph.right e ∈ cover17 := by decide
  intro e
  rcases checks e with h | h
  · exact ⟨_, h, Or.inl rfl⟩
  · exact ⟨_, h, Or.inr rfl⟩

theorem vertex_cover_exact (budget : Nat) :
    (∃ vs, graph.VertexCover vs ∧ vs.length ≤ budget) ↔ 17 ≤ budget := by
  constructor
  · rintro ⟨vs, cover, within⟩
    exact Nat.le_trans (cover_size_ge_17 cover) within
  · intro within
    exact ⟨cover17, covers17, within⟩

private def neighbors (a b : Fin 32) : Prop :=
  (a.val+1)%32 = b.val ∨ (b.val+1)%32 = a.val ∨ (a.val+16)%32 = b.val

private theorem adjacent_neighbors {a b : Fin 32} (h : graph.Adj a b) : neighbors a b := by
  have edges : ∀ e, neighbors (graph.left e) (graph.right e) ∧
      neighbors (graph.right e) (graph.left e) := by unfold neighbors; decide
  obtain ⟨ne, e, ea, eb⟩ := h
  rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
  · exact False.elim (ne rfl)
  · exact (edges e).1
  · exact (edges e).2
  · exact False.elim (ne rfl)

theorem triangle_free : graph.TriangleFree := by
  have check : ∀ a b c, neighbors a b → neighbors b c → ¬ neighbors c a := by
    unfold neighbors
    decide
  exact fun a b c ab bc ca => check a b c (adjacent_neighbors ab) (adjacent_neighbors bc) (adjacent_neighbors ca)

theorem rectangle_cover_exact (budget : Nat) :
    (∃ rs, graph.RectangleCover rs ∧ rs.length ≤ budget) ↔ 65 ≤ budget := by
  rw [graph.rectangleCover_iff triangle_free (List.finRange 48) (List.nodup_finRange 48) List.mem_finRange]
  simp only [List.length_finRange]
  constructor
  · rintro ⟨vs, cover, bound⟩
    have := cover_size_ge_17 cover
    omega
  · intro bound
    exact ⟨cover17, covers17, bound⟩

/-- The rectangle-derived budget 48+16 accepts this ordinary circuit instance.
A circuit budget of 12 rejects every implementation of the same total table. -/
theorem cutoff_checkpoint :
    (¬ ∃ vs, graph.VertexCover vs ∧ vs.length ≤ 16) ∧
    (¬ ∃ rs, graph.RectangleCover rs ∧ rs.length ≤ 64) ∧
    McspLean.Circuit.SizeLe table 64 ∧ ¬ McspLean.Circuit.SizeLe table 12 := by
  refine ⟨fun h => (by decide : ¬ 17 ≤ 16) ((vertex_cover_exact 16).mp h),
    fun h => (by decide : ¬ 65 ≤ 64) ((rectangle_cover_exact 64).mp h), ?_, ?_⟩
  · obtain ⟨g, hg, c, hc⟩ := size_le_52
    exact ⟨g, by omega, c, hc⟩
  · rintro ⟨g, hg, c, hc⟩
    have bound := size_ge_13 g c hc
    omega

end Monograph.MobiusLadder
