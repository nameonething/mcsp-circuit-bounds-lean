/-!
# Rectangle covers of a tagged edge-incidence table

Rows and columns carry a tag and an edge name.  The four blocks are
(I ∨ A, I; A, I), where A relates distinct edges with a common endpoint.
Rectangle costs count Cartesian products of arbitrary row and column sets.
-/

namespace McspLean.TaggedRectangles

/-- An edge-labelled undirected graph. The proof also allows parallel edges. -/
structure Graph (E V : Type) where
  left : E → V
  right : E → V
  loopless : ∀ e, left e ≠ right e

namespace Graph

variable {E V : Type} (G : Graph E V)

def HasEnd (e : E) (v : V) : Prop := v = G.left e ∨ v = G.right e

def Meets (e f : E) : Prop := ∃ v, G.HasEnd e v ∧ G.HasEnd f v

def Adj (u v : V) : Prop := u ≠ v ∧ ∃ e, G.HasEnd e u ∧ G.HasEnd e v

def TriangleFree : Prop := ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False

def VertexCover (vs : List V) : Prop := ∀ e, ∃ v ∈ vs, G.HasEnd e v

/-- In the order false, true, the lower-left block has no diagonal. -/
def Entry (x y : Bool × E) : Prop :=
  if y.1 then x.2 = y.2
  else if x.1 then x.2 ≠ y.2 ∧ G.Meets x.2 y.2
  else x.2 = y.2 ∨ (x.2 ≠ y.2 ∧ G.Meets x.2 y.2)

/-- A nonempty pairwise-intersecting edge family in a triangle-free graph is a star. -/
theorem common_endpoint (ht : G.TriangleFree) {P : E → Prop} (hne : ∃ e, P e)
    (hp : ∀ e f, P e → P f → G.Meets e f) : ∃ v, ∀ e, P e → G.HasEnd e v := by
  classical
  obtain ⟨e, he⟩ := hne
  by_cases hl : ∀ f, P f → G.HasEnd f (G.left e)
  · exact ⟨_, hl⟩
  by_cases hr : ∀ f, P f → G.HasEnd f (G.right e)
  · exact ⟨_, hr⟩
  simp only [Classical.not_forall] at hl hr
  obtain ⟨f, hf, hfl⟩ := hl
  obtain ⟨g, hg, hgr⟩ := hr
  obtain ⟨u, hu, hfu⟩ := hp e f he hf
  obtain ⟨v, hv, hgv⟩ := hp e g he hg
  obtain ⟨w, hfw, hgw⟩ := hp f g hf hg
  have hfr : G.HasEnd f (G.right e) := by
    rcases hu with h | h <;> subst u
    · exact False.elim (hfl hfu)
    · exact hfu
  have hgl : G.HasEnd g (G.left e) := by
    rcases hv with h | h <;> subst v
    · exact hgv
    · exact False.elim (hgr hgv)
  exact (ht (G.left e) (G.right e) w
    ⟨G.loopless e, e, Or.inl rfl, Or.inr rfl⟩
    ⟨fun h => hgr (h ▸ hgw), f, hfr, hfw⟩
    ⟨fun h => hfl (h ▸ hfw), g, hgw, hgl⟩).elim

end Graph

structure Rectangle (E : Type) where
  rows : Bool × E → Prop
  cols : Bool × E → Prop

def Rectangle.Has {E : Type} (R : Rectangle E) (x y : Bool × E) : Prop := R.rows x ∧ R.cols y

def Graph.Sound {E V : Type} (G : Graph E V) (R : Rectangle E) : Prop :=
  ∀ x y, R.Has x y → G.Entry x y

/-- Covers all positive entries and includes no zero entry. -/
def Rectangle.Covers {E : Type} (table : Bool × E → Bool × E → Prop) (rs : List (Rectangle E)) : Prop :=
  (∀ R ∈ rs, ∀ x y, R.Has x y → table x y) ∧ (∀ x y, table x y → ∃ R ∈ rs, R.Has x y)

def Graph.RectangleCover {E V : Type} (G : Graph E V) : List (Rectangle E) → Prop :=
  Rectangle.Covers G.Entry

namespace Graph

variable {E V : Type} (G : Graph E V)

private def forcedRect (e : E) : Rectangle E where
  rows x := x.2 = e
  cols y := if y.1 then e = y.2 else e ≠ y.2 ∧ G.Meets e y.2

private def starRect (v : V) : Rectangle E where
  rows x := x.1 = false ∧ G.HasEnd x.2 v
  cols y := y.1 = false ∧ G.HasEnd y.2 v

private theorem forced_sound (e : E) : G.Sound (G.forcedRect e) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ ⟨(hi : i = e), hj⟩
  subst i
  cases c <;> cases b <;> simp_all [Entry, forcedRect]

private theorem star_sound (v : V) : G.Sound (G.starRect v) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ ⟨⟨rfl, hi⟩, ⟨rfl, hj⟩⟩
  by_cases h : i = j
  · exact Or.inl h
  · exact Or.inr ⟨h, v, hi, hj⟩

/-- Construct one rectangle per edge and one per cover vertex. -/
theorem rectangles_of_vertexCover (edges : List E) (allEdges : ∀ e, e ∈ edges)
    {vs : List V} (hv : G.VertexCover vs) :
    ∃ rs, G.RectangleCover rs ∧ rs.length = edges.length + vs.length := by
  let rs := edges.map G.forcedRect ++ vs.map G.starRect
  have member (e : E) : G.forcedRect e ∈ rs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨e, allEdges e, rfl⟩)
  refine ⟨rs, ⟨?_, ?_⟩, by simp [rs]⟩
  · intro R hR
    rcases List.mem_append.mp hR with h | h
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact G.forced_sound e
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      exact G.star_sound v
  · rintro ⟨b, i⟩ ⟨c, j⟩ h
    cases c with
    | true => exact ⟨_, member i, rfl, h⟩
    | false =>
      cases b with
      | true => exact ⟨_, member i, rfl, h⟩
      | false =>
        rcases h with hij | hij
        · change i = j at hij
          subst j
          obtain ⟨v, hmem, hinc⟩ := hv i
          exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨v, hmem, rfl⟩),
            ⟨rfl, hinc⟩, ⟨rfl, hinc⟩⟩
        · exact ⟨_, member i, rfl, hij⟩

private def marked (R : Rectangle E) (e : E) := R.Has (true, e) (true, e)
private def diagonal (R : Rectangle E) (e : E) := R.Has (false, e) (false, e)

private theorem marked_unique {R : Rectangle E} (hs : G.Sound R) {e f : E}
    (he : marked R e) (hf : marked R f) : e = f :=
  hs (true, e) (true, f) ⟨he.1, hf.2⟩

private theorem marked_excludes_diagonal {R : Rectangle E} (hs : G.Sound R) {e f : E}
    (he : marked R e) (hf : diagonal R f) : False := by
  have eq : f = e := hs (false, f) (true, e) ⟨hf.1, he.2⟩
  have ne : e ≠ f ∧ G.Meets e f := hs (true, e) (false, f) ⟨he.1, hf.2⟩
  exact ne.1 eq.symm

private theorem diagonal_star (ht : G.TriangleFree) {R : Rectangle E} (hs : G.Sound R)
    (hne : ∃ e, diagonal R e) : ∃ v, ∀ e, diagonal R e → G.HasEnd e v := by
  apply G.common_endpoint ht hne
  intro e f he hf
  rcases hs (false, e) (false, f) ⟨he.1, hf.2⟩ with eq | ⟨_, meet⟩
  · change e = f at eq
    subst f
    exact ⟨_, Or.inl rfl, Or.inl rfl⟩
  · exact meet

/-- Account for a rectangle by a forced edge or a common diagonal endpoint.
A rectangle meeting neither kind of entry can be discarded. -/
private noncomputable def charge (R : Rectangle E) : Option (Sum E V) := by
  classical
  exact if h : ∃ e, marked R e then some (.inl h.choose)
    else if h : ∃ v, ∀ e, diagonal R e → G.HasEnd e v then some (.inr h.choose)
    else none

private theorem charge_marked {R : Rectangle E} (hs : G.Sound R) {e : E} (he : marked R e) :
    G.charge R = some (.inl e) := by
  have h : ∃ f, marked R f := ⟨e, he⟩
  simp [charge, h, G.marked_unique hs h.choose_spec he]

private theorem charge_diagonal (ht : G.TriangleFree) {R : Rectangle E} (hs : G.Sound R)
    {e : E} (he : diagonal R e) :
    ∃ v, G.charge R = some (.inr v) ∧ G.HasEnd e v := by
  have hm : ¬ ∃ f, marked R f := fun ⟨_, hf⟩ => G.marked_excludes_diagonal hs hf he
  have hv := G.diagonal_star ht hs ⟨e, he⟩
  exact ⟨hv.choose, by simp [charge, hm, hv], hv.choose_spec e he⟩

private def takeEdge : Option (Sum E V) → Option E
  | some (.inl e) => some e
  | _ => none

private def takeVertex : Option (Sum E V) → Option V
  | some (.inr v) => some v
  | _ => none

private theorem count_charges (rs : List (Rectangle E)) :
    (rs.filterMap (takeEdge ∘ G.charge)).length +
      (rs.filterMap (takeVertex ∘ G.charge)).length ≤ rs.length := by
  induction rs with
  | nil => simp
  | cons R rs ih =>
    cases h : G.charge R with
    | none => simpa [List.filterMap, Function.comp_def, h, takeEdge, takeVertex] using
        Nat.le_succ_of_le ih
    | some z =>
      cases z <;> simp_all [List.filterMap, Function.comp_def, takeEdge, takeVertex] <;> omega

/-- Recover a cover from arbitrary sound rectangles, accounting for each forced edge. -/
theorem vertexCover_of_rectangles (ht : G.TriangleFree) {edges : List E} (hn : edges.Nodup)
    {rs : List (Rectangle E)} (hr : G.RectangleCover rs) :
    ∃ vs, G.VertexCover vs ∧ edges.length + vs.length ≤ rs.length := by
  let names := rs.filterMap (takeEdge ∘ G.charge)
  let vs := rs.filterMap (takeVertex ∘ G.charge)
  have subset : edges ⊆ names := by
    intro e _
    obtain ⟨R, mem, he⟩ := hr.2 (true, e) (true, e) rfl
    exact List.mem_filterMap.mpr ⟨R, mem, by simp [G.charge_marked (hr.1 R mem) he, takeEdge]⟩
  refine ⟨vs, ?_, Nat.le_trans (Nat.add_le_add_right (hn.length_le_of_subset subset) _)
    (G.count_charges rs)⟩
  intro e
  obtain ⟨R, mem, he⟩ := hr.2 (false, e) (false, e) (Or.inl rfl)
  obtain ⟨v, hv, inc⟩ := G.charge_diagonal ht (hr.1 R mem) he
  exact ⟨v, List.mem_filterMap.mpr ⟨R, mem, by simp [hv, takeVertex]⟩, inc⟩

/-- For every budget, rectangle feasibility is vertex-cover feasibility shifted
by the number of edges. This characterizes the two minima, including budget zero. -/
theorem rectangleCover_iff (ht : G.TriangleFree) (edges : List E) (hn : edges.Nodup)
    (allEdges : ∀ e, e ∈ edges) (budget : Nat) :
    (∃ rs, G.RectangleCover rs ∧ rs.length ≤ budget) ↔
      ∃ vs, G.VertexCover vs ∧ edges.length + vs.length ≤ budget := by
  constructor
  · rintro ⟨rs, hr, hlen⟩
    obtain ⟨vs, hv, h⟩ := G.vertexCover_of_rectangles ht hn hr
    exact ⟨vs, hv, Nat.le_trans h hlen⟩
  · rintro ⟨vs, hv, hlen⟩
    obtain ⟨rs, hr, eq⟩ := G.rectangles_of_vertexCover edges allEdges hv
    exact ⟨rs, hr, eq ▸ hlen⟩

/-- Both minima are attained, with an exact additive gap equal to the edge count. -/
theorem minimum_rectangleCover (ht : G.TriangleFree) (edges : List E) (hn : edges.Nodup)
    (allEdges : ∀ e, e ∈ edges) :
    ∃ vs rs, G.VertexCover vs ∧ (∀ ws, G.VertexCover ws → vs.length ≤ ws.length) ∧
      G.RectangleCover rs ∧ (∀ ts, G.RectangleCover ts → rs.length ≤ ts.length) ∧
      rs.length = edges.length + vs.length := by
  have minimize (n : Nat) : ∀ vs : List V, vs.length = n → G.VertexCover vs →
      ∃ ws, G.VertexCover ws ∧ ∀ us, G.VertexCover us → ws.length ≤ us.length := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro vs hlen hv
      by_cases smaller : ∃ ws, G.VertexCover ws ∧ ws.length < n
      · obtain ⟨ws, hw, lt⟩ := smaller
        exact ih ws.length lt ws rfl hw
      · exact ⟨vs, hv, fun us hu => by
          have : ¬ us.length < n := fun lt => smaller ⟨us, hu, lt⟩
          omega⟩
  have initial : G.VertexCover (edges.map G.left) := fun e =>
    ⟨G.left e, List.mem_map.mpr ⟨e, allEdges e, rfl⟩, Or.inl rfl⟩
  obtain ⟨vs, hv, best⟩ := minimize _ _ rfl initial
  obtain ⟨rs, hr, eq⟩ := G.rectangles_of_vertexCover edges allEdges hv
  refine ⟨vs, rs, hv, best, hr, ?_, eq⟩
  intro ts hs
  obtain ⟨ws, hw, bound⟩ := G.vertexCover_of_rectangles ht hn hs
  have := best ws hw
  omega

/-- A binary address outside the valid name range contributes an all-zero row or column. -/
def paddedEntry {A : Type} (decode : A → Option E) (x y : Bool × A) : Prop :=
  ∃ e f, decode x.2 = some e ∧ decode y.2 = some f ∧ G.Entry (x.1, e) (y.1, f)

/-- Padding or duplicating names preserves all rectangle budgets, provided each
edge has a valid address. In particular this includes zero-padded binary tables. -/
theorem padded_cover_iff {A : Type} (decode : A → Option E) (encode : E → A)
    (valid : ∀ e, decode (encode e) = some e) (budget : Nat) :
    (∃ rs, Rectangle.Covers (G.paddedEntry decode) rs ∧ rs.length ≤ budget) ↔
      ∃ rs, G.RectangleCover rs ∧ rs.length ≤ budget := by
  constructor
  · rintro ⟨rs, hs, hlen⟩
    let restrict (R : Rectangle A) : Rectangle E :=
      ⟨fun x => R.rows (x.1, encode x.2), fun y => R.cols (y.1, encode y.2)⟩
    refine ⟨rs.map restrict, ⟨?_, ?_⟩, by simpa using hlen⟩
    · intro Q hQ x y hxy
      obtain ⟨R, hr, rfl⟩ := List.mem_map.mp hQ
      obtain ⟨e, f, he, hf, h⟩ := hs.1 R hr (x.1, encode x.2) (y.1, encode y.2) hxy
      simp only [valid, Option.some.injEq] at he hf
      simpa [← he, ← hf] using h
    · intro x y h
      obtain ⟨R, hr, hxy⟩ := hs.2 (x.1, encode x.2) (y.1, encode y.2)
        ⟨x.2, y.2, valid _, valid _, h⟩
      exact ⟨_, List.mem_map.mpr ⟨R, hr, rfl⟩, hxy⟩
  · rintro ⟨rs, hs, hlen⟩
    let liftRect (R : Rectangle E) : Rectangle A :=
      ⟨fun x => ∃ e, decode x.2 = some e ∧ R.rows (x.1, e),
       fun y => ∃ f, decode y.2 = some f ∧ R.cols (y.1, f)⟩
    refine ⟨rs.map liftRect, ⟨?_, ?_⟩, by simpa using hlen⟩
    · intro Q hQ x y hxy
      obtain ⟨R, hr, rfl⟩ := List.mem_map.mp hQ
      obtain ⟨⟨e, he, hx⟩, ⟨f, hf, hy⟩⟩ := hxy
      exact ⟨e, f, he, hf, hs.1 R hr _ _ ⟨hx, hy⟩⟩
    · rintro x y ⟨e, f, he, hf, h⟩
      obtain ⟨R, hr, hx, hy⟩ := hs.2 _ _ h
      exact ⟨_, List.mem_map.mpr ⟨R, hr, rfl⟩, ⟨e, he, hx⟩, ⟨f, hf, hy⟩⟩

end Graph
end McspLean.TaggedRectangles
