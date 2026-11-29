import McspLean.B2Circuit

/-!
Semantic lemmas for decomposing a complete table through Boolean signals.
The circuit class algorithm and its running time are proved in LiveRegisters.md.
-/

namespace McspLean.ResidualInterfaces

/-- A proposed replacement bit must occur on some input and preserve the
complete continuation for every setting outside the subtree. -/
def Allows {X E : Type} (signal : X → Bool) (next : E → Bool → Bool)
    (x : X) (b : Bool) : Prop :=
  (∃ x', signal x' = b) ∧ ∀ e, next e b = next e (signal x)

theorem allows_actual {X E : Type} (signal : X → Bool) (next : E → Bool → Bool)
    (x : X) : Allows signal next x (signal x) :=
  ⟨⟨x, rfl⟩, fun _ => rfl⟩

private theorem eq_of_visible {f : Bool → Bool} (h : f false ≠ f true)
    {a b : Bool} (he : f a = f b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (h he)
  · exact False.elim (h he.symm)
  · rfl

/-- When an outside assignment distinguishes both bits, the rows of the global
table distinguish exactly the values of the local signal. -/
theorem visible_row_iff {X E : Type} (signal : X → Bool) (next : E → Bool → Bool)
    (visible : ∃ e, next e false ≠ next e true) (x y : X) :
    (∀ e, next e (signal x) = next e (signal y)) ↔ signal x = signal y := by
  obtain ⟨e, he⟩ := visible
  constructor
  · intro h
    exact eq_of_visible he (h e)
  · intro h a
    rw [h]

theorem visible_allows_iff {X E : Type} (signal : X → Bool) (next : E → Bool → Bool)
    (visible : ∃ e, next e false ≠ next e true) (x : X) (b : Bool) :
    Allows signal next x b ↔ b = signal x := by
  obtain ⟨e, he⟩ := visible
  constructor
  · intro h
    exact eq_of_visible he (h.2 e)
  · intro h
    rw [h]
    exact allows_actual signal next x

/-- At an unobservable bit, precisely the actually attainable signal values
are allowed at each input. This gives either a constant or a wildcard. -/
theorem invisible_allows_iff {X E : Type} (signal : X → Bool) (next : E → Bool → Bool)
    (invisible : ∀ e, next e false = next e true) (x : X) (b : Bool) :
    Allows signal next x b ↔ ∃ z, signal z = b := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro e
    cases hb : signal x <;> cases b
    · rfl
    · exact (invisible e).symm
    · exact invisible e
    · rfl

/-- Universal soundness of a binary-tree transition for the labels supplied
by an actual tree. The fresh variables of the two children are disjoint. -/
theorem gate_allows {X Y E : Type} (left : X → Bool) (right : Y → Bool)
    (op : Op2) (next : E → Bool → Bool) (x : X) (y : Y) (a b : Bool)
    (ha : Allows left
      (fun p : Y × E => fun u => next p.2 (op.eval u (right p.1))) x a)
    (hb : Allows right
      (fun p : X × E => fun u => next p.2 (op.eval (left p.1) u)) y b) :
    Allows (fun p : X × Y => op.eval (left p.1) (right p.2))
      next (x, y) (op.eval a b) := by
  obtain ⟨⟨x', hx⟩, hleft⟩ := ha
  obtain ⟨⟨y', hy⟩, hright⟩ := hb
  refine ⟨⟨(x', y'), by simp only [hx, hy]⟩, ?_⟩
  intro e
  have hl := hleft (y', e)
  have hr := hright (x, e)
  dsimp only at hl hr ⊢
  rw [hy] at hl
  exact hl.trans hr

/-- A single exported bit represents exactly the families with at most two
distinct complete residual tables, including the one-row case. -/
theorem one_bit_iff_two_rows {X Y : Type} (f : X → Y → Bool) :
    (∃ encode : X → Bool, ∃ decode : Bool → Y → Bool,
      ∀ x y, f x y = decode (encode x) y) ↔
    ∃ r₀ r₁ : Y → Bool, ∀ x, f x = r₀ ∨ f x = r₁ := by
  classical
  constructor
  · rintro ⟨encode, decode, h⟩
    refine ⟨decode false, decode true, ?_⟩
    intro x
    cases hx : encode x
    · exact Or.inl (funext fun y => by simpa only [hx] using h x y)
    · exact Or.inr (funext fun y => by simpa only [hx] using h x y)
  · rintro ⟨r₀, r₁, h⟩
    refine ⟨fun x => if f x = r₀ then false else true, fun b => if b then r₁ else r₀, ?_⟩
    intro x y
    by_cases hx : f x = r₀
    · simp [hx]
    · have h₁ := (h x).resolve_left hx
      simpa [hx] using congrFun h₁ y

/-- Forgetting old registers is possible exactly when their projected histories
agree on the complete future table at each collision of listed histories. -/
theorem forget_iff_fibers {H K Y : Type} (live : H → Prop) (keep : H → K)
    (residual : H → Y → Bool) :
    (∃ after : K → Y → Bool, ∀ h, live h → after (keep h) = residual h) ↔
    ∀ a b, live a → live b → keep a = keep b → residual a = residual b := by
  classical
  constructor
  · rintro ⟨after, ha⟩ a b la lb he
    rw [← ha a la, ← ha b lb, he]
  · intro hc
    let after : K → Y → Bool := fun k =>
      if h : ∃ a, live a ∧ keep a = k then residual (Classical.choose h)
      else fun _ => false
    refine ⟨after, ?_⟩
    intro a la
    have h : ∃ b, live b ∧ keep b = keep a := ⟨a, la, rfl⟩
    have hs := Classical.choose_spec h
    simpa [after, h] using hc (Classical.choose h) a hs.1 la hs.2

/-- Each leaf consumes zero or one fresh variables. -/
inductive Piece where
  | leaf (fresh : Bool)
  | node (left right : Piece)

def Piece.weight : Piece → Nat
  | .leaf fresh => if fresh then 1 else 0
  | .node l r => l.weight + r.weight

def Piece.HasSubtreeWeight (p : Piece) (k : Nat) : Prop :=
  match p with
  | .leaf b => k = (Piece.leaf b).weight
  | .node l r => k = l.weight + r.weight ∨ l.HasSubtreeWeight k ∨ r.HasSubtreeWeight k

/-- A block of fresh inputs crossing a threshold contains a subtree giving
a balanced cut when appended to the old prefix. -/
theorem balanced_subtree (p : Piece) (prior target : Nat)
    (hlt : prior < target) (henough : target ≤ prior + p.weight) :
    ∃ k, p.HasSubtreeWeight k ∧ target ≤ prior + k ∧
      (prior + k = target ∨ prior + k + 2 ≤ 2 * target) := by
  induction p with
  | leaf b =>
    refine ⟨(Piece.leaf b).weight, rfl, henough, Or.inl ?_⟩
    cases b <;> simp [Piece.weight] at * <;> omega
  | node l r ihl ihr =>
    by_cases hl : target ≤ prior + l.weight
    · obtain ⟨k, hs, ha, hb⟩ := ihl hl
      exact ⟨k, Or.inr (Or.inl hs), ha, hb⟩
    by_cases hr : target ≤ prior + r.weight
    · obtain ⟨k, hs, ha, hb⟩ := ihr hr
      exact ⟨k, Or.inr (Or.inr hs), ha, hb⟩
    refine ⟨l.weight + r.weight, Or.inl rfl, henough, Or.inr ?_⟩
    omega

end McspLean.ResidualInterfaces
