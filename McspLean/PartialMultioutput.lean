import McspLean.B2Circuit

/-!
# Total and Partially Specified Multi-Output `B₂`-MCSP

Generalizes `McspLean.Circuit` to shared-gate-list multi-output circuits `MultiCircuit n m g`
and three-valued truth tables `PartialTable n m` (`Option Bool`), proving exact equivalence
with total completion at the same gate budget (`feasible_iff_completion`), monotonicity under
forgetting entries (`weaken`), coordinate projection (`component_bound`), and exact agreement
with `McspLean.Circuit.SizeLe` for single-output total tables (`one_output_iff`).
-/

namespace McspLean.Partial

abbrev Input (n : Nat) := Fin n → Bool
abbrev TotalTable (n m : Nat) := Input n → Fin m → Bool
abbrev PartialTable (n m : Nat) := Input n → Fin m → Option Bool

structure MultiCircuit (n m g : Nat) where
  gates : (k : Fin g) → Gate n k.val
  outputs : Fin m → OutRef n g

def MultiCircuit.component {n m g} (c : MultiCircuit n m g) (i : Fin m) : Circuit n g :=
  ⟨c.gates, c.outputs i⟩

def MultiCircuit.eval {n m g} (c : MultiCircuit n m g) : TotalTable n m :=
  fun x i => (c.component i).eval x

def Extends {n m} (f : TotalTable n m) (p : PartialTable n m) : Prop :=
  ∀ x i b, p x i = some b → f x i = b

def Specifies {n m} (p q : PartialTable n m) : Prop :=
  ∀ x i b, p x i = some b → q x i = some b

def SizeLe {n m} (p : PartialTable n m) (s : Nat) : Prop :=
  ∃ g, g ≤ s ∧ ∃ c : MultiCircuit n m g, Extends c.eval p

def total {n m} (f : TotalTable n m) : PartialTable n m :=
  fun x i => some (f x i)

theorem weaken {n m s} {p q : PartialTable n m} (h : Specifies p q)
    (sized : SizeLe q s) : SizeLe p s := by
  obtain ⟨g, bound, c, comp⟩ := sized
  exact ⟨g, bound, c, fun x i b hbit => comp x i b (h x i b hbit)⟩

theorem feasible_iff_completion {n m s} (p : PartialTable n m) :
    SizeLe p s ↔ ∃ f : TotalTable n m, Extends f p ∧ SizeLe (total f) s := by
  constructor
  · rintro ⟨g, bound, c, comp⟩
    exact ⟨c.eval, comp, g, bound, c, fun _ _ _ h => Option.some.inj h⟩
  · rintro ⟨f, ext, g, bound, c, comp⟩
    exact ⟨g, bound, c, fun x i b h => (comp x i (f x i) rfl).trans (ext x i b h)⟩

theorem one_output_iff {n s} (f : Input n → Bool) :
    SizeLe (total (fun x (_ : Fin 1) => f x)) s ↔ Circuit.SizeLe f s := by
  constructor
  · rintro ⟨g, bound, c, comp⟩
    exact ⟨g, bound, c.component 0, fun x => comp x 0 (f x) rfl⟩
  · rintro ⟨g, bound, c, comp⟩
    let multi : MultiCircuit n 1 g := ⟨c.gates, fun _ => c.out⟩
    refine ⟨g, bound, multi, ?_⟩
    intro x i b h
    exact (comp x).trans (Option.some.inj h)

/-- A shared total or partial solution gives every output coordinate at the same gate budget. -/
theorem component_bound {n m s} {p : PartialTable n m} (i : Fin m)
    (h : SizeLe p s) : SizeLe (fun x (_ : Fin 1) => p x i) s := by
  obtain ⟨g, bound, c, comp⟩ := h
  let d : MultiCircuit n 1 g := ⟨c.gates, fun _ => c.outputs i⟩
  exact ⟨g, bound, d, fun x _ b hb => comp x i b hb⟩

end McspLean.Partial
