import McspLean.AffineMaps

/-!
# Hamming distance of the two-round permutation and recovery after a matching switch

The first part works with any binary encoder T whose systematic graph has the
stated distance. The second part works for any bijection equipped with two-point
orbits. Both apply to the explicit construction in SparseMatchings.md.
-/

namespace McspLean.MatchingSwitch

abbrev Bits (n : Nat) := Fin n → Bool

def add {n : Nat} (x y : Bits n) : Bits n := fun i => x i ^^ y i
def dist {n : Nat} (x y : Bits n) := popcount (add x y)

private theorem cancel {n : Nat} (x y : Bits n) : add (add x y) y = x := by
  funext i
  cases h : x i <;> cases k : y i <;> simp [add, h, k]

private theorem dist_add {n : Nat} (a b c d : Bits n) :
    dist (add a b) (add c d) ≤ dist a c + dist b d := by
  have eq : add (add a b) (add c d) = add (add a c) (add b d) := by
    funext i
    cases h₁ : a i <;> cases h₂ : b i <;> cases h₃ : c i <;> cases h₄ : d i <;>
      simp [add, h₁, h₂, h₃, h₄]
  unfold dist
  rw [eq]
  exact popcount_xor_le (add a c) (add b d)

private theorem dist_common_right {n : Nat} (x y z : Bits n) :
    dist (add x z) (add y z) = dist x y := by
  unfold dist
  apply congrArg popcount
  funext i
  cases h₁ : x i <;> cases h₂ : y i <;> cases h₃ : z i <;> simp [add, h₁, h₂, h₃]

def forward {n : Nat} (T : Bits n → Bits n) (p : Bits n × Bits n) : Bits n × Bits n :=
  let u := add p.1 (T p.2)
  (u, add p.2 (T u))

def backward {n : Nat} (T : Bits n → Bits n) (p : Bits n × Bits n) : Bits n × Bits n :=
  let r := add p.2 (T p.1)
  (add p.1 (T r), r)

theorem forward_backward {n : Nat} (T : Bits n → Bits n) (p : Bits n × Bits n) :
    forward T (backward T p) = p ∧ backward T (forward T p) = p := by
  rcases p with ⟨l, r⟩
  simp [forward, backward, cancel]

/-- Every two distinct words in the permutation graph have combined distance at
least D whenever the systematic graph of T has distance D. -/
theorem forward_separation {n D : Nat} (T : Bits n → Bits n)
    (good : ∀ x y, x ≠ y → D ≤ dist x y + dist (T x) (T y))
    (p q : Bits n × Bits n) (hne : p ≠ q) :
    D ≤ dist p.1 q.1 + dist p.2 q.2 +
      dist (forward T p).1 (forward T q).1 +
      dist (forward T p).2 (forward T q).2 := by
  rcases p with ⟨l, r⟩
  rcases q with ⟨l', r'⟩
  let u := add l (T r)
  let u' := add l' (T r')
  change D ≤ dist l l' + dist r r' + dist u u' +
    dist (add r (T u)) (add r' (T u'))
  by_cases hr : r = r'
  · subst r'
    have hu : u ≠ u' := by
      intro he
      have hl : l = l' := by
        simpa [u, u', cancel] using congrArg (fun z => add z (T r)) he
      exact hne (by rw [hl])
    have swap (a b : Bits n) : add a b = add b a := by
      funext i
      exact bool_xor_comm _ _
    have eq : dist (add r (T u)) (add r (T u')) = dist (T u) (T u') := by
      rw [swap r (T u), swap r (T u'), dist_common_right (T u) (T u') r]
    rw [eq]
    have bound := good _ _ hu
    omega
  · have left : add l u = T r := by
      funext i
      cases hl : l i <;> cases ht : T r i <;> simp [u, add, hl, ht]
    have right : add l' u' = T r' := by
      funext i
      cases hl : l' i <;> cases ht : T r' i <;> simp [u', add, hl, ht]
    have cost := dist_add l u l' u'
    rw [left, right] at cost
    have bound := good _ _ hr
    omega

/-- Permitting either word to flip the same specified coordinate loses at most one. -/
def oneBit {n : Nat} (e : Fin n) (toggle : Bool) (x : Bits n) : Bits n :=
  if toggle then add x (fun j => j == e) else x

private theorem flip_bound {n : Nat} (m x y : Bits n) :
    dist x y ≤ dist (add x m) y + popcount m := by
  have rep : add x y = add (add (add x m) y) m := by
    funext i
    cases hx : x i <;> cases hy : y i <;> cases hm : m i <;> simp [add, hx, hy, hm]
  unfold dist
  rw [rep]
  exact popcount_xor_le (add (add x m) y) m

private theorem dist_swap {n : Nat} (x y : Bits n) : dist x y = dist y x := by
  unfold dist
  apply congrArg popcount
  funext i
  exact bool_xor_comm _ _

theorem oneBit_loss {n : Nat} (e : Fin n) (b c : Bool) (x y : Bits n) :
    dist x y ≤ dist (oneBit e b x) (oneBit e c y) + 1 := by
  cases b <;> cases c
  · simp [oneBit]
  · have h := flip_bound (fun j => j == e) y x
    rw [popcount_single, dist_swap y x, dist_swap (add y _) x] at h
    simpa [oneBit] using h
  · simpa [oneBit, popcount_single] using flip_bound (fun j => j == e) x y
  · simp [oneBit, dist_common_right]

theorem switched_distance {α : Type} {n D : Nat} (leftDist : α → α → Nat)
    (A : α → Bits n) (e : Fin n) (toggle : α → Bool)
    (good : ∀ x y, x ≠ y → D ≤ leftDist x y + dist (A x) (A y))
    (x y : α) (hne : x ≠ y) :
    D - 1 ≤ leftDist x y + dist (oneBit e (toggle x) (A x)) (oneBit e (toggle y) (A y)) := by
  have before := good x y hne
  have loss := oneBit_loss e (toggle x) (toggle y) (A x) (A y)
  omega

def switchInput {α β : Type} (mate : α → α) (label : α → β) (H : β → Bool)
    (x : α) : α := if H (label x) then mate x else x

theorem switch_twice {α β : Type} (mate : α → α) (label : α → β)
    (involution : ∀ x, mate (mate x) = x) (invariant : ∀ x, label (mate x) = label x)
    (H : β → Bool) (x : α) :
    switchInput mate label H (switchInput mate label H x) = x := by
  cases h : H (label x) <;> simp [switchInput, h, invariant, involution]

/-- Composing the row switch with the original permutation has an explicit two-sided inverse. -/
theorem switched_inverse {α β γ : Type} (mate : α → α) (label : α → β)
    (involution : ∀ x, mate (mate x) = x) (invariant : ∀ x, label (mate x) = label x)
    (A : α → γ) (B : γ → α) (AB : ∀ x, A (B x) = x) (BA : ∀ x, B (A x) = x)
    (H : β → Bool) :
    (∀ y, A (switchInput mate label H (switchInput mate label H (B y))) = y) ∧
    (∀ x, switchInput mate label H (B (A (switchInput mate label H x))) = x) := by
  constructor
  · intro y
    rw [switch_twice mate label involution invariant, AB]
  · intro x
    rw [BA, switch_twice mate label involution invariant]

/-- Testing the partner column on the public section recovers the source bit. -/
theorem source_recovery {α β γ : Type} (mate : α → α) (label : α → β)
    (sectionMap : β → α) (sectionOK : ∀ x, label (sectionMap x) = x)
    (A : α → γ) (different : ∀ s, A s ≠ A (mate s)) (H : β → Bool) (x : β) :
    A (switchInput mate label H (sectionMap x)) = A (mate (sectionMap x)) ↔ H x = true := by
  cases h : H x <;> simp [switchInput, sectionOK, h, different]

#print axioms forward_backward
#print axioms forward_separation
#print axioms oneBit_loss
#print axioms switched_distance
#print axioms switch_twice
#print axioms switched_inverse
#print axioms source_recovery

end McspLean.MatchingSwitch
