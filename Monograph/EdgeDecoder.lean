/-!
# Decoding balanced two-class completions

An edge has two free output polarities, one for each class. The edge decoder
reads an endpoint at one control derivative and recovers that endpoint's whole
key up to complement. Two independent key assignments realizing the same table
therefore agree up to complement on every selected vertex.
-/

namespace EdgeDecoder

abbrev EdgeTable (R : Type) := R → Bool → Bool → Bool

def mark (u v c₀ c₁ : Bool) : Bool × Bool :=
  ((u ^^ c₀) ^^ (v ^^ c₁), u ^^ c₀)

def controls (u v classBit sign : Bool) : Bool × Bool :=
  (u ^^ sign, v ^^ (sign ^^ classBit))

/-- Each r has exactly one control pair for each of the four class/sign pairs. -/
theorem mark_controls (u v z b : Bool) :
    mark u v (controls u v z b).1 (controls u v z b).2 = (z, b) ∧
    controls u v (mark u v z b).1 (mark u v z b).2 = (z, b) := by
  cases u <;> cases v <;> cases z <;> cases b <;> decide

def Completes {R : Type} (u v : R → Bool) (T : EdgeTable R) : Prop :=
  ∃ polarity : Bool → Bool, ∀ r c₀ c₁,
    T r c₀ c₁ = ((mark (u r) (v r) c₀ c₁).2 ^^ polarity (mark (u r) (v r) c₀ c₁).1)

def candidate {R : Type} (u v : R → Bool) (left sign : Bool) : EdgeTable R :=
  fun r c₀ c₁ => (if left then u r ^^ c₀ else v r ^^ c₁) ^^ sign

private theorem polarity_classification (a b : Bool) (p : Bool → Bool) :
    (a ^^ p (a ^^ b)) = ((if p false == p true then a else b) ^^ p false) := by
  cases a <;> cases b <;> cases h₀ : p false <;> cases h₁ : p true <;>
    simp [h₀, h₁]

/-- The allowed functions are the two controlled endpoint keys and their complements. -/
theorem completes_iff {R : Type} (u v : R → Bool) (T : EdgeTable R) :
    Completes u v T ↔ ∃ left sign, T = candidate u v left sign := by
  constructor
  · rintro ⟨p, agrees⟩
    refine ⟨p false == p true, p false, ?_⟩
    funext r c₀ c₁
    exact (agrees r c₀ c₁).trans (polarity_classification (u r ^^ c₀) (v r ^^ c₁) p)
  · rintro ⟨left, sign, rfl⟩
    refine ⟨fun z => if left then sign else z ^^ sign, ?_⟩
    intro r c₀ c₁
    cases left <;> cases sign <;> cases h₀ : u r <;> cases h₁ : v r <;>
      cases c₀ <;> cases c₁ <;> simp [candidate, mark, h₀, h₁]

def decodeLeft {R : Type} (T : EdgeTable R) (anchor : R) : Bool :=
  T anchor false false ^^ T anchor true false

theorem decode_candidate {R : Type} (u v : R → Bool) (left sign : Bool) (anchor : R) :
    decodeLeft (candidate u v left sign) anchor = left := by
  cases left <;> cases sign <;> cases h₀ : u anchor <;> cases h₁ : v anchor <;>
    simp [decodeLeft, candidate, h₀, h₁]

/-- On every nonempty key domain the four alternatives are pairwise distinct. -/
theorem distinct_candidates {R : Type} (u v : R → Bool) (anchor : R)
    (left sign left' sign' : Bool)
    (same : candidate u v left sign = candidate u v left' sign') :
    left = left' ∧ sign = sign' := by
  have hl := congrArg (fun t => decodeLeft t anchor) same
  simp only [decode_candidate] at hl
  refine ⟨hl, ?_⟩
  subst left'
  have hs := congrArg (fun t : EdgeTable R => t anchor false false) same
  cases left <;> cases sign <;> cases sign' <;>
    cases h₀ : u anchor <;> cases h₁ : v anchor <;> simp [candidate, h₀, h₁] at *

/-- This bit determines the selected key modulo its single global polarity. -/
theorem recover_relative {R : Type} (u v : R → Bool) (T : EdgeTable R) (anchor r : R)
    (valid : Completes u v T) :
    (T r false false ^^ T anchor false false) =
      if decodeLeft T anchor then u r ^^ u anchor else v r ^^ v anchor := by
  obtain ⟨side, sign, rfl⟩ := (completes_iff u v T).mp valid
  rw [decode_candidate]
  cases side <;> cases sign <;> cases hu : u r <;> cases hv : v r <;>
    cases hua : u anchor <;> cases hva : v anchor <;> simp [candidate, hu, hv, hua, hva]

def chosen {E V R : Type} (u v : E → V) (T : E → EdgeTable R) (anchor : R) (e : E) : V :=
  if decodeLeft (T e) anchor then u e else v e

def IsChosen {E V R : Type} (u v : E → V) (T : E → EdgeTable R) (anchor : R) (w : V) : Prop :=
  ∃ e, chosen u v T anchor e = w

theorem chosen_cover {E V R : Type} (u v : E → V) (T : E → EdgeTable R) (anchor : R)
    (e : E) : IsChosen u v T anchor (u e) ∨ IsChosen u v T anchor (v e) := by
  cases h : decodeLeft (T e) anchor
  · exact Or.inr ⟨e, by simp [chosen, h]⟩
  · exact Or.inl ⟨e, by simp [chosen, h]⟩

private theorem chosen_bit {E V R : Type} (u v : E → V) (T : E → EdgeTable R)
    (K : V → R → Bool) (valid : ∀ e, Completes (K (u e)) (K (v e)) (T e))
    (anchor r : R) (e : E) :
    (T e r false false ^^ T e anchor false false) =
    (K (chosen u v T anchor e) r ^^ K (chosen u v T anchor e) anchor) := by
  have h := recover_relative (K (u e)) (K (v e)) (T e) anchor r (valid e)
  cases hs : decodeLeft (T e) anchor <;> simpa [chosen, hs] using h

/-- If two key assignments produce the same completion, each chosen vertex's
key is fixed at every relative coordinate, with one possible free polarity. -/
theorem same_table_fixes_chosen_keys {E V R : Type} (u v : E → V) (T : E → EdgeTable R)
    (K J : V → R → Bool) (anchor : R)
    (hK : ∀ e, Completes (K (u e)) (K (v e)) (T e))
    (hJ : ∀ e, Completes (J (u e)) (J (v e)) (T e))
    (w : V) (hw : IsChosen u v T anchor w) (r : R) :
    (K w r ^^ K w anchor) = (J w r ^^ J w anchor) := by
  obtain ⟨e, rfl⟩ := hw
  exact (chosen_bit u v T K hK anchor r e).symm.trans (chosen_bit u v T J hJ anchor r e)

#print axioms mark_controls
#print axioms completes_iff
#print axioms decode_candidate
#print axioms distinct_candidates
#print axioms recover_relative
#print axioms chosen_cover
#print axioms same_table_fixes_chosen_keys

end EdgeDecoder
