import Std

/-! A single conditional leading-bit flip preserves all output multiplicities.
An exact or Hamming-gap lower bound transfers from the masked image to the
leading-one image when the native evaluator rejects a leading one to a blank.
The hypotheses here describe the mask construction proved in NativeRestrictions.txt. -/

namespace SeedInvolution

variable {Tail Value : Type}

def flipIf (allowed : Tail → Bool) (seed : Bool × Tail) : Bool × Tail :=
  (seed.1 ^^ allowed seed.2, seed.2)

def recode (original : Bool → Tail → Value) (allowed : Tail → Bool)
    (b : Bool) (s : Tail) : Value :=
  original (b ^^ allowed s) s

theorem involution (allowed : Tail → Bool) (s : Bool × Tail) :
    flipIf allowed (flipIf allowed s) = s := by
  rcases s with ⟨b,s⟩
  cases b <;> cases h : allowed s <;> simp [flipIf,h]

theorem sameRange (original : Bool → Tail → Value) (allowed : Tail → Bool) (y : Value) :
    (∃ b s, recode original allowed b s = y) ↔ ∃ b s, original b s = y := by
  constructor
  · rintro ⟨b,s,h⟩
    exact ⟨b ^^ allowed s,s,h⟩
  · rintro ⟨b,s,h⟩
    refine ⟨b ^^ allowed s,s,?_⟩
    cases hb : allowed s <;> cases b <;> simpa [recode,hb] using h

def countHits (program : Bool → Tail → Value) (test : Value → Bool) :
    List Tail → Nat
  | [] => 0
  | x :: xs => (test (program false x)).toNat + (test (program true x)).toNat +
      countHits program test xs

theorem sameCounts (original : Bool → Tail → Value) (allowed : Tail → Bool)
    (test : Value → Bool) (tails : List Tail) :
    countHits (recode original allowed) test tails = countHits original test tails := by
  induction tails with
  | nil => rfl
  | cons x xs ih =>
    cases hx : allowed x <;> simp [countHits,ih,recode,hx,Nat.add_comm]

theorem leadingOne (original : Bool → Tail → Value) (allowed : Tail → Bool)
    (blank : Value) (reject : ∀ s, original true s = blank) (s : Tail) :
    recode original allowed true s = if allowed s then original false s else blank := by
  cases h : allowed s <;> simp [recode,h,reject]

theorem leadingOneHit (original : Bool → Tail → Value) (allowed : Tail → Bool)
    (blank target : Value) (different : blank ≠ target)
    (reject : ∀ s, original true s = blank) :
    (∃ s, recode original allowed true s = target) ↔
      ∃ s, allowed s = true ∧ original false s = target := by
  constructor
  · rintro ⟨s,hs⟩
    rw [leadingOne original allowed blank reject s] at hs
    cases h : allowed s with
    | false => simp [h,different] at hs
    | true => exact ⟨s,h,by simpa [h] using hs⟩
  · rintro ⟨s,h,hs⟩
    exact ⟨s,by simpa [leadingOne original allowed blank reject s,h] using hs⟩

theorem leadingOneDistance (original : Bool → Tail → Value) (allowed : Tail → Bool)
    (blank target : Value) (reject : ∀ s, original true s = blank)
    (distance : Value → Value → Nat) (bound : Nat)
    (blankFar : bound ≤ distance blank target)
    (maskFar : ∀ s, allowed s = true → bound ≤ distance (original false s) target)
    (s : Tail) : bound ≤ distance (recode original allowed true s) target := by
  rw [leadingOne original allowed blank reject s]
  cases h : allowed s with
  | false => simpa using blankFar
  | true => simpa using maskFar s h

#print axioms involution
#print axioms sameRange
#print axioms sameCounts
#print axioms leadingOneHit
#print axioms leadingOneDistance

end SeedInvolution
