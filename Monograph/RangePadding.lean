import McspLean.DisjointnessBarrier
import McspLean.LevinHardness

/-! Exact dummy padding and a polynomial-size universal budget for ordinary scalar MCSP. -/
namespace McspLean.RangePadding

/-- Appending unused input coordinates preserves every gate budget, also at arity zero. -/
theorem sizeLe_ignoring_extra_iff {n m s : Nat} (h : n ≤ m)
    (f : (Fin n → Bool) → Bool) :
    Circuit.SizeLe (fun x : Fin m → Bool => f (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩)) s
      ↔ Circuit.SizeLe f s :=
  McspLean.sizeLe_padTable_iff h f

private theorem monotone {n s t : Nat} {f : (Fin n → Bool) → Bool}
    (hs : Circuit.SizeLe f s) (hst : s ≤ t) : Circuit.SizeLe f t := by
  obtain ⟨g, hg, c, hc⟩ := hs
  exact ⟨g, Nat.le_trans hg hst, c, hc⟩

/-- Every table has a circuit within the arity times the number of table rows. -/
theorem universal_gate_budget (n : Nat) (f : (Fin n → Bool) → Bool) :
    Circuit.SizeLe f (n * 2^n) := by
  cases n with
  | zero =>
    refine ⟨0, by decide, ⟨fun k => Fin.elim0 k, .const (f Fin.elim0)⟩, fun x => ?_⟩
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hx]; rfl
  | succ q =>
    let n := q+1
    let z : (Fin n → Bool) → Bool := fun _ => false
    have hz : Circuit.SizeLe z 0 :=
      ⟨0, Nat.le_refl _, ⟨fun k => Fin.elim0 k, .const false⟩, fun _ => rfl⟩
    have hd : hammingDist z f ≤ 2^n := by
      unfold hammingDist
      rw [← allAssignments_length n]
      exact List.length_filter_le _ _
    have hs := sizeLe_hamming (q := n) (by dsimp [n]; omega) z f 0 hz
    apply monotone hs
    simpa only [Nat.zero_add] using Nat.mul_le_mul_left n hd

/-- A size bound on this particular source table suffices to clip its threshold exactly. -/
theorem sizeLe_clip_of_budget {n s U : Nat} {f : (Fin n → Bool) → Bool}
    (hU : Circuit.SizeLe f U) :
    Circuit.SizeLe f (min s U) ↔ Circuit.SizeLe f s := by
  constructor
  · exact fun h => monotone h (Nat.min_le_left _ _)
  · intro h
    by_cases hs : s ≤ U
    · simpa only [Nat.min_eq_left hs] using h
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hs)]
      exact hU

/-- Capping at the universal source budget preserves every YES and NO instance. -/
theorem sizeLe_cap_iff {n s : Nat} (f : (Fin n → Bool) → Bool) :
    Circuit.SizeLe f (min s (n * 2^n)) ↔ Circuit.SizeLe f s :=
  sizeLe_clip_of_budget (universal_gate_budget n f)

/-- Membership of the padded table in any exact generator image decides the source instance. -/
theorem exact_generator_reduction {Seed : Type u} {n m s U : Nat} (hnm : n ≤ m)
    (f : (Fin n → Bool) → Bool) (hU : Circuit.SizeLe f U)
    (gen : Seed → (Fin m → Bool) → Bool)
    (exact_range : ∀ F, (∃ seed, gen seed = F) ↔ Circuit.SizeLe F (min s U)) :
    (∃ seed, gen seed = McspLean.padTable hnm f) ↔ Circuit.SizeLe f s :=
  (exact_range _).trans ((McspLean.sizeLe_padTable_iff hnm f).trans (sizeLe_clip_of_budget hU))

/-- The smaller synthesis budget used by the accompanying paper argument. -/
def synthesisBudget (n : Nat) : Nat :=
  if n ≤ 15 then 3 * (2^n - 1) else (18 * 2^n) / n

/-- The piecewise numerical budget lies in the generator's range after ten extra inputs.
    This arithmetic statement does not assume or prove universality of that synthesis budget. -/
theorem synthesisBudget_fits (n : Nat) :
    synthesisBudget n ≤ 2^(n+10) / (8*(n+10)) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 8*(n+10))).mpr
  rw [Nat.pow_add]
  change synthesisBudget n * (8*(n+10)) ≤ 2^n * 1024
  by_cases h : n ≤ 15
  · simp only [synthesisBudget, h, ↓reduceIte]
    have hu : 3*(2^n-1) ≤ 3*2^n := by omega
    have hmul := Nat.mul_le_mul hu (by omega : 8*(n+10) ≤ 200)
    omega
  · simp only [synthesisBudget, h, ↓reduceIte]
    have hmul := Nat.mul_le_mul_left ((18*2^n)/n) (by omega : 8*(n+10) ≤ n*16)
    have hdiv := Nat.div_mul_le_self (18*2^n) n
    calc
      _ ≤ (18*2^n/n) * (n*16) := hmul
      _ = ((18*2^n/n)*n)*16 := (Nat.mul_assoc _ _ _).symm
      _ ≤ (18*2^n)*16 := Nat.mul_le_mul_right 16 hdiv
      _ ≤ 2^n*1024 := by omega

/-- Once the sharper source synthesis bound is supplied, ten extra inputs suffice. -/
theorem exact_generator_ten_extra {Seed : Type u} {n s : Nat}
    (f : (Fin n → Bool) → Bool) (hU : Circuit.SizeLe f (synthesisBudget n))
    (gen : (G : Nat) → Seed → (Fin (n+10) → Bool) → Bool)
    (exact_range : ∀ G, G ≤ 2^(n+10) / (8*(n+10)) →
      ∀ F, (∃ seed, gen G seed = F) ↔ Circuit.SizeLe F G) :
    (∃ seed, gen (min s (synthesisBudget n)) seed = McspLean.padTable (by omega : n ≤ n+10) f)
      ↔ Circuit.SizeLe f s := by
  apply exact_generator_reduction _ f hU
  apply exact_range
  exact Nat.le_trans (Nat.min_le_right _ _) (synthesisBudget_fits n)

#print axioms sizeLe_ignoring_extra_iff
#print axioms universal_gate_budget
#print axioms sizeLe_cap_iff
#print axioms exact_generator_reduction
#print axioms synthesisBudget_fits
#print axioms exact_generator_ten_extra

end McspLean.RangePadding
