import McspLean.SharpR0Boundary

/-!
# Six-Input Extremizing `R₀` Witness & `t + 7 ≤ n` Ceiling Corollary

Direct Lean 4 kernel evaluation of the weight-27 six-variable Boolean function
`0xa714e2e24dd48822` attaining the minimum possible parity deficit (`12 / 1,953`) and zero
odd-weight deficit (`0 / 1,953`) using `McspLean.isParity` and `McspLean.isOddWeight`,
together with the ceiling implication `seven_remaining_of_no_six` (`R_t t f → t + 7 ≤ n`
given the six-variable exclusion hypothesis).
-/

namespace McspLean.FiniteWitness

def witnessMask : Nat := 0xa714e2e24dd48822

def misses (test : Bool → Bool → Bool → Bool → Bool) (u : Nat) : Nat :=
  ((List.range 64).filter (fun v =>
    u != 0 && decide (u < v) &&
    !((List.range 64).any (fun x =>
      test (witnessMask.testBit x) (witnessMask.testBit (x ^^^ v))
        (witnessMask.testBit (x ^^^ u)) (witnessMask.testBit (x ^^^ u ^^^ v)))))).length

def deficit (test : Bool → Bool → Bool → Bool → Bool) : Nat :=
  ((List.range 64).map (misses test)).sum

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem witness_weight : ((List.range 64).filter (fun x => witnessMask.testBit x)).length = 27 := by decide
theorem witness_parity_deficit : deficit isParity = 12 := by decide
theorem witness_odd_deficit : deficit isOddWeight = 0 := by decide

/-- Given the six-input exclusion `∀ f : (Fin 6 → Bool) → Bool, ¬ R_t 0 f`,
    every `R_t t f` on `n ≥ 2` variables forces `t + 7 ≤ n` (capping `2n + t - 2` at `3n - 9`). -/
theorem seven_remaining_of_no_six
    (noSix : ∀ f : (Fin 6 → Bool) → Bool, ¬ R_t 0 f)
    {n t : Nat} (hn : 2 ≤ n) {f : (Fin n → Bool) → Bool} (hr : R_t t f) :
    t + 7 ≤ n := by
  have h6 := R_t_requires_six_remaining hn hr
  apply Classical.byContradiction
  intro h7
  have hdim : 6 ≤ n := by omega
  let emb := stdPrefixEmb hdim
  apply noSix (fun x => f (emb.eval x))
  intro m hm phi
  exact hr m (by omega) (phi.comp emb)

end McspLean.FiniteWitness
