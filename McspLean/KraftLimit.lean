import McspLean.WeightedQuadElim

/-!
# Symmetric Kraft-Branch Exponent Ceiling

Proves that any symmetric `(D, D)` integer Kraft branch caps the Kraft exponent at `C ≤ D`.
In particular, retuning branch fractions alone inside `WeightedQuadElim`'s potential
(`20 * g + 41 * n` with a `(102, 102)` symmetric branch) cannot reach `C = 103` (`3.1n`).
-/

namespace McspLean.Kraft

private theorem smaller_child {p q C D : Nat} (hp : 0 < p) (hle : p ≤ q)
    (hc : (p + q) ^ C ≤ p ^ C * 2 ^ D) : C ≤ D := by
  have hdouble : 2 * p ≤ p + q := by omega
  have hpow := Nat.le_trans (Nat.pow_le_pow_left hdouble C) hc
  rw [Nat.mul_pow, Nat.mul_comm (p ^ C) (2 ^ D)] at hpow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hpow (Nat.pow_pos hp))

/-- A symmetric drop `D` in an integer Kraft branch admits no larger exponent `C > D`. -/
theorem symmetric_ceiling {p q C D : Nat} (hp : 0 < p) (hq : 0 < q)
    (h1 : (p + q) ^ C ≤ p ^ C * 2 ^ D) (h2 : (p + q) ^ C ≤ q ^ C * 2 ^ D) : C ≤ D := by
  by_cases hle : p ≤ q
  · exact smaller_child hp hle h1
  · exact smaller_child hq (by omega : q ≤ p) (by rwa [Nat.add_comm q p])

/-- With a symmetric `(102, 102)` drop, no positive rational split reaches `C = 103`. -/
theorem fixed_drops_cannot_reach_103 {p q C : Nat} (hp : 0 < p) (hq : 0 < q)
    (h1 : (p + q) ^ C ≤ p ^ C * 2 ^ 102) (h2 : (p + q) ^ C ≤ q ^ C * 2 ^ 102) : C < 103 := by
  have h := symmetric_ceiling hp hq h1 h2
  omega

end McspLean.Kraft
