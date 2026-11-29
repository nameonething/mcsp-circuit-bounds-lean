import McspLean.WeightedQuadElim

/-! Direct finite counterexamples at two parameter choices, using the repository's
unmodified definitions. The five-bit truth word is independently computed from
the field polynomial X^5 + X^2 + 1 by quad_audit.py. -/

namespace McspLean.FiveBitWitness

def index5 (x : Fin 5 → Bool) : Nat :=
  (List.finRange 5).foldl (fun a i => a + (if x i then 2 ^ i.val else 0)) 0

def table5 (x : Fin 5 → Bool) : Bool := Nat.testBit 0xe25ccf42 (index5 x)

/-- Constant, five linear terms, then the ten lexicographic unordered pairs. -/
def equation (mask : Nat) : QuadPoly 5 where
  constBit := mask.testBit 0
  lin := fun i => mask.testBit (1 + i.val)
  quad := fun i j =>
    if i.val < j.val then
      mask.testBit (6 + i.val * (9 - i.val) / 2 + (j.val - i.val - 1))
    else false

def monoSystem : List (QuadPoly 5) := [equation 0xd6c2, equation 0x3010, equation 0x1800]
def thinSystem : List (QuadPoly 5) := [equation 0xea10, equation 0x1c00]

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem mono_size : varCard monoSystem = 13 := by decide
theorem mono_values : (varPoints monoSystem).all (fun x => !table5 x) = true := by decide
theorem thin_size : varCard thinSystem = 14 := by decide
theorem thin_ones : ((varPoints thinSystem).filter (fun x => table5 x == true)).length = 1 := by decide

theorem fails_disperser : ¬ QuadDisperser 12 13 table5 := by
  intro hd
  obtain ⟨x, y, hx, hy, hne⟩ := hd monoSystem (by decide) (by rw [mono_size]; decide)
  have on : ∀ z, inVariety monoSystem z = true → table5 z = false := by
    intro z hz
    have hm : z ∈ varPoints monoSystem := List.mem_filter.mpr ⟨mem_allAssignments _ z, hz⟩
    have he := (List.all_eq_true.mp mono_values) z hm
    simpa using he
  exact hne ((on x hx).trans (on y hy).symm)

theorem fails_extractor : ¬ QuadExtractor 12 14 2 table5 := by
  intro he
  have hh := (he thinSystem (by decide) (by rw [thin_size]; decide)).2
  rw [thin_ones] at hh
  omega

end McspLean.FiveBitWitness
