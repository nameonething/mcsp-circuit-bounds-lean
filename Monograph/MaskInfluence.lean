import Std

/-! Finite arithmetic of the endpoint-recovery argument for encrypted records. -/
namespace MaskInfluence

def endpoint (x : Int) : List Int → Int
  | [] => x
  | y :: ys => endpoint y ys

def deltas (x : Int) : List Int → List Int
  | [] => []
  | y :: ys => (y-x) :: deltas y ys

theorem telescopes (x : Int) (ys : List Int) :
    (deltas x ys).sum = endpoint x ys - x := by
  induction ys generalizing x with
  | nil => simp [deltas, endpoint]
  | cons y ys ih =>
    simp only [deltas, endpoint, List.sum_cons, ih]
    omega

theorem some_step (ys : List Int) (x threshold : Int)
    (gap : (ys.length : Int)*threshold < endpoint x ys - x) :
    ∃ d ∈ deltas x ys, threshold < d := by
  induction ys generalizing x with
  | nil => simp [endpoint] at gap
  | cons y ys ih =>
    by_cases h : threshold < y-x
    · exact ⟨y-x, List.mem_cons_self, h⟩
    · simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul,
        Int.one_mul, endpoint] at gap
      obtain ⟨d, hd, high⟩ := ih y (by omega)
      exact ⟨d,List.mem_cons_of_mem _ hd,high⟩

structure Sample where
  pad : Bool
  zero : Bool
  one : Bool

def Sample.out (r : Sample) (c : Bool) : Bool := if c then r.one else r.zero
def success (r : Sample) (c : Bool) : Nat := (xor c (r.out c) == r.pad).toNat
def unflipped (r : Sample) : Nat := (r.out r.pad).toNat
def flipped (r : Sample) : Nat := (r.out (!r.pad)).toNat

theorem one_record (r : Sample) :
    success r false + success r true + unflipped r = 1 + flipped r := by
  obtain ⟨p, a, b⟩ := r
  cases p <;> cases a <;> cases b <;> rfl

theorem all_records (rs : List Sample) :
    (rs.map (success · false)).sum + (rs.map (success · true)).sum +
        (rs.map unflipped).sum = rs.length + (rs.map flipped).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h := one_record r
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem choose_ciphertext (rs : List Sample) :
    ∃ c : Bool, rs.length + (rs.map flipped).sum ≤
      2*(rs.map (success · c)).sum + (rs.map unflipped).sum := by
  have h := all_records rs
  by_cases best : (rs.map (success · false)).sum ≤ (rs.map (success · true)).sum
  · exact ⟨true, by omega⟩
  · exact ⟨false, by omega⟩

#print axioms telescopes
#print axioms some_step
#print axioms choose_ciphertext

end MaskInfluence
