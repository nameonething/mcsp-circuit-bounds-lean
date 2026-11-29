import Std

/-! Finite steps in the conditional hard-output and universal-sequence proofs.
An atom count is the number of seeds in one orbit at one parameter pair.
The cryptographic upper bound on each atom is supplied by the analytical proof. -/

namespace Monograph.HardOutputCounting

variable {X Y R S : Type}

/-- The public verifier accepts a triple when it has a consistent preimage. -/
def Accepts (f : X → Y) (bit : X → R → Bool) (y : Y) (r : R) (c : Bool) : Prop :=
  ∃ z, f z = y ∧ bit z r = c

theorem honest_accepts (f : X → Y) (bit : X → R → Bool) (x : X) (r : R) :
    Accepts f bit (f x) r (bit x r) :=
  ⟨x, rfl, rfl⟩

theorem flipped_rejects (f : X → Y) (inj : ∀ {x z}, f x = f z → x = z)
    (bit : X → R → Bool) (x : X) (r : R) :
    ¬ Accepts f bit (f x) r (!(bit x r)) := by
  rintro ⟨z, same, flipped⟩
  have eq : z = x := inj same
  subst z
  cases h : bit x r <;> simp [h] at flipped

private theorem row_mass_le (row : List Nat) (cap : Nat) (h : ∀ a ∈ row, a ≤ cap) :
    row.sum ≤ row.length * cap := by
  induction row with
  | nil => simp
  | cons a rest ih =>
    have ha := h a (by simp)
    have hr := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem total_mass_le (rows : List (List Nat)) (n cap : Nat)
    (hrow : ∀ row ∈ rows, row.length ≤ n)
    (hatom : ∀ row ∈ rows, ∀ a ∈ row, a ≤ cap) :
    (rows.map List.sum).sum ≤ rows.length * (n * cap) := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have h := row_mass_le row cap (hatom row (by simp))
    have lo := Nat.mul_le_mul_right cap (hrow row (by simp))
    have hi := ih (fun r hr => hrow r (by simp [hr]))
      (fun r hr => hatom r (by simp [hr]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- If the counted mass exceeds the capacity of all bins with at most n
atoms each, a particular bin contains more than n atoms. Zero counts are allowed. -/
theorem many_atoms_in_one_bin (rows : List (List Nat)) (n cap : Nat)
    (hatom : ∀ row ∈ rows, ∀ a ∈ row, a ≤ cap)
    (heavy : rows.length * (n * cap) < (rows.map List.sum).sum) :
    ∃ row ∈ rows, n < row.length := by
  apply Classical.byContradiction
  intro no
  have small : ∀ row ∈ rows, row.length ≤ n := by
    intro row hr
    apply Nat.le_of_not_gt
    intro large
    exact no ⟨row, hr, large⟩
  exact (Nat.not_lt_of_ge (total_mass_le rows n cap small hatom)) heavy

/-- Keep precisely the orbit classes actually hit by at least one seed. -/
def occupied (row : List Nat) := row.filter (fun a => a != 0)

private theorem occupied_sum (row : List Nat) : (occupied row).sum = row.sum := by
  induction row with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp [occupied] at * <;> omega

/-- A heavy distribution forces more than n occupied orbits in one bin,
even if the census arrays reserve positions for empty orbit classes. -/
theorem many_occupied_atoms (rows : List (List Nat)) (n cap : Nat)
    (hatom : ∀ row ∈ rows, ∀ a ∈ row, a ≤ cap)
    (heavy : rows.length * (n * cap) < (rows.map List.sum).sum) :
    ∃ row ∈ rows, n < (occupied row).length := by
  have bounded : ∀ r ∈ rows.map occupied, ∀ a ∈ r, a ≤ cap := by
    intro r hr a ha
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    exact hatom row hrow a (List.mem_filter.mp ha).1
  have mass : ((rows.map occupied).map List.sum).sum = (rows.map List.sum).sum := by
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    exact occupied_sum a
  obtain ⟨r, hr, many⟩ := many_atoms_in_one_bin (rows.map occupied) n cap bounded
    (by rw [List.length_map, mass]; exact heavy)
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
  exact ⟨row, hrow, many⟩

/-- Count with multiplicity so enumeration can use seeds with the same image. -/
def hits (p : S → Bool) : List S → Nat
  | [] => 0
  | s :: ss => (if p s then 1 else 0) + hits p ss

private theorem hits_union (p q : S → Bool) (seeds : List S) :
    hits (fun s => p s || q s) seeds ≤ hits p seeds + hits q seeds := by
  induction seeds with
  | nil => simp [hits]
  | cons s ss ih =>
    cases hp : p s <;> cases hq : q s <;> simp [hits, hp, hq] <;> omega

private theorem hits_false (seeds : List S) : hits (fun _ => false) seeds = 0 := by
  induction seeds with
  | nil => rfl
  | cons s ss ih => simp [hits, ih]

theorem union_bound (tests : List (S → Bool)) (seeds : List S) :
    hits (fun s => tests.any (fun t => t s)) seeds ≤
      (tests.map (fun t => hits t seeds)).sum := by
  induction tests with
  | nil => simp [hits_false]
  | cons t ts ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans (hits_union t (fun s => ts.any (fun u => u s)) seeds)
      (Nat.add_le_add_left ih _)

private theorem hits_every (p : S → Bool) (seeds : List S) (h : ∀ s ∈ seeds, p s = true) :
    hits p seeds = seeds.length := by
  induction seeds with
  | nil => rfl
  | cons s ss ih =>
    have hs := h s (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    simp [hits, hs, hr, Nat.add_comm]

theorem exists_common_seed (tests : List (S → Bool)) (seeds : List S)
    (budget : (tests.map (fun t => hits t seeds)).sum < seeds.length) :
    ∃ s ∈ seeds, ∀ t ∈ tests, t s = false := by
  apply Classical.byContradiction
  intro no
  have every : ∀ s ∈ seeds, tests.any (fun t => t s) = true := by
    intro s hs
    cases ha : tests.any (fun t => t s) with
    | true => rfl
    | false =>
      exfalso
      apply no
      refine ⟨s, hs, ?_⟩
      intro t ht
      cases htval : t s with
      | false => rfl
      | true =>
        have hx : tests.any (fun u => u s) = true := List.any_eq_true.mpr ⟨t, ht, htval⟩
        simp [ha] at hx
  have count := hits_every _ seeds every
  have bound := union_bound tests seeds
  omega

end Monograph.HardOutputCounting
