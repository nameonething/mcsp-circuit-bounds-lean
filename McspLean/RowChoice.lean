import McspLean.KarpDichotomy

/-!
# Counting cheap scalar tables that match many independently sampled label rows

The alphabet list counts possible payload strings. A circuit table determines
one test for each set in a Set Cover instance. These tests may accept exact
row matches or Hamming balls. Dictionary positions are sampled independently.
-/

namespace McspLean.RowChoice

def dictionaries {α : Type} (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => A.flatMap (fun a => (dictionaries A n).map (a::·))

def hits {α : Type} : List (α→Bool) → List α → Nat
  | p::ps, a::vals => (if p a then 1 else 0) + hits ps vals
  | _, _ => 0

/-- Number of choices of t marked positions among n successful trials. -/
def choices : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, t+1 => choices n (t+1)+choices n t

private def upper (A V : Nat) : Nat → Nat → Nat
  | n, 0 => A^n
  | 0, _+1 => 0
  | n+1,t+1 => A*upper A V n (t+1) + V*upper A V n t

private theorem prepend_length {α : Type} (as : List α) (ws : List (List α)) :
    (as.flatMap (fun a => ws.map (a::·))).length = as.length*ws.length := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem dictionaries_length {α : Type} (A : List α) (n : Nat) :
    (dictionaries A n).length=A.length^n := by
  induction n with
  | zero => simp [dictionaries]
  | succ n ih => rw [dictionaries,prepend_length,ih,Nat.pow_succ,Nat.mul_comm]

private def mass {α : Type} (ws : List (List α)) (ps : List (α→Bool)) (t : Nat) :=
  ws.countP (fun w => decide (t≤hits ps w))

private theorem prepend_mass {α : Type} (as : List α) (ws : List (List α))
    (p : α→Bool) (ps : List (α→Bool)) (t : Nat) :
    mass (as.flatMap (fun a => ws.map (a::·))) (p::ps) (t+1) ≤
      as.length*mass ws ps (t+1) + as.countP p*mass ws ps t := by
  induction as with
  | nil => simp [mass]
  | cons a as ih =>
    cases ha : p a <;>
      simp only [mass,List.flatMap_cons,List.countP_append,List.countP_map,Function.comp_def,
        hits,ha,Bool.false_eq_true,↓reduceIte,Nat.zero_add,List.countP_cons,
        List.length_cons,Nat.succ_mul,Nat.add_zero,Nat.add_assoc,
        Nat.add_comm 1, Nat.add_le_add_iff_right] at ih ⊢ <;> omega

private theorem mass_le_upper {α : Type} (A : List α) (ps : List (α→Bool))
    (t V : Nat) (hv : ∀ p ∈ ps, A.countP p≤V) :
    mass (dictionaries A ps.length) ps t ≤ upper A.length V ps.length t := by
  induction ps generalizing t with
  | nil =>
    cases t <;> simp [mass,dictionaries,hits,upper]
  | cons p ps ih =>
    cases t with
    | zero => simp [mass,upper,dictionaries_length]
    | succ t =>
      have hh := hv p (by simp)
      have htail : ∀ f ∈ ps, A.countP f≤V := fun f hf => hv f (by simp [hf])
      have h₁ := ih (t+1) htail
      have h₂ := ih t htail
      have h₃ := prepend_mass A (dictionaries A ps.length) p ps t
      exact Nat.le_trans h₃ (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul hh h₂))

private theorem upper_scaled (A V n t : Nat) :
    A^t * upper A V n t = choices n t * V^t * A^n := by
  induction n generalizing t with
  | zero => cases t <;> simp [upper,choices]
  | succ n ih =>
    cases t with
    | zero => simp [upper,choices]
    | succ t =>
      change A^(t+1)*(A*upper A V n (t+1)+V*upper A V n t) =
        (choices n (t+1)+choices n t)*V^(t+1)*A^(n+1)
      rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]
      congr 1
      · calc
          _ = A*(A^(t+1)*upper A V n (t+1)) := by ac_rfl
          _ = _ := by rw [ih,Nat.pow_succ A n]; ac_rfl
      · calc
          _ = (V*A)*(A^t*upper A V n t) := by rw [Nat.pow_succ]; ac_rfl
          _ = _ := by rw [ih,Nat.pow_succ V t,Nat.pow_succ A n]; ac_rfl

/-- A fixed table with one test per set can match at least t independently
sampled labels on at most this fraction of the dictionary space. -/
theorem matches_count {α : Type} (A : List α) (ps : List (α→Bool))
    (t V : Nat) (hv : ∀ p ∈ ps, A.countP p≤V) :
    A.length^t * (dictionaries A ps.length).countP (fun w => decide (t≤hits ps w)) ≤
      choices ps.length t * V^t * A.length^ps.length := by
  rw [← upper_scaled]
  exact Nat.mul_le_mul_left _ (mass_le_upper A ps t V hv)

private theorem count_or {α : Type} (xs : List α) (p q : α→Bool) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp only [List.countP_cons,hp,hq,
      Bool.or_false,Bool.or_true,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem count_any {α β : Type} (xs : List α) (ys : List β) (f : β→α→Bool)
    (p b : Nat) (hb : ∀ y ∈ ys, p*xs.countP (f y)≤b) :
    p*xs.countP (fun x => ys.any (fun y => f y x)) ≤ ys.length*b := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hy := hb y (by simp)
    have ht := ih (fun a ha => hb a (by simp [ha]))
    have h := Nat.mul_le_mul_left p (count_or xs (f y) (fun x => ys.any (fun a => f a x)))
    simp only [List.any_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.mul_add] at h
    omega

/-- Union over every ordinary circuit of size at most s. The circuit may use
any binary gates and may depend on the entire sampled dictionary. -/
theorem any_cheap_matches {α : Type} {Q s : Nat} (A : List α) (m t V : Nat)
    (tests : ((Fin Q→Bool)→Bool) → List (α→Bool))
    (hlen : ∀ f, (tests f).length=m)
    (hv : ∀ f p, p∈tests f → A.countP p≤V) :
    A.length^t * (dictionaries A m).countP (fun w =>
      (mcspYesSet Q s).any (fun f => decide (t≤hits (tests f) w))) ≤
      circuitCountBound Q s * (choices m t * V^t * A.length^m) := by
  have h := count_any (dictionaries A m) (mcspYesSet Q s)
    (fun f w => decide (t≤hits (tests f) w)) (A.length^t) (choices m t * V^t * A.length^m)
    (fun f _ => by simpa only [hlen f] using matches_count A (tests f) t V (hv f))
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (length_mcspYesSet_le Q s))

/-- A set matches exactly when its dictionary label agrees with some
incident candidate row according to the supplied matching test. -/
def setMatches {α β : Type} {n m : Nat} (sets : Fin m→Fin n→Bool)
    (row : Fin n→β) (near : β→α→Bool) (i : Fin m) (value : α) : Bool :=
  (List.finRange n).any (fun j => sets i j && near (row j) value)

private theorem aligned_hits {α ι : Type} (is : List ι) (test : ι→α→Bool) (label : ι→α) :
    hits (is.map test) (is.map label) = (is.filter (fun i => test i (label i))).length := by
  induction is with
  | nil => rfl
  | cons a as ih =>
    cases ha : test a (label a) <;> simp [hits,ha,ih,Nat.add_comm]

/-- Extract the matched sets directly from the scalar rows and dictionary.
Their number is at least any lower bound on the size of a cover. -/
theorem legal_implies_cover_floor {α β : Type} {n m t : Nat} (sets : Fin m→Fin n→Bool)
    (row : Fin n→β) (label : Fin m→α) (near : β→α→Bool)
    (legal : ∀ j, ∃ i, sets i j=true ∧ near (row j) (label i)=true)
    (floor : ∀ chosen : List (Fin m),
      (∀ j, ∃ i ∈ chosen, sets i j=true) → t≤chosen.length) :
    t≤hits ((List.finRange m).map (setMatches sets row near)) ((List.finRange m).map label) := by
  rw [aligned_hits]
  apply floor
  intro j
  obtain ⟨i,hij,hrow⟩ := legal j
  refine ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,?_⟩,hij⟩
  exact List.any_eq_true.mpr ⟨j,List.mem_finRange j,by simp [hij,hrow]⟩

end McspLean.RowChoice
