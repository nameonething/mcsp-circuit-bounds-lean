import Std

/-!
# Covering finite inputs by witnesses common to tuples

If at most 2^k possible witnesses cover all k-tuples as products, one witness
covers at least half of any subfamily. Iterating yields a logarithmic advice
list. Inputs and witnesses may occur with multiplicity.
-/

namespace McspLean.TupleCover

private def sumOn {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

private theorem sum_add {α : Type} (xs : List α) (f h : α → Nat) :
    sumOn xs (fun x => f x+h x) = sumOn xs f + sumOn xs h := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sumOn, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem sum_bounded {α : Type} (xs : List α) (f : α → Nat) (b : Nat)
    (hb : ∀ x ∈ xs, f x ≤ b) : sumOn xs f ≤ xs.length * b := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    have h1 := hb x (by simp)
    have h2 := ih (fun a ha => hb a (by simp [ha]))
    simp only [sumOn, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at h2 ⊢
    omega

private theorem indicator_pos {α : Type} (xs : List α) (f : α → Bool)
    (hm : ∃ x ∈ xs, f x = true) : 1 ≤ sumOn xs (fun x => if f x then 1 else 0) := by
  induction xs with
  | nil => simp at hm
  | cons a as ih =>
    by_cases ha : f a = true
    · simp [sumOn, ha]
    · obtain ⟨x, hx, hxg⟩ := hm
      have hm' : x ∈ as := by
        rcases List.mem_cons.mp hx with he | hh
        · subst x; contradiction
        · exact hh
      have := ih ⟨x, hm', hxg⟩
      simpa [sumOn, ha] using this

private theorem union_count {α β : Type} (X : List α) (Y : List β)
    (good : β → α → Bool) (cover : ∀ x ∈ X, ∃ y ∈ Y, good y x = true) :
    X.length ≤ sumOn Y (fun y => X.countP (good y)) := by
  induction X with
  | nil => simp
  | cons a as ih =>
    have h₁ := ih (fun x hx => cover x (by simp [hx]))
    have h₂ := indicator_pos Y (fun y => good y a) (cover _ (by simp))
    simp only [List.length_cons, List.countP_cons, sum_add]
    omega

private def tuples {α : Type} (X : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => X.flatMap (fun a => (tuples X k).map (a :: ·))

private theorem prepend_count {α : Type} (xs : List α) (ws : List (List α)) (p : α → Bool) :
    (xs.flatMap (fun a => ws.map (a :: ·))).countP (fun w => w.all p) =
      xs.countP p * ws.countP (fun w => w.all p) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    cases ha : p a <;>
      simp [List.countP_append, List.countP_map, Function.comp_def,
        ha, ih, Nat.add_mul, Nat.add_comm]

private theorem tuple_count {α : Type} (X : List α) (p : α → Bool) (k : Nat) :
    (tuples X k).countP (fun w => w.all p) = (X.countP p)^k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih => rw [tuples, prepend_count, ih, Nat.pow_succ, Nat.mul_comm]

private theorem tuple_length {α : Type} (X : List α) (k : Nat) :
    (tuples X k).length = X.length^k := by
  have ht (w : List α) : w.all (fun _ => true) = true := by simp
  simpa [ht] using tuple_count X (fun _ => true) k

private theorem tuple_members {α : Type} (X : List α) (k : Nat) (w : List α)
    (hw : w ∈ tuples X k) : w.length=k ∧ ∀ x ∈ w, x ∈ X := by
  induction k generalizing w with
  | zero =>
    have he : w=[] := by simpa [tuples] using hw
    subst w; simp
  | succ k ih =>
    obtain ⟨a, ha, hw'⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw'
    obtain ⟨hlen, helem⟩ := ih _ hv
    exact ⟨by simp [hlen], fun x hx => (List.mem_cons.mp hx).elim
      (fun h => h ▸ ha) (helem x)⟩

/-- Every ordered tuple with repetitions is covered by a single witness. -/
def CommonWitness {α β : Type} (X : List α) (Y : List β) (k : Nat)
    (good : β → α → Bool) : Prop :=
  ∀ w : List α, w.length=k → (∀ x ∈ w, x ∈ X) →
    ∃ y ∈ Y, w.all (good y) = true

theorem common_subfamily {α β : Type} {X X' : List α} {Y : List β} {k : Nat}
    {good : β → α → Bool} (h : CommonWitness X Y k good)
    (sub : ∀ x ∈ X', x ∈ X) : CommonWitness X' Y k good :=
  fun w hw hm => h w hw (fun x hx => sub x (hm x hx))

/-- The union of witness products covers every tuple, counting multiplicities. -/
theorem tuple_power_bound {α β : Type} (X : List α) (Y : List β) (k : Nat)
    (good : β → α → Bool) (h : CommonWitness X Y k good) :
    X.length^k ≤ (Y.map (fun y => (X.countP (good y))^k)).sum := by
  have hbound := union_count (tuples X k) Y (fun y w => w.all (good y)) (by
    intro w hw
    obtain ⟨hlen, hm⟩ := tuple_members X k w hw
    exact h w hlen hm)
  simpa [tuple_length, tuple_count, sumOn] using hbound

/-- At most 2^k witnesses guaranteeing every k-tuple force a half-cover. -/
theorem exists_half_cover {α β : Type} (X : List α) (Y : List β) (k : Nat)
    (good : β → α → Bool) (nonempty : 0<X.length) (hk : 0<k)
    (hY : Y.length≤2^k) (h : CommonWitness X Y k good) :
    ∃ y ∈ Y, X.length ≤ 2*X.countP (good y) := by
  classical
  apply Classical.byContradiction
  intro hn
  let lim := (X.length-1)/2
  have hlim : ∀ y ∈ Y, X.countP (good y) ≤ lim := by
    intro y hy
    have hh : ¬X.length ≤ 2*X.countP (good y) := fun hc => hn ⟨y, hy, hc⟩
    dsimp [lim]; omega
  have h₁ := tuple_power_bound X Y k good h
  have h₂ := sum_bounded Y (fun y => (X.countP (good y))^k) (lim^k)
    (fun y hy => Nat.pow_le_pow_left (hlim y hy) k)
  have h₃ := Nat.mul_le_mul_right (lim^k) hY
  have h₄ : 2*lim<X.length := by dsimp [lim]; omega
  have h₅ := Nat.pow_lt_pow_left h₄ (by omega : k ≠ 0)
  rw [Nat.mul_pow] at h₅
  unfold sumOn at h₂
  omega

/-- A strict witness-count inequality improves the conclusion to a strict majority. -/
theorem exists_strict_half_cover {α β : Type} (X : List α) (Y : List β) (k : Nat)
    (good : β → α → Bool) (nonempty : 0<X.length) (hk : 0<k)
    (hY : Y.length<2^k) (h : CommonWitness X Y k good) :
    ∃ y ∈ Y, X.length < 2*X.countP (good y) := by
  classical
  apply Classical.byContradiction
  intro hn
  let lim := X.length/2
  have hlim : ∀ y ∈ Y, X.countP (good y) ≤ lim := by
    intro y hy
    have hh : ¬X.length < 2*X.countP (good y) := fun hc => hn ⟨y, hy, hc⟩
    dsimp [lim]; omega
  have h₁ := tuple_power_bound X Y k good h
  have h₂ := sum_bounded Y (fun y => (X.countP (good y))^k) (lim^k)
    (fun y hy => Nat.pow_le_pow_left (hlim y hy) k)
  unfold sumOn at h₂
  by_cases he : lim=0
  · have hx := Nat.pow_pos nonempty (n := k)
    rw [he, Nat.zero_pow hk, Nat.mul_zero] at h₂
    omega
  · have hlp : 0<lim^k := Nat.pow_pos (by omega)
    have h₃ := Nat.mul_lt_mul_of_pos_right hY hlp
    have h₄ : 2*lim≤X.length := by dsimp [lim]; omega
    have h₅ := Nat.pow_le_pow_left h₄ k
    rw [Nat.mul_pow] at h₅
    omega

private theorem remaining_length {α : Type} (X : List α) (p : α → Bool) :
    (X.filter (fun x => !(p x))).length + X.countP p = X.length := by
  induction X with
  | nil => rfl
  | cons a as ih =>
    cases ha : p a <;> simp [ha] at ih ⊢ <;> omega

/-- With |X| < 2^r, some list of at most r witnesses covers all inputs. -/
theorem advice_cover {α β : Type} (X : List α) (Y : List β) (k r : Nat)
    (good : β → α → Bool) (hk : 0<k) (hY : Y.length≤2^k)
    (h : CommonWitness X Y k good) (hX : X.length<2^r) :
    ∃ advice : List β, advice.length≤r ∧ (∀ y ∈ advice, y ∈ Y) ∧
      ∀ x ∈ X, ∃ y ∈ advice, good y x = true := by
  induction r generalizing X with
  | zero =>
    have he : X=[] := List.length_eq_zero_iff.mp (by simpa using hX)
    subst X; exact ⟨[], by simp⟩
  | succ r ih =>
    by_cases he : X=[]
    · subst X; exact ⟨[], by simp⟩
    · have hpos : 0<X.length := by
        by_cases hz : X.length=0
        · exact False.elim (he (List.length_eq_zero_iff.mp hz))
        · omega
      obtain ⟨y, hy, hyh⟩ := exists_half_cover X Y k good hpos hk hY h
      let rest := X.filter (fun x => !(good y x))
      have hrest : rest.length < 2^r := by
        have hcount := remaining_length X (good y)
        rw [Nat.pow_succ] at hX
        dsimp [rest]; omega
      have hr := common_subfamily h (X' := rest) (fun x hx => (List.mem_filter.mp hx).1)
      obtain ⟨ys, hlen, hmem, hcov⟩ := ih rest hr hrest
      refine ⟨y::ys, by simp [hlen], ?_, ?_⟩
      · intro y' h'
        rcases List.mem_cons.mp h' with rfl | ht
        · exact hy
        · exact hmem _ ht
      · intro x hx
        cases hg : good y x with
        | true => exact ⟨y, by simp, hg⟩
        | false =>
          obtain ⟨y', hy', hg'⟩ := hcov x (List.mem_filter.mpr ⟨hx, by simp [hg]⟩)
          exact ⟨y', List.mem_cons_of_mem _ hy', hg'⟩

/-- An explicit logarithmic advice length for every nonempty input family. -/
theorem logarithmic_advice {α β : Type} (X : List α) (Y : List β) (k : Nat)
    (good : β → α → Bool) (nonempty : 0<X.length) (hk : 0<k)
    (hY : Y.length≤2^k) (h : CommonWitness X Y k good) :
    ∃ advice : List β, advice.length≤X.length.log2+1 ∧ (∀ y ∈ advice, y ∈ Y) ∧
      ∀ x ∈ X, ∃ y ∈ advice, good y x = true :=
  advice_cover X Y k _ good hk hY h ((Nat.log2_lt (by omega)).mp (by omega))

end McspLean.TupleCover
