import McspLean.GF2Field
import McspLean.KarpDichotomy
import McspLean.AndPadding

/-!
# Atom bounds from orthogonal tests of a random truth table

The list of outcomes counts random tapes with multiplicity. An orthogonal family
of `V` sign tests bounds the mass of any one outcome by `1/V`. Applying this
to the set of small total tables bounds the acceptance probability of MCSP.
-/

namespace McspLean.OrthogonalCompletion

/-- Off-diagonal inner products vanish on the outcome list, with multiplicities. -/
def OrthogonalTests {α ι : Type} (outcomes : List α) (indices : List ι)
    (test : ι → α → Bool) : Prop :=
  ∀ i ∈ indices, ∀ j ∈ indices, j ≠ i →
    listIntSum outcomes (fun x => boolSign (test i x) * boolSign (test j x)) = 0

private theorem sign_square (b : Bool) : boolSign b * boolSign b = 1 := by cases b <;> rfl

private theorem square_as_mul (a : Int) : a ^ 2 = a * a := by
  rw [show (2 : Nat) = 1 + 1 by rfl, Int.pow_succ, Int.pow_one]

private theorem sum_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : listIntSum xs f ≤ listIntSum xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [listIntSum_cons, listIntSum_cons]
    exact Int.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem sum_indicator {α : Type} (xs : List α) (p : α → Bool) (w : Int) :
    listIntSum xs (fun x => if p x then w else 0) = ((xs.filter p).length : Int) * w := by
  rw [← listIntSum_filter p xs (fun _ => w), listIntSum_const]

private def kernel {α ι : Type} (I : List ι) (test : ι → α → Bool) (y x : α) : Int :=
  listIntSum I (fun i => boolSign (test i y) * boolSign (test i x))

private theorem kernel_self {α ι : Type} (I : List ι) (test : ι → α → Bool) (y : α) :
    kernel I test y y = (I.length : Int) := by
  unfold kernel
  simp only [sign_square, listIntSum_const, Int.mul_one]

private theorem kernel_second_moment {α ι : Type} [DecidableEq ι]
    (Ω : List α) (I : List ι) (hn : I.Nodup) (test : ι → α → Bool)
    (orth : OrthogonalTests Ω I test) (y : α) :
    listIntSum Ω (fun x => (kernel I test y x)^2) = (I.length : Int) * Ω.length := by
  let χ := fun i x => boolSign (test i x)
  have gram (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      listIntSum Ω (fun x => χ i x * χ j x) = if j = i then (Ω.length : Int) else 0 := by
    by_cases he : j = i
    · subst j
      simp only [↓reduceIte]
      change listIntSum Ω (fun x => boolSign (test i x) * boolSign (test i x)) = _
      simp only [sign_square, listIntSum_const, Int.mul_one]
    · simpa [he] using orth i hi j hj he
  have expand (x : α) : (kernel I test y x)^2 =
      listIntSum I (fun i => listIntSum I (fun j =>
        (χ i y * χ j y) * (χ i x * χ j x))) := by
    let row := fun i => χ i y * χ i x
    change (listIntSum I row)^2 = _
    rw [square_as_mul, ← listIntSum_mul_right (listIntSum I row) I row]
    apply listIntSum_congr
    intro i _
    rw [← listIntSum_mul_left (row i) I row]
    apply listIntSum_congr
    intro j _
    dsimp [row]
    ac_rfl
  calc
    _ = listIntSum Ω (fun x => listIntSum I (fun i => listIntSum I (fun j =>
        (χ i y * χ j y) * (χ i x * χ j x)))) :=
      listIntSum_congr Ω _ _ (fun x _ => expand x)
    _ = listIntSum I (fun i => listIntSum Ω (fun x => listIntSum I (fun j =>
        (χ i y * χ j y) * (χ i x * χ j x)))) := listIntSum_swap _ _ _
    _ = listIntSum I (fun _ => (Ω.length : Int)) := by
      apply listIntSum_congr
      intro i hi
      rw [listIntSum_swap Ω I]
      calc
        _ = listIntSum I (fun j => if j = i then (Ω.length : Int) else 0) := by
          apply listIntSum_congr
          intro j hj
          rw [listIntSum_mul_left, gram i hi j hj]
          by_cases he : j = i
          · subst j
            simp [χ, sign_square]
          · simp [he]
        _ = _ := listIntSum_ite_eq I hn i hi (fun _ => (Ω.length : Int))
    _ = _ := listIntSum_const ..

/-- With `V` distinct orthogonal tests, each fixed outcome occurs on at most
one `V`th of all equally likely draws. Repetitions in the outcome list are allowed. -/
theorem orthogonal_atom_count {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (Ω : List α) (I : List ι) (hn : I.Nodup) (test : ι → α → Bool)
    (orth : OrthogonalTests Ω I test) (y : α) :
    I.length * (Ω.filter (fun x => decide (x = y))).length ≤ Ω.length := by
  have bound := sum_le Ω (fun x => if decide (x = y) then (I.length : Int)^2 else 0)
    (fun x => (kernel I test y x)^2) (fun x _ => by
      by_cases h : x = y
      · subst x
        simp [kernel_self]
      · simpa [h] using Int.sq_nonneg (kernel I test y x))
  rw [sum_indicator, kernel_second_moment Ω I hn test orth y] at bound
  by_cases h : 0 < I.length
  · have hmul : I.length * (I.length * (Ω.filter (fun x => decide (x = y))).length) ≤
        I.length * Ω.length := by
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul]
      calc
        _ = ((Ω.filter (fun x => decide (x = y))).length : Int) * (I.length : Int)^2 := by
          rw [square_as_mul]
          ac_rfl
        _ ≤ _ := bound
    exact Nat.le_of_mul_le_mul_left hmul h
  · simp [show I.length = 0 by omega]

/-- A list of distinct targets gives the union bound, including outcome multiplicities. -/
theorem orthogonal_target_count {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (Ω : List α) (I : List ι) (hn : I.Nodup) (test : ι → α → Bool)
    (orth : OrthogonalTests Ω I test) (targets : List α) (ht : targets.Nodup)
    (accept : α → Bool) (hm : ∀ x, accept x = true ↔ x ∈ targets) :
    I.length * (Ω.filter accept).length ≤ targets.length * Ω.length := by
  have sumTargets (x : α) :
      listIntSum targets (fun y => if decide (x = y) then (I.length : Int) else 0) =
        (if accept x then (I.length : Int) else 0) := by
    by_cases hx : x ∈ targets
    · have ha := (hm x).mpr hx
      rw [ha]
      change listIntSum targets _ = (I.length : Int)
      calc
        _ = listIntSum targets (fun y => if y = x then (I.length : Int) else 0) := by
          apply listIntSum_congr
          intro y _
          by_cases hy : x = y
          · subst y; simp
          · simp [hy, Ne.symm hy]
        _ = _ := listIntSum_ite_eq targets ht x hx (fun _ => (I.length : Int))
    · have hfalse : accept x = false := by
        cases ha : accept x
        · rfl
        · exact absurd ((hm x).mp ha) hx
      rw [hfalse]
      change listIntSum targets _ = 0
      calc
        _ = listIntSum targets (fun _ => 0) := by
          apply listIntSum_congr
          intro y hy
          have hxy : x ≠ y := fun h => hx (h ▸ hy)
          simp [hxy]
        _ = 0 := listIntSum_zero _
  have total : ((Ω.filter accept).length : Int) * I.length ≤
      (targets.length : Int) * Ω.length := by
    rw [← sum_indicator Ω accept, ← listIntSum_const (Ω.length : Int) targets]
    calc
      _ = listIntSum Ω (fun x => listIntSum targets (fun y =>
          if decide (x = y) then (I.length : Int) else 0)) :=
        listIntSum_congr Ω _ _ (fun x _ => (sumTargets x).symm)
      _ = _ := listIntSum_swap Ω targets _
      _ ≤ _ := by
        apply sum_le
        intro y _
        rw [sum_indicator]
        have hb := Int.ofNat_le.mpr (orthogonal_atom_count Ω I hn test orth y)
        simpa only [Int.natCast_mul, Int.mul_comm (I.length : Int)] using hb
  apply Int.ofNat_le.mp
  simpa only [Int.natCast_mul, Int.mul_comm (I.length : Int)] using total

/-- MCSP accepts at most `circuitCountBound q k / I.length` of the emitted tables
whenever their sign tests are mutually orthogonal across the random tapes. -/
theorem orthogonal_mcsp_count {ι : Type} [DecidableEq ι] {q k : Nat}
    (tables : List ((Fin q → Bool) → Bool)) (I : List ι) (hn : I.Nodup)
    (test : ι → ((Fin q → Bool) → Bool) → Bool) (orth : OrthogonalTests tables I test) :
    I.length * (tables.filter (decideMCSP q k)).length ≤ circuitCountBound q k * tables.length := by
  classical
  let ys := mcspYesSet q k
  have hy : ys.Nodup := (nodup_allBoolFuns q).filter _
  have hm (f : (Fin q → Bool) → Bool) : decideMCSP q k f = true ↔ f ∈ ys :=
    (decideMCSP_eq_true_iff q k f).trans (mem_mcspYesSet_iff q k f).symm
  exact Nat.le_trans (orthogonal_target_count tables I hn test orth ys hy _ hm)
    (Nat.mul_le_mul_right _ (length_mcspYesSet_le q k))

/-- Every nonempty parity on at most `k` selected bits has expectation zero. -/
def UnbiasedParities {α : Type} {h : Nat} (Ω : List α) (bits : α → Fin h → Bool)
    (k : Nat) : Prop :=
  ∀ a : Fin h → Bool, a ≠ zeroVec h → popcount a ≤ k →
    listIntSum Ω (fun x => boolSign (xorMask a (bits x))) = 0

/-- Retain the coordinates chosen by a mask and put zero in all other coordinates. -/
def project {h : Nat} (m x : Fin h → Bool) : Fin h → Bool := fun i => m i && x i

/-- The usual uniform `k`-coordinate marginals, expressed as equal integer counts.
All assignments to each set of at most `k` distinct coordinates occur equally often. -/
def UniformProjections {α : Type} {h : Nat} (Ω : List α) (bits : α → Fin h → Bool)
    (k : Nat) : Prop :=
  ∀ (m : Fin h → Bool), popcount m ≤ k → ∀ u v : Fin h → Bool,
    (Ω.filter (fun x => decide (project m (bits x) = project m u))).length =
    (Ω.filter (fun x => decide (project m (bits x) = project m v))).length

private theorem fiber_sum {α : Type} {h : Nat} (Ω : List α) (v : α → Fin h → Bool)
    (g : (Fin h → Bool) → Int) :
    listIntSum Ω (fun x => g (v x)) = listIntSum (allAssignments h) (fun y =>
      ((Ω.filter (fun x => decide (v x = y))).length : Int) * g y) := by
  calc
    _ = listIntSum Ω (fun x => listIntSum (allAssignments h)
        (fun y => if y = v x then g y else 0)) :=
      listIntSum_congr _ _ _ (fun x _ =>
        (listIntSum_ite_eq _ (nodup_allAssignments _) _ (mem_allAssignments _ _) g).symm)
    _ = _ := listIntSum_swap Ω (allAssignments h) _
    _ = _ := by
      apply listIntSum_congr
      intro y _
      rw [← sum_indicator Ω (fun x => decide (v x = y))]
      apply listIntSum_congr
      intro x _
      by_cases hx : y = v x
      · simp [hx]
      · simp [hx, Ne.symm hx]

private theorem project_twice {h : Nat} (m y : Fin h → Bool) :
    project m (project m y) = project m y := by
  funext j
  cases hj : m j <;> simp [project, hj]

private theorem xorMask_project {h : Nat} (m y : Fin h → Bool) :
    xorMask m (project m y) = xorMask m y := by
  unfold xorMask
  congr 1
  funext j
  cases hj : m j <;> simp [project, hj]

private theorem xorMask_is_dot {h : Nat} (m y : Fin h → Bool) :
    xorMask m y = dotVec y m := by
  unfold xorMask dotVec
  congr 1
  funext j
  cases hm : m j <;> cases hy : y j <;> rfl

/-- Uniform coordinate projections imply the unbiased parity conditions used below. -/
theorem unbiased_of_uniform {α : Type} {h k : Nat} (Ω : List α) (bits : α → Fin h → Bool)
    (hu : UniformProjections Ω bits k) : UnbiasedParities Ω bits k := by
  intro m hm hw
  have hex : ∃ i, m i = true := by
    apply Classical.byContradiction
    intro hn
    apply hm
    funext j
    cases hj : m j
    · rfl
    · exact absurd ⟨j, hj⟩ hn
  obtain ⟨i, hi⟩ := hex
  let P := fun x => project m (bits x)
  let χ := fun y => boolSign (xorMask m y)
  have commute (y : Fin h → Bool) : project m (flipCoord y i) = flipCoord (project m y) i := by
    funext j
    by_cases hj : j = i
    · subst j; simp [project, flipCoord, setCoord, hi]
    · simp [project, flipCoord, setCoord, hj]
  let count := fun y => (Ω.filter (fun x => decide (P x = y))).length
  have invalid (y : Fin h → Bool) (hy : project m y ≠ y) : count y = 0 := by
    unfold count
    have hyx (x : α) : P x ≠ y := by
      intro he
      apply hy
      rw [← he]
      exact project_twice ..
    rw [List.filter_eq_nil_iff.mpr (fun x _ => by simp [hyx x])]
    rfl
  have same (y : Fin h → Bool) : count y = count (flipCoord y i) := by
    by_cases hy : project m y = y
    · simpa only [count, P, commute, hy] using hu m hw y (flipCoord y i)
    · have hn : project m (flipCoord y i) ≠ flipCoord y i := by
        intro he
        rw [commute] at he
        have hind := congrArg (fun z => flipCoord z i) he
        exact hy (by simpa only [flipCoord_inv] using hind)
      rw [invalid y hy, invalid _ hn]
  have flipFiber (y : Fin h → Bool) : (Ω.filter (fun x => decide (flipCoord (P x) i = y))).length =
      count (flipCoord y i) := by
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    have iff : flipCoord (P x) i = y ↔ P x = flipCoord y i := by
      constructor
      · intro he; rw [← he, flipCoord_inv]
      · intro he; rw [he, flipCoord_inv]
    simp only [iff]
  have heq : listIntSum Ω (fun x => χ (P x)) = listIntSum Ω (fun x => χ (flipCoord (P x) i)) := by
    rw [fiber_sum Ω P χ, fiber_sum Ω (fun x => flipCoord (P x) i) χ]
    apply listIntSum_congr
    intro y _
    rw [flipFiber]
    exact congrArg (fun n : Nat => (n : Int) * χ y) (same y)
  have hneg (y : Fin h → Bool) : χ (flipCoord y i) = -χ y := by
    unfold χ
    rw [xorMask_is_dot, xorMask_is_dot, dotVec_flipCoord y m i hi]
    cases dotVec y m <;> rfl
  have hflipSum : listIntSum Ω (fun x => χ (flipCoord (P x) i)) =
      -listIntSum Ω (fun x => χ (P x)) := by
    rw [← listIntSum_neg]
    exact listIntSum_congr _ _ _ (fun x _ => hneg (P x))
  have hzero : listIntSum Ω (fun x => χ (P x)) = 0 := by omega
  simpa only [χ, P, xorMask_project] using hzero

def masksUpTo (h t : Nat) : List (Fin h → Bool) :=
  (allAssignments h).filter fun a => decide (popcount a ≤ t)

/-- The product of two distinct characters of weight at most `t` is a nontrivial
character of weight at most `2*t`. -/
theorem low_weight_characters_orthogonal {α : Type} {h t : Nat}
    (Ω : List α) (bits : α → Fin h → Bool) (hu : UnbiasedParities Ω bits (2*t)) :
    OrthogonalTests Ω (masksUpTo h t) (fun a x => xorMask a (bits x)) := by
  intro i hi j hj hji
  have hi' : popcount i ≤ t := of_decide_eq_true (List.mem_filter.mp hi).2
  have hj' : popcount j ≤ t := of_decide_eq_true (List.mem_filter.mp hj).2
  have hn : xorVec i j ≠ zeroVec h := fun he => hji ((xorVec_eq_zero_iff i j).mp he).symm
  have hw : popcount (xorVec i j) ≤ 2*t :=
    Nat.le_trans (popcount_xor_le i j) (by omega)
  calc
    _ = listIntSum Ω (fun x => boolSign (xorMask (xorVec i j) (bits x))) := by
      apply listIntSum_congr
      intro x _
      rw [show xorMask (xorVec i j) (bits x) = (xorMask i (bits x) ^^ xorMask j (bits x)) from
        xorMask_xor_mask i j (bits x), boolSign_xor]
    _ = 0 := hu _ hn hw

/-- Binomial coefficients defined by Pascal's recurrence. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | h + 1, t + 1 => binomial h (t + 1) + binomial h t

private theorem popcount_snoc {h : Nat} (a : Fin h → Bool) (b : Bool) :
    popcount (Circuit.snoc a b) = popcount a + (if b then 1 else 0) := by
  simp only [popcount, ← List.countP_eq_length_filter, List.finRange_succ_last,
    List.countP_append, List.countP_map, Function.comp_def]
  have hm : (fun i : Fin h => Circuit.snoc a b i.castSucc) = a := by
    funext i
    simp [Circuit.snoc, i.isLt]
  rw [hm]
  cases b <;> simp [Circuit.snoc, Fin.last]

private def exactWeightCount (h t : Nat) : Nat :=
  (allAssignments h).countP fun a => decide (popcount a = t)

private theorem exactWeight_succ (h t : Nat) :
    exactWeightCount (h+1) t =
      exactWeightCount h t + (allAssignments h).countP (fun a => decide (popcount a + 1 = t)) := by
  change (((allAssignments h).map (fun a => Circuit.snoc a false) ++
    (allAssignments h).map (fun a => Circuit.snoc a true)).countP _) = _
  simp [List.countP_append, List.countP_map, Function.comp_def, popcount_snoc, exactWeightCount]

private theorem exactWeight_binomial (h t : Nat) : exactWeightCount h t = binomial h t := by
  induction h generalizing t with
  | zero => cases t <;> simp [exactWeightCount, allAssignments, popcount, binomial]
  | succ h ih =>
    rw [exactWeight_succ]
    cases t with
    | zero => simp [ih, binomial]
    | succ t =>
      simp only [Nat.add_one, Nat.succ.injEq]
      change exactWeightCount h (t+1) + exactWeightCount h t = _
      rw [ih, ih, binomial]

theorem masksUpTo_length (h t : Nat) :
    (masksUpTo h t).length = ((List.range (t+1)).map (binomial h)).sum := by
  induction t with
  | zero =>
    have := exactWeight_binomial h 0
    simpa [masksUpTo, exactWeightCount, ← List.countP_eq_length_filter] using this
  | succ t ih =>
    have split (xs : List (Fin h → Bool)) :
        xs.countP (fun a => decide (popcount a ≤ t+1)) =
          xs.countP (fun a => decide (popcount a ≤ t)) +
          xs.countP (fun a => decide (popcount a = t+1)) := by
      induction xs with
      | nil => rfl
      | cons a xs ihx =>
        by_cases hle : popcount a ≤ t
        · have hle' : popcount a ≤ t+1 := by omega
          have hne : popcount a ≠ t+1 := by omega
          simp [hle, hle', hne, ihx]
          omega
        · by_cases heq : popcount a = t+1
          · simp [heq, ihx, Nat.add_assoc]
          · have hgt : ¬ popcount a ≤ t+1 := by omega
            simp [hle, heq, hgt, ihx]
    rw [List.range_succ, List.map_append, List.sum_append, ← ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [← exactWeight_binomial h (t+1)]
    exact (by
      simp only [masksUpTo, exactWeightCount, ← List.countP_eq_length_filter]
      apply split)

/-- An explicit bound for correlated random tables. The selected rows may be the
unspecified rows of a partial MCSP instance. The assumption concerns only their labels. -/
theorem correlated_completion_count {q k h t : Nat}
    (tables : List ((Fin q → Bool) → Bool)) (rows : Fin h → (Fin q → Bool))
    (hu : UnbiasedParities tables (fun f i => f (rows i)) (2*t)) :
    ((List.range (t+1)).map (binomial h)).sum * (tables.filter (decideMCSP q k)).length ≤
      circuitCountBound q k * tables.length := by
  rw [← masksUpTo_length h t]
  exact orthogonal_mcsp_count tables _ ((nodup_allAssignments h).filter _)
    _ (low_weight_characters_orthogonal tables _ hu)

/-- For a uniform list of random tapes, `2*t`-wise independent fair labels on the
chosen rows give the binomial-sum bound on the number of accepting tapes. -/
theorem uniform_marginals_mcsp_count {q k h t : Nat}
    (tables : List ((Fin q → Bool) → Bool)) (rows : Fin h → (Fin q → Bool))
    (hu : UniformProjections tables (fun f i => f (rows i)) (2*t)) :
    ((List.range (t+1)).map (binomial h)).sum * (tables.filter (decideMCSP q k)).length ≤
      circuitCountBound q k * tables.length :=
  correlated_completion_count tables rows (unbiased_of_uniform tables _ hu)

end McspLean.OrthogonalCompletion
