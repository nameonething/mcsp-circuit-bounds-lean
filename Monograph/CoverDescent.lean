import Std

/-!
# Recovering a verified cover by descent on public encoder images

An input selects vertices. A decoder of the public address map is used only in
the correctness proof. The local dictionary conditions are the public
postconditions of the saturation loop: seed addresses persist, stored
representatives lie in the residual set, and a processed one-vertex extension
has a representative of at least its size at the same address.
-/

namespace Monograph.CoverDescent

abbrev Input (V : Type) := V → Bool
abbrev Edge (V : Type) := V × V

variable {V A C : Type} [DecidableEq V]

def empty : Input V := fun _ => false
def full : Input V := fun _ => true
def compl (x : Input V) : Input V := fun v => !(x v)
def insert (v : V) (x : Input V) : Input V := fun u => if u = v then true else x u
def edgeInput (e : Edge V) : Input V := insert e.1 (insert e.2 empty)
def Sub (x y : Input V) : Prop := ∀ v, x v = true → y v = true
def size (vertices : List V) (x : Input V) : Nat := vertices.countP x
def Ignored (f : Input V → Bool) (v : V) : Prop := ∀ x, f (insert v x) = f x

def independent (edges : List (Edge V)) (x : Input V) : Bool :=
  edges.all fun e => !(x e.1 && x e.2)

def Covers (edges : List (Edge V)) (x : Input V) : Prop :=
  ∀ e ∈ edges, x e.1 = true ∨ x e.2 = true

omit [DecidableEq V] in
theorem independent_complement {edges : List (Edge V)} {x : Input V}
    (h : independent edges x = true) : Covers edges (compl x) := by
  intro e he
  have h' := List.all_eq_true.mp h e he
  cases ha : x e.1 <;> cases hb : x e.2 <;> simp_all [compl]

theorem ignored_independent (edges : List (Edge V)) (f : Input V → Bool)
    (j : Input V) (ignored : ∀ v, j v = true → Ignored f v) (zero : f empty = false)
    (positive : ∀ e ∈ edges, f (edgeInput e) = true) : independent edges j = true := by
  apply List.all_eq_true.mpr
  intro e he
  cases h₁ : j e.1 <;> cases h₂ : j e.2 <;> simp_all only [Bool.false_and,
    Bool.and_false, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true]
  have h := positive e he
  rw [edgeInput, ignored e.1 h₁, ignored e.2 h₂, zero] at h
  contradiction

omit [DecidableEq V] in
private theorem size_mono (vs : List V) {x y : Input V} (h : Sub x y) :
    size vs x ≤ size vs y := by
  induction vs with
  | nil => simp [size]
  | cons v vs ih =>
    simp only [size, List.countP_cons] at *
    cases hx : x v <;> cases hy : y v <;> simp_all [Sub]
    omega

private theorem insert_grows (vs : List V) (v : V) (x : Input V)
    (hv : v ∈ vs) (hx : x v = false) : size vs x < size vs (insert v x) := by
  induction vs with
  | nil => simp at hv
  | cons u us ih =>
    have monotone := size_mono us (x := x) (y := insert v x) (by
      intro w hw; by_cases h : w = v <;> simp [insert, h, hw])
    simp only [size, List.countP_cons] at *
    rcases List.mem_cons.mp hv with he | ht
    · subst u
      simp only [hx, insert, ↓reduceIte, Bool.false_eq_true] at *
      omega
    · have hlt := ih ht
      by_cases he : u = v
      · subst u; simp [insert, hx]; omega
      · simp [insert, he]; omega

omit [DecidableEq V] in
private theorem size_compl (vs : List V) (x : Input V) :
    size vs (compl x) + size vs x = vs.length := by
  induction vs with
  | nil => simp [size]
  | cons v vs ih =>
    simp only [size, List.countP_cons, List.length_cons] at *
    cases hx : x v <;> simp [compl, hx] at * <;> omega

private def best {α : Type} (score : α → Nat) (seed : α) : List α → α
  | [] => seed
  | x :: xs => best score (if score seed ≤ score x then x else seed) xs

private theorem best_mem {α : Type} (score : α → Nat) (seed : α) (xs : List α) :
    best score seed xs ∈ seed :: xs := by
  induction xs generalizing seed with
  | nil => simp [best]
  | cons a as ih =>
    simp only [best]
    by_cases h : score seed ≤ score a
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_of_mem _ (ih a)
    · simp only [h, ↓reduceIte]
      rcases List.mem_cons.mp (ih seed) with he | hm
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

private theorem best_ge {α : Type} (score : α → Nat) (seed : α) (xs : List α) :
    ∀ a ∈ seed :: xs, score a ≤ score (best score seed xs) := by
  induction xs generalizing seed with
  | nil => simp [best]
  | cons x xs ih =>
    intro a ha
    let win := if score seed ≤ score x then x else seed
    have first : score seed ≤ score win := by dsimp [win]; split <;> omega
    have second : score x ≤ score win := by dsimp [win]; split <;> omega
    have won : score win ≤ score (best score win xs) := ih win win List.mem_cons_self
    change score a ≤ score (best score win xs)
    rcases List.mem_cons.mp ha with he | hm
    · subst a; omega
    · rcases List.mem_cons.mp hm with he | ht
      · subst a; omega
      · exact ih win a (List.mem_cons_of_mem _ ht)

/-- All conditions concern the public encoder, sizes and membership. The
dictionary may keep the edge and empty seed addresses under new representatives. -/
structure Saturated (vs : List V) (enc : Input V → A) (r : Input V) (e : Edge V)
    (reps : List (Input V)) : Prop where
  inside : ∀ x ∈ reps, Sub x r
  emptyImage : ∃ x ∈ reps, enc x = enc empty
  edgeImage : ∃ x ∈ reps, enc x = enc (edgeInput e)
  closed : ∀ x ∈ reps, ∀ v ∈ vs, r v = true → x v = false →
    ∃ y ∈ reps, enc y = enc (insert v x) ∧ size vs (insert v x) ≤ size vs y

/-- The final representatives contain a proper child with opposite hidden
label that keeps every locally present ignored vertex. -/
theorem saturated_opposite_child (vs : List V) (allVertices : ∀ v, v ∈ vs)
    (enc : Input V → A) (dec : A → Bool) (r j : Input V) (e : Edge V)
    (reps : List (Input V)) (sat : Saturated vs enc r e reps)
    (zero : dec (enc empty) = false) (pos : dec (enc (edgeInput e)) = true)
    (ignored : ∀ v, j v = true → Ignored (fun x => dec (enc x)) v) :
    ∃ y ∈ reps, Sub y r ∧ dec (enc y) ≠ dec (enc r) ∧
      ∀ v, r v = true → j v = true → y v = true := by
  let b := !(dec (enc r))
  have seed : ∃ x ∈ reps, dec (enc x) = b := by
    cases hr : dec (enc r) with
    | false =>
      rcases sat.edgeImage with ⟨x, hx, he⟩
      exact ⟨x, hx, by simp [b, hr, he, pos]⟩
    | true =>
      rcases sat.emptyImage with ⟨x, hx, he⟩
      exact ⟨x, hx, by simp [b, hr, he, zero]⟩
  rcases seed with ⟨x₀, hx₀, hb₀⟩
  let same := reps.filter fun x => dec (enc x) == b
  let y := best (size vs) x₀ same
  have props : ∀ x ∈ x₀ :: same, x ∈ reps ∧ dec (enc x) = b := by
    intro x hx
    rcases List.mem_cons.mp hx with he | hs
    · subst x; exact ⟨hx₀, hb₀⟩
    · rcases List.mem_filter.mp hs with ⟨hm, hb⟩
      exact ⟨hm, by simpa using hb⟩
  have ⟨hy, hb⟩ := props y (best_mem _ _ _)
  refine ⟨y, hy, sat.inside y hy, ?_, ?_⟩
  · rw [hb]; simp [b]
  · intro v hr hj
    cases hv : y v with
    | true => rfl
    | false =>
      rcases sat.closed y hy v (allVertices v) hr hv with ⟨u, hu, he, hsize⟩
      have sameLabel : dec (enc u) = b := by
        exact (congrArg dec he).trans ((ignored v hj y).trans hb)
      have hu' : u ∈ same := List.mem_filter.mpr ⟨hu, by simp [sameLabel]⟩
      have upper := best_ge (size vs) x₀ same u (List.mem_cons_of_mem _ hu')
      change size vs u ≤ size vs y at upper
      have lower := insert_grows vs v y (allVertices v) hv
      omega

private def changes (vs : List V) (x y : Input V) : Bool :=
  vs.any fun v => x v != y v

omit [DecidableEq V] in
private theorem changes_of_ne (vs : List V) (allVertices : ∀ v, v ∈ vs)
    {x y : Input V} (h : x ≠ y) : changes vs x y = true := by
  cases hv : changes vs x y with
  | true => rfl
  | false =>
    exfalso; apply h; funext v
    have h' := List.any_eq_false.mp hv v (allVertices v)
    simpa using h'

def children (vs : List V) (dict : Input V → List (Input V)) (r : Input V) :
    List (Input V) := (dict r).filter fun x => changes vs x r

/-- A chain of strict inclusions starting at its largest set. A label change
ensures each inclusion is strict. -/
inductive FlipChain (f : Input V → Bool) : Nat → Input V → Prop
  | stop (r) : FlipChain f 0 r
  | step {k r y} : Sub y r → f y ≠ f r → FlipChain f k y → FlipChain f (k + 1) r

/-- Only the graph and the encoder-derived dictionary enter the search. -/
def search (edges : List (Edge V)) (vs : List V)
    (dict : Input V → List (Input V)) : Nat → Input V → List (Input V)
  | 0, r => if independent edges r then [r] else []
  | k + 1, r => if independent edges r then [r] else
      (children vs dict r).flatMap (search edges vs dict k)

omit [DecidableEq V] in
private theorem search_independent (edges : List (Edge V)) (vs : List V)
    (dict : Input V → List (Input V)) (k : Nat) (r x : Input V)
    (hx : x ∈ search edges vs dict k r) : independent edges x = true := by
  induction k generalizing r with
  | zero =>
    cases hi : independent edges r <;> simp_all [search]
  | succ k ih =>
    cases hi : independent edges r with
    | true => simp_all [search]
    | false =>
      simp only [search, hi, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at hx
      rcases hx with ⟨y, _, hy⟩
      exact ih y hy

/-- A failed depth-k search retaining the hidden ignored set exhibits k+1
actual flips. Every dictionary hypothesis can be checked without the decoder. -/
theorem search_hit_or_chain (edges : List (Edge V)) (vs : List V)
    (allVertices : ∀ v, v ∈ vs) (enc : Input V → A) (dec : A → Bool)
    (dict : Input V → List (Input V))
    (ready : ∀ r, independent edges r = false →
      ∃ e ∈ edges, Saturated vs enc r e (dict r))
    (zero : dec (enc empty) = false)
    (positive : ∀ e ∈ edges, dec (enc (edgeInput e)) = true)
    (j : Input V) (ignored : ∀ v, j v = true → Ignored (fun x => dec (enc x)) v)
    (k : Nat) (r : Input V) (hj : Sub j r) :
    (∃ y ∈ search edges vs dict k r, Sub j y) ∨
       FlipChain (fun x => dec (enc x)) (k + 1) r := by
  induction k generalizing r with
  | zero =>
    cases hi : independent edges r with
    | true => exact Or.inl ⟨r, by simp [search, hi], hj⟩
    | false =>
      rcases ready r hi with ⟨e, he, hs⟩
      rcases saturated_opposite_child vs allVertices enc dec r j e (dict r) hs zero
        (positive e he) ignored with ⟨y, _, hyr, hf, _⟩
      exact Or.inr (.step hyr hf (.stop y))
  | succ k ih =>
    cases hi : independent edges r with
    | true => exact Or.inl ⟨r, by simp [search, hi], hj⟩
    | false =>
      rcases ready r hi with ⟨e, he, hs⟩
      rcases saturated_opposite_child vs allVertices enc dec r j e (dict r) hs zero
        (positive e he) ignored with ⟨y, hy, hyr, hf, hjy⟩
      have hyne : y ≠ r := by intro heq; subst y; exact hf rfl
      have child : y ∈ children vs dict r :=
        List.mem_filter.mpr ⟨hy, changes_of_ne vs allVertices hyne⟩
      rcases ih y (fun v hv => hjy v (hj v hv) hv) with ⟨z, hz, hjz⟩ | hchain
      · left; refine ⟨z, ?_, hjz⟩
        simp only [search, hi, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
        exact ⟨y, child, hz⟩
      · exact Or.inr (.step hyr hf hchain)

def outputCover (edges : List (Edge V)) (vs : List V)
    (dict : Input V → List (Input V)) (k : Nat) : Input V :=
  compl (best (size vs) empty (search edges vs dict k full))

omit [DecidableEq V] in
theorem output_verified (edges : List (Edge V)) (vs : List V)
    (dict : Input V → List (Input V)) (k : Nat) : Covers edges (outputCover edges vs dict k) := by
  apply independent_complement
  rcases List.mem_cons.mp (best_mem (size vs) empty (search edges vs dict k full)) with he | hm
  · rw [he]
    exact List.all_eq_true.mpr fun e _ => by simp [empty]
  · exact search_independent edges vs dict k full _ hm

theorem output_size_le_support (edges : List (Edge V)) (vs : List V)
    (allVertices : ∀ v, v ∈ vs) (enc : Input V → A) (dec : A → Bool)
    (dict : Input V → List (Input V))
    (ready : ∀ r, independent edges r = false →
      ∃ e ∈ edges, Saturated vs enc r e (dict r))
    (zero : dec (enc empty) = false)
    (positive : ∀ e ∈ edges, dec (enc (edgeInput e)) = true)
    (j : Input V) (ignored : ∀ v, j v = true → Ignored (fun x => dec (enc x)) v)
    (k : Nat) (bound : ¬ FlipChain (fun x => dec (enc x)) (k + 1) full) :
    size vs (outputCover edges vs dict k) ≤ size vs (compl j) := by
  rcases search_hit_or_chain edges vs allVertices enc dec dict ready zero positive j ignored k
    full (fun _ _ => rfl) with ⟨y, hy, hj⟩ | chain
  · let winner := best (size vs) empty (search edges vs dict k full)
    have h₁ := size_mono vs hj
    have h₂ := best_ge (size vs) empty (search edges vs dict k full) y (List.mem_cons_of_mem _ hy)
    change size vs y ≤ size vs winner at h₂
    have h₃ := size_compl vs winner
    have h₄ := size_compl vs j
    change size vs (compl winner) ≤ size vs (compl j)
    omega
  · exact False.elim (bound chain)

/-- The low-weight symmetric route prunes a guessed support precisely when
its predictions disagree on two observed inputs with the same public image. -/
def collisionPrune (predict : C → Input V → Bool) (x y : Input V) (cs : List C) : List C :=
  cs.filter fun c => predict c x == predict c y

omit [DecidableEq V] in
theorem collision_keeps_fitting (enc : Input V → A) (dec : A → Bool)
    (predict : C → Input V → Bool) (x y : Input V) (cs : List C) {c : C}
    (hc : c ∈ cs) (imageEq : enc x = enc y)
    (fitX : predict c x = dec (enc x)) (fitY : predict c y = dec (enc y)) :
    c ∈ collisionPrune predict x y cs := by
  exact List.mem_filter.mpr ⟨hc, by simp [fitX, fitY, imageEq]⟩

section Build

variable [DecidableEq A]

private def max? {α : Type} (f : α → Nat) : List α → Option α
  | [] => none
  | h :: t => some (best f h t)

private theorem max_mem {α : Type} {f : α → Nat} {xs : List α} {x : α}
    (h : max? f xs = some x) : x ∈ xs := by
  cases xs with
  | nil => simp [max?] at h
  | cons a as =>
    simp only [max?, Option.some.injEq] at h
    subst x
    exact best_mem _ _ _

private theorem max_ge {α : Type} (f : α → Nat) {xs : List α} {x : α} (hx : x ∈ xs) :
    ∃ y, max? f xs = some y ∧ f x ≤ f y := by
  cases xs with
  | nil => simp at hx
  | cons a as => exact ⟨_, rfl, best_ge f a as x hx⟩

private def chooseAt (vs : List V) (enc : Input V → A) (xs : List (Input V)) (a : A) :=
  max? (size vs) (xs.filter fun x => enc x == a)

omit [DecidableEq V] in
private theorem chooseAt_mem {vs : List V} {enc : Input V → A} {xs : List (Input V)}
    {a : A} {x : Input V} (h : chooseAt vs enc xs a = some x) : x ∈ xs ∧ enc x = a := by
  rcases List.mem_filter.mp (max_mem h) with ⟨hx, he⟩
  exact ⟨hx, by simpa using he⟩

private def pack (vs : List V) (keys : List A) (enc : Input V → A) (pool : List (Input V)) :=
  keys.filterMap (chooseAt vs enc pool)

omit [DecidableEq V] in
private theorem pack_dominates (vs : List V) (keys : List A) (enc : Input V → A)
    (addresses : ∀ x, enc x ∈ keys) (pool : List (Input V)) (x : Input V) (hx : x ∈ pool) :
    ∃ y ∈ pack vs keys enc pool, enc y = enc x ∧ size vs x ≤ size vs y := by
  have hm : x ∈ pool.filter (fun y => enc y == enc x) := List.mem_filter.mpr ⟨hx, by simp⟩
  rcases max_ge (size vs) hm with ⟨y, hy, hs⟩
  have hkey : chooseAt vs enc pool (enc x) = some y := hy
  exact ⟨y, List.mem_filterMap.mpr ⟨enc x, addresses x, hkey⟩, (chooseAt_mem hkey).2, hs⟩

private def proposals (vs : List V) (r : Input V) (e : Edge V) (xs : List (Input V)) :=
  empty :: edgeInput e :: (xs ++ xs.flatMap fun x => (vs.filter r).map fun v => insert v x)

private def next (vs : List V) (keys : List A) (enc : Input V → A) (r : Input V)
    (e : Edge V) (xs : List (Input V)) := pack vs keys enc (proposals vs r e xs)

private def rankAt (vs : List V) (enc : Input V → A) (xs : List (Input V)) (a : A) : Nat :=
  match chooseAt vs enc xs a with
  | none => 0
  | some x => size vs x + 1

omit [DecidableEq V] in
private theorem rank_ge (vs : List V) (enc : Input V → A) (xs : List (Input V))
    (x : Input V) (hx : x ∈ xs) : size vs x + 1 ≤ rankAt vs enc xs (enc x) := by
  have hm : x ∈ xs.filter (fun y => enc y == enc x) := List.mem_filter.mpr ⟨hx, by simp⟩
  rcases max_ge (size vs) hm with ⟨y, hy, hs⟩
  have h : chooseAt vs enc xs (enc x) = some y := hy
  simp [rankAt, h, hs]

omit [DecidableEq V] in
private theorem rank_witness (vs : List V) (enc : Input V → A) (xs : List (Input V))
    (a : A) (h : 0 < rankAt vs enc xs a) :
    ∃ x ∈ xs, enc x = a ∧ rankAt vs enc xs a = size vs x + 1 := by
  cases hc : chooseAt vs enc xs a with
  | none => simp [rankAt, hc] at h
  | some x =>
    have ⟨hx, ha⟩ := chooseAt_mem hc
    exact ⟨x, hx, ha, by simp [rankAt, hc]⟩

private theorem old_proposal (vs : List V) (r : Input V) (e : Edge V)
    {xs : List (Input V)} {x : Input V} (hx : x ∈ xs) : x ∈ proposals vs r e xs := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))

private theorem insert_proposal (vs : List V) (r : Input V) (e : Edge V)
    {xs : List (Input V)} {x : Input V} (hx : x ∈ xs) {v : V}
    (hv : v ∈ vs) (hr : r v = true) : insert v x ∈ proposals vs r e xs := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, hr⟩, rfl⟩⟩)))

private theorem rank_step (vs : List V) (keys : List A) (enc : Input V → A)
    (addresses : ∀ x, enc x ∈ keys) (r : Input V) (e : Edge V) (xs : List (Input V)) (a : A) :
    rankAt vs enc xs a ≤ rankAt vs enc (next vs keys enc r e xs) a := by
  cases hr : rankAt vs enc xs a with
  | zero => omega
  | succ n =>
    rcases rank_witness vs enc xs a (by omega) with ⟨x, hx, ha, hsize⟩
    rcases pack_dominates vs keys enc addresses _ x (old_proposal vs r e hx) with
      ⟨y, hy, he, hxy⟩
    have h := rank_ge vs enc (next vs keys enc r e xs) y hy
    rw [he, ha] at h
    omega

private theorem edge_inside (r : Input V) (e : Edge V)
    (h : (r e.1 && r e.2) = true) : Sub (edgeInput e) r := by
  have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  intro v hv
  by_cases h₁' : v = e.1
  · simpa [h₁'] using h₁
  · by_cases h₂' : v = e.2
    · simpa [h₂'] using h₂
    · simp [edgeInput, insert, empty, h₁', h₂'] at hv

private theorem next_inside (vs : List V) (keys : List A) (enc : Input V → A)
    (r : Input V) (e : Edge V) (he : Sub (edgeInput e) r) {xs : List (Input V)}
    (hi : ∀ x ∈ xs, Sub x r) : ∀ x ∈ next vs keys enc r e xs, Sub x r := by
  intro x hx
  rcases List.mem_filterMap.mp hx with ⟨a, _, ha⟩
  have hp := (chooseAt_mem ha).1
  simp only [proposals, List.mem_cons, List.mem_append, List.mem_flatMap] at hp
  rcases hp with heq | heq | hold | ⟨u, hu, hm⟩
  · subst x; intro v hv; contradiction
  · subst x; exact he
  · exact hi x hold
  · rcases List.mem_map.mp hm with ⟨v, hv, rfl⟩
    have hr := (List.mem_filter.mp hv).2
    intro w hw
    by_cases hwv : w = v
    · simpa [hwv] using hr
    · exact hi u hu w (by simpa [insert, hwv] using hw)

private def sumOn (keys : List A) (f : A → Nat) : Nat := (keys.map f).sum

omit [DecidableEq A] in
private theorem sum_mono (keys : List A) {f g : A → Nat} (h : ∀ a, f a ≤ g a) :
    sumOn keys f ≤ sumOn keys g := by
  induction keys with
  | nil => simp [sumOn]
  | cons a as ih => exact Nat.add_le_add (h a) ih

omit [DecidableEq A] in
private theorem sum_same (keys : List A) {f g : A → Nat} (h : ∀ a, f a ≤ g a)
    (hs : sumOn keys f = sumOn keys g) : ∀ a ∈ keys, f a = g a := by
  induction keys with
  | nil => simp
  | cons key ks ih =>
    change f key + sumOn ks f = g key + sumOn ks g at hs
    have h₁ := h key
    have h₂ := sum_mono ks h
    intro a ha
    rcases List.mem_cons.mp ha with he | hm
    · subst a; omega
    · exact ih (by omega) a hm

private def volume (vs : List V) (keys : List A) (enc : Input V → A) (xs : List (Input V)) :=
  sumOn keys (rankAt vs enc xs)

omit [DecidableEq V] in
private theorem volume_bound (vs : List V) (keys : List A) (enc : Input V → A)
    (xs : List (Input V)) : volume vs keys enc xs ≤ keys.length * (vs.length + 1) := by
  induction keys with
  | nil => simp [volume, sumOn]
  | cons a as ih =>
    have hr : rankAt vs enc xs a ≤ vs.length + 1 := by
      cases hc : chooseAt vs enc xs a with
      | none => simp [rankAt, hc]
      | some x =>
        have hh : size vs x ≤ vs.length := List.countP_le_length
        simp [rankAt, hc, hh]
    change rankAt vs enc xs a + volume vs as enc xs ≤ _ 
    simp only [List.length_cons, Nat.succ_mul]
    omega

private theorem stable_saturated (vs : List V) (keys : List A) (enc : Input V → A)
    (addresses : ∀ x, enc x ∈ keys) (r : Input V) (e : Edge V) (xs : List (Input V))
    (hi : ∀ x ∈ xs, Sub x r)
    (hs : volume vs keys enc xs = volume vs keys enc (next vs keys enc r e xs)) :
    Saturated vs enc r e xs := by
  have hr := sum_same keys (rank_step vs keys enc addresses r e xs) hs
  have matched : ∀ x ∈ proposals vs r e xs,
      ∃ y ∈ xs, enc y = enc x ∧ size vs x ≤ size vs y := by
    intro x hx
    rcases pack_dominates vs keys enc addresses _ x hx with ⟨u, hu, he, hsu⟩
    have rank := rank_ge vs enc (next vs keys enc r e xs) u hu
    rw [he, ← hr (enc x) (addresses x)] at rank
    rcases rank_witness vs enc xs (enc x) (by omega) with ⟨y, hy, heq, hsize⟩
    exact ⟨y, hy, heq, by omega⟩
  refine ⟨hi, ?_, ?_, ?_⟩
  · rcases matched empty List.mem_cons_self with ⟨x, hx, h, _⟩
    exact ⟨x, hx, h⟩
  · rcases matched (edgeInput e) (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨x, hx, h, _⟩
    exact ⟨x, hx, h⟩
  · intro x hx v hv hr _
    exact matched _ (insert_proposal vs r e hx hv hr)

private def stabilize {α : Type} (score : α → Nat) (advance : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x =>
    let y := advance x
    if score x = score y then x else stabilize score advance k y

private theorem stabilize_good {α : Type} (score : α → Nat) (advance : α → α)
    (good valid : α → Prop) (cap : Nat) (bounded : ∀ x, score x ≤ cap)
    (mono : ∀ x, score x ≤ score (advance x)) (keep : ∀ x, valid x → valid (advance x))
    (fixed : ∀ x, valid x → score x = score (advance x) → good x)
    (k : Nat) (x : α) (hv : valid x) (fuel : cap < score x + k) :
    good (stabilize score advance k x) := by
  induction k generalizing x with
  | zero => have := bounded x; omega
  | succ k ih =>
    simp only [stabilize]
    split
    next he => exact fixed x hv he
    next he =>
      have := mono x
      exact ih (advance x) (keep x hv) (by omega)

/-- A deterministic saturation routine. Every round packs at most one
representative per listed address. An occupied address contributes its size
plus one to the integer potential. -/
def dictionary (vs : List V) (keys : List A) (enc : Input V → A)
    (r : Input V) (e : Edge V) : List (Input V) :=
  stabilize (volume vs keys enc) (next vs keys enc r e) (keys.length * (vs.length + 1) + 1) []

private theorem stabilize_length {α : Type} (score : List α → Nat)
    (advance : List α → List α) (cap : Nat) (bounded : ∀ xs, (advance xs).length ≤ cap)
    (fuel : Nat) (xs : List α) (h : xs.length ≤ cap) :
    (stabilize score advance fuel xs).length ≤ cap := by
  induction fuel generalizing xs with
  | zero => exact h
  | succ k ih =>
    simp only [stabilize]
    split
    · exact h
    · exact ih (advance xs) (bounded xs)

theorem dictionary_length_le (vs : List V) (keys : List A) (enc : Input V → A)
    (r : Input V) (e : Edge V) : (dictionary vs keys enc r e).length ≤ keys.length := by
  apply stabilize_length
  · intro xs; exact List.length_filterMap_le _ _
  · simp

theorem dictionary_saturated (vs : List V) (keys : List A) (enc : Input V → A)
    (addresses : ∀ x, enc x ∈ keys) (r : Input V) (e : Edge V)
    (inside : Sub (edgeInput e) r) : Saturated vs enc r e (dictionary vs keys enc r e) := by
  apply stabilize_good (volume vs keys enc) (next vs keys enc r e)
    (Saturated vs enc r e) (fun xs => ∀ x ∈ xs, Sub x r) (keys.length * (vs.length + 1))
  · exact volume_bound vs keys enc
  · exact fun xs => sum_mono keys (rank_step vs keys enc addresses r e xs)
  · exact fun _ => next_inside vs keys enc r e inside
  · exact stable_saturated vs keys enc addresses r e
  · simp
  · omega

def graphDictionary (edges : List (Edge V)) (vs : List V) (keys : List A)
    (enc : Input V → A) (r : Input V) : List (Input V) :=
  match edges.find? (fun e => r e.1 && r e.2) with
  | none => []
  | some e => dictionary vs keys enc r e

theorem graphDictionary_ready (edges : List (Edge V)) (vs : List V) (keys : List A)
    (enc : Input V → A) (addresses : ∀ x, enc x ∈ keys)
    (r : Input V) (hi : independent edges r = false) :
    ∃ e ∈ edges, Saturated vs enc r e (graphDictionary edges vs keys enc r) := by
  cases he : edges.find? (fun e => r e.1 && r e.2) with
  | none =>
    have h : independent edges r = true := List.all_eq_true.mpr fun e hm => by
      have hh := List.find?_eq_none.mp he e hm
      cases h₁ : r e.1 <;> cases h₂ : r e.2 <;> simp_all
    rw [h] at hi; contradiction
  | some e =>
    refine ⟨e, List.mem_of_find?_eq_some he, ?_⟩
    simp only [graphDictionary, he]
    have hit : (fun p : Edge V => r p.1 && r p.2) e = true :=
      List.find?_some (p := fun p : Edge V => r p.1 && r p.2) he
    exact dictionary_saturated vs keys enc addresses r e (edge_inside r e hit)

/-- The end-to-end conclusion uses only the graph, finite alphabets, forward
encoder and alternation budget in the returned object. The decoder and ignored
vertices are quantified in its certificate. -/
theorem forward_cover_guarantee (edges : List (Edge V)) (vs : List V)
    (allVertices : ∀ v, v ∈ vs) (keys : List A) (enc : Input V → A)
    (addresses : ∀ x, enc x ∈ keys) (dec : A → Bool) (zero : dec (enc empty) = false)
    (positive : ∀ e ∈ edges, dec (enc (edgeInput e)) = true) (j : Input V)
    (ignored : ∀ v, j v = true → Ignored (fun x => dec (enc x)) v)
    (k : Nat) (bound : ¬ FlipChain (fun x => dec (enc x)) (k + 1) full) :
    let out := outputCover edges vs (graphDictionary edges vs keys enc) k
    Covers edges out ∧ size vs out ≤ size vs (compl j) := by
  exact ⟨output_verified _ _ _ _, output_size_le_support edges vs allVertices enc dec _
    (graphDictionary_ready edges vs keys enc addresses) zero positive j ignored k bound⟩

end Build

private def smallVertices : List (Fin 3) := [0, 1, 2]
private def smallEdges : List (Edge (Fin 3)) := [(0, 1), (0, 2)]
private def noisy (x : Input (Fin 3)) : Bool × Bool := (x 0, x 1)
private def fourKeys := [(false, false), (false, true), (true, false), (true, true)]

example : smallVertices.map (outputCover smallEdges smallVertices
    (graphDictionary smallEdges smallVertices fourKeys noisy) 1) = [true, false, false] := by decide

private def twoStars : List (Edge (Fin 8)) := [(0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7)]
private def eight : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
private def parity (x : Input (Fin 8)) := x 0 != x 1
private def starResult (k : Nat) :=
  eight.map (outputCover twoStars eight (graphDictionary twoStars eight [false, true] parity) k)

set_option maxRecDepth 10000 in
example : starResult 2 = [true, true, false, false, false, false, false, false] := by decide

end Monograph.CoverDescent
