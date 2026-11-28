import McspLean.B2Circuit
import McspLean.AffinePairTest

/-!
# Affine Embeddings, Hyperplane Substitutions & `R_t(f)`

Zero-dependency Lean 4 formalization of:
1. Coordinate omission/insertion (`skipIdx`, `unskipIdx`) and $\mathbb{F}_2$-linear parities
   (`xorMask`, `popcount`) with permutation invariance over `Nodup` lists.
2. Injective affine maps (`AffineEmb m n`), hyperplane substitutions (`substMap`, `substEmb`),
   and the affine pair-test condition `R_t t f`.
3. Non-affineness / essentiality consequences of `CoordPairRich`.
4. Exact circuit restriction (`restrictPrimary`, 0 extra gates) and primary parity inlining
   (`xorChainGates`, `inlinePrimaryParity`, `popcount mask - 1` extra gates).
-/

namespace McspLean

/-! ### Boolean XOR & `Nodup` List Folding Utilities -/

theorem bool_xor_assoc (a b c : Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_xor_comm (a b : Bool) : (a ^^ b) = (b ^^ a) := by
  cases a <;> cases b <;> rfl

theorem bool_xor_self (a : Bool) : (a ^^ a) = false := by
  cases a <;> rfl

theorem bool_xor_false (a : Bool) : (a ^^ false) = a := by
  cases a <;> rfl

theorem bool_false_xor (a : Bool) : (false ^^ a) = a := by
  cases a <;> rfl

theorem list_split_mem {α : Type} [DecidableEq α] (x : α) (l : List α) (hx : x ∈ l) :
    ∃ lA lB : List α, l = lA ++ x :: lB := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · exact ⟨[], ys, rfl⟩
    · rcases ih hys with ⟨lA, lB, rfl⟩
      exact ⟨y :: lA, lB, rfl⟩

theorem nodup_append_iff {α : Type} (lA lB : List α) :
    (lA ++ lB).Nodup ↔ lA.Nodup ∧ lB.Nodup ∧ (∀ z, z ∈ lA → z ∉ lB) := by
  induction lA with
  | nil => simp
  | cons y ys ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or]
    rw [ih]
    constructor
    · rintro ⟨⟨hy1, hy2⟩, hys, hB, hdisj⟩
      refine ⟨⟨hy1, hys⟩, hB, ?_⟩
      intro z hz
      rcases hz with rfl | hzs
      · exact hy2
      · exact hdisj z hzs
    · rintro ⟨⟨hy1, hys⟩, hB, hdisj⟩
      exact ⟨⟨hy1, hdisj y (Or.inl rfl)⟩, hys, hB, fun z hzs => hdisj z (Or.inr hzs)⟩

theorem filter_length_eq_of_nodup_equiv {α : Type} [DecidableEq α] (p : α → Bool)
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    (l1.filter p).length = (l2.filter p).length := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List α) := (heq y).mpr List.mem_cons_self
      simp at this
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    have hx2 : x ∈ l2 := (heq x).mp List.mem_cons_self
    rcases list_split_mem x l2 hx2 with ⟨lA, lB, rfl⟩
    have hnd2 := (nodup_append_iff lA (x :: lB)).mp h2
    have hxB := (List.nodup_cons.mp hnd2.2.1).1
    have hBnd := (List.nodup_cons.mp hnd2.2.1).2
    have hxA : x ∉ lA := fun h => hnd2.2.2 x h List.mem_cons_self
    have hAB_nd : (lA ++ lB).Nodup := (nodup_append_iff lA lB).mpr
      ⟨hnd2.1, hBnd, fun z hz hzb => hnd2.2.2 z hz (List.mem_cons_of_mem x hzb)⟩
    have heq' : ∀ y, y ∈ xs ↔ y ∈ lA ++ lB := by
      intro y
      have hy := heq y
      simp only [List.mem_cons, List.mem_append] at hy ⊢
      constructor
      · intro hys
        have hyx : y ≠ x := fun h => h1.1 (h ▸ hys)
        rcases hy.mp (Or.inr hys) with hA | rfl | hB
        · exact Or.inl hA
        · exact absurd rfl hyx
        · exact Or.inr hB
      · intro hAB
        have hyx : y ≠ x := by
          rintro rfl
          rcases hAB with hA | hB
          · exact hxA hA
          · exact hxB hB
        have hmem : y ∈ lA ∨ y = x ∨ y ∈ lB := by
          rcases hAB with hA | hB
          · exact Or.inl hA
          · exact Or.inr (Or.inr hB)
        rcases hy.mpr hmem with rfl | hys
        · exact absurd rfl hyx
        · exact hys
    have hrec := ih (lA ++ lB) h1.2 hAB_nd heq'
    simp only [List.filter_cons, List.filter_append, List.length_append] at hrec ⊢
    cases p x <;> simp <;> omega

def listXor {α : Type} (l : List α) (f : α → Bool) : Bool :=
  l.foldl (fun acc x => acc ^^ f x) false

theorem listXor_shift {α : Type} (l : List α) (f : α → Bool) (a : Bool) :
    l.foldl (fun acc x => acc ^^ f x) a = (a ^^ listXor l f) := by
  induction l generalizing a with
  | nil => simp [listXor]
  | cons x xs ih =>
    unfold listXor
    simp only [List.foldl_cons, bool_false_xor]
    rw [ih (a ^^ f x), ih (f x), bool_xor_assoc]

theorem listXor_nil {α : Type} (f : α → Bool) : listXor [] f = false := rfl

theorem listXor_cons {α : Type} (x : α) (xs : List α) (f : α → Bool) :
    listXor (x :: xs) f = (f x ^^ listXor xs f) := by
  unfold listXor
  simp only [List.foldl_cons, bool_false_xor]
  exact listXor_shift xs f (f x)

theorem listXor_append {α : Type} (l1 l2 : List α) (f : α → Bool) :
    listXor (l1 ++ l2) f = (listXor l1 f ^^ listXor l2 f) := by
  induction l1 with
  | nil => simp [listXor_nil]
  | cons x xs ih =>
    simp only [List.cons_append, listXor_cons, ih, bool_xor_assoc]

theorem listXor_xor {α : Type} (l : List α) (f g : α → Bool) :
    listXor l (fun x => f x ^^ g x) = (listXor l f ^^ listXor l g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listXor_cons, ih]
    cases f x <;> cases g x <;> cases listXor xs f <;> cases listXor xs g <;> rfl

theorem listXor_false {α : Type} (l : List α) : listXor l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons _ xs ih => rw [listXor_cons, ih]; rfl

theorem listXor_map {α β : Type} (l : List α) (g : α → β) (f : β → Bool) :
    listXor (l.map g) f = listXor l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listXor_cons, ih]

theorem listXor_eq_of_nodup_equiv {α : Type} [DecidableEq α] (f : α → Bool)
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    listXor l1 f = listXor l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List α) := (heq y).mpr List.mem_cons_self
      simp at this
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    have hx2 : x ∈ l2 := (heq x).mp List.mem_cons_self
    rcases list_split_mem x l2 hx2 with ⟨lA, lB, rfl⟩
    have hnd2 := (nodup_append_iff lA (x :: lB)).mp h2
    have hxB := (List.nodup_cons.mp hnd2.2.1).1
    have hBnd := (List.nodup_cons.mp hnd2.2.1).2
    have hxA : x ∉ lA := fun h => hnd2.2.2 x h List.mem_cons_self
    have hAB_nd : (lA ++ lB).Nodup := (nodup_append_iff lA lB).mpr
      ⟨hnd2.1, hBnd, fun z hz hzb => hnd2.2.2 z hz (List.mem_cons_of_mem x hzb)⟩
    have heq' : ∀ y, y ∈ xs ↔ y ∈ lA ++ lB := by
      intro y
      have hy := heq y
      simp only [List.mem_cons, List.mem_append] at hy ⊢
      constructor
      · intro hys
        have hyx : y ≠ x := fun h => h1.1 (h ▸ hys)
        rcases hy.mp (Or.inr hys) with hA | rfl | hB
        · exact Or.inl hA
        · exact absurd rfl hyx
        · exact Or.inr hB
      · intro hAB
        have hyx : y ≠ x := by
          rintro rfl
          rcases hAB with hA | hB
          · exact hxA hA
          · exact hxB hB
        have hmem : y ∈ lA ∨ y = x ∨ y ∈ lB := by
          rcases hAB with hA | hB
          · exact Or.inl hA
          · exact Or.inr (Or.inr hB)
        rcases hy.mpr hmem with rfl | hys
        · exact absurd rfl hyx
        · exact hys
    have hrec := ih (lA ++ lB) h1.2 hAB_nd heq'
    rw [listXor_cons, hrec, listXor_append, listXor_append, listXor_cons]
    cases f x <;> cases listXor lA f <;> cases listXor lB f <;> rfl

/-! ### Coordinate Omission (`skipIdx` / `unskipIdx`), `xorMask`, and `popcount` -/

/-- Insert a gap at coordinate `p : Fin (k + 1)`. -/
def skipIdx {k : Nat} (p : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipIdx_ne {k : Nat} (p : Fin (k + 1)) (i : Fin k) : skipIdx p i ≠ p := by
  unfold skipIdx
  by_cases h : i.val < p.val
  · simp only [h, ↓reduceDIte]; intro heq; have := congrArg Fin.val heq; simp at this; omega
  · simp only [h, ↓reduceDIte]; intro heq; have := congrArg Fin.val heq; simp at this; omega

theorem skipIdx_inj {k : Nat} (p : Fin (k + 1)) {i j : Fin k} (h : skipIdx p i = skipIdx p j) :
    i = j := by
  have hv := congrArg Fin.val h
  unfold skipIdx at hv
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val <;>
    simp only [hi, hj, ↓reduceDIte] at hv <;> apply Fin.ext <;> omega

/-- Inverse of `skipIdx p` on coordinates `r ≠ p`. -/
def unskipIdx {k : Nat} (p : Fin (k + 1)) (r : Fin (k + 1)) (hr : r ≠ p) : Fin k :=
  if h : r.val < p.val then
    ⟨r.val, by have := p.isLt; omega⟩
  else
    ⟨r.val - 1, by
      have hne : r.val ≠ p.val := fun h' => hr (Fin.ext h')
      have := r.isLt; omega⟩

theorem skipIdx_unskipIdx {k : Nat} (p : Fin (k + 1)) (r : Fin (k + 1)) (hr : r ≠ p) :
    skipIdx p (unskipIdx p r hr) = r := by
  unfold skipIdx unskipIdx
  have hne : r.val ≠ p.val := fun h => hr (Fin.ext h)
  by_cases h : r.val < p.val
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    have h2 : ¬ (r.val - 1 < p.val) := by omega
    simp only [h2, ↓reduceDIte]
    apply Fin.ext; simp; omega

theorem unskipIdx_skipIdx {k : Nat} (p : Fin (k + 1)) (i : Fin k) :
    unskipIdx p (skipIdx p i) (skipIdx_ne p i) = i := by
  apply skipIdx_inj p
  exact skipIdx_unskipIdx p (skipIdx p i) (skipIdx_ne p i)

/-- Parity of coordinates selected by `mask`. -/
def xorMask {n : Nat} (mask : Fin n → Bool) (x : Fin n → Bool) : Bool :=
  listXor (List.finRange n) (fun i => if mask i then x i else false)

/-- Hamming weight (number of `true` entries) of `mask`. -/
def popcount {n : Nat} (mask : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun i => mask i)).length

theorem xorMask_zero {n : Nat} (x : Fin n → Bool) : xorMask (fun _ => false) x = false := by
  unfold xorMask
  simpa using listXor_false (List.finRange n)

theorem xorMask_xor_mask {n : Nat} (m1 m2 x : Fin n → Bool) :
    xorMask (fun i => m1 i ^^ m2 i) x = (xorMask m1 x ^^ xorMask m2 x) := by
  unfold xorMask
  have hfn : (fun i => if (m1 i ^^ m2 i) = true then x i else false) =
      (fun i => (if m1 i = true then x i else false) ^^ (if m2 i = true then x i else false)) := by
    funext i; cases m1 i <;> cases m2 i <;> cases x i <;> rfl
  rw [hfn, listXor_xor]

theorem xorMask_xor_input {n : Nat} (mask x y : Fin n → Bool) :
    xorMask mask (fun i => x i ^^ y i) = (xorMask mask x ^^ xorMask mask y) := by
  unfold xorMask
  have hfn : (fun i => if mask i = true then (x i ^^ y i) else false) =
      (fun i => (if mask i = true then x i else false) ^^ (if mask i = true then y i else false)) := by
    funext i; cases mask i <;> cases x i <;> cases y i <;> rfl
  rw [hfn, listXor_xor]

theorem xorMask_xor3 {n : Nat} (mask x y z : Fin n → Bool) :
    xorMask mask (fun i => (x i ^^ y i) ^^ z i) =
      ((xorMask mask x ^^ xorMask mask y) ^^ xorMask mask z) := by
  have h1 := xorMask_xor_input mask (fun i => x i ^^ y i) z
  have h2 := xorMask_xor_input mask x y
  rw [h1, h2]

theorem xorMask_single {n : Nat} (p : Fin n) (x : Fin n → Bool) :
    xorMask (fun i => i == p) x = x p := by
  unfold xorMask
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      listXor l (fun i => if (i == p) = true then x i else false) =
        if p ∈ l then x p else false := by
    intro l hnd
    induction l with
    | nil => simp [listXor_nil]
    | cons y ys ih =>
      rw [List.nodup_cons] at hnd
      rw [listXor_cons, ih hnd.2]
      by_cases hyp : y = p
      · subst hyp; simp [hnd.1]
      · have hne : (y == p) = false := by simp [hyp]
        have hpy : p ≠ y := fun h => hyp h.symm
        simp [hne, hpy]
  simpa [List.mem_finRange] using hgen (List.finRange n) (List.nodup_finRange n)

theorem popcount_single {n : Nat} (p : Fin n) :
    popcount (fun i => i == p) = 1 := by
  unfold popcount
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      (l.filter (fun i => i == p)).length = if p ∈ l then 1 else 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons y ys ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.filter_cons]
      by_cases hyp : y = p
      · subst hyp
        have hb : (y == y) = true := by simp
        simp only [hb, ↓reduceIte, List.length_cons, List.mem_cons, true_or]
        rw [ih hnd.2]; simp [hnd.1]
      · have hb : (y == p) = false := by simp [hyp]
        have hpy : p ≠ y := fun h => hyp h.symm
        simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hpy, false_or]
        exact ih hnd.2
  simpa [List.mem_finRange] using hgen (List.finRange n) (List.nodup_finRange n)

theorem popcount_xor_le {n : Nat} (m1 m2 : Fin n → Bool) :
    popcount (fun i => m1 i ^^ m2 i) ≤ popcount m1 + popcount m2 := by
  unfold popcount
  have hgen : ∀ (l : List (Fin n)),
      (l.filter (fun i => m1 i ^^ m2 i)).length ≤
        (l.filter (fun i => m1 i)).length + (l.filter (fun i => m2 i)).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases m1 x <;> cases m2 x <;> simp <;> omega
  exact hgen (List.finRange n)

theorem popcount_eq_zero_iff {n : Nat} (mask : Fin n → Bool) :
    popcount mask = 0 ↔ ∀ i : Fin n, mask i = false := by
  unfold popcount
  constructor
  · intro h0 i
    have hnil : (List.finRange n).filter (fun j => mask j) = [] := List.eq_nil_of_length_eq_zero h0
    cases hmi : mask i
    · rfl
    · have hmem : i ∈ (List.finRange n).filter (fun j => mask j) :=
        List.mem_filter.mpr ⟨List.mem_finRange i, hmi⟩
      rw [hnil] at hmem; simp at hmem
  · intro hall
    have hnil : (List.finRange n).filter (fun j => mask j) = [] := by
      have hgen : ∀ l : List (Fin n), (∀ x ∈ l, mask x = false) → l.filter mask = [] := by
        intro l h; induction l with
        | nil => rfl
        | cons y ys ih =>
          simp [h y List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem y hz))]
      exact hgen _ (fun x _ => hall x)
    rw [hnil]; rfl

theorem popcount_eq_one_iff {n : Nat} (mask : Fin n → Bool) :
    popcount mask = 1 → ∃ p : Fin n, ∀ i : Fin n, mask i = (i == p) := by
  unfold popcount
  intro h1
  cases hf : (List.finRange n).filter (fun j => mask j) with
  | nil => rw [hf] at h1; simp at h1
  | cons p rest =>
    rw [hf] at h1
    simp only [List.length_cons] at h1
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    refine ⟨p, fun i => ?_⟩
    have hp : mask p = true := by
      have hmem : p ∈ (List.finRange n).filter (fun j => mask j) := by rw [hf]; exact List.mem_cons_self
      exact (List.mem_filter.mp hmem).2
    by_cases hip : i = p
    · subst hip; simp [hp]
    · have hb : (i == p) = false := by simp [hip]
      rw [hb]
      cases hmi : mask i
      · rfl
      · have hmem : i ∈ (List.finRange n).filter (fun j => mask j) :=
          List.mem_filter.mpr ⟨List.mem_finRange i, hmi⟩
        rw [hf, List.mem_singleton] at hmem
        exact absurd hmem hip

/-- Decomposition of `List.finRange (k + 1)` into `p :: (List.finRange k).map (skipIdx p)`. -/
private theorem finRange_skip_equiv {k : Nat} (p : Fin (k + 1)) :
    (p :: (List.finRange k).map (skipIdx p)).Nodup ∧
    (∀ r : Fin (k + 1), r ∈ List.finRange (k + 1) ↔ r ∈ p :: (List.finRange k).map (skipIdx p)) := by
  have hmap_nd : ∀ (l : List (Fin k)), l.Nodup → (l.map (skipIdx p)).Nodup := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      exact ⟨fun ⟨y, hy, heq⟩ => hnd.1 (skipIdx_inj p heq ▸ hy), ih hnd.2⟩
  refine ⟨?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, hmap_nd (List.finRange k) (List.nodup_finRange k)⟩
    simp only [List.mem_map]; rintro ⟨i, _, hi⟩
    exact skipIdx_ne p i hi
  · intro r
    simp only [List.mem_finRange, List.mem_cons, List.mem_map, true_and, true_iff]
    by_cases hrp : r = p
    · exact Or.inl hrp
    · exact Or.inr ⟨unskipIdx p r hrp, skipIdx_unskipIdx p r hrp⟩

theorem popcount_split {k : Nat} (p : Fin (k + 1)) (mask : Fin (k + 1) → Bool) :
    popcount mask =
      (if mask p then 1 else 0) + popcount (fun i : Fin k => mask (skipIdx p i)) := by
  unfold popcount
  have ⟨hnd, heq⟩ := finRange_skip_equiv p
  rw [filter_length_eq_of_nodup_equiv mask (List.finRange (k + 1))
        (p :: (List.finRange k).map (skipIdx p)) (List.nodup_finRange (k + 1)) hnd heq]
  simp only [List.filter_cons]
  have hmap_filter : ∀ (l : List (Fin k)),
      ((l.map (skipIdx p)).filter mask).length = (l.filter (fun i => mask (skipIdx p i))).length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      cases mask (skipIdx p x) <;> simp [ih]
  cases mask p <;> simp [hmap_filter] <;> omega

theorem xorMask_split {k : Nat} (p : Fin (k + 1)) (mask y : Fin (k + 1) → Bool) :
    xorMask mask y =
      ((if mask p then y p else false) ^^
        xorMask (fun i : Fin k => mask (skipIdx p i)) (fun i : Fin k => y (skipIdx p i))) := by
  unfold xorMask
  have ⟨hnd, heq⟩ := finRange_skip_equiv p
  rw [listXor_eq_of_nodup_equiv (fun r => if mask r then y r else false)
        (List.finRange (k + 1)) (p :: (List.finRange k).map (skipIdx p))
        (List.nodup_finRange (k + 1)) hnd heq]
  rw [listXor_cons, listXor_map]

/-! ### Injective Affine Maps (`AffineEmb`) and `R_t(f)` -/

/-- An injective affine map `φ : 𝔽₂ᵐ → 𝔽₂ⁿ`. Over `𝔽₂`, affinity is characterized by
    `φ(x ⊕ y ⊕ z) = φ(x) ⊕ φ(y) ⊕ φ(z)` coordinatewise. -/
structure AffineEmb (m n : Nat) where
  eval   : (Fin m → Bool) → (Fin n → Bool)
  affine : ∀ (x y z : Fin m → Bool) (r : Fin n),
             eval (fun i => (x i ^^ y i) ^^ z i) r = ((eval x r ^^ eval y r) ^^ eval z r)
  inj    : ∀ (x y : Fin m → Bool), eval x = eval y → x = y

namespace AffineEmb

def id (n : Nat) : AffineEmb n n where
  eval   := fun x => x
  affine := fun _ _ _ _ => rfl
  inj    := fun _ _ h => h

def comp {m k n : Nat} (φ : AffineEmb m k) (ψ : AffineEmb k n) : AffineEmb m n where
  eval   := fun x => ψ.eval (φ.eval x)
  affine := fun x y z r => by
    have hφ : φ.eval (fun i => (x i ^^ y i) ^^ z i) =
        fun j => (φ.eval x j ^^ φ.eval y j) ^^ φ.eval z j := funext (φ.affine x y z)
    rw [hφ]
    exact ψ.affine (φ.eval x) (φ.eval y) (φ.eval z) r
  inj    := fun x y h => φ.inj x y (ψ.inj _ _ h)

end AffineEmb

/-- Affine hyperplane substitution: solve primary `p` as `b ^^ xorMask mask x`,
    mapping the remaining `k` coordinates identically via `unskipIdx p`. -/
def substMap {k : Nat} (p : Fin (k + 1)) (mask : Fin k → Bool) (b : Bool)
    (x : Fin k → Bool) : Fin (k + 1) → Bool :=
  fun r => if h : r = p then (b ^^ xorMask mask x) else x (unskipIdx p r h)

theorem substMap_p {k : Nat} (p : Fin (k + 1)) (mask : Fin k → Bool) (b : Bool)
    (x : Fin k → Bool) : substMap p mask b x p = (b ^^ xorMask mask x) := by
  simp [substMap]

theorem substMap_skip {k : Nat} (p : Fin (k + 1)) (mask : Fin k → Bool) (b : Bool)
    (x : Fin k → Bool) (i : Fin k) : substMap p mask b x (skipIdx p i) = x i := by
  simp only [substMap, skipIdx_ne p i, ↓reduceDIte, unskipIdx_skipIdx]

/-- Every hyperplane substitution is an `AffineEmb k (k + 1)`. -/
def substEmb {k : Nat} (p : Fin (k + 1)) (mask : Fin k → Bool) (b : Bool) :
    AffineEmb k (k + 1) where
  eval   := substMap p mask b
  affine := fun x y z r => by
    unfold substMap
    by_cases hr : r = p
    · simp only [hr, ↓reduceDIte, xorMask_xor3]
      cases b <;> cases xorMask mask x <;> cases xorMask mask y <;> cases xorMask mask z <;> rfl
    · simp only [hr, ↓reduceDIte]
  inj    := fun x y h => by
    funext i
    have hi := congrFun h (skipIdx p i)
    simpa [substMap_skip] using hi

/-- **The Affine Pair-Test Condition `R_t(f)` (Monograph §1 / Theorem I-v8A):**
    On every affine subspace of codimension at most `t` (dimension `m ≥ n - t`), every ordered
    affine coordinate chart passes the odd-weight + parity pair test (`CoordPairRich`). -/
def R_t {n : Nat} (t : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (m : Nat), n - t ≤ m → ∀ (φ : AffineEmb m n), CoordPairRich (fun x => f (φ.eval x))

theorem R_t_zero {n : Nat} {f : (Fin n → Bool) → Bool} (hR : R_t 0 f) : CoordPairRich f :=
  hR n (by omega) (AffineEmb.id n)

theorem R_t_coordPairRich {n t : Nat} {f : (Fin n → Bool) → Bool} (hR : R_t t f) :
    CoordPairRich f :=
  hR n (by omega) (AffineEmb.id n)

theorem R_t_restrict {k t : Nat} {f : (Fin (k + 1) → Bool) → Bool}
    (hR : R_t (t + 1) f) (ψ : AffineEmb k (k + 1)) :
    R_t t (fun x => f (ψ.eval x)) := by
  intro m hm φ
  have hm' : (k + 1) - (t + 1) ≤ m := by omega
  exact hR m hm' (φ.comp ψ)

/-! ### Immediate Consequences of `CoordPairRich` -/

/-- No affine function satisfies `CoordPairRich` (on `m ≥ 2` variables). -/
theorem coordPairRich_not_affine {m : Nat} (hm : 2 ≤ m) {f : (Fin m → Bool) → Bool}
    (hrich : CoordPairRich f) (b : Bool) (mask : Fin m → Bool)
    (haff : ∀ x, f x = (b ^^ xorMask mask x)) : False := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  rcases (hrich i0 i1 hi01).1 with ⟨y, hodd⟩
  have hsq : ∀ a0 b0 : Bool,
      set2 y i0 i1 a0 b0 = fun r =>
        ((set2 y i0 i1 false false r ^^ (if r == i0 then a0 else false)) ^^
          (if r == i1 then b0 else false)) := by
    intro a0 b0; funext r
    by_cases h0 : r = i0 <;> by_cases h1 : r = i1
    · subst h0; exact absurd h1 hi01
    · subst h0; simp [set2_i y hi01, h1]
    · subst h1; simp [set2_j, h0]
    · simp [set2_other y h0 h1, h0, h1]
  have hval : ∀ a0 b0 : Bool,
      f (set2 y i0 i1 a0 b0) =
        ((f (set2 y i0 i1 false false) ^^ (if mask i0 then a0 else false)) ^^
          (if mask i1 then b0 else false)) := by
    intro a0 b0
    rw [haff, haff, hsq a0 b0, xorMask_xor3]
    have hxm : ∀ (p : Fin m) (v : Bool),
        xorMask mask (fun r => if r == p then v else false) = (if mask p then v else false) := by
      intro p v
      cases v
      · unfold xorMask
        have : (fun r : Fin m => if mask r = true then (if (r == p) = true then false else false) else false) =
               (fun _ => false) := by funext r; cases mask r <;> cases (r == p) <;> rfl
        rw [this, listXor_false]; cases mask p <;> rfl
      · unfold xorMask
        have : (fun r : Fin m => if mask r = true then (if (r == p) = true then true else false) else false) =
               (fun r : Fin m => if (r == p) = true then mask r else false) := by
          funext r; cases mask r <;> cases (r == p) <;> rfl
        rw [this]
        have hsing := xorMask_single p mask
        unfold xorMask at hsing
        rw [hsing]; cases mask p <;> rfl
    rw [hxm i0 a0, hxm i1 b0]
    cases b <;> cases xorMask mask (set2 y i0 i1 false false) <;>
      cases (if mask i0 then a0 else false) <;> cases (if mask i1 then b0 else false) <;> rfl
  rw [hval false true, hval true false, hval true true] at hodd
  simp only [isOddWeight] at hodd
  generalize f (set2 y i0 i1 false false) = b0 at hodd
  generalize mask i0 = m0 at hodd
  generalize mask i1 = m1 at hodd
  cases b0 <;> cases m0 <;> cases m1 <;> simp at hodd

theorem coordPairRich_not_const {m : Nat} (hm : 2 ≤ m) {f : (Fin m → Bool) → Bool}
    (hrich : CoordPairRich f) (b : Bool) (hconst : ∀ x, f x = b) : False :=
  coordPairRich_not_affine hm hrich b (fun _ => false) (fun x => by
    rw [hconst, xorMask_zero, bool_xor_false])

theorem coordPairRich_not_literal {m : Nat} (hm : 2 ≤ m) {f : (Fin m → Bool) → Bool}
    (hrich : CoordPairRich f) (p : Fin m) (neg : Bool)
    (hlit : ∀ x, f x = Op2.applyNeg neg (x p)) : False :=
  coordPairRich_not_affine hm hrich neg (fun i => i == p) (fun x => by
    rw [hlit, xorMask_single]; cases neg <;> cases x p <;> rfl)

theorem coordPairRich_essential {m : Nat} (hm : 2 ≤ m) {f : (Fin m → Bool) → Bool}
    (hrich : CoordPairRich f) (i : Fin m) :
    ∃ x : Fin m → Bool, f (setCoord x i false) ≠ f (setCoord x i true) := by
  let j : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro h; have hv := congrArg Fin.val h
    by_cases h0 : i.val = 0 <;> simp [j, h0] at hv <;> omega
  rcases (hrich i j hij).1 with ⟨y, hodd⟩
  exact Classical.byContradiction (fun hno => by
    have hall : ∀ x, f (setCoord x i false) = f (setCoord x i true) := fun x =>
      Classical.byContradiction (fun hne => hno ⟨x, hne⟩)
    have hsame : ∀ b, f (set2 y i j false b) = f (set2 y i j true b) := by
      intro b
      have hs1 : set2 y i j false b = setCoord (setCoord y j b) i false := by
        funext r; by_cases hrj : r = j <;> by_cases hri : r = i <;>
          simp [set2, setCoord, hrj, hri, hij, hij.symm]
      have hs2 : set2 y i j true b = setCoord (setCoord y j b) i true := by
        funext r; by_cases hrj : r = j <;> by_cases hri : r = i <;>
          simp [set2, setCoord, hrj, hri, hij, hij.symm]
      rw [hs1, hs2, hall]
    rw [hsame false, hsame true] at hodd
    generalize f (set2 y i j true false) = b0 at hodd
    generalize f (set2 y i j true true) = b1 at hodd
    cases b0 <;> cases b1 <;> simp [isOddWeight] at hodd)

/-! ### Circuit Restriction (`restrictPrimary`, 0 Extra Gates) -/

namespace Circuit

theorem evalWire_input_of_lt {n g : Nat} (c : Circuit n g) (x : Fin n → Bool)
    (w : Fin (n + g)) (hlt : w.val < n) :
    c.evalWire x w = x ⟨w.val, hlt⟩ := by
  have heq : w = ⟨(⟨w.val, hlt⟩ : Fin n).val, by omega⟩ := rfl
  exact (congrArg (c.evalWire x) heq).trans (evalWire_input c x ⟨w.val, hlt⟩)

/-- Map a wire `u : Fin ((k + 1) + j)` into `Fin (k + j)` assuming `u.val ≠ p.val`. -/
def dropPrimaryWire {k j : Nat} (p : Fin (k + 1)) (u : Fin ((k + 1) + j))
    (hu : u.val ≠ p.val) : Fin (k + j) :=
  if h : u.val < k + 1 then
    ⟨(unskipIdx p ⟨u.val, h⟩ (fun heq => hu (congrArg Fin.val heq))).val,
     by have := (unskipIdx p ⟨u.val, h⟩ (fun heq => hu (congrArg Fin.val heq))).isLt; omega⟩
  else
    ⟨u.val - 1, by have := u.isLt; omega⟩

/-- Fix primary input `p : Fin (k + 1)` to constant `cv : Bool`, keeping all `g` gates
    at their exact indices `Fin g` (cost: 0 extra gates). -/
def restrictPrimary {k g : Nat} (hk : 0 < k) (c : Circuit (k + 1) g)
    (p : Fin (k + 1)) (cv : Bool) : Circuit k g where
  gates := fun j =>
    let gt := c.gates j
    let (op1, l1) : Op2 × Fin (k + j.val) :=
      if hl : gt.lhs.val = p.val then
        (gt.op.fixLeftOp cv, ⟨0, by omega⟩)
      else
        (gt.op, dropPrimaryWire p gt.lhs hl)
    let (op2, r2) : Op2 × Fin (k + j.val) :=
      if hr : gt.rhs.val = p.val then
        (op1.fixRightOp cv, ⟨0, by omega⟩)
      else
        (op1, dropPrimaryWire p gt.rhs hr)
    ⟨op2, l1, r2⟩
  out :=
    match c.out with
    | OutRef.const b => OutRef.const b
    | OutRef.wire w neg =>
      if hw : w.val = p.val then
        OutRef.const (Op2.applyNeg neg cv)
      else
        OutRef.wire (dropPrimaryWire p w hw) neg

theorem gates_restrictPrimary {k g : Nat} (hk : 0 < k) (c : Circuit (k + 1) g)
    (p : Fin (k + 1)) (cv : Bool) (j : Fin g) :
    (c.restrictPrimary hk p cv).gates j =
      let gt := c.gates j
      let (op1, l1) : Op2 × Fin (k + j.val) :=
        if hl : gt.lhs.val = p.val then (gt.op.fixLeftOp cv, ⟨0, by omega⟩)
        else (gt.op, dropPrimaryWire p gt.lhs hl)
      let (op2, r2) : Op2 × Fin (k + j.val) :=
        if hr : gt.rhs.val = p.val then (op1.fixRightOp cv, ⟨0, by omega⟩)
        else (op1, dropPrimaryWire p gt.rhs hr)
      ⟨op2, l1, r2⟩ := rfl

theorem out_restrictPrimary {k g : Nat} (hk : 0 < k) (c : Circuit (k + 1) g)
    (p : Fin (k + 1)) (cv : Bool) :
    (c.restrictPrimary hk p cv).out =
      match c.out with
      | OutRef.const b => OutRef.const b
      | OutRef.wire w neg =>
        if hw : w.val = p.val then OutRef.const (Op2.applyNeg neg cv)
        else OutRef.wire (dropPrimaryWire p w hw) neg := rfl

theorem evalWire_restrictPrimary {k g : Nat} (hk : 0 < k) (c : Circuit (k + 1) g)
    (p : Fin (k + 1)) (cv : Bool) (x : Fin k → Bool) :
    ∀ (w : Fin ((k + 1) + g)) (hw : w.val ≠ p.val),
      (c.restrictPrimary hk p cv).evalWire x (dropPrimaryWire p w hw) =
        c.evalWire (substMap p (fun _ => false) cv x) w := by
  have hmain : ∀ m (w : Fin ((k + 1) + g)), w.val = m → (hw : w.val ≠ p.val) →
      (c.restrictPrimary hk p cv).evalWire x (dropPrimaryWire p w hw) =
        c.evalWire (substMap p (fun _ => false) cv x) w := by
    intro m
    refine Nat.strongRecOn m (fun m ih w hm hw => ?_)
    by_cases hlt : w.val < k + 1
    · unfold dropPrimaryWire
      simp only [hlt, ↓reduceDIte]
      have hne : (⟨w.val, hlt⟩ : Fin (k + 1)) ≠ p := fun h => hw (congrArg Fin.val h)
      have h1 : (c.restrictPrimary hk p cv).evalWire x
          ⟨(unskipIdx p ⟨w.val, hlt⟩ hne).val, by have := (unskipIdx p ⟨w.val, hlt⟩ hne).isLt; omega⟩ =
          x (unskipIdx p ⟨w.val, hlt⟩ hne) := evalWire_input _ x _
      have h2 := evalWire_input_of_lt c (substMap p (fun _ => false) cv x) w hlt
      rw [h1, h2]
      simp [substMap, hne]
    · unfold dropPrimaryWire
      simp only [hlt, ↓reduceDIte]
      let j : Fin g := ⟨w.val - (k + 1), by omega⟩
      have hw_eq : w = ⟨(k + 1) + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hdw_eq : (⟨w.val - 1, by have := w.isLt; omega⟩ : Fin (k + g)) = ⟨k + j.val, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      have hlhs : (c.restrictPrimary hk p cv).evalWire x ⟨w.val - 1, by have := w.isLt; omega⟩ =
          (c.restrictPrimary hk p cv).evalWire x ⟨k + j.val, by omega⟩ :=
        congrArg _ hdw_eq
      have hrhs : c.evalWire (substMap p (fun _ => false) cv x) w =
          c.evalWire (substMap p (fun _ => false) cv x) ⟨(k + 1) + j.val, by omega⟩ :=
        congrArg _ hw_eq
      rw [hlhs, hrhs, evalWire_gate, evalWire_gate, gates_restrictPrimary]
      simp only [castWire]
      have hjm : (k + 1) + j.val = m := by dsimp [j]; omega
      have eval_op : ∀ (u : Fin ((k + 1) + j.val)) (hu : u.val ≠ p.val),
          (c.restrictPrimary hk p cv).evalWire x
            ⟨(dropPrimaryWire p u hu).val, by have := (dropPrimaryWire p u hu).isLt; omega⟩ =
          c.evalWire (substMap p (fun _ => false) cv x) ⟨u.val, by have := u.isLt; omega⟩ := by
        intro u hu
        have hu_lt : u.val < (k + 1) + j.val := u.isLt
        have hrec := ih u.val (by omega) ⟨u.val, by omega⟩ rfl hu
        have hcast : (⟨(dropPrimaryWire p u hu).val, by have := (dropPrimaryWire p u hu).isLt; omega⟩ : Fin (k + g)) =
            dropPrimaryWire p (⟨u.val, by omega⟩ : Fin ((k + 1) + g)) hu := by
          unfold dropPrimaryWire
          by_cases h1 : u.val < k + 1 <;> simp [h1]
        rw [hcast, hrec]
      have hp_val : c.evalWire (substMap p (fun _ => false) cv x) ⟨p.val, by omega⟩ = cv := by
        rw [evalWire_input, substMap_p, xorMask_zero, bool_xor_false]
      by_cases hl : (c.gates j).lhs.val = p.val <;> by_cases hr : (c.gates j).rhs.val = p.val
      · simp only [hl, hr, ↓reduceDIte, Op2.eval_fixRightOp, Op2.eval_fixLeftOp, hp_val]
      · simp only [hl, hr, ↓reduceDIte, Op2.eval_fixLeftOp, hp_val]
        rw [eval_op (c.gates j).rhs hr]
      · simp only [hl, hr, ↓reduceDIte, Op2.eval_fixRightOp, hp_val]
        rw [eval_op (c.gates j).lhs hl]
      · simp only [hl, hr, ↓reduceDIte]
        rw [eval_op (c.gates j).lhs hl, eval_op (c.gates j).rhs hr]
  exact fun w hw => hmain w.val w rfl hw

theorem eval_restrictPrimary {k g : Nat} (hk : 0 < k) (c : Circuit (k + 1) g)
    (p : Fin (k + 1)) (cv : Bool) (x : Fin k → Bool) :
    (c.restrictPrimary hk p cv).eval x = c.eval (substMap p (fun _ => false) cv x) := by
  unfold eval
  rw [out_restrictPrimary]
  cases hout : c.out with
  | const b => rfl
  | wire w neg =>
    by_cases hw : w.val = p.val
    · simp only [hw, ↓reduceDIte]
      have hwp : w = ⟨p.val, by omega⟩ := Fin.ext hw
      rw [hwp, evalWire_input, substMap_p, xorMask_zero, bool_xor_false]
    · simp only [hw, ↓reduceDIte]
      rw [evalWire_restrictPrimary hk c p cv x w hw]

/-! ### Primary Parity Inlining (`xorChainGates` & `inlinePrimaryParity`) -/

/-- Build a minimal `(xs.length - 1)`-gate XOR chain computing `listXor xs x`, returning
    the circuit together with its top wire index. -/
def xorChainGates {k : Nat} :
    (xs : List (Fin k)) → (xs ≠ []) →
      Circuit k (xs.length - 1) × Fin (k + (xs.length - 1))
  | [], h => absurd rfl h
  | [i], _ =>
    ({ gates := fun j => Fin.elim0 j, out := OutRef.wire ⟨i.val, by omega⟩ false },
     ⟨i.val, by omega⟩)
  | i :: j :: rest, _ =>
    let sub := xorChainGates (j :: rest) (List.cons_ne_nil j rest)
    let m := (j :: rest).length - 1
    let wTop : Fin (k + m) := sub.2
    let cNew : Circuit k (m + 1) :=
      { gates := fun idx =>
          if h : idx.val < m then
            let gt := sub.1.gates ⟨idx.val, h⟩
            ⟨gt.op, ⟨gt.lhs.val, by have := gt.lhs.isLt; omega⟩,
                    ⟨gt.rhs.val, by have := gt.rhs.isLt; omega⟩⟩
          else
            ⟨Op2.xorOp, ⟨i.val, by omega⟩, ⟨wTop.val, by have := wTop.isLt; omega⟩⟩
        out := OutRef.wire ⟨k + m, by omega⟩ false }
    (cNew, ⟨k + m, by simp only [List.length_cons, m]; omega⟩)

theorem evalWire_xorChainGates {k : Nat} (xs : List (Fin k)) (hne : xs ≠ [])
    (x : Fin k → Bool) :
    (xorChainGates xs hne).1.evalWire x (xorChainGates xs hne).2 = listXor xs x := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons i tl ih =>
    cases tl with
    | nil =>
      simp only [xorChainGates, listXor_cons, listXor_nil, bool_xor_false]
      exact evalWire_input _ x i
    | cons j rest =>
      let sub := xorChainGates (j :: rest) (List.cons_ne_nil j rest)
      let m := (j :: rest).length - 1
      have hlen_step : (i :: j :: rest).length - 1 = m + 1 := by
        simp only [List.length_cons, m]; omega
      have hprefix : ∀ (n0 : Nat) (w : Fin (k + m)), w.val = n0 →
          (xorChainGates (i :: j :: rest) hne).1.evalWire x
            ⟨w.val, by have := w.isLt; rw [hlen_step]; omega⟩ =
            sub.1.evalWire x w := by
        intro n0
        refine Nat.strongRecOn n0 (fun n0 ihw w hwn => ?_)
        by_cases hlt : w.val < k
        · have h1 := evalWire_input_of_lt (xorChainGates (i :: j :: rest) hne).1 x
            ⟨w.val, by have := w.isLt; rw [hlen_step]; omega⟩ hlt
          have h2 := evalWire_input_of_lt sub.1 x w hlt
          exact h1.trans h2.symm
        · let gidx : Fin m := ⟨w.val - k, by omega⟩
          have hw_eq : w = ⟨k + gidx.val, by omega⟩ := Fin.ext (by dsimp [gidx]; omega)
          have hgidx_lt : gidx.val < (i :: j :: rest).length - 1 := by omega
          have hw_eq' : (⟨w.val, by have := w.isLt; rw [hlen_step]; omega⟩ : Fin (k + ((i :: j :: rest).length - 1))) =
              ⟨k + (⟨gidx.val, hgidx_lt⟩ : Fin ((i :: j :: rest).length - 1)).val,
               by exact Nat.add_lt_add_left hgidx_lt k⟩ := Fin.ext (by dsimp [gidx]; omega)
          have hlhs : (xorChainGates (i :: j :: rest) hne).1.evalWire x
                ⟨w.val, by have := w.isLt; rw [hlen_step]; omega⟩ =
              (xorChainGates (i :: j :: rest) hne).1.evalWire x
                ⟨k + (⟨gidx.val, hgidx_lt⟩ : Fin ((i :: j :: rest).length - 1)).val,
                 Nat.add_lt_add_left hgidx_lt k⟩ :=
            congrArg _ hw_eq'
          have hrhs : sub.1.evalWire x w = sub.1.evalWire x ⟨k + gidx.val, by omega⟩ :=
            congrArg _ hw_eq
          rw [hlhs, hrhs, evalWire_gate, evalWire_gate]
          have hgate : (xorChainGates (i :: j :: rest) hne).1.gates ⟨gidx.val, hgidx_lt⟩ =
              let gt := sub.1.gates gidx
              ⟨gt.op, ⟨gt.lhs.val, by have := gt.lhs.isLt; omega⟩,
                      ⟨gt.rhs.val, by have := gt.rhs.isLt; omega⟩⟩ := by
            simp [xorChainGates, sub, m]
          rw [hgate]
          simp only [castWire]
          have hl_lt : (sub.1.gates gidx).lhs.val < n0 := by have := (sub.1.gates gidx).lhs.isLt; dsimp [gidx] at *; omega
          have hr_lt : (sub.1.gates gidx).rhs.val < n0 := by have := (sub.1.gates gidx).rhs.isLt; dsimp [gidx] at *; omega
          rw [ihw (sub.1.gates gidx).lhs.val hl_lt ⟨(sub.1.gates gidx).lhs.val, by omega⟩ rfl,
              ihw (sub.1.gates gidx).rhs.val hr_lt ⟨(sub.1.gates gidx).rhs.val, by omega⟩ rfl]
      have hm_lt : m < (i :: j :: rest).length - 1 := by omega
      have htop_eq : (xorChainGates (i :: j :: rest) hne).2 =
          ⟨k + (⟨m, hm_lt⟩ : Fin ((i :: j :: rest).length - 1)).val,
           Nat.add_lt_add_left hm_lt k⟩ := rfl
      rw [htop_eq, evalWire_gate]
      have hgate_m : (xorChainGates (i :: j :: rest) hne).1.gates ⟨m, hm_lt⟩ =
          ⟨Op2.xorOp, ⟨i.val, by omega⟩, ⟨sub.2.val, by have := sub.2.isLt; omega⟩⟩ := by
        simp [xorChainGates, sub, m]
      rw [hgate_m]
      simp only [castWire, Op2.eval_xorOp]
      rw [evalWire_input, hprefix sub.2.val sub.2 rfl, ih (List.cons_ne_nil j rest)]
      simp only [listXor_cons]

/-- Map a wire `u : Fin ((k + 1) + j)` into `Fin (k + (m + j))` when primary `p` is replaced
    by wire `wTop : Fin (k + m)`. -/
def inlineWire {k m j : Nat} (p : Fin (k + 1)) (wTop : Fin (k + m))
    (u : Fin ((k + 1) + j)) : Fin (k + (m + j)) :=
  if hp : u.val = p.val then
    ⟨wTop.val, by have := wTop.isLt; omega⟩
  else if hlt : u.val < k + 1 then
    ⟨(unskipIdx p ⟨u.val, hlt⟩ (fun heq => hp (congrArg Fin.val heq))).val,
     by have := (unskipIdx p ⟨u.val, hlt⟩ (fun heq => hp (congrArg Fin.val heq))).isLt; omega⟩
  else
    ⟨u.val - 1 + m, by have := u.isLt; omega⟩

/-- Inline primary `p := b ^^ xorMask mask x` into circuit `c : Circuit (k + 1) g`, adding
    exactly `popcount mask - 1` XOR gates (requires `1 ≤ popcount mask`). -/
def inlinePrimaryParity {k g : Nat} (c : Circuit (k + 1) g)
    (p : Fin (k + 1)) (mask : Fin k → Bool) (b : Bool) (hpos : 1 ≤ popcount mask) :
    Circuit k ((popcount mask - 1) + g) :=
  let xs : List (Fin k) := (List.finRange k).filter (fun i => mask i)
  have hlen : xs.length = popcount mask := rfl
  have hne : xs ≠ [] := fun h => by
    have : xs.length = 0 := by rw [h]; rfl
    omega
  let sub := xorChainGates xs hne
  let m : Nat := popcount mask - 1
  have hm_eq : xs.length - 1 = m := rfl
  { gates := fun idx =>
      if h : idx.val < m then
        let gt := sub.1.gates ⟨idx.val, by omega⟩
        ⟨gt.op, ⟨gt.lhs.val, by have := gt.lhs.isLt; omega⟩,
                ⟨gt.rhs.val, by have := gt.rhs.isLt; omega⟩⟩
      else
        let j : Fin g := ⟨idx.val - m, by omega⟩
        let gt := c.gates j
        let op1 := if gt.lhs.val = p.val then gt.op.absorbLeft b else gt.op
        let op2 := if gt.rhs.val = p.val then op1.absorbRight b else op1
        let l1 : Fin (k + idx.val) :=
          ⟨(inlineWire p sub.2 gt.lhs).val, by
            have := (inlineWire p sub.2 gt.lhs).isLt; dsimp [j] at *; omega⟩
        let r2 : Fin (k + idx.val) :=
          ⟨(inlineWire p sub.2 gt.rhs).val, by
            have := (inlineWire p sub.2 gt.rhs).isLt; dsimp [j] at *; omega⟩
        ⟨op2, l1, r2⟩
    out :=
      match c.out with
      | OutRef.const cv => OutRef.const cv
      | OutRef.wire w neg =>
        let w' := inlineWire p sub.2 w
        let neg' := if w.val = p.val then (neg ^^ b) else neg
        OutRef.wire ⟨w'.val, by have := w'.isLt; omega⟩ neg' }

theorem eval_inlinePrimaryParity {k g : Nat} (c : Circuit (k + 1) g)
    (p : Fin (k + 1)) (mask : Fin k → Bool) (b : Bool) (hpos : 1 ≤ popcount mask)
    (x : Fin k → Bool) :
    (c.inlinePrimaryParity p mask b hpos).eval x = c.eval (substMap p mask b x) := by
  let xs : List (Fin k) := (List.finRange k).filter (fun i => mask i)
  have hlen : xs.length = popcount mask := rfl
  have hne : xs ≠ [] := fun h => by
    have : xs.length = 0 := by rw [h]; rfl
    omega
  let sub : Circuit k (popcount mask - 1) × Fin (k + (popcount mask - 1)) := xorChainGates xs hne
  let m : Nat := popcount mask - 1
  let cNew := c.inlinePrimaryParity p mask b hpos
  have hxs_xor : listXor xs x = xorMask mask x := by
    unfold xorMask
    have hgen : ∀ (l : List (Fin k)),
        listXor (l.filter (fun i => mask i)) x =
          listXor l (fun i => if mask i then x i else false) := by
      intro l
      induction l with
      | nil => rfl
      | cons i tl ih =>
        simp only [List.filter_cons, listXor_cons]
        cases hmi : mask i
        · simp only [Bool.false_eq_true, ↓reduceIte, bool_false_xor]; exact ih
        · simp only [↓reduceIte, listXor_cons, ih]
    exact hgen (List.finRange k)
  have hprefix : ∀ (n0 : Nat) (w : Fin (k + m)), w.val = n0 →
      cNew.evalWire x ⟨w.val, by have := w.isLt; omega⟩ = sub.1.evalWire x w := by
    intro n0
    refine Nat.strongRecOn n0 (fun n0 ihw w hwn => ?_)
    by_cases hlt : w.val < k
    · have h1 := evalWire_input_of_lt cNew x ⟨w.val, by have := w.isLt; omega⟩ hlt
      have h2 := evalWire_input_of_lt sub.1 x w hlt
      exact h1.trans h2.symm
    · let gidx : Fin m := ⟨w.val - k, by omega⟩
      have hw_eq : w = ⟨k + gidx.val, by omega⟩ := Fin.ext (by dsimp [gidx]; omega)
      have hw_eq' : (⟨w.val, by have := w.isLt; omega⟩ : Fin (k + (m + g))) =
          ⟨k + (⟨gidx.val, by omega⟩ : Fin (m + g)).val, by omega⟩ := Fin.ext (by dsimp [gidx]; omega)
      have hlhs : cNew.evalWire x ⟨w.val, by have := w.isLt; omega⟩ =
          cNew.evalWire x ⟨k + (⟨gidx.val, by omega⟩ : Fin (m + g)).val, by omega⟩ :=
        congrArg _ hw_eq'
      have hrhs : sub.1.evalWire x w = sub.1.evalWire x ⟨k + gidx.val, by omega⟩ :=
        congrArg _ hw_eq
      rw [hlhs, hrhs, evalWire_gate, evalWire_gate]
      have hgate : cNew.gates ⟨gidx.val, by omega⟩ =
          let gt := sub.1.gates gidx
          ⟨gt.op, ⟨gt.lhs.val, by have := gt.lhs.isLt; omega⟩,
                  ⟨gt.rhs.val, by have := gt.rhs.isLt; omega⟩⟩ := by
        unfold cNew inlinePrimaryParity
        simp only [show gidx.val < popcount mask - 1 from gidx.isLt, ↓reduceDIte]
        rfl
      rw [hgate]
      simp only [castWire]
      have hl_lt : (sub.1.gates gidx).lhs.val < n0 := by have := (sub.1.gates gidx).lhs.isLt; dsimp [gidx] at *; omega
      have hr_lt : (sub.1.gates gidx).rhs.val < n0 := by have := (sub.1.gates gidx).rhs.isLt; dsimp [gidx] at *; omega
      rw [ihw (sub.1.gates gidx).lhs.val hl_lt ⟨(sub.1.gates gidx).lhs.val, by omega⟩ rfl,
          ihw (sub.1.gates gidx).rhs.val hr_lt ⟨(sub.1.gates gidx).rhs.val, by omega⟩ rfl]
  have hwTop_eval : cNew.evalWire x ⟨sub.2.val, by have := sub.2.isLt; omega⟩ = xorMask mask x := by
    rw [hprefix sub.2.val sub.2 rfl]
    exact (evalWire_xorChainGates xs hne x).trans hxs_xor
  have hwire : ∀ (n0 : Nat) (w : Fin ((k + 1) + g)), w.val = n0 →
      (if w.val = p.val then Op2.applyNeg b (cNew.evalWire x (inlineWire p sub.2 w))
       else cNew.evalWire x (inlineWire p sub.2 w)) =
      c.evalWire (substMap p mask b x) w := by
    intro n0
    refine Nat.strongRecOn n0 (fun n0 ihw w hwn => ?_)
    by_cases hp : w.val = p.val
    · simp only [hp, ↓reduceIte]
      have hinl : inlineWire p sub.2 w = ⟨sub.2.val, by have := sub.2.isLt; omega⟩ := by
        simp [inlineWire, hp]
      rw [hinl, hwTop_eval]
      have hwp : w = ⟨p.val, by omega⟩ := Fin.ext hp
      have hcw : c.evalWire (substMap p mask b x) w = c.evalWire (substMap p mask b x) ⟨p.val, by omega⟩ :=
        congrArg _ hwp
      rw [hcw, evalWire_input, substMap_p]
      cases b <;> cases xorMask mask x <;> rfl
    · simp only [hp, ↓reduceIte]
      by_cases hlt : w.val < k + 1
      · have hne_p : (⟨w.val, hlt⟩ : Fin (k + 1)) ≠ p := fun h => hp (congrArg Fin.val h)
        have hinl : inlineWire p sub.2 w =
            ⟨(unskipIdx p ⟨w.val, hlt⟩ hne_p).val,
             by have := (unskipIdx p ⟨w.val, hlt⟩ hne_p).isLt; omega⟩ := by
          simp [inlineWire, hp, hlt]
        rw [hinl, evalWire_input, evalWire_input_of_lt c _ w hlt]
        simp [substMap, hne_p]
      · let j : Fin g := ⟨w.val - (k + 1), by omega⟩
        have hw_eq : w = ⟨(k + 1) + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hinl : inlineWire p sub.2 w = ⟨k + (m + j.val), by omega⟩ := by
          unfold inlineWire; simp only [hp, hlt, ↓reduceDIte]
          apply Fin.ext; dsimp [j]; omega
        have hrhs : c.evalWire (substMap p mask b x) w =
            c.evalWire (substMap p mask b x) ⟨(k + 1) + j.val, by omega⟩ := congrArg _ hw_eq
        rw [hinl, hrhs]
        have heq_idx : (⟨k + (m + j.val), by omega⟩ : Fin (k + (m + g))) =
            ⟨k + (⟨m + j.val, by omega⟩ : Fin (m + g)).val, by omega⟩ := rfl
        rw [heq_idx, evalWire_gate, evalWire_gate]
        have hgate : cNew.gates ⟨m + j.val, by omega⟩ =
            let gt := c.gates j
            let op1 := if gt.lhs.val = p.val then gt.op.absorbLeft b else gt.op
            let op2 := if gt.rhs.val = p.val then op1.absorbRight b else op1
            ⟨op2,
             ⟨(inlineWire p sub.2 gt.lhs).val, by have := (inlineWire p sub.2 gt.lhs).isLt; omega⟩,
             ⟨(inlineWire p sub.2 gt.rhs).val, by have := (inlineWire p sub.2 gt.rhs).isLt; omega⟩⟩ := by
          unfold cNew inlinePrimaryParity
          have hnotlt : ¬ (m + j.val < m) := by omega
          simp only [show ¬ (m + j.val < popcount mask - 1) by omega, ↓reduceDIte]
          have hjeq : (⟨m + j.val - (popcount mask - 1), by omega⟩ : Fin g) = j :=
            Fin.ext (by dsimp [m]; omega)
          have hfun : ∀ (j1 : Fin g) (hj1 : j1 = j),
              (let gt := c.gates j1
               let op1 := if gt.lhs.val = p.val then gt.op.absorbLeft b else gt.op
               let op2 := if gt.rhs.val = p.val then op1.absorbRight b else op1
               (⟨op2,
                ⟨(inlineWire p sub.2 gt.lhs).val, by have := (inlineWire p sub.2 gt.lhs).isLt; subst hj1; omega⟩,
                ⟨(inlineWire p sub.2 gt.rhs).val, by have := (inlineWire p sub.2 gt.rhs).isLt; subst hj1; omega⟩⟩ : Gate k (m + j.val))) =
              (let gt := c.gates j
               let op1 := if gt.lhs.val = p.val then gt.op.absorbLeft b else gt.op
               let op2 := if gt.rhs.val = p.val then op1.absorbRight b else op1
               ⟨op2,
                ⟨(inlineWire p sub.2 gt.lhs).val, by have := (inlineWire p sub.2 gt.lhs).isLt; omega⟩,
                ⟨(inlineWire p sub.2 gt.rhs).val, by have := (inlineWire p sub.2 gt.rhs).isLt; omega⟩⟩) := by
            intro j1 hj1; subst hj1; rfl
          exact hfun ⟨m + j.val - (popcount mask - 1), by omega⟩ hjeq
        rw [hgate]
        simp only [castWire]
        have hjm : (k + 1) + j.val = n0 := by dsimp [j]; omega
        have hl_lt : (c.gates j).lhs.val < n0 := by have := (c.gates j).lhs.isLt; omega
        have hr_lt : (c.gates j).rhs.val < n0 := by have := (c.gates j).rhs.isLt; omega
        have hL := ihw (c.gates j).lhs.val hl_lt ⟨(c.gates j).lhs.val, by omega⟩ rfl
        have hR := ihw (c.gates j).rhs.val hr_lt ⟨(c.gates j).rhs.val, by omega⟩ rfl
        have hcast_inl : ∀ (u : Fin ((k + 1) + j.val)),
            (⟨(inlineWire p sub.2 u).val, by have := (inlineWire p sub.2 u).isLt; omega⟩ : Fin (k + (m + g))) =
            inlineWire p sub.2 ⟨u.val, by have := u.isLt; omega⟩ := by
          intro u; unfold inlineWire
          by_cases h1 : u.val = p.val <;> by_cases h2 : u.val < k + 1 <;> simp [h1, h2]
        rw [hcast_inl (c.gates j).lhs, hcast_inl (c.gates j).rhs]
        by_cases hlp : (c.gates j).lhs.val = p.val <;> by_cases hrp : (c.gates j).rhs.val = p.val <;>
          simp only [hlp, hrp, ↓reduceIte, Op2.eval_absorbLeft, Op2.eval_absorbRight] at hL hR ⊢ <;>
          (try rw [hL]; try rw [hR])
  unfold eval
  have hout_eq : cNew.out =
      match c.out with
      | OutRef.const cv => OutRef.const cv
      | OutRef.wire w neg =>
        OutRef.wire (inlineWire p sub.2 w) (if w.val = p.val then (neg ^^ b) else neg) := rfl
  rw [hout_eq]
  cases hout : c.out with
  | const cv => rfl
  | wire w neg =>
    have hw := hwire w.val w rfl
    by_cases hp : w.val = p.val
    · simp only [hp, ↓reduceIte] at hw ⊢
      rw [← hw, Op2.applyNeg_applyNeg]
    · simp only [hp, ↓reduceIte] at hw ⊢
      rw [hw]

end Circuit
end McspLean
