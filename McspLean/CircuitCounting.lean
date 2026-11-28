import McspLean.B2Circuit
import McspLean.LevinHardness
import McspLean.FiniteR0Impossibility

/-!
# Exact $B_2$-Circuit Enumeration, Shannon Exponential Lower Bounds, & Verified MCSP Decider

Zero-dependency Lean 4 formalization of:
1. Complete computable enumeration of all `B₂` circuits of size `g` (`allCircuits q g`) and
   size `≤ s` (`allCircuitsLe q s`), with exact count `exactCircuitCount q g` and closed-form
   upper bound `circuitCountBound q s = (s + 1) * (2 * (q + s + 1) * (16 * (q + s) ^ 2) ^ s)`.
2. Exact YES-set cardinality bound (`card_sizeLe_funcs_le`): any duplicate-free list of
   `q`-input Boolean functions computable in `≤ s` gates has length `≤ circuitCountBound q s`.
3. Complete duplicate-free enumeration `allBoolFuns q` of all `2^(2^q)` Boolean functions on
   `q` inputs, yielding **Shannon's Existence Theorem** (`shannon_hard_function_exists`) and
   the **Explicit Exponential Shannon Lower Bound** (`shannon_exponential_lb`: for every
   `q ≥ 6`, there exists `f : (Fin q → Bool) → Bool` with `SizeGe f (2 ^ q / (4 * q) + 1)`).
4. Computable, formally verified decision procedure `decideMCSP q s f` for Exact Total
   $B_2$-MCSP (`decideMCSP_eq_true_iff : decideMCSP q s f = true ↔ Circuit.SizeLe f s`),
   certifying exhaustive search complexity `≤ circuitCountBound q s` (polynomial in `N = 2^q`
   for `s = O(q / log q)` and `N^(O(log log N))` for all linear thresholds `s = c * q`).
-/

namespace McspLean

/-! ### Generic List Counting Helpers -/

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hk a List.mem_cons_self, ih (fun b hb => hk b (List.mem_cons_of_mem a hb))]
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem length_flatMap_le_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ a ∈ l, (f a).length ≤ k) :
    (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hk a List.mem_cons_self
    have h2 := ih (fun b hb => hk b (List.mem_cons_of_mem a hb))
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Universal pigeonhole covering bound: if every element of a `Nodup` list `L` is the image
    under `eval` of some element in `C`, then `L.length ≤ C.length`. -/
theorem nodup_length_le_of_cover {α β : Type} [DecidableEq α] [DecidableEq β]
    (eval : β → α) (L : List α) (C : List β) (hnd : L.Nodup)
    (hcov : ∀ x ∈ L, ∃ c ∈ C, eval c = x) : L.length ≤ C.length := by
  induction L generalizing C with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases hcov x List.mem_cons_self with ⟨cx, hcx_mem, hcx_eq⟩
    rcases list_split_mem cx C hcx_mem with ⟨lA, lB, rfl⟩
    have hcov' : ∀ y ∈ xs, ∃ c ∈ lA ++ lB, eval c = y := by
      intro y hy
      rcases hcov y (List.mem_cons_of_mem x hy) with ⟨cy, hcy_mem, hcy_eq⟩
      have hne : cy ≠ cx := fun heq => hnd.1 ((hcx_eq.symm.trans (heq ▸ hcy_eq)) ▸ hy)
      simp only [List.mem_append, List.mem_cons] at hcy_mem ⊢
      rcases hcy_mem with hA | rfl | hB
      · exact ⟨cy, Or.inl hA, hcy_eq⟩
      · exact absurd rfl hne
      · exact ⟨cy, Or.inr hB, hcy_eq⟩
    have hrec := ih (lA ++ lB) hnd.2 hcov'
    simp only [List.length_cons, List.length_append] at hrec ⊢
    omega

/-- Version without `[DecidableEq β]` (uses classical decidability only inside the proof). -/
theorem nodup_length_le_of_cover' {α β : Type} [DecidableEq α]
    (eval : β → α) (L : List α) (C : List β) (hnd : L.Nodup)
    (hcov : ∀ x ∈ L, ∃ c ∈ C, eval c = x) : L.length ≤ C.length := by
  classical
  exact nodup_length_le_of_cover eval L C hnd hcov

/-- Pigeonhole surjectivity: an injective affine map `𝔽₂ᵐ → 𝔽₂ⁿ` with `n ≤ m` hits every target
    (so `m = n` and the map is an affine bijection). -/
theorem affineEmb_surj_of_ge {m n : Nat} (hmn : n ≤ m) (φ : AffineEmb m n) :
    ∀ target : Fin n → Bool, ∃ y : Fin m → Bool, φ.eval y = target := by
  intro target
  exact Classical.byContradiction (fun hno => by
    let U_m := allAssignments m
    let img := U_m.map φ.eval
    have himg_nd : img.Nodup := by
      have hgen : ∀ l : List (Fin m → Bool), l.Nodup → (l.map φ.eval).Nodup := by
        intro l hl; induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.nodup_cons] at hl
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          exact ⟨fun ⟨y, hy, heq⟩ => hl.1 (φ.inj y a heq ▸ hy), ih hl.2⟩
      exact hgen U_m (nodup_allAssignments m)
    let withoutTarget := (allAssignments n).filter (fun z => z != target)
    have hcov : ∀ z ∈ img, ∃ w ∈ withoutTarget, id w = z := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
      have hne : φ.eval y ≠ target := fun h => hno ⟨y, h⟩
      exact ⟨φ.eval y, List.mem_filter.mpr ⟨mem_allAssignments n _, by simp [bne_iff_ne, hne]⟩, rfl⟩
    have hle := nodup_length_le_of_cover id img withoutTarget himg_nd hcov
    have hlen_img : img.length = 2 ^ m := by rw [List.length_map, allAssignments_length]
    have hlen_wt : withoutTarget.length + 1 = 2 ^ n := by
      have hmem : target ∈ allAssignments n := mem_allAssignments n target
      rcases list_split_mem target (allAssignments n) hmem with ⟨lA, lB, hsplit⟩
      have hnd := (nodup_append_iff lA (target :: lB)).mp (hsplit ▸ nodup_allAssignments n)
      have hnotB := (List.nodup_cons.mp hnd.2.1).1
      have hnotA : target ∉ lA := fun h => hnd.2.2 target h List.mem_cons_self
      have hfA : lA.filter (fun z => z != target) = lA := List.filter_eq_self.mpr (fun z hz => by
        simp [bne_iff_ne]; exact fun h => hnotA (h ▸ hz))
      have hfB : lB.filter (fun z => z != target) = lB := List.filter_eq_self.mpr (fun z hz => by
        simp [bne_iff_ne]; exact fun h => hnotB (h ▸ hz))
      have h1 : withoutTarget = lA ++ lB := by
        simp only [withoutTarget, hsplit, List.filter_append, List.filter_cons, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hfA, hfB]
      have h2 : lA.length + lB.length + 1 = 2 ^ n := by
        rw [← allAssignments_length n, hsplit, List.length_append, List.length_cons]; omega
      rw [h1, List.length_append]; omega
    have hpow : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hmn
    omega)

/-! ### Complete Enumeration of All `B₂` Circuits -/

def allBools : List Bool := [false, true]

theorem mem_allBools (b : Bool) : b ∈ allBools := by
  cases b <;> simp [allBools]

def allOp2 : List Op2 :=
  allBools.flatMap (fun f00 =>
    allBools.flatMap (fun f01 =>
      allBools.flatMap (fun f10 =>
        allBools.map (fun f11 => ⟨f00, f01, f10, f11⟩))))

theorem length_allOp2 : allOp2.length = 16 := by decide

theorem mem_allOp2 (op : Op2) : op ∈ allOp2 := by
  rcases op with ⟨f00, f01, f10, f11⟩
  unfold allOp2
  refine List.mem_flatMap.mpr ⟨f00, mem_allBools f00, ?_⟩
  refine List.mem_flatMap.mpr ⟨f01, mem_allBools f01, ?_⟩
  refine List.mem_flatMap.mpr ⟨f10, mem_allBools f10, ?_⟩
  exact List.mem_map.mpr ⟨f11, mem_allBools f11, rfl⟩

def allGates (q k : Nat) : List (Gate q k) :=
  allOp2.flatMap (fun op =>
    (List.finRange (q + k)).flatMap (fun l =>
      (List.finRange (q + k)).map (fun r => ⟨op, l, r⟩)))

theorem mem_allGates {q k : Nat} (gt : Gate q k) : gt ∈ allGates q k := by
  rcases gt with ⟨op, l, r⟩
  unfold allGates
  refine List.mem_flatMap.mpr ⟨op, mem_allOp2 op, ?_⟩
  refine List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩
  exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩

theorem length_allGates (q k : Nat) : (allGates q k).length = 16 * (q + k) ^ 2 := by
  unfold allGates
  rw [length_flatMap_const allOp2 _ ((q + k) * (q + k))]
  · rw [length_allOp2]
    have hsq : (q + k) ^ 2 = (q + k) * (q + k) := Nat.pow_two (q + k)
    rw [hsq]
  · intro op _
    rw [length_flatMap_const (List.finRange (q + k)) _ (q + k)]
    · rw [List.length_finRange]
    · intro l _; rw [List.length_map, List.length_finRange]

/-- Extend a length-`g` gate sequence by one gate at index `g`. -/
def extendGateSeq {q g : Nat} (prev : (k : Fin g) → Gate q k.val) (gt : Gate q g) :
    (k : Fin (g + 1)) → Gate q k.val :=
  fun k =>
    if h : k.val < g then prev ⟨k.val, h⟩
    else
      ⟨gt.op, ⟨gt.lhs.val, by have := gt.lhs.isLt; have := k.isLt; omega⟩,
              ⟨gt.rhs.val, by have := gt.rhs.isLt; have := k.isLt; omega⟩⟩

theorem extendGateSeq_eq {q g : Nat} (gs : (k : Fin (g + 1)) → Gate q k.val) :
    extendGateSeq (fun k : Fin g => gs ⟨k.val, by omega⟩) (gs ⟨g, by omega⟩) = gs := by
  funext k
  unfold extendGateSeq
  by_cases h : k.val < g
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    have hkv : k.val = g := by have := k.isLt; omega
    cases k with
    | mk kv hlt =>
      dsimp only at hkv
      subst hkv
      rfl

def allGateSeq (q : Nat) : (g : Nat) → List ((k : Fin g) → Gate q k.val)
  | 0 => [fun k => Fin.elim0 k]
  | g + 1 =>
    (allGateSeq q g).flatMap (fun prev =>
      (allGates q g).map (fun gt => extendGateSeq prev gt))

theorem mem_allGateSeq (q : Nat) :
    ∀ (g : Nat) (gs : (k : Fin g) → Gate q k.val), gs ∈ allGateSeq q g := by
  intro g
  induction g with
  | zero =>
    intro gs
    simp only [allGateSeq, List.mem_singleton]
    funext k; exact Fin.elim0 k
  | succ g ih =>
    intro gs
    unfold allGateSeq
    refine List.mem_flatMap.mpr ⟨fun k : Fin g => gs ⟨k.val, by omega⟩, ih _, ?_⟩
    exact List.mem_map.mpr ⟨gs ⟨g, by omega⟩, mem_allGates _, extendGateSeq_eq gs⟩

def gateSeqCount (q : Nat) : Nat → Nat
  | 0 => 1
  | g + 1 => gateSeqCount q g * (16 * (q + g) ^ 2)

theorem length_allGateSeq (q g : Nat) : (allGateSeq q g).length = gateSeqCount q g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    unfold allGateSeq gateSeqCount
    rw [length_flatMap_const (allGateSeq q g) _ (16 * (q + g) ^ 2), ih]
    intro prev _
    rw [List.length_map, length_allGates]

theorem gateSeqCount_le (q g : Nat) : gateSeqCount q g ≤ (16 * (q + g) ^ 2) ^ g := by
  induction g with
  | zero => simp [gateSeqCount]
  | succ g ih =>
    unfold gateSeqCount
    have hbase : 16 * (q + g) ^ 2 ≤ 16 * (q + (g + 1)) ^ 2 := by
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_left (by omega) 2
    have hpow : (16 * (q + g) ^ 2) ^ g ≤ (16 * (q + (g + 1)) ^ 2) ^ g :=
      Nat.pow_le_pow_left hbase g
    calc gateSeqCount q g * (16 * (q + g) ^ 2)
        ≤ (16 * (q + g) ^ 2) ^ g * (16 * (q + g) ^ 2) := Nat.mul_le_mul_right _ ih
      _ ≤ (16 * (q + (g + 1)) ^ 2) ^ g * (16 * (q + (g + 1)) ^ 2) := Nat.mul_le_mul hpow hbase
      _ = (16 * (q + (g + 1)) ^ 2) ^ (g + 1) := (Nat.pow_succ _ g).symm

def allOutRefs (q g : Nat) : List (OutRef q g) :=
  [OutRef.const false, OutRef.const true] ++
    (List.finRange (q + g)).flatMap (fun w => [OutRef.wire w false, OutRef.wire w true])

theorem mem_allOutRefs {q g : Nat} (o : OutRef q g) : o ∈ allOutRefs q g := by
  unfold allOutRefs
  cases o with
  | const b =>
    apply List.mem_append_left
    cases b <;> simp
  | wire w neg =>
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨w, List.mem_finRange w, ?_⟩
    cases neg <;> simp

theorem length_allOutRefs (q g : Nat) : (allOutRefs q g).length = 2 * (q + g + 1) := by
  unfold allOutRefs
  rw [List.length_append, length_flatMap_const (List.finRange (q + g)) _ 2]
  · simp [List.length_finRange]; omega
  · intro _ _; rfl

def allCircuits (q g : Nat) : List (Circuit q g) :=
  (allGateSeq q g).flatMap (fun gs => (allOutRefs q g).map (fun o => ⟨gs, o⟩))

theorem mem_allCircuits {q g : Nat} (c : Circuit q g) : c ∈ allCircuits q g := by
  rcases c with ⟨gs, o⟩
  unfold allCircuits
  refine List.mem_flatMap.mpr ⟨gs, mem_allGateSeq q g gs, ?_⟩
  exact List.mem_map.mpr ⟨o, mem_allOutRefs o, rfl⟩

def exactCircuitCount (q g : Nat) : Nat :=
  gateSeqCount q g * (2 * (q + g + 1))

theorem length_allCircuits (q g : Nat) : (allCircuits q g).length = exactCircuitCount q g := by
  unfold allCircuits exactCircuitCount
  rw [length_flatMap_const (allGateSeq q g) _ (2 * (q + g + 1)), length_allGateSeq]
  intro gs _
  rw [List.length_map, length_allOutRefs]

/-- Complete computable list of all `B₂` circuits on `q` inputs with at most `s` gates. -/
def allCircuitsLe (q s : Nat) : List (Σ g : Fin (s + 1), Circuit q g.val) :=
  (List.finRange (s + 1)).flatMap (fun g => (allCircuits q g.val).map (fun c => ⟨g, c⟩))

theorem mem_allCircuitsLe {q s g : Nat} (hg : g ≤ s) (c : Circuit q g) :
    (⟨⟨g, by omega⟩, c⟩ : Σ g : Fin (s + 1), Circuit q g.val) ∈ allCircuitsLe q s := by
  unfold allCircuitsLe
  refine List.mem_flatMap.mpr ⟨⟨g, by omega⟩, List.mem_finRange _, ?_⟩
  exact List.mem_map.mpr ⟨c, mem_allCircuits c, rfl⟩

/-- Closed-form upper bound on the number of `q`-input `B₂` circuits of size `≤ s`. -/
def circuitCountBound (q s : Nat) : Nat :=
  (s + 1) * (2 * (q + s + 1) * (16 * (q + s) ^ 2) ^ s)

theorem circuitCountBound_mono_s {q s1 s2 : Nat} (h : s1 ≤ s2) :
    circuitCountBound q s1 ≤ circuitCountBound q s2 := by
  unfold circuitCountBound
  have h1 : s1 + 1 ≤ s2 + 1 := by omega
  have h2 : 2 * (q + s1 + 1) ≤ 2 * (q + s2 + 1) := by omega
  have hbase : 16 * (q + s1) ^ 2 ≤ 16 * (q + s2) ^ 2 :=
    Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)
  have h3 : (16 * (q + s1) ^ 2) ^ s1 ≤ (16 * (q + s2) ^ 2) ^ s2 := by
    by_cases h0 : q + s2 = 0
    · have hs1 : s1 = 0 := by omega
      have hs2 : s2 = 0 := by omega
      subst hs1; subst hs2; exact Nat.le_refl 1
    · have hp : 1 ≤ 16 * (q + s2) ^ 2 := by
        have : 1 ≤ (q + s2) ^ 2 := Nat.one_le_pow 2 (q + s2) (by omega)
        omega
      exact Nat.le_trans (Nat.pow_le_pow_left hbase s1) (Nat.pow_le_pow_right hp h)
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)

theorem exactCircuitCount_le_single (q g s : Nat) (hg : g ≤ s) :
    exactCircuitCount q g ≤ 2 * (q + s + 1) * (16 * (q + s) ^ 2) ^ s := by
  unfold exactCircuitCount
  have h1 := gateSeqCount_le q g
  have h2 : 2 * (q + g + 1) ≤ 2 * (q + s + 1) := by omega
  have h3 : (16 * (q + g) ^ 2) ^ g ≤ (16 * (q + s) ^ 2) ^ s := by
    by_cases h0 : q + s = 0
    · have hg0 : g = 0 := by omega
      have hs0 : s = 0 := by omega
      subst hg0; subst hs0; exact Nat.le_refl 1
    · have hbase : 16 * (q + g) ^ 2 ≤ 16 * (q + s) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)
      have hp : 1 ≤ 16 * (q + s) ^ 2 := by
        have : 1 ≤ (q + s) ^ 2 := Nat.one_le_pow 2 (q + s) (by omega)
        omega
      exact Nat.le_trans (Nat.pow_le_pow_left hbase g) (Nat.pow_le_pow_right hp hg)
  have hmul := Nat.mul_le_mul (Nat.le_trans h1 h3) h2
  rw [Nat.mul_comm (2 * (q + s + 1))]
  exact hmul

theorem length_allCircuitsLe_le (q s : Nat) :
    (allCircuitsLe q s).length ≤ circuitCountBound q s := by
  unfold allCircuitsLe circuitCountBound
  have h := length_flatMap_le_const (List.finRange (s + 1))
    (fun g : Fin (s + 1) => (allCircuits q g.val).map (fun c => (⟨g, c⟩ : Σ g : Fin (s + 1), Circuit q g.val)))
    (2 * (q + s + 1) * (16 * (q + s) ^ 2) ^ s)
    (fun g _ => by
      rw [List.length_map, length_allCircuits]
      exact exactCircuitCount_le_single q g.val s (by have := g.isLt; omega))
  simpa [List.length_finRange] using h

/-- **YES-Set Sparsity Theorem (`card_sizeLe_funcs_le`):**
    Any duplicate-free list `L` of `q`-input Boolean functions computable by `B₂` circuits of
    size `≤ s` has cardinality at most `circuitCountBound q s`. -/
theorem card_sizeLe_funcs_le {q s : Nat}
    (L : List ((Fin q → Bool) → Bool)) (hnd : L.Nodup)
    (hsmall : ∀ f ∈ L, Circuit.SizeLe f s) :
    L.length ≤ circuitCountBound q s := by
  classical
  have hcov : ∀ f ∈ L, ∃ p ∈ allCircuitsLe q s, p.2.eval = f := by
    intro f hf
    rcases hsmall f hf with ⟨g, hgs, c, hcomp⟩
    refine ⟨⟨⟨g, by omega⟩, c⟩, mem_allCircuitsLe hgs c, ?_⟩
    funext x; exact hcomp x
  have hle := nodup_length_le_of_cover' (fun p : Σ g : Fin (s + 1), Circuit q g.val => p.2.eval)
    L (allCircuitsLe q s) hnd hcov
  exact Nat.le_trans hle (length_allCircuitsLe_le q s)

/-! ### Complete Enumeration of All `2^(2^q)` Boolean Functions & Shannon's Theorem -/

/-- Decidable equality on `q`-input Boolean functions via exhaustive truth-table comparison. -/
def funEqBool {q : Nat} (f g : (Fin q → Bool) → Bool) : Bool :=
  (allAssignments q).all (fun x => f x == g x)

theorem funEqBool_eq_true_iff {q : Nat} (f g : (Fin q → Bool) → Bool) :
    funEqBool f g = true ↔ f = g := by
  unfold funEqBool
  rw [List.all_eq_true]
  constructor
  · intro hall; funext x
    exact eq_of_beq (hall x (mem_allAssignments q x))
  · intro h x _; subst h; exact beq_self_eq_true _

instance {q : Nat} : DecidableEq ((Fin q → Bool) → Bool) := fun f g =>
  if h : funEqBool f g = true then
    isTrue ((funEqBool_eq_true_iff f g).mp h)
  else
    isFalse (fun heq => h ((funEqBool_eq_true_iff f g).mpr heq))

/-- Enumerate all functions assigning Boolean values to elements of `dom` (defaulting to `false` outside). -/
def allFunsOn {α : Type} [DecidableEq α] : List α → List (α → Bool)
  | [] => [fun _ => false]
  | a :: rest =>
    (allFunsOn rest).map (fun f x => if x = a then false else f x) ++
    (allFunsOn rest).map (fun f x => if x = a then true  else f x)

theorem length_allFunsOn {α : Type} [DecidableEq α] (dom : List α) :
    (allFunsOn dom).length = 2 ^ dom.length := by
  induction dom with
  | nil => rfl
  | cons a rest ih =>
    simp only [allFunsOn, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem allFunsOn_default {α : Type} [DecidableEq α] (dom : List α) :
    ∀ f ∈ allFunsOn dom, ∀ x, x ∉ dom → f x = false := by
  induction dom with
  | nil =>
    intro f hf x _
    simp only [allFunsOn, List.mem_singleton] at hf
    subst hf; rfl
  | cons a rest ih =>
    intro f hf x hx
    simp only [List.mem_cons, not_or] at hx
    simp only [allFunsOn, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · simp only [hx.1, ↓reduceIte]; exact ih g hg x hx.2
    · simp only [hx.1, ↓reduceIte]; exact ih g hg x hx.2

theorem nodup_allFunsOn {α : Type} [DecidableEq α] (dom : List α) (hnd : dom.Nodup) :
    (allFunsOn dom).Nodup := by
  induction dom with
  | nil => simp [allFunsOn]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    unfold allFunsOn
    have hmap : ∀ (b : Bool),
        ((allFunsOn rest).map (fun f x => if x = a then b else f x)).Nodup := by
      intro b
      have hgen : ∀ (l : List (α → Bool)), l.Nodup → (∀ f ∈ l, f a = false) →
          (l.map (fun f x => if x = a then b else f x)).Nodup := by
        intro l hlnd hfa
        induction l with
        | nil => simp
        | cons g gs ihg =>
          rw [List.nodup_cons] at hlnd
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, ihg hlnd.2 (fun h hh => hfa h (List.mem_cons_of_mem g hh))⟩
          rintro ⟨h, hh, heq⟩
          have hgh : h = g := funext (fun x => by
            by_cases hxa : x = a
            · subst hxa
              rw [hfa h (List.mem_cons_of_mem g hh), hfa g List.mem_cons_self]
            · have := congrFun heq x
              simpa [hxa] using this)
          exact hlnd.1 (hgh ▸ hh)
      exact hgen (allFunsOn rest) (ih hnd.2) (fun f hf => allFunsOn_default rest f hf a hnd.1)
    rw [nodup_append_iff]
    refine ⟨hmap false, hmap true, ?_⟩
    intro z hz1 hz2
    rcases List.mem_map.mp hz1 with ⟨f1, _, rfl⟩
    rcases List.mem_map.mp hz2 with ⟨f2, _, heq⟩
    have ha := congrFun heq a
    simp at ha

theorem allFunsOn_complete {α : Type} [DecidableEq α] (dom : List α) (hnd : dom.Nodup)
    (f : α → Bool) : ∃ g ∈ allFunsOn dom, ∀ x ∈ dom, g x = f x := by
  induction dom with
  | nil => exact ⟨fun _ => false, List.mem_cons_self, fun _ hx => by simp at hx⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rcases ih hnd.2 with ⟨g, hg, hagree⟩
    cases hfa : f a
    · refine ⟨fun x => if x = a then false else g x, ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · simp [hfa]
        · have hxa : x ≠ a := fun h => hnd.1 (h ▸ hrest)
          simp only [hxa, ↓reduceIte]; exact hagree x hrest
    · refine ⟨fun x => if x = a then true else g x, ?_, ?_⟩
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · simp [hfa]
        · have hxa : x ≠ a := fun h => hnd.1 (h ▸ hrest)
          simp only [hxa, ↓reduceIte]; exact hagree x hrest

/-- Complete duplicate-free enumeration of all `2^(2^q)` Boolean functions on `Fin q → Bool`. -/
def allBoolFuns (q : Nat) : List ((Fin q → Bool) → Bool) :=
  allFunsOn (allAssignments q)

theorem length_allBoolFuns (q : Nat) : (allBoolFuns q).length = 2 ^ (2 ^ q) := by
  unfold allBoolFuns
  rw [length_allFunsOn, allAssignments_length]

theorem nodup_allBoolFuns (q : Nat) : (allBoolFuns q).Nodup :=
  nodup_allFunsOn (allAssignments q) (nodup_allAssignments q)

theorem mem_allBoolFuns (q : Nat) (f : (Fin q → Bool) → Bool) : f ∈ allBoolFuns q := by
  rcases allFunsOn_complete (allAssignments q) (nodup_allAssignments q) f with ⟨g, hg, hagree⟩
  have hgf : g = f := funext (fun x => hagree x (mem_allAssignments q x))
  exact hgf ▸ hg

/-- **Shannon's Existence Theorem (Exact Counting Form):**
    Whenever `circuitCountBound q s < 2 ^ (2 ^ q)`, there exists a `q`-input Boolean function
    requiring strictly more than `s` gates (`SizeGe f (s + 1)`). -/
theorem shannon_hard_function_exists (q s : Nat) (hlt : circuitCountBound q s < 2 ^ (2 ^ q)) :
    ∃ f : (Fin q → Bool) → Bool, Circuit.SizeGe f (s + 1) := by
  exact Classical.byContradiction (fun hno => by
    have hall : ∀ f ∈ allBoolFuns q, Circuit.SizeLe f s := by
      intro f _
      exact Classical.byContradiction (fun hnotle => by
        apply hno
        refine ⟨f, fun g c hcomp => Classical.byContradiction (fun hlt_g => ?_)⟩
        exact hnotle ⟨g, by omega, c, hcomp⟩)
    have hcard := card_sizeLe_funcs_le (allBoolFuns q) (nodup_allBoolFuns q) hall
    rw [length_allBoolFuns] at hcard
    omega)

/-- Power-of-two upper bound on `circuitCountBound q s` whenever `q + s + 1 ≤ 2 ^ q`. -/
theorem circuitCountBound_le_pow2 (q s : Nat) (hsmall : q + s + 1 ≤ 2 ^ q) :
    circuitCountBound q s ≤ 2 ^ ((2 * q + 4) * s + 2 * q + 1) := by
  unfold circuitCountBound
  have h1 : s + 1 ≤ 2 ^ q := by omega
  have h2 : 2 * (q + s + 1) ≤ 2 ^ (q + 1) := by
    rw [Nat.pow_succ]; omega
  have hqs : q + s ≤ 2 ^ q := by omega
  have hbase : 16 * (q + s) ^ 2 ≤ 2 ^ (2 * q + 4) := by
    have hsq : (q + s) ^ 2 ≤ (2 ^ q) ^ 2 := Nat.pow_le_pow_left hqs 2
    have hpow : 16 * (2 ^ q) ^ 2 = 2 ^ (2 * q + 4) := by
      rw [← Nat.pow_mul, show 16 = 2 ^ 4 by decide, ← Nat.pow_add]
      congr 1; omega
    exact Nat.le_trans (Nat.mul_le_mul_left 16 hsq) (Nat.le_of_eq hpow)
  have h3 : (16 * (q + s) ^ 2) ^ s ≤ 2 ^ ((2 * q + 4) * s) := by
    calc (16 * (q + s) ^ 2) ^ s
        ≤ (2 ^ (2 * q + 4)) ^ s := Nat.pow_le_pow_left hbase s
      _ = 2 ^ ((2 * q + 4) * s) := (Nat.pow_mul 2 (2 * q + 4) s).symm
  calc (s + 1) * (2 * (q + s + 1) * (16 * (q + s) ^ 2) ^ s)
      ≤ 2 ^ q * (2 ^ (q + 1) * 2 ^ ((2 * q + 4) * s)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = 2 ^ ((2 * q + 4) * s + 2 * q + 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega

/-- Helper: `8 * q + 8 < 2 ^ q` for every `q ≥ 6`. -/
private theorem linear_lt_pow2 (q : Nat) (hq : 6 ≤ q) : 8 * q + 8 < 2 ^ q := by
  induction q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 5
    · subst hk; decide
    · have hk6 : 6 ≤ k := by omega
      have hrec := ih hk6
      rw [Nat.pow_succ]
      omega

/-- **Explicit Exponential Shannon Lower Bound (`shannon_exponential_lb`):**
    For every `q ≥ 6`, there exists a `q`-input Boolean function requiring at least
    `2 ^ q / (4 * q) + 1` gates in the full binary basis `B₂`. -/
theorem shannon_exponential_lb (q : Nat) (hq : 6 ≤ q) :
    ∃ f : (Fin q → Bool) → Bool, Circuit.SizeGe f (2 ^ q / (4 * q) + 1) := by
  let s := 2 ^ q / (4 * q)
  have hlin := linear_lt_pow2 q hq
  have h4q_s : 4 * q * s ≤ 2 ^ q := Nat.mul_div_le (2 ^ q) (4 * q)
  have hsmall : q + s + 1 ≤ 2 ^ q := by
    have hs_le : s ≤ 2 ^ q / 4 := by
      have h1 : 4 * s ≤ 2 ^ q := by
        have : 4 * s ≤ 4 * q * s := by
          have : 4 ≤ 4 * q := by omega
          exact Nat.mul_le_mul_right s this
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h1)
    omega
  have hexp : (2 * q + 4) * s + 2 * q + 1 < 2 ^ q := by
    have h3 : 2 * q + 4 ≤ 3 * q := by omega
    have hmul : (2 * q + 4) * s ≤ 3 * q * s := Nat.mul_le_mul_right s h3
    have h4 : 4 * (3 * q * s) ≤ 3 * 2 ^ q := by
      have : 4 * (3 * q * s) = 3 * (4 * q * s) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      omega
    omega
  have hbound : circuitCountBound q s < 2 ^ (2 ^ q) :=
    Nat.lt_of_le_of_lt (circuitCountBound_le_pow2 q s hsmall)
      (Nat.pow_lt_pow_right (by omega) hexp)
  exact shannon_hard_function_exists q s hbound

/-! ### Computable, Formally Verified Exact Total `B₂`-MCSP Decision Procedure -/

/-- Exact truth-table match check for a single `B₂` circuit `c` against `f`. -/
def circuitMatches {q g : Nat} (c : Circuit q g) (f : (Fin q → Bool) → Bool) : Bool :=
  (allAssignments q).all (fun x => c.eval x == f x)

theorem circuitMatches_eq_true_iff {q g : Nat} (c : Circuit q g) (f : (Fin q → Bool) → Bool) :
    circuitMatches c f = true ↔ c.Computes f := by
  unfold circuitMatches Circuit.Computes
  rw [List.all_eq_true]
  constructor
  · intro hall x; exact eq_of_beq (hall x (mem_allAssignments q x))
  · intro hcomp x _; rw [hcomp x]; exact beq_self_eq_true _

/-- Exact computable decision procedure for Total `B₂`-MCSP via exhaustive circuit search
    over `allCircuitsLe q s` (search space size `≤ circuitCountBound q s`). -/
def decideMCSP (q s : Nat) (f : (Fin q → Bool) → Bool) : Bool :=
  (allCircuitsLe q s).any (fun p => circuitMatches p.2 f)

/-- **Exact Soundness & Completeness of `decideMCSP`:**
    `decideMCSP q s f = true ↔ Circuit.SizeLe f s`. -/
theorem decideMCSP_eq_true_iff (q s : Nat) (f : (Fin q → Bool) → Bool) :
    decideMCSP q s f = true ↔ Circuit.SizeLe f s := by
  unfold decideMCSP Circuit.SizeLe
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨g, hglt⟩, c⟩, _, hmatch⟩
    exact ⟨g, by omega, c, (circuitMatches_eq_true_iff c f).mp hmatch⟩
  · rintro ⟨g, hgs, c, hcomp⟩
    exact ⟨⟨⟨g, by omega⟩, c⟩, mem_allCircuitsLe hgs c, (circuitMatches_eq_true_iff c f).mpr hcomp⟩

end McspLean
