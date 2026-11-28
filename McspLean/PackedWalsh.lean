import McspLean.GF2_18
import McspLean.GroupedRMRank

/-!
# A bit-sliced Walsh transform

A natural number stores one Boolean column, bit i for row i. A list of
columns stores a nonnegative integer per row, least significant bit first.
The butterfly counts both signs, so every addition is ordinary unsigned
addition and the final coefficient is their difference.
-/
namespace McspLean.PackedWalsh
open GF2Poly
abbrev Vec (n : Nat) := Fin n → Bool

def value : List Nat → Nat → Nat
  | [], _ => 0
  | h :: t, i => (h.testBit i).toNat + 2 * value t i

def ones (width : Nat) : Nat := (1 <<< width) - 1

theorem ones_bit (width i : Nat) : (ones width).testBit i = decide (i < width) := by
  simp [ones, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

/-- A contiguous pair of blocks, with the second above the first. -/
def join (width low high : Nat) : Nat :=
  (low &&& ones width) ||| (high <<< width)

theorem join_low {w i : Nat} (hi : i < w) (l h : Nat) :
    (join w l h).testBit i = l.testBit i := by
  simp [join, ones_bit, hi, Nat.not_le.mpr hi]

theorem join_high {w i : Nat} (l h : Nat) :
    (join w l h).testBit (w+i) = h.testBit i := by
  simp [join, ones_bit, Nat.not_lt.mpr (Nat.le_add_right _ _)]

/-- Bitplane of coordinate j on the n-input truth-table rows. -/
def coordinate : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, j =>
    if j = n then join (2^n) 0 (ones (2^n)) else
    let a := coordinate n j
    join (2^n) a a

theorem coordinate_bit {n j i : Nat} (hj : j < n) (hi : i < 2^n) :
    (coordinate n j).testBit i = i.testBit j := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    by_cases hlo : i < 2^n
    · by_cases he : j = n
      · subst j
        simp [coordinate, join_low hlo, Nat.testBit_lt_two_pow hlo]
      · simpa [coordinate, he, join_low hlo] using ih (j:=j) (by omega) hlo
    · let r := i - 2^n
      have hr : r < 2^n := by dsimp [r]; omega
      have heq : i = 2^n+r := by dsimp [r]; omega
      have hb := Nat.testBit_two_pow_mul_add 1 hr j
      simp only [Nat.mul_one] at hb
      rw [heq, hb]
      by_cases he : j = n
      · subst j; simp [coordinate, join_high, ones_bit, hr]
      · have hjn : j < n := by omega
        simpa [coordinate, he, join_high, hjn] using ih hjn hr

/-- Add two columns of unsigned integers and an incoming single-bit carry. -/
def plus : List Nat → List Nat → Nat → List Nat
  | a :: as, b :: bs, c =>
    let t := a ^^^ b
    (t ^^^ c) :: plus as bs ((a &&& b) ||| (t &&& c))
  | _, _, c => [c]

theorem plus_length {a b : List Nat} (h : a.length = b.length) (c : Nat) :
    (plus a b c).length = a.length+1 := by
  induction a generalizing b c with
  | nil => simp [plus]
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs => simp [plus, ih (by simpa using h)]

theorem value_plus {a b : List Nat} (h : a.length = b.length) (c i : Nat) :
    value (plus a b c) i = value a i + value b i + (c.testBit i).toNat := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [value, plus]
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      simp only [plus, value, ih (b:=bs) (by simpa using h), Nat.testBit_xor,
        Nat.testBit_and, Nat.testBit_or]
      cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;>
        simp <;> omega

theorem value_map_bits {l : List Nat} {f : Nat → Nat} {i j : Nat}
    (h : ∀ a, (f a).testBit i = a.testBit j) :
    value (l.map f) i = value l j := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, value, h, ih]

theorem value_zip_left {a b : List Nat} (hlen : a.length = b.length)
    {f : Nat → Nat → Nat} {i j : Nat} (h : ∀ u v, (f u v).testBit i = u.testBit j) :
    value (List.zipWith f a b) i = value a j := by
  induction a generalizing b with
  | nil => rfl
  | cons u a ih =>
    cases b with
    | nil => simp at hlen
    | cons v b => simp only [List.zipWith, value, h, ih (by simpa using hlen)]

theorem value_zip_right {a b : List Nat} (hlen : a.length = b.length)
    {f : Nat → Nat → Nat} {i j : Nat} (h : ∀ u v, (f u v).testBit i = v.testBit j) :
    value (List.zipWith f a b) i = value b j := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [value]
  | cons u a ih =>
    cases b with
    | nil => simp at hlen
    | cons v b => simp only [List.zipWith, value, h, ih (by simpa using hlen)]

def copyLow (step high low a : Nat) : Nat :=
  (a &&& low) ||| ((a <<< step) &&& high)

def signedHigh (step high low a b : Nat) : Nat :=
  ((a >>> step) &&& low) ||| (b &&& high)

def merge (n k : Nat) (same other : List Nat) : List Nat :=
  let width := 2^k
  let high := coordinate n k
  let low := ones (2^n) ^^^ high
  plus (same.map (copyLow width high low))
    (List.zipWith (signedHigh width high low) same other) 0

/-- `counts n truth k b` counts assignments giving sign bit b after k stages. -/
def counts (n truth : Nat) : Nat → Bool → List Nat
  | 0, b => [if b then truth else (ones (2^n) ^^^ truth)]
  | k+1, b => merge n k (counts n truth k b) (counts n truth k (!b))

theorem counts_length (n t k : Nat) (b : Bool) : (counts n t k b).length = k+1 := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    dsimp only [counts, merge]
    rw [plus_length (by simp [List.length_zipWith, ih])]
    simp [ih]

private theorem merge_low {n k i : Nat} (hi : i < 2^n) (hb : (coordinate n k).testBit i = false)
    {a b : List Nat} (hlen : a.length = b.length) :
    value (merge n k a b) i = value a i + value a (2^k+i) := by
  unfold merge
  rw [value_plus (by simp [List.length_zipWith, hlen])]
  rw [value_map_bits (j:=i) (by intro u; simp [copyLow, hb, ones_bit, hi])]
  rw [value_zip_left hlen (j:=2^k+i) (by intro u v; simp [signedHigh, hb, ones_bit, hi])]
  simp

private theorem merge_high {n k i : Nat} (hi : 2^k+i < 2^n)
    (hb : (coordinate n k).testBit (2^k+i) = true)
    {a b : List Nat} (hlen : a.length = b.length) :
    value (merge n k a b) (2^k+i) = value a i + value b (2^k+i) := by
  unfold merge
  rw [value_plus (by simp [List.length_zipWith, hlen])]
  rw [value_map_bits (j:=i) (by intro u; simp [copyLow, hb, ones_bit, hi])]
  rw [value_zip_right hlen (j:=2^k+i) (by intro u v; simp [signedHigh, hb, ones_bit, hi])]
  simp

private def snoc {k : Nat} (x : Vec k) (b : Bool) : Vec (k+1) :=
  fun i => if h : i.val < k then x ⟨i.val,h⟩ else b

private theorem snoc_last {k : Nat} (x : Vec k) (b : Bool) :
    snoc x b (Fin.last k) = b := by simp [snoc]

private theorem snoc_skip {k : Nat} (x : Vec k) (b : Bool) (i : Fin k) :
    snoc x b (skipIdx (Fin.last k) i) = x i := by simp [snoc, skipIdx, i.isLt]

private theorem xorMask_snoc {k : Nat} (m x : Vec k) (s b : Bool) :
    xorMask (snoc m s) (snoc x b) = ((s && b) ^^ xorMask m x) := by
  rw [xorMask_split (Fin.last k), snoc_last, snoc_last]
  simp only [snoc_skip]
  cases s <;> rfl

private theorem num_snoc {k : Nat} (x : Vec k) (b : Bool) :
    vecToNat (k+1) (snoc x b) = 2^k*b.toNat + vecToNat k x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_vecToNat, Nat.testBit_two_pow_mul_add _ (vecToNat_lt _ _) j]
  by_cases hj : j < k
  · have h' : j < k+1 := by omega
    simp [hj, h', snoc, testBit_vecToNat]
  · by_cases h' : j < k+1
    · have : j=k := by omega
      subst j; cases b <;> simp [snoc]
    · simp only [hj, h', ↓reduceDIte, ↓reduceIte]
      cases b
      · simp
      · symm
        apply Bool.eq_false_iff.mpr
        intro hh
        have := (Nat.testBit_one_eq_true_iff_self_eq_zero).mp hh
        omega

private def hit (b v : Bool) : Int := if v = b then 1 else 0

private def reference {k : Nat} (t base : Nat) (m : Vec k) (b : Bool) : Int :=
  listIntSum (allAssignments k) (fun x => hit b (t.testBit (base + vecToNat k x) ^^ xorMask m x))

private theorem reference_snoc {k : Nat} (t base : Nat) (m : Vec k) (s b : Bool) :
    reference t base (snoc m s) b =
      reference t base m b + reference t (base+2^k) m (if s then !b else b) := by
  unfold reference
  change listIntSum ((allAssignments k).map (fun x => snoc x false) ++
    (allAssignments k).map (fun x => snoc x true)) _ = _
  rw [listIntSum_append, listIntSum_map, listIntSum_map]
  congr 1
  · apply listIntSum_congr
    intro x _
    simp [num_snoc, xorMask_snoc]
  · apply listIntSum_congr
    intro x _
    simp only [num_snoc, xorMask_snoc, Bool.toNat_true, Nat.mul_one, Bool.and_true, Nat.add_assoc]
    cases s <;> cases b <;> cases t.testBit (base+(2^k+vecToNat k x)) <;>
      cases xorMask m x <;> rfl

/-- All frequency indices in a block are transformed simultaneously.
    The sum on the right uses the project's original enumeration of assignments. -/
private theorem counts_spec {n : Nat} (t k block : Nat) (m : Vec k) (b : Bool)
    (hk : k ≤ n) (hblock : 2^k*(block+1) ≤ 2^n) :
    (value (counts n t k b) (2^k*block + vecToNat k m) : Int) =
      reference t (2^k*block) m b := by
  induction k generalizing block b with
  | zero =>
    have hi : block < 2^n := by simp only [Nat.pow_zero, Nat.one_mul] at hblock; omega
    simp only [Nat.pow_zero, Nat.one_mul, vecToNat, Nat.add_zero, counts, value,
      reference, allAssignments, listIntSum_cons, listIntSum_nil, Int.add_zero]
    cases b <;> cases h : t.testBit block <;>
      simp [xorMask, listXor, ones_bit, hi, h, hit]
  | succ k ih =>
    let m0 : Vec k := fun i => m i.castSucc
    let s := m (Fin.last k)
    have hm : m = snoc m0 s := by
      funext i
      by_cases hj : i.val < k
      · simp [snoc, m0, hj]
      · have hi : i = Fin.last k := Fin.ext (by have := i.isLt; dsimp; omega)
        simp [hi, s, snoc_last]
    rw [hm, num_snoc, reference_snoc]
    let d := 2^k
    let lo := d*(2*block) + vecToNat k m0
    have hidx : vecToNat k m0 < d := vecToNat_lt _ _
    have hk' : k < n := by omega
    have hbase : 2^(k+1)*block = d*(2*block) := by simp [d, Nat.pow_succ, Nat.mul_assoc]
    have hnext : 2^(k+1)*block + d = d*(2*block+1) := by rw [hbase]; simp [Nat.mul_add]
    have hb0 : d*(2*block+1) ≤ 2^n := by
      rw [Nat.pow_succ, Nat.mul_add] at hblock
      dsimp [d]; rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    have hb1 : d*(2*block+1+1) ≤ 2^n := by
      rw [Nat.pow_succ, Nat.mul_add] at hblock
      dsimp [d]; rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]; omega
    have hi0 : lo < 2^n := by dsimp [lo]; rw [Nat.mul_add, Nat.mul_one] at hb0; omega
    have hi1 : d+lo < 2^n := by
      dsimp [lo]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hb1; omega
    have hbit0 : (coordinate n k).testBit lo = false := by
      rw [coordinate_bit hk' hi0, show lo = 2^k*(2*block)+vecToNat k m0 from rfl,
        Nat.testBit_two_pow_mul_add _ hidx]
      simp [Nat.testBit_zero]
    have hbit1 : (coordinate n k).testBit (d+lo) = true := by
      have he : d+lo = 2^k*(2*block+1)+vecToNat k m0 := by
        dsimp [lo,d]; rw [Nat.mul_add, Nat.mul_one]; omega
      rw [coordinate_bit hk' hi1, he, Nat.testBit_two_pow_mul_add _ hidx]
      simp [Nat.testBit_zero, Nat.add_mod]
    have hl (c : Bool) := ih (block:=2*block) m0 c (by omega) hb0
    have hr (c : Bool) := ih (block:=2*block+1) m0 c (by omega) hb1
    have hir : d+lo = d*(2*block+1)+vecToNat k m0 := by
      dsimp [lo]; rw [Nat.mul_add, Nat.mul_one]; omega
    change _ = reference t _ m0 b + reference t (2^(k+1)*block+d) m0 _
    rw [hnext,hbase]
    cases s with
    | false =>
      simp only [Bool.toNat_false, Nat.mul_zero, Nat.zero_add, Bool.false_eq_true, ↓reduceIte]
      change (value (merge n k _ _) lo : Int) = _
      rw [merge_low hi0 hbit0 (by simp [counts_length]), Int.natCast_add, hir, hl, hr]
    | true =>
      have hiEq : d*(2*block)+(2^k*true.toNat+vecToNat k m0) = d+lo := by
        dsimp [lo,d]; simp [Nat.add_left_comm]
      rw [hiEq]
      change (value (merge n k _ _) (2^k+lo) : Int) = _
      rw [merge_high hi1 hbit1 (by simp [counts_length]), Int.natCast_add, hir, hl, hr]
      rfl

/-- At each bit position, set the output precisely when the lane plus its
    incoming carry exceeds the constant bound. -/
def exceeds : List Nat → Nat → Nat → Nat
  | [], limit, carry => if limit = 0 then carry else 0
  | a::as, limit, carry =>
    exceeds as (limit/2) (if limit%2=0 then a ||| carry else a &&& carry)

theorem exceeds_bit (a : List Nat) (limit carry i : Nat) :
    (exceeds a limit carry).testBit i = decide (limit < value a i + (carry.testBit i).toNat) := by
  induction a generalizing limit carry with
  | nil =>
    by_cases hz : limit=0
    · subst limit; cases h : carry.testBit i <;> simp [exceeds, value, h]
    · cases carry.testBit i <;> simp [exceeds, hz, value] <;> omega
  | cons x xs ih =>
    rw [exceeds, ih]
    apply decide_eq_decide.mpr
    simp only [value]
    by_cases hz : limit%2=0 <;> simp only [hz, ↓reduceIte, Nat.testBit_or, Nat.testBit_and] <;>
      cases x.testBit i <;> cases carry.testBit i <;> simp <;> omega

private theorem sum_sign {α : Type} (l : List α) (g : α → Bool) :
    listIntSum l (fun x => boolSign (g x)) =
    2*listIntSum l (fun x => hit false (g x)) - l.length := by
  induction l with
  | nil => simp [listIntSum_nil]
  | cons x xs ih =>
    rw [listIntSum_cons, listIntSum_cons, ih, List.length_cons]
    cases g x <;> simp [boolSign, hit] <;> omega

/-- Polynomial-basis bit mask of the linear functional x ↦ Tr(ξx). -/
def characterIndex (F : GF2Field n) (ξ : Vec n) : Nat :=
  vecToNat n (fun j => F.tr (F.mul ξ (unitVec j)))

/-- The ordinary field character at any frequency is covered by the packed
    transform. The input table is indexed by the polynomial-basis bits. -/
theorem ordinary_walsh (F : GF2Field n) (g : Vec n → Bool) (t : Nat)
    (ht : ∀ x, t.testBit (vecToNat n x) = g x) (ξ : Vec n) :
    walshSum F g ξ = 2*(value (counts n t n false) (characterIndex F ξ) : Int) - (2^n : Nat) := by
  let ell := fun x => F.tr (F.mul ξ x)
  let m := fun j => ell (unitVec j)
  have hm : ∀ x, ell x = xorMask m x := linear_func_eq_xorMask ell
    (by simp [ell, F.mul_zero, F.tr_zero])
    (by intro x y; simp [ell, F.mul_xor, F.tr_xor])
  change walshSum F g ξ = 2*(value (counts n t n false) (vecToNat n m) : Int) - (2^n : Nat)
  have hv := counts_spec (n:=n) t n 0 m false (Nat.le_refl _) (by simp)
  simp only [Nat.mul_zero, Nat.zero_add, reference] at hv
  change listIntSum (allAssignments n) (fun x => boolSign (g x ^^ ell x)) = _
  rw [sum_sign, hv, allAssignments_length]
  simp only [ht, hm]

/-- Interpret a passed inclusive interval check at any individual lane. -/
theorem value_in_range {a : List Nat} {lo hi width : Nat}
    (lower : exceeds a lo 0 = ones width) (upper : exceeds a hi 0 = 0)
    {i : Nat} (h : i < width) : lo < value a i ∧ value a i ≤ hi := by
  have h1 := congrArg (fun v : Nat => v.testBit i) lower
  have h2 := congrArg (fun v : Nat => v.testBit i) upper
  simpa [exceeds_bit, ones_bit, h] using And.intro h1 h2

end McspLean.PackedWalsh
