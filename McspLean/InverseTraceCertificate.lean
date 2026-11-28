import McspLean.PackedWalsh
import McspLean.ReciprocalShifts

/-!
# Unconditional 38-gate certificate for the concrete 18-bit inverse trace

The first check certifies the inverse of each field input by multiplication.
The second bounds the entire ordinary Walsh spectrum. The verifier uses
bit-sliced natural numbers and kernel reduction, with no data file.
-/
namespace McspLean.InverseTraceCertificate
open GF2Poly PackedWalsh

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def xs : List Nat := (List.range 18).map (coordinate 18)

/-- Multiply by the residue of X in the polynomial basis 0x40027. -/
private def timesX (a : List Nat) : List Nat :=
  let top := a.getLastD 0
  ((0::a).take 18).mapIdx fun i v => if mod18.testBit i then v ^^^ top else v

private def candidateMul (a b : List Nat) : List Nat :=
  a.foldr (fun col acc => List.zipWith (fun w v => w ^^^ (col &&& v)) (timesX acc) b)
    (List.replicate 18 0)

private def squares : Nat → List Nat → List Nat
  | 0, a => a
  | n+1, a => squares n (candidateMul a a)

/-- An addition chain for x^(2^18-2). Its output is verified independently
    by multiplication, including the inverse convention in row zero. -/
private def inverseColumns : List Nat :=
  let a2 := candidateMul (squares 1 xs) xs
  let a4 := candidateMul (squares 2 a2) a2
  let a8 := candidateMul (squares 4 a4) a4
  let a16 := candidateMul (squares 8 a8) a8
  let a17 := candidateMul (squares 1 a16) xs
  squares 1 a17

private def inverseColumn (i : Fin 18) : Nat := inverseColumns[i.val]?.getD 0
/-- Bit at polynomial-basis row x is the absolute trace of its inverse. -/
def truthTable18 : Nat := inverseColumn 13 ^^^ inverseColumn 17

private def xorWords {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x ^^^ xorWords f xs

private theorem xorWords_bit {α : Type} (f : α → Nat) (l : List α) (r : Nat) :
    (xorWords f l).testBit r = listXor l (fun x => (f x).testBit r) := by
  induction l with
  | nil => simp [xorWords, listXor_nil]
  | cons x xs ih => rw [xorWords, Nat.testBit_xor, ih, listXor_cons]

/-- Structure constants of field multiplication in the project's polynomial basis. -/
private def coefficient (i j k : Fin 18) : Bool :=
  (gfMul18Fast (2^i.val) (2^j.val)).testBit k.val

private theorem coefficient_spec (i j k : Fin 18) :
    coefficient i j k = gf2_18.mul (unitVec i) (unitVec j) k := by
  change _ = (polyMod (clMul (vecToNat 18 (unitVec i)) (vecToNat 18 (unitVec j))) mod18).testBit k.val
  rw [vecToNat_unitVec, vecToNat_unitVec, coefficient, gfMul18Fast_eq
    (Nat.pow_lt_pow_right (by decide) i.isLt) (Nat.pow_lt_pow_right (by decide) j.isLt)]

private def inner (b : Fin 18 → Nat) (i k : Fin 18) : Nat :=
  xorWords (fun j => if coefficient i j k then b j else 0) (List.finRange 18)

private def product (a b : Fin 18 → Nat) (k : Fin 18) : Nat :=
  xorWords (fun i => inner b i k &&& a i) (List.finRange 18)

private def lane (a : Fin 18 → Nat) (r : Nat) : Vec 18 := fun i => (a i).testBit r

private theorem inner_spec (b : Fin 18 → Nat) (i k : Fin 18) (r : Nat) :
    (inner b i k).testBit r = gf2_18.mul (unitVec i) (lane b r) k := by
  have hb := linear_func_eq_xorMask (fun y => gf2_18.mul (unitVec i) y k)
    (by rw [gf2_18.mul_zero]; rfl)
    (by intro x y; rw [gf2_18.mul_xor]; rfl) (lane b r)
  rw [hb, inner, xorWords_bit]
  unfold xorMask
  congr 1
  funext j
  dsimp only
  by_cases h : coefficient i j k = true
  · have h' := (coefficient_spec i j k).symm.trans h
    simp [h, h', lane]
  · have h' := (coefficient_spec i j k).symm.trans (Bool.eq_false_iff.mpr h)
    simp [h, h']

private theorem product_spec (a b : Fin 18 → Nat) (r : Nat) (k : Fin 18) :
    (product a b k).testBit r = gf2_18.mul (lane a r) (lane b r) k := by
  have ha := linear_func_eq_xorMask (fun x => gf2_18.mul x (lane b r) k)
    (by rw [gf2_18.zero_mul]; rfl)
    (by intro x y; rw [gf2_18.xor_mul]; rfl) (lane a r)
  rw [ha, product, xorWords_bit]
  unfold xorMask
  congr 1
  funext i
  dsimp only
  rw [Nat.testBit_and, inner_spec]
  by_cases h : gf2_18.mul (unitVec i) (lane b r) k = true
  · simp [h, lane]
  · simp [Bool.eq_false_iff.mpr h]

private theorem input_lane (x : Vec 18) : lane (coordinate 18 ∘ Fin.val) (vecToNat 18 x) = x := by
  funext i
  change (coordinate 18 i.val).testBit (vecToNat 18 x) = x i
  simp [coordinate_bit i.isLt (vecToNat_lt _ _), testBit_vecToNat, i.isLt]

private theorem trace_bits (x : Vec 18) : gf2_18.tr x = (x 13 ^^ x 17) := by
  apply eq_of_linear_on_basis (fun a b => a ^^ b) false gf2_18.tr (fun z => z 13 ^^ z 17)
  · exact gf2_18.tr_zero
  · rfl
  · exact gf2_18.tr_xor
  · intro a b
    change ((a 13 ^^ b 13) ^^ (a 17 ^^ b 17)) = ((a 13 ^^ a 17) ^^ (b 13 ^^ b 17))
    cases a 13 <;> cases b 13 <;> cases a 17 <;> cases b 17 <;> rfl
  · decide

private def unitPlane (k : Fin 18) : Nat :=
  if k.val = 0 then ones (2^18) ^^^ 1 else 0

/-- All 262144 field rows and all transform lanes are checked with natural-number
    bit operations. The final two lanes witness sharpness of the interval. -/
private theorem finite_checks :
    (∀ k : Fin 18, product (coordinate 18 ∘ Fin.val) inverseColumn k = unitPlane k) ∧
    (∀ k : Fin 18, (inverseColumn k).testBit 0 = false) ∧
    exceeds (counts 18 truthTable18 18 false) 130561 0 = ones (2^18) ∧
    exceeds (counts 18 truthTable18 18 false) 131584 0 = 0 ∧
    value (counts 18 truthTable18 18 false) 222932 = 131584 ∧
    value (counts 18 truthTable18 18 false) 75173 = 130562 := by decide

private theorem one_bit (j : Nat) : (1 : Nat).testBit j = decide (j=0) := by
  by_cases h : j=0
  · subst j; decide
  · have hf := Bool.eq_false_iff.mpr (fun he => h (Nat.testBit_one_eq_true_iff_self_eq_zero.mp he))
    simpa [h] using hf

private theorem inverse_lane (x : Vec 18) :
    lane inverseColumn (vecToNat 18 x) = gf2_18.inv x := by
  by_cases hz : x = zeroVec 18
  · subst x
    rw [vecToNat_zero, gf2_18.inv_zero]
    exact funext finite_checks.2.1
  · have hn : vecToNat 18 x ≠ 0 := by
      intro h
      apply hz
      rw [← natToVec_vecToNat x, h, natToVec_zero]
    apply Reciprocal.inv_unique
    funext k
    have h := product_spec (coordinate 18 ∘ Fin.val) inverseColumn (vecToNat 18 x) k
    rw [input_lane x, finite_checks.1 k] at h
    rw [← h]
    change (unitPlane k).testBit (vecToNat 18 x) = (1 : Nat).testBit k.val
    by_cases hk : k.val = 0 <;> simp [unitPlane, hk, ones_bit, one_bit, hn]
    exact vecToNat_lt 18 x

theorem truthTable18_spec (x : Vec 18) : truthTable18.testBit (vecToNat 18 x) = invTrace gf2_18 x := by
  rw [truthTable18, Nat.testBit_xor, invTrace, trace_bits, ← inverse_lane]
  rfl

/-- Signed Walsh bounds for every frequency of the concrete inverse trace. -/
theorem walsh_interval (ξ : Vec 18) :
    -1020 ≤ walshSum gf2_18 (invTrace gf2_18) ξ ∧
    walshSum gf2_18 (invTrace gf2_18) ξ ≤ 1024 := by
  rw [ordinary_walsh _ _ truthTable18 truthTable18_spec ξ]
  have h := value_in_range finite_checks.2.2.1 finite_checks.2.2.2.1
    (i:=characterIndex gf2_18 ξ) (vecToNat_lt _ _)
  change _ - (262144 : Int) ≥ -1020 ∧ _ - (262144 : Int) ≤ 1024
  omega

/-- The original v26 gate-bound statement with its finite Walsh assumption discharged. -/
theorem invTrace_18_sizeGe_38 :
    R_t 4 (invTrace gf2_18) ∧ Circuit.SizeGe (invTrace gf2_18) 38 := by
  apply Reciprocal.invTrace_18_sizeGe_38_of_walsh
  intro ξ _
  have h := walsh_interval ξ
  omega

private def fastIndex (a : Nat) : Nat :=
  vecToNat 18 (fun j => xorMask (natToVec 18 tmask18) (natToVec 18 (gfMul18Fast a (2^j.val))))

private theorem fastIndex_spec {a : Nat} (ha : a < 2^18) :
    characterIndex gf2_18 (natToVec 18 a) = fastIndex a := by
  unfold characterIndex fastIndex
  congr 1
  funext j
  change xorMask _ (natToVec 18 (polyMod (clMul (vecToNat 18 (natToVec 18 a))
    (vecToNat 18 (unitVec j))) mod18)) = _
  rw [vecToNat_natToVec ha, vecToNat_unitVec, gfMul18Fast_eq ha
    (Nat.pow_lt_pow_right (by decide) j.isLt)]

/-- Both endpoints occur, in the field's own trace-dual frequency convention. -/
theorem walsh_extrema :
    walshSum gf2_18 (invTrace gf2_18) (natToVec 18 11221) = -1020 ∧
    walshSum gf2_18 (invTrace gf2_18) (natToVec 18 2686) = 1024 := by
  have hmin : fastIndex 11221 = 75173 := by decide
  have hmax : fastIndex 2686 = 222932 := by decide
  rw [ordinary_walsh _ _ truthTable18 truthTable18_spec, ordinary_walsh _ _ truthTable18 truthTable18_spec,
    fastIndex_spec (by decide : 11221 < 2^18), fastIndex_spec (by decide : 2686 < 2^18),
    hmin, hmax, finite_checks.2.2.2.2.1, finite_checks.2.2.2.2.2]
  decide

end McspLean.InverseTraceCertificate
