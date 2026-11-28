import McspLean.InverseTraceCertificate

/-!
# An eleven-dimensional obstruction for the 18-bit inverse trace

Write H = GF(2^9), σ(x) = x^512, and choose b = 0x22b0, so σ(b) = b+1.
The flat H + ⟨2,b⟩ has directions 1 and 2. Every square in those directions
has a 1-edge either in H, where the inverse trace vanishes, or in b+H,
where adding 1 conjugates its two endpoints and preserves their inverse trace.

The certificate below verifies this flat in the project's concrete coordinates.
The pivot rows recover all eleven inputs. Its 512 distinct squares are checked
against the proved bit table for the actual field function.
-/
namespace McspLean.InverseTraceFlat
open GF2Poly PackedWalsh InverseTraceCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Rows of the 18-by-11 chart matrix, with low bits indexing chart coordinates. -/
private def rowMask (r : Fin 18) : Nat :=
  [0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80, 0x100, 0x1b8,
   0x200, 0xd8, 0x248, 0x5c, 0x44, 0x400, 0x7d0, 0x4a4][r.val]?.getD 0

private def pivot (i : Fin 11) : Fin 18 :=
  if i.val < 9 then ⟨i.val, by omega⟩ else if i.val = 9 then 10 else 15

private def encode (x : Vec 11) (r : Fin 18) : Bool :=
  xorMask (natToVec 11 (rowMask r)) x

private theorem encode_pivot (x : Vec 11) (i : Fin 11) : encode x (pivot i) = x i := by
  have h : ∀ i j : Fin 11, natToVec 11 (rowMask (pivot i)) j = (j == i) := by decide
  unfold encode
  rw [show natToVec 11 (rowMask (pivot i)) = (fun j => j == i) from funext (h i)]
  exact xorMask_single i x

/-- A linear injection from eleven binary coordinates into GF(2^18). -/
def chart : AffineEmb 11 18 where
  eval := encode
  affine := fun x y z r => xorMask_xor3 (natToVec 11 (rowMask r)) x y z
  inj := fun x y h => funext fun i => (encode_pivot x i).symm.trans
    ((congrFun h (pivot i)).trans (encode_pivot y i))

private def dropPair (x : Vec 11) (i : Fin 9) : Bool := x ⟨i.val + 2, by omega⟩

private def extend (y : Vec 9) (i : Fin 11) : Bool :=
  if h : 2 ≤ i.val then y ⟨i.val - 2, by omega⟩ else false

private theorem sameSquare (x : Vec 11) (a b : Bool) :
    set2 (extend (dropPair x)) 0 1 a b = set2 x 0 1 a b := by
  funext i
  by_cases hi : i = 1
  · subst i; rfl
  by_cases hj : i = 0
  · subst i; rfl
  have hk : 2 ≤ i.val := by
    have hn : i.val ≠ 0 := fun e => hj (Fin.ext e)
    have hm : i.val ≠ 1 := fun e => hi (Fin.ext e)
    omega
  rw [set2_other _ hj hi, set2_other _ hj hi]
  simp [extend, hk, dropPair]

private def tableValue (x : Vec 11) : Bool :=
  truthTable18.testBit (vecToNat 18 (chart.eval x))

private def square (f : Vec 11 → Bool) (y : Vec 11) : Bool :=
  isParity (f (set2 y 0 1 false false)) (f (set2 y 0 1 false true))
    (f (set2 y 0 1 true false)) (f (set2 y 0 1 true true))

private theorem square_check :
    ∀ j : Fin 512, square tableValue (extend (natToVec 9 j.val)) = false := by decide

/-- The chart's first two coordinates realize neither XOR nor XNOR. -/
theorem no_parity_square (x : Vec 11) :
    isParity (invTrace gf2_18 (chart.eval (set2 x 0 1 false false)))
      (invTrace gf2_18 (chart.eval (set2 x 0 1 false true)))
      (invTrace gf2_18 (chart.eval (set2 x 0 1 true false)))
      (invTrace gf2_18 (chart.eval (set2 x 0 1 true true))) = false := by
  have h := square_check ⟨vecToNat 9 (dropPair x), vecToNat_lt _ _⟩
  rw [natToVec_vecToNat] at h
  simpa only [square, sameSquare, tableValue, truthTable18_spec] using h

/-- The 18-bit inverse trace fails the affine pair test already at codimension 7. -/
theorem invTrace_18_fails_R7 : ¬ R_t 7 (invTrace gf2_18) := by
  intro h
  obtain ⟨x, hx⟩ := (h 11 (by decide) chart 0 1 (by decide)).2
  exact Bool.noConfusion ((no_parity_square x).symm.trans hx)

end McspLean.InverseTraceFlat
