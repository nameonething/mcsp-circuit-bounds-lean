import McspLean.TaggedMatching

/-!
# The padded tagged edge-incidence table of the 32-vertex Möbius ladder

Edge names 0–31 follow the rim in cyclic order. Edge 32+i is the antipodal
chord from i to i+16. Names 48–63 are padding. The first six input bits give
the row edge, the next six give the column edge, and the last two are the row
and column tags. Both edge names are little endian.
-/

namespace Monograph.MobiusLadder

open McspLean
open McspLean.TaggedRectangles

abbrev Row := Fin 14 → Bool

def leftEnd (e : Nat) := if e < 32 then e else e - 32
def rightEnd (e : Nat) := if e < 32 then (e + 1) % 32 else e - 16

private theorem left_bound : ∀ e : Fin 48, leftEnd e.val < 32 := by decide
private theorem right_bound : ∀ e : Fin 48, rightEnd e.val < 32 := by decide
private theorem ends_differ : ∀ e : Fin 48, leftEnd e.val ≠ rightEnd e.val := by decide

def graph : Graph (Fin 48) (Fin 32) where
  left e := ⟨leftEnd e.val, left_bound e⟩
  right e := ⟨rightEnd e.val, right_bound e⟩
  loopless e h := ends_differ e (congrArg Fin.val h)

private def meets (e f : Nat) : Bool :=
  (leftEnd e == leftEnd f) || (leftEnd e == rightEnd f) ||
  (rightEnd e == leftEnd f) || (rightEnd e == rightEnd f)

def entry (e f : Nat) (b c : Bool) : Bool :=
  decide (e < 48) && decide (f < 48) &&
  (((e == f) && (!b || c)) || ((!c) && (e != f) && meets e f))

private theorem meets_iff (e f : Fin 48) :
    meets e.val f.val = true ↔ graph.Meets e f := by
  constructor
  · intro h
    simp only [meets, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · exact ⟨graph.left e, Or.inl rfl, Or.inl (Fin.ext h)⟩
    · exact ⟨graph.left e, Or.inl rfl, Or.inr (Fin.ext h)⟩
    · exact ⟨graph.right e, Or.inr rfl, Or.inl (Fin.ext h)⟩
    · exact ⟨graph.right e, Or.inr rfl, Or.inr (Fin.ext h)⟩
  · rintro ⟨v, he, hf⟩
    simp only [meets, Bool.or_eq_true, beq_iff_eq]
    rcases he with he | he <;> rcases hf with hf | hf
    · exact Or.inl (Or.inl (Or.inl (congrArg Fin.val (he.symm.trans hf))))
    · exact Or.inl (Or.inl (Or.inr (congrArg Fin.val (he.symm.trans hf))))
    · exact Or.inl (Or.inr (congrArg Fin.val (he.symm.trans hf)))
    · exact Or.inr (congrArg Fin.val (he.symm.trans hf))

theorem entry_graph (e f : Fin 48) (b c : Bool) :
    entry e.val f.val b c = true ↔ graph.Entry (b, e) (c, f) := by
  have heq : e.val = f.val ↔ e = f := ⟨Fin.ext, congrArg Fin.val⟩
  cases b <;> cases c <;> simp [entry, e.isLt, f.isLt, Graph.Entry, heq, meets_iff]

theorem invalid_edge_zero {e f : Nat} (h : 48 ≤ e ∨ 48 ≤ f) (b c : Bool) :
    entry e f b c = false := by
  rcases h with he | hf
  · simp [entry, Nat.not_lt_of_ge he]
  · simp [entry, Nat.not_lt_of_ge hf]

private def word6 (a b c d e f : Bool) :=
  a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat + 32 * f.toNat

def table (x : Row) := entry (word6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
  (word6 (x 6) (x 7) (x 8) (x 9) (x 10) (x 11)) (x 12) (x 13)

private def eqOp : Op2 := ⟨true, false, false, true⟩
private def norOp : Op2 := ⟨true, false, false, false⟩
private def andNotOp : Op2 := ⟨false, false, true, false⟩
private def orNotOp : Op2 := ⟨true, false, true, true⟩
private def nandOp : Op2 := ⟨true, true, true, false⟩

/-- Literal numbered gate sequence, beginning with output wire 14. -/
private def spec : Nat → Op2 × Nat × Nat
  | 0 => (Op2.xorOp, 0, 6)
  | 1 => (Op2.xorOp, 1, 7)
  | 2 => (Op2.xorOp, 2, 8)
  | 3 => (Op2.xorOp, 3, 9)
  | 4 => (Op2.xorOp, 4, 10)
  | 5 => (Op2.xorOp, 5, 11)
  | 6 => (Op2.orOp, 14, 15)
  | 7 => (Op2.orOp, 20, 16)
  | 8 => (Op2.orOp, 21, 17)
  | 9 => (eqOp, 15, 0)
  | 10 => (Op2.andOp, 14, 23)
  | 11 => (Op2.andOp, 0, 1)
  | 12 => (eqOp, 16, 25)
  | 13 => (Op2.andOp, 24, 26)
  | 14 => (Op2.andOp, 25, 2)
  | 15 => (eqOp, 17, 28)
  | 16 => (Op2.andOp, 27, 29)
  | 17 => (Op2.andOp, 28, 3)
  | 18 => (eqOp, 18, 31)
  | 19 => (Op2.andOp, 30, 32)
  | 20 => (eqOp, 15, 6)
  | 21 => (Op2.andOp, 14, 34)
  | 22 => (Op2.andOp, 6, 7)
  | 23 => (eqOp, 16, 36)
  | 24 => (Op2.andOp, 35, 37)
  | 25 => (Op2.andOp, 36, 8)
  | 26 => (eqOp, 17, 39)
  | 27 => (Op2.andOp, 38, 40)
  | 28 => (Op2.andOp, 39, 9)
  | 29 => (eqOp, 18, 42)
  | 30 => (Op2.andOp, 41, 43)
  | 31 => (norOp, 5, 11)
  | 32 => (Op2.orOp, 33, 44)
  | 33 => (Op2.andOp, 45, 46)
  | 34 => (andNotOp, 11, 5)
  | 35 => (orNotOp, 30, 22)
  | 36 => (Op2.andOp, 48, 49)
  | 37 => (andNotOp, 5, 11)
  | 38 => (orNotOp, 41, 22)
  | 39 => (Op2.andOp, 51, 52)
  | 40 => (Op2.orOp, 47, 50)
  | 41 => (Op2.orOp, 54, 53)
  | 42 => (Op2.orOp, 22, 18)
  | 43 => (Op2.orOp, 56, 19)
  | 44 => (orNotOp, 13, 12)
  | 45 => (andNotOp, 58, 57)
  | 46 => (andNotOp, 55, 13)
  | 47 => (Op2.orOp, 59, 60)
  | 48 => (nandOp, 5, 4)
  | 49 => (nandOp, 11, 10)
  | 50 => (Op2.andOp, 62, 63)
  | 51 => (Op2.andOp, 61, 64)
  | _ => (Op2.andOp, 0, 0)

private theorem topology : ∀ k : Fin 52,
    (spec k.val).2.1 < 14 + k.val ∧ (spec k.val).2.2 < 14 + k.val := by decide

def circuit : Circuit 14 52 where
  gates k := ⟨(spec k.val).1, ⟨(spec k.val).2.1, (topology k).1⟩,
    ⟨(spec k.val).2.2, (topology k).2⟩⟩
  out := .wire 65 false

/-- An ordinary straight-line evaluation sharing intermediate values. Its
input and gate recurrence are verified below against the dependent circuit. -/
private def signal {α : Type} (applyOp : Op2 → α → α → α) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 : α) : Nat → α :=
  let w14 := applyOp Op2.xorOp w0 w6
  let w15 := applyOp Op2.xorOp w1 w7
  let w16 := applyOp Op2.xorOp w2 w8
  let w17 := applyOp Op2.xorOp w3 w9
  let w18 := applyOp Op2.xorOp w4 w10
  let w19 := applyOp Op2.xorOp w5 w11
  let w20 := applyOp Op2.orOp w14 w15
  let w21 := applyOp Op2.orOp w20 w16
  let w22 := applyOp Op2.orOp w21 w17
  let w23 := applyOp eqOp w15 w0
  let w24 := applyOp Op2.andOp w14 w23
  let w25 := applyOp Op2.andOp w0 w1
  let w26 := applyOp eqOp w16 w25
  let w27 := applyOp Op2.andOp w24 w26
  let w28 := applyOp Op2.andOp w25 w2
  let w29 := applyOp eqOp w17 w28
  let w30 := applyOp Op2.andOp w27 w29
  let w31 := applyOp Op2.andOp w28 w3
  let w32 := applyOp eqOp w18 w31
  let w33 := applyOp Op2.andOp w30 w32
  let w34 := applyOp eqOp w15 w6
  let w35 := applyOp Op2.andOp w14 w34
  let w36 := applyOp Op2.andOp w6 w7
  let w37 := applyOp eqOp w16 w36
  let w38 := applyOp Op2.andOp w35 w37
  let w39 := applyOp Op2.andOp w36 w8
  let w40 := applyOp eqOp w17 w39
  let w41 := applyOp Op2.andOp w38 w40
  let w42 := applyOp Op2.andOp w39 w9
  let w43 := applyOp eqOp w18 w42
  let w44 := applyOp Op2.andOp w41 w43
  let w45 := applyOp norOp w5 w11
  let w46 := applyOp Op2.orOp w33 w44
  let w47 := applyOp Op2.andOp w45 w46
  let w48 := applyOp andNotOp w11 w5
  let w49 := applyOp orNotOp w30 w22
  let w50 := applyOp Op2.andOp w48 w49
  let w51 := applyOp andNotOp w5 w11
  let w52 := applyOp orNotOp w41 w22
  let w53 := applyOp Op2.andOp w51 w52
  let w54 := applyOp Op2.orOp w47 w50
  let w55 := applyOp Op2.orOp w54 w53
  let w56 := applyOp Op2.orOp w22 w18
  let w57 := applyOp Op2.orOp w56 w19
  let w58 := applyOp orNotOp w13 w12
  let w59 := applyOp andNotOp w58 w57
  let w60 := applyOp andNotOp w55 w13
  let w61 := applyOp Op2.orOp w59 w60
  let w62 := applyOp nandOp w5 w4
  let w63 := applyOp nandOp w11 w10
  let w64 := applyOp Op2.andOp w62 w63
  let w65 := applyOp Op2.andOp w61 w64
  fun i => match i with
    | 0 => w0
    | 1 => w1
    | 2 => w2
    | 3 => w3
    | 4 => w4
    | 5 => w5
    | 6 => w6
    | 7 => w7
    | 8 => w8
    | 9 => w9
    | 10 => w10
    | 11 => w11
    | 12 => w12
    | 13 => w13
    | 14 => w14
    | 15 => w15
    | 16 => w16
    | 17 => w17
    | 18 => w18
    | 19 => w19
    | 20 => w20
    | 21 => w21
    | 22 => w22
    | 23 => w23
    | 24 => w24
    | 25 => w25
    | 26 => w26
    | 27 => w27
    | 28 => w28
    | 29 => w29
    | 30 => w30
    | 31 => w31
    | 32 => w32
    | 33 => w33
    | 34 => w34
    | 35 => w35
    | 36 => w36
    | 37 => w37
    | 38 => w38
    | 39 => w39
    | 40 => w40
    | 41 => w41
    | 42 => w42
    | 43 => w43
    | 44 => w44
    | 45 => w45
    | 46 => w46
    | 47 => w47
    | 48 => w48
    | 49 => w49
    | 50 => w50
    | 51 => w51
    | 52 => w52
    | 53 => w53
    | 54 => w54
    | 55 => w55
    | 56 => w56
    | 57 => w57
    | 58 => w58
    | 59 => w59
    | 60 => w60
    | 61 => w61
    | 62 => w62
    | 63 => w63
    | 64 => w64
    | 65 => w65
    | _ => w0

private def atWire (x : Row) := signal Op2.eval (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13)

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem signal_input (x : Row) (i : Fin 14) : atWire x i.val = x i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨k + 14, h⟩ => omega

private theorem signal_gate (x : Row) (k : Fin 52) :
    atWire x (14 + k.val) =
      (circuit.gates k).op.eval (atWire x (circuit.gates k).lhs.val)
        (atWire x (circuit.gates k).rhs.val) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => rfl
  | ⟨16, _⟩ => rfl
  | ⟨17, _⟩ => rfl
  | ⟨18, _⟩ => rfl
  | ⟨19, _⟩ => rfl
  | ⟨20, _⟩ => rfl
  | ⟨21, _⟩ => rfl
  | ⟨22, _⟩ => rfl
  | ⟨23, _⟩ => rfl
  | ⟨24, _⟩ => rfl
  | ⟨25, _⟩ => rfl
  | ⟨26, _⟩ => rfl
  | ⟨27, _⟩ => rfl
  | ⟨28, _⟩ => rfl
  | ⟨29, _⟩ => rfl
  | ⟨30, _⟩ => rfl
  | ⟨31, _⟩ => rfl
  | ⟨32, _⟩ => rfl
  | ⟨33, _⟩ => rfl
  | ⟨34, _⟩ => rfl
  | ⟨35, _⟩ => rfl
  | ⟨36, _⟩ => rfl
  | ⟨37, _⟩ => rfl
  | ⟨38, _⟩ => rfl
  | ⟨39, _⟩ => rfl
  | ⟨40, _⟩ => rfl
  | ⟨41, _⟩ => rfl
  | ⟨42, _⟩ => rfl
  | ⟨43, _⟩ => rfl
  | ⟨44, _⟩ => rfl
  | ⟨45, _⟩ => rfl
  | ⟨46, _⟩ => rfl
  | ⟨47, _⟩ => rfl
  | ⟨48, _⟩ => rfl
  | ⟨49, _⟩ => rfl
  | ⟨50, _⟩ => rfl
  | ⟨51, _⟩ => rfl
  | ⟨k + 52, h⟩ => omega

private theorem signal_agrees (x : Row) (w : Fin (14 + 52)) :
    circuit.evalWire x w = atWire x w.val := by
  suffices ∀ (i : Nat) (u : Fin (14 + 52)), u.val = i →
      circuit.evalWire x u = atWire x i from this w.val w rfl
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rintro ⟨w, hw⟩ rfl
    by_cases hi : w < 14
    · exact (circuit.evalWire_input x ⟨w, hi⟩).trans (signal_input x ⟨w, hi⟩).symm
    · let k : Fin 52 := ⟨w - 14, by omega⟩
      have ha : 14 + k.val = w := by dsimp [k]; omega
      have hwire : (⟨w, hw⟩ : Fin (14 + 52)) = ⟨14 + k.val, by omega⟩ := Fin.ext ha.symm
      rw [hwire, circuit.evalWire_gate]
      have hl := (circuit.gates k).lhs.isLt
      have hr := (circuit.gates k).rhs.isLt
      rw [ih _ (by omega : (circuit.gates k).lhs.val < w) _ rfl,
        ih _ (by omega : (circuit.gates k).rhs.val < w) _ rfl, ← signal_gate]

private def wordOp (op : Op2) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | ⟨false, false, false, false⟩ => 0
  | ⟨false, false, false, true⟩ => x &&& y
  | ⟨false, false, true, false⟩ => x &&& ~~~y
  | ⟨false, false, true, true⟩ => x
  | ⟨false, true, false, false⟩ => ~~~x &&& y
  | ⟨false, true, false, true⟩ => y
  | ⟨false, true, true, false⟩ => x ^^^ y
  | ⟨false, true, true, true⟩ => x ||| y
  | ⟨true, false, false, false⟩ => ~~~(x ||| y)
  | ⟨true, false, false, true⟩ => ~~~(x ^^^ y)
  | ⟨true, false, true, false⟩ => ~~~y
  | ⟨true, false, true, true⟩ => x ||| ~~~y
  | ⟨true, true, false, false⟩ => ~~~x
  | ⟨true, true, false, true⟩ => ~~~x ||| y
  | ⟨true, true, true, false⟩ => ~~~(x &&& y)
  | ⟨true, true, true, true⟩ => BitVec.allOnes 64

private theorem wordOp_bit (op : Op2) (x y : BitVec 64) (i : Fin 64) :
    (wordOp op x y).getLsbD i.val = op.eval (x.getLsbD i.val) (y.getLsbD i.val) := by
  have zeroBit : (0 : BitVec 64).getLsbD i.val = false := BitVec.getLsbD_zero
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases h₁ : x.getLsbD i.val <;> cases h₂ : y.getLsbD i.val <;>
    simp only [wordOp, Op2.eval, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, zeroBit, i.isLt,
      decide_true, h₁, h₂] <;> rfl

private def solid (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0

private theorem solid_bit (b : Bool) (i : Fin 64) : (solid b).getLsbD i.val = b := by
  cases b with
  | false => exact BitVec.getLsbD_zero
  | true =>
    change (BitVec.allOnes 64).getLsbD i.val = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true i.isLt

private def digitMask (i : Fin 6) : BitVec 64 := match i.val with
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0

private theorem mask_bit : ∀ (j : Fin 6) (f : Fin 64),
    (digitMask j).getLsbD f.val = f.val.testBit j.val := by decide

private def circuitColumns (e : Fin 64) (b c : Bool) : BitVec 64 :=
  signal wordOp (solid (e.val.testBit 0)) (solid (e.val.testBit 1)) (solid (e.val.testBit 2)) (solid (e.val.testBit 3)) (solid (e.val.testBit 4)) (solid (e.val.testBit 5))
    (digitMask 0) (digitMask 1) (digitMask 2) (digitMask 3) (digitMask 4) (digitMask 5) (solid b) (solid c) 65

private theorem read_signal (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 : BitVec 64) (i : Fin 64) :
    (signal wordOp w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 65).getLsbD i.val =
      signal Op2.eval (w0.getLsbD i.val) (w1.getLsbD i.val) (w2.getLsbD i.val) (w3.getLsbD i.val) (w4.getLsbD i.val) (w5.getLsbD i.val) (w6.getLsbD i.val) (w7.getLsbD i.val) (w8.getLsbD i.val) (w9.getLsbD i.val) (w10.getLsbD i.val) (w11.getLsbD i.val) (w12.getLsbD i.val) (w13.getLsbD i.val) 65 := by
  simp only [signal, wordOp_bit]

private def graphColumns (e : Fin 64) (b c : Bool) : BitVec 64 :=
  (BitVec.ofBoolListLE (List.ofFn (fun f : Fin 64 => entry e.val f.val b c))).cast (by simp)

private theorem graph_column (e f : Fin 64) (b c : Bool) :
    (graphColumns e b c).getLsbD f.val = entry e.val f.val b c := by
  simp only [graphColumns, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, f.isLt, ↓reduceDIte, Option.getD_some]

local macro "through_word " word:num : tactic =>
  `(tactic| (apply Eq.trans (b := ($word : BitVec 64)) <;> decide +kernel))

private theorem checked0 (b c : Bool) : circuitColumns 0 b c = graphColumns 0 b c := by
  cases b <;> cases c
  · through_word 0x0000000380000003
  · through_word 0x0000000000000001
  · through_word 0x0000000380000002
  · through_word 0x0000000000000001

private theorem checked1 (b c : Bool) : circuitColumns 1 b c = graphColumns 1 b c := by
  cases b <;> cases c
  · through_word 0x0000000600000007
  · through_word 0x0000000000000002
  · through_word 0x0000000600000005
  · through_word 0x0000000000000002

private theorem checked2 (b c : Bool) : circuitColumns 2 b c = graphColumns 2 b c := by
  cases b <;> cases c
  · through_word 0x0000000c0000000e
  · through_word 0x0000000000000004
  · through_word 0x0000000c0000000a
  · through_word 0x0000000000000004

private theorem checked3 (b c : Bool) : circuitColumns 3 b c = graphColumns 3 b c := by
  cases b <;> cases c
  · through_word 0x000000180000001c
  · through_word 0x0000000000000008
  · through_word 0x0000001800000014
  · through_word 0x0000000000000008

private theorem checked4 (b c : Bool) : circuitColumns 4 b c = graphColumns 4 b c := by
  cases b <;> cases c
  · through_word 0x0000003000000038
  · through_word 0x0000000000000010
  · through_word 0x0000003000000028
  · through_word 0x0000000000000010

private theorem checked5 (b c : Bool) : circuitColumns 5 b c = graphColumns 5 b c := by
  cases b <;> cases c
  · through_word 0x0000006000000070
  · through_word 0x0000000000000020
  · through_word 0x0000006000000050
  · through_word 0x0000000000000020

private theorem checked6 (b c : Bool) : circuitColumns 6 b c = graphColumns 6 b c := by
  cases b <;> cases c
  · through_word 0x000000c0000000e0
  · through_word 0x0000000000000040
  · through_word 0x000000c0000000a0
  · through_word 0x0000000000000040

private theorem checked7 (b c : Bool) : circuitColumns 7 b c = graphColumns 7 b c := by
  cases b <;> cases c
  · through_word 0x00000180000001c0
  · through_word 0x0000000000000080
  · through_word 0x0000018000000140
  · through_word 0x0000000000000080

private theorem checked8 (b c : Bool) : circuitColumns 8 b c = graphColumns 8 b c := by
  cases b <;> cases c
  · through_word 0x0000030000000380
  · through_word 0x0000000000000100
  · through_word 0x0000030000000280
  · through_word 0x0000000000000100

private theorem checked9 (b c : Bool) : circuitColumns 9 b c = graphColumns 9 b c := by
  cases b <;> cases c
  · through_word 0x0000060000000700
  · through_word 0x0000000000000200
  · through_word 0x0000060000000500
  · through_word 0x0000000000000200

private theorem checked10 (b c : Bool) : circuitColumns 10 b c = graphColumns 10 b c := by
  cases b <;> cases c
  · through_word 0x00000c0000000e00
  · through_word 0x0000000000000400
  · through_word 0x00000c0000000a00
  · through_word 0x0000000000000400

private theorem checked11 (b c : Bool) : circuitColumns 11 b c = graphColumns 11 b c := by
  cases b <;> cases c
  · through_word 0x0000180000001c00
  · through_word 0x0000000000000800
  · through_word 0x0000180000001400
  · through_word 0x0000000000000800

private theorem checked12 (b c : Bool) : circuitColumns 12 b c = graphColumns 12 b c := by
  cases b <;> cases c
  · through_word 0x0000300000003800
  · through_word 0x0000000000001000
  · through_word 0x0000300000002800
  · through_word 0x0000000000001000

private theorem checked13 (b c : Bool) : circuitColumns 13 b c = graphColumns 13 b c := by
  cases b <;> cases c
  · through_word 0x0000600000007000
  · through_word 0x0000000000002000
  · through_word 0x0000600000005000
  · through_word 0x0000000000002000

private theorem checked14 (b c : Bool) : circuitColumns 14 b c = graphColumns 14 b c := by
  cases b <;> cases c
  · through_word 0x0000c0000000e000
  · through_word 0x0000000000004000
  · through_word 0x0000c0000000a000
  · through_word 0x0000000000004000

private theorem checked15 (b c : Bool) : circuitColumns 15 b c = graphColumns 15 b c := by
  cases b <;> cases c
  · through_word 0x000080010001c000
  · through_word 0x0000000000008000
  · through_word 0x0000800100014000
  · through_word 0x0000000000008000

private theorem checked16 (b c : Bool) : circuitColumns 16 b c = graphColumns 16 b c := by
  cases b <;> cases c
  · through_word 0x0000000300038000
  · through_word 0x0000000000010000
  · through_word 0x0000000300028000
  · through_word 0x0000000000010000

private theorem checked17 (b c : Bool) : circuitColumns 17 b c = graphColumns 17 b c := by
  cases b <;> cases c
  · through_word 0x0000000600070000
  · through_word 0x0000000000020000
  · through_word 0x0000000600050000
  · through_word 0x0000000000020000

private theorem checked18 (b c : Bool) : circuitColumns 18 b c = graphColumns 18 b c := by
  cases b <;> cases c
  · through_word 0x0000000c000e0000
  · through_word 0x0000000000040000
  · through_word 0x0000000c000a0000
  · through_word 0x0000000000040000

private theorem checked19 (b c : Bool) : circuitColumns 19 b c = graphColumns 19 b c := by
  cases b <;> cases c
  · through_word 0x00000018001c0000
  · through_word 0x0000000000080000
  · through_word 0x0000001800140000
  · through_word 0x0000000000080000

private theorem checked20 (b c : Bool) : circuitColumns 20 b c = graphColumns 20 b c := by
  cases b <;> cases c
  · through_word 0x0000003000380000
  · through_word 0x0000000000100000
  · through_word 0x0000003000280000
  · through_word 0x0000000000100000

private theorem checked21 (b c : Bool) : circuitColumns 21 b c = graphColumns 21 b c := by
  cases b <;> cases c
  · through_word 0x0000006000700000
  · through_word 0x0000000000200000
  · through_word 0x0000006000500000
  · through_word 0x0000000000200000

private theorem checked22 (b c : Bool) : circuitColumns 22 b c = graphColumns 22 b c := by
  cases b <;> cases c
  · through_word 0x000000c000e00000
  · through_word 0x0000000000400000
  · through_word 0x000000c000a00000
  · through_word 0x0000000000400000

private theorem checked23 (b c : Bool) : circuitColumns 23 b c = graphColumns 23 b c := by
  cases b <;> cases c
  · through_word 0x0000018001c00000
  · through_word 0x0000000000800000
  · through_word 0x0000018001400000
  · through_word 0x0000000000800000

private theorem checked24 (b c : Bool) : circuitColumns 24 b c = graphColumns 24 b c := by
  cases b <;> cases c
  · through_word 0x0000030003800000
  · through_word 0x0000000001000000
  · through_word 0x0000030002800000
  · through_word 0x0000000001000000

private theorem checked25 (b c : Bool) : circuitColumns 25 b c = graphColumns 25 b c := by
  cases b <;> cases c
  · through_word 0x0000060007000000
  · through_word 0x0000000002000000
  · through_word 0x0000060005000000
  · through_word 0x0000000002000000

private theorem checked26 (b c : Bool) : circuitColumns 26 b c = graphColumns 26 b c := by
  cases b <;> cases c
  · through_word 0x00000c000e000000
  · through_word 0x0000000004000000
  · through_word 0x00000c000a000000
  · through_word 0x0000000004000000

private theorem checked27 (b c : Bool) : circuitColumns 27 b c = graphColumns 27 b c := by
  cases b <;> cases c
  · through_word 0x000018001c000000
  · through_word 0x0000000008000000
  · through_word 0x0000180014000000
  · through_word 0x0000000008000000

private theorem checked28 (b c : Bool) : circuitColumns 28 b c = graphColumns 28 b c := by
  cases b <;> cases c
  · through_word 0x0000300038000000
  · through_word 0x0000000010000000
  · through_word 0x0000300028000000
  · through_word 0x0000000010000000

private theorem checked29 (b c : Bool) : circuitColumns 29 b c = graphColumns 29 b c := by
  cases b <;> cases c
  · through_word 0x0000600070000000
  · through_word 0x0000000020000000
  · through_word 0x0000600050000000
  · through_word 0x0000000020000000

private theorem checked30 (b c : Bool) : circuitColumns 30 b c = graphColumns 30 b c := by
  cases b <;> cases c
  · through_word 0x0000c000e0000000
  · through_word 0x0000000040000000
  · through_word 0x0000c000a0000000
  · through_word 0x0000000040000000

private theorem checked31 (b c : Bool) : circuitColumns 31 b c = graphColumns 31 b c := by
  cases b <;> cases c
  · through_word 0x00008001c0000001
  · through_word 0x0000000080000000
  · through_word 0x0000800140000001
  · through_word 0x0000000080000000

private theorem checked32 (b c : Bool) : circuitColumns 32 b c = graphColumns 32 b c := by
  cases b <;> cases c
  · through_word 0x0000000180018001
  · through_word 0x0000000100000000
  · through_word 0x0000000080018001
  · through_word 0x0000000100000000

private theorem checked33 (b c : Bool) : circuitColumns 33 b c = graphColumns 33 b c := by
  cases b <;> cases c
  · through_word 0x0000000200030003
  · through_word 0x0000000200000000
  · through_word 0x0000000000030003
  · through_word 0x0000000200000000

private theorem checked34 (b c : Bool) : circuitColumns 34 b c = graphColumns 34 b c := by
  cases b <;> cases c
  · through_word 0x0000000400060006
  · through_word 0x0000000400000000
  · through_word 0x0000000000060006
  · through_word 0x0000000400000000

private theorem checked35 (b c : Bool) : circuitColumns 35 b c = graphColumns 35 b c := by
  cases b <;> cases c
  · through_word 0x00000008000c000c
  · through_word 0x0000000800000000
  · through_word 0x00000000000c000c
  · through_word 0x0000000800000000

private theorem checked36 (b c : Bool) : circuitColumns 36 b c = graphColumns 36 b c := by
  cases b <;> cases c
  · through_word 0x0000001000180018
  · through_word 0x0000001000000000
  · through_word 0x0000000000180018
  · through_word 0x0000001000000000

private theorem checked37 (b c : Bool) : circuitColumns 37 b c = graphColumns 37 b c := by
  cases b <;> cases c
  · through_word 0x0000002000300030
  · through_word 0x0000002000000000
  · through_word 0x0000000000300030
  · through_word 0x0000002000000000

private theorem checked38 (b c : Bool) : circuitColumns 38 b c = graphColumns 38 b c := by
  cases b <;> cases c
  · through_word 0x0000004000600060
  · through_word 0x0000004000000000
  · through_word 0x0000000000600060
  · through_word 0x0000004000000000

private theorem checked39 (b c : Bool) : circuitColumns 39 b c = graphColumns 39 b c := by
  cases b <;> cases c
  · through_word 0x0000008000c000c0
  · through_word 0x0000008000000000
  · through_word 0x0000000000c000c0
  · through_word 0x0000008000000000

private theorem checked40 (b c : Bool) : circuitColumns 40 b c = graphColumns 40 b c := by
  cases b <;> cases c
  · through_word 0x0000010001800180
  · through_word 0x0000010000000000
  · through_word 0x0000000001800180
  · through_word 0x0000010000000000

private theorem checked41 (b c : Bool) : circuitColumns 41 b c = graphColumns 41 b c := by
  cases b <;> cases c
  · through_word 0x0000020003000300
  · through_word 0x0000020000000000
  · through_word 0x0000000003000300
  · through_word 0x0000020000000000

private theorem checked42 (b c : Bool) : circuitColumns 42 b c = graphColumns 42 b c := by
  cases b <;> cases c
  · through_word 0x0000040006000600
  · through_word 0x0000040000000000
  · through_word 0x0000000006000600
  · through_word 0x0000040000000000

private theorem checked43 (b c : Bool) : circuitColumns 43 b c = graphColumns 43 b c := by
  cases b <;> cases c
  · through_word 0x000008000c000c00
  · through_word 0x0000080000000000
  · through_word 0x000000000c000c00
  · through_word 0x0000080000000000

private theorem checked44 (b c : Bool) : circuitColumns 44 b c = graphColumns 44 b c := by
  cases b <;> cases c
  · through_word 0x0000100018001800
  · through_word 0x0000100000000000
  · through_word 0x0000000018001800
  · through_word 0x0000100000000000

private theorem checked45 (b c : Bool) : circuitColumns 45 b c = graphColumns 45 b c := by
  cases b <;> cases c
  · through_word 0x0000200030003000
  · through_word 0x0000200000000000
  · through_word 0x0000000030003000
  · through_word 0x0000200000000000

private theorem checked46 (b c : Bool) : circuitColumns 46 b c = graphColumns 46 b c := by
  cases b <;> cases c
  · through_word 0x0000400060006000
  · through_word 0x0000400000000000
  · through_word 0x0000000060006000
  · through_word 0x0000400000000000

private theorem checked47 (b c : Bool) : circuitColumns 47 b c = graphColumns 47 b c := by
  cases b <;> cases c
  · through_word 0x00008000c000c000
  · through_word 0x0000800000000000
  · through_word 0x00000000c000c000
  · through_word 0x0000800000000000

private theorem checked48 (b c : Bool) : circuitColumns 48 b c = graphColumns 48 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked49 (b c : Bool) : circuitColumns 49 b c = graphColumns 49 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked50 (b c : Bool) : circuitColumns 50 b c = graphColumns 50 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked51 (b c : Bool) : circuitColumns 51 b c = graphColumns 51 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked52 (b c : Bool) : circuitColumns 52 b c = graphColumns 52 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked53 (b c : Bool) : circuitColumns 53 b c = graphColumns 53 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked54 (b c : Bool) : circuitColumns 54 b c = graphColumns 54 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked55 (b c : Bool) : circuitColumns 55 b c = graphColumns 55 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked56 (b c : Bool) : circuitColumns 56 b c = graphColumns 56 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked57 (b c : Bool) : circuitColumns 57 b c = graphColumns 57 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked58 (b c : Bool) : circuitColumns 58 b c = graphColumns 58 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked59 (b c : Bool) : circuitColumns 59 b c = graphColumns 59 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked60 (b c : Bool) : circuitColumns 60 b c = graphColumns 60 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked61 (b c : Bool) : circuitColumns 61 b c = graphColumns 61 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked62 (b c : Bool) : circuitColumns 62 b c = graphColumns 62 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

private theorem checked63 (b c : Bool) : circuitColumns 63 b c = graphColumns 63 b c := by
  cases b <;> cases c
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000
  · through_word 0x0000000000000000

/-- Each of 256 kernel-checked comparisons covers all 64 padded column names. -/
private theorem all_columns (e : Fin 64) (b c : Bool) :
    circuitColumns e b c = graphColumns e b c := by
  match e with
  | ⟨0, _⟩ => exact checked0 b c
  | ⟨1, _⟩ => exact checked1 b c
  | ⟨2, _⟩ => exact checked2 b c
  | ⟨3, _⟩ => exact checked3 b c
  | ⟨4, _⟩ => exact checked4 b c
  | ⟨5, _⟩ => exact checked5 b c
  | ⟨6, _⟩ => exact checked6 b c
  | ⟨7, _⟩ => exact checked7 b c
  | ⟨8, _⟩ => exact checked8 b c
  | ⟨9, _⟩ => exact checked9 b c
  | ⟨10, _⟩ => exact checked10 b c
  | ⟨11, _⟩ => exact checked11 b c
  | ⟨12, _⟩ => exact checked12 b c
  | ⟨13, _⟩ => exact checked13 b c
  | ⟨14, _⟩ => exact checked14 b c
  | ⟨15, _⟩ => exact checked15 b c
  | ⟨16, _⟩ => exact checked16 b c
  | ⟨17, _⟩ => exact checked17 b c
  | ⟨18, _⟩ => exact checked18 b c
  | ⟨19, _⟩ => exact checked19 b c
  | ⟨20, _⟩ => exact checked20 b c
  | ⟨21, _⟩ => exact checked21 b c
  | ⟨22, _⟩ => exact checked22 b c
  | ⟨23, _⟩ => exact checked23 b c
  | ⟨24, _⟩ => exact checked24 b c
  | ⟨25, _⟩ => exact checked25 b c
  | ⟨26, _⟩ => exact checked26 b c
  | ⟨27, _⟩ => exact checked27 b c
  | ⟨28, _⟩ => exact checked28 b c
  | ⟨29, _⟩ => exact checked29 b c
  | ⟨30, _⟩ => exact checked30 b c
  | ⟨31, _⟩ => exact checked31 b c
  | ⟨32, _⟩ => exact checked32 b c
  | ⟨33, _⟩ => exact checked33 b c
  | ⟨34, _⟩ => exact checked34 b c
  | ⟨35, _⟩ => exact checked35 b c
  | ⟨36, _⟩ => exact checked36 b c
  | ⟨37, _⟩ => exact checked37 b c
  | ⟨38, _⟩ => exact checked38 b c
  | ⟨39, _⟩ => exact checked39 b c
  | ⟨40, _⟩ => exact checked40 b c
  | ⟨41, _⟩ => exact checked41 b c
  | ⟨42, _⟩ => exact checked42 b c
  | ⟨43, _⟩ => exact checked43 b c
  | ⟨44, _⟩ => exact checked44 b c
  | ⟨45, _⟩ => exact checked45 b c
  | ⟨46, _⟩ => exact checked46 b c
  | ⟨47, _⟩ => exact checked47 b c
  | ⟨48, _⟩ => exact checked48 b c
  | ⟨49, _⟩ => exact checked49 b c
  | ⟨50, _⟩ => exact checked50 b c
  | ⟨51, _⟩ => exact checked51 b c
  | ⟨52, _⟩ => exact checked52 b c
  | ⟨53, _⟩ => exact checked53 b c
  | ⟨54, _⟩ => exact checked54 b c
  | ⟨55, _⟩ => exact checked55 b c
  | ⟨56, _⟩ => exact checked56 b c
  | ⟨57, _⟩ => exact checked57 b c
  | ⟨58, _⟩ => exact checked58 b c
  | ⟨59, _⟩ => exact checked59 b c
  | ⟨60, _⟩ => exact checked60 b c
  | ⟨61, _⟩ => exact checked61 b c
  | ⟨62, _⟩ => exact checked62 b c
  | ⟨63, _⟩ => exact checked63 b c
  | ⟨k + 64, h⟩ => omega

private theorem packed_correct (e f : Fin 64) (b c : Bool) :
    signal Op2.eval (e.val.testBit 0) (e.val.testBit 1) (e.val.testBit 2) (e.val.testBit 3) (e.val.testBit 4) (e.val.testBit 5)
      (f.val.testBit 0) (f.val.testBit 1) (f.val.testBit 2) (f.val.testBit 3) (f.val.testBit 4) (f.val.testBit 5) b c 65 = entry e.val f.val b c := by
  have h := congrArg (fun w : BitVec 64 => w.getLsbD f.val) (all_columns e b c)
  simpa only [circuitColumns, read_signal, solid_bit, mask_bit, graph_column,
    (by decide : (0 : Fin 6).val = 0),
    (by decide : (1 : Fin 6).val = 1),
    (by decide : (2 : Fin 6).val = 2),
    (by decide : (3 : Fin 6).val = 3),
    (by decide : (4 : Fin 6).val = 4),
    (by decide : (5 : Fin 6).val = 5)] using h

private theorem word_bits : ∀ (a b c d e f : Bool),
    let v := word6 a b c d e f
    v < 64 ∧ v.testBit 0 = a ∧ v.testBit 1 = b ∧ v.testBit 2 = c ∧ v.testBit 3 = d ∧ v.testBit 4 = e ∧ v.testBit 5 = f := by decide

private theorem signal_entry (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 : Bool) :
    signal Op2.eval w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 65 =
      entry (word6 w0 w1 w2 w3 w4 w5) (word6 w6 w7 w8 w9 w10 w11) w12 w13 := by
  obtain ⟨he, h0, h1, h2, h3, h4, h5⟩ := word_bits w0 w1 w2 w3 w4 w5
  obtain ⟨hf, h6, h7, h8, h9, h10, h11⟩ := word_bits w6 w7 w8 w9 w10 w11
  have h := packed_correct ⟨_, he⟩ ⟨_, hf⟩ w12 w13
  simpa only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] using h

private theorem eval_at_output {n g : Nat} (c : Circuit n g) (x : Fin n → Bool)
    (w : Fin (n + g)) (h : c.out = .wire w false) : c.eval x = c.evalWire x w := by
  unfold Circuit.eval
  rw [h]
  exact Op2.applyNeg_false _

attribute [local irreducible] signal

theorem computes : circuit.Computes table := by
  intro x
  let out : Fin (14 + 52) := ⟨65, by decide⟩
  have h₀ : circuit.eval x = circuit.evalWire x out := eval_at_output circuit x out rfl
  have h₁ : circuit.evalWire x out = atWire x 65 := signal_agrees x out
  have h₂ : atWire x 65 = table x := by
    unfold atWire table
    exact signal_entry (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13)
  exact h₀.trans (h₁.trans h₂)

theorem size_le_52 : Circuit.SizeLe table 52 := ⟨52, Nat.le_refl _, circuit, computes⟩

private def base (i : Fin 14) : Row := fun j =>
  if i.val < 12 then j == 13 else if i.val = 13 then j == 12 else false

private def flip (i : Fin 14) (x : Row) : Row := fun j => if j = i then !(x j) else x j

private theorem flip_changes : ∀ i : Fin 14, table (base i) ≠ table (flip i (base i)) := by decide

theorem essential (i : Fin 14) : ∃ x y : Row,
    (∀ j, j ≠ i → x j = y j) ∧ table x ≠ table y := by
  exact ⟨base i, flip i (base i), fun j hj => by simp [flip, hj], flip_changes i⟩

theorem size_ge_13 : Circuit.SizeGe table 13 := by
  intro g c hc
  have h := Circuit.essential_inputs_le_gates_add_one c hc essential
  omega

end Monograph.MobiusLadder
