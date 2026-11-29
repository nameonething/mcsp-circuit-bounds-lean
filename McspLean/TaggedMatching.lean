import McspLean.TaggedRectangles
import McspLean.FiniteR0Impossibility

/-!
# Exact rectangle and ordinary circuit costs for the same matching table

Each edge has an r-bit name. The flattened input has two tags followed by
interleaved pairs of address bits. There are no unused address values.
-/

namespace McspLean.Circuit

/-- Trace requested wires backwards across the first k gates. Replacing a gate
output by its two operands increases the number of requested wires by at most one. -/
private theorem traceInputs {n g : Nat} (c : Circuit n g) (k : Nat) (hk : k ≤ g)
    (ws : List (Fin (n + g))) (bound : ∀ w ∈ ws, w.val < n + k) :
    ∃ ins : List (Fin n), ins.length ≤ ws.length + k ∧
      ∀ (x y : Fin n → Bool), (∀ i ∈ ins, x i = y i) →
        ∀ w ∈ ws, c.evalWire x w = c.evalWire y w := by
  induction k generalizing ws with
  | zero =>
    let input (w : Fin (n + g)) : Option (Fin n) :=
      if h : w.val < n then some ⟨w.val, h⟩ else none
    refine ⟨ws.filterMap input, List.length_filterMap_le _ _, ?_⟩
    intro x y agree w hw
    have h : w.val < n := bound w hw
    let i : Fin n := ⟨w.val, h⟩
    have hi : i ∈ ws.filterMap input :=
      List.mem_filterMap.mpr ⟨w, hw, by simp [input, i, h]⟩
    exact (c.evalWire_input x i).trans ((agree i hi).trans (c.evalWire_input y i).symm)
  | succ k ih =>
    let gate : Fin g := ⟨k, by omega⟩
    let out : Fin (n + g) := ⟨n + k, by omega⟩
    have smaller {w : Fin (n + g)} (hw : w ∈ ws) (hne : w ≠ out) : w.val < n + k := by
      have := bound w hw
      have : w.val ≠ n + k := fun h => hne (Fin.ext h)
      omega
    by_cases used : out ∈ ws
    · let rest := ws.filter (fun w => w != out)
      let a := castWire gate.isLt (c.gates gate).lhs
      let b := castWire gate.isLt (c.gates gate).rhs
      have short : rest.length < ws.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨out, used, by simp⟩
      have hb : ∀ w ∈ a :: b :: rest, w.val < n + k := by
        intro w hw
        rcases List.mem_cons.mp hw with eq | hw
        · exact eq ▸ (c.gates gate).lhs.isLt
        rcases List.mem_cons.mp hw with eq | hw
        · exact eq ▸ (c.gates gate).rhs.isLt
        obtain ⟨hm, hn⟩ := List.mem_filter.mp hw
        exact smaller hm (by simpa using hn)
      obtain ⟨ins, hlen, heval⟩ := ih (by omega) (a :: b :: rest) hb
      refine ⟨ins, by simp only [List.length_cons] at hlen; omega, ?_⟩
      intro x y agree w hw
      by_cases eq : w = out
      · subst w
        change c.evalWire x ⟨n + gate.val, _⟩ = c.evalWire y ⟨n + gate.val, _⟩
        rw [evalWire_gate, evalWire_gate, heval x y agree a (by simp),
          heval x y agree b (by simp)]
      · exact heval x y agree w (by
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_filter.mpr ⟨hw, by simpa using eq⟩)))
    · obtain ⟨ins, hlen, heval⟩ := ih (by omega) ws (fun w hw =>
        smaller hw (fun eq => used (eq ▸ hw)))
      exact ⟨ins, by omega, heval⟩

/-- A single-output circuit with g binary gates can depend on at most g+1 inputs,
including circuits with unused gates, fan-out, constants and a signed output. -/
theorem essential_inputs_le_gates_add_one {n g : Nat} (c : Circuit n g)
    {f : (Fin n → Bool) → Bool} (hc : c.Computes f)
    (essential : ∀ i : Fin n, ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y) :
    n ≤ g + 1 := by
  have support : ∃ ins : List (Fin n), ins.length ≤ g + 1 ∧
      ∀ x y, (∀ i ∈ ins, x i = y i) → c.eval x = c.eval y := by
    cases ho : c.out with
    | const b => exact ⟨[], by simp, fun _ _ _ => by simp [eval, ho]⟩
    | wire w neg =>
      obtain ⟨ins, hlen, hev⟩ := traceInputs c g (Nat.le_refl _) [w]
        (by intro u _; exact u.isLt)
      exact ⟨ins, by simpa [Nat.add_comm] using hlen, fun x y h => by
        simp only [eval, ho]; rw [hev x y h w (by simp)]⟩
  obtain ⟨ins, hlen, heval⟩ := support
  have subset : List.finRange n ⊆ ins := by
    intro i _
    apply Classical.byContradiction
    intro miss
    obtain ⟨x, y, hxy, diff⟩ := essential i
    exact diff ((hc x).symm.trans ((heval x y (fun j hj =>
      hxy j (fun eq => miss (eq ▸ hj)))).trans (hc y)))
  have := (List.nodup_finRange n).length_le_of_subset subset
  simp only [List.length_finRange] at this
  omega

end McspLean.Circuit

namespace McspLean.TaggedRectangles

/-- Endpoints of different edges are disjoint. -/
def matching (E : Type) : Graph E (E × Bool) where
  left e := (e, false)
  right e := (e, true)
  loopless e := by simp

private theorem matching_end {E : Type} (e : E) (v : E × Bool) :
    (matching E).HasEnd e v ↔ v.1 = e := by
  rcases v with ⟨f, b⟩
  cases b <;> simp [Graph.HasEnd, matching]

private theorem matching_free (E : Type) : (matching E).TriangleFree := by
  rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ⟨hxy, e, hae, hbe⟩ ⟨hyz, f, hbf, hcf⟩ ⟨hzx, _⟩
  have hab : a = b := ((matching_end _ _).mp hae).trans ((matching_end _ _).mp hbe).symm
  have hbc : b = c := ((matching_end _ _).mp hbf).trans ((matching_end _ _).mp hcf).symm
  subst b
  subst c
  cases x <;> cases y <;> cases z <;> simp_all

theorem matching_entry {E : Type} (b c : Bool) (e f : E) :
    (matching E).Entry (b, e) (c, f) ↔ e = f ∧ (b = false ∨ c = true) := by
  have hm : (matching E).Meets e f → e = f := by
    rintro ⟨v, he, hf⟩
    exact ((matching_end e v).mp he).symm.trans ((matching_end f v).mp hf)
  cases b <;> cases c <;> simp_all [Graph.Entry] <;> exact fun ne meet => ne (hm meet)

/-- A matching on the full r-bit address space has rectangle minimum twice its edge count. -/
theorem matching_rectangles_exact (r budget : Nat) :
    (∃ rs, (matching (Fin r → Bool)).RectangleCover rs ∧ rs.length ≤ budget) ↔
      2 ^ (r + 1) ≤ budget := by
  let E := Fin r → Bool
  let edges := allAssignments r
  rw [(matching E).rectangleCover_iff (matching_free E) edges
    (nodup_allAssignments r) (mem_allAssignments r)]
  have hlen : edges.length = 2 ^ r := allAssignments_length r
  rw [Nat.pow_succ]
  constructor
  · rintro ⟨vs, hvs, hb⟩
    have sub : edges ⊆ vs.map Prod.fst := by
      intro e _
      obtain ⟨v, hv, he⟩ := hvs e
      exact List.mem_map.mpr ⟨v, hv, (matching_end e v).mp he⟩
    have h := (nodup_allAssignments r).length_le_of_subset sub
    change edges.length ≤ (vs.map Prod.fst).length at h
    simp only [List.length_map] at h
    omega
  · intro hb
    refine ⟨edges.map (fun e => (e, false)), ?_, by simp [hlen]; omega⟩
    intro e
    exact ⟨(e, false), List.mem_map.mpr ⟨e, mem_allAssignments r e, rfl⟩, Or.inl rfl⟩

private abbrev Input (r : Nat) := Fin (2 * r + 2)
private def rowTag (r : Nat) : Input r := ⟨0, by omega⟩
private def colTag (r : Nat) : Input r := ⟨1, by omega⟩
private def rowBit {r : Nat} (j : Fin r) : Input r := ⟨2 * j.val + 2, by omega⟩
private def colBit {r : Nat} (j : Fin r) : Input r := ⟨2 * j.val + 3, by omega⟩

/-- Tags occupy coordinates 0 and 1. Each later consecutive pair holds one
row-address and one column-address bit. -/
def matchingFunction (r : Nat) (x : Fin (2 * r + 2) → Bool) : Bool :=
  (!x (rowTag r) || x (colTag r)) && decide (∀ j : Fin r, x (rowBit j) = x (colBit j))

private theorem matching_accepts {r : Nat} (x : Input r → Bool) :
    matchingFunction r x = true ↔ (x (rowTag r) = false ∨ x (colTag r) = true) ∧
      ∀ j : Fin r, x (rowBit j) = x (colBit j) := by simp [matchingFunction]

/-- The Boolean function used for circuit size encodes the very same rectangle table. -/
theorem matchingFunction_entry (r : Nat) (x : Fin (2 * r + 2) → Bool) :
    matchingFunction r x = true ↔ (matching (Fin r → Bool)).Entry
      (x (rowTag r), fun j => x (rowBit j)) (x (colTag r), fun j => x (colBit j)) := by
  rw [matching_entry, matching_accepts]
  exact ⟨fun ⟨h, eq⟩ => ⟨funext eq, h⟩, fun ⟨eq, h⟩ => ⟨h, congrFun eq⟩⟩

/-- Pack arbitrary tags and full-width edge names into the circuit's interleaved inputs. -/
def packMatching {r : Nat} (b c : Bool) (e f : Fin r → Bool) (i : Fin (2*r+2)) : Bool :=
  if h : i.val < 2 then if i.val = 0 then b else c
  else
    let j : Fin r := ⟨(i.val-2)/2, by have := i.isLt; omega⟩
    if i.val % 2 = 0 then e j else f j

/-- Every tagged row and column pair is represented by the ordinary Boolean function. -/
theorem matchingFunction_packed {r : Nat} (b c : Bool) (e f : Fin r → Bool) :
    matchingFunction r (packMatching b c e f) = true ↔ (matching (Fin r → Bool)).Entry (b,e) (c,f) := by
  rw [matchingFunction_entry]
  have row (j : Fin r) : packMatching b c e f (rowBit j) = e j := by
    simp only [packMatching, rowBit, show ¬ 2*j.val+2 < 2 by omega, ↓reduceDIte,
      show (2*j.val+2) % 2 = 0 by omega, ↓reduceIte]
    congr 1
    apply Fin.ext
    dsimp
    omega
  have col (j : Fin r) : packMatching b c e f (colBit j) = f j := by
    simp only [packMatching, colBit, show ¬ 2*j.val+3 < 2 by omega, ↓reduceDIte,
      show (2*j.val+3) % 2 ≠ 0 by omega, ↓reduceIte]
    congr 1
    apply Fin.ext
    dsimp
    omega
  rw [funext row, funext col]
  rfl

private theorem matching_essential (r : Nat) (i : Input r) :
    ∃ x y : Input r → Bool, (∀ j, j ≠ i → x j = y j) ∧
      matchingFunction r x ≠ matchingFunction r y := by
  by_cases tag : i = rowTag r
  · subst i
    let y (j : Input r) := decide (j = rowTag r)
    refine ⟨fun _ => false, y, fun j h => by simp [y, h], ?_⟩
    have hx : matchingFunction r (fun _ => false) = true := (matching_accepts _).mpr (by simp)
    have htag : colTag r ≠ rowTag r := by intro h; have := congrArg Fin.val h; simp [rowTag, colTag] at this
    intro eq
    have ht := ((matching_accepts y).mp (eq ▸ hx)).1
    simp [y, htag] at ht
  · let y (j : Input r) := decide (j ≠ i)
    refine ⟨fun _ => true, y, fun j h => by simp [y, h], ?_⟩
    have hx : matchingFunction r (fun _ => true) = true := (matching_accepts _).mpr (by simp)
    intro eq
    obtain ⟨ht, bits⟩ := (matching_accepts y).mp (eq ▸ hx)
    by_cases hc : i = colTag r
    · subst i
      simp [y, Ne.symm tag] at ht
    · have h0 : i.val ≠ 0 := fun h => tag (Fin.ext h)
      have h1 : i.val ≠ 1 := fun h => hc (Fin.ext h)
      let j : Fin r := ⟨(i.val - 2) / 2, by have := i.isLt; omega⟩
      have different : rowBit j ≠ colBit j := by
        intro h
        have := congrArg Fin.val h
        simp [rowBit, colBit] at this
      have whereBit : rowBit j = i ∨ colBit j = i := by
        by_cases h : 2 * j.val + 2 = i.val
        · exact Or.inl (Fin.ext h)
        · apply Or.inr
          apply Fin.ext
          dsimp [colBit, j] at *
          omega
      rcases whereBit with h | h
      · have ne : colBit j ≠ i := h ▸ Ne.symm different
        simpa [y, h, ne] using bits j
      · have ne : rowBit j ≠ i := h ▸ different
        simpa [y, h, ne] using bits j

private def guardOp : Op2 := ⟨true, true, false, true⟩
private def equalOp : Op2 := ⟨true, false, false, true⟩

private theorem guard_true (a b : Bool) : guardOp.eval a b = true ↔ a = false ∨ b = true := by
  cases a <;> cases b <;> decide

private theorem equal_true (a b : Bool) : equalOp.eval a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Gate zero checks the tags. Each following address pair gets an XNOR gate
and an AND gate combining its answer with the preceding prefix. -/
private def matchingCircuit (r : Nat) : Circuit (2 * r + 2) (2 * r + 1) where
  gates k :=
    if hz : k.val = 0 then ⟨guardOp, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
    else if k.val % 2 = 1 then
      ⟨equalOp, ⟨k.val + 1, by omega⟩, ⟨k.val + 2, by omega⟩⟩
    else ⟨Op2.andOp, ⟨(2*r+2) + (k.val-2), by omega⟩, ⟨(2*r+2) + (k.val-1), by omega⟩⟩
  out := .wire ⟨(2*r+2) + 2*r, by omega⟩ false

private abbrev prefixWire (r i : Nat) (hi : i ≤ r) : Fin ((2*r+2) + (2*r+1)) :=
  ⟨(2*r+2) + 2*i, by omega⟩

private abbrev eqWire {r : Nat} (j : Fin r) : Fin ((2*r+2) + (2*r+1)) :=
  ⟨(2*r+2) + (2*j.val+1), by omega⟩

private theorem eval_guard {r : Nat} (x : Input r → Bool) :
    (matchingCircuit r).evalWire x (prefixWire r 0 (by omega)) =
      guardOp.eval (x (rowTag r)) (x (colTag r)) := by
  have h := Circuit.evalWire_gate (matchingCircuit r) x ⟨0, by omega⟩
  change _ = guardOp.eval ((matchingCircuit r).evalWire x _) ((matchingCircuit r).evalWire x _) at h
  apply h.trans
  exact congr (congrArg guardOp.eval (Circuit.evalWire_input (matchingCircuit r) x (rowTag r)))
    (Circuit.evalWire_input (matchingCircuit r) x (colTag r))

private theorem eval_pair {r : Nat} (x : Input r → Bool) (j : Fin r) :
    (matchingCircuit r).evalWire x (eqWire j) = equalOp.eval (x (rowBit j)) (x (colBit j)) := by
  let k : Fin (2*r+1) := ⟨2*j.val+1, by omega⟩
  have hg : (matchingCircuit r).gates k =
      ⟨equalOp, ⟨2*j.val+2, by dsimp [k]; omega⟩, ⟨2*j.val+3, by dsimp [k]; omega⟩⟩ := by
    simp [matchingCircuit, k, show (2*j.val+1) % 2 = 1 by omega]
  have h := Circuit.evalWire_gate (matchingCircuit r) x k
  rw [hg] at h
  apply h.trans
  exact congr (congrArg equalOp.eval (Circuit.evalWire_input (matchingCircuit r) x (rowBit j)))
    (Circuit.evalWire_input (matchingCircuit r) x (colBit j))

private theorem eval_step {r : Nat} (x : Input r → Bool) (j : Fin r) :
    (matchingCircuit r).evalWire x (prefixWire r (j.val+1) (by omega)) =
      ((matchingCircuit r).evalWire x (prefixWire r j.val (by omega)) &&
       (matchingCircuit r).evalWire x (eqWire j)) := by
  let k : Fin (2*r+1) := ⟨2*(j.val+1), by omega⟩
  have hg : (matchingCircuit r).gates k =
      ⟨Op2.andOp, ⟨(2*r+2)+2*j.val, by dsimp [k]; omega⟩,
        ⟨(2*r+2)+(2*j.val+1), by dsimp [k]; omega⟩⟩ := by
    simp [matchingCircuit, k, Nat.mul_succ]
  have h := Circuit.evalWire_gate (matchingCircuit r) x k
  rw [hg] at h
  exact h.trans (Op2.eval_andOp _ _)

private theorem eval_prefix {r : Nat} (x : Input r → Bool) (i : Nat) (hi : i ≤ r) :
    (matchingCircuit r).evalWire x (prefixWire r i hi) = true ↔
      (x (rowTag r) = false ∨ x (colTag r) = true) ∧
        ∀ j : Fin r, j.val < i → x (rowBit j) = x (colBit j) := by
  induction i with
  | zero => rw [eval_guard, guard_true]; simp
  | succ i ih =>
    let j : Fin r := ⟨i, by omega⟩
    rw [eval_step x j, Bool.and_eq_true, ih (by omega), eval_pair, equal_true]
    constructor
    · rintro ⟨⟨tag, prev⟩, last⟩
      refine ⟨tag, fun q hq => ?_⟩
      by_cases h : q.val < i
      · exact prev q h
      · have hj : q = j := Fin.ext (by dsimp [j]; omega)
        exact hj ▸ last
    · rintro ⟨tag, bits⟩
      exact ⟨⟨tag, fun q hq => bits q (by omega)⟩, bits j (by dsimp [j]; omega)⟩

/-- Exact ordinary full-binary gate count, for every r including zero. -/
theorem matching_circuit_exact (r : Nat) :
    Circuit.SizeLe (matchingFunction r) (2*r+1) ∧ Circuit.SizeGe (matchingFunction r) (2*r+1) := by
  constructor
  · refine ⟨_, Nat.le_refl _, matchingCircuit r, fun x => Bool.eq_iff_iff.mpr ?_⟩
    change (matchingCircuit r).evalWire x (prefixWire r r (Nat.le_refl _)) = true ↔ _
    rw [eval_prefix, matching_accepts]
    exact and_congr_right fun _ => ⟨fun h j => h j j.isLt, fun h j _ => h j⟩
  · intro g c hc
    have := c.essential_inputs_le_gates_add_one hc (matching_essential r)
    omega

/-- At 32 edges, 64 rectangles and 11 ordinary gates are both exact. -/
theorem matching_32 :
    (∀ budget, (∃ rs, (matching (Fin 5 → Bool)).RectangleCover rs ∧ rs.length ≤ budget) ↔
      64 ≤ budget) ∧
    Circuit.SizeLe (matchingFunction 5) 11 ∧ Circuit.SizeGe (matchingFunction 5) 11 :=
  ⟨matching_rectangles_exact 5, matching_circuit_exact 5⟩

end McspLean.TaggedRectangles
