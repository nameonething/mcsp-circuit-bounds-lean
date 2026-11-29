import McspLean.DisjointnessBarrier

/-!
# Separated encoders on the set-intersection slice

When three corners of a rectangle have circuit budgets `a`, `b`, `c`, a
zero mixed difference gives the fourth corner a circuit of size at most
`a + b + c + 2`. The last theorem applies this to the fixed-count 3-SAT
gadget, allowing arbitrary functions of each party's input.
-/

namespace McspLean

namespace Circuit

/-- Wires of a block retain primary input indices. Only gate wires shift. -/
private def blockWire (q offset wire : Nat) : Nat :=
  if wire < q then wire else offset + wire

private theorem blockWire_lt {q offset wire count : Nat} (hw : wire < q + count) :
    blockWire q offset wire < q + (offset + count) := by
  unfold blockWire
  split <;> omega

private def wireValue {q total : Nat} (c : Circuit q total) (x : Fin q → Bool)
    (wire : Nat) : Bool :=
  if h : wire < q + total then c.evalWire x ⟨wire, h⟩ else false

private theorem wireValue_input {q total j : Nat} (c : Circuit q total) (x : Fin q → Bool)
    (h : j < q) : wireValue c x j = x ⟨j, h⟩ := by
  simp only [wireValue, show j < q + total by omega, ↓reduceDIte]
  exact c.evalWire_input x ⟨j, h⟩

private theorem wireValue_gate {q total : Nat} (c : Circuit q total) (x : Fin q → Bool)
    (j : Fin total) : wireValue c x (q + j.val) = (c.gates j).op.eval
      (wireValue c x (c.gates j).lhs.val) (wireValue c x (c.gates j).rhs.val) := by
  have hl := (c.gates j).lhs.isLt
  have hr := (c.gates j).rhs.isLt
  have hj := j.isLt
  simp only [wireValue, show q + j.val < q + total by omega,
    show (c.gates j).lhs.val < q + total by omega,
    show (c.gates j).rhs.val < q + total by omega, ↓reduceDIte]
  exact c.evalWire_gate x j

/-- A contiguous copy of a gate list gives each of its wires its original value. -/
private theorem wireValue_block {q count total offset : Nat}
    (c : Circuit q count) (d : Circuit q total) (hfit : offset + count ≤ total)
    (hg : ∀ k : Fin count, let j : Fin total := ⟨offset + k.val, by omega⟩
      (d.gates j).op = (c.gates k).op ∧
      (d.gates j).lhs.val = blockWire q offset (c.gates k).lhs.val ∧
      (d.gates j).rhs.val = blockWire q offset (c.gates k).rhs.val)
    (x : Fin q → Bool) (wire : Nat) (hw : wire < q + count) :
    wireValue d x (blockWire q offset wire) = wireValue c x wire := by
  induction wire using Nat.strongRecOn with
  | ind wire ih =>
    by_cases h : wire < q
    · simp only [blockWire, h, ↓reduceIte, wireValue_input _ _ h]
    · let k : Fin count := ⟨wire - q, by omega⟩
      let j : Fin total := ⟨offset + k.val, by omega⟩
      have he : wire = q + k.val := by dsimp [k]; omega
      have he' : blockWire q offset wire = q + j.val := by
        simp only [blockWire, h, ↓reduceIte]
        dsimp [j, k]; omega
      obtain ⟨hop, hl, hr⟩ := hg k
      rw [he', wireValue_gate d x j, he, wireValue_gate c x k, hop, hl, hr]
      have hleft := (c.gates k).lhs.isLt
      have hright := (c.gates k).rhs.isLt
      rw [ih _ (by omega : (c.gates k).lhs.val < wire) (by omega),
          ih _ (by omega : (c.gates k).rhs.val < wire) (by omega)]

private def selectedWire {q g : Nat} (hq : 0 < q) : OutRef q g → Fin (q + g)
  | .const _ => ⟨0, by omega⟩
  | .wire w _ => w

private def applyOutput {q g : Nat} : OutRef q g → Bool → Bool
  | .const b, _ => b
  | .wire _ neg, v => Op2.applyNeg neg v

private theorem read_selectedWire {q g : Nat} (hq : 0 < q) (c : Circuit q g)
    (x : Fin q → Bool) :
    applyOutput c.out (wireValue c x (selectedWire hq c.out).val) = c.eval x := by
  unfold eval
  cases ho : c.out with
  | const b => rfl
  | wire w neg => simp [applyOutput, selectedWire, wireValue, w.isLt]

private def fromFunction (f : Bool → Bool → Bool) : Op2 :=
  ⟨f false false, f false true, f true false, f true true⟩

private theorem eval_fromFunction (f : Bool → Bool → Bool) (a b : Bool) :
    (fromFunction f).eval a b = f a b := by cases a <;> cases b <;> rfl

private def combine {q g h : Nat} (hq : 0 < q) (op : Op2)
    (c : Circuit q g) (d : Circuit q h) : Circuit q (g + h + 1) where
  gates k :=
    if hfirst : k.val < g then c.gates ⟨k.val, hfirst⟩
    else if hsecond : k.val < g + h then
      let j : Fin h := ⟨k.val - g, by omega⟩
      let gt := d.gates j
      ⟨gt.op,
       ⟨blockWire q g gt.lhs.val, by have := blockWire_lt (offset := g) gt.lhs.isLt; dsimp [j] at *; omega⟩,
       ⟨blockWire q g gt.rhs.val, by have := blockWire_lt (offset := g) gt.rhs.isLt; dsimp [j] at *; omega⟩⟩
    else
      ⟨fromFunction (fun a b => op.eval (applyOutput c.out a) (applyOutput d.out b)),
       ⟨(selectedWire hq c.out).val, by have := (selectedWire hq c.out).isLt; omega⟩,
       ⟨blockWire q g (selectedWire hq d.out).val, by
          have := blockWire_lt (offset := g) (selectedWire hq d.out).isLt; omega⟩⟩
  out := .wire ⟨q + (g + h), by omega⟩ false

private theorem eval_combine {q g h : Nat} (hq : 0 < q) (op : Op2)
    (c : Circuit q g) (d : Circuit q h) (x : Fin q → Bool) :
    (combine hq op c d).eval x = op.eval (c.eval x) (d.eval x) := by
  let both := combine hq op c d
  have first := wireValue_block (offset := 0) c both (by omega) (by
    intro k
    dsimp only
    simp [both, combine, k.isLt, blockWire]
    have he : (⟨0 + k.val, by omega⟩ : Fin g) = k := Fin.ext (Nat.zero_add _)
    exact ⟨congrArg (fun i => (c.gates i).op) he,
      congrArg (fun i => (c.gates i).lhs.val) he, congrArg (fun i => (c.gates i).rhs.val) he⟩) x
  have second := wireValue_block (offset := g) d both (by omega) (by
    intro k
    dsimp only
    simp [both, combine, show ¬g + k.val < g by omega,
      show g + k.val < g + h by omega]
    have he : (⟨g + k.val - g, by omega⟩ : Fin h) = k := Fin.ext (Nat.add_sub_cancel_left g k.val)
    exact ⟨congrArg (fun i => (d.gates i).op) he,
      congrArg (fun i => blockWire q g (d.gates i).lhs.val) he,
      congrArg (fun i => blockWire q g (d.gates i).rhs.val) he⟩) x
  let last : Fin (g + h + 1) := ⟨g + h, by omega⟩
  have hlast : both.eval x = wireValue both x (q + last.val) := by
    simp [both, eval, combine, wireValue, last]
  change both.eval x = _
  rw [hlast, wireValue_gate both x last]
  have hf := first (selectedWire hq c.out).val (selectedWire hq c.out).isLt
  simp only [blockWire, Nat.zero_add, ite_self] at hf
  have hs := second (selectedWire hq d.out).val (selectedWire hq d.out).isLt
  simp only [both, combine, last, show ¬g + h < g by omega, Nat.lt_irrefl,
    ↓reduceDIte, eval_fromFunction] at *
  rw [hf, hs, read_selectedWire, read_selectedWire]

/-- Two circuits can run on the same inputs and feed any binary gate. -/
theorem sizeLe_binaryOp {q a b : Nat} (op : Op2) {f g : (Fin q → Bool) → Bool}
    (hf : SizeLe f a) (hg : SizeLe g b) :
    SizeLe (fun x => op.eval (f x) (g x)) (a + b + 1) := by
  by_cases hq : 0 < q
  · obtain ⟨i, hi, c, hc⟩ := hf
    obtain ⟨j, hj, d, hd⟩ := hg
    exact ⟨i + j + 1, by omega, combine hq op c d,
      fun x => (eval_combine hq op c d x).trans (by rw [hc x, hd x])⟩
  · have hz : q = 0 := by omega
    subst q
    let x0 : Fin 0 → Bool := Fin.elim0
    let c : Circuit 0 0 := ⟨fun k => Fin.elim0 k, .const (op.eval (f x0) (g x0))⟩
    refine ⟨0, by omega, c, fun x => ?_⟩
    have hx : x = x0 := funext fun i => Fin.elim0 i
    subst x
    rfl

theorem sizeLe_xor {q a b : Nat} {f g : (Fin q → Bool) → Bool}
    (hf : SizeLe f a) (hg : SizeLe g b) :
    SizeLe (fun x => f x ^^ g x) (a + b + 1) := by
  simpa only [Op2.eval_xorOp] using sizeLe_binaryOp Op2.xorOp hf hg

end Circuit

namespace RectangleGap

abbrev Table (q : Nat) := (Fin q → Bool) → Bool
abbrev Family (K q : Nat) := (Fin K → Bool) → (Fin K → Bool) → Table q

/-- The budgets of the three known corners can depend on the individual inputs. -/
theorem fourth_corner {q a b c : Nat} {w x y z : Table q}
    (hrect : ∀ u, normTable w u = ((normTable x u ^^ normTable y u) ^^ normTable z u))
    (hx : Circuit.SizeLe x a) (hy : Circuit.SizeLe y b) (hz : Circuit.SizeLe z c) :
    Circuit.SizeLe w (a + b + c + 2) := by
  apply (sizeLe_normTable_iff w).mp
  rw [funext hrect]
  have h := Circuit.sizeLe_xor (Circuit.sizeLe_xor ((sizeLe_normTable_iff x).mpr hx)
    ((sizeLe_normTable_iff y).mpr hy)) ((sizeLe_normTable_iff z).mpr hz)
  simpa only [show a + b + 1 + c + 1 = a + b + c + 2 by omega] using h

private theorem xor_rectangle : ∀ a b c d e f : Bool,
    (((a ^^ b) ^^ e) ^^ f) = (((c ^^ d) ^^ e) ^^ f) → a = ((b ^^ d) ^^ c) := by decide

/-- Agreement of two entire mixed-difference profiles gives a four-corner identity in every column. -/
theorem fourth_corner_of_equal_profiles {K q a b c : Nat} (R : Family K q)
    (A A' B : Fin K → Bool)
    (heq : mixedDiff (fun X Y => normTable (R X Y)) A =
      mixedDiff (fun X Y => normTable (R X Y)) A')
    (hx : Circuit.SizeLe (R A (allTrueVec K)) a)
    (hy : Circuit.SizeLe (R A' (allTrueVec K)) b) (hz : Circuit.SizeLe (R A' B) c) :
    Circuit.SizeLe (R A B) (a + b + c + 2) := by
  apply fourth_corner _ hx hy hz
  intro u
  exact xor_rectangle _ _ _ _ _ _ (congrFun (congrFun heq B) u)

private theorem disj_full {K : Nat} {A : Fin K → Bool} (ha : A ≠ allFalseVec K) :
    disjMat K A (allTrueVec K) = false := by
  cases hd : disjMat K A (allTrueVec K) with
  | false => rfl
  | true =>
    exfalso
    apply ha
    funext i
    have hi := List.all_eq_true.mp hd i (List.mem_finRange i)
    simpa [allFalseVec, allTrueVec] using hi

private theorem disj_singleton {K : Nat} (A : Fin K → Bool) (i : Fin K) :
    disjMat K A (fun j => decide (j = i)) = !(A i) := by
  cases ha : A i with
  | false =>
    apply List.all_eq_true.mpr
    intro j _
    by_cases he : j = i
    · simp [he, ha]
    · simp [he]
  | true =>
    cases hd : disjMat K A (fun j => decide (j = i)) with
    | false => rfl
    | true =>
      have hi := List.all_eq_true.mp hd i (List.mem_finRange i)
      simp [ha] at hi

/-- Within one profile class, the XOR of distinct all-ones-column tables must
    itself be too expensive to transport a YES circuit to a NO position. -/
theorem equal_row_of_cheap_difference {K q s d : Nat} (R : Family K q)
    (hyes : ∀ A B, disjMat K A B = false → Circuit.SizeLe (R A B) s)
    (hno : ∀ A B, disjMat K A B = true → ¬Circuit.SizeLe (R A B) (s + d + 1))
    {A A' : Fin K → Bool}
    (heq : mixedDiff (fun X Y => normTable (R X Y)) A =
      mixedDiff (fun X Y => normTable (R X Y)) A')
    (hdiff : Circuit.SizeLe (fun u =>
      normTable (R A (allTrueVec K)) u ^^ normTable (R A' (allTrueVec K)) u) d) : A = A' := by
  have separate (X Y : Fin K → Bool)
      (hh : mixedDiff (fun U V => normTable (R U V)) X =
        mixedDiff (fun U V => normTable (R U V)) Y)
      (hd : Circuit.SizeLe (fun u =>
        normTable (R X (allTrueVec K)) u ^^ normTable (R Y (allTrueVec K)) u) d)
      (i : Fin K) (hi : X i = false) (hi' : Y i = true) : False := by
    let B := fun j : Fin K => decide (j = i)
    have hxb : disjMat K X B = true := by rw [disj_singleton X i, hi]; rfl
    have hyb : disjMat K Y B = false := by rw [disj_singleton Y i, hi']; rfl
    apply hno X B hxb ∘ (sizeLe_normTable_iff _).mp
    have hcorner : normTable (R X B) = fun u =>
        ((normTable (R X (allTrueVec K)) u ^^ normTable (R Y (allTrueVec K)) u) ^^ normTable (R Y B) u) :=
      funext fun u => xor_rectangle _ _ _ _ _ _ (congrFun (congrFun hh B) u)
    rw [hcorner]
    simpa only [Nat.add_comm d s] using Circuit.sizeLe_xor hd ((sizeLe_normTable_iff _).mpr (hyes _ _ hyb))
  funext i
  cases hi : A i <;> cases hi' : A' i
  · rfl
  · exact (separate A A' heq hdiff i hi hi').elim
  · exact (separate A' A heq.symm (by simpa only [Bool.xor_comm] using hdiff) i hi' hi).elim
  · rfl

/-- A gap above three YES circuits forces all nonzero mixed-difference profiles to be distinct. -/
theorem profiles_injective {K q s : Nat} (R : Family K q)
    (hyes : ∀ A B, disjMat K A B = false → Circuit.SizeLe (R A B) s)
    (hno : ∀ A B, disjMat K A B = true → ¬Circuit.SizeLe (R A B) (3 * s + 2))
    {A A' : Fin K → Bool} (ha : A ≠ allFalseVec K) (ha' : A' ≠ allFalseVec K)
    (heq : mixedDiff (fun X Y => normTable (R X Y)) A =
      mixedDiff (fun X Y => normTable (R X Y)) A') : A = A' := by
  refine equal_row_of_cheap_difference (d := s + s + 1) R hyes ?_ heq ?_
  · simpa only [show s + (s + s + 1) + 1 = 3 * s + 2 by omega] using hno
  · exact Circuit.sizeLe_xor ((sizeLe_normTable_iff _).mpr (hyes _ _ (disj_full ha)))
      ((sizeLe_normTable_iff _).mpr (hyes _ _ (disj_full ha')))

/-- The lower bound on the number of mixed profiles has no circuit-count factor. -/
theorem profiles_count {K q s : Nat} (R : Family K q)
    (hyes : ∀ A B, disjMat K A B = false → Circuit.SizeLe (R A B) s)
    (hno : ∀ A B, disjMat K A B = true → ¬Circuit.SizeLe (R A B) (3 * s + 2))
    (profiles : List ((Fin K → Bool) → Table q))
    (hcover : ∀ A, mixedDiff (fun X Y => normTable (R X Y)) A ∈ profiles) :
    2 ^ K - 1 ≤ profiles.length := by
  classical
  let profile := mixedDiff (fun X Y => normTable (R X Y))
  let nonzero := nonzeroRowList K
  have hmem (A : Fin K → Bool) (h : A ∈ nonzero) : A ≠ allFalseVec K :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have hinj : ∀ a ∈ nonzero, ∀ b ∈ nonzero, profile a = profile b → a = b := by
    intro a ha b hb hh
    exact profiles_injective R hyes hno (hmem a ha) (hmem b hb) hh
  have hnd : nonzero.Nodup := nodup_nonzeroRowList K
  have mapped : (nonzero.map profile).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun ha hb hab he =>
      hab (hinj _ ha _ hb he)) hnd)
  have hh := nodup_length_le_of_cover' id (nonzero.map profile) profiles mapped (by
    intro p hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨profile a, hcover a, rfl⟩)
  simpa only [List.length_map, nonzero, length_nonzeroRowList] using hh

/-- A factorization of the profiles through `r` Boolean features needs at least `K` features. -/
theorem profiles_feature_bound {K q s r : Nat} (hK : 2 ≤ K) (R : Family K q)
    (hyes : ∀ A B, disjMat K A B = false → Circuit.SizeLe (R A B) s)
    (hno : ∀ A B, disjMat K A B = true → ¬Circuit.SizeLe (R A B) (3 * s + 2))
    (feature : (Fin K → Bool) → (Fin r → Bool)) (decode : (Fin r → Bool) → (Fin K → Bool) → Table q)
    (hfac : ∀ A, mixedDiff (fun X Y => normTable (R X Y)) A = decode (feature A)) :
    K ≤ r := by
  have hh := profiles_count R hyes hno ((allAssignments r).map decode) (by
    intro a
    exact List.mem_map.mpr ⟨feature a, mem_allAssignments r _, (hfac a).symm⟩)
  rw [List.length_map, allAssignments_length] at hh
  apply Classical.byContradiction
  intro h
  have hle : r ≤ K - 1 := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
  have hk : K - 1 + 1 = K := by omega
  have hdouble : 2 ^ K = 2 ^ (K - 1) * 2 := by
    conv => lhs; rw [← hk, Nat.pow_succ]
  have htwo := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ K - 1)
  omega

/-- An XOR-separated writer has the same profile (the zero function) on every row. -/
theorem separated_pair_sizeLe {K q a b c : Nat} (R : Family K q)
    (U V : (Fin K → Bool) → Table q) (offset : Table q)
    (hsep : ∀ X Y u, normTable (R X Y) u = (U X u ^^ V Y u ^^ offset u))
    (A A' B : Fin K → Bool) (hx : Circuit.SizeLe (R A (allTrueVec K)) a)
    (hy : Circuit.SizeLe (R A' (allTrueVec K)) b) (hz : Circuit.SizeLe (R A' B) c) :
    Circuit.SizeLe (R A B) (a + b + c + 2) := by
  apply fourth_corner_of_equal_profiles R A A' B _ hx hy hz
  have zero (X : Fin K → Bool) : mixedDiff (fun I J => normTable (R I J)) X = fun _ _ => false := by
    funext Y u
    simp only [mixedDiff, hsep]
    cases U X u <;> cases U (allFalseVec K) u <;> cases V Y u <;>
      cases V (allTrueVec K) u <;> cases offset u <;> rfl
  exact (zero A).trans (zero A').symm

/-- Pull the feature lower bound back to the fixed-count 3-SAT slice. -/
theorem fixed_count_3sat_feature_bound {t q s r : Nat} (ht : 3 ≤ t)
    (R : (Fin (clauseCount (disjVars t)) → Bool) → Table q)
    (hyes : ∀ z, ((List.finRange (clauseCount (disjVars t))).filter z).length = disjClauses t →
      satMask (disjVars t) z = true → Circuit.SizeLe (R z) s)
    (hno : ∀ z, ((List.finRange (clauseCount (disjVars t))).filter z).length = disjClauses t →
      satMask (disjVars t) z = false → ¬Circuit.SizeLe (R z) (3 * s + 2))
    (feature : (Fin (t ^ 3) → Bool) → (Fin r → Bool))
    (decode : (Fin r → Bool) → (Fin (t ^ 3) → Bool) → Table q)
    (hfac : ∀ A, mixedDiff (fun X Y => normTable (R (disjClauseMask t ht X Y))) A =
      decode (feature A)) : t ^ 3 ≤ r := by
  have hcube : 2 ≤ t ^ 3 := Nat.le_trans (by decide : 2 ≤ 3 ^ 3) (Nat.pow_le_pow_left ht 3)
  apply profiles_feature_bound (s := s) hcube (fun X Y => R (disjClauseMask t ht X Y)) _ _ feature decode hfac
  · intro A B hab
    apply hyes _ (disjClauseMask_weight_eq t ht A B)
    rw [satMask_disjClauseMask, hab]; rfl
  · intro A B hab
    apply hno _ (disjClauseMask_weight_eq t ht A B)
    rw [satMask_disjClauseMask, hab]; rfl

end RectangleGap

end McspLean
