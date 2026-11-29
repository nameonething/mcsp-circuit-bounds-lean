import McspLean.WeightedQuadElim

/-! The two positive thresholds for truth word 0xe25ccf42. The twenty clauses
    list seven rows of one color and the eighth row of an affine three-flat.
    Correctness of each clause is checked directly on the monomials of the
    repository's ordinary quadratic representation. -/

namespace McspLean.FiveBitPositive

abbrev Addr := Fin 32
abbrev Row := Fin 5 → Bool

def row (a : Addr) : Row := fun i => a.val.testBit i.val

def index5 (x : Row) : Nat :=
  (List.finRange 5).foldl (fun a i => a + (if x i then 2 ^ i.val else 0)) 0

/-- Definitionally the same word and address convention as FiveBitWitness.table5. -/
def table5 (x : Row) : Bool := Nat.testBit 0xe25ccf42 (index5 x)

private def addr (x : Row) : Addr := ⟨index5 x % 32, Nat.mod_lt _ (by decide)⟩

private theorem addr_row : ∀ a : Addr, addr (row a) = a := by decide

structure Clause where
  dest : Addr
  premises : List Addr
  deriving Inhabited

private def clauses : Bool → List Clause
  | false =>
    [⟨6,[7,12,13,16,17,26,27]⟩, ⟨9,[0,4,13,17,21,24,28]⟩, ⟨11,[0,7,12,16,23,27,28]⟩,
     ⟨15,[0,2,13,21,23,24,26]⟩, ⟨18,[0,2,5,7,16,21,23]⟩, ⟨20,[2,3,12,13,21,26,27]⟩,
     ⟨22,[2,3,4,5,16,17,23]⟩, ⟨25,[4,5,12,13,16,17,24]⟩, ⟨29,[2,3,4,5,26,27,28]⟩,
     ⟨31,[0,3,4,7,24,27,28]⟩]
  | true =>
    [⟨3,[1,8,10,20,22,29,31]⟩, ⟨5,[1,10,14,18,22,25,29]⟩, ⟨7,[6,10,11,18,19,30,31]⟩,
     ⟨12,[1,6,11,19,20,25,30]⟩, ⟨17,[1,6,9,14,22,25,30]⟩, ⟨21,[8,9,14,15,18,19,20]⟩,
     ⟨23,[10,11,14,15,18,19,22]⟩, ⟨24,[8,9,14,15,25,30,31]⟩, ⟨26,[1,6,8,15,19,20,29]⟩,
     ⟨28,[8,9,10,11,29,30,31]⟩]

private def respects (c : Clause) (f : Row → Bool) : Prop :=
  listXor c.premises (fun a => f (row a)) = f (row c.dest)

private theorem respects_false (c : Clause) : respects c (fun _ => false) :=
  listXor_false c.premises

private theorem respects_xor {c : Clause} {f g : Row → Bool}
    (hf : respects c f) (hg : respects c g) : respects c (fun x => f x ^^ g x) := by
  unfold respects at *
  rw [listXor_xor, hf, hg]

private theorem respects_sum {c : Clause} {α : Type} (ids : List α) (f : α → Row → Bool)
    (hf : ∀ i, respects c (f i)) : respects c (fun x => listXor ids (fun i => f i x)) := by
  induction ids with
  | nil => exact respects_false c
  | cons i ids ih =>
    simp only [listXor_cons]
    exact respects_xor (hf i) ih

private def monomialsOK (c : Clause) : Bool :=
  (listXor c.premises (fun _ => true)) &&
  (List.finRange 5).all (fun i =>
    (listXor c.premises (fun a => row a i) == row c.dest i) &&
    (List.finRange 5).all (fun j =>
      listXor c.premises (fun a => row a i && row a j) == (row c.dest i && row c.dest j)))

private def colorsOK (b : Bool) (c : Clause) : Bool :=
  (table5 (row c.dest) == !b) && c.premises.all (fun a => table5 (row a) == b)

set_option maxRecDepth 16000
set_option maxHeartbeats 15000000

private theorem clauses_verified :
    ∀ b, (clauses b).all (fun c => monomialsOK c && colorsOK b c) = true := by decide

private theorem quadratic_respects (c : Clause) (hc : monomialsOK c = true) (p : QuadPoly 5) :
    respects c (fun x => p.eval x) := by
  obtain ⟨hconst, hrest⟩ := Bool.and_eq_true_iff.mp hc
  have hvar (i : Fin 5) : respects c (fun x => x i) := by
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hrest i (List.mem_finRange i))).1
  have hpair (i j : Fin 5) : respects c (fun x => x i && x j) := by
    have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrest i (List.mem_finRange i))).2
    exact beq_iff_eq.mp (List.all_eq_true.mp hall j (List.mem_finRange j))
  apply respects_xor
  · apply respects_xor
    · cases h : p.constBit
      · exact respects_false c
      · exact hconst
    · apply respects_sum (List.finRange 5) (fun i x => if p.lin i then x i else false)
      intro i
      cases h : p.lin i
      · exact respects_false c
      · exact hvar i
  · apply respects_sum (List.finRange 5)
      (fun i x => listXor (List.finRange 5) (fun j => if p.quad i j then (x i && x j) else false))
    intro i
    apply respects_sum
    intro j
    cases h : p.quad i j
    · exact respects_false c
    · exact hpair i j

private theorem xor_false_of_all {α : Type} (xs : List α) (f : α → Bool)
    (hf : ∀ a ∈ xs, f a = false) : listXor xs f = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [listXor_cons, hf a (by simp), ih (fun b hb => hf b (by simp [hb]))]
    rfl

private theorem forced_point (ps : List (QuadPoly 5)) (c : Clause) (hc : monomialsOK c = true)
    (on : ∀ a ∈ c.premises, inVariety ps (row a) = true) : inVariety ps (row c.dest) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hz : ∀ a ∈ c.premises, p.eval (row a) = false := by
    intro a ha
    simpa using List.all_eq_true.mp (on a ha) p hp
  have hm := quadratic_respects c hc p
  unfold respects at hm
  rw [xor_false_of_all _ _ hz] at hm
  simpa using hm.symm

private def available (b : Bool) (u v : Addr) : List Clause :=
  (clauses b).filter (fun c => !(c.premises.contains u) && !(c.premises.contains v))

private theorem cover_counts : ∀ (b : Bool) (u v : Addr), 2 ≤ (available b u v).length := by decide

private theorem destinations_unique : ∀ b, ((clauses b).map Clause.dest).Nodup := by decide

private def colorRows (b : Bool) : List Row := (allAssignments 5).filter (fun x => table5 x == b)

private theorem color_size : ∀ b, (colorRows b).length = 16 := by decide

private def found (ps : List (QuadPoly 5)) (b : Bool) : List Row :=
  (varPoints ps).filter (fun x => table5 x == b)

private theorem found_filter (ps : List (QuadPoly 5)) (b : Bool) :
    (colorRows b).filter (inVariety ps) = found ps b := by
  simp only [colorRows, found, varPoints, List.filter_filter]
  congr 1
  funext x
  exact Bool.and_comm _ _

private theorem cover_two {α : Type} (default : α) (xs : List α) (hlen : xs.length ≤ 2) :
    ∃ u v : α, ∀ x ∈ xs, x = u ∨ x = v := by
  cases xs with
  | nil => exact ⟨default, default, by simp⟩
  | cons u us =>
    cases us with
    | nil => exact ⟨u, u, by simp⟩
    | cons v vs =>
      cases vs with
      | nil => exact ⟨u, v, by simp⟩
      | cons w ws => simp at hlen

/-- Fourteen rows of either color in a quadratic variety force at least two
    distinct rows of the other color, with an arbitrary number of equations. -/
theorem fourteen_force_two (ps : List (QuadPoly 5)) (b : Bool)
    (hsize : 14 ≤ (found ps b).length) : 2 ≤ (found ps (!b)).length := by
  let missing := (colorRows b).filter (fun x => !(inVariety ps x))
  have hpart := (List.filter_append_perm (inVariety ps) (colorRows b)).length_eq
  rw [List.length_append, found_filter, color_size] at hpart
  have hsmall : missing.length ≤ 2 := by dsimp only [missing]; omega
  obtain ⟨u, v, hcover⟩ := cover_two (row 0) missing hsmall
  let good := available b (addr u) (addr v)
  have hnd : (good.map Clause.dest).Nodup :=
    (List.filter_sublist.map Clause.dest).nodup (destinations_unique b)
  have hsub : good.map Clause.dest ⊆ (found ps (!b)).map addr := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hin, hav⟩ := List.mem_filter.mp hc
    obtain ⟨hmon, hcols⟩ := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (clauses_verified b) c hin)
    obtain ⟨hdest, hprem⟩ := Bool.and_eq_true_iff.mp hcols
    obtain ⟨hu, hv⟩ := Bool.and_eq_true_iff.mp hav
    have hnu : addr u ∉ c.premises := by simpa using hu
    have hnv : addr v ∉ c.premises := by simpa using hv
    have allin : ∀ t ∈ c.premises, inVariety ps (row t) = true := by
      intro t ht
      by_cases htvar : inVariety ps (row t) = true
      · exact htvar
      · have hmiss : row t ∈ missing := List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨mem_allAssignments 5 _, List.all_eq_true.mp hprem t ht⟩,
           by simpa using Bool.eq_false_iff.mpr htvar⟩
        rcases hcover _ hmiss with he | he
        · exact False.elim (hnu (by simpa [← he, addr_row] using ht))
        · exact False.elim (hnv (by simpa [← he, addr_row] using ht))
    apply List.mem_map.mpr
    refine ⟨row c.dest, List.mem_filter.mpr ⟨?_, hdest⟩, addr_row _⟩
    exact List.mem_filter.mpr ⟨mem_allAssignments 5 _, forced_point ps c hmon allin⟩
  have hlen := hnd.length_le_of_subset hsub
  simp only [List.length_map] at hlen
  exact Nat.le_trans (cover_counts b (addr u) (addr v)) hlen

private theorem found_partition (ps : List (QuadPoly 5)) :
    (found ps false).length + (found ps true).length = varCard ps := by
  have h := (List.filter_append_perm (fun x => table5 x == false) (varPoints ps)).length_eq
  simpa [found, varCard] using h

theorem passes_extractor (K : Nat) : QuadExtractor K 15 2 table5 := by
  intro ps _ hcard
  change 2 ≤ (found ps false).length ∧ 2 ≤ (found ps true).length
  have hf := fourteen_force_two ps false
  have ht := fourteen_force_two ps true
  have hsum := found_partition ps
  simp only [Bool.not_false, Bool.not_true] at hf ht
  omega

theorem passes_disperser (K : Nat) : QuadDisperser K 14 table5 := by
  intro ps _ hcard
  have hf := fourteen_force_two ps false
  have ht := fourteen_force_two ps true
  have hsum := found_partition ps
  simp only [Bool.not_false, Bool.not_true] at hf ht
  have both (b : Bool) : ∃ x ∈ found ps b, True := by
    have hpos : 0 < (found ps b).length := by cases b <;> omega
    cases hx : found ps b with
    | nil => simp [hx] at hpos
    | cons x xs => exact ⟨x, by simp, trivial⟩
  obtain ⟨x, hx, _⟩ := both false
  obtain ⟨y, hy, _⟩ := both true
  obtain ⟨hxm, hxf⟩ := List.mem_filter.mp hx
  obtain ⟨hym, hyt⟩ := List.mem_filter.mp hy
  exact ⟨x, y, (List.mem_filter.mp hxm).2, (List.mem_filter.mp hym).2,
    by simp_all⟩

/-! Five bits, least significant first, are the coefficients of
    `1, X, X², X³, X⁴`. Multiplication by `X` shifts left, then removes a
    possible `X⁵` using the polynomial `X⁵ + X² + 1`, whose bit mask is
    `0x25`. Field addition is XOR. -/

private def timesX (a : Nat) : Nat :=
  let shifted := 2 * a
  if shifted.testBit 5 then shifted ^^^ 0x25 else shifted

private def multiplySteps : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, total => total
  | k + 1, a, b, total =>
    multiplySteps k (timesX a) (b / 2) (if b.testBit 0 then total ^^^ a else total)

def multiply5 (a b : Nat) : Nat := multiplySteps 5 a b 0

/-- Compute the trace of `x^7` as `y + y² + y⁴ + y⁸ + y¹⁶` for `y = x^7`. -/
def trace7PolynomialBasis (x : Nat) : Nat :=
  let x2 := multiply5 x x
  let x4 := multiply5 x2 x2
  let y := multiply5 (multiply5 x4 x2) x
  let y2 := multiply5 y y
  let y4 := multiply5 y2 y2
  let y8 := multiply5 y4 y4
  let y16 := multiply5 y8 y8
  y ^^^ y2 ^^^ y4 ^^^ y8 ^^^ y16

theorem trace7_on_addresses : ∀ a : Addr,
    trace7PolynomialBasis a.val = (if table5 (row a) then 1 else 0) := by decide

theorem trace7_on_inputs (x : Row) :
    trace7PolynomialBasis (index5 x) = (if table5 x then 1 else 0) := by
  have checked : (allAssignments 5).all (fun z =>
      trace7PolynomialBasis (index5 z) == (if table5 z then 1 else 0)) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp checked x (mem_allAssignments 5 x))

end McspLean.FiveBitPositive
