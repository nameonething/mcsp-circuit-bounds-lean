import Std

/-!
# Factors of an acyclic straight-line word grammar

The catalog records at most one word for each right-hand-side position and each
positive proper left length. Each record joins a suffix to a prefix at an
actual boundary. Short candidates are discarded. Every factor of an expanded
rule occurs in the catalog, including factors that cross many boundaries.
-/

namespace Monograph.GrammarFactors

abbrev Word := List Bool

def IsFactor (m : Nat) (w z : Word) : Prop :=
  ∃ start, start + m ≤ w.length ∧ z = (w.drop start).take m

private theorem factor_length {m : Nat} {w z : Word} (h : IsFactor m w z) :
    z.length = m := by
  rcases h with ⟨i, hi, rfl⟩
  simp only [List.length_take, List.length_drop]
  omega

private def crossing (m : Nat) (x y : Word) : List Word :=
  (List.range (m - 1)).map fun t =>
    x.drop (x.length - (t + 1)) ++ y.take (m - (t + 1))

private theorem factor_append {m : Nat} {x y z : Word}
    (hf : IsFactor m (x ++ y) z) :
    IsFactor m x z ∨ IsFactor m y z ∨ z ∈ crossing m x y := by
  rcases hf with ⟨i, hi, rfl⟩
  simp only [List.length_append] at hi
  by_cases hl : i + m ≤ x.length
  · left
    refine ⟨i, hl, ?_⟩
    rw [List.drop_append_of_le_length (by omega : i ≤ x.length)]
    apply List.take_append_of_le_length
    simp only [List.length_drop]
    omega
  · by_cases hr : x.length ≤ i
    · right; left
      refine ⟨i - x.length, by omega, ?_⟩
      have hdrop : (x ++ y).drop i = y.drop (i - x.length) := by
        calc
          (x ++ y).drop i = (x ++ y).drop (x.length + (i - x.length)) :=
            congrArg (fun n => (x ++ y).drop n) (by omega)
          _ = _ := List.drop_length_add_append _
      rw [hdrop]
    · right; right
      let d := x.length - i
      have hd : 0 < d := by dsimp [d]; omega
      have hdm : d < m := by dsimp [d]; omega
      apply List.mem_map.mpr
      refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
      have hstep : d - 1 + 1 = d := by omega
      have hstart : x.length - d = i := by dsimp [d]; omega
      rw [hstep, hstart, List.drop_append_of_le_length (by omega : i ≤ x.length),
        List.take_append, List.take_of_length_le
          (by simp only [List.length_drop]; omega : (x.drop i).length ≤ m)]
      simp [d]

private theorem crossing_sound {m : Nat} {x y z : Word} (hz : z ∈ crossing m x y)
    (hlen : z.length = m) : IsFactor m (x ++ y) z := by
  rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
  have hbound := List.mem_range.mp ht
  simp only [List.length_append, List.length_drop, List.length_take] at hlen
  have hleft : (x.drop (x.length - (t + 1))).length = t + 1 := by
    simp only [List.length_drop]
    omega
  refine ⟨x.length - (t + 1), ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [List.drop_append_of_le_length (by omega : x.length - (t + 1) ≤ x.length),
      List.take_append, List.take_of_length_le (by omega :
        (x.drop (x.length - (t + 1))).length ≤ m), hleft]

private theorem factor_prepend {m : Nat} (x : Word) {y z : Word}
    (hf : IsFactor m y z) : IsFactor m (x ++ y) z := by
  rcases hf with ⟨i, hi, rfl⟩
  refine ⟨x.length + i, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [List.drop_length_add_append]

private def join : List Word → Word
  | [] => []
  | x :: xs => x ++ join xs

private def ruleCatalog (m : Nat) : List Word → List Word
  | [] => []
  | x :: xs => crossing m x (join xs) ++ ruleCatalog m xs

private theorem ruleCatalog_length (m : Nat) (xs : List Word) :
    (ruleCatalog m xs).length = xs.length * (m - 1) := by
  induction xs with
  | nil => simp [ruleCatalog]
  | cons x xs ih => simp [ruleCatalog, crossing, ih, Nat.succ_mul, Nat.add_comm]

private theorem factor_rule {m : Nat} (hm : 2 ≤ m) (xs : List Word) {z : Word}
    (hf : IsFactor m (join xs) z) :
    (∃ x ∈ xs, IsFactor m x z) ∨ z ∈ ruleCatalog m xs := by
  induction xs with
  | nil =>
    rcases hf with ⟨i, hi, _⟩
    simp only [join, List.length_nil] at hi
    omega
  | cons x xs ih =>
    rcases factor_append hf with hx | hxs | hcross
    · exact Or.inl ⟨x, List.mem_cons_self, hx⟩
    · rcases ih hxs with ⟨v, hv, hfv⟩ | hrec
      · exact Or.inl ⟨v, List.mem_cons_of_mem _ hv, hfv⟩
      · exact Or.inr (List.mem_append_right _ hrec)
    · exact Or.inr (List.mem_append_left _ hcross)

private theorem ruleCatalog_sound {m : Nat} (xs : List Word) {z : Word}
    (hz : z ∈ ruleCatalog m xs) (hlen : z.length = m) : IsFactor m (join xs) z := by
  induction xs with
  | nil => simp [ruleCatalog] at hz
  | cons x xs ih =>
    rcases List.mem_append.mp hz with hx | hxs
    · exact crossing_sound hx hlen
    · exact factor_prepend x (ih hxs)

inductive Symbol where
  | bit : Bool → Symbol
  | ref : Nat → Symbol
  deriving Repr, DecidableEq

inductive Grammar where
  | empty
  | snoc : Grammar → List Symbol → Grammar
  deriving Repr

private def lookup : List Word → Nat → Word
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => lookup xs n

private theorem lookup_empty_or_mem (env : List Word) (i : Nat) :
    lookup env i = [] ∨ lookup env i ∈ env := by
  induction env generalizing i with
  | nil => simp [lookup]
  | cons x xs ih =>
    cases i with
    | zero => simp [lookup]
    | succ n =>
      rcases ih n with he | hmem
      · exact Or.inl he
      · exact Or.inr (List.mem_cons_of_mem _ hmem)

private def expand (env : List Word) : Symbol → Word
  | .bit b => [b]
  | .ref n => lookup env n

/-- The newest rule has index zero. Each reference sees only prior rules.
An out-of-range reference denotes the empty word. -/
def words : Grammar → List Word
  | .empty => []
  | .snoc g rhs => join (rhs.map (expand (words g))) :: words g

def size : Grammar → Nat
  | .empty => 0
  | .snoc g rhs => size g + rhs.length

private def rawCatalog (m : Nat) : Grammar → List Word
  | .empty => []
  | .snoc g rhs => ruleCatalog m (rhs.map (expand (words g))) ++ rawCatalog m g

private theorem rawCatalog_length (m : Nat) (g : Grammar) :
    (rawCatalog m g).length = size g * (m - 1) := by
  induction g with
  | empty => simp [rawCatalog, size]
  | snoc g rhs ih =>
    simp [rawCatalog, size, ruleCatalog_length, ih, Nat.add_mul, Nat.add_comm]

private theorem rawCatalog_complete {m : Nat} (hm : 2 ≤ m) (g : Grammar) :
    ∀ {w z : Word}, w ∈ words g → IsFactor m w z → z ∈ rawCatalog m g := by
  induction g with
  | empty => simp [words]
  | snoc g rhs ih =>
    intro w z hw hf
    simp only [words, List.mem_cons] at hw
    rcases hw with hw | hw
    · subst w
      rcases factor_rule hm _ hf with ⟨v, hv, hfv⟩ | hlocal
      · rcases List.mem_map.mp hv with ⟨sym, _, rfl⟩
        cases sym with
        | bit b =>
          rcases hfv with ⟨i, hi, _⟩
          simp only [expand, List.length_cons, List.length_nil] at hi
          omega
        | ref n =>
          rcases lookup_empty_or_mem (words g) n with he | hmem
          · rcases hfv with ⟨i, hi, _⟩
            simp only [expand, he, List.length_nil] at hi
            omega
          · exact List.mem_append_right _ (ih hmem hfv)
      · exact List.mem_append_left _ hlocal
    · exact List.mem_append_right _ (ih hw hf)

private theorem rawCatalog_sound {m : Nat} (g : Grammar) {z : Word}
    (hz : z ∈ rawCatalog m g) (hlen : z.length = m) :
    ∃ w ∈ words g, IsFactor m w z := by
  induction g with
  | empty => simp [rawCatalog] at hz
  | snoc g rhs ih =>
    rcases List.mem_append.mp hz with hr | hg
    · exact ⟨_, List.mem_cons_self, ruleCatalog_sound _ hr hlen⟩
    · rcases ih hg with ⟨w, hw, hf⟩
      exact ⟨w, List.mem_cons_of_mem _ hw, hf⟩

/-- Construct the catalog from suffixes and prefixes at grammar boundaries. -/
def catalog (m : Nat) (g : Grammar) : List Word :=
  (rawCatalog m g).filter fun z => z.length == m

theorem catalog_length_le (m : Nat) (g : Grammar) :
    (catalog m g).length ≤ size g * (m - 1) := by
  rw [← rawCatalog_length m g]
  exact List.length_filter_le _ _

theorem catalog_complete {m : Nat} (hm : 2 ≤ m) (g : Grammar) {w z : Word}
    (hw : w ∈ words g) (hf : IsFactor m w z) : z ∈ catalog m g := by
  exact List.mem_filter.mpr ⟨rawCatalog_complete hm g hw hf, by simp [factor_length hf]⟩

theorem mem_catalog_iff {m : Nat} (hm : 2 ≤ m) (g : Grammar) {z : Word} :
    z ∈ catalog m g ↔ ∃ w ∈ words g, IsFactor m w z := by
  constructor
  · intro hz
    rcases List.mem_filter.mp hz with ⟨hr, hlen⟩
    exact rawCatalog_sound g hr (by simpa using hlen)
  · rintro ⟨w, hw, hf⟩
    exact catalog_complete hm g hw hf

theorem distinct_factors_le {m : Nat} (hm : 2 ≤ m) (g : Grammar) {w : Word}
    (hw : w ∈ words g) (fs : List Word) (hn : fs.Nodup)
    (hfs : ∀ z ∈ fs, IsFactor m w z) : fs.length ≤ size g * (m - 1) := by
  have hs : fs ⊆ catalog m g := fun _ hz => catalog_complete hm g hw (hfs _ hz)
  exact Nat.le_trans (hn.length_le_of_subset hs) (catalog_length_le m g)

theorem grammar_size_above {m k : Nat} (hm : 2 ≤ m) (g : Grammar) {w : Word}
    (hw : w ∈ words g) (fs : List Word) (hn : fs.Nodup)
    (hfs : ∀ z ∈ fs, IsFactor m w z) (hbig : k * (m - 1) < fs.length) :
    k < size g := by
  apply Nat.lt_of_not_ge
  intro hle
  have hh := Nat.mul_le_mul_right (m - 1) hle
  have hf := distinct_factors_le hm g hw fs hn hfs
  omega

/-- A grammar of size at most the budget has a rule generating the given word. -/
def GeneratesWithin (k : Nat) (w : Word) : Prop :=
  ∃ g, size g ≤ k ∧ w ∈ words g

theorem factor_certificate_rejects {m k : Nat} (hm : 2 ≤ m) {w : Word}
    (fs : List Word) (hn : fs.Nodup) (hfs : ∀ z ∈ fs, IsFactor m w z)
    (hbig : k * (m - 1) < fs.length) : ¬ GeneratesWithin k w := by
  rintro ⟨g, hg, hw⟩
  exact (Nat.not_le_of_lt (grammar_size_above hm g hw fs hn hfs hbig)) hg

theorem shared_cutoff_impossible {gYes gNo cYes cNo k : Nat}
    (hYes : gYes ≤ k) (hNo : k < gNo) (hOrder : cNo ≤ cYes) :
    ¬ ∃ s, (gYes ≤ k ↔ cYes ≤ s) ∧ (gNo ≤ k ↔ cNo ≤ s) := by
  rintro ⟨s, hy, hn⟩
  exact (Nat.not_le_of_lt hNo) (hn.mpr (Nat.le_trans hOrder (hy.mp hYes)))

/-- A positive grammar witness and a distinct-factor negative certificate
rule out any shared circuit cutoff whenever the negative circuit is cheaper. -/
theorem factor_certificate_reverses_cutoff {m k : Nat} (hm : 2 ≤ m)
    {wYes wNo : Word} (positive : GeneratesWithin k wYes)
    (fs : List Word) (hn : fs.Nodup) (hfs : ∀ z ∈ fs, IsFactor m wNo z)
    (hbig : k * (m - 1) < fs.length) {cYes cNo : Nat} (order : cNo ≤ cYes) :
    ¬ ∃ s, (GeneratesWithin k wYes ↔ cYes ≤ s) ∧ (GeneratesWithin k wNo ↔ cNo ≤ s) := by
  rintro ⟨s, hy, hn'⟩
  exact factor_certificate_rejects hm fs hn hfs hbig (hn'.mpr (Nat.le_trans order (hy.mp positive)))

private def exampleGrammar : Grammar :=
  .snoc (.snoc (.snoc .empty [.bit false, .bit true]) [])
    [.ref 1, .ref 0, .ref 1, .bit true]

example : words exampleGrammar = [[false, true, false, true, true], [], [false, true]] := by decide
example : [true, false, true] ∈ catalog 3 exampleGrammar := by decide
example : [false, false, false] ∉ catalog 3 exampleGrammar := by decide

end Monograph.GrammarFactors
