import Std

/-!
# Exact recovery from XOR-consistency proofs on a one-cover star

Every edge consists of all the anchors and one leaf. A header assigns
amplifier coordinates and a ciphertext to each vertex. Only the vertices
on its designated edge are read. A query is built from one baseline bit
per vertex, the requested input, and the proposed bit. Its construction
never reads the requested raw key bit.

The final theorem assumes an exact proof verifier for the OR of an
auxiliary assertion and consistency. It proves the equivalence with a
bounded proof-existence test at one false auxiliary assertion. It does
not formalize computation time, cryptographic security, or the MCSP reduction.
-/

namespace RecordAnchor

abbrev Vertex (a l : Nat) := Sum (Fin (a + 1)) (Fin (l + 1))

def OnEdge {a l : Nat} (leaf : Fin (l + 1)) : Vertex a l → Prop
  | .inl _ => True
  | .inr i => i = leaf

def incident {a l : Nat} : Vertex a l → Fin (l + 1)
  | .inl _ => 0
  | .inr i => i

theorem oneVertexCover {a l : Nat} (leaf : Fin (l + 1)) :
    OnEdge (a := a) leaf (.inl 0) := trivial

private theorem self_on {a l : Nat} (v : Vertex a l) : OnEdge (incident v) v := by
  cases v <;> simp [OnEdge, incident]

private theorem other_on {a l : Nat} (v : Vertex a l) :
    ∃ w, OnEdge (incident v) w ∧ w ≠ v := by
  cases v with
  | inl i => exact ⟨.inr 0, rfl, by simp⟩
  | inr i => exact ⟨.inl 0, trivial, by simp⟩

def parityCopies : Nat → Bool → Bool
  | 0, _ => false
  | j + 1, b => b ^^ parityCopies j b

theorem parityCopies_even (j : Nat) (b : Bool) : parityCopies (2 * j) b = false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ]
    simp only [parityCopies, ih]
    cases b <;> rfl

theorem parityCopies_odd (j : Nat) (b : Bool) : parityCopies (2 * j + 1) b = b := by
  simp only [parityCopies, parityCopies_even]
  cases b <;> rfl

def xorPad {I : Type} (row : I → Bool) : List I → Bool
  | [] => false
  | i :: is => row i ^^ xorPad row is

private theorem pad_replicate {I : Type} (row : I → Bool) (j : Nat) (z : I) :
    xorPad row (List.replicate j z) = parityCopies j (row z) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, xorPad, parityCopies, ih]

structure Header (a l : Nat) (I : Type) where
  leaf : Fin (l + 1)
  seeds : Vertex a l → List I
  cipher : Vertex a l → Bool

def FullSeeds {a l : Nat} {I : Type} (t : Nat) (h : Header a l I) : Prop :=
  ∀ w, OnEdge h.leaf w → (h.seeds w).length = t

def decrypt {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (h : Header a l I) (w : Vertex a l) : Bool :=
  h.cipher w ^^ xorPad (key w) (h.seeds w)

def Consistent {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (h : Header a l I) : Prop :=
  ∃ color : Bool, ∀ w, OnEdge h.leaf w → decrypt key h w = color

def query {a l : Nat} {I : Type} (baseline : Vertex a l → Bool)
    (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool) : Header a l I where
  leaf := incident v
  seeds w := if w = v then u :: List.replicate tail zero else List.replicate (tail + 1) zero
  cipher w := if w = v then b ^^ parityCopies tail (baseline w)
              else parityCopies (tail + 1) (baseline w)

theorem query_fullSeeds {a l : Nat} {I : Type} (baseline : Vertex a l → Bool)
    (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool) :
    FullSeeds (tail + 1) (query baseline tail zero u v b) := by
  intro w _
  by_cases eq : w = v <;> simp [query, eq]

private theorem xor_cancel (b p c : Bool) : ((b ^^ p) ^^ (c ^^ p)) = (b ^^ c) := by
  cases b <;> cases p <;> cases c <;> rfl

private theorem xor_self (b : Bool) : (b ^^ b) = false := by cases b <;> rfl

private theorem xor_zero (b c : Bool) : (b ^^ c) = false ↔ c = b := by
  cases b <;> cases c <;> decide

theorem target_decrypt {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (baseline : Vertex a l → Bool) (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool)
    (correct : ∀ w, baseline w = key w zero) :
    decrypt key (query baseline tail zero u v b) v = (b ^^ key v u) := by
  simp only [decrypt, query, ite_true, xorPad, pad_replicate, correct]
  exact xor_cancel b (parityCopies tail (key v zero)) (key v u)

theorem other_decrypt {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (baseline : Vertex a l → Bool) (tail : Nat) (zero u : I) (v w : Vertex a l)
    (b : Bool) (correct : ∀ i, baseline i = key i zero) (different : w ≠ v) :
    decrypt key (query baseline tail zero u v b) w = false := by
  simp [decrypt, query, different, pad_replicate, correct]

theorem query_consistent_iff {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (baseline : Vertex a l → Bool) (tail : Nat) (zero u : I) (v : Vertex a l)
    (b : Bool) (correct : ∀ w, baseline w = key w zero) :
    Consistent key (query baseline tail zero u v b) ↔ key v u = b := by
  constructor
  · rintro ⟨color, all_color⟩
    obtain ⟨w, member, different⟩ := other_on v
    have h₀ := all_color w member
    rw [other_decrypt key baseline tail zero u v w b correct different] at h₀
    have ht := all_color v (self_on v)
    rw [target_decrypt key baseline tail zero u v b correct, ← h₀] at ht
    exact (xor_zero b (key v u)).mp ht
  · intro h
    refine ⟨false, fun w _ => ?_⟩
    by_cases eq : w = v
    · subst w
      rw [target_decrypt key baseline tail zero u v b correct, h, xor_self]
    · exact other_decrypt key baseline tail zero u v w b correct eq

/-- For a fixed false auxiliary assertion, the single query recognizes the
raw key's exact bit graph through existence of a q-bit proof. -/
theorem keyBit_iff_existsProof {a l q : Nat} {I Y : Type}
    (key : Vertex a l → I → Bool) (baseline : Vertex a l → Bool)
    (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool)
    (correct : ∀ w, baseline w = key w zero)
    (aux : Y → Prop) (y : Y) (outside : ¬aux y)
    (accept : Y → Header a l I → (Fin q → Bool) → Bool)
    (verifier : ∀ h, FullSeeds (tail + 1) h →
      ((∃ p, accept y h p = true) ↔ aux y ∨ Consistent key h)) :
    key v u = b ↔ ∃ p, accept y (query baseline tail zero u v b) p = true := by
  rw [verifier _ (query_fullSeeds baseline tail zero u v b),
      query_consistent_iff key baseline tail zero u v b correct]
  exact ⟨Or.inr, fun h => h.elim (fun ha => (outside ha).elim) id⟩

#print axioms parityCopies_even
#print axioms parityCopies_odd
#print axioms oneVertexCover
#print axioms query_consistent_iff
#print axioms keyBit_iff_existsProof

end RecordAnchor
