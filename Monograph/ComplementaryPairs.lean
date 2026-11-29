import Std

/- Dependency-free model of the cited definitions in joshlf/pnp 92be5649.
   The accompanying source-sync check compares each Lean declaration body. -/
namespace ComplementaryPairs

abbrev Word := List Bool

def bitSum : Word → Nat
  | [] => 0
  | b :: xs => (if b then 1 else 0) + bitSum xs

def mod3Target (r : Nat) (z : Word) : Bool := decide (bitSum z % 3 = r)

def mod3Eq (z : Word) : Bool := mod3Target 0 z

def tripleRunParityAux : Bool → Bool → Bool → Word → Bool
  | _, _, acc, [] => acc
  | p2, p1, acc, b :: xs =>
      let acc' := xor acc (p2 && p1 && b)
      tripleRunParityAux p1 b acc' xs

def explicitP3nFunc (z : Word) : Bool :=
  xor (mod3Eq z) (tripleRunParityAux false false false z)

def wordXor (a b : Word) : Word := List.zipWith xor a b

def linCombAux (n : Nat) : List Word → Word → Word
  | v :: vs, b :: bs =>
      let rest := linCombAux n vs bs
      if b then wordXor v rest else rest
  | _, _ => List.replicate n false

structure AffineParamMap (n d : Nat) where
  shift : Word
  vecs : List Word

def AffineParamMap.Valid {n d : Nat} (A : AffineParamMap n d) : Prop :=
  A.shift.length = n ∧ A.vecs.length = d ∧ ∀ v ∈ A.vecs, v.length = n

def AffineParamMap.eval {n d : Nat} (A : AffineParamMap n d) (y : Word) : Word :=
  wordXor A.shift (linCombAux n A.vecs y)

def AffineParamMap.Injective {n d : Nat} (A : AffineParamMap n d) : Prop :=
  ∀ y₁ y₂ : Word, y₁.length = d → y₂.length = d → A.eval y₁ = A.eval y₂ → y₁ = y₂

def IsAffineDisperser (n : Nat) (f : Word → Bool) (d : Nat) : Prop :=
  ∀ A : AffineParamMap n d, A.Valid → A.Injective →
    ∃ y₁ y₂ : Word, y₁.length = d ∧ y₂.length = d ∧ f (A.eval y₁) ≠ f (A.eval y₂)

def width : Nat → Nat → Nat
  | 0, t => t
  | d+1, t => width d t + 2

theorem width_eq (d t : Nat) : width d t = 2*d+t := by
  induction d with
  | zero => simp [width]
  | succ d ih => simp [width, ih, Nat.mul_succ]; omega

def affineWord : Word → Nat → Word
  | [], t => List.replicate t false
  | b :: bs, t => b :: (!b) :: affineWord bs t

def linearWord : Word → Nat → Word
  | [], t => List.replicate t false
  | b :: bs, t => b :: b :: linearWord bs t

def pairShift : Nat → Nat → Word
  | 0, t => List.replicate t false
  | d+1, t => false :: true :: pairShift d t

def pad (v : Word) : Word := false :: false :: v

def pairBasis : Nat → Nat → List Word
  | 0, _ => []
  | d+1, t => (true :: true :: List.replicate (width d t) false) ::
      (pairBasis d t).map pad

def pairMap (d t : Nat) : AffineParamMap (width d t) d :=
  ⟨pairShift d t, pairBasis d t⟩

private theorem shift_len (d t : Nat) : (pairShift d t).length = width d t := by
  induction d with
  | zero => simp [pairShift, width]
  | succ d ih => simp [pairShift, width, ih]

private theorem basis_len (d t : Nat) : (pairBasis d t).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [pairBasis, ih]

private theorem basis_mem_len (d t : Nat) :
    ∀ v ∈ pairBasis d t, v.length = width d t := by
  induction d with
  | zero => simp [pairBasis]
  | succ d ih =>
    intro v hv
    simp only [pairBasis, List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨w, hw, rfl⟩
    · simp [width]
    · simp [pad, width, ih _ hw]

theorem pairMap_valid (d t : Nat) : (pairMap d t).Valid :=
  ⟨shift_len d t, basis_len d t, basis_mem_len d t⟩

private theorem zeros_xor (w : Word) :
    wordXor (List.replicate w.length false) w = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp_all [wordXor, List.replicate_succ]

private theorem lin_len (ys : Word) (t : Nat) :
    (linearWord ys t).length = width ys.length t := by
  induction ys with
  | nil => simp [linearWord,width]
  | cons b bs ih => simp [linearWord,width,ih]

private theorem lin_pad (n : Nat) (vs : List Word) (y : Word) :
    linCombAux (n+2) (vs.map pad) y = pad (linCombAux n vs y) := by
  induction vs generalizing y with
  | nil => cases y <;> rfl
  | cons v vs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      cases b with
      | false => exact ih ys
      | true =>
        change wordXor (pad v) (linCombAux (n+2) (vs.map pad) ys) =
          pad (wordXor v (linCombAux n vs ys))
        rw [ih]; rfl

private theorem lin_eval (y : Word) (t : Nat) :
    linCombAux (width y.length t) (pairBasis y.length t) y = linearWord y t := by
  induction y with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      change linCombAux (width bs.length t+2) ((pairBasis bs.length t).map pad) bs =
        pad (linearWord bs t)
      rw [lin_pad, ih]
    | true =>
      change wordXor (true :: true :: List.replicate (width bs.length t) false)
        (linCombAux (width bs.length t+2) ((pairBasis bs.length t).map pad) bs) =
        true :: true :: linearWord bs t
      rw [lin_pad, ih]
      change true :: true :: wordXor (List.replicate (width bs.length t) false) (linearWord bs t) =
        true :: true :: linearWord bs t
      rw [← lin_len, zeros_xor]

private theorem shifted (y : Word) (t : Nat) :
    wordXor (pairShift y.length t) (linearWord y t) = affineWord y t := by
  induction y with
  | nil =>
    change wordXor (List.replicate t false) (List.replicate t false) = List.replicate t false
    have h := zeros_xor (List.replicate t false)
    simpa using h
  | cons b bs ih =>
    cases b <;> change _ :: _ :: wordXor (pairShift bs.length t) (linearWord bs t) = _
    all_goals rw [ih]; rfl

theorem pairMap_eval (d t : Nat) (y : Word) (hy : y.length = d) :
    (pairMap d t).eval y = affineWord y t := by
  subst d
  change wordXor (pairShift y.length t) (linCombAux (width y.length t) (pairBasis y.length t) y) = _
  rw [lin_eval, shifted]

private theorem word_inj (y z : Word) (t : Nat) (hlen : y.length = z.length)
    (he : affineWord y t = affineWord z t) : y = z := by
  induction y generalizing z with
  | nil => cases z <;> simp_all
  | cons b ys ih =>
    cases z with
    | nil => simp at hlen
    | cons c zs =>
      simp only [affineWord, List.cons.injEq] at he
      rcases he with ⟨rfl, _, h⟩
      exact congrArg (List.cons b) (ih zs (by simpa using hlen) h)

theorem pairMap_injective (d t : Nat) : (pairMap d t).Injective := by
  intro y z hy hz h
  rw [pairMap_eval d t y hy, pairMap_eval d t z hz] at h
  exact word_inj y z t (hy.trans hz.symm) h

private theorem weight_zeros (t : Nat) : bitSum (List.replicate t false) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [List.replicate_succ, bitSum] using ih

private theorem weight (y : Word) (t : Nat) : bitSum (affineWord y t) = y.length := by
  induction y with
  | nil => exact weight_zeros t
  | cons b bs ih =>
    cases b <;> simp [affineWord, bitSum, ih, Nat.add_comm]

private theorem run_zeros (t : Nat) (p q a : Bool) :
    tripleRunParityAux p q a (List.replicate t false) = a := by
  induction t generalizing p q a with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, tripleRunParityAux, ih]

private theorem run_pairs (y : Word) (t : Nat) (p q a : Bool) (h : (p && q) = false) :
    tripleRunParityAux p q a (affineWord y t) = a := by
  induction y generalizing p q a with
  | nil => exact run_zeros t p q a
  | cons b bs ih =>
    cases b <;> cases p <;> cases q <;> cases a <;>
      simp_all [affineWord, tripleRunParityAux]

theorem constant_on_pairMap (d t : Nat) (y : Word) (hy : y.length = d) :
    explicitP3nFunc ((pairMap d t).eval y) = decide (d % 3 = 0) := by
  rw [pairMap_eval _ _ _ hy]
  simp [explicitP3nFunc, mod3Eq, mod3Target, weight, hy, run_pairs]

theorem not_disperser_of_two_mul_le (n d : Nat) (hd : 2*d ≤ n) :
    ¬ IsAffineDisperser n explicitP3nFunc d := by
  let t := n-2*d
  have hn : n = width d t := by rw [width_eq]; dsimp [t]; omega
  rw [hn]
  intro h
  obtain ⟨y,z,hy,hz,hne⟩ := h (pairMap d t) (pairMap_valid _ _) (pairMap_injective _ _)
  exact hne ((constant_on_pairMap _ _ _ hy).trans (constant_on_pairMap _ _ _ hz).symm)

theorem constant_flat_at_floor (n : Nat) :
    ¬ IsAffineDisperser n explicitP3nFunc (n/2) :=
  not_disperser_of_two_mul_le _ _ (by omega)

theorem conditional_numeric_bound_zero (n d : Nat) (hd : IsAffineDisperser n explicitP3nFunc d) :
    3*n-6*(d+1) = 0 := by
  have h : ¬ 2*d ≤ n := fun hle => not_disperser_of_two_mul_le _ _ hle hd
  omega

#print axioms not_disperser_of_two_mul_le
#print axioms conditional_numeric_bound_zero

end ComplementaryPairs
