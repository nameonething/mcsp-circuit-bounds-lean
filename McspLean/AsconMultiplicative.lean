import McspLean.SharpR0Boundary

/-!
# Five-Output Multiplicative Complexity of the NIST SP 800-232 Ascon S-Box

Zero-dependency Lean 4 kernel verification that the 5-bit Ascon S-box has multiplicative
complexity (number of nonlinear $B_2$ gates, with arbitrary XOR/affine gates free) equal to
**exactly `5`**:
- Lower bound (`ascon_multiplicative_lower_bound`): any `Circuit 5 g` with 5 independently
  signed output taps computing the Ascon S-box requires at least `5` nonlinear gates, proved
  via second-order directional derivative signatures in `𝔽₂⁵` (vanishing on affine maps and
  additive under XOR).
- Upper bound (`ascon_upper_five_nonlinear`, `ascon_upper_correct`): an explicit 16-gate
  `B₂` circuit with exactly `5` nonlinear gates matches the NIST SP 800-232 Table 6 lookup
  table on all 32 inputs (kernel `decide`, zero `native_decide`).
-/

namespace McspLean.Ascon

abbrev V := Fin 5 → Bool
abbrev Signal := V → Bool

def span : List V → List V
  | [] => [zeroVec 5]
  | a :: L => span L ++ (span L).map (xorVec a)

theorem span_length (L : List V) : (span L).length = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [span, ih, Nat.pow_succ, Nat.mul_two]

theorem span_zero (L : List V) : zeroVec 5 ∈ span L := by
  induction L with
  | nil => simp [span]
  | cons a L ih => exact List.mem_append_left _ ih

theorem span_generator {a : V} {L : List V} (h : a ∈ L) : a ∈ span L := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, span_zero L, xorVec_zero _⟩)
    · exact List.mem_append_left _ (ih h)

theorem span_xor (L : List V) {a b : V} (ha : a ∈ span L) (hb : b ∈ span L) :
    xorVec a b ∈ span L := by
  induction L generalizing a b with
  | nil =>
    simp [span] at ha hb
    subst a; subst b; simp [span, xorVec_self]
  | cons v L ih =>
    simp only [span, List.mem_append, List.mem_map] at ha hb ⊢
    rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
    · exact Or.inl (ih ha hb)
    · exact Or.inr ⟨_, ih ha hy, by rw [← xorVec_assoc, xorVec_comm v a, xorVec_assoc]⟩
    · exact Or.inr ⟨_, ih hx hb, (xorVec_assoc _ _ _).symm⟩
    · apply Or.inl
      have heq : xorVec (xorVec v x) (xorVec v y) = xorVec x y := by
        rw [xorVec_comm v x, xorVec_assoc, ← xorVec_assoc v v y, xorVec_self, zero_xorVec]
      rw [heq]; exact ih hx hy

theorem span_subset {L M : List V} (h : ∀ a ∈ L, a ∈ span M) :
    ∀ a ∈ span L, a ∈ span M := by
  induction L with
  | nil => intro a ha; simp [span] at ha; subst a; exact span_zero M
  | cons b L ih =>
    intro a ha
    have hL := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rcases List.mem_append.mp ha with ha | h1
    · exact hL _ ha
    · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
      exact span_xor M (h _ List.mem_cons_self) (hL _ hx)

def point (x : Nat) : V := fun i => x.testBit (4 - i.val)

def pairs : Fin 5 → Nat × Nat
  | 0 => (1, 8)
  | 1 => (4, 8)
  | 2 => (2, 4)
  | 3 => (1, 2)
  | _ => (1, 16)

def sig (f : Signal) : V := fun i =>
  let p := pairs i
  f (point 0) ^^ f (point p.1) ^^ f (point p.2) ^^ f (point (p.1 ^^^ p.2))

theorem sig_const (b : Bool) : sig (fun _ => b) = zeroVec 5 := by
  funext i; cases b <;> rfl

theorem sig_input : ∀ j : Fin 5, sig (fun x => x j) = zeroVec 5 := by decide

theorem sig_xor (f g : Signal) :
    sig (fun x => f x ^^ g x) = xorVec (sig f) (sig g) := by
  funext i
  simp only [sig, xorVec]
  have perm : ∀ a b c d e f' g' h : Bool,
      ((((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f')) ^^ (g' ^^ h)) =
      ((((a ^^ c) ^^ e) ^^ g') ^^ (((b ^^ d) ^^ f') ^^ h)) := by decide
  exact perm _ _ _ _ _ _ _ _

theorem sig_neg (f : Signal) : sig (fun x => !f x) = sig f := by
  have h : (fun x => !f x) = (fun x => true ^^ f x) := by
    funext x; cases f x <;> rfl
  rw [h, sig_xor (fun _ => true), sig_const, zero_xorVec]

private theorem affine_shape (op : Op2) (h : op.isNonlinear = false) :
    ∀ a b, op.eval a b = ((op.f00 ^^ ((op.f00 ^^ op.f10) && a)) ^^ ((op.f00 ^^ op.f01) && b)) := by
  rcases op with ⟨p, q, r, s⟩
  cases p <;> cases q <;> cases r <;> cases s <;> first | contradiction | decide

theorem affine_closed (op : Op2) (h : op.isNonlinear = false) (f g : Signal)
    (L : List V) (hf : sig f ∈ span L) (hg : sig g ∈ span L) :
    sig (fun x => op.eval (f x) (g x)) ∈ span L := by
  have hfun := funext (fun x => affine_shape op h (f x) (g x))
  rw [hfun, sig_xor, sig_xor, sig_const, zero_xorVec]
  apply span_xor
  · cases (op.f00 ^^ op.f10) <;> simp [sig_const, span_zero, hf]
  · cases (op.f00 ^^ op.f01) <;> simp [sig_const, span_zero, hg]

def nonlinear {g} (c : Circuit 5 g) :=
  (List.finRange g).filter (fun i => (c.gates i).op.isNonlinear)

def generators {g} (c : Circuit 5 g) : List V :=
  (nonlinear c).map (fun i => sig (fun x => c.evalWire x ⟨5 + i.val, by omega⟩))

theorem wire_in_span {g} (c : Circuit 5 g) (w : Fin (5 + g)) :
    sig (fun x => c.evalWire x w) ∈ span (generators c) := by
  suffices H : ∀ t (v : Fin (5 + g)), v.val = t →
      sig (fun x => c.evalWire x v) ∈ span (generators c) from H _ w rfl
  intro t
  refine Nat.strongRecOn t (fun t ih => ?_)
  intro v hv
  by_cases hp : v.val < 5
  · let j : Fin 5 := ⟨v.val, hp⟩
    have he : (fun x => c.evalWire x v) = (fun x => x j) := by
      funext x; exact c.evalWire_input x j
    rw [he, sig_input]; exact span_zero _
  · let k : Fin g := ⟨v.val - 5, by omega⟩
    have vk : v = ⟨5 + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    let gt := c.gates k
    by_cases hh : gt.op.isNonlinear = true
    · apply span_generator
      exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, hh⟩, by rw [vk]⟩
    · let a := Circuit.castWire k.isLt gt.lhs
      let b := Circuit.castWire k.isLt gt.rhs
      have ha : a.val < t := by have := gt.lhs.isLt; dsimp [a, Circuit.castWire, gt, k] at *; omega
      have hb : b.val < t := by have := gt.rhs.isLt; dsimp [b, Circuit.castWire, gt, k] at *; omega
      have he : (fun x => c.evalWire x v) =
          (fun x => gt.op.eval (c.evalWire x a) (c.evalWire x b)) := by
        funext x; rw [vk]; exact c.evalWire_gate x k
      rw [he]
      exact affine_closed _ (Bool.eq_false_iff.mpr hh) _ _ _ (ih _ ha _ rfl) (ih _ hb _ rfl)

def tap {g} (c : Circuit 5 g) (o : OutRef 5 g) (x : V) : Bool :=
  match o with
  | .const b => b
  | .wire w neg => Op2.applyNeg neg (c.evalWire x w)

theorem tap_in_span {g} (c : Circuit 5 g) (o : OutRef 5 g) :
    sig (tap c o) ∈ span (generators c) := by
  cases o with
  | const b => exact sig_const b ▸ span_zero _
  | wire w neg =>
    cases neg
    · exact wire_in_span c w
    · change sig (fun x => !(c.evalWire x w)) ∈ _
      rw [sig_neg]; exact wire_in_span c w

def asconTable : List Nat := [
  4, 11, 31, 20, 26, 21, 9, 2, 27, 5, 8, 18, 29, 3, 6, 28,
  30, 19, 7, 14, 0, 13, 17, 24, 16, 12, 1, 25, 22, 10, 15, 23]

def index (x : V) : Nat :=
  (if x 0 then 16 else 0) + (if x 1 then 8 else 0) + (if x 2 then 4 else 0) +
  (if x 3 then 2 else 0) + (if x 4 then 1 else 0)

def ascon (i : Fin 5) (x : V) : Bool := (asconTable[index x]!).testBit (4 - i.val)

def outSigs := (List.finRange 5).map (fun i => sig (ascon i))

theorem full_span : (allAssignments 5).all (fun v => decide (v ∈ span outSigs)) = true := by decide

/-- **Ascon S-box Multiplicative Complexity Lower Bound (`≥ 5`):**
    Any 5-input `B₂` circuit with 5 signed output taps computing the NIST SP 800-232
    Ascon S-box uses at least `5` nonlinear gates. -/
theorem lower_bound {g} (c : Circuit 5 g) (out : Fin 5 → OutRef 5 g)
    (correct : ∀ i x, tap c (out i) x = ascon i x) : 5 ≤ (nonlinear c).length := by
  have hsub : ∀ v ∈ outSigs, v ∈ span (generators c) := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    rw [← funext (correct i)]; exact tap_in_span _ _
  have le := nodup_length_le_of_cover' id (allAssignments 5) (span (generators c))
      (nodup_allAssignments 5) (by
        intro v hv; exact ⟨v, span_subset hsub _ (of_decide_eq_true (List.all_eq_true.mp full_span v hv)), rfl⟩)
  rw [allAssignments_length, span_length] at le
  simp only [generators, List.length_map] at le
  apply Classical.byContradiction
  intro small
  have h4 : (nonlinear c).length ≤ 4 := by omega
  have contra := Nat.pow_le_pow_right (n := 2) (by decide) h4
  omega

def recipe : Nat → Op2 × Nat × Nat
  | 0 => (.xorOp, 0, 4) | 1 => (.xorOp, 2, 1) | 2 => (.xorOp, 4, 3)
  | 3 => (Op2.andOp.negLeft, 1, 6) | 4 => (Op2.andOp.negLeft, 6, 3) | 5 => (Op2.andOp.negLeft, 3, 7)
  | 6 => (Op2.andOp.negLeft, 7, 5) | 7 => (Op2.andOp.negLeft, 5, 1)
  | 8 => (.xorOp, 5, 8) | 9 => (.xorOp, 1, 9) | 10 => (.xorOp, 6, 10)
  | 11 => (.xorOp, 3, 11) | 12 => (.xorOp, 7, 12) | 13 => (.xorOp, 13, 17)
  | 14 => (.xorOp, 14, 13) | _ => (.xorOp, 16, 15)

private theorem legal : ∀ i : Fin 16, (recipe i.val).2.1 < 5 + i.val ∧ (recipe i.val).2.2 < 5 + i.val := by decide

def upper : Circuit 5 16 where
  gates i := ⟨(recipe i.val).1, ⟨_, (legal i).1⟩, ⟨_, (legal i).2⟩⟩
  out := .wire ⟨18, by decide⟩ false

def outputs : Fin 5 → OutRef 5 16
  | 0 => .wire ⟨18, by decide⟩ false | 1 => .wire ⟨19, by decide⟩ false
  | 2 => .wire ⟨15, by decide⟩ true | 3 => .wire ⟨20, by decide⟩ false
  | _ => .wire ⟨17, by decide⟩ false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem five_gates : (nonlinear upper).length = 5 := by decide

def fastWire {g} (c : Circuit 5 g) (x : V) : Nat → Nat → Bool
  | 0, w => if h : w < 5 then x ⟨w, h⟩ else false
  | fuel + 1, w =>
    if h : w < 5 then x ⟨w, h⟩ else
    if z : w - 5 < g then
      let a := c.gates ⟨w - 5, z⟩
      a.op.eval (fastWire c x fuel a.lhs.val) (fastWire c x fuel a.rhs.val)
    else false

theorem fastWire_sound {g} (c : Circuit 5 g) (x : V) (fuel : Nat) (w : Fin (5 + g))
    (hw : w.val ≤ fuel) : fastWire c x fuel w.val = c.evalWire x w := by
  induction fuel generalizing w with
  | zero =>
    have hz : w.val = 0 := by omega
    have hi : w.val < 5 := by omega
    simpa [fastWire, hi] using (c.evalWire_input x ⟨w.val, hi⟩).symm
  | succ fuel ih =>
    by_cases hi : w.val < 5
    · simpa [fastWire, hi] using (c.evalWire_input x ⟨w.val, hi⟩).symm
    · let k : Fin g := ⟨w.val - 5, by omega⟩
      have hew : w = ⟨5 + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hgate := c.evalWire_gate x k
      rw [← hew] at hgate
      rw [hgate]
      have hk : w.val - 5 < g := k.isLt
      simp only [fastWire, hi, hk, ↓reduceDIte]
      congr 1
      · apply ih (Circuit.castWire k.isLt (c.gates k).lhs); have := (c.gates k).lhs.isLt
        dsimp [Circuit.castWire, k] at *; omega
      · apply ih (Circuit.castWire k.isLt (c.gates k).rhs); have := (c.gates k).rhs.isLt
        dsimp [Circuit.castWire, k] at *; omega

def fastTap {g} (c : Circuit 5 g) (o : OutRef 5 g) (x : V) : Bool :=
  match o with
  | .const b => b
  | .wire w neg => Op2.applyNeg neg (fastWire c x (5 + g) w.val)

theorem fastTap_sound {g} (c : Circuit 5 g) (o : OutRef 5 g) (x : V) :
    fastTap c o x = tap c o x := by
  cases o with
  | const b => rfl
  | wire w neg => simp only [fastTap, tap, fastWire_sound c x _ w (Nat.le_of_lt w.isLt)]

/-- **Ascon S-box Upper Bound Correctness:** The 16-gate, 5-nonlinear-gate circuit `upper`
    computes all 5 outputs of the NIST SP 800-232 Ascon S-box on all 32 inputs. -/
theorem upper_correct (i : Fin 5) (x : V) : tap upper (outputs i) x = ascon i x := by
  have ok : ∀ j : Fin 5, (allAssignments 5).all (fun a => fastTap upper (outputs j) a == ascon j a) = true := by decide
  rw [← fastTap_sound]
  exact beq_iff_eq.mp (List.all_eq_true.mp (ok i) x (mem_allAssignments 5 x))

end McspLean.Ascon
