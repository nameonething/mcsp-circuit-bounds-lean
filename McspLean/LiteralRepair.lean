import McspLean.PartialCompletionBounds

/-!
# Repairing an explicitly given partial truth table

A signed input projection may replace each primary input by a constant or
a signed copy of another input. Precomposition preserves the circuit budget.
The final theorems give exact single-query totalization with a specified
section, and a three-probe majority repair with a threefold gate budget.
-/

namespace McspLean.Repair

open Partial

abbrev Table (q : Nat) := Input q → Bool

/-- A wire with a unary interpretation. A constant interpretation ignores its wire. -/
private structure Pin where
  index : Nat
  read : Bool → Bool

private def Pin.value (p : Pin) (env : Nat → Bool) := p.read (env p.index)

private def raw (i : Nat) : Pin := ⟨i, id⟩

private def ofOut {q g : Nat} : OutRef q g → Pin
  | .const b => ⟨0, fun _ => b⟩
  | .wire w neg => ⟨w.val, Op2.applyNeg neg⟩

private theorem ofOut_bound {q g : Nat} (hq : 0 < q) (o : OutRef q g) :
    (ofOut o).index < q + g := by
  cases o with
  | const => dsimp [ofOut]; omega
  | wire w n => exact w.isLt

private def env {q g : Nat} (c : Circuit q g) (x : Input q) (w : Nat) : Bool :=
  if hw : w < q + g then c.evalWire x ⟨w, hw⟩ else false

private theorem env_input {q g : Nat} (c : Circuit q g) (x : Input q) (i : Fin q) :
    env c x i.val = x i := by
  simp only [env, show i.val < q + g by omega, ↓reduceDIte]
  exact c.evalWire_input x i

private theorem env_gate {q g : Nat} (c : Circuit q g) (x : Input q) (k : Fin g) :
    env c x (q + k.val) =
      (c.gates k).op.eval (env c x (c.gates k).lhs.val) (env c x (c.gates k).rhs.val) := by
  have := (c.gates k).lhs.isLt
  have := (c.gates k).rhs.isLt
  simp only [env, show q + k.val < q + g by omega,
    show (c.gates k).lhs.val < q + g by omega,
    show (c.gates k).rhs.val < q + g by omega, ↓reduceDIte]
  exact c.evalWire_gate x k

private theorem ofOut_value {q g : Nat} (c : Circuit q g) (x : Input q) :
    (ofOut c.out).value (env c x) = c.eval x := by
  unfold Circuit.eval
  cases ho : c.out with
  | const => rfl
  | wire w _ => simp [ofOut, Pin.value, env, w.isLt]

private def toOut {q g : Nat} (p : Pin) (hp : p.index < q + g) : OutRef q g :=
  match p.read false, p.read true with
  | false, false => .const false
  | true, true => .const true
  | false, true => .wire ⟨p.index, hp⟩ false
  | true, false => .wire ⟨p.index, hp⟩ true

private theorem toOut_value {q g : Nat} (p : Pin) (hp : p.index < q + g) (e : Nat → Bool) :
    (ofOut (toOut p hp)).value e = p.value e := by
  cases hv : e p.index <;> cases h0 : p.read false <;> cases h1 : p.read true <;>
    simp [toOut, ofOut, Pin.value, h0, h1, hv]

private def opOf (f : Bool → Bool → Bool) : Op2 :=
  ⟨f false false, f false true, f true false, f true true⟩

private theorem opOf_eval (f : Bool → Bool → Bool) (a b : Bool) :
    (opOf f).eval a b = f a b := by cases a <;> cases b <;> rfl

/-- Map a wire of an appended circuit through its input pins and gate offset. -/
private def slot {n : Nat} (start : Nat) (pins : Fin n → Pin) (w : Nat) : Pin :=
  if hw : w < n then pins ⟨w, hw⟩ else raw (start + (w - n))

private theorem slot_bound {n start k : Nat} (pins : Fin n → Pin)
    (hp : ∀ i, (pins i).index < start) {w : Nat} (hw : w < n + k) :
    (slot start pins w).index < start + k := by
  unfold slot
  split
  · next h => have := hp ⟨w, h⟩; omega
  · dsimp [raw]; omega

private def outPin {n h : Nat} (start : Nat) (pins : Fin n → Pin) : OutRef n h → Pin
  | .const b => ⟨0, fun _ => b⟩
  | .wire w neg =>
    let p := slot start pins w.val
    ⟨p.index, fun v => Op2.applyNeg neg (p.read v)⟩

private theorem outPin_bound {n h start : Nat} (hs : 0 < start) (pins : Fin n → Pin)
    (hp : ∀ i, (pins i).index < start) (o : OutRef n h) :
    (outPin start pins o).index < start + h := by
  cases o with
  | const => dsimp [outPin]; omega
  | wire w _ => exact slot_bound pins hp w.isLt

/-- Preserve a first circuit and append a second circuit with arbitrary input pins. -/
private def append {q n g h : Nat} (hq : 0 < q) (a : Circuit q g) (b : Circuit n h)
    (pins : Fin n → Pin) (hp : ∀ i, (pins i).index < q + g) : Circuit q (g + h) where
  gates k :=
    if hk : k.val < g then a.gates ⟨k.val, hk⟩
    else
      let j : Fin h := ⟨k.val - g, by omega⟩
      let gt := b.gates j
      let l := slot (q+g) pins gt.lhs.val
      let r := slot (q+g) pins gt.rhs.val
      ⟨opOf (fun x y => gt.op.eval (l.read x) (r.read y)),
       ⟨l.index, by have := slot_bound pins hp gt.lhs.isLt; dsimp only [l, j] at *; omega⟩,
       ⟨r.index, by have := slot_bound pins hp gt.rhs.isLt; dsimp only [r, j] at *; omega⟩⟩
  out := toOut (outPin (q+g) pins b.out) (by
    have := outPin_bound (by omega : 0 < q+g) pins hp b.out
    omega)

private theorem append_prefix {q n g h : Nat} (hq : 0 < q) (a : Circuit q g) (b : Circuit n h)
    (pins : Fin n → Pin) (hp : ∀ i, (pins i).index < q + g) (x : Input q)
    (w : Nat) (hw : w < q+g) :
    env (append hq a b pins hp) x w = env a x w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases ht : w < q
    · exact (env_input _ x ⟨w, ht⟩).trans (env_input _ x ⟨w, ht⟩).symm
    · let k : Fin g := ⟨w-q, by omega⟩
      let j : Fin (g+h) := ⟨k.val, by omega⟩
      have he : w = q+k.val := by dsimp [k]; omega
      rw [he]
      change env (append hq a b pins hp) x (q+j.val) = env a x (q+k.val)
      rw [env_gate (append hq a b pins hp) x j, env_gate a x k]
      have hgate : (append hq a b pins hp).gates j = a.gates k := by
        simp [append, j, k.isLt]
      rw [hgate, ih _ (by have := (a.gates k).lhs.isLt; omega) (by have := (a.gates k).lhs.isLt; omega),
          ih _ (by have := (a.gates k).rhs.isLt; omega) (by have := (a.gates k).rhs.isLt; omega)]

private theorem append_suffix {q n g h : Nat} (hq : 0 < q) (a : Circuit q g) (b : Circuit n h)
    (pins : Fin n → Pin) (hp : ∀ i, (pins i).index < q + g) (x : Input q)
    (w : Nat) (hw : w < n+h) :
    (slot (q+g) pins w).value (env (append hq a b pins hp) x) =
    env b (fun i => (pins i).value (env (append hq a b pins hp) x)) w := by
  let c := append hq a b pins hp
  let y := fun i => (pins i).value (env c x)
  change (slot (q+g) pins w).value (env c x) = env b y w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases ht : w < n
    · simpa [slot, ht, y] using (env_input b y ⟨w, ht⟩).symm
    · let k : Fin h := ⟨w-n, by omega⟩
      let j : Fin (g+h) := ⟨g+k.val, by omega⟩
      have he : w = n+k.val := by dsimp [k]; omega
      have hval : (slot (q+g) pins w).value (env c x) = env c x (q+j.val) := by
        simp only [slot, ht, ↓reduceDIte, raw, Pin.value, id_eq]
        congr 1
        dsimp [j,k]; omega
      rw [hval, env_gate c, he, env_gate b]
      have hk : (⟨g+k.val-g, by omega⟩ : Fin h) = k := Fin.ext (Nat.add_sub_cancel_left _ _)
      have hop := congrArg (fun i => (b.gates i).op) hk
      have hleft := congrArg (fun i => (b.gates i).lhs.val) hk
      have hright := congrArg (fun i => (b.gates i).rhs.val) hk
      simp only [c, append, j, show ¬ g+k.val<g by omega, ↓reduceDIte, opOf_eval]
      dsimp only at hop hleft hright
      rw [hop, hleft, hright]
      change (b.gates k).op.eval
        ((slot (q+g) pins (b.gates k).lhs.val).value (env c x))
        ((slot (q+g) pins (b.gates k).rhs.val).value (env c x)) = _
      have hl := (b.gates k).lhs.isLt
      have hr := (b.gates k).rhs.isLt
      rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]

private theorem append_eval {q n g h : Nat} (hq : 0 < q) (a : Circuit q g) (b : Circuit n h)
    (pins : Fin n → Pin) (hp : ∀ i, (pins i).index < q + g) (x : Input q) :
    (append hq a b pins hp).eval x = b.eval (fun i => (pins i).value (env a x)) := by
  let c := append hq a b pins hp
  let y := fun i => (pins i).value (env c x)
  have hy : y = fun i => (pins i).value (env a x) := by
    funext i
    exact congrArg (pins i).read (append_prefix hq a b pins hp x _ (hp i))
  change c.eval x = _
  rw [← hy, ← ofOut_value c x]
  change (ofOut (toOut (outPin (q+g) pins b.out) _)).value (env c x) = _
  rw [toOut_value]
  unfold Circuit.eval
  cases ho : b.out with
  | const => rfl
  | wire w neg =>
    change Op2.applyNeg neg ((slot (q+g) pins w.val).value (env c x)) = _
    have ht := append_suffix hq a b pins hp x w.val w.isLt
    change (slot (q+g) pins w.val).value (env c x) = env b y w.val at ht
    rw [ht]
    simp [env, w.isLt]

/-- A free signed projection stores one constant or signed primary input per output bit. -/
abbrev Projection (q n : Nat) := Fin n → OutRef q 0

def project {q n : Nat} (σ : Projection q n) (x : Input q) : Input n :=
  fun i => match σ i with
    | .const b => b
    | .wire w neg => Op2.applyNeg neg (x ⟨w.val, by have := w.isLt; omega⟩)

private def empty (q : Nat) : Circuit q 0 := ⟨fun k => Fin.elim0 k, .const false⟩

/-- Signed projections, identifications, and constants cost zero additional B₂ gates. -/
theorem sizeLe_project {q n s : Nat} (σ : Projection q n) {f : Table n}
    (hf : Circuit.SizeLe f s) : Circuit.SizeLe (fun x => f (project σ x)) s := by
  by_cases hq : 0 < q
  · obtain ⟨h, hhs, b, hb⟩ := hf
    let p := fun i => ofOut (σ i)
    have hp : ∀ i, (p i).index < q+0 := fun i => ofOut_bound hq (σ i)
    refine ⟨0+h, by omega, append hq (empty q) b p hp, fun x => ?_⟩
    rw [append_eval, hb]
    apply congrArg f
    funext i
    dsimp [p, project]
    cases ho : σ i with
    | const => rfl
    | wire w neg =>
      change Op2.applyNeg neg (env (empty q) x w.val) = _
      rw [env_input (empty q) x (⟨w.val, by have := w.isLt; omega⟩ : Fin q)]
      rfl
  · have hz : q=0 := by omega
    subst q
    let x0 : Input 0 := Fin.elim0
    refine ⟨0, Nat.zero_le _, ⟨fun k => Fin.elim0 k, .const (f (project σ x0))⟩, fun x => ?_⟩
    have hx : x=x0 := funext fun i => Fin.elim0 i
    subst x
    rfl

/-- A public signed projection selects a specified representative, and a second
projection pulls the recovered table back to a completion. Both ways preserve size. -/
theorem exact_section {q n s : Nat} (p : PartialTable n 1) (σ : Projection q n)
    (π : Projection n q) (G : Table q)
    (known : ∀ x, p (project σ x) 0 = some (G x))
    (consistent : Completes p (fun x => G (project π x))) :
    Partial.SizeLe p s ↔ Circuit.SizeLe G s := by
  constructor
  · intro h
    obtain ⟨f, hcomp, hf⟩ := (feasible_iff_single_completion p).mp h
    have he : (fun x => f (project σ x)) = G := funext fun x => hcomp _ 0 _ (known x)
    exact he ▸ sizeLe_project σ hf
  · intro h
    exact (feasible_iff_single_completion p).mpr ⟨_, consistent, sizeLe_project π h⟩

def majority (a b c : Bool) : Bool := (a && b) || (c && (a || b))

private def majorityCircuit : Circuit 3 4 where
  gates k :=
    if h₀ : k.val=0 then ⟨Op2.andOp, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
    else if h₁ : k.val=1 then ⟨Op2.orOp, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
    else if h₂ : k.val=2 then ⟨Op2.andOp, ⟨2, by omega⟩, ⟨4, by omega⟩⟩
    else ⟨Op2.orOp, ⟨3, by omega⟩, ⟨5, by omega⟩⟩
  out := .wire ⟨6, by decide⟩ false

private theorem majority_eval (y : Input 3) :
    majorityCircuit.eval y = majority (y 0) (y 1) (y 2) := by
  let e := env majorityCircuit y
  have h₀ : e 0 = y 0 := env_input majorityCircuit y 0
  have h₁ : e 1 = y 1 := env_input majorityCircuit y 1
  have h₂ : e 2 = y 2 := env_input majorityCircuit y 2
  have h₃ : e 3 = Op2.andOp.eval (e 0) (e 1) := env_gate majorityCircuit y 0
  have h₄ : e 4 = Op2.orOp.eval (e 0) (e 1) := env_gate majorityCircuit y 1
  have h₅ : e 5 = Op2.andOp.eval (e 2) (e 4) := env_gate majorityCircuit y 2
  have h₆ : e 6 = Op2.orOp.eval (e 3) (e 5) := env_gate majorityCircuit y 3
  rw [← ofOut_value]
  change e 6 = _
  rw [h₆, h₅, h₄, h₃, h₂, h₁, h₀]
  cases ha : y 0 <;> cases hb : y 1 <;> cases hc : y 2 <;> rfl

private def parallel {q g h : Nat} (hq : 0 < q) (a : Circuit q g) (b : Circuit q h) :
    Circuit q (g+h) :=
  append hq a b (fun i => raw i.val) (fun i => by dsimp [raw]; omega)

private theorem parallel_eval {q g h : Nat} (hq : 0 < q) (a : Circuit q g) (b : Circuit q h)
    (x : Input q) : (parallel hq a b).eval x = b.eval x := by
  unfold parallel
  rw [append_eval]
  exact congrArg b.eval (funext fun i => env_input a x i)

private theorem parallel_keeps {q g h : Nat} (hq : 0 < q) (a : Circuit q g) (b : Circuit q h)
    (x : Input q) (p : Pin) (hp : p.index < q+g) :
    p.value (env (parallel hq a b) x) = p.value (env a x) :=
  congrArg p.read (append_prefix hq a b _ _ x p.index hp)

private def three {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i.val=0 then a else if i.val=1 then b else c

/-- Compute three functions once each and feed their shared output wires into
the four-gate majority circuit. -/
theorem sizeLe_majority {q u v w : Nat} {f h l : Table q} (hf : Circuit.SizeLe f u)
    (hh : Circuit.SizeLe h v) (hl : Circuit.SizeLe l w) :
    Circuit.SizeLe (fun x => majority (f x) (h x) (l x)) (u+v+w+4) := by
  by_cases hq : 0 < q
  · obtain ⟨i, hi, a, ha⟩ := hf
    obtain ⟨j, hj, b, hb⟩ := hh
    obtain ⟨k, hk, c, hc⟩ := hl
    let ab := parallel hq a b
    let abc := parallel hq ab c
    let pa := ofOut a.out
    let pb := ofOut ab.out
    let pc := ofOut abc.out
    have hpa : pa.index < q+i := ofOut_bound hq _
    have hpb : pb.index < q+(i+j) := ofOut_bound hq _
    have hpc : pc.index < q+(i+j+k) := ofOut_bound hq _
    let pi := three pa pb pc
    have hp : ∀ t, (pi t).index < q+(i+j+k) := by
      intro t
      dsimp only [pi, three]
      split
      · omega
      · split <;> omega
    refine ⟨i+j+k+4, by omega, append hq abc majorityCircuit pi hp, fun x => ?_⟩
    rw [append_eval, majority_eval]
    change majority (pa.value (env abc x)) (pb.value (env abc x)) (pc.value (env abc x)) = _
    have h₀ : pa.value (env abc x) = f x := by
      rw [parallel_keeps hq ab c x pa (by omega), parallel_keeps hq a b x pa hpa,
        ofOut_value, ha]
    have h₁ : pb.value (env abc x) = h x := by
      rw [parallel_keeps hq ab c x pb hpb, ofOut_value, parallel_eval, hb]
    have h₂ : pc.value (env abc x) = l x := by
      rw [ofOut_value, parallel_eval, hc]
    rw [h₀, h₁, h₂]
  · have hz : q=0 := by omega
    subst q
    let x0 : Input 0 := Fin.elim0
    refine ⟨0, Nat.zero_le _, ⟨fun k => Fin.elim0 k, .const (majority (f x0) (h x0) (l x0))⟩,
      fun x => ?_⟩
    have hx : x=x0 := funext fun i => Fin.elim0 i
    subst x
    rfl

/-- At least two specified probes agree with the decoded bit, independently at each row. -/
def TwoAgree (a b c : Option Bool) (v : Bool) : Prop :=
  (a = some v ∧ b = some v) ∨ (a = some v ∧ c = some v) ∨ (b = some v ∧ c = some v)

private theorem majority_correct (a b c v : Bool)
    (h : (a=v ∧ b=v) ∨ (a=v ∧ c=v) ∨ (b=v ∧ c=v)) : majority a b c = v := by
  cases a <;> cases b <;> cases c <;> cases v <;> simp_all [majority]

/-- Three fixed signed projections repair a row-dependent missing probe.
The second implication expresses soundness at every target threshold. -/
theorem three_probe_section {q n s : Nat} (p : PartialTable n 1)
    (a b c : Projection q n) (π : Projection n q) (G : Table q)
    (known : ∀ x, TwoAgree (p (project a x) 0) (p (project b x) 0) (p (project c x) 0) (G x))
    (consistent : Completes p (fun x => G (project π x))) :
    (Partial.SizeLe p s → Circuit.SizeLe G (3*s+4)) ∧
    (∀ k, Circuit.SizeLe G k → Partial.SizeLe p k) := by
  constructor
  · intro h
    obtain ⟨f, hcomp, hf⟩ := (feasible_iff_single_completion p).mp h
    have he : (fun x => majority (f (project a x)) (f (project b x)) (f (project c x))) = G := by
      funext x
      apply majority_correct
      rcases known x with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
      · exact Or.inl ⟨hcomp _ 0 _ ha, hcomp _ 0 _ hb⟩
      · exact Or.inr (Or.inl ⟨hcomp _ 0 _ ha, hcomp _ 0 _ hc⟩)
      · exact Or.inr (Or.inr ⟨hcomp _ 0 _ hb, hcomp _ 0 _ hc⟩)
    have hmaj := sizeLe_majority (sizeLe_project a hf) (sizeLe_project b hf) (sizeLe_project c hf)
    rw [he, show s+s+s+4=3*s+4 by omega] at hmaj
    exact hmaj
  · intro k h
    exact (feasible_iff_single_completion p).mpr ⟨_, consistent, sizeLe_project π h⟩

/-- A concrete exact family. Each payload has one specified tag, equal to its
first bit repeated across all tag coordinates. -/
def payload {q r : Nat} : Projection (q+r) q :=
  fun i => .wire ⟨i.val, by omega⟩ false

def repeatedTag {q r : Nat} (hq : 0 < q) : Projection q (q+r) :=
  fun i => .wire ⟨if i.val<q then i.val else 0, by split <;> omega⟩ false

def onRepeatedTag {q r : Nat} (hq : 0 < q) (G : Table q) : PartialTable (q+r) 1 :=
  fun x _ =>
    if ∀ j : Fin r, x ⟨q+j.val, by omega⟩ = x ⟨0, by omega⟩
    then some (G (project payload x)) else none

theorem sizeLe_onRepeatedTag_iff {q r s : Nat} (hq : 0 < q) (G : Table q) :
    Partial.SizeLe (onRepeatedTag (r := r) hq G) s ↔ Circuit.SizeLe G s := by
  apply exact_section _ (repeatedTag hq) payload G
  · intro x
    have htag : ∀ j : Fin r, project (repeatedTag (r := r) hq) x ⟨q+j.val, by omega⟩ =
        project (repeatedTag (r := r) hq) x ⟨0, by omega⟩ := by
      intro j
      simp [project, repeatedTag, show ¬ q+j.val<q by omega, hq]
    have hpay : project payload (project (repeatedTag (r := r) hq) x) = x := by
      funext i
      simp [project, payload, repeatedTag, i.isLt]
    simp [onRepeatedTag, htag, hpay]
  · intro x i b h
    unfold onRepeatedTag at h
    split at h
    · exact Option.some.inj h
    · contradiction

end McspLean.Repair
