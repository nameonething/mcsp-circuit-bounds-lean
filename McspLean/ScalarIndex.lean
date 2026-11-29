import McspLean.LiteralRepair
import McspLean.KarpDichotomy

/-!
# The complexity of indexing a list of scalar outputs

Reordering output wires preserves every multi-output circuit threshold. For
distinct Boolean components, different index functions give different scalar
selectors, and Shannon counting bounds the number of cheap indexings.
-/

namespace McspLean.ScalarIndex

open Partial

abbrev Table (q : Nat) := Input q → Bool

theorem joint_reindex {q m t s : Nat} (f : TotalTable q m) (index : Fin t → Fin m)
    (hs : Partial.SizeLe (total f) s) :
    Partial.SizeLe (total (fun x i => f x (index i))) s := by
  obtain ⟨g,hg,c,hc⟩ := hs
  let d : MultiCircuit q t g := ⟨c.gates,fun i => c.outputs (index i)⟩
  exact ⟨g,hg,d,fun x i b hb => hc x (index i) b hb⟩

/-- Any listed reordering containing every original output has identical joint budgets. -/
theorem joint_reindex_iff {q m t s : Nat} (f : TotalTable q m) (index : Fin t → Fin m)
    (back : Fin m → Fin t) (hback : ∀ i, index (back i)=i) :
    Partial.SizeLe (total (fun x i => f x (index i))) s ↔ Partial.SizeLe (total f) s := by
  constructor
  · intro h
    simpa only [hback] using joint_reindex (fun x i => f x (index i)) back h
  · exact joint_reindex f index

def selector {q r m : Nat} (payload : Fin m → Table q) (order : Input r → Fin m) :
    Table (r+q) :=
  fun x => payload (order (fun i => x ⟨i.val,by omega⟩))
    (fun i => x ⟨r+i.val,by omega⟩)

private def address {q r : Nat} (a : Input r) (u : Input q) : Input (r+q) :=
  fun i => if h : i.val<r then a ⟨i.val,h⟩ else u ⟨i.val-r,by omega⟩

private theorem selector_at {q r m : Nat} (payload : Fin m → Table q) (order : Input r → Fin m)
    (a : Input r) (u : Input q) : selector payload order (address a u) = payload (order a) u := by
  have ha : (fun i : Fin r => address a u ⟨i.val,by omega⟩) = a := by
    funext i; simp [address, i.isLt]
  have hu : (fun i : Fin q => address a u ⟨r+i.val,by omega⟩) = u := by
    funext i
    simp [address, show ¬r+i.val<r by omega]
  unfold selector
  rw [ha,hu]

theorem order_injective {q r m : Nat} (payload : Fin m → Table q)
    (distinct : ∀ i j, payload i=payload j → i=j) (a b : Input r → Fin m)
    (he : selector payload a = selector payload b) : a=b := by
  funext t
  apply distinct
  funext u
  simpa only [selector_at] using congrFun he (address t u)

private def prependAddress {b q : Nat} (r : Nat) (σ : Repair.Projection b q) :
    Repair.Projection (r+b) (r+q) :=
  fun i =>
    if hi : i.val<r then .wire ⟨i.val,by omega⟩ false
    else match σ ⟨i.val-r,by omega⟩ with
      | .const v => .const v
      | .wire w n => .wire ⟨r+w.val,by have := w.isLt; omega⟩ n

/-- A common signed probe for a marker on each payload gives the indexed marker
as a zero-additional-gate restriction of any unrestricted scalar circuit. -/
theorem marker_lower {q b r m s : Nat} (payload : Fin m → Table q)
    (marker : Fin m → Table b) (σ : Repair.Projection b q)
    (read : ∀ i x, payload i (Repair.project σ x) = marker i x) (order : Input r → Fin m)
    (hs : Circuit.SizeLe (selector payload order) s) :
    Circuit.SizeLe (selector marker order) s := by
  have h := Repair.sizeLe_project (prependAddress r σ) hs
  have he : (fun x => selector payload order (Repair.project (prependAddress r σ) x)) =
      selector marker order := by
    funext x
    let a : Input r := fun i => x ⟨i.val,by omega⟩
    let u : Input b := fun i => x ⟨r+i.val,by omega⟩
    have ha : (fun i : Fin r => Repair.project (prependAddress r σ) x ⟨i.val,by omega⟩) = a := by
      funext i
      simp [prependAddress,Repair.project,a,i.isLt]
    have hu : (fun i : Fin q => Repair.project (prependAddress r σ) x ⟨r+i.val,by omega⟩) =
        Repair.project σ u := by
      funext i
      have hei : (⟨r+i.val-r,by omega⟩ : Fin q) = i := Fin.ext (Nat.add_sub_cancel_left _ _)
      simp only [Repair.project,prependAddress,show ¬r+i.val<r by omega,↓reduceDIte]
      rw [hei]
      cases σ i <;> rfl
    unfold selector
    rw [ha,hu,read]
  rwa [he] at h

private theorem image_nodup {α β : Type} (f : α → β) (hinj : ∀ a b, f a=f b → a=b)
    (xs : List α) (hx : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hx
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hx.2⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact hx.1 ((hinj b a he) ▸ hb)

/-- The count applies to all unrestricted circuits at the target arity, for any
duplicate-free list of distinct address assignments, including permutations. -/
theorem cheap_order_count {q r m s : Nat} (payload : Fin m → Table q)
    (distinct : ∀ i j, payload i=payload j → i=j) (orders : List (Input r → Fin m))
    (hn : orders.Nodup) :
    (orders.filter (fun a => decideMCSP (r+q) s (selector payload a))).length ≤
      circuitCountBound (r+q) s := by
  let good := orders.filter (fun a => decideMCSP (r+q) s (selector payload a))
  have hsmall : ∀ f ∈ good.map (selector payload), Circuit.SizeLe f s := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact (decideMCSP_eq_true_iff ..).mp (List.mem_filter.mp ha).2
  have hcard := card_sizeLe_funcs_le _ (image_nodup _ (order_injective payload distinct)
    good (hn.filter _)) hsmall
  simpa only [List.length_map] using hcard

private theorem common_wire {q m g : Nat} (c : MultiCircuit q m g) (i j : Fin m)
    (x : Input q) (w : Fin (q+g)) : (c.component i).evalWire x w = (c.component j).evalWire x w := by
  by_cases ht : w.val<q
  · exact ((c.component i).evalWire_input x ⟨w.val,ht⟩).trans
      ((c.component j).evalWire_input x ⟨w.val,ht⟩).symm
  · let k : Fin g := ⟨w.val-q,by omega⟩
    have he : w=⟨q+k.val,by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [he, Circuit.evalWire_gate, Circuit.evalWire_gate]
    change (c.gates k).op.eval
      ((c.component i).evalWire x (Circuit.castWire k.isLt (c.gates k).lhs))
      ((c.component i).evalWire x (Circuit.castWire k.isLt (c.gates k).rhs)) = _
    rw [common_wire c i j x (Circuit.castWire k.isLt (c.gates k).lhs),
      common_wire c i j x (Circuit.castWire k.isLt (c.gates k).rhs)]
    rfl
termination_by w.val
decreasing_by
  · have := (c.gates k).lhs.isLt; dsimp only [k,Circuit.castWire] at *; omega
  · have := (c.gates k).rhs.isLt; dsimp only [k,Circuit.castWire] at *; omega

/-- Different nontrivial output functions, even after identifying complementary
functions, require different gate wires in an unrestricted shared-gate circuit. -/
theorem named_output_floor {q m s : Nat} (f : TotalTable q m)
    (nonfree : ∀ i, ¬ Circuit.SizeLe (fun x => f x i) 0)
    (separate : ∀ i j neg, (∀ x, f x i = Op2.applyNeg neg (f x j)) → i=j)
    (hs : Partial.SizeLe (total f) s) : m≤s := by
  classical
  obtain ⟨g,hg,c,hc⟩ := hs
  have evals (i : Fin m) (x : Input q) : (c.component i).eval x = f x i := hc x i _ rfl
  have repr (i : Fin m) : ∃ k : Fin g, ∃ neg : Bool, ∀ x, f x i = Op2.applyNeg neg
      ((c.component i).evalWire x ⟨q+k.val,by omega⟩) := by
    cases he : c.outputs i with
    | const b =>
      exfalso
      apply nonfree i
      refine ⟨0, Nat.zero_le _, ⟨fun k => Fin.elim0 k,.const b⟩, fun x => ?_⟩
      simpa only [Circuit.eval, MultiCircuit.component, he] using evals i x
    | wire w neg =>
      by_cases hw : w.val<q
      · exfalso
        apply nonfree i
        let d : Circuit q 0 := ⟨fun k => Fin.elim0 k,.wire ⟨w.val,by omega⟩ neg⟩
        refine ⟨0,Nat.zero_le _,d,fun x => ?_⟩
        have h := evals i x
        change (match c.outputs i with
          | .const b => b
          | .wire u n => Op2.applyNeg n ((c.component i).evalWire x u)) = f x i at h
        rw [he] at h
        change Op2.applyNeg neg ((c.component i).evalWire x w) = _ at h
        have hw' : (c.component i).evalWire x w = x ⟨w.val,hw⟩ :=
          (c.component i).evalWire_input x ⟨w.val,hw⟩
        change Op2.applyNeg neg (d.evalWire x ⟨w.val,by omega⟩) = _
        rw [hw'] at h
        rw [Circuit.evalWire_input d x ⟨w.val,hw⟩]
        exact h
      · let k : Fin g := ⟨w.val-q, by omega⟩
        refine ⟨k,neg,fun x => ?_⟩
        have hw' : w = ⟨q+k.val,by omega⟩ := Fin.ext (by dsimp [k]; omega)
        have h := (evals i x).symm
        change _ = (match c.outputs i with
          | .const b => b
          | .wire u n => Op2.applyNeg n ((c.component i).evalWire x u)) at h
        rw [he, hw'] at h
        exact h
  let wire := fun i => Classical.choose (repr i)
  let sign := fun i => Classical.choose (Classical.choose_spec (repr i))
  have reads i x : f x i = Op2.applyNeg (sign i)
      ((c.component i).evalWire x ⟨q+(wire i).val,by omega⟩) :=
    Classical.choose_spec (Classical.choose_spec (repr i)) x
  have inject : ∀ i j, wire i=wire j → i=j := by
    intro i j he
    apply separate i j (sign i ^^ sign j)
    intro x
    let toWire (k : Fin g) : Fin (q+g) := ⟨q+k.val,by omega⟩
    have hw : toWire (wire i) = toWire (wire j) := congrArg toWire he
    rw [reads i x, reads j x]
    change Op2.applyNeg (sign i) ((c.component i).evalWire x (toWire (wire i))) =
      Op2.applyNeg (sign i ^^ sign j) (Op2.applyNeg (sign j)
        ((c.component j).evalWire x (toWire (wire j))))
    rw [hw, common_wire c i j]
    cases sign i <;> cases sign j <;> simp [Op2.applyNeg]
  have hn := image_nodup wire inject (List.finRange m) (List.nodup_finRange m)
  have hlen := nodup_length_le_of_cover' id ((List.finRange m).map wire) (List.finRange g) hn
    (fun a _ => ⟨a,List.mem_finRange a,rfl⟩)
  simp only [List.length_map,List.length_finRange] at hlen
  omega

end McspLean.ScalarIndex
