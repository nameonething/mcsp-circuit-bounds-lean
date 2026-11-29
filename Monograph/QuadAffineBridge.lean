import McspLean.WeightedQuadElim

/-!
# Quadratic equations for affine parity checks

Two affine checks can be imposed by one quadratic Boolean OR. For an injective
chart with supplied affine checks defining its image, the packed system has the
exact image cardinality. This transports quadratic extraction to nonconstancy
on that chart throughout the open Hamming ball.
-/

namespace McspLean.QuadAffineBridge

def pack {n : Nat} : List (AffForm n) → List (QuadPoly n)
  | [] => []
  | [a] => [QuadPoly.ofAff a]
  | a :: b :: rest => QuadPoly.ofOp2Aff Op2.orOp a b :: pack rest

theorem pack_length {n : Nat} (rows : List (AffForm n)) :
    (pack rows).length = (rows.length + 1) / 2 := by
  match rows with
  | [] => simp [pack]
  | [_] => simp only [pack, List.length_cons, List.length_nil]
  | _ :: _ :: rest =>
    simp only [pack, List.length_cons, pack_length rest]
    omega

theorem inVariety_pack {n : Nat} (rows : List (AffForm n)) (x : Fin n → Bool) :
    inVariety (pack rows) x = rows.all (fun a => !(a.eval x)) := by
  match rows with
  | [] => rfl
  | [a] => simp [pack, inVariety_cons, QuadPoly.eval_ofAff, inVariety_nil]
  | a :: b :: rest =>
    simp only [pack, inVariety_cons, QuadPoly.eval_ofOp2Aff, inVariety_pack rest x,
      List.all_cons]
    cases a.eval x <;> cases b.eval x <;> rfl

/-- The input for the finite-dimensional basis-extension argument in the note
is an injective affine chart. Its output is a list of defining affine checks. -/
def DefinesImage {d n : Nat} (rows : List (AffForm n)) (φ : AffineEmb d n) : Prop :=
  ∀ x, rows.all (fun a => !(a.eval x)) = true ↔ ∃ y, φ.eval y = x

theorem varCard_pack_of_definesImage {d n : Nat} {rows : List (AffForm n)}
    {φ : AffineEmb d n} (himage : DefinesImage rows φ) :
    varCard (pack rows) = 2 ^ d := by
  classical
  let img := (allAssignments d).map φ.eval
  have hndImg : img.Nodup :=
    List.pairwise_map.mpr ((nodup_allAssignments d).imp
      (fun hxy heq => hxy (φ.inj _ _ heq)))
  have hndPoints : (varPoints (pack rows)).Nodup :=
    List.Pairwise.filter _ (nodup_allAssignments n)
  have hsame : ∀ x, x ∈ varPoints (pack rows) ↔ x ∈ img := by
    intro x
    simp only [varPoints, List.mem_filter, mem_allAssignments, true_and, inVariety_pack,
      himage x, img, List.mem_map]
  have hlen := filter_length_eq_of_nodup_equiv (fun _ => true)
    (varPoints (pack rows)) img hndPoints hndImg hsame
  have hall (xs : List (Fin n → Bool)) : xs.filter (fun _ => true) = xs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [hall, hall] at hlen
  simpa [varCard, img, allAssignments_length] using hlen

theorem nonConst_of_extractor_of_definesImage {d n K s b : Nat}
    {h f : (Fin n → Bool) → Bool} {φ : AffineEmb d n} {rows : List (AffForm n)}
    (hE : QuadExtractor K s b h) (hdist : funcHammingDist f h < b)
    (himage : DefinesImage rows φ) (hrows : rows.length ≤ 2 * K) (hs : s ≤ 2 ^ d) :
    NonConst (fun y => f (φ.eval y)) := by
  have hlen : (pack rows).length ≤ K := by rw [pack_length]; omega
  have hcard : s ≤ varCard (pack rows) := by rw [varCard_pack_of_definesImage himage]; exact hs
  obtain ⟨x, z, hx, hz, hne⟩ := quadDisperser_of_hammingDist_lt hE hdist (pack rows) hlen hcard
  obtain ⟨u, rfl⟩ := (himage x).mp ((inVariety_pack rows x).symm ▸ hx)
  obtain ⟨v, rfl⟩ := (himage z).mp ((inVariety_pack rows z).symm ▸ hz)
  exact ⟨u, v, hne⟩

end McspLean.QuadAffineBridge
