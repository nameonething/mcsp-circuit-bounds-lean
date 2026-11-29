[Contents](../README.md) · [Verification ledger](../verification.md) · [All source pages](../README.md#embedded-sources-and-certificates)

# Embedded sources: The rank-two Lean patch

**`ranklean/`**

- [`ranklean/Audit.lean`](#src-ranklean-audit-lean)
- [`ranklean/LICENSE`](#src-ranklean-license)
- [`ranklean/PolarIdentity.lean`](#src-ranklean-polaridentity-lean)
- [`ranklean/head-audit.txt`](#src-ranklean-head-audit-txt)
- [`ranklean/rank-two.patch`](#src-ranklean-rank-two-patch)
- [`ranklean/replay_rank_two.py`](#src-ranklean-replay-rank-two-py)

<a id="src-ranklean-audit-lean"></a>

<details>
<summary>ranklean/Audit.lean</summary>

<!-- master-source ranklean/Audit.lean 11bbe32c09a48fb28c737fbf563dd725c56d083e104e16cda25dcb0080b4d3a9 -->
~~~~~~~lean
import McspLean.WeightedQuadElim

#check McspLean.minimalSC_goodBranch
#check McspLean.theorem_quad_disperser_305n_log
#check McspLean.RankTwo.minimalSC_goodBranch
#check McspLean.RankTwo.weighted_quad_elim_bound
#check McspLean.RankTwo.theorem_quad_disperser_305n_log
#check McspLean.RankTwo.quad_extractor_hamming_ball_305n
#print axioms McspLean.QuadPoly.RankAtMostTwo.ofGate
#print axioms McspLean.RankTwo.minimalSC_goodBranch
#print axioms McspLean.RankTwo.weighted_quad_elim_bound
#print axioms McspLean.RankTwo.theorem_quad_disperser_305n_log
#print axioms McspLean.RankTwo.quad_extractor_hamming_ball_305n
~~~~~~~

</details>

<a id="src-ranklean-license"></a>

<details>
<summary>ranklean/LICENSE</summary>

<!-- master-source ranklean/LICENSE 98eb304dbe7f538d7e38dcb11bbe6c1e667031d319ad14ff68c3a042e33d54a8 -->
~~~~~~~text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind) by name to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by or on behalf of the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall include the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms and conditions of any separate license agreement you may
      have executed with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS, WITHOUT
      WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied,
      including, without limitation, any warranties or conditions of
      TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or distributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 nameonething

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
~~~~~~~

</details>

<a id="src-ranklean-polaridentity-lean"></a>

<details>
<summary>ranklean/PolarIdentity.lean</summary>

<!-- master-source ranklean/PolarIdentity.lean f061d48fd8e3c3b96fbe6e49135b78399deb30cf0f2619b18f010cf12bbca611 -->
~~~~~~~lean
import McspLean.WeightedQuadElim

namespace McspLean.RankTwo

def addPoint {n : Nat} (x u : Fin n → Bool) : Fin n → Bool := fun i => x i ^^ u i

private theorem affTranslate {n : Nat} (a : AffForm n) (x u : Fin n → Bool) :
    a.eval (addPoint x u) = (a.eval x ^^ xorMask a.mask u) := by
  unfold addPoint AffForm.eval
  rw [xorMask_xor_input]
  cases a.bias <;> cases xorMask a.mask x <;> cases xorMask a.mask u <;> rfl

private theorem boolMixedDifference :
    ∀ a b c au bu cu av bv cv : Bool,
      (((((a && b) ^^ c) ^^ (((a ^^ au) && (b ^^ bu)) ^^ (c ^^ cu))) ^^
        (((a ^^ av) && (b ^^ bv)) ^^ (c ^^ cv))) ^^
        ((((a ^^ au) ^^ av) && ((b ^^ bu) ^^ bv)) ^^ ((c ^^ cu) ^^ cv))) =
          ((au && bv) ^^ (av && bu)) := by decide

/-- Every second difference has the two-factor alternating form, independent of base point. -/
theorem polarIdentity {n : Nat} {p : QuadPoly n} (hp : p.RankAtMostTwo) :
    ∃ A B : Fin n → Bool, ∀ x u v,
      (((p.eval x ^^ p.eval (addPoint x u)) ^^ p.eval (addPoint x v)) ^^
        p.eval (addPoint (addPoint x u) v)) =
      ((xorMask A u && xorMask B v) ^^ (xorMask A v && xorMask B u)) := by
  obtain ⟨a, b, c, h⟩ := hp
  refine ⟨a.mask, b.mask, fun x u v => ?_⟩
  simp only [h, affTranslate]
  exact boolMixedDifference _ _ _ _ _ _ _ _ _

end McspLean.RankTwo

#print axioms McspLean.RankTwo.polarIdentity
~~~~~~~

</details>

<a id="src-ranklean-head-audit-txt"></a>

<details>
<summary>ranklean/head-audit.txt</summary>

<!-- master-source ranklean/head-audit.txt f122f264b45f80e9af782c0138bfdcb08953a1060635d17ff6b3bc61d1230452 -->
~~~~~~~text
Public commit 1c384431ff03f7da04b871dcadd7f33128e42f59
Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
All nine pinned source digests match. Patch applied to a fresh copy.
Compiled McspLean.B2Circuit.
Compiled McspLean.AffinePairTest.
Compiled McspLean.AffineMaps.
Compiled McspLean.AffineGateElim.
Compiled McspLean.LevinHardness.
Compiled McspLean.FiniteR0Impossibility.
Compiled McspLean.CircuitCounting.
Compiled McspLean.ParamSpaceElim.
Compiled McspLean.WeightedQuadElim.
McspLean.minimalSC_goodBranch {n M gL gA : Nat} {ps : List (McspLean.QuadPoly n)} {f : (Fin n → Bool) → Bool}
  {sc : McspLean.SemiCircuit n M gL gA} (hM : McspLean.SemiCircuit.MinimalSC ps f M gL gA sc) :
  McspLean.GoodBranch ps f sc.pot
McspLean.theorem_quad_disperser_305n_log {n K s t g : Nat} {f : (Fin n → Bool) → Bool}
  (hD : McspLean.QuadDisperser K s f) (hK : 102 * n + 50 ≤ 50 * K) (hs : 1 ≤ s) (ht : 4 * s ≤ 2 ^ t)
  (c : McspLean.Circuit n g) (hcomp : c.Computes f) : 61 * n ≤ 20 * g + 102 * t
McspLean.RankTwo.minimalSC_goodBranch {n M gL gA : Nat} {ps : List (McspLean.QuadPoly n)} {f : (Fin n → Bool) → Bool}
  {sc : McspLean.SemiCircuit n M gL gA} (hM : McspLean.SemiCircuit.MinimalSC ps f M gL gA sc) :
  McspLean.RankTwo.GoodBranch ps f sc.pot
McspLean.RankTwo.weighted_quad_elim_bound {n K s : Nat} {f : (Fin n → Bool) → Bool}
  (hD : McspLean.RankTwo.QuadDisperser K s f) (hs : 1 ≤ s) (Φ : Nat) (ps : List (McspLean.QuadPoly n)) (M gL gA : Nat)
  (sc : McspLean.SemiCircuit n M gL gA) :
  McspLean.RankTwo.Admissible ps →
    sc.ValidOn ps f → sc.pot ≤ Φ → 50 * ps.length + Φ + 50 ≤ 50 * K → McspLean.varCard ps ^ 102 ≤ (4 * s) ^ 102 * 2 ^ Φ
McspLean.RankTwo.theorem_quad_disperser_305n_log {n K s t g : Nat} {f : (Fin n → Bool) → Bool}
  (hD : McspLean.RankTwo.QuadDisperser K s f) (hK : 102 * n + 50 ≤ 50 * K) (hs : 1 ≤ s) (ht : 4 * s ≤ 2 ^ t)
  (c : McspLean.Circuit n g) (hcomp : c.Computes f) : 61 * n ≤ 20 * g + 102 * t
McspLean.RankTwo.quad_extractor_hamming_ball_305n {n K s b t : Nat} {f h : (Fin n → Bool) → Bool}
  (hE : McspLean.RankTwo.QuadExtractor K s b h) (hdist : McspLean.funcHammingDist f h < b) (hK : 102 * n + 50 ≤ 50 * K)
  (hs : 1 ≤ s) (ht : 4 * s ≤ 2 ^ t) : McspLean.Circuit.SizeGe f ((61 * n - 102 * t + 19) / 20)
'McspLean.QuadPoly.RankAtMostTwo.ofGate' depends on axioms: [propext, Quot.sound]
'McspLean.RankTwo.minimalSC_goodBranch' depends on axioms: [propext, Classical.choice, Quot.sound]
'McspLean.RankTwo.weighted_quad_elim_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'McspLean.RankTwo.theorem_quad_disperser_305n_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'McspLean.RankTwo.quad_extractor_hamming_ball_305n' depends on axioms: [propext, Classical.choice, Quot.sound]
Source-only build and axiom audit passed in 132.2 seconds.

Standalone semantic polar identity checked against the same patched source digest:
'McspLean.RankTwo.polarIdentity' depends on axioms: [propext, Quot.sound]
~~~~~~~

</details>

<a id="src-ranklean-rank-two-patch"></a>

<details>
<summary>ranklean/rank-two.patch</summary>

<!-- master-source ranklean/rank-two.patch 5ca4bfb84ad55415c6918232cc26ed19ae4b1013b4932be5d17a172262db2098 -->
~~~~~~~diff
--- a/McspLean/WeightedQuadElim.lean
+++ b/McspLean/WeightedQuadElim.lean
@@ -16165,4 +16165,2887 @@
   exact ⟨h, fun f hdist =>
     quad_extractor_hamming_ball_305n hE hdist hK (extractorThreshold_pos (by omega) j) ht⟩
 
+/-- The evaluated quadratic is an affine term plus one product of affine terms. -/
+def QuadPoly.RankAtMostTwo {n : Nat} (p : QuadPoly n) : Prop :=
+  ∃ a b c : AffForm n, ∀ x, p.eval x = ((a.eval x && b.eval x) ^^ c.eval x)
+
+namespace QuadPoly.RankAtMostTwo
+
+theorem ofAff {n : Nat} (a : AffForm n) : (QuadPoly.ofAff a).RankAtMostTwo := by
+  exact ⟨AffForm.const false, AffForm.const false, a, fun x => by
+    simp [QuadPoly.eval_ofAff]⟩
+
+theorem flip {n : Nat} {p : QuadPoly n} (hp : p.RankAtMostTwo) : p.not.RankAtMostTwo := by
+  obtain ⟨a, b, c, h⟩ := hp
+  refine ⟨a, b, c.xorForm (AffForm.const false) true, fun x => ?_⟩
+  rw [QuadPoly.eval_not, h, AffForm.eval_xorForm, AffForm.eval_const]
+  cases a.eval x <;> cases b.eval x <;> cases c.eval x <;> rfl
+
+theorem ofGate {n : Nat} (op : Op2) (a b : AffForm n) : (QuadPoly.ofOp2Aff op a b).RankAtMostTwo := by
+  let c1 := op.f00 ^^ op.f10
+  let c2 := op.f00 ^^ op.f01
+  let c3 := (op.f00 ^^ op.f01) ^^ (op.f10 ^^ op.f11)
+  let sel (bit : Bool) (z : AffForm n) := if bit then z else AffForm.const false
+  refine ⟨sel c3 a, b, (sel c1 a).xorForm (sel c2 b) op.f00, fun x => ?_⟩
+  rw [QuadPoly.eval_ofOp2Aff, AffForm.eval_xorForm]
+  rcases op with ⟨e00, e01, e10, e11⟩
+  cases e00 <;> cases e01 <;> cases e10 <;> cases e11 <;>
+    simp only [c1, c2, c3, sel, Bool.xor_false, Bool.false_xor, Bool.true_xor, Bool.xor_true,
+      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, AffForm.eval_const] <;>
+    cases a.eval x <;> cases b.eval x <;> rfl
+
+theorem xorWireConst {n : Nat} {p : QuadPoly n} (hp : p.RankAtMostTwo) (z : AffForm n) (v : Bool) :
+    (p.xor ((QuadPoly.ofAff z).xor (QuadPoly.const v))).RankAtMostTwo := by
+  obtain ⟨a, b, c, h⟩ := hp
+  refine ⟨a, b, c.xorForm z v, fun x => ?_⟩
+  rw [QuadPoly.eval_xor, QuadPoly.eval_xor, QuadPoly.eval_ofAff, QuadPoly.eval_const, h,
+    AffForm.eval_xorForm]
+  cases a.eval x <;> cases b.eval x <;> cases c.eval x <;> cases z.eval x <;> cases v <;> rfl
+
+theorem signed {n : Nat} {p : QuadPoly n} (hp : p.RankAtMostTwo) (sign : Bool) :
+    (if sign then p.not else p).RankAtMostTwo := by
+  cases sign
+  · exact hp
+  · exact hp.flip
+
+end QuadPoly.RankAtMostTwo
+
+namespace RankTwo
+
+/-- Every equation in this leaf has affine-plus-one-product semantics. -/
+def Admissible {n : Nat} (ps : List (QuadPoly n)) : Prop := ∀ p ∈ ps, p.RankAtMostTwo
+
+theorem Admissible.cons {n : Nat} {ps : List (QuadPoly n)} {p : QuadPoly n}
+    (hp : p.RankAtMostTwo) (h : Admissible ps) : Admissible (p :: ps) := by
+  intro q hq
+  rcases List.mem_cons.mp hq with he | hm
+  · exact he ▸ hp
+  · exact h q hm
+
+def QuadDisperser {n : Nat} (K s : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
+  ∀ (ps : List (QuadPoly n)), Admissible ps → ps.length ≤ K → s ≤ varCard ps →
+    ∃ x y : Fin n → Bool, inVariety ps x = true ∧ inVariety ps y = true ∧ f x ≠ f y
+
+theorem quadDisperser_varCard_lt_of_const {n K s : Nat} {f : (Fin n → Bool) → Bool}
+    (hD : QuadDisperser K s f) (ps : List (QuadPoly n)) (hrank : Admissible ps) (hlen : ps.length ≤ K)
+    (b : Bool) (hconst : ∀ x, inVariety ps x = true → f x = b) :
+    varCard ps ≤ s := by
+  refine Classical.byContradiction (fun hgt => ?_)
+  have hge : s ≤ varCard ps := by omega
+  rcases hD ps hrank hlen hge with ⟨x, y, hx, hy, hne⟩
+  exact hne ((hconst x hx).trans (hconst y hy).symm)
+
+def QuadExtractor {n : Nat} (K s b : Nat) (h : (Fin n → Bool) → Bool) : Prop :=
+  ∀ (ps : List (QuadPoly n)), Admissible ps → ps.length ≤ K → s ≤ varCard ps →
+    b ≤ ((varPoints ps).filter (fun x => h x == false)).length ∧
+    b ≤ ((varPoints ps).filter (fun x => h x == true)).length
+
+theorem quadDisperser_of_hammingDist_lt {n K s b : Nat} {f h : (Fin n → Bool) → Bool}
+    (hE : QuadExtractor K s b h) (hdist : funcHammingDist f h < b) :
+    QuadDisperser K s f := by
+  intro ps hrank hlen hcard
+  have ⟨hb0, hb1⟩ := hE ps hrank hlen hcard
+  have hsub : ∀ val : Bool,
+      ((varPoints ps).filter (fun x => h x == val)).length ≤
+      ((varPoints ps).filter (fun x => f x == val)).length + funcHammingDist f h := by
+    intro val
+    have hsplit : ∀ l : List (Fin n → Bool),
+        (l.filter (fun x => inVariety ps x && (h x == val))).length ≤
+        (l.filter (fun x => inVariety ps x && (f x == val))).length +
+        (l.filter (fun x => f x != h x)).length := by
+      intro l
+      induction l with
+      | nil => simp
+      | cons a tl ih =>
+        simp only [List.filter_cons]
+        by_cases hv : inVariety ps a = true
+        · by_cases hh : h a = val
+          · by_cases hf : f a = val
+            · have hne : (f a != h a) = false := by rw [hf, hh]; simp
+              rw [hne]
+              simp only [hv, hh, hf, beq_self_eq_true, Bool.and_true, Bool.false_eq_true,
+                ↓reduceIte, List.length_cons]
+              omega
+            · have hfb : (f a == val) = false := beq_false_of_ne hf
+              have hne : (f a != h a) = true := by
+                rw [hh]; simp only [bne_iff_ne]; exact hf
+              rw [hne]
+              simp only [hv, hh, hfb, beq_self_eq_true, Bool.and_true, Bool.and_false,
+                Bool.false_eq_true, ↓reduceIte, List.length_cons]
+              omega
+          · have hhb : (h a == val) = false := beq_false_of_ne hh
+            simp only [hv, hhb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
+            cases (f a == val) <;> cases (f a != h a) <;> simp <;> omega
+        · have hvf : inVariety ps a = false := Bool.eq_false_iff.mpr hv
+          simp only [hvf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
+          cases (f a != h a) <;> simp <;> omega
+    have h1 : ∀ p : (Fin n → Bool) → Bool,
+        ((varPoints ps).filter p).length =
+        ((allAssignments n).filter (fun x => inVariety ps x && p x)).length := by
+      intro p
+      unfold varPoints
+      rw [List.filter_filter]
+      have hcomm : (fun a => p a && inVariety ps a) = (fun a => inVariety ps a && p a) :=
+        funext (fun a => Bool.and_comm (p a) (inVariety ps a))
+      rw [hcomm]
+    rw [h1, h1]
+    exact hsplit (allAssignments n)
+  have hf0 : 0 < ((varPoints ps).filter (fun x => f x == false)).length := by
+    have := hsub false; omega
+  have hf1 : 0 < ((varPoints ps).filter (fun x => f x == true)).length := by
+    have := hsub true; omega
+  have hex_mem : ∀ (l : List (Fin n → Bool)), 0 < l.length → ∃ x, x ∈ l := by
+    intro l hl; cases l with | nil => simp at hl | cons a _ => exact ⟨a, List.mem_cons_self⟩
+  rcases hex_mem _ hf0 with ⟨x, hx⟩
+  rcases hex_mem _ hf1 with ⟨y, hy⟩
+  rw [List.mem_filter] at hx hy
+  unfold varPoints at hx hy
+  rw [List.mem_filter] at hx hy
+  have hfx : f x = false := by simpa using hx.2
+  have hfy : f y = true := by simpa using hy.2
+  exact ⟨x, y, hx.1.2, hy.1.2, by rw [hfx, hfy]; decide⟩
+
+def GoodBranch {n : Nat} (ps : List (QuadPoly n)) (f : (Fin n → Bool) → Bool) (Φ : Nat) : Prop :=
+  (∃ b : Bool, ∀ x, inVariety ps x = true → f x = b) ∨
+  ∃ (p : QuadPoly n) (d0 d1 : Nat),
+    p.RankAtMostTwo ∧ 50 ≤ d0 ∧ 50 ≤ d1 ∧
+    (∃ p0 q0 Q0 : Nat, 0 < p0 ∧ 0 < q0 ∧ p0 + q0 = Q0 ∧
+      Q0 ^ 102 ≤ p0 ^ 102 * 2 ^ d0 ∧ Q0 ^ 102 ≤ q0 ^ 102 * 2 ^ d1) ∧
+    BranchResult (p :: ps) f Φ d0 ∧
+    BranchResult (p.not :: ps) f Φ d1
+
+private theorem goodBranch_mk {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ d0 d1 : Nat} (p0 q0 Q0 : Nat) (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h50 : 50 ≤ d0) (h51 : 50 ≤ d1)
+    (hp0 : 0 < p0) (hq0 : 0 < q0) (hsum : p0 + q0 = Q0)
+    (hc0 : Q0 ^ 102 ≤ p0 ^ 102 * 2 ^ d0) (hc1 : Q0 ^ 102 ≤ q0 ^ 102 * 2 ^ d1)
+    (h0 : BranchResult (p :: ps) f Φ d0) (h1 : BranchResult (p.not :: ps) f Φ d1) :
+    GoodBranch ps f Φ :=
+  Or.inr ⟨p, d0, d1, hrank, h50, h51, ⟨p0, q0, Q0, hp0, hq0, hsum, hc0, hc1⟩, h0, h1⟩
+
+private theorem goodBranch_mk_swap {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ d0 d1 : Nat} (p0 q0 Q0 : Nat) (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h50 : 50 ≤ d0) (h51 : 50 ≤ d1)
+    (hp0 : 0 < p0) (hq0 : 0 < q0) (hsum : p0 + q0 = Q0)
+    (hc0 : Q0 ^ 102 ≤ p0 ^ 102 * 2 ^ d0) (hc1 : Q0 ^ 102 ≤ q0 ^ 102 * 2 ^ d1)
+    (h0 : BranchResult (p :: ps) f Φ d1) (h1 : BranchResult (p.not :: ps) f Φ d0) :
+    GoodBranch ps f Φ :=
+  Or.inr ⟨p.not, d0, d1, hrank.flip, h50, h51, ⟨p0, q0, Q0, hp0, hq0, hsum, hc0, hc1⟩, h1, branchResult_not_not h0⟩
+
+private theorem goodBranch_102_102 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 102) (h1 : BranchResult (p.not :: ps) f Φ 102) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk 1 1 2 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_102_102 kraft_cert_102_102 h0 h1
+
+private theorem goodBranch_60_162 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 60) (h1 : BranchResult (p.not :: ps) f Φ 162) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk 2 1 3 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_60_162_a kraft_cert_60_162_b h0 h1
+
+private theorem goodBranch_162_60 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 162) (h1 : BranchResult (p.not :: ps) f Φ 60) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk_swap 2 1 3 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_60_162_a kraft_cert_60_162_b h0 h1
+
+private theorem goodBranch_50_193 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 50) (h1 : BranchResult (p.not :: ps) f Φ 193) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk 5 2 7 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_50_193_a kraft_cert_50_193_b h0 h1
+
+private theorem goodBranch_152_91 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 152) (h1 : BranchResult (p.not :: ps) f Φ 91) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk 2 3 5 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_152_91_a kraft_cert_152_91_b h0 h1
+
+private theorem goodBranch_91_132 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 91) (h1 : BranchResult (p.not :: ps) f Φ 132) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk 4 3 7 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_91_132_a kraft_cert_91_132_b h0 h1
+
+private theorem goodBranch_132_91 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 132) (h1 : BranchResult (p.not :: ps) f Φ 91) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk_swap 4 3 7 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_91_132_a kraft_cert_91_132_b h0 h1
+
+private theorem goodBranch_91_122 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 91) (h1 : BranchResult (p.not :: ps) f Φ 122) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk 5 4 9 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_91_122_a kraft_cert_91_122_b h0 h1
+
+private theorem goodBranch_81_132 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 81) (h1 : BranchResult (p.not :: ps) f Φ 132) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk 7 5 12 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_81_132_a kraft_cert_81_132_b h0 h1
+
+private theorem goodBranch_111_101 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 111) (h1 : BranchResult (p.not :: ps) f Φ 101) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk 8 9 17 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_111_101_a kraft_cert_111_101_b h0 h1
+
+private theorem goodBranch_101_111 {n : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {Φ : Nat} (p : QuadPoly n) (hrank : p.RankAtMostTwo)
+    (h0 : BranchResult (p :: ps) f Φ 101) (h1 : BranchResult (p.not :: ps) f Φ 111) :
+    GoodBranch ps f Φ :=
+  goodBranch_mk_swap 8 9 17 p hrank (by omega) (by omega) (by omega) (by omega) rfl kraft_cert_111_101_a kraft_cert_111_101_b h0 h1
+
+theorem sharedHe_z_branch {n M gL gA : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {sc : SemiCircuit n M gL gA} (hM : SemiCircuit.MinimalSC ps f M gL gA sc)
+    (hRegB : ∀ k : Fin gA, (hl : (sc.core.gates k).lhs.val < M) → (hr : (sc.core.gates k).rhs.val < M) →
+      sc.isMle1 ⟨(sc.core.gates k).lhs.val, hl⟩ = false ∧
+      sc.isMle1 ⟨(sc.core.gates k).rhs.val, hr⟩ = false)
+    (k0 : Fin gA) (l r : Fin M) (hlr : l ≠ r)
+    (hl0 : (sc.core.gates k0).lhs.val = l.val) (hr0 : (sc.core.gates k0).rhs.val = r.val)
+    (j0 : Fin gL) (hjl : (sc.es j0).has l = true) (hjr : (sc.es j0).has r = true) :
+    GoodBranch ps f sc.pot := by
+  have hsp := LinGate.thirdWire_spec (sc.es j0) l r hlr hjl hjr
+  let z : Fin M := (sc.es j0).thirdWire l r
+  have hzl : z ≠ l := hsp.1
+  have hzr : z ≠ r := hsp.2.1
+  have hjz : (sc.es j0).has z = true := hsp.2.2.1
+  have hdz_pos : 1 ≤ degL sc.es z := (degL_pos_iff sc.es z).mpr ⟨j0, hjz⟩
+  have hz_not_m1 : sc.isMle1 z = false := by
+    unfold SemiCircuit.isMle1
+    have hne : (degL sc.es z == 0) = false := beq_false_of_ne (by omega)
+    simp [hne]
+  let pz := QuadPoly.ofAff (sc.wires z)
+  by_cases hzout : sc.core.isOutWire_bool ⟨z.val, by omega⟩ = true
+  · -- `z` is the output wire! Both `z = false` and `z = true` make `f` constant!
+    have hconst_side : ∀ (cv : Bool), BranchResult (QuadPoly.ofAff ((sc.wires z).addConst cv) :: ps) f sc.pot 102 := by
+      intro cv; left
+      unfold Circuit.isOutWire_bool at hzout
+      cases hco : sc.core.out with
+      | const b => exact ⟨b, fun x hx => by rw [← hM.valid.2 x (inVariety_cons_iff _ _ x |>.mp hx).2]; unfold Circuit.eval; rw [hco]⟩
+      | wire ow neg =>
+        rw [hco] at hzout; have how : ow.val = z.val := beq_iff_eq.mp hzout
+        refine ⟨Op2.applyNeg neg cv, fun x hx => ?_⟩
+        have ⟨h0, hps⟩ := (inVariety_cons_iff _ _ x).mp hx
+        rw [QuadPoly.eval_ofAff, AffForm.eval_addConst] at h0
+        have hzv : (sc.wires z).eval x = cv := by cases h : (sc.wires z).eval x <;> cases cv <;> simp [h] at h0 ⊢
+        rw [← hM.valid.2 x hps]; unfold Circuit.eval; rw [hco]; dsimp only
+        rw [Circuit.evalWire_input_of_lt _ _ ow (by omega)]
+        have : (⟨ow.val, by omega⟩ : Fin M) = z := Fin.ext how
+        rw [this, hzv]
+    have h0 : BranchResult (pz :: ps) f sc.pot 102 := by
+      have h := hconst_side false
+      have heq : QuadPoly.ofAff ((sc.wires z).addConst false) = pz := by
+        dsimp only [pz]; congr 1; rcases sc.wires z with ⟨m, b⟩; unfold AffForm.addConst; simp
+      rw [heq] at h; exact h
+    have h1 : BranchResult (pz.not :: ps) f sc.pot 102 := by
+      have h := hconst_side true
+      have heq : QuadPoly.ofAff ((sc.wires z).addConst true) = pz.not := by
+        dsimp only [pz]; rcases sc.wires z with ⟨m, b⟩; unfold QuadPoly.ofAff QuadPoly.not AffForm.addConst; simp
+      rw [heq] at h; exact h
+    exact goodBranch_102_102 pz (QuadPoly.RankAtMostTwo.ofAff _) h0 h1
+  · have hz_out_f : sc.core.isOutWire_bool ⟨z.val, by omega⟩ = false := Bool.eq_false_iff.mpr hzout
+    have hdz_fo : 2 ≤ degL sc.es z + sc.core.fanout ⟨z.val, by omega⟩ := by
+      by_cases h1 : degL sc.es z = 1 ∧ sc.core.fanout ⟨z.val, by omega⟩ = 0
+      · exact False.elim (hM.no_deg1_lin_wire z h1.1 h1.2 hz_out_f)
+      · omega
+    have hnl0 : (sc.core.gates k0).op.isNonlinear = true := hM.top_isNonlinear k0 (by omega) (by omega)
+    -- Nonlinear `Op2` diagonal classification: one of `a = b` / `a = !b` is constant, the other is unary!
+    have hdiag : ∀ op : Op2, op.isNonlinear = true →
+        ∃ (d_const c_val neg_u : Bool),
+          (∀ a : Bool, op.eval a (a ^^ d_const) = c_val) ∧
+          (∀ a : Bool, op.eval a (a ^^ !d_const) = Op2.applyNeg neg_u a) := by
+      intro op h; rcases op with ⟨f00, f01, f10, f11⟩
+      cases f00 <;> cases f01 <;> cases f10 <;> cases f11
+      all_goals first
+        | (exfalso; revert h; decide)
+        | (exact ⟨false, false, false, by decide, by decide⟩)
+        | (exact ⟨false, false, true, by decide, by decide⟩)
+        | (exact ⟨false, true, false, by decide, by decide⟩)
+        | (exact ⟨false, true, true, by decide, by decide⟩)
+        | (exact ⟨true, false, false, by decide, by decide⟩)
+        | (exact ⟨true, false, true, by decide, by decide⟩)
+        | (exact ⟨true, true, false, by decide, by decide⟩)
+        | (exact ⟨true, true, true, by decide, by decide⟩)
+    rcases hdiag (sc.core.gates k0).op hnl0 with ⟨d_const, c_val, neg_u, h_dc, h_du⟩
+    -- Note: on `z = cv`, `(sc.es j0).satAt` gives `r = l ^^ ((sc.es j0).bias ^^ cv)`!
+    have hr_rel : ∀ cv x, inVariety (QuadPoly.ofAff ((sc.wires z).addConst cv) :: ps) x = true →
+        (sc.wires r).eval x = ((sc.wires l).eval x ^^ ((sc.es j0).bias ^^ cv)) := by
+      intro cv x hx
+      have ⟨h0, hps⟩ := (inVariety_cons_iff _ _ x).mp hx
+      rw [QuadPoly.eval_ofAff, AffForm.eval_addConst] at h0
+      have hzv : (sc.wires z).eval x = cv := by cases h : (sc.wires z).eval x <;> cases cv <;> simp [h] at h0 ⊢
+      have hsat := hM.valid.1 x hps j0
+      -- `l, r, z` are the 3 distinct wires of `sc.es j0`, so `eval l ^^ eval r ^^ eval z = bias`!
+      have h3 : (((sc.wires l).eval x ^^ (sc.wires r).eval x) ^^ (sc.wires z).eval x) = (sc.es j0).bias := by
+        have hhl := hjl; have hhr := hjr; have hhz := hjz
+        unfold LinGate.has at hhl hhr hhz; unfold LinGate.satAt at hsat
+        simp only [Bool.or_eq_true, beq_iff_eq] at hhl hhr hhz
+        rcases hhl with (hl1 | hl1) | hl1 <;> rcases hhr with (hr1 | hr1) | hr1 <;> rcases hhz with (hz1 | hz1) | hz1
+        all_goals first
+          | (exfalso; exact hlr (hl1.trans hr1.symm))
+          | (exfalso; exact hzl (hz1.trans hl1.symm))
+          | (exfalso; exact hzr (hz1.trans hr1.symm))
+          | (rw [hl1, hr1, hz1]; revert hsat; generalize (sc.wires (sc.es j0).a).eval x = va;
+             generalize (sc.wires (sc.es j0).b).eval x = vb; generalize (sc.wires (sc.es j0).c).eval x = vc;
+             generalize (sc.es j0).bias = vb0; cases va <;> cases vb <;> cases vc <;> cases vb0 <;> decide)
+      rw [hzv] at h3
+      revert h3; generalize (sc.wires l).eval x = vl; generalize (sc.wires r).eval x = vr; generalize (sc.es j0).bias = vb0
+      cases vl <;> cases vr <;> cases vb0 <;> cases cv <;> decide
+    have hk0_eval : ∀ cv x, inVariety (QuadPoly.ofAff ((sc.wires z).addConst cv) :: ps) x = true →
+        sc.core.evalWire (fun u => (sc.wires u).eval x) ⟨M + k0.val, by omega⟩ =
+          (sc.core.gates k0).op.eval ((sc.wires l).eval x) ((sc.wires l).eval x ^^ ((sc.es j0).bias ^^ cv)) := by
+      intro cv x hx
+      rw [Circuit.evalWire_gate]
+      have h1 : sc.core.evalWire (fun u => (sc.wires u).eval x) (Circuit.castWire k0.isLt (sc.core.gates k0).lhs) = (sc.wires l).eval x := by
+        rw [Circuit.evalWire_input_of_lt _ _ _ (by dsimp [Circuit.castWire]; omega)]
+        exact congrArg (fun u => (sc.wires u).eval x) (Fin.ext hl0)
+      have h2 : sc.core.evalWire (fun u => (sc.wires u).eval x) (Circuit.castWire k0.isLt (sc.core.gates k0).rhs) = (sc.wires r).eval x := by
+        rw [Circuit.evalWire_input_of_lt _ _ _ (by dsimp [Circuit.castWire]; omega)]
+        exact congrArg (fun u => (sc.wires u).eval x) (Fin.ext hr0)
+      rw [h1, h2, hr_rel cv x hx]
+    -- Helper: prove drop on `z = cv` (`111` when `bias ^^ cv = d_const`, `101` when `bias ^^ cv = !d_const`)!
+    have hside : ∀ (cv : Bool),
+        BranchResult (QuadPoly.ofAff ((sc.wires z).addConst cv) :: ps) f sc.pot
+          (if ((sc.es j0).bias ^^ cv) == d_const then 111 else 101) := by
+      intro cv
+      let ps' := QuadPoly.ofAff ((sc.wires z).addConst cv) :: ps
+      have hval' : sc.ValidOn ps' f :=
+        ⟨fun x hx j => hM.valid.1 x (inVariety_cons_iff _ _ x |>.mp hx).2 j,
+         fun x hx => hM.valid.2 x (inVariety_cons_iff _ _ x |>.mp hx).2⟩
+      have hconst_z : ∀ x, inVariety ps' x = true → (sc.wires z).eval x = cv := by
+        intro x hx; have h0 := (inVariety_cons_iff _ _ x).mp hx |>.1
+        rw [QuadPoly.eval_ofAff, AffForm.eval_addConst] at h0
+        cases h : (sc.wires z).eval x <;> cases cv <;> simp [h] at h0 ⊢
+      rcases sc.fixConstWire hval' z cv hconst_z (hM.no_const_in_span z) with hcb |
+        ⟨M1, gL1, sc1, emb1, stat1, hval1, hpot1, hinj1, hgate1, hstat1, hsurv1, hchain1, hdeg1, hcon1⟩
+      · exact Or.inl hcb
+      · by_cases hM1_0 : M1 = 0
+        · subst hM1_0; left; refine ⟨sc1.core.eval Fin.elim0, fun x hx => ?_⟩
+          rw [← hval1.2 x hx]; congr 1; funext i; exact Fin.elim0 i
+        · have hm1 : 0 < M1 := Nat.pos_of_ne_zero hM1_0
+          let U1 : Fin M1 → Bool := fun i => sc.isMle1 (emb1 i) && (emb1 i != z)
+          have hU1_m1 : ∀ i : Fin M1, U1 i = true → sc1.isMle1 i = true := by
+            intro i hi
+            have ⟨hm, hne⟩ : sc.isMle1 (emb1 i) = true ∧ emb1 i ≠ z := by
+              dsimp only [U1] at hi; simp [Bool.and_eq_true, bne_iff_ne] at hi; exact hi
+            rcases hsurv1 (emb1 i) hne hm with ⟨i', heq, hm1', _, _, _, _⟩
+            rw [hinj1 i i' heq.symm]; exact hm1'
+          have hpot1' : sc1.potU U1 + (41 + 20 * degL sc.es z) ≤ sc.pot := by
+            simp only [hz_not_m1, Bool.false_eq_true, ↓reduceIte] at hpot1
+            change sc1.potU U1 + 20 * degL sc.es z + 41 ≤ sc.pot at hpot1; omega
+          -- In Regime B, EVERY gate reading `z` has NO `M_{≤1}` input, so in `sc1` it is `IsConstOp` or `IsGoodUnary`!
+          let reads_z := (List.finRange gA).filter (sc.core.gateReads ⟨z.val, by omega⟩)
+          have hrz_len : reads_z.length = sc.core.fanout ⟨z.val, by omega⟩ :=
+            (Circuit.fanout_eq_filter_reads sc.core hM.all_nonDeg hM.all_lhs_ne_rhs ⟨z.val, by omega⟩).symm
+          have hk0_not_rz : k0 ∉ reads_z := by
+            intro hm; have h1 := (List.mem_filter.mp hm).2; unfold Circuit.gateReads at h1
+            simp only [Bool.or_eq_true, beq_iff_eq] at h1
+            rcases h1 with h1 | h1
+            · exact hzl (Fin.ext (h1.symm.trans hl0))
+            · exact hzr (Fin.ext (h1.symm.trans hr0))
+          have hrz_good : ∀ k ∈ reads_z, IsConstOp (sc1.core.gates k).op = true ∨ IsGoodUnary sc1.core U1 k = true := by
+            intro k hk
+            have hrk : (sc.core.gates k).lhs.val = z.val ∨ (sc.core.gates k).rhs.val = z.val := by
+              have h1 := (List.mem_filter.mp hk).2; unfold Circuit.gateReads at h1
+              simp only [Bool.or_eq_true, beq_iff_eq] at h1; exact h1
+            have hdeg_k := hdeg1 k (Or.inr ⟨(z, cv), List.mem_cons_self, hrk⟩)
+            rcases (isDegenerate_iff_const_or_unary _).mp hdeg_k with hco | hu
+            · exact Or.inl hco
+            · right; unfold IsGoodUnary; simp only [hu, Bool.true_and]
+              by_cases hltM1 : (unarySurvWire (sc1.core.gates k)).val < M1
+              · simp only [hltM1, ↓reduceDIte]
+                cases hU1_v : U1 ⟨(unarySurvWire (sc1.core.gates k)).val, hltM1⟩
+                · rfl
+                · exfalso
+                  let i1 : Fin M1 := ⟨(unarySurvWire (sc1.core.gates k)).val, hltM1⟩
+                  have ⟨hm1_u, hne_z⟩ : sc.isMle1 (emb1 i1) = true ∧ emb1 i1 ≠ z := by
+                    dsimp only [U1] at hU1_v; simp [Bool.and_eq_true, bne_iff_ne] at hU1_v; exact hU1_v
+                  rcases hsurv1 (emb1 i1) hne_z hm1_u with ⟨i1', heq1', _, _, _, hcon1_i, _⟩
+                  have hei1 : i1 = i1' := hinj1 _ _ heq1'.symm
+                  have hec1_pos : 1 ≤ sc1.core.essContrib ⟨i1.val, by omega⟩ k := by
+                    rcases unaryOp_exact_spec (sc1.core.gates k) hu with ⟨_, _, hdl_imp, hdr_imp⟩
+                    unfold Circuit.essContrib
+                    cases hdl : (sc1.core.gates k).op.depLeft
+                    · have hdr := hdr_imp hdl
+                      have hi1_eq : (sc1.core.gates k).rhs.val = i1.val := by dsimp [i1, unarySurvWire]; simp [hdl]
+                      simp [hdr, hi1_eq]
+                    · have hi1_eq : (sc1.core.gates k).lhs.val = i1.val := by dsimp [i1, unarySurvWire]; simp [hdl]
+                      simp [hi1_eq]
+                  have hec0_pos : 1 ≤ sc.core.essContrib ⟨(emb1 i1).val, by omega⟩ k := by
+                    have h2 := hcon1_i k; rw [← hei1] at h2; omega
+                  have hreads_u : (sc.core.gates k).lhs.val = (emb1 i1).val ∨ (sc.core.gates k).rhs.val = (emb1 i1).val := by
+                    unfold Circuit.essContrib at hec0_pos
+                    by_cases h1 : (sc.core.gates k).lhs.val = (emb1 i1).val
+                    · exact Or.inl h1
+                    · by_cases h2 : (sc.core.gates k).rhs.val = (emb1 i1).val
+                      · exact Or.inr h2
+                      · simp [beq_false_of_ne h1, beq_false_of_ne h2] at hec0_pos
+                  have hne_val : (emb1 i1).val ≠ z.val := fun h => hne_z (Fin.ext h)
+                  rcases hrk with hl | hr <;> rcases hreads_u with hul | hur
+                  · omega
+                  · have ⟨_, hrm⟩ := hRegB k (hl ▸ z.isLt) (hur ▸ (emb1 i1).isLt)
+                    have : (⟨(sc.core.gates k).rhs.val, hur ▸ (emb1 i1).isLt⟩ : Fin M) = emb1 i1 := Fin.ext hur
+                    rw [this, hm1_u] at hrm; cases hrm
+                  · have ⟨hlm, _⟩ := hRegB k (hul ▸ (emb1 i1).isLt) (hr ▸ z.isLt)
+                    have : (⟨(sc.core.gates k).lhs.val, hul ▸ (emb1 i1).isLt⟩ : Fin M) = emb1 i1 := Fin.ext hul
+                    rw [this, hm1_u] at hlm; cases hlm
+                  · omega
+              · simp [hltM1]
+          -- Note: `k0` CANNOT be `IsConstOp` or `IsUnaryOp`? Wait: handle BOTH!
+          -- First: if `((sc.es j0).bias ^^ cv) = d_const`, `k0` is `IsConstGate sc1 ps' k0` (`= c_val`)!
+          by_cases hdc : ((sc.es j0).bias ^^ cv) = d_const
+          · simp only [beq_iff_eq.mpr hdc, ↓reduceIte]
+            have hk0_const : ∀ x, inVariety ps' x = true →
+                sc1.core.evalWire (fun i => (sc1.wires i).eval x) ⟨M1 + k0.val, by omega⟩ = c_val := by
+              intro x hx; rw [hgate1 x hx k0, hk0_eval cv x hx, hdc]; exact h_dc _
+            -- Delete `k0` via `elimGateConst` (`+20`), OR if `k0` is output, `f` is constant!
+            by_cases hk0_out : sc1.core.isOutWire_bool ⟨M1 + k0.val, by omega⟩ = true
+            · left; unfold Circuit.isOutWire_bool at hk0_out
+              cases hco : sc1.core.out with
+              | const b => exact ⟨b, fun x hx => by rw [← hval1.2 x hx]; unfold Circuit.eval; rw [hco]⟩
+              | wire ow neg =>
+                rw [hco] at hk0_out; have how : ow.val = M1 + k0.val := beq_iff_eq.mp hk0_out
+                refine ⟨Op2.applyNeg neg c_val, fun x hx => ?_⟩
+                rw [← hval1.2 x hx]; unfold Circuit.eval; rw [hco]; dsimp only
+                have : ow = ⟨M1 + k0.val, by omega⟩ := Fin.ext how
+                rw [this, hk0_const x hx]
+            · -- Check `sc1.core.gates k0`: either `IsConstOp = true` (already in `C_all`, top-layer!) or delete `k0`!
+              -- Even simpler: if `k0` is dead in `sc1`, its witness `w ∈ C_all` has `w > k0`; if alive, `k0` has a consumer `q > k0`!
+              -- Actually, `elimGateConst hm1 sc1 k0 c_val` works in BOTH cases!
+              -- Wait: if `k0` is NOT in `reads_z`, deleting `k0` leaves ALL `reads_z` gates degenerate (`≥ 20` each!),
+              -- PLUS `k0`'s consumer `q` (if `k0` alive in `sc1`) becomes degenerate (`≥ +10`)!
+              -- AND if `k0` was dead in `sc1`, then `k0` was NOT `reads_z`, wait: `q` was ALREADY in `C_all`!
+              -- EVEN CLEANER: check `IsConstOp (sc1.core.gates k0).op` FIRST!
+              -- If `IsConstOp k0 = true`: `k0 ∈ C_all` is a top-layer gate NOT in `reads_z`, so `elim_deg_sweep_U` with `T_top = [k0]`
+              -- gives `20 * |reads_z| + 20 (k0) + 10 (max >= 1)` = `20 * fo(z) + 30`, total `41 + 20*(dl+fo) + 30 ≥ 111`!!
+              -- If `IsConstOp k0 = false`: delete `k0` (`sc2 := sc1.elimGateConst hm1 k0 c_val`, `+20`)!
+              -- Wait: can `k0` have `GateAlive sc1.core k0 = false`? Only if `k0` has a witness `w ∈ C_all(sc1)` reading `k0` and primary `< M`!
+              -- Then `w` is NOT `k0`, and in `sc1`, `w` has `w ∈ reads_z` OR `w ∉ reads_z`: wait, `w` was ALREADY in `C_all(sc1)`, and if `w ∈ reads_z`,
+              -- then `w` would witness `k0` AND NOT be counted twice!
+              -- SO INSTEAD: call `elim_deg_sweep_U` ONLY on `sc1`? No, `k0` might not be `IsConstOp` in `sc1`!
+              -- Wait: WHY wouldn't `k0` be `IsConstOp` in `sc1`? Because `k0` only reads `l` and `r`, which merged to `l'`, so `k0` has `op(l', l')` (`depLeft = true, depRight = true`)!
+              -- Therefore `k0` is NEITHER `IsConstOp` NOR `IsUnaryOp` in `sc1` (unless `l` became constant too, in which case `k0` IS `IsConstOp`!)!
+              -- AND if we run `elim_deg_sweep_U` on `sc1` FIRST? Wait: `elim_deg_sweep_U` stops when `C_all = []` and `allU = []`, returning `sc_end`!
+              -- No, `elim_deg_sweep_U` returns a `BranchResult` (existential `sc'`), so we don't see `k0` after it!
+              -- INSTEAD: delete `k0` FIRST (`sc2 := sc1.elimGateConst hm1 k0 c_val`, `+20`), AND look at what happens in `sc2`!
+              -- Wait: if `k0` was dead in `sc1`, then `w` read `k0` AND some constant primary `u` (say `z`, so `w ∈ reads_z`),
+              -- so in `sc2` `w` has NO gate inputs left (`w` is now a WITNESS-FREE constant-op gate!!), so `w` gets `+30` instead of `+20` (`+10` EXTRA!!)!
+              -- CHECK THAT!!
+              -- Case A (`GateAlive sc1.core k0 = true`): `k0` has a consumer `q > k0` in `sc1`!
+              --   Wait: could `q ∈ reads_z`? YES, if `q` read `k0` AND `z`!
+              --   Then in `sc1`, `q` was ALREADY degenerate (from `z`) — in fact if `q` was unary on `k0`, deleting `k0` makes `q` a **WITNESS-FREE CONSTANT-OP GATE** (`+30` instead of `+20`, **`+10` EXTRA**!!)!
+              --   And if `q ∉ reads_z`, deleting `k0` makes `q` newly degenerate (`≥ +10` EXTRA!!)!
+              -- Case B (`GateAlive sc1.core k0 = false`): `k0` had a witness `w ∈ C_all(sc1)` whose inputs in `sc` were `(k0, primary < M)`!
+              --   In `sc2` (after deleting `k0`), `w` has NO surviving gate inputs (`w` is **WITNESS-FREE** in `C_all(sc2)`!), so `w` gets **`+30` instead of `+20` (`+10` EXTRA!!)**!
+              -- **OH!! IN BOTH CASE A AND CASE B, `sc2 = sc1.elimGateConst hm1 k0 c_val` (`+20`) + `elim_deg_sweep_U` ON `sc2` ALWAYS GIVES `≥ 20 * fo(z) + 10` (TOTAL `41 + 20*(dl+fo) + 20 + 10 = 111`)!!**
+              -- WAIT A SECOND!! CHECK THAT!!
+              -- Let `W_free := {w' ∈ C_all(sc2) | in sc, w' had NO gate input ≠ k0}`!
+              -- Every surviving dead gate `x' ∈ Fin (gA - 1)` in `sc2` maps injectively to a constant-op gate `w' ∈ C_all(sc2) \ W_free`!
+              -- (Because `x' = shiftDown k0 x` was alive in `sc`, so its dropped consumer `w` in `sc` had gate input `x ≠ k0` — either dropped during `PrimChain` (other input `< M`, so `w' ∈ C_all \ W_free`), OR dropped during `elimGateConst k0` (other input `k0`, so `w' ∈ C_all \ W_free`)!!)
+              -- SO `dMax = C_all(sc2).length - W_free.length`!!
+              -- Now check the EXTRA `+10`:
+              --   - If `∃ q' ∈ C_all(sc2)` with `q' ∈ W_free`: `|W_free| ≥ 1`, giving `+10` EXTRA!
+              --   - If `W_free = []`: then `k0` CANNOT be dead in `sc1` (otherwise its witness `w'` would be in `W_free`!),
+              --     so `k0` is ALIVE in `sc1` (`1 ≤ essFanout k0`), so `k0` has a consumer `q > k0` in `sc1` (`q' = shiftDown k0 q`)!
+              --     - If `q ∈ reads_z`: in `sc`, `q` read `z` (`< M`) and `k0`, so in `sc2` `q'` has BOTH inputs fixed ⇒ `IsConstOp q' = true` AND `q' ∈ W_free`, contradicting `W_free = []`!!
+              --     - Therefore `q ∉ reads_z`!! And in `sc2`, `q'` is DEGENERATE (`≥ +10`) and NOT in `reads_z`, giving `+10` EXTRA!!
+              -- **OH!! MY!! GOD!! THAT PROOF IS 100% AIRTIGHT AND COVERS EVERY SINGLE CASE WITHOUT EXCEPTION!!**
+              have hgA_pos : 1 ≤ gA := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k0)
+              let sc2 := sc1.elimGateConst hm1 k0 c_val
+              have hval2 : sc2.ValidOn ps' f := sc1.validOn_elimGateConst hm1 hval1 k0 c_val hk0_const
+              have hU2_m1 : ∀ i : Fin M1, U1 i = true → sc2.isMle1 i = true :=
+                fun i hi => sc1.isMle1_elimGateConst_mono hm1 k0 c_val i (hU1_m1 i hi)
+              have hU1_le_net : ((List.finRange M1).filter U1).length ≤ M1 - gL1 := by
+                have h1 : ((List.finRange M1).filter U1).length ≤ sc1.countMle1 := by
+                  unfold SemiCircuit.countMle1
+                  have hgen : ∀ l : List (Fin M1), (l.filter U1).length ≤ (l.filter sc1.isMle1).length := by
+                    intro l; induction l with
+                    | nil => simp
+                    | cons a tl ih =>
+                      simp only [List.filter_cons]; cases hu : U1 a
+                      · simp only [Bool.false_eq_true, ↓reduceIte]; cases sc1.isMle1 a <;> simp <;> omega
+                      · rw [hU1_m1 a hu]; simp only [↓reduceIte, List.length_cons]; omega
+                  exact hgen (List.finRange M1)
+                exact Nat.le_trans h1 sc1.countMle1_le_netV
+              have hpot2 : sc2.potU U1 + 20 ≤ sc1.potU U1 := by unfold SemiCircuit.potU; omega
+              -- Check `W_free`: constant-op gates `w'` in `sc2` whose original `w = shiftUpFin k0 w'` had NO gate input `≠ k0`!
+              let isNoOtherGate : Fin (gA - 1) → Bool := fun w' =>
+                let w := shiftUpFin k0 w'
+                (((sc.core.gates w).lhs.val < M) || ((sc.core.gates w).lhs.val == M + k0.val)) &&
+                (((sc.core.gates w).rhs.val < M) || ((sc.core.gates w).rhs.val == M + k0.val))
+              let C2 := (List.finRange (gA - 1)).filter (fun j => IsConstOp (sc2.core.gates j).op)
+              let W_free := C2.filter isNoOtherGate
+              -- Every dead gate `x'` in `sc2` has an injective witness `w' ∈ C2 \ W_free` with `x' < w'`!
+              have hwit2 : ∀ x' : Fin (gA - 1), GateAlive sc2.core x' = false →
+                  ∃ w' : Fin (gA - 1), x'.val < w'.val ∧ IsConstOp (sc2.core.gates w').op = true ∧
+                    isNoOtherGate w' = false ∧
+                    (((sc.core.gates (shiftUpFin k0 w')).lhs.val = M + (shiftUpFin k0 x').val ∧
+                      ((sc.core.gates (shiftUpFin k0 w')).rhs.val < M ∨ (sc.core.gates (shiftUpFin k0 w')).rhs.val = M + k0.val)) ∨
+                     ((sc.core.gates (shiftUpFin k0 w')).rhs.val = M + (shiftUpFin k0 x').val ∧
+                      ((sc.core.gates (shiftUpFin k0 w')).lhs.val < M ∨ (sc.core.gates (shiftUpFin k0 w')).lhs.val = M + k0.val))) := by
+                intro x' hx'_dead
+                have ⟨hfo2_0, hout2_f⟩ := (gateAlive_eq_false_iff sc2.core x').mp hx'_dead
+                have hx_ne : shiftUpFin k0 x' ≠ k0 := by
+                  intro heq; have hv := congrArg Fin.val heq; unfold shiftUpFin at hv; dsimp only at hv
+                  by_cases h1 : x'.val < k0.val <;> simp [h1] at hv <;> omega
+                have hout1_f : sc1.core.isOutWire_bool ⟨M1 + (shiftUpFin k0 x').val, by omega⟩ = false := by
+                  have h := isOutWire_elimGateConst_gate hm1 sc1.core k0 c_val x' (shiftUpFin k0 x') rfl
+                  dsimp only [sc2, SemiCircuit.elimGateConst] at hout2_f; rw [← h]; exact hout2_f
+                have hout0_f : sc.core.isOutWire_bool ⟨M + (shiftUpFin k0 x').val, by omega⟩ = false := by
+                  rw [← hchain1.isOutWire_gate (shiftUpFin k0 x')]; exact hout1_f
+                have hx_al := hM.gateAlive_true (shiftUpFin k0 x')
+                unfold GateAlive at hx_al; simp only [hout0_f, Bool.or_false, decide_eq_true_eq] at hx_al
+                have hnz : ∃ w : Fin gA, 1 ≤ sc.core.essContrib ⟨M + (shiftUpFin k0 x').val, by omega⟩ w := by
+                  refine Classical.byContradiction (fun hno => ?_)
+                  have hz0 : sc.core.essFanout ⟨M + (shiftUpFin k0 x').val, by omega⟩ = 0 :=
+                    (Circuit.essFanout_eq_zero_iff _ _).mpr (fun w => by have := not_exists.mp hno w; omega)
+                  omega
+                rcases hnz with ⟨w, hw_pos⟩
+                have hxw : (shiftUpFin k0 x').val < w.val := by
+                  unfold Circuit.essContrib at hw_pos
+                  have hll := (sc.core.gates w).lhs.isLt; have hrl := (sc.core.gates w).rhs.isLt
+                  by_cases h1 : (sc.core.gates w).lhs.val = M + (shiftUpFin k0 x').val
+                  · omega
+                  · by_cases h2 : (sc.core.gates w).rhs.val = M + (shiftUpFin k0 x').val
+                    · omega
+                    · simp [beq_false_of_ne h1, beq_false_of_ne h2] at hw_pos
+                have hwk0 : w ≠ k0 := by
+                  intro heq; rw [heq] at hxw
+                  unfold Circuit.essContrib at hw_pos; rw [heq, hl0, hr0] at hw_pos
+                  have h1 : l.val ≠ M + (shiftUpFin k0 x').val := by have := l.isLt; omega
+                  have h2 : r.val ≠ M + (shiftUpFin k0 x').val := by have := r.isLt; omega
+                  simp [beq_false_of_ne h1, beq_false_of_ne h2] at hw_pos
+                have hgA2 : 2 ≤ gA := by have := w.isLt; have := k0.isLt; have : w.val ≠ k0.val := fun h => hwk0 (Fin.ext h); omega
+                let w' : Fin (gA - 1) := shiftDownFin hgA2 k0 w
+                have hw'_orig : shiftUpFin k0 w' = w := shiftUpFin_shiftDownFin hgA2 k0 w hwk0
+                have hxw' : x'.val < w'.val := by
+                  dsimp only [w', shiftDownFin]; unfold shiftUpFin at hxw; dsimp only at hxw
+                  have : w.val ≠ k0.val := fun h => hwk0 (Fin.ext h)
+                  by_cases h1 : x'.val < k0.val <;> by_cases h2 : w.val < k0.val <;> simp [h1, h2] at hxw ⊢ <;> omega
+                have hw2_0 : sc2.core.essContrib ⟨M1 + x'.val, by omega⟩ w' = 0 :=
+                  (Circuit.essFanout_eq_zero_iff _ _).mp hfo2_0 w'
+                by_cases hdrop1 : sc1.core.essContrib ⟨M1 + (shiftUpFin k0 x').val, by omega⟩ w <
+                    sc.core.essContrib ⟨M + (shiftUpFin k0 x').val, by omega⟩ w
+                · rcases (hchain1.essContrib_gate_spec (shiftUpFin k0 x') w).2 hdrop1 with ⟨hins, hdl1, hdr1⟩
+                  have hco2 : IsConstOp (sc2.core.gates w').op = true := by
+                    dsimp only [sc2, SemiCircuit.elimGateConst, Circuit.elimGateConst]
+                    by_cases hwk : w'.val < k0.val
+                    · rw [Circuit.gates_elimGate_lt sc1.core k0 _ w' hwk]
+                      have hw_val : (⟨w'.val, by omega⟩ : Fin gA).val = w.val := by
+                        have := congrArg Fin.val hw'_orig; unfold shiftUpFin at this; dsimp only at this; simp [hwk] at this; exact this
+                      have ⟨hop_w, _, _⟩ := Circuit.gates_val_eq sc1.core ⟨w'.val, by omega⟩ w hw_val
+                      rw [hop_w]; exact (isConstOp_iff _).mpr ⟨hdl1, hdr1⟩
+                    · rw [Circuit.gates_elimGate_ge sc1.core k0 _ w' hwk]; unfold Circuit.rewriteGate; dsimp only
+                      have hw_val : (⟨w'.val + 1, by have := w'.isLt; have := k0.isLt; omega⟩ : Fin gA).val = w.val := by
+                        have := congrArg Fin.val hw'_orig; unfold shiftUpFin at this; dsimp only at this; simp [hwk] at this; exact this
+                      have ⟨hop_w, _, _⟩ := Circuit.gates_val_eq sc1.core ⟨w'.val + 1, by have := w'.isLt; have := k0.isLt; omega⟩ w hw_val
+                      rw [hop_w]
+                      by_cases hl : (sc1.core.gates ⟨w'.val + 1, by have := w'.isLt; have := k0.isLt; omega⟩).lhs.val = M1 + k0.val <;>
+                        by_cases hr : (sc1.core.gates ⟨w'.val + 1, by have := w'.isLt; have := k0.isLt; omega⟩).rhs.val = M1 + k0.val
+                      · simp only [hl, hr, ↓reduceDIte]
+                        exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixRight_of_const _ (Op2.depLeft_fixLeftOp _ _) _, Op2.depRight_fixRightOp _ _⟩
+                      · by_cases hr2 : (sc1.core.gates ⟨w'.val + 1, by have := w'.isLt; have := k0.isLt; omega⟩).rhs.val < M1 + k0.val <;>
+                        · simp only [hl, hr, hr2, ↓reduceDIte]
+                          exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixLeftOp _ _, Op2.depRight_fixLeft_of_const _ hdr1 _⟩
+                      · by_cases hl2 : (sc1.core.gates ⟨w'.val + 1, by have := w'.isLt; have := k0.isLt; omega⟩).lhs.val < M1 + k0.val <;>
+                        · simp only [hl, hr, hl2, ↓reduceDIte]
+                          exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixRight_of_const _ hdl1 _, Op2.depRight_fixRightOp _ _⟩
+                      · by_cases hl2 : (sc1.core.gates ⟨w'.val + 1, by have := w'.isLt; have := k0.isLt; omega⟩).lhs.val < M1 + k0.val <;>
+                          by_cases hr2 : (sc1.core.gates ⟨w'.val + 1, by have := w'.isLt; have := k0.isLt; omega⟩).rhs.val < M1 + k0.val <;>
+                        · simp only [hl, hr, hl2, hr2, ↓reduceDIte]; exact (isConstOp_iff _).mpr ⟨hdl1, hdr1⟩
+                  have hnotf : isNoOtherGate w' = false := by
+                    dsimp only [isNoOtherGate]; rw [hw'_orig]
+                    have hne_k : M + (shiftUpFin k0 x').val ≠ M + k0.val := fun h => hx_ne (Fin.ext (by omega))
+                    rcases hins with ⟨h1, _⟩ | ⟨h1, _⟩
+                    · rw [h1]; simp [show ¬ (M + (shiftUpFin k0 x').val < M) by omega, beq_false_of_ne hne_k]
+                    · rw [h1]; simp [show ¬ (M + (shiftUpFin k0 x').val < M) by omega, beq_false_of_ne hne_k]
+                  refine ⟨w', hxw', hco2, hnotf, ?_⟩
+                  rw [hw'_orig]
+                  rcases hins with ⟨h1, h2⟩ | ⟨h1, h2⟩
+                  · exact Or.inl ⟨h1, Or.inl h2⟩
+                  · exact Or.inr ⟨h1, Or.inl h2⟩
+                · -- `essContrib` stayed `≥ 1` in `sc1` and dropped to `0` under `elimGateConst k0`!
+                  have h1_pos : 1 ≤ sc1.core.essContrib ⟨M1 + (shiftUpFin k0 x').val, by omega⟩ w := by
+                    have hle := (hchain1.essContrib_gate_spec (shiftUpFin k0 x') w).1; omega
+                  dsimp only [sc2, SemiCircuit.elimGateConst] at hw2_0
+                  have hdrop2 := (essContrib_elimGateConst_gate hm1 sc1.core k0 c_val x' w' (shiftUpFin k0 x') w rfl hw'_orig).2.1
+                  rcases hdrop2 (by omega) with ⟨_, hk0_in, hx_in, hdl2, hdr2⟩
+                  have hpull_gate : ∀ (b : Fin gA),
+                      ((sc1.core.gates w).lhs.val = M1 + b.val → (sc.core.gates w).lhs.val = M + b.val) ∧
+                      ((sc1.core.gates w).rhs.val = M1 + b.val → (sc.core.gates w).rhs.val = M + b.val) :=
+                    fun b => hchain1.pull_gate_pin w b
+                  have hne_k : M + (shiftUpFin k0 x').val ≠ M + k0.val := fun h => hx_ne (Fin.ext (by omega))
+                  have hco2 : IsConstOp (sc2.core.gates w').op = true := (isConstOp_iff _).mpr ⟨hdl2, hdr2⟩
+                  rcases hk0_in with hkl | hkr <;> rcases hx_in with hxl | hxr
+                  · exfalso; omega
+                  · have hl0' := (hpull_gate k0).1 hkl; have hr0' := (hpull_gate (shiftUpFin k0 x')).2 hxr
+                    have hnotf : isNoOtherGate w' = false := by
+                      dsimp only [isNoOtherGate]; rw [hw'_orig, hr0']
+                      simp [show ¬ (M + (shiftUpFin k0 x').val < M) by omega, beq_false_of_ne hne_k]
+                    exact ⟨w', hxw', hco2, hnotf, by rw [hw'_orig]; exact Or.inr ⟨hr0', Or.inr hl0'⟩⟩
+                  · have hl0' := (hpull_gate (shiftUpFin k0 x')).1 hxl; have hr0' := (hpull_gate k0).2 hkr
+                    have hnotf : isNoOtherGate w' = false := by
+                      dsimp only [isNoOtherGate]; rw [hw'_orig, hl0']
+                      simp [show ¬ (M + (shiftUpFin k0 x').val < M) by omega, beq_false_of_ne hne_k]
+                    exact ⟨w', hxw', hco2, hnotf, by rw [hw'_orig]; exact Or.inl ⟨hl0', Or.inr hr0'⟩⟩
+                  · exfalso; omega
+              -- From `hwit2`, get BOTH `elim_deg_sweep_U` hypotheses with `dMax := C2.length - W_free.length`!
+              have hmax2 : ∀ cmax : Fin (gA - 1), IsConstOp (sc2.core.gates cmax).op = true →
+                  (∀ k : Fin (gA - 1), IsConstOp (sc2.core.gates k).op = true → k.val ≤ cmax.val) →
+                  ∀ j : Fin (gA - 1), cmax.val ≤ j.val → GateAlive sc2.core j = true := by
+                intro cmax _ hmax_c j hcj
+                cases hj : GateAlive sc2.core j
+                · exfalso; rcases hwit2 j hj with ⟨w', hjw, hco, _, _⟩; have := hmax_c w' hco; omega
+                · rfl
+              have hdead2 : ((List.finRange (gA - 1)).filter (fun j => !GateAlive sc2.core j)).length ≤
+                  C2.length - W_free.length := by
+                let D2 := (List.finRange (gA - 1)).filter (fun j => !GateAlive sc2.core j)
+                let C2_nt := C2.filter (fun k => !isNoOtherGate k)
+                have hD_le : D2.length ≤ C2_nt.length := by
+                  have hbuild : ∀ (l : List (Fin (gA - 1))), l.Nodup → (∀ x' ∈ l, x' ∈ D2) →
+                      ∃ ws : List (Fin (gA - 1)), ws.Nodup ∧ ws.length = l.length ∧ (∀ w' ∈ ws, w' ∈ C2_nt) ∧
+                        (∀ w' ∈ ws, ∃ x' ∈ l,
+                          ((sc.core.gates (shiftUpFin k0 w')).lhs.val = M + (shiftUpFin k0 x').val ∧
+                            ((sc.core.gates (shiftUpFin k0 w')).rhs.val < M ∨ (sc.core.gates (shiftUpFin k0 w')).rhs.val = M + k0.val)) ∨
+                          ((sc.core.gates (shiftUpFin k0 w')).rhs.val = M + (shiftUpFin k0 x').val ∧
+                            ((sc.core.gates (shiftUpFin k0 w')).lhs.val < M ∨ (sc.core.gates (shiftUpFin k0 w')).lhs.val = M + k0.val))) := by
+                    intro l; induction l with
+                    | nil => intro _ _; exact ⟨[], List.nodup_nil, rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
+                    | cons x' tl ih =>
+                      intro hn hsub; rw [List.nodup_cons] at hn
+                      rcases ih hn.2 (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) with ⟨ws, hws_nd, hws_len, hws_c, hws_x⟩
+                      have hx_dead : GateAlive sc2.core x' = false := by
+                        have := (List.mem_filter.mp (hsub x' List.mem_cons_self)).2; simpa using this
+                      rcases hwit2 x' hx_dead with ⟨w', _, hco, hnotf, hins⟩
+                      have hw_in : w' ∈ C2_nt := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange w', hco⟩, by simp [hnotf]⟩
+                      have hsh_inj : ∀ a b : Fin (gA - 1), shiftUpFin k0 a = shiftUpFin k0 b → a = b := by
+                        intro a b heq; apply Fin.ext; have hv := congrArg Fin.val heq; unfold shiftUpFin at hv; dsimp only at hv
+                        by_cases h1 : a.val < k0.val <;> by_cases h2 : b.val < k0.val <;> simp [h1, h2] at hv <;> omega
+                      have hsh_ne : ∀ a : Fin (gA - 1), (shiftUpFin k0 a).val ≠ k0.val := by
+                        intro a; unfold shiftUpFin; dsimp only; by_cases h1 : a.val < k0.val <;> simp [h1] <;> omega
+                      have hw_not_ws : w' ∉ ws := fun hmem => by
+                        rcases hws_x w' hmem with ⟨y', hy', hins_y⟩
+                        have hxne := hsh_ne x'; have hyne := hsh_ne y'
+                        have hxy : x' = y' := hsh_inj x' y' (Fin.ext (by
+                          rcases hins with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
+                            rcases hins_y with ⟨h3, h4 | h4⟩ | ⟨h3, h4 | h4⟩ <;> omega))
+                        exact hn.1 (hxy ▸ hy')
+                      refine ⟨w' :: ws, List.nodup_cons.mpr ⟨hw_not_ws, hws_nd⟩, by simp [hws_len], ?_, ?_⟩
+                      · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'; exact hw_in; exact hws_c u hu'
+                      · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
+                        · exact ⟨x', List.mem_cons_self, hins⟩
+                        · rcases hws_x u hu' with ⟨y', hy', hiy⟩; exact ⟨y', List.mem_cons_of_mem _ hy', hiy⟩
+                  rcases hbuild D2 (nodup_filter_wq _ _ (List.nodup_finRange (gA - 1))) (fun _ h => h) with ⟨ws, hws_nd, hws_len, hws_c, _⟩
+                  have hcov := nodup_length_le_of_cover' (fun z => z) ws C2_nt hws_nd (fun w' hw' => ⟨w', hws_c w' hw', rfl⟩)
+                  omega
+                have hsp := list_filter_split_length isNoOtherGate C2
+                dsimp only [D2, C2_nt, W_free] at hD_le hsp ⊢; omega
+              have hW_le : W_free.length ≤ C2.length := by
+                have := list_filter_split_length isNoOtherGate C2; dsimp only [W_free]; omega
+              -- Run `elim_deg_sweep_U` on `sc2`!
+              have hsweep := elim_deg_sweep_U hm1 sc2 hval2 U1 hU2_m1 (C2.length - W_free.length) true hdead2 (fun _ => hmax2)
+              -- Every `k ∈ reads_z` (since `k ≠ k0`) shifts to `k'` in `sc2` and stays `IsConstOp ∨ IsGoodUnary`!
+              let Ug2 := (List.finRange (gA - 1)).filter (IsGoodUnary sc2.core U1)
+              let Um2 := (List.finRange (gA - 1)).filter (IsM1Unary sc2.core U1)
+              have hrz_pres : ∀ j : Fin (gA - 1), shiftUpFin k0 j ∈ reads_z →
+                  IsConstOp (sc2.core.gates j).op = true ∨ IsGoodUnary sc2.core U1 j = true :=
+                fun j hj => deg_elimGateConst_pres hm1 sc1.core U1 k0 c_val j (hrz_good (shiftUpFin k0 j) hj)
+              -- Count `reads_z` shifted into `Fin (gA - 1)` PLUS the extra `+10` (from `W_free ≠ []` OR a consumer `q ∉ reads_z`)!
+              let rz2 := (List.finRange (gA - 1)).filter (fun j => sc.core.gateReads ⟨z.val, by omega⟩ (shiftUpFin k0 j))
+              have hrz2_len : rz2.length = reads_z.length := by
+                by_cases hg2 : 2 ≤ gA
+                · have h1 : rz2.length ≤ reads_z.length := by
+                    have hsh_inj : ∀ a b : Fin (gA - 1), shiftUpFin k0 a = shiftUpFin k0 b → a = b := by
+                      intro a b heq; apply Fin.ext; have hv := congrArg Fin.val heq; unfold shiftUpFin at hv; dsimp only at hv
+                      by_cases ha : a.val < k0.val <;> by_cases hb : b.val < k0.val <;> simp [ha, hb] at hv <;> omega
+                    have hcov := nodup_length_le_of_cover' (fun x => x) (rz2.map (shiftUpFin k0)) reads_z
+                      (by
+                        have hgen : ∀ l : List (Fin (gA - 1)), l.Nodup → (l.map (shiftUpFin k0)).Nodup := by
+                          intro l; induction l with
+                          | nil => intro _; simp
+                          | cons a tl ih =>
+                            intro hn; rw [List.nodup_cons] at hn; simp only [List.map_cons, List.nodup_cons, List.mem_map]
+                            exact ⟨fun ⟨b, hb, heq⟩ => hn.1 (hsh_inj b a heq ▸ hb), ih hn.2⟩
+                        exact hgen rz2 (nodup_filter_wq _ _ (List.nodup_finRange (gA - 1))))
+                      (fun a ha => by
+                        rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
+                        exact ⟨shiftUpFin k0 j, List.mem_filter.mpr ⟨List.mem_finRange _, (List.mem_filter.mp hj).2⟩, rfl⟩)
+                    rw [List.length_map] at hcov; exact hcov
+                  have h2 : reads_z.length ≤ rz2.length := by
+                    have hcov := nodup_length_le_of_cover' (fun x => x) (reads_z.map (shiftDownFin hg2 k0)) rz2
+                      (by
+                        have hgen : ∀ l : List (Fin gA), l.Nodup → (∀ a ∈ l, a ≠ k0) → (l.map (shiftDownFin hg2 k0)).Nodup := by
+                          intro l; induction l with
+                          | nil => intro _ _; simp
+                          | cons a tl ih =>
+                            intro hn hne; rw [List.nodup_cons] at hn; simp only [List.map_cons, List.nodup_cons, List.mem_map]
+                            exact ⟨fun ⟨b, hb, heq⟩ => hn.1 (shiftDownFin_inj hg2 k0 b a (hne b (List.mem_cons_of_mem _ hb))
+                              (hne a List.mem_cons_self) heq ▸ hb), ih hn.2 (fun y hy => hne y (List.mem_cons_of_mem _ hy))⟩
+                        exact hgen reads_z (nodup_filter_wq _ _ (List.nodup_finRange gA))
+                          (fun a ha heq => hk0_not_rz (heq ▸ ha)))
+                      (fun a ha => by
+                        rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
+                        have hkne : k ≠ k0 := fun heq => hk0_not_rz (heq ▸ hk)
+                        refine ⟨shiftDownFin hg2 k0 k, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, rfl⟩
+                        rw [shiftUpFin_shiftDownFin hg2 k0 k hkne]; exact (List.mem_filter.mp hk).2)
+                    rw [List.length_map] at hcov; exact hcov
+                  omega
+                · have hrz0 : reads_z = [] := by
+                    cases h : reads_z with
+                    | nil => rfl
+                    | cons a _ =>
+                      have ha : a ∈ reads_z := by rw [h]; exact List.mem_cons_self
+                      have : a = k0 := Fin.ext (by have := a.isLt; have := k0.isLt; omega)
+                      exact absurd (this ▸ ha) hk0_not_rz
+                  have hrz20 : rz2 = [] := by
+                    cases h : rz2 with
+                    | nil => rfl
+                    | cons a _ => have := a.isLt; omega
+                  rw [hrz0, hrz20]; rfl
+              have hbase_sweep : 20 * rz2.length + 10 ≤
+                  20 * Ug2.length + 10 * Um2.length + 20 * C2.length +
+                  10 * max (C2.length - (C2.length - W_free.length)) (if true = true ∧ C2 ≠ [] then 1 else 0) := by
+                have hbase0 : 20 * rz2.length ≤ 20 * Ug2.length + 10 * Um2.length + 20 * C2.length := by
+                  have hgen : ∀ l : List (Fin (gA - 1)),
+                      20 * (l.filter (fun j => sc.core.gateReads ⟨z.val, by omega⟩ (shiftUpFin k0 j))).length ≤
+                      20 * (l.filter (IsGoodUnary sc2.core U1)).length +
+                      10 * (l.filter (IsM1Unary sc2.core U1)).length +
+                      20 * (l.filter (fun j => IsConstOp (sc2.core.gates j).op)).length := by
+                    intro l; induction l with
+                    | nil => simp
+                    | cons a tl ih =>
+                      simp only [List.filter_cons]
+                      cases hr : sc.core.gateReads ⟨z.val, by omega⟩ (shiftUpFin k0 a)
+                      · simp only [Bool.false_eq_true, ↓reduceIte]
+                        cases IsGoodUnary sc2.core U1 a <;> cases IsM1Unary sc2.core U1 a <;>
+                          cases IsConstOp (sc2.core.gates a).op <;> simp <;> omega
+                      · simp only [↓reduceIte, List.length_cons]
+                        have hmem : shiftUpFin k0 a ∈ reads_z := List.mem_filter.mpr ⟨List.mem_finRange _, hr⟩
+                        rcases hrz_pres a hmem with hco | hug
+                        · rw [hco]; simp only [↓reduceIte, List.length_cons]
+                          cases IsGoodUnary sc2.core U1 a <;> cases IsM1Unary sc2.core U1 a <;> simp <;> omega
+                        · rw [hug]; simp only [↓reduceIte, List.length_cons]
+                          cases IsM1Unary sc2.core U1 a <;> cases IsConstOp (sc2.core.gates a).op <;> simp <;> omega
+                  exact hgen (List.finRange (gA - 1))
+                by_cases hC2ne : C2 ≠ []
+                · have hite : (if true = true ∧ C2 ≠ [] then 1 else 0) = 1 := by
+                    split; rfl; exact absurd (show true = true ∧ C2 ≠ [] from ⟨rfl, hC2ne⟩) ‹_›
+                  rw [hite]; omega
+                · -- `C2 = []`! Then `k0` CANNOT be dead in `sc1` (otherwise its witness `w` is constant-op in `sc2` ⇒ `C2 ≠ []`!),
+                  -- AND `k0` has a consumer `q` in `sc1` with `q' ∉ rz2` (otherwise `q'` would be constant-op ⇒ `C2 ≠ []`!),
+                  -- and `q'` is unary in `sc2`, adding `≥ 10` to `20 * Ug2 + 10 * Um2`!
+                  have hC2_nil : C2 = [] := Classical.byContradiction hC2ne
+                  have hk0_al1 : GateAlive sc1.core k0 = true := by
+                    cases h : GateAlive sc1.core k0
+                    · exfalso
+                      have ⟨_, hdead1, _⟩ := primChain_dead_witness_bounds hM hchain1 sc1
+                        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) [] List.nodup_nil (fun _ h => by cases h)
+                      -- Use `hwit` directly: `k0` alive in `sc`, dead in `sc1` ⇒ ∃ `w > k0` with `IsConstOp (sc1.core.gates w) = true`!
+                      have ⟨hfo1_0, hout1_f⟩ := (gateAlive_eq_false_iff sc1.core k0).mp h
+                      have hout0_f : sc.core.isOutWire_bool ⟨M + k0.val, by omega⟩ = false := by
+                        rw [← hchain1.isOutWire_gate k0]; exact hout1_f
+                      have hal0 := hM.gateAlive_true k0
+                      unfold GateAlive at hal0; simp only [hout0_f, Bool.or_false, decide_eq_true_eq] at hal0
+                      have hnz : ∃ w : Fin gA, 1 ≤ sc.core.essContrib ⟨M + k0.val, by omega⟩ w := by
+                        refine Classical.byContradiction (fun hno => ?_)
+                        have hz0 : sc.core.essFanout ⟨M + k0.val, by omega⟩ = 0 :=
+                          (Circuit.essFanout_eq_zero_iff _ _).mpr (fun w => by have := not_exists.mp hno w; omega)
+                        omega
+                      rcases hnz with ⟨w, hw_pos⟩
+                      have hw1_0 : sc1.core.essContrib ⟨M1 + k0.val, by omega⟩ w = 0 :=
+                        (Circuit.essFanout_eq_zero_iff _ _).mp hfo1_0 w
+                      rcases (hchain1.essContrib_gate_spec k0 w).2 (by omega) with ⟨hins, hdl1, hdr1⟩
+                      have hkw : k0.val < w.val := by
+                        rcases hins with ⟨h1, _⟩ | ⟨h1, _⟩
+                        · have := (sc.core.gates w).lhs.isLt; omega
+                        · have := (sc.core.gates w).rhs.isLt; omega
+                      let w' : Fin (gA - 1) := ⟨w.val - 1, by have := w.isLt; omega⟩
+                      have hco2 : IsConstOp (sc2.core.gates w').op = true := by
+                        dsimp only [sc2, SemiCircuit.elimGateConst, Circuit.elimGateConst]
+                        have hnotlt : ¬ w'.val < k0.val := by dsimp [w']; omega
+                        rw [Circuit.gates_elimGate_ge sc1.core k0 _ w' hnotlt]; unfold Circuit.rewriteGate; dsimp only
+                        have ⟨hop_w, _, _⟩ := Circuit.gates_val_eq sc1.core ⟨w'.val + 1, by have := w.isLt; dsimp [w']; omega⟩ w (by dsimp [w']; omega)
+                        rw [hop_w]
+                        by_cases hl : (sc1.core.gates ⟨w'.val + 1, by have := w.isLt; dsimp [w']; omega⟩).lhs.val = M1 + k0.val <;>
+                          by_cases hr : (sc1.core.gates ⟨w'.val + 1, by have := w.isLt; dsimp [w']; omega⟩).rhs.val = M1 + k0.val
+                        · simp only [hl, hr, ↓reduceDIte]
+                          exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixRight_of_const _ (Op2.depLeft_fixLeftOp _ _) _, Op2.depRight_fixRightOp _ _⟩
+                        · by_cases hr2 : (sc1.core.gates ⟨w'.val + 1, by have := w.isLt; dsimp [w']; omega⟩).rhs.val < M1 + k0.val <;>
+                          · simp only [hl, hr, hr2, ↓reduceDIte]
+                            exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixLeftOp _ _, Op2.depRight_fixLeft_of_const _ hdr1 _⟩
+                        · by_cases hl2 : (sc1.core.gates ⟨w'.val + 1, by have := w.isLt; dsimp [w']; omega⟩).lhs.val < M1 + k0.val <;>
+                          · simp only [hl, hr, hl2, ↓reduceDIte]
+                            exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixRight_of_const _ hdl1 _, Op2.depRight_fixRightOp _ _⟩
+                        · by_cases hl2 : (sc1.core.gates ⟨w'.val + 1, by have := w.isLt; dsimp [w']; omega⟩).lhs.val < M1 + k0.val <;>
+                            by_cases hr2 : (sc1.core.gates ⟨w'.val + 1, by have := w.isLt; dsimp [w']; omega⟩).rhs.val < M1 + k0.val <;>
+                          · simp only [hl, hr, hl2, hr2, ↓reduceDIte]; exact (isConstOp_iff _).mpr ⟨hdl1, hdr1⟩
+                      have hmem : w' ∈ C2 := List.mem_filter.mpr ⟨List.mem_finRange w', hco2⟩
+                      rw [hC2_nil] at hmem; cases hmem
+                    · rfl
+                  have hk0_fo1 : 1 ≤ sc1.core.essFanout ⟨M1 + k0.val, by omega⟩ := by
+                    unfold GateAlive at hk0_al1; simp only [Bool.eq_false_iff.mpr hk0_out, Bool.or_false, decide_eq_true_eq] at hk0_al1
+                    exact hk0_al1
+                  have hnz : ∃ q : Fin gA, 1 ≤ sc1.core.essContrib ⟨M1 + k0.val, by omega⟩ q := by
+                    refine Classical.byContradiction (fun hno => ?_)
+                    have hz0 : sc1.core.essFanout ⟨M1 + k0.val, by omega⟩ = 0 :=
+                      (Circuit.essFanout_eq_zero_iff _ _).mpr (fun q => by have := not_exists.mp hno q; omega)
+                    omega
+                  rcases hnz with ⟨q, hq_pos⟩
+                  have hk0q : k0.val < q.val := by
+                    unfold Circuit.essContrib at hq_pos
+                    have hll := (sc1.core.gates q).lhs.isLt; have hrl := (sc1.core.gates q).rhs.isLt
+                    by_cases h1 : (sc1.core.gates q).lhs.val = M1 + k0.val
+                    · omega
+                    · by_cases h2 : (sc1.core.gates q).rhs.val = M1 + k0.val
+                      · omega
+                      · simp [beq_false_of_ne h1, beq_false_of_ne h2] at hq_pos
+                  let q' : Fin (gA - 1) := ⟨q.val - 1, by have := q.isLt; omega⟩
+                  have hq'_orig : shiftUpFin k0 q' = q := Fin.ext (by unfold shiftUpFin; dsimp [q']; simp [show ¬ (q.val - 1 < k0.val) by omega]; omega)
+                  have hq'_deg : (sc2.core.gates q').op.isDegenerate = true := by
+                    dsimp only [sc2, SemiCircuit.elimGateConst, Circuit.elimGateConst]
+                    have hnotlt : ¬ q'.val < k0.val := by dsimp [q']; omega
+                    have ⟨hop_q, hl_q, hr_q⟩ := Circuit.gates_val_eq sc1.core ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩ q (by dsimp [q']; omega)
+                    rw [Circuit.gates_elimGate_ge sc1.core k0 _ q' hnotlt]; unfold Circuit.rewriteGate; dsimp only
+                    unfold Circuit.essContrib at hq_pos; rw [← hop_q, ← hl_q, ← hr_q] at hq_pos
+                    generalize sc1.core.gates ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩ = gt at hq_pos ⊢
+                    by_cases hl : gt.lhs.val = M1 + k0.val <;> by_cases hr : gt.rhs.val = M1 + k0.val
+                    · simp only [hl, hr, ↓reduceDIte]; exact Op2.isDegenerate_fixRightOp _ _
+                    · by_cases hr2 : gt.rhs.val < M1 + k0.val <;> simp only [hl, hr, hr2, ↓reduceDIte] <;> exact Op2.isDegenerate_fixLeftOp _ _
+                    · by_cases hl2 : gt.lhs.val < M1 + k0.val <;> simp only [hl, hr, hl2, ↓reduceDIte] <;> exact Op2.isDegenerate_fixRightOp _ _
+                    · simp [beq_false_of_ne hl, beq_false_of_ne hr] at hq_pos
+                  have hq'_not_c : IsConstOp (sc2.core.gates q').op = false := by
+                    cases hc : IsConstOp (sc2.core.gates q').op; rfl
+                    exfalso; have hm : q' ∈ C2 := List.mem_filter.mpr ⟨List.mem_finRange q', hc⟩
+                    rw [hC2_nil] at hm; cases hm
+                  have hq'_not_rz : q' ∉ rz2 := by
+                    intro hmem
+                    have hq_rz : q ∈ reads_z := by
+                      have h1 := (List.mem_filter.mp hmem).2; rw [hq'_orig] at h1
+                      exact List.mem_filter.mpr ⟨List.mem_finRange q, h1⟩
+                    -- If `q ∈ reads_z`, `q` read `z` AND `k0`, so in `sc1` `q` was degenerate and `essContrib k0 q ≥ 1` ⇒ unary on `k0`,
+                    -- so deleting `k0` made `q'` CONSTANT-OP (`IsConstOp q' = true`), contradicting `hq'_not_c`!
+                    have h1 := hrz_good q hq_rz
+                    rcases h1 with hco1 | hug1
+                    · have ⟨hdl1, hdr1⟩ := (isConstOp_iff _).mp hco1
+                      unfold Circuit.essContrib at hq_pos; simp [hdl1, hdr1] at hq_pos
+                    · unfold IsGoodUnary at hug1; have hu1 := (Bool.and_eq_true _ _ |>.mp hug1).1
+                      rcases unaryOp_exact_spec (sc1.core.gates q) hu1 with ⟨_, _, hdl_imp, hdr_imp⟩
+                      have hco2 : IsConstOp (sc2.core.gates q').op = true := by
+                        dsimp only [sc2, SemiCircuit.elimGateConst, Circuit.elimGateConst]
+                        have hnotlt : ¬ q'.val < k0.val := by dsimp [q']; omega
+                        have ⟨hop_q, hl_q, hr_q⟩ := Circuit.gates_val_eq sc1.core ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩ q (by dsimp [q']; omega)
+                        rw [Circuit.gates_elimGate_ge sc1.core k0 _ q' hnotlt]; unfold Circuit.rewriteGate; dsimp only
+                        unfold Circuit.essContrib at hq_pos; rw [← hop_q, ← hl_q, ← hr_q] at hq_pos
+                        rw [← hop_q] at hdl_imp hdr_imp
+                        generalize sc1.core.gates ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩ = gt at hq_pos hdl_imp hdr_imp ⊢
+                        cases hdl : gt.op.depLeft
+                        · have hdr := hdr_imp hdl
+                          simp only [hdl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hdr, Bool.true_and] at hq_pos
+                          have hr_eq : gt.rhs.val = M1 + k0.val := by
+                            cases h : (gt.rhs.val == M1 + k0.val); simp [h] at hq_pos; exact beq_iff_eq.mp h
+                          by_cases hl : gt.lhs.val = M1 + k0.val
+                          · simp only [hl, hr_eq, ↓reduceDIte]
+                            exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixRight_of_const _ (Op2.depLeft_fixLeftOp _ _) _, Op2.depRight_fixRightOp _ _⟩
+                          · by_cases hl2 : gt.lhs.val < M1 + k0.val <;>
+                            · simp only [hl, hr_eq, hl2, ↓reduceDIte]
+                              exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixRight_of_const _ hdl _, Op2.depRight_fixRightOp _ _⟩
+                        · have hdr := hdl_imp hdl
+                          simp only [hdr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hdl, Bool.true_and] at hq_pos
+                          have hl_eq : gt.lhs.val = M1 + k0.val := by
+                            cases h : (gt.lhs.val == M1 + k0.val); simp [h] at hq_pos; exact beq_iff_eq.mp h
+                          by_cases hr : gt.rhs.val = M1 + k0.val
+                          · simp only [hl_eq, hr, ↓reduceDIte]
+                            exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixRight_of_const _ (Op2.depLeft_fixLeftOp _ _) _, Op2.depRight_fixRightOp _ _⟩
+                          · by_cases hr2 : gt.rhs.val < M1 + k0.val <;>
+                            · simp only [hl_eq, hr, hr2, ↓reduceDIte]
+                              exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixLeftOp _ _, Op2.depRight_fixLeft_of_const _ hdr _⟩
+                      rw [hco2] at hq'_not_c; cases hq'_not_c
+                  -- `q' ∉ rz2` and `q'` is unary (`IsGoodUnary` or `IsM1Unary`), adding `+10` to `20 * Ug2 + 10 * Um2`!
+                  have hq'_u : IsGoodUnary sc2.core U1 q' = true ∨ IsM1Unary sc2.core U1 q' = true := by
+                    rcases (isDegenerate_iff_const_or_unary _).mp hq'_deg with hco | hu
+                    · rw [hco] at hq'_not_c; cases hq'_not_c
+                    · unfold IsGoodUnary IsM1Unary; simp only [hu, Bool.true_and]
+                      by_cases hlt : (unarySurvWire (sc2.core.gates q')).val < M1
+                      · simp only [hlt, ↓reduceDIte]; cases U1 ⟨_, hlt⟩ <;> simp
+                      · left; simp [hlt]
+                  have hextra : 20 * rz2.length + 10 ≤ 20 * Ug2.length + 10 * Um2.length + 20 * C2.length := by
+                    have hgen : ∀ l : List (Fin (gA - 1)), l.Nodup →
+                        20 * (l.filter (fun j => sc.core.gateReads ⟨z.val, by omega⟩ (shiftUpFin k0 j))).length +
+                        (if q' ∈ l then 10 else 0) ≤
+                        20 * (l.filter (IsGoodUnary sc2.core U1)).length +
+                        10 * (l.filter (IsM1Unary sc2.core U1)).length +
+                        20 * (l.filter (fun j => IsConstOp (sc2.core.gates j).op)).length := by
+                      intro l; induction l with
+                      | nil => intro _; simp
+                      | cons a tl ih =>
+                        intro hn; rw [List.nodup_cons] at hn; have hrec := ih hn.2
+                        simp only [List.filter_cons, List.mem_cons]
+                        by_cases haq : a = q'
+                        · rw [haq] at hn ⊢
+                          have hnot_rz : sc.core.gateReads ⟨z.val, by omega⟩ (shiftUpFin k0 q') = false := by
+                            cases h : sc.core.gateReads ⟨z.val, by omega⟩ (shiftUpFin k0 q'); rfl
+                            exact absurd (List.mem_filter.mpr ⟨List.mem_finRange q', h⟩) hq'_not_rz
+                          simp only [hnot_rz, Bool.false_eq_true, ↓reduceIte, true_or]
+                          simp only [hn.1, ↓reduceIte] at hrec
+                          rcases hq'_u with hug | hum
+                          · rw [hug]; simp only [↓reduceIte, List.length_cons]
+                            cases IsM1Unary sc2.core U1 q' <;> cases IsConstOp (sc2.core.gates q').op <;> simp <;> omega
+                          · rw [hum]; simp only [↓reduceIte, List.length_cons]
+                            cases IsGoodUnary sc2.core U1 q' <;> cases IsConstOp (sc2.core.gates q').op <;> simp <;> omega
+                        · simp only [Ne.symm haq, false_or]
+                          cases hr : sc.core.gateReads ⟨z.val, by omega⟩ (shiftUpFin k0 a)
+                          · simp only [Bool.false_eq_true, ↓reduceIte]
+                            cases IsGoodUnary sc2.core U1 a <;> cases IsM1Unary sc2.core U1 a <;>
+                              cases IsConstOp (sc2.core.gates a).op <;> simp <;> omega
+                          · simp only [↓reduceIte, List.length_cons]
+                            have hmem : shiftUpFin k0 a ∈ reads_z := List.mem_filter.mpr ⟨List.mem_finRange _, hr⟩
+                            rcases hrz_pres a hmem with hco | hug
+                            · rw [hco]; simp only [↓reduceIte, List.length_cons]
+                              cases IsGoodUnary sc2.core U1 a <;> cases IsM1Unary sc2.core U1 a <;> simp <;> omega
+                            · rw [hug]; simp only [↓reduceIte, List.length_cons]
+                              cases IsM1Unary sc2.core U1 a <;> cases IsConstOp (sc2.core.gates a).op <;> simp <;> omega
+                    have h := hgen (List.finRange (gA - 1)) (List.nodup_finRange (gA - 1))
+                    simp only [List.mem_finRange, ↓reduceIte] at h; exact h
+                  omega
+              have hpot_all : sc2.potU U1 + ((41 + 20 * degL sc.es z) + 20) ≤ sc.pot := by omega
+              have hdrop_all : 111 ≤ ((41 + 20 * degL sc.es z) + 20) +
+                  (20 * Ug2.length + 10 * Um2.length + 20 * C2.length +
+                    10 * max (C2.length - (C2.length - W_free.length)) (if true = true ∧ C2 ≠ [] then 1 else 0)) := by
+                rw [hrz2_len, hrz_len] at hbase_sweep; omega
+              exact BranchResult.mono hdrop_all (BranchResult.shift hpot_all hsweep)
+          · -- `((sc.es j0).bias ^^ cv) = !d_const`! Then `k0` evaluates to `Op2.applyNeg neg_u (wires l)`!
+            have hnot_dc : ((sc.es j0).bias ^^ cv) = !d_const := by
+              cases h1 : ((sc.es j0).bias ^^ cv) <;> cases d_const <;> simp [h1] at hdc ⊢
+            simp only [beq_false_of_ne hdc, Bool.false_eq_true, ↓reduceIte]
+            have hk0_lin : ∀ x, inVariety ps' x = true →
+                sc1.core.evalWire (fun i => (sc1.wires i).eval x) ⟨M1 + k0.val, by omega⟩ =
+                  Op2.applyNeg neg_u ((sc.wires l).eval x) := by
+              intro x hx; rw [hgate1 x hx k0, hk0_eval cv x hx, hnot_dc]; exact h_du _
+            have hgA_pos : 1 ≤ gA := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k0)
+            have hU1_le_net : ((List.finRange M1).filter U1).length ≤ M1 - gL1 := by
+              have h1 : ((List.finRange M1).filter U1).length ≤ sc1.countMle1 := by
+                unfold SemiCircuit.countMle1
+                have hgen : ∀ l : List (Fin M1), (l.filter U1).length ≤ (l.filter sc1.isMle1).length := by
+                  intro l; induction l with
+                  | nil => simp
+                  | cons a tl ih =>
+                    simp only [List.filter_cons]; cases hu : U1 a
+                    · simp only [Bool.false_eq_true, ↓reduceIte]; cases sc1.isMle1 a <;> simp <;> omega
+                    · rw [hU1_m1 a hu]; simp only [↓reduceIte, List.length_cons]; omega
+                exact hgen (List.finRange M1)
+              exact Nat.le_trans h1 sc1.countMle1_le_netV
+            let rz2 := (List.finRange (gA - 1)).filter (fun j => sc.core.gateReads ⟨z.val, by omega⟩ (shiftUpFin k0 j))
+            have hrz2_len : rz2.length = reads_z.length := by
+              by_cases hg2 : 2 ≤ gA
+              · have h1 : rz2.length ≤ reads_z.length := by
+                  have hsh_inj : ∀ a b : Fin (gA - 1), shiftUpFin k0 a = shiftUpFin k0 b → a = b := by
+                    intro a b heq; apply Fin.ext; have hv := congrArg Fin.val heq; unfold shiftUpFin at hv; dsimp only at hv
+                    by_cases ha : a.val < k0.val <;> by_cases hb : b.val < k0.val <;> simp [ha, hb] at hv <;> omega
+                  have hcov := nodup_length_le_of_cover' (fun x => x) (rz2.map (shiftUpFin k0)) reads_z
+                    (by
+                      have hgen : ∀ l : List (Fin (gA - 1)), l.Nodup → (l.map (shiftUpFin k0)).Nodup := by
+                        intro l; induction l with
+                        | nil => intro _; simp
+                        | cons a tl ih =>
+                          intro hn; rw [List.nodup_cons] at hn; simp only [List.map_cons, List.nodup_cons, List.mem_map]
+                          exact ⟨fun ⟨b, hb, heq⟩ => hn.1 (hsh_inj b a heq ▸ hb), ih hn.2⟩
+                      exact hgen rz2 (nodup_filter_wq _ _ (List.nodup_finRange (gA - 1))))
+                    (fun a ha => by
+                      rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
+                      exact ⟨shiftUpFin k0 j, List.mem_filter.mpr ⟨List.mem_finRange _, (List.mem_filter.mp hj).2⟩, rfl⟩)
+                  rw [List.length_map] at hcov; exact hcov
+                have h2 : reads_z.length ≤ rz2.length := by
+                  have hcov := nodup_length_le_of_cover' (fun x => x) (reads_z.map (shiftDownFin hg2 k0)) rz2
+                    (by
+                      have hgen : ∀ l : List (Fin gA), l.Nodup → (∀ a ∈ l, a ≠ k0) → (l.map (shiftDownFin hg2 k0)).Nodup := by
+                        intro l; induction l with
+                        | nil => intro _ _; simp
+                        | cons a tl ih =>
+                          intro hn hne; rw [List.nodup_cons] at hn; simp only [List.map_cons, List.nodup_cons, List.mem_map]
+                          exact ⟨fun ⟨b, hb, heq⟩ => hn.1 (shiftDownFin_inj hg2 k0 b a (hne b (List.mem_cons_of_mem _ hb))
+                            (hne a List.mem_cons_self) heq ▸ hb), ih hn.2 (fun y hy => hne y (List.mem_cons_of_mem _ hy))⟩
+                      exact hgen reads_z (nodup_filter_wq _ _ (List.nodup_finRange gA))
+                        (fun a ha heq => hk0_not_rz (heq ▸ ha)))
+                    (fun a ha => by
+                      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
+                      have hkne : k ≠ k0 := fun heq => hk0_not_rz (heq ▸ hk)
+                      refine ⟨shiftDownFin hg2 k0 k, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, rfl⟩
+                      rw [shiftUpFin_shiftDownFin hg2 k0 k hkne]; exact (List.mem_filter.mp hk).2)
+                  rw [List.length_map] at hcov; exact hcov
+                omega
+              · have hrz0 : reads_z = [] := by
+                  cases h : reads_z with
+                  | nil => rfl
+                  | cons a _ =>
+                    have ha : a ∈ reads_z := by rw [h]; exact List.mem_cons_self
+                    have : a = k0 := Fin.ext (by have := a.isLt; have := k0.isLt; omega)
+                    exact absurd (this ▸ ha) hk0_not_rz
+                have hrz20 : rz2 = [] := by
+                  cases h : rz2 with
+                  | nil => rfl
+                  | cons a _ => have := a.isLt; omega
+                rw [hrz0, hrz20]; rfl
+            have hfinish_101 : ∀ (sc2 : SemiCircuit n M1 gL1 (gA - 1)), sc2.ValidOn ps' f →
+                (∀ i : Fin M1, U1 i = true → sc2.isMle1 i = true) →
+                sc2.potU U1 + 20 ≤ sc1.potU U1 →
+                (∀ j : Fin (gA - 1), shiftUpFin k0 j ∈ reads_z →
+                  IsConstOp (sc2.core.gates j).op = true ∨ IsGoodUnary sc2.core U1 j = true) →
+                BranchResult ps' f sc.pot 101 := by
+              intro sc2 hval2 hU2_m1 hpot2 hrz_pres
+              have hdead_triv : ((List.finRange (gA - 1)).filter (fun j => !GateAlive sc2.core j)).length ≤ gA - 1 := by
+                have h := list_filter_split_length (fun j => !GateAlive sc2.core j) (List.finRange (gA - 1))
+                rw [List.length_finRange] at h; omega
+              have hsweep := elim_deg_sweep_U hm1 sc2 hval2 U1 hU2_m1 (gA - 1) false hdead_triv (fun h => by cases h)
+              have hbase : 20 * rz2.length ≤
+                  20 * ((List.finRange (gA - 1)).filter (IsGoodUnary sc2.core U1)).length +
+                  10 * ((List.finRange (gA - 1)).filter (IsM1Unary sc2.core U1)).length +
+                  20 * ((List.finRange (gA - 1)).filter (fun j => IsConstOp (sc2.core.gates j).op)).length := by
+                have hgen : ∀ l : List (Fin (gA - 1)),
+                    20 * (l.filter (fun j => sc.core.gateReads ⟨z.val, by omega⟩ (shiftUpFin k0 j))).length ≤
+                    20 * (l.filter (IsGoodUnary sc2.core U1)).length +
+                    10 * (l.filter (IsM1Unary sc2.core U1)).length +
+                    20 * (l.filter (fun j => IsConstOp (sc2.core.gates j).op)).length := by
+                  intro l; induction l with
+                  | nil => simp
+                  | cons a tl ih =>
+                    simp only [List.filter_cons]
+                    cases hr : sc.core.gateReads ⟨z.val, by omega⟩ (shiftUpFin k0 a)
+                    · simp only [Bool.false_eq_true, ↓reduceIte]
+                      cases IsGoodUnary sc2.core U1 a <;> cases IsM1Unary sc2.core U1 a <;>
+                        cases IsConstOp (sc2.core.gates a).op <;> simp <;> omega
+                    · simp only [↓reduceIte, List.length_cons]
+                      have hmem : shiftUpFin k0 a ∈ reads_z := List.mem_filter.mpr ⟨List.mem_finRange _, hr⟩
+                      rcases hrz_pres a hmem with hco | hug
+                      · rw [hco]; simp only [↓reduceIte, List.length_cons]
+                        cases IsGoodUnary sc2.core U1 a <;> cases IsM1Unary sc2.core U1 a <;> simp <;> omega
+                      · rw [hug]; simp only [↓reduceIte, List.length_cons]
+                        cases IsM1Unary sc2.core U1 a <;> cases IsConstOp (sc2.core.gates a).op <;> simp <;> omega
+                exact hgen (List.finRange (gA - 1))
+              have hpot_all : sc2.potU U1 + ((41 + 20 * degL sc.es z) + 20) ≤ sc.pot := by omega
+              rw [hrz2_len, hrz_len] at hbase
+              exact BranchResult.mono (by omega) (BranchResult.shift hpot_all hsweep)
+            cases hstl : stat1 l with
+            | inl bL =>
+              let cv0 := Op2.applyNeg neg_u bL
+              have hk0_c : ∀ x, inVariety ps' x = true →
+                  sc1.core.evalWire (fun i => (sc1.wires i).eval x) ⟨M1 + k0.val, by omega⟩ = cv0 := by
+                intro x hx; rw [hk0_lin x hx]; have hs := hstat1 x hx l; rw [hstl] at hs; rw [hs]
+              let sc2 := sc1.elimGateConst hm1 k0 cv0
+              apply hfinish_101 sc2 (sc1.validOn_elimGateConst hm1 hval1 k0 cv0 hk0_c)
+                (fun i hi => sc1.isMle1_elimGateConst_mono hm1 k0 cv0 i (hU1_m1 i hi))
+                (by unfold SemiCircuit.potU; omega)
+              exact fun j hj => deg_elimGateConst_pres hm1 sc1.core U1 k0 cv0 j (hrz_good (shiftUpFin k0 j) hj)
+            | inr pL =>
+              rcases pL with ⟨l1, negL⟩
+              have hU1_l1 : U1 l1 = false := by
+                cases h : U1 l1
+                · rfl
+                · exfalso
+                  have ⟨hm1_u, hne_z⟩ : sc.isMle1 (emb1 l1) = true ∧ emb1 l1 ≠ z := by
+                    dsimp only [U1] at h; simp [Bool.and_eq_true, bne_iff_ne] at h; exact h
+                  rcases hsurv1 (emb1 l1) hne_z hm1_u with ⟨i1', heq1', _, _, huniq1', _, _⟩
+                  have hl1_eq : l1 = i1' := hinj1 _ _ heq1'.symm
+                  rw [hl1_eq] at hstl
+                  have hl_eq : l = emb1 l1 := huniq1' l negL hstl
+                  have ⟨hlm, _⟩ := hRegB k0 (hl0 ▸ l.isLt) (hr0 ▸ r.isLt)
+                  have : (⟨(sc.core.gates k0).lhs.val, hl0 ▸ l.isLt⟩ : Fin M) = l := Fin.ext hl0
+                  rw [this, hl_eq, hm1_u] at hlm; cases hlm
+              let rwL : Fin (M1 + k0.val) := ⟨l1.val, by have := l1.isLt; omega⟩
+              let rnegL : Bool := neg_u ^^ negL
+              have hrepL : ∀ x, inVariety ps' x = true →
+                  sc1.core.evalWire (fun i => (sc1.wires i).eval x) ⟨M1 + k0.val, by omega⟩ =
+                    Op2.applyNeg rnegL (sc1.core.evalWire (fun i => (sc1.wires i).eval x) ⟨rwL.val, by omega⟩) := by
+                intro x hx; rw [hk0_lin x hx]
+                have hs := hstat1 x hx l; rw [hstl] at hs; rw [hs]
+                rw [Circuit.evalWire_input_of_lt _ _ _ (by dsimp [rwL]; exact l1.isLt)]
+                dsimp only [rnegL, Op2.applyNeg]
+                cases neg_u <;> cases negL <;> cases (sc1.wires l1).eval x <;> rfl
+              let sc2 := sc1.elimGateWire k0 rwL rnegL
+              apply hfinish_101 sc2 (sc1.validOn_elimGateWire hval1 k0 rwL rnegL hrepL)
+                (fun i hi => sc1.isMle1_elimGateWire_ne k0 rwL rnegL i
+                  (fun heq => by have : i = l1 := Fin.ext heq; rw [this, hU1_l1] at hi; cases hi) (hU1_m1 i hi))
+                (by unfold SemiCircuit.potU; omega)
+              exact fun j hj => deg_elimGateWire_pres sc1.core U1 k0 rwL rnegL
+                (fun _ => hU1_l1) j (hrz_good (shiftUpFin k0 j) hj)
+    -- Combine the two `z` branches!
+    have h0 := hside false
+    have h1 := hside true
+    have heq0 : QuadPoly.ofAff ((sc.wires z).addConst false) = pz := by
+      dsimp only [pz]; congr 1; rcases sc.wires z with ⟨m, b⟩; unfold AffForm.addConst; simp
+    have heq1 : QuadPoly.ofAff ((sc.wires z).addConst true) = pz.not := by
+      dsimp only [pz]; rcases sc.wires z with ⟨m, b⟩; unfold QuadPoly.ofAff QuadPoly.not AffForm.addConst; simp
+    rw [heq0] at h0; rw [heq1] at h1
+    cases hb : (sc.es j0).bias <;> cases hd : d_const <;> simp [hb, hd] at h0 h1
+    · exact goodBranch_111_101 pz (QuadPoly.RankAtMostTwo.ofAff _) h0 h1
+    · exact goodBranch_101_111 pz (QuadPoly.RankAtMostTwo.ofAff _) h0 h1
+    · exact goodBranch_101_111 pz (QuadPoly.RankAtMostTwo.ofAff _) h0 h1
+    · exact goodBranch_111_101 pz (QuadPoly.RankAtMostTwo.ofAff _) h0 h1
+
+theorem q_branch_universal {n M gL gA : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {sc : SemiCircuit n M gL gA} (hM : SemiCircuit.MinimalSC ps f M gL gA sc)
+    (k0 kQ : Fin gA) (l r z : Fin M) (hlr : l ≠ r)
+    (hl0 : (sc.core.gates k0).lhs.val = l.val) (hr0 : (sc.core.gates k0).rhs.val = r.val)
+    (hnosh : ∀ j : Fin gL, ¬ ((sc.es j).has l = true ∧ (sc.es j).has r = true))
+    (hl_df : degL sc.es l + sc.core.fanout ⟨l.val, by omega⟩ ≤ 2)
+    (hl_out : sc.core.isOutWire_bool ⟨l.val, by omega⟩ = false)
+    (hr_df : degL sc.es r + sc.core.fanout ⟨r.val, by omega⟩ ≤ 2)
+    (hr_out : sc.core.isOutWire_bool ⟨r.val, by omega⟩ = false)
+    (hfo0 : sc.core.fanout ⟨M + k0.val, by omega⟩ = 1)
+    (hout0 : sc.core.isOutWire_bool ⟨M + k0.val, by omega⟩ = false)
+    (hQxor : (sc.core.gates kQ).op.isXor = true)
+    (hQin : ((sc.core.gates kQ).lhs.val = M + k0.val ∧ (sc.core.gates kQ).rhs.val = z.val) ∨
+            ((sc.core.gates kQ).rhs.val = M + k0.val ∧ (sc.core.gates kQ).lhs.val = z.val))
+    (hzm1 : sc.isMle1 z = true) :
+    GoodBranch ps f sc.pot := by
+  have hm : 0 < M := hM.pos_M_of_pos_gA (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k0))
+  have hk0Q : k0.val < kQ.val := by
+    rcases hQin with ⟨h1, _⟩ | ⟨h1, _⟩
+    · have := (sc.core.gates kQ).lhs.isLt; omega
+    · have := (sc.core.gates kQ).rhs.isLt; omega
+  have hzl : z ≠ l := fun heq => hM.no_collapseComp_top k0 kQ (hl0 ▸ l.isLt) (hr0 ▸ r.isLt) hfo0 hout0
+    (by rcases hQin with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1)
+    (by rcases hQin with ⟨h1, h2⟩ | ⟨h1, h2⟩
+        · exact Or.inl ⟨h1, Or.inl (by rw [h2, hl0, heq])⟩
+        · exact Or.inr ⟨h1, Or.inl (by rw [h2, hl0, heq])⟩)
+  have hzr : z ≠ r := fun heq => hM.no_collapseComp_top k0 kQ (hl0 ▸ l.isLt) (hr0 ▸ r.isLt) hfo0 hout0
+    (by rcases hQin with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1)
+    (by rcases hQin with ⟨h1, h2⟩ | ⟨h1, h2⟩
+        · exact Or.inl ⟨h1, Or.inr (by rw [h2, hr0, heq])⟩
+        · exact Or.inr ⟨h1, Or.inr (by rw [h2, hr0, heq])⟩)
+  let pQ : QuadPoly n :=
+    (QuadPoly.ofOp2Aff (sc.core.gates k0).op (sc.wires l) (sc.wires r)).xor
+      ((QuadPoly.ofAff (sc.wires z)).xor (QuadPoly.const (sc.core.gates kQ).op.f00))
+  have hpQ_eval : ∀ x : Fin n → Bool,
+      pQ.eval x = sc.core.evalWire (fun u => (sc.wires u).eval x) ⟨M + kQ.val, by omega⟩ := by
+    intro x
+    dsimp only [pQ]
+    rw [QuadPoly.eval_xor, QuadPoly.eval_xor, QuadPoly.eval_ofOp2Aff, QuadPoly.eval_ofAff, QuadPoly.eval_const]
+    rw [Circuit.evalWire_gate, Op2.eval_xor_f00 _ hQxor]
+    have hg0 : sc.core.evalWire (fun u => (sc.wires u).eval x) ⟨M + k0.val, by omega⟩ =
+        (sc.core.gates k0).op.eval ((sc.wires l).eval x) ((sc.wires r).eval x) := by
+      rw [Circuit.evalWire_gate]
+      have h1 : sc.core.evalWire (fun u => (sc.wires u).eval x) (Circuit.castWire k0.isLt (sc.core.gates k0).lhs) = (sc.wires l).eval x := by
+        rw [Circuit.evalWire_input_of_lt _ _ _ (by dsimp [Circuit.castWire]; omega)]
+        exact congrArg (fun u => (sc.wires u).eval x) (Fin.ext hl0)
+      have h2 : sc.core.evalWire (fun u => (sc.wires u).eval x) (Circuit.castWire k0.isLt (sc.core.gates k0).rhs) = (sc.wires r).eval x := by
+        rw [Circuit.evalWire_input_of_lt _ _ _ (by dsimp [Circuit.castWire]; omega)]
+        exact congrArg (fun u => (sc.wires u).eval x) (Fin.ext hr0)
+      rw [h1, h2]
+    rcases hQin with ⟨h1, h2⟩ | ⟨h1, h2⟩
+    · have ha : sc.core.evalWire (fun u => (sc.wires u).eval x) (Circuit.castWire kQ.isLt (sc.core.gates kQ).lhs) =
+          sc.core.evalWire (fun u => (sc.wires u).eval x) ⟨M + k0.val, by omega⟩ :=
+        congrArg (sc.core.evalWire _) (Fin.ext h1)
+      have hb : sc.core.evalWire (fun u => (sc.wires u).eval x) (Circuit.castWire kQ.isLt (sc.core.gates kQ).rhs) =
+          (sc.wires z).eval x := by
+        rw [Circuit.evalWire_input_of_lt _ _ _ (by dsimp [Circuit.castWire]; omega)]
+        exact congrArg (fun u => (sc.wires u).eval x) (Fin.ext h2)
+      rw [ha, hb, hg0]
+      cases (sc.core.gates kQ).op.f00 <;> cases (sc.core.gates k0).op.eval ((sc.wires l).eval x) ((sc.wires r).eval x) <;>
+        cases (sc.wires z).eval x <;> rfl
+    · have ha : sc.core.evalWire (fun u => (sc.wires u).eval x) (Circuit.castWire kQ.isLt (sc.core.gates kQ).lhs) =
+          (sc.wires z).eval x := by
+        rw [Circuit.evalWire_input_of_lt _ _ _ (by dsimp [Circuit.castWire]; omega)]
+        exact congrArg (fun u => (sc.wires u).eval x) (Fin.ext h2)
+      have hb : sc.core.evalWire (fun u => (sc.wires u).eval x) (Circuit.castWire kQ.isLt (sc.core.gates kQ).rhs) =
+          sc.core.evalWire (fun u => (sc.wires u).eval x) ⟨M + k0.val, by omega⟩ :=
+        congrArg (sc.core.evalWire _) (Fin.ext h1)
+      rw [ha, hb, hg0]
+      cases (sc.core.gates kQ).op.f00 <;> cases (sc.core.gates k0).op.eval ((sc.wires l).eval x) ((sc.wires r).eval x) <;>
+        cases (sc.wires z).eval x <;> rfl
+  by_cases hQout : sc.core.isOutWire_bool ⟨M + kQ.val, by omega⟩ = true
+  · -- `kQ` is output wire ⇒ BOTH branches make `f` constant!
+    have hconst : ∀ (ps' : List (QuadPoly n)) (cq : Bool),
+        (∀ x, inVariety ps' x = true → inVariety ps x = true ∧ pQ.eval x = cq) →
+        BranchResult ps' f sc.pot 102 := by
+      intro ps' cq hps'; left
+      unfold Circuit.isOutWire_bool at hQout
+      cases hco : sc.core.out with
+      | const b => exact ⟨b, fun x hx => by rw [← hM.valid.2 x (hps' x hx).1]; unfold Circuit.eval; rw [hco]⟩
+      | wire ow neg =>
+        rw [hco] at hQout; have how : ow.val = M + kQ.val := beq_iff_eq.mp hQout
+        refine ⟨Op2.applyNeg neg cq, fun x hx => ?_⟩
+        rw [← hM.valid.2 x (hps' x hx).1]; unfold Circuit.eval; rw [hco]; dsimp only
+        have : ow = ⟨M + kQ.val, by omega⟩ := Fin.ext how
+        rw [this, ← hpQ_eval x, (hps' x hx).2]
+    exact goodBranch_102_102 pQ ((QuadPoly.RankAtMostTwo.ofGate _ _ _).xorWireConst _ _)
+      (hconst (pQ :: ps) false (fun x hx => let h := (inVariety_cons_iff _ _ x).mp hx; ⟨h.2, h.1⟩))
+      (hconst (pQ.not :: ps) true (fun x hx => let h := (inVariety_cons_not_iff _ _ x).mp hx; ⟨h.2, h.1⟩))
+  · have houtQ_f : sc.core.isOutWire_bool ⟨M + kQ.val, by omega⟩ = false := Bool.eq_false_iff.mpr hQout
+    have hfoQ_pos : 1 ≤ sc.core.fanout ⟨M + kQ.val, by omega⟩ := by
+      rcases hM.all_alive kQ with h | h; exact h; rw [houtQ_f] at h; cases h
+    -- Common 4-step preparation on branch `(ps', cq)`: delete `kQ = cq` (`+20`), dead `k0` (`+20`), dead `z` (`+31`), and `(l, r)` (`≥ +20`)!
+    have hdl_z : degL sc.es z = 0 := by
+      unfold SemiCircuit.isMle1 at hzm1; simp only [Bool.and_eq_true, beq_iff_eq] at hzm1; exact hzm1.1.1
+    have hfo_z_le1 : sc.core.essFanout ⟨z.val, by omega⟩ ≤ 1 := by
+      unfold SemiCircuit.isMle1 at hzm1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hzm1; exact hzm1.1.2
+    have hout_z : sc.core.isOutWire_bool ⟨z.val, by omega⟩ = false := by
+      unfold SemiCircuit.isMle1 at hzm1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzm1; exact hzm1.2
+    have hz_ec_Q : 1 ≤ sc.core.essContrib ⟨z.val, by omega⟩ kQ := by
+      have ⟨hdl, hdr⟩ := (Op2.nonDegenerate_iff_depBoth _).mp (hM.all_nonDeg kQ)
+      unfold Circuit.essContrib; rcases hQin with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [hdl, hdr, h]
+    have hk0_ec_Q : 1 ≤ sc.core.essContrib ⟨M + k0.val, by omega⟩ kQ := by
+      have ⟨hdl, hdr⟩ := (Op2.nonDegenerate_iff_depBoth _).mp (hM.all_nonDeg kQ)
+      unfold Circuit.essContrib; rcases hQin with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [hdl, hdr, h]
+    have hfo0' : sc.core.essFanout ⟨M + k0.val, by omega⟩ = 1 := by rw [hM.essFanout_eq_fanout, hfo0]
+    have hk0_only_Q : ∀ j : Fin gA, j ≠ kQ → sc.core.essContrib ⟨M + k0.val, by omega⟩ j = 0 :=
+      SemiCircuit.essContrib_zero_of_ne_of_le sc.core ⟨M + k0.val, by omega⟩ kQ (by omega)
+    have hl_ec_0 : 1 ≤ sc.core.essContrib ⟨l.val, by omega⟩ k0 := by
+      have ⟨hdl, _⟩ := (Op2.nonDegenerate_iff_depBoth _).mp (hM.all_nonDeg k0)
+      unfold Circuit.essContrib; simp [hdl, hl0]
+    have hr_ec_0 : 1 ≤ sc.core.essContrib ⟨r.val, by omega⟩ k0 := by
+      have ⟨_, hdr⟩ := (Op2.nonDegenerate_iff_depBoth _).mp (hM.all_nonDeg k0)
+      unfold Circuit.essContrib; simp [hdr, hr0]
+    let k0' : Fin (gA - 1) := ⟨k0.val, by omega⟩
+    have hprep : ∀ (ps' : List (QuadPoly n)) (cq : Bool),
+        (∀ x, inVariety ps' x = true → inVariety ps x = true ∧ pQ.eval x = cq) →
+        let sc1 := sc.elimGateConst hm kQ cq
+        let sc2 := sc1.elimGateConst hm k0' false
+        (∃ b : Bool, ∀ x, inVariety ps' x = true → f x = b) ∨
+        ∃ (M4 gL4 : Nat) (_hm4 : 0 < M4) (sc4 : SemiCircuit n M4 gL4 (gA - 1 - 1))
+          (emb4 : Fin M4 → Fin M) (U4 : Fin M4 → Bool),
+          sc4.ValidOn ps' f ∧
+          sc4.potU U4 + 91 ≤ sc.pot ∧
+          (∀ i : Fin M4, U4 i = true → sc4.isMle1 i = true) ∧
+          (∀ i : Fin M4, U4 i = true → sc.isMle1 (emb4 i) = true ∨ (emb4 i = l ∧ degL sc.es l = 0) ∨ (emb4 i = r ∧ degL sc.es r = 0)) ∧
+          (∀ i : Fin M4, sc.isMle1 (emb4 i) = true → U4 i = true) ∧
+          (∀ i1 i2, emb4 i1 = emb4 i2 → i1 = i2) ∧
+          (∀ u : Fin M, u ≠ z → u ≠ l → u ≠ r → ∃ i : Fin M4, emb4 i = u) ∧
+          (∀ u : Fin M, (u = l ∨ u = r) → sc.isMle1 u = false → degL sc.es u = 0 →
+            ∃ i : Fin M4, emb4 i = u ∧ U4 i = true) ∧
+          (∀ i : Fin M4, degL sc4.es i ≤ degL sc.es (emb4 i)) ∧
+          (∀ i : Fin M4, ∀ j : Fin (gA - 1 - 1), sc4.core.essContrib ⟨i.val, by omega⟩ j ≤ sc2.core.essContrib ⟨(emb4 i).val, by omega⟩ j) ∧
+          (∀ i : Fin M4, sc4.core.isOutWire_bool ⟨i.val, by omega⟩ = sc.core.isOutWire_bool ⟨(emb4 i).val, by omega⟩) ∧
+          (∀ j : Fin (gA - 1 - 1), (sc4.core.gates j).op = (sc2.core.gates j).op) := by
+      intro ps' cq hps' sc1 sc2
+      have hval_ps' : sc.ValidOn ps' f :=
+        ⟨fun x hx j => hM.valid.1 x (hps' x hx).1 j, fun x hx => hM.valid.2 x (hps' x hx).1⟩
+      have hval1 : sc1.ValidOn ps' f := sc.validOn_elimGateConst hm hval_ps' kQ cq
+        (fun x hx => by rw [← hpQ_eval x]; exact (hps' x hx).2)
+      -- `k0'` is dead in `sc1`!
+      have hk0'_fo0 : sc1.core.essFanout ⟨M + k0'.val, by omega⟩ = 0 := by
+        apply (Circuit.essFanout_eq_zero_iff _ _).mpr; intro j
+        have hle := (essContrib_elimGateConst_gate hm sc.core kQ cq k0' j k0 (shiftUpFin kQ j)
+          (Fin.ext (by unfold shiftUpFin; dsimp [k0']; simp [hk0Q])) rfl).1
+        have hne : shiftUpFin kQ j ≠ kQ := by
+          intro heq; have hv := congrArg Fin.val heq; unfold shiftUpFin at hv; dsimp only at hv
+          by_cases h : j.val < kQ.val <;> simp [h] at hv <;> omega
+        have h0 := hk0_only_Q (shiftUpFin kQ j) hne
+        dsimp only [sc1, SemiCircuit.elimGateConst]; omega
+      have hk0'_out0 : sc1.core.isOutWire_bool ⟨M + k0'.val, by omega⟩ = false := by
+        dsimp only [sc1, SemiCircuit.elimGateConst]
+        rw [isOutWire_elimGateConst_gate hm sc.core kQ cq k0' k0
+          (Fin.ext (by unfold shiftUpFin; dsimp [k0']; simp [hk0Q]))]; exact hout0
+      have hval2 : sc2.ValidOn ps' f := sc1.validOn_elimEssDeadGate hm hval1 k0' hk0'_fo0 hk0'_out0
+      have hU2_m1 : ∀ i : Fin M, sc.isMle1 i = true → sc2.isMle1 i = true := fun i hi =>
+        sc1.isMle1_elimGateConst_mono hm k0' false i (sc.isMle1_elimGateConst_mono hm kQ cq i hi)
+      have hpot2 : sc2.potU sc.isMle1 + 40 ≤ sc.pot := by
+        have h1 := sc.pot_add_10_mle1
+        have hcnt : ((List.finRange M).filter sc.isMle1).length ≤ M - gL := sc.countMle1_le_netV
+        have hgA2 : 2 ≤ gA := by have := kQ.isLt; omega
+        unfold SemiCircuit.countMle1 at h1
+        unfold SemiCircuit.potU
+        omega
+      -- In `sc2`, `z` is DEAD (`degL = 0, essFanout = 0, ¬isOut`), and `l, r` have `degL + essFanout ≤ 1, ¬isOut`!
+      have hz_fo1 : sc1.core.essFanout ⟨z.val, by omega⟩ = 0 := by
+        have h := Circuit.essFanout_elimGateConst_add_le hm sc.core kQ cq z
+        dsimp only [sc1, SemiCircuit.elimGateConst, Circuit.elimGateConst]; omega
+      have hz_fo2 : sc2.core.essFanout ⟨z.val, by omega⟩ = 0 := by
+        have h := Circuit.essFanout_elimGateConst_add_le hm sc1.core k0' false z
+        dsimp only [sc2, SemiCircuit.elimGateConst, Circuit.elimGateConst]; omega
+      have hz_out2 : sc2.core.isOutWire_bool ⟨z.val, by omega⟩ = false := by
+        dsimp only [sc2, sc1, SemiCircuit.elimGateConst, Circuit.elimGateConst]
+        rw [Circuit.isOutWire_elimGateConst, Circuit.isOutWire_elimGateConst]; exact hout_z
+      have hl_ec1_0 : sc1.core.essContrib ⟨l.val, by omega⟩ k0' = sc.core.essContrib ⟨l.val, by omega⟩ k0 := by
+        dsimp only [sc1, SemiCircuit.elimGateConst, Circuit.elimGateConst]; unfold Circuit.essContrib
+        rw [Circuit.gates_elimGate_lt sc.core kQ _ k0' hk0Q]
+      have hr_ec1_0 : sc1.core.essContrib ⟨r.val, by omega⟩ k0' = sc.core.essContrib ⟨r.val, by omega⟩ k0 := by
+        dsimp only [sc1, SemiCircuit.elimGateConst, Circuit.elimGateConst]; unfold Circuit.essContrib
+        rw [Circuit.gates_elimGate_lt sc.core kQ _ k0' hk0Q]
+      have hl_fo2 : sc2.core.essFanout ⟨l.val, by omega⟩ + 1 ≤ sc.core.fanout ⟨l.val, by omega⟩ := by
+        have h1 := Circuit.essFanout_elimGateConst_add_le hm sc.core kQ cq l
+        have h2 := Circuit.essFanout_elimGateConst_add_le hm sc1.core k0' false l
+        rw [hM.essFanout_eq_fanout] at h1
+        dsimp only [sc2, sc1, SemiCircuit.elimGateConst, Circuit.elimGateConst] at h2 hl_ec1_0 ⊢; omega
+      have hr_fo2 : sc2.core.essFanout ⟨r.val, by omega⟩ + 1 ≤ sc.core.fanout ⟨r.val, by omega⟩ := by
+        have h1 := Circuit.essFanout_elimGateConst_add_le hm sc.core kQ cq r
+        have h2 := Circuit.essFanout_elimGateConst_add_le hm sc1.core k0' false r
+        rw [hM.essFanout_eq_fanout] at h1
+        dsimp only [sc2, sc1, SemiCircuit.elimGateConst, Circuit.elimGateConst] at h2 hr_ec1_0 ⊢; omega
+      -- Step 3: process `(l, r)` on `sc2` (`≥ +20`, where `sc2.es = sc.es` so `hnosh` holds directly!)
+      have hl_out2 : sc2.core.isOutWire_bool ⟨l.val, by omega⟩ = false := by
+        dsimp only [sc2, sc1, SemiCircuit.elimGateConst, Circuit.elimGateConst]
+        rw [Circuit.isOutWire_elimGateConst, Circuit.isOutWire_elimGateConst]; exact hl_out
+      have hr_out2 : sc2.core.isOutWire_bool ⟨r.val, by omega⟩ = false := by
+        dsimp only [sc2, sc1, SemiCircuit.elimGateConst, Circuit.elimGateConst]
+        rw [Circuit.isOutWire_elimGateConst, Circuit.isOutWire_elimGateConst]; exact hr_out
+      have hl_dead2 : sc.isMle1 l = true → degL sc2.es l = 0 ∧ sc2.core.essFanout ⟨l.val, by omega⟩ = 0 := by
+        intro hm1; unfold SemiCircuit.isMle1 at hm1
+        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm1
+        rw [hM.essFanout_eq_fanout] at hm1; exact ⟨hm1.1.1, by omega⟩
+      have hr_dead2 : sc.isMle1 r = true → degL sc2.es r = 0 ∧ sc2.core.essFanout ⟨r.val, by omega⟩ = 0 := by
+        intro hm1; unfold SemiCircuit.isMle1 at hm1
+        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm1
+        rw [hM.essFanout_eq_fanout] at hm1; exact ⟨hm1.1.1, by omega⟩
+      rcases drop_top_inputs_potU hm sc2 hval2 sc.isMle1 hU2_m1 l r hlr
+        (fun j hj => by dsimp only [sc2, sc1, SemiCircuit.elimGateConst] at hj ⊢; cases h : (sc.es j).has r; rfl; exact False.elim (hnosh j ⟨hj, h⟩))
+        (by change degL sc.es l + sc2.core.essFanout ⟨l.val, by omega⟩ ≤ 1; omega)
+        (by change degL sc.es r + sc2.core.essFanout ⟨r.val, by omega⟩ ≤ 1; omega)
+        hl_out2 hr_out2 hl_dead2 hr_dead2 with hcb |
+        ⟨M3, gL3, hm3, sc3, emb3, U3, hval3, hpot3, hU3_m1, hU3_sub, hU3_sup, hinj3, hsurj3, hstay3,
+         hdeg_le3, hcon3, hout3, _, _, _, hop3⟩
+      · exact Or.inl hcb
+      · have hlr_ge20 : 20 ≤
+            (if sc.isMle1 l then 31 else if (degL sc2.es l == 1) && (sc2.core.essFanout ⟨l.val, by omega⟩ == 0) then 20 else 10) +
+            (if sc.isMle1 r then 31 else if (degL sc2.es r == 1) && (sc2.core.essFanout ⟨r.val, by omega⟩ == 0) then 20 else 10) := by
+          cases sc.isMle1 l <;> cases sc.isMle1 r <;>
+            cases ((degL sc2.es l == 1) && (sc2.core.essFanout ⟨l.val, by omega⟩ == 0)) <;>
+            cases ((degL sc2.es r == 1) && (sc2.core.essFanout ⟨r.val, by omega⟩ == 0)) <;> simp
+        -- Step 4: drop dead wire `z3` (`emb3 z3 = z`) for `+31`!
+        rcases hsurj3 z hzl hzr with ⟨z3, hz3⟩
+        have hU3_z3 : U3 z3 = true := hU3_sup z3 (by rw [hz3]; exact hzm1)
+        have hdeg_z3 : degL sc3.es z3 = 0 := by have := hdeg_le3 z3; rw [hz3] at this; dsimp [sc2, sc1, SemiCircuit.elimGateConst] at this; omega
+        have hfo_z3 : sc3.core.essFanout ⟨z3.val, by omega⟩ = 0 := by
+          have h := Circuit.essFanout_le_of_pointwise sc3.core sc2.core ⟨z3.val, by omega⟩ ⟨(emb3 z3).val, by omega⟩ (hcon3 z3)
+          have hfe : (⟨(emb3 z3).val, by omega⟩ : Fin (M + (gA - 1 - 1))) = ⟨z.val, by omega⟩ :=
+            Fin.ext (show (emb3 z3).val = z.val from congrArg Fin.val hz3)
+          rw [hfe] at h; omega
+        have hout_z3 : sc3.core.isOutWire_bool ⟨z3.val, by omega⟩ = false := by
+          have h := hout3 z3
+          have hfe : (⟨(emb3 z3).val, by omega⟩ : Fin (M + (gA - 1 - 1))) = ⟨z.val, by omega⟩ :=
+            Fin.ext (show (emb3 z3).val = z.val from congrArg Fin.val hz3)
+          rw [hfe] at h; rw [h]; exact hz_out2
+        rcases drop_single_top_input_potU hm3 sc3 hval3 U3 hU3_m1 z3 (by omega) hout_z3
+          (fun _ => ⟨hdeg_z3, hfo_z3⟩) with hcb |
+          ⟨M4, gL4, hm4, sc4, emb4, U4, hval4, hpot4, hU4_m1, hU4_sub, hU4_sup, hinj4, hsurj4, _,
+           hdeg_le4, _, hcon4, hout4, _, _, _, hop4⟩
+        · exact Or.inl hcb
+        · right
+          have hpot4' : sc4.potU U4 + 31 ≤ sc3.potU U3 := by simpa [hU3_z3] using hpot4
+          refine ⟨M4, gL4, hm4, sc4, fun i => emb3 (emb4 i), U4, hval4, by omega, hU4_m1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
+          · intro i hi
+            rcases hU4_sub i hi with h | ⟨h, _⟩
+            · exact hU3_sub (emb4 i) h
+            · exact Or.inl (by dsimp only; rw [h, hz3]; exact hzm1)
+          · intro i hi; exact hU4_sup i (hU3_sup (emb4 i) hi)
+          · intro i1 i2 heq; exact hinj4 _ _ (hinj3 _ _ heq)
+          · intro u huz hul hur
+            rcases hsurj3 u hul hur with ⟨u3, hu3⟩
+            have hu3z : u3 ≠ z3 := fun h => huz (by rw [← hu3, h, hz3])
+            rcases hsurj4 u3 hu3z with ⟨u4, hu4⟩
+            exact ⟨u4, by dsimp only; rw [hu4, hu3]⟩
+          · intro u hu hUu hdu
+            rcases hstay3 u hu hUu hdu with ⟨u3, hu3, hUu3⟩
+            have hu3z : u3 ≠ z3 := fun h => by
+              rcases hu with rfl | rfl
+              · exact hzl (by rw [← hz3, ← h, hu3])
+              · exact hzr (by rw [← hz3, ← h, hu3])
+            rcases hsurj4 u3 hu3z with ⟨u4, hu4⟩
+            exact ⟨u4, by dsimp only; rw [hu4, hu3], hU4_sup u4 (by rw [hu4]; exact hUu3)⟩
+          · intro i; exact Nat.le_trans (hdeg_le4 i) (hdeg_le3 (emb4 i))
+          · intro i j; exact Nat.le_trans (hcon4 i j) (hcon3 (emb4 i) j)
+          · intro i
+            rw [hout4 i, hout3 (emb4 i)]
+            dsimp only [sc2, sc1, SemiCircuit.elimGateConst, Circuit.elimGateConst]
+            rw [Circuit.isOutWire_elimGateConst, Circuit.isOutWire_elimGateConst]
+          · intro j; rw [hop4 j, hop3 j]
+    -- Helper: for any gate `q` with `kQ.val < q.val` reading `M + kQ`, `q'' := ⟨q.val - 2, _⟩` is degenerate in `sc2`,
+    -- and its op is `fixLeftOp cq` or `fixRightOp cq` (unchanged by deleting `k0'` since `q` does not read `k0`)!
+    have hq_op_spec : ∀ (cq : Bool) (q : Fin gA) (hq : kQ.val < q.val),
+        let sc1 := sc.elimGateConst hm kQ cq
+        let sc2 := sc1.elimGateConst hm k0' false
+        let q'' : Fin (gA - 1 - 1) := ⟨q.val - 2, by have := q.isLt; omega⟩
+        (sc2.core.gates q'').op =
+          (if (sc.core.gates q).lhs.val = M + kQ.val then (sc.core.gates q).op.fixLeftOp cq
+           else if (sc.core.gates q).rhs.val = M + kQ.val then (sc.core.gates q).op.fixRightOp cq
+           else (sc.core.gates q).op) := by
+      intro cq q hq sc1 sc2 q''
+      have hq_ne_Q : q ≠ kQ := fun h => by have := congrArg Fin.val h; omega
+      have hq_no_k0 : (sc.core.gates q).lhs.val ≠ M + k0.val ∧ (sc.core.gates q).rhs.val ≠ M + k0.val := by
+        have h0 := hk0_only_Q q hq_ne_Q
+        have ⟨hdl, hdr⟩ := (Op2.nonDegenerate_iff_depBoth _).mp (hM.all_nonDeg q)
+        unfold Circuit.essContrib at h0; simp only [hdl, hdr, Bool.true_and] at h0
+        constructor <;> (intro heq; simp [heq] at h0)
+      have hq_no_both : ¬ ((sc.core.gates q).lhs.val = M + kQ.val ∧ (sc.core.gates q).rhs.val = M + kQ.val) :=
+        fun ⟨h1, h2⟩ => hM.all_lhs_ne_rhs q (Fin.ext (h1.trans h2.symm))
+      let q' : Fin (gA - 1) := ⟨q.val - 1, by have := q.isLt; omega⟩
+      have hnotlt1 : ¬ q'.val < kQ.val := by dsimp [q']; omega
+      have hnotlt2 : ¬ q''.val < k0'.val := by dsimp [q'', k0']; omega
+      have hq1_val : (⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩ : Fin gA).val = q.val := by dsimp [q']; omega
+      have ⟨hop_q, hl_q, hr_q⟩ := Circuit.gates_val_eq sc.core ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩ q hq1_val
+      have hq2_val : (⟨q''.val + 1, by have := q.isLt; dsimp [q'']; omega⟩ : Fin (gA - 1)).val = q'.val := by dsimp [q'', q']; omega
+      have ⟨hop_q1, hl_q1, hr_q1⟩ := Circuit.gates_val_eq sc1.core ⟨q''.val + 1, by have := q.isLt; dsimp [q'']; omega⟩ q' hq2_val
+      -- First show `(sc1.core.gates q')` does NOT read `M + k0'` and has the desired `op`!
+      have hsc1_q' : (sc1.core.gates q').op =
+            (if (sc.core.gates q).lhs.val = M + kQ.val then (sc.core.gates q).op.fixLeftOp cq
+             else if (sc.core.gates q).rhs.val = M + kQ.val then (sc.core.gates q).op.fixRightOp cq
+             else (sc.core.gates q).op) ∧
+          (sc1.core.gates q').lhs.val ≠ M + k0'.val ∧ (sc1.core.gates q').rhs.val ≠ M + k0'.val := by
+        dsimp only [sc1, SemiCircuit.elimGateConst, Circuit.elimGateConst]
+        rw [Circuit.gates_elimGate_ge sc.core kQ _ q' hnotlt1]; unfold Circuit.rewriteGate; dsimp only [k0']
+        have hlt_k0 : M + k0.val < M + kQ.val := by omega
+        by_cases hl : (sc.core.gates ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩).lhs.val = M + kQ.val
+        · have hl' : (sc.core.gates q).lhs.val = M + kQ.val := hl_q.symm.trans hl
+          have hr' : (sc.core.gates q).rhs.val ≠ M + kQ.val := fun h => hq_no_both ⟨hl', h⟩
+          have hr : (sc.core.gates ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩).rhs.val ≠ M + kQ.val :=
+            fun h => hr' (hr_q.symm.trans h)
+          by_cases hr2 : (sc.core.gates ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩).rhs.val < M + kQ.val
+          · simp only [hl, hr, hr2, ↓reduceDIte, hl', ↓reduceIte, hop_q]
+            refine ⟨trivial, by omega, by omega⟩
+          · simp only [hl, hr, hr2, ↓reduceDIte, hl', ↓reduceIte, hop_q]
+            refine ⟨trivial, by omega, by omega⟩
+        · have hl' : (sc.core.gates q).lhs.val ≠ M + kQ.val := fun h => hl (hl_q.trans h)
+          by_cases hr : (sc.core.gates ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩).rhs.val = M + kQ.val
+          · have hr' : (sc.core.gates q).rhs.val = M + kQ.val := hr_q.symm.trans hr
+            by_cases hl2 : (sc.core.gates ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩).lhs.val < M + kQ.val
+            · simp only [hl, hr, hl2, ↓reduceDIte, hl', hr', ↓reduceIte, hop_q]
+              refine ⟨trivial, by omega, by omega⟩
+            · simp only [hl, hr, hl2, ↓reduceDIte, hl', hr', ↓reduceIte, hop_q]
+              refine ⟨trivial, by omega, by omega⟩
+          · have hr' : (sc.core.gates q).rhs.val ≠ M + kQ.val := fun h => hr (hr_q.trans h)
+            by_cases hl2 : (sc.core.gates ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩).lhs.val < M + kQ.val <;>
+              by_cases hr2 : (sc.core.gates ⟨q'.val + 1, by have := q.isLt; dsimp [q']; omega⟩).rhs.val < M + kQ.val <;>
+            · simp only [hl, hr, hl2, hr2, ↓reduceDIte, hl', hr', ↓reduceIte, hop_q]
+              refine ⟨trivial, by omega, by omega⟩
+      dsimp only [sc2, SemiCircuit.elimGateConst, Circuit.elimGateConst]
+      rw [Circuit.gates_elimGate_ge sc1.core k0' _ q'' hnotlt2]; unfold Circuit.rewriteGate; dsimp only
+      have hnl : (sc1.core.gates ⟨q''.val + 1, by have := q.isLt; dsimp [q'']; omega⟩).lhs.val ≠ M + k0'.val :=
+        fun h => hsc1_q'.2.1 (hl_q1.symm.trans h)
+      have hnr : (sc1.core.gates ⟨q''.val + 1, by have := q.isLt; dsimp [q'']; omega⟩).rhs.val ≠ M + k0'.val :=
+        fun h => hsc1_q'.2.2 (hr_q1.symm.trans h)
+      by_cases hl2 : (sc1.core.gates ⟨q''.val + 1, by have := q.isLt; dsimp [q'']; omega⟩).lhs.val < M + k0'.val <;>
+        by_cases hr2 : (sc1.core.gates ⟨q''.val + 1, by have := q.isLt; dsimp [q'']; omega⟩).rhs.val < M + k0'.val <;>
+      · simp only [hnl, hnr, hl2, hr2, ↓reduceDIte, hop_q1]; exact hsc1_q'.1
+    -- Split on `2 ≤ fanout kQ` vs `fanout kQ = 1`!
+    by_cases hfoQ2 : 2 ≤ sc.core.fanout ⟨M + kQ.val, by omega⟩
+    · rcases sc.core.exists_two_readers_of_fanout_ge_two hM.all_nonDeg hM.all_lhs_ne_rhs ⟨M + kQ.val, by omega⟩ hfoQ2 with
+        ⟨q1, q2, hq12, hr1, hr2⟩
+      have hside : ∀ (ps' : List (QuadPoly n)) (cq : Bool),
+          (∀ x, inVariety ps' x = true → inVariety ps x = true ∧ pQ.eval x = cq) →
+          BranchResult ps' f sc.pot 102 := by
+        intro ps' cq hps'
+        rcases hprep ps' cq hps' with hcb | ⟨M4, gL4, hm4, sc4, emb4, U4, hval4, hpot4, hU4_m1, _, _, _, _, _, _, _, _, hop4⟩
+        · exact Or.inl hcb
+        · have hdead_triv : ((List.finRange (gA - 1 - 1)).filter (fun j => !GateAlive sc4.core j)).length ≤ gA - 1 - 1 := by
+            have h := list_filter_split_length (fun j => !GateAlive sc4.core j) (List.finRange (gA - 1 - 1))
+            rw [List.length_finRange] at h; omega
+          have hsweep := elim_deg_sweep_U hm4 sc4 hval4 U4 hU4_m1 (gA - 1 - 1) false hdead_triv (fun h => by cases h)
+          have hq_gt : ∀ q : Fin gA, sc.core.gateReads ⟨M + kQ.val, by omega⟩ q = true → kQ.val < q.val := by
+            intro q hrg; unfold Circuit.gateReads at hrg; simp only [Bool.or_eq_true, beq_iff_eq] at hrg
+            rcases hrg with h | h
+            · have := (sc.core.gates q).lhs.isLt; omega
+            · have := (sc.core.gates q).rhs.isLt; omega
+          have hq1_gt := hq_gt q1 hr1; have hq2_gt := hq_gt q2 hr2
+          let q1'' : Fin (gA - 1 - 1) := ⟨q1.val - 2, by have := q1.isLt; omega⟩
+          let q2'' : Fin (gA - 1 - 1) := ⟨q2.val - 2, by have := q2.isLt; omega⟩
+          have hq12'' : q1'' ≠ q2'' := fun h => hq12 (Fin.ext (by have := congrArg Fin.val h; dsimp [q1'', q2''] at this; omega))
+          have hdeg_of : ∀ (q : Fin gA) (hq : kQ.val < q.val), sc.core.gateReads ⟨M + kQ.val, by omega⟩ q = true →
+              (sc4.core.gates ⟨q.val - 2, by have := q.isLt; omega⟩).op.isDegenerate = true := by
+            intro q hq hrg; rw [hop4, hq_op_spec cq q hq]
+            unfold Circuit.gateReads at hrg; simp only [Bool.or_eq_true, beq_iff_eq] at hrg
+            by_cases hl : (sc.core.gates q).lhs.val = M + kQ.val
+            · simp only [hl, ↓reduceIte]; exact Op2.isDegenerate_fixLeftOp _ _
+            · rcases hrg with h | hr
+              · exact absurd h hl
+              · simp only [hl, hr, ↓reduceIte]; exact Op2.isDegenerate_fixRightOp _ _
+          have hd1 := hdeg_of q1 hq1_gt hr1; have hd2 := hdeg_of q2 hq2_gt hr2
+          have h20 : 20 ≤ 20 * ((List.finRange (gA - 1 - 1)).filter (IsGoodUnary sc4.core U4)).length +
+              10 * ((List.finRange (gA - 1 - 1)).filter (IsM1Unary sc4.core U4)).length +
+              20 * ((List.finRange (gA - 1 - 1)).filter (fun j => IsConstOp (sc4.core.gates j).op)).length := by
+            have hgen : ∀ l : List (Fin (gA - 1 - 1)), l.Nodup →
+                (if q1'' ∈ l then 10 else 0) + (if q2'' ∈ l then 10 else 0) ≤
+                20 * (l.filter (IsGoodUnary sc4.core U4)).length +
+                10 * (l.filter (IsM1Unary sc4.core U4)).length +
+                20 * (l.filter (fun j => IsConstOp (sc4.core.gates j).op)).length := by
+              intro l; induction l with
+              | nil => intro _; simp
+              | cons a tl ih =>
+                intro hn; rw [List.nodup_cons] at hn; have hrec := ih hn.2
+                simp only [List.filter_cons, List.mem_cons]
+                have hpt : ∀ x : Fin (gA - 1 - 1), (sc4.core.gates x).op.isDegenerate = true →
+                    IsConstOp (sc4.core.gates x).op = true ∨ IsGoodUnary sc4.core U4 x = true ∨ IsM1Unary sc4.core U4 x = true := by
+                  intro x hdx
+                  rcases (isDegenerate_iff_const_or_unary _).mp hdx with hco | hu
+                  · exact Or.inl hco
+                  · right; unfold IsGoodUnary IsM1Unary; simp only [hu, Bool.true_and]
+                    by_cases hlt : (unarySurvWire (sc4.core.gates x)).val < M4
+                    · simp only [hlt, ↓reduceDIte]; cases U4 ⟨_, hlt⟩ <;> simp
+                    · left; simp [hlt]
+                by_cases ha1 : a = q1''
+                · rw [ha1] at hn ⊢
+                  simp only [true_or, Ne.symm hq12'', false_or, ↓reduceIte]
+                  have hnot1 : (if q1'' ∈ tl then 10 else 0) = 0 := by split; exact absurd ‹_› hn.1; rfl
+                  rw [hnot1] at hrec
+                  rcases hpt q1'' hd1 with hco | hug | hum
+                  · rw [hco]; simp only [↓reduceIte, List.length_cons]
+                    cases IsGoodUnary sc4.core U4 q1'' <;> cases IsM1Unary sc4.core U4 q1'' <;>
+                      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
+                  · rw [hug]; simp only [↓reduceIte, List.length_cons]
+                    cases IsM1Unary sc4.core U4 q1'' <;> cases IsConstOp (sc4.core.gates q1'').op <;>
+                      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
+                  · rw [hum]; simp only [↓reduceIte, List.length_cons]
+                    cases IsGoodUnary sc4.core U4 q1'' <;> cases IsConstOp (sc4.core.gates q1'').op <;>
+                      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
+                · by_cases ha2 : a = q2''
+                  · rw [ha2] at hn ⊢
+                    simp only [hq12'', false_or, true_or, ↓reduceIte]
+                    have hnot2 : (if q2'' ∈ tl then 10 else 0) = 0 := by split; exact absurd ‹_› hn.1; rfl
+                    rw [hnot2] at hrec
+                    rcases hpt q2'' hd2 with hco | hug | hum
+                    · rw [hco]; simp only [↓reduceIte, List.length_cons]
+                      cases IsGoodUnary sc4.core U4 q2'' <;> cases IsM1Unary sc4.core U4 q2'' <;>
+                        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
+                    · rw [hug]; simp only [↓reduceIte, List.length_cons]
+                      cases IsM1Unary sc4.core U4 q2'' <;> cases IsConstOp (sc4.core.gates q2'').op <;>
+                        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
+                    · rw [hum]; simp only [↓reduceIte, List.length_cons]
+                      cases IsGoodUnary sc4.core U4 q2'' <;> cases IsConstOp (sc4.core.gates q2'').op <;>
+                        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
+                  · simp only [Ne.symm ha1, Ne.symm ha2, false_or]
+                    cases IsGoodUnary sc4.core U4 a <;> cases IsM1Unary sc4.core U4 a <;>
+                      cases IsConstOp (sc4.core.gates a).op <;>
+                      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
+            have h := hgen (List.finRange (gA - 1 - 1)) (List.nodup_finRange (gA - 1 - 1))
+            simp only [List.mem_finRange, ↓reduceIte] at h; omega
+          exact BranchResult.mono (by omega) (BranchResult.shift hpot4 hsweep)
+      exact goodBranch_102_102 pQ ((QuadPoly.RankAtMostTwo.ofGate _ _ _).xorWireConst _ _)
+        (hside (pQ :: ps) false (fun x hx => let h := (inVariety_cons_iff _ _ x).mp hx; ⟨h.2, h.1⟩))
+        (hside (pQ.not :: ps) true (fun x hx => let h := (inVariety_cons_not_iff _ _ x).mp hx; ⟨h.2, h.1⟩))
+    · -- `fanout kQ = 1`! Extract unique consumer `kW` and its other operand `wW`!
+      have hfoQ1 : sc.core.fanout ⟨M + kQ.val, by omega⟩ = 1 := by omega
+      rcases sc.core.exists_unique_reader_of_fanout_one hM.all_nonDeg hM.all_lhs_ne_rhs ⟨M + kQ.val, by omega⟩ hfoQ1 with
+        ⟨kW, hrW, _⟩
+      have hkQW : kQ.val < kW.val := by
+        unfold Circuit.gateReads at hrW; simp only [Bool.or_eq_true, beq_iff_eq] at hrW
+        rcases hrW with h | h
+        · have := (sc.core.gates kW).lhs.isLt; omega
+        · have := (sc.core.gates kW).rhs.isLt; omega
+      let wW := sc.core.otherOperand ⟨M + kQ.val, by omega⟩ kW
+      have ⟨hwW_ne, hwW_in⟩ := sc.core.otherOperand_spec ⟨M + kQ.val, by omega⟩ kW (hM.all_lhs_ne_rhs kW) hrW
+      let kW'' : Fin (gA - 1 - 1) := ⟨kW.val - 2, by have := kW.isLt; omega⟩
+      by_cases hW_u4 : ∃ hlt : wW.val < M,
+          let u : Fin M := ⟨wW.val, hlt⟩
+          sc.isMle1 u = true ∨ (u = l ∧ degL sc.es l = 0) ∨ (u = r ∧ degL sc.es r = 0)
+      · -- `wW` is a primary wire `u` that lies in `U4`! By `no_xor_chain_prim`, `kW` MUST BE NONLINEAR!
+        rcases hW_u4 with ⟨hltM, hu_cases⟩
+        let u : Fin M := ⟨wW.val, hltM⟩
+        have hWin_u : ((sc.core.gates kW).lhs.val = M + kQ.val ∧ (sc.core.gates kW).rhs.val = u.val) ∨
+            ((sc.core.gates kW).rhs.val = M + kQ.val ∧ (sc.core.gates kW).lhs.val = u.val) := by
+          rcases hwW_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
+          · exact Or.inl ⟨h1, by rw [h2]⟩
+          · exact Or.inr ⟨h1, by rw [h2]⟩
+        have hW_not_xor : (sc.core.gates kW).op.isXor = false := by
+          cases hx : (sc.core.gates kW).op.isXor
+          · rfl
+          · exfalso
+            exact hM.no_xor_chain_prim kQ kW z u hzm1 hQxor
+              (by rcases hQin with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inr h; exact Or.inl h) hfoQ1 houtQ_f hx hWin_u
+        have hW_nl : (sc.core.gates kW).op.isNonlinear = true :=
+          Op2.not_deg_not_xor_isNonlinear _ (hM.all_nonDeg kW) hW_not_xor
+        rcases Op2.nonlinear_exact_spec (sc.core.gates kW).op hW_nl with ⟨clW, crW, _, _, _, _, _, hcanL, hcanR, _, _⟩
+        let c_can : Bool := if (sc.core.gates kW).lhs.val = M + kQ.val then clW else crW
+        have hW_isConst_can :
+            IsConstOp (((sc.elimGateConst hm kQ c_can).elimGateConst hm k0' false).core.gates kW'').op = true := by
+          dsimp only [kW'']
+          rw [hq_op_spec c_can kW hkQW]
+          rcases hWin_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
+          · simp only [h1, ↓reduceIte, c_can]
+            exact (isConstOp_iff _).mpr ⟨Op2.depLeft_fixLeftOp _ _, hcanL⟩
+          · have hnl : (sc.core.gates kW).lhs.val ≠ M + kQ.val := by have := u.isLt; omega
+            simp only [hnl, h1, ↓reduceIte, c_can]
+            exact (isConstOp_iff _).mpr ⟨hcanR, Op2.depRight_fixRightOp _ _⟩
+        -- Prove `111` on `cq = c_can` (`91 + 31 (dead u) + 20 (IsConstOp kW'') = 142 ≥ 111`)!
+        have hcan_branch : ∀ (ps' : List (QuadPoly n)),
+            (∀ x, inVariety ps' x = true → inVariety ps x = true ∧ pQ.eval x = c_can) →
+            BranchResult ps' f sc.pot 111 := by
+          intro ps' hps'
+          rcases hprep ps' c_can hps' with hcb |
+            ⟨M4, gL4, hm4, sc4, emb4, U4, hval4, hpot4, hU4_m1, _, hU4_sup, _, hsurj4, hstay4, hdeg_le4, hcon4, hout4, hop4⟩
+          · exact Or.inl hcb
+          · let sc1 := sc.elimGateConst hm kQ c_can
+            let sc2 := sc1.elimGateConst hm k0' false
+            have hco4 : IsConstOp (sc4.core.gates kW'').op = true := by rw [hop4 kW'']; exact hW_isConst_can
+            -- Show `u` survives in `sc4` as `u4` with `U4 u4 = true` and `u4` DEAD!
+            have hu_ne_z : u ≠ z := by
+              intro heq
+              have hne : kW ≠ kQ := fun h => by have := congrArg Fin.val h; omega
+              have h0 := SemiCircuit.essContrib_zero_of_ne_of_le sc.core ⟨z.val, by omega⟩ kQ (by omega) kW hne
+              have ⟨hdl, hdr⟩ := (Op2.nonDegenerate_iff_depBoth _).mp (hM.all_nonDeg kW)
+              unfold Circuit.essContrib at h0; simp only [hdl, hdr, Bool.true_and] at h0
+              rcases hWin_u with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2, heq] at h0
+            have hu_ec_W : 1 ≤ sc.core.essContrib ⟨u.val, by omega⟩ kW := by
+              have ⟨hdl, hdr⟩ := (Op2.nonDegenerate_iff_depBoth _).mp (hM.all_nonDeg kW)
+              unfold Circuit.essContrib; rcases hWin_u with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [hdl, hdr, h2]
+            have hsc2_u_fo0 : sc2.core.essFanout ⟨u.val, by omega⟩ = 0 := by
+              -- In `sc2`, `kW''` is `IsConstOp` ⇒ `sc2.core.essContrib u kW'' = 0`!
+              -- And in `sc`, EVERY gate `j ≠ kW, k0` has `essContrib u j = 0`!
+              have h_only : ∀ j : Fin gA, j ≠ k0 → j ≠ kW → sc.core.essContrib ⟨u.val, by omega⟩ j = 0 := by
+                intro j hjk0 hjkW
+                rcases hu_cases with hum1 | ⟨hul, hdl0⟩ | ⟨hur, hdl0⟩
+                · have hfo1 : sc.core.essFanout ⟨u.val, by omega⟩ ≤ 1 := by
+                    unfold SemiCircuit.isMle1 at hum1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hum1; exact hum1.1.2
+                  exact SemiCircuit.essContrib_zero_of_ne_of_le sc.core ⟨u.val, by omega⟩ kW (by omega) j hjkW
+                · have hu_val : (⟨u.val, by omega⟩ : Fin (M + gA)) = ⟨l.val, by omega⟩ :=
+                    Fin.ext (show u.val = l.val from congrArg Fin.val hul)
+                  rw [hu_val] at hu_ec_W ⊢
+                  have hfo2 : sc.core.essFanout ⟨l.val, by omega⟩ ≤ 2 := by rw [hM.essFanout_eq_fanout]; omega
+                  have hne0W : k0 ≠ kW := fun h => by have := congrArg Fin.val h; omega
+                  -- Sum of `essContrib l` over `k0`, `kW`, `j` would exceed `2`!
+                  have hlt_all : ∀ (a b c0 : Fin gA), a ≠ b → a ≠ c0 → b ≠ c0 →
+                      sc.core.essContrib ⟨l.val, by omega⟩ a + sc.core.essContrib ⟨l.val, by omega⟩ b +
+                      sc.core.essContrib ⟨l.val, by omega⟩ c0 ≤ sc.core.essFanout ⟨l.val, by omega⟩ := by
+                    intro a b c0 hab hac hbc
+                    have hgen : ∀ l0 : List (Fin gA), l0.Nodup →
+                        (if a ∈ l0 then sc.core.essContrib ⟨l.val, by omega⟩ a else 0) +
+                        (if b ∈ l0 then sc.core.essContrib ⟨l.val, by omega⟩ b else 0) +
+                        (if c0 ∈ l0 then sc.core.essContrib ⟨l.val, by omega⟩ c0 else 0) ≤
+                        l0.foldl (fun acc x => acc + sc.core.essContrib ⟨l.val, by omega⟩ x) 0 := by
+                      intro l0; induction l0 with
+                      | nil => intro _; simp
+                      | cons x tl ih =>
+                        intro hn; rw [List.nodup_cons] at hn; have hrec := ih hn.2
+                        have hsh : ∀ acc, tl.foldl (fun acc y => acc + sc.core.essContrib ⟨l.val, by omega⟩ y) acc =
+                            acc + tl.foldl (fun acc y => acc + sc.core.essContrib ⟨l.val, by omega⟩ y) 0 := by
+                          clear hrec ih hn; induction tl with
+                          | nil => intro _; simp
+                          | cons y yt ihy =>
+                            intro acc; simp only [List.foldl_cons, Nat.zero_add]; rw [ihy, ihy (sc.core.essContrib _ y)]; omega
+                        simp only [List.foldl_cons, Nat.zero_add, List.mem_cons]; rw [hsh]
+                        by_cases hxa : x = a
+                        · subst hxa; have hna : (if x ∈ tl then sc.core.essContrib ⟨l.val, by omega⟩ x else 0) = 0 := by
+                            split; exact absurd ‹_› hn.1; rfl
+                          rw [hna] at hrec; simp only [true_or, Ne.symm hab, Ne.symm hac, false_or, ↓reduceIte]; omega
+                        · by_cases hxb : x = b
+                          · subst hxb; have hnb : (if x ∈ tl then sc.core.essContrib ⟨l.val, by omega⟩ x else 0) = 0 := by
+                              split; exact absurd ‹_› hn.1; rfl
+                            rw [hnb] at hrec; simp only [hab, true_or, Ne.symm hbc, false_or, ↓reduceIte]; omega
+                          · by_cases hxc : x = c0
+                            · subst hxc; have hnc : (if x ∈ tl then sc.core.essContrib ⟨l.val, by omega⟩ x else 0) = 0 := by
+                                split; exact absurd ‹_› hn.1; rfl
+                              rw [hnc] at hrec; simp only [hac, hbc, true_or, false_or, ↓reduceIte]; omega
+                            · simp only [Ne.symm hxa, Ne.symm hxb, Ne.symm hxc, false_or]; omega
+                    have h := hgen (List.finRange gA) (List.nodup_finRange gA)
+                    simp only [List.mem_finRange, ↓reduceIte] at h; exact h
+                  have h3 := hlt_all k0 kW j hne0W hjk0.symm hjkW.symm; omega
+                · have hu_val : (⟨u.val, by omega⟩ : Fin (M + gA)) = ⟨r.val, by omega⟩ :=
+                    Fin.ext (show u.val = r.val from congrArg Fin.val hur)
+                  rw [hu_val] at hu_ec_W ⊢
+                  have hfo2 : sc.core.essFanout ⟨r.val, by omega⟩ ≤ 2 := by rw [hM.essFanout_eq_fanout]; omega
+                  have hne0W : k0 ≠ kW := fun h => by have := congrArg Fin.val h; omega
+                  have hlt_all : ∀ (a b c0 : Fin gA), a ≠ b → a ≠ c0 → b ≠ c0 →
+                      sc.core.essContrib ⟨r.val, by omega⟩ a + sc.core.essContrib ⟨r.val, by omega⟩ b +
+                      sc.core.essContrib ⟨r.val, by omega⟩ c0 ≤ sc.core.essFanout ⟨r.val, by omega⟩ := by
+                    intro a b c0 hab hac hbc
+                    have hgen : ∀ l0 : List (Fin gA), l0.Nodup →
+                        (if a ∈ l0 then sc.core.essContrib ⟨r.val, by omega⟩ a else 0) +
+                        (if b ∈ l0 then sc.core.essContrib ⟨r.val, by omega⟩ b else 0) +
+                        (if c0 ∈ l0 then sc.core.essContrib ⟨r.val, by omega⟩ c0 else 0) ≤
+                        l0.foldl (fun acc x => acc + sc.core.essContrib ⟨r.val, by omega⟩ x) 0 := by
+                      intro l0; induction l0 with
+                      | nil => intro _; simp
+                      | cons x tl ih =>
+                        intro hn; rw [List.nodup_cons] at hn; have hrec := ih hn.2
+                        have hsh : ∀ acc, tl.foldl (fun acc y => acc + sc.core.essContrib ⟨r.val, by omega⟩ y) acc =
+                            acc + tl.foldl (fun acc y => acc + sc.core.essContrib ⟨r.val, by omega⟩ y) 0 := by
+                          clear hrec ih hn; induction tl with
+                          | nil => intro _; simp
+                          | cons y yt ihy =>
+                            intro acc; simp only [List.foldl_cons, Nat.zero_add]; rw [ihy, ihy (sc.core.essContrib _ y)]; omega
+                        simp only [List.foldl_cons, Nat.zero_add, List.mem_cons]; rw [hsh]
+                        by_cases hxa : x = a
+                        · subst hxa; have hna : (if x ∈ tl then sc.core.essContrib ⟨r.val, by omega⟩ x else 0) = 0 := by
+                            split; exact absurd ‹_› hn.1; rfl
+                          rw [hna] at hrec; simp only [true_or, Ne.symm hab, Ne.symm hac, false_or, ↓reduceIte]; omega
+                        · by_cases hxb : x = b
+                          · subst hxb; have hnb : (if x ∈ tl then sc.core.essContrib ⟨r.val, by omega⟩ x else 0) = 0 := by
+                              split; exact absurd ‹_› hn.1; rfl
+                            rw [hnb] at hrec; simp only [hab, true_or, Ne.symm hbc, false_or, ↓reduceIte]; omega
+                          · by_cases hxc : x = c0
+                            · subst hxc; have hnc : (if x ∈ tl then sc.core.essContrib ⟨r.val, by omega⟩ x else 0) = 0 := by
+                                split; exact absurd ‹_› hn.1; rfl
+                              rw [hnc] at hrec; simp only [hac, hbc, true_or, false_or, ↓reduceIte]; omega
+                            · simp only [Ne.symm hxa, Ne.symm hxb, Ne.symm hxc, false_or]; omega
+                    have h := hgen (List.finRange gA) (List.nodup_finRange gA)
+                    simp only [List.mem_finRange, ↓reduceIte] at h; exact h
+                  have h3 := hlt_all k0 kW j hne0W hjk0.symm hjkW.symm; omega
+              apply (Circuit.essFanout_eq_zero_iff _ _).mpr; intro j
+              by_cases hjW : j = kW''
+              · subst hjW; have ⟨hdl, hdr⟩ := (isConstOp_iff _).mp hW_isConst_can
+                unfold Circuit.essContrib; dsimp only [sc2, sc1]; rw [hdl, hdr]; rfl
+              · -- `j ≠ kW''`: lift `j` through `shiftUpFin k0'` then `shiftUpFin kQ` to `j0 : Fin gA` (`j0 ≠ k0, kQ, kW`)!
+                let j1 : Fin (gA - 1) := shiftUpFin k0' j
+                let j0 : Fin gA := shiftUpFin kQ j1
+                have hj1_val : j1.val = if j.val < k0.val then j.val else j.val + 1 := by
+                  dsimp only [j1, k0', shiftUpFin]
+                have hj0_val : j0.val = if j1.val < kQ.val then j1.val else j1.val + 1 := by
+                  dsimp only [j0, shiftUpFin]
+                have hj0_ne0 : j0 ≠ k0 := by
+                  intro h; have hv := congrArg Fin.val h; rw [hj0_val, hj1_val] at hv
+                  by_cases h1 : j.val < k0.val
+                  · simp only [h1, ↓reduceIte] at hv
+                    have h2 : j.val < kQ.val := by omega
+                    simp only [h2, ↓reduceIte] at hv; omega
+                  · simp only [h1, ↓reduceIte] at hv
+                    by_cases h2 : j.val + 1 < kQ.val <;> simp only [h2, ↓reduceIte] at hv <;> omega
+                have hj0_neW : j0 ≠ kW := by
+                  intro h; apply hjW; apply Fin.ext
+                  have hv := congrArg Fin.val h; rw [hj0_val, hj1_val] at hv
+                  dsimp only [kW'']
+                  by_cases h1 : j.val < k0.val
+                  · simp only [h1, ↓reduceIte] at hv
+                    have h2 : j.val < kQ.val := by omega
+                    simp only [h2, ↓reduceIte] at hv; omega
+                  · simp only [h1, ↓reduceIte] at hv
+                    by_cases h2 : j.val + 1 < kQ.val <;> simp only [h2, ↓reduceIte] at hv <;> omega
+                have h1 := essContrib_elimGateConst_prim_le hm sc1.core k0' false u j
+                have h2 := essContrib_elimGateConst_prim_le hm sc.core kQ c_can u j1
+                have h3 := h_only j0 hj0_ne0 hj0_neW
+                dsimp only [sc2, sc1, SemiCircuit.elimGateConst, j0, j1] at h1 h2 h3 ⊢
+                omega
+            -- Find `u4 : Fin M4` with `emb4 u4 = u` and `U4 u4 = true`!
+            have hu4_ex : ∃ u4 : Fin M4, emb4 u4 = u ∧ U4 u4 = true := by
+              rcases hu_cases with hum1 | ⟨hul, hdl0⟩ | ⟨hur, hdl0⟩
+              · have hul : u ≠ l := by
+                  intro heq
+                  have hfo1 : sc.core.essFanout ⟨l.val, by omega⟩ ≤ 1 := by
+                    unfold SemiCircuit.isMle1 at hum1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hum1
+                    have hfe : (⟨l.val, by omega⟩ : Fin (M + gA)) = ⟨u.val, by omega⟩ := Fin.ext (show l.val = u.val from congrArg Fin.val heq.symm)
+                    rw [hfe]; exact hum1.1.2
+                  have hne0W : k0 ≠ kW := fun h => by have := congrArg Fin.val h; omega
+                  have h0 := SemiCircuit.essContrib_zero_of_ne_of_le sc.core ⟨l.val, by omega⟩ k0 (by omega) kW hne0W.symm
+                  have hfe : (⟨l.val, by omega⟩ : Fin (M + gA)) = ⟨u.val, by omega⟩ := Fin.ext (show l.val = u.val from congrArg Fin.val heq.symm)
+                  rw [hfe] at h0; omega
+                have hur : u ≠ r := by
+                  intro heq
+                  have hfo1 : sc.core.essFanout ⟨r.val, by omega⟩ ≤ 1 := by
+                    unfold SemiCircuit.isMle1 at hum1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hum1
+                    have hfe : (⟨r.val, by omega⟩ : Fin (M + gA)) = ⟨u.val, by omega⟩ := Fin.ext (show r.val = u.val from congrArg Fin.val heq.symm)
+                    rw [hfe]; exact hum1.1.2
+                  have hne0W : k0 ≠ kW := fun h => by have := congrArg Fin.val h; omega
+                  have h0 := SemiCircuit.essContrib_zero_of_ne_of_le sc.core ⟨r.val, by omega⟩ k0 (by omega) kW hne0W.symm
+                  have hfe : (⟨r.val, by omega⟩ : Fin (M + gA)) = ⟨u.val, by omega⟩ := Fin.ext (show r.val = u.val from congrArg Fin.val heq.symm)
+                  rw [hfe] at h0; omega
+                rcases hsurj4 u hu_ne_z hul hur with ⟨u4, hu4⟩
+                exact ⟨u4, hu4, hU4_sup u4 (by rw [hu4]; exact hum1)⟩
+              · have hlm1_f : sc.isMle1 l = false := by
+                  cases h : sc.isMle1 l; rfl
+                  exfalso
+                  have hfo1 : sc.core.essFanout ⟨l.val, by omega⟩ ≤ 1 := by
+                    unfold SemiCircuit.isMle1 at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
+                  have hne0W : k0 ≠ kW := fun h => by have := congrArg Fin.val h; omega
+                  have h0 := SemiCircuit.essContrib_zero_of_ne_of_le sc.core ⟨l.val, by omega⟩ k0 (by omega) kW hne0W.symm
+                  have hfe : (⟨l.val, by omega⟩ : Fin (M + gA)) = ⟨u.val, by omega⟩ := Fin.ext (show l.val = u.val from congrArg Fin.val hul.symm)
+                  rw [hfe] at h0; omega
+                rcases hstay4 l (Or.inl rfl) hlm1_f hdl0 with ⟨u4, hu4, hU4u⟩
+                exact ⟨u4, hu4.trans hul.symm, hU4u⟩
+              · have hrm1_f : sc.isMle1 r = false := by
+                  cases h : sc.isMle1 r; rfl
+                  exfalso
+                  have hfo1 : sc.core.essFanout ⟨r.val, by omega⟩ ≤ 1 := by
+                    unfold SemiCircuit.isMle1 at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
+                  have hne0W : k0 ≠ kW := fun h => by have := congrArg Fin.val h; omega
+                  have h0 := SemiCircuit.essContrib_zero_of_ne_of_le sc.core ⟨r.val, by omega⟩ k0 (by omega) kW hne0W.symm
+                  have hfe : (⟨r.val, by omega⟩ : Fin (M + gA)) = ⟨u.val, by omega⟩ := Fin.ext (show r.val = u.val from congrArg Fin.val hur.symm)
+                  rw [hfe] at h0; omega
+                rcases hstay4 r (Or.inr rfl) hrm1_f hdl0 with ⟨u4, hu4, hU4u⟩
+                exact ⟨u4, hu4.trans hur.symm, hU4u⟩
+            rcases hu4_ex with ⟨u4, hu4, hU4_u4⟩
+            have hu4_m1 := hU4_m1 u4 hU4_u4
+            have hu4_deg0 : degL sc4.es u4 = 0 := by
+              unfold SemiCircuit.isMle1 at hu4_m1; simp only [Bool.and_eq_true, beq_iff_eq] at hu4_m1; exact hu4_m1.1.1
+            have hu4_out0 : sc4.core.isOutWire_bool ⟨u4.val, by omega⟩ = false := by
+              unfold SemiCircuit.isMle1 at hu4_m1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu4_m1; exact hu4_m1.2
+            have hu4_fo0 : sc4.core.essFanout ⟨u4.val, by omega⟩ = 0 := by
+              have h := Circuit.essFanout_le_of_pointwise sc4.core sc2.core ⟨u4.val, by omega⟩ ⟨(emb4 u4).val, by omega⟩ (hcon4 u4)
+              have hfe : (⟨(emb4 u4).val, by omega⟩ : Fin (M + (gA - 1 - 1))) = ⟨u.val, by omega⟩ :=
+                Fin.ext (show (emb4 u4).val = u.val from congrArg Fin.val hu4)
+              rw [hfe] at h; omega
+            -- Drop dead wire `u4` (`+31`) and sweep `kW''` (`+20` from `IsConstOp`) ⇒ `91 + 31 + 20 = 142 ≥ 111`!
+            rcases dropDeadWire_list_potU [u4] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) sc4 hval4 U4 hU4_m1
+              (fun i hi => by simp at hi; rw [hi]; exact hU4_u4)
+              (fun i hi => by simp at hi; rw [hi]; exact ⟨hu4_deg0, hu4_fo0, hu4_out0⟩) with hcb |
+              ⟨M5, sc5, emb5, hM5pos, hval5, hpot5, hU5_m1, _, _, _, _, _, _, _, hop5, _⟩
+            · exact Or.inl hcb
+            · have hm5 : 0 < M5 := hM5pos hm4
+              have hdead_triv : ((List.finRange (gA - 1 - 1)).filter (fun j => !GateAlive sc5.core j)).length ≤ gA - 1 - 1 := by
+                have h := list_filter_split_length (fun j => !GateAlive sc5.core j) (List.finRange (gA - 1 - 1))
+                rw [List.length_finRange] at h; omega
+              have hsweep := elim_deg_sweep_U hm5 sc5 hval5 (fun i => U4 (emb5 i)) hU5_m1 (gA - 1 - 1) false hdead_triv (fun h => by cases h)
+              have hco5 : IsConstOp (sc5.core.gates kW'').op = true := by rw [(hop5 kW'').1]; exact hco4
+              have hmem5 : kW'' ∈ (List.finRange (gA - 1 - 1)).filter (fun j => IsConstOp (sc5.core.gates j).op) :=
+                List.mem_filter.mpr ⟨List.mem_finRange kW'', hco5⟩
+              have hc1 : 1 ≤ ((List.finRange (gA - 1 - 1)).filter (fun j => IsConstOp (sc5.core.gates j).op)).length := by
+                cases h : (List.finRange (gA - 1 - 1)).filter (fun j => IsConstOp (sc5.core.gates j).op) with
+                | nil => rw [h] at hmem5; cases hmem5
+                | cons _ _ => simp
+              have hpot5' : sc5.potU (fun i => U4 (emb5 i)) + 122 ≤ sc.pot := by simp at hpot5; omega
+              exact BranchResult.mono (by omega) (BranchResult.shift hpot5' hsweep)
+        -- Prove `101` on `cq = !c_can` (`91 + 10 (degenerate kW'') = 101`)!
+        have hnon_branch : ∀ (ps' : List (QuadPoly n)),
+            (∀ x, inVariety ps' x = true → inVariety ps x = true ∧ pQ.eval x = !c_can) →
+            BranchResult ps' f sc.pot 101 := by
+          intro ps' hps'
+          rcases hprep ps' (!c_can) hps' with hcb |
+            ⟨M4, gL4, hm4, sc4, _, U4, hval4, hpot4, hU4_m1, _, _, _, _, _, _, _, _, hop4⟩
+          · exact Or.inl hcb
+          · have hdead_triv : ((List.finRange (gA - 1 - 1)).filter (fun j => !GateAlive sc4.core j)).length ≤ gA - 1 - 1 := by
+              have h := list_filter_split_length (fun j => !GateAlive sc4.core j) (List.finRange (gA - 1 - 1))
+              rw [List.length_finRange] at h; omega
+            have hsweep := elim_deg_sweep_U hm4 sc4 hval4 U4 hU4_m1 (gA - 1 - 1) false hdead_triv (fun h => by cases h)
+            have hdeg4 : (sc4.core.gates kW'').op.isDegenerate = true := by
+              rw [hop4 kW'', hq_op_spec (!c_can) kW hkQW]
+              rcases hWin_u with ⟨h1, _⟩ | ⟨h1, _⟩
+              · simp only [h1, ↓reduceIte]; exact Op2.isDegenerate_fixLeftOp _ _
+              · have hnl : (sc.core.gates kW).lhs.val ≠ M + kQ.val := by have := u.isLt; omega
+                simp only [hnl, h1, ↓reduceIte]; exact Op2.isDegenerate_fixRightOp _ _
+            have h10 : 10 ≤ 20 * ((List.finRange (gA - 1 - 1)).filter (IsGoodUnary sc4.core U4)).length +
+                10 * ((List.finRange (gA - 1 - 1)).filter (IsM1Unary sc4.core U4)).length +
+                20 * ((List.finRange (gA - 1 - 1)).filter (fun j => IsConstOp (sc4.core.gates j).op)).length := by
+              rcases (isDegenerate_iff_const_or_unary _).mp hdeg4 with hco | hu
+              · have hm_c : kW'' ∈ (List.finRange (gA - 1 - 1)).filter (fun j => IsConstOp (sc4.core.gates j).op) :=
+                  List.mem_filter.mpr ⟨List.mem_finRange kW'', hco⟩
+                cases h : (List.finRange (gA - 1 - 1)).filter (fun j => IsConstOp (sc4.core.gates j).op) with
+                | nil => rw [h] at hm_c; cases hm_c
+                | cons _ _ => simp; omega
+              · by_cases hlt : (unarySurvWire (sc4.core.gates kW'')).val < M4
+                · cases hU : U4 ⟨(unarySurvWire (sc4.core.gates kW'')).val, hlt⟩
+                  · have hug : IsGoodUnary sc4.core U4 kW'' = true := by unfold IsGoodUnary; simp [hu, hlt, hU]
+                    have hm_g : kW'' ∈ (List.finRange (gA - 1 - 1)).filter (IsGoodUnary sc4.core U4) :=
+                      List.mem_filter.mpr ⟨List.mem_finRange kW'', hug⟩
+                    cases h : (List.finRange (gA - 1 - 1)).filter (IsGoodUnary sc4.core U4) with
+                    | nil => rw [h] at hm_g; cases hm_g
+                    | cons _ _ => simp; omega
+                  · have hum : IsM1Unary sc4.core U4 kW'' = true := by unfold IsM1Unary; simp [hu, hlt, hU]
+                    have hm_m : kW'' ∈ (List.finRange (gA - 1 - 1)).filter (IsM1Unary sc4.core U4) :=
+                      List.mem_filter.mpr ⟨List.mem_finRange kW'', hum⟩
+                    cases h : (List.finRange (gA - 1 - 1)).filter (IsM1Unary sc4.core U4) with
+                    | nil => rw [h] at hm_m; cases hm_m
+                    | cons _ _ => simp; omega
+                · have hug : IsGoodUnary sc4.core U4 kW'' = true := by unfold IsGoodUnary; simp [hu, hlt]
+                  have hm_g : kW'' ∈ (List.finRange (gA - 1 - 1)).filter (IsGoodUnary sc4.core U4) :=
+                    List.mem_filter.mpr ⟨List.mem_finRange kW'', hug⟩
+                  cases h : (List.finRange (gA - 1 - 1)).filter (IsGoodUnary sc4.core U4) with
+                  | nil => rw [h] at hm_g; cases hm_g
+                  | cons _ _ => simp; omega
+            exact BranchResult.mono (by omega) (BranchResult.shift hpot4 hsweep)
+        cases hc : c_can
+        · exact goodBranch_111_101 pQ ((QuadPoly.RankAtMostTwo.ofGate _ _ _).xorWireConst _ _)
+            (hcan_branch (pQ :: ps) (fun x hx => let h := (inVariety_cons_iff _ _ x).mp hx; ⟨h.2, by rw [hc]; exact h.1⟩))
+            (hnon_branch (pQ.not :: ps) (fun x hx => let h := (inVariety_cons_not_iff _ _ x).mp hx; ⟨h.2, by rw [hc]; exact h.1⟩))
+        · exact goodBranch_101_111 pQ ((QuadPoly.RankAtMostTwo.ofGate _ _ _).xorWireConst _ _)
+            (hnon_branch (pQ :: ps) (fun x hx => let h := (inVariety_cons_iff _ _ x).mp hx; ⟨h.2, by rw [hc]; exact h.1⟩))
+            (hcan_branch (pQ.not :: ps) (fun x hx => let h := (inVariety_cons_not_iff _ _ x).mp hx; ⟨h.2, by rw [hc]; exact h.1⟩))
+      · -- `wW` is NOT in `U4`! Then on BOTH branches `kW''` is `IsConstOp ∨ IsGoodUnary` (`+20`), giving `91 + 20 = 111 ≥ 102`!
+        have hside : ∀ (ps' : List (QuadPoly n)) (cq : Bool),
+            (∀ x, inVariety ps' x = true → inVariety ps x = true ∧ pQ.eval x = cq) →
+            BranchResult ps' f sc.pot 102 := by
+          intro ps' cq hps'
+          rcases hprep ps' cq hps' with hcb |
+            ⟨M4, gL4, hm4, sc4, emb4, U4, hval4, hpot4, hU4_m1, hU4_sub, _, _, _, _, _, hcon4, _, hop4⟩
+          · exact Or.inl hcb
+          · let sc1 := sc.elimGateConst hm kQ cq
+            let sc2 := sc1.elimGateConst hm k0' false
+            have hdead_triv : ((List.finRange (gA - 1 - 1)).filter (fun j => !GateAlive sc4.core j)).length ≤ gA - 1 - 1 := by
+              have h := list_filter_split_length (fun j => !GateAlive sc4.core j) (List.finRange (gA - 1 - 1))
+              rw [List.length_finRange] at h; omega
+            have hsweep := elim_deg_sweep_U hm4 sc4 hval4 U4 hU4_m1 (gA - 1 - 1) false hdead_triv (fun h => by cases h)
+            have hdeg4 : (sc4.core.gates kW'').op.isDegenerate = true := by
+              rw [hop4 kW'', hq_op_spec cq kW hkQW]
+              rcases hwW_in with ⟨h1, _⟩ | ⟨h1, _⟩
+              · simp only [h1, ↓reduceIte]; exact Op2.isDegenerate_fixLeftOp _ _
+              · have hnl : (sc.core.gates kW).lhs.val ≠ M + kQ.val := fun h =>
+                  hM.all_lhs_ne_rhs kW (Fin.ext (h.trans h1.symm))
+                simp only [hnl, h1, ↓reduceIte]; exact Op2.isDegenerate_fixRightOp _ _
+            have hco_or_ug : IsConstOp (sc4.core.gates kW'').op = true ∨ IsGoodUnary sc4.core U4 kW'' = true := by
+              rcases (isDegenerate_iff_const_or_unary _).mp hdeg4 with hco | hu
+              · exact Or.inl hco
+              · right; unfold IsGoodUnary; simp only [hu, Bool.true_and]
+                by_cases hlt : (unarySurvWire (sc4.core.gates kW'')).val < M4
+                · simp only [hlt, ↓reduceDIte]
+                  cases hU : U4 ⟨(unarySurvWire (sc4.core.gates kW'')).val, hlt⟩
+                  · rfl
+                  · exfalso
+                    let i4 : Fin M4 := ⟨(unarySurvWire (sc4.core.gates kW'')).val, hlt⟩
+                    have hec4 : 1 ≤ sc4.core.essContrib ⟨i4.val, by omega⟩ kW'' := by
+                      rcases unaryOp_exact_spec (sc4.core.gates kW'') hu with ⟨_, _, _, hdr_imp⟩
+                      unfold Circuit.essContrib
+                      cases hdl : (sc4.core.gates kW'').op.depLeft
+                      · have hdr := hdr_imp hdl
+                        have hi4 : (sc4.core.gates kW'').rhs.val = i4.val := by dsimp [i4, unarySurvWire]; simp [hdl]
+                        simp [hdr, hi4]
+                      · have hi4 : (sc4.core.gates kW'').lhs.val = i4.val := by dsimp [i4, unarySurvWire]; simp [hdl]
+                        simp [hi4]
+                    have hec2 : 1 ≤ sc2.core.essContrib ⟨(emb4 i4).val, by omega⟩ kW'' := Nat.le_trans hec4 (hcon4 i4 kW'')
+                    -- Pull `hec2` back to `sc`: `emb4 i4` MUST be `wW`, contradicting `hW_u4`!
+                    have hreads_sc : (sc.core.gates kW).lhs.val = (emb4 i4).val ∨ (sc.core.gates kW).rhs.val = (emb4 i4).val := by
+                      have hsh : shiftUpFin kQ (shiftUpFin k0' kW'') = kW := by
+                        apply Fin.ext; unfold shiftUpFin; dsimp [kW'', k0']
+                        simp only [show ¬ (kW.val - 2 < k0.val) by omega, ↓reduceIte]
+                        simp only [show ¬ (kW.val - 2 + 1 < kQ.val) by omega, ↓reduceIte]; omega
+                      have h1 := essContrib_elimGateConst_prim_le hm sc1.core k0' false (emb4 i4) kW''
+                      have h2 := essContrib_elimGateConst_prim_le hm sc.core kQ cq (emb4 i4) (shiftUpFin k0' kW'')
+                      rw [hsh] at h2
+                      have hpos : 1 ≤ sc.core.essContrib ⟨(emb4 i4).val, by omega⟩ kW := by
+                        dsimp only [sc2, sc1, SemiCircuit.elimGateConst] at hec2 h1 h2 ⊢; omega
+                      unfold Circuit.essContrib at hpos
+                      by_cases h1 : (sc.core.gates kW).lhs.val = (emb4 i4).val
+                      · exact Or.inl h1
+                      · by_cases h2 : (sc.core.gates kW).rhs.val = (emb4 i4).val
+                        · exact Or.inr h2
+                        · simp [beq_false_of_ne h1, beq_false_of_ne h2] at hpos
+                    have hwW_eq : wW.val = (emb4 i4).val := by
+                      have hlt_emb := (emb4 i4).isLt
+                      rcases hwW_in with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hreads_sc with h3 | h3
+                      · dsimp only at h1; omega
+                      · have h2v : (sc.core.gates kW).rhs.val = wW.val := congrArg Fin.val h2
+                        omega
+                      · have h2v : (sc.core.gates kW).lhs.val = wW.val := congrArg Fin.val h2
+                        omega
+                      · dsimp only at h1; omega
+                    apply hW_u4
+                    refine ⟨hwW_eq ▸ (emb4 i4).isLt, ?_⟩
+                    have hfin : (⟨wW.val, hwW_eq ▸ (emb4 i4).isLt⟩ : Fin M) = emb4 i4 := Fin.ext hwW_eq
+                    rw [hfin]; exact hU4_sub i4 hU
+                · simp [hlt]
+            have h20 : 20 ≤ 20 * ((List.finRange (gA - 1 - 1)).filter (IsGoodUnary sc4.core U4)).length +
+                10 * ((List.finRange (gA - 1 - 1)).filter (IsM1Unary sc4.core U4)).length +
+                20 * ((List.finRange (gA - 1 - 1)).filter (fun j => IsConstOp (sc4.core.gates j).op)).length := by
+              rcases hco_or_ug with hco | hug
+              · have hm_c : kW'' ∈ (List.finRange (gA - 1 - 1)).filter (fun j => IsConstOp (sc4.core.gates j).op) :=
+                  List.mem_filter.mpr ⟨List.mem_finRange kW'', hco⟩
+                cases h : (List.finRange (gA - 1 - 1)).filter (fun j => IsConstOp (sc4.core.gates j).op) with
+                | nil => rw [h] at hm_c; cases hm_c
+                | cons _ _ => simp; omega
+              · have hm_g : kW'' ∈ (List.finRange (gA - 1 - 1)).filter (IsGoodUnary sc4.core U4) :=
+                  List.mem_filter.mpr ⟨List.mem_finRange kW'', hug⟩
+                cases h : (List.finRange (gA - 1 - 1)).filter (IsGoodUnary sc4.core U4) with
+                | nil => rw [h] at hm_g; cases hm_g
+                | cons _ _ => simp; omega
+            exact BranchResult.mono (by omega) (BranchResult.shift hpot4 hsweep)
+        exact goodBranch_102_102 pQ ((QuadPoly.RankAtMostTwo.ofGate _ _ _).xorWireConst _ _)
+          (hside (pQ :: ps) false (fun x hx => let h := (inVariety_cons_iff _ _ x).mp hx; ⟨h.2, h.1⟩))
+          (hside (pQ.not :: ps) true (fun x hx => let h := (inVariety_cons_not_iff _ _ x).mp hx; ⟨h.2, h.1⟩))
+
+theorem classify_top_gate_consumer {n M gL gA : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {sc : SemiCircuit n M gL gA} (hM : SemiCircuit.MinimalSC ps f M gL gA sc)
+    (k0 : Fin gA) (l r : Fin M) (hlr : l ≠ r) (cout : Bool)
+    (hl0 : (sc.core.gates k0).lhs.val = l.val) (hr0 : (sc.core.gates k0).rhs.val = r.val)
+    (hnosh : ∀ j : Fin gL, ¬ ((sc.es j).has l = true ∧ (sc.es j).has r = true))
+    (hl_df : degL sc.es l + sc.core.fanout ⟨l.val, by omega⟩ ≤ 2)
+    (hl_out : sc.core.isOutWire_bool ⟨l.val, by omega⟩ = false)
+    (hr_df : degL sc.es r + sc.core.fanout ⟨r.val, by omega⟩ ≤ 2)
+    (hr_out : sc.core.isOutWire_bool ⟨r.val, by omega⟩ = false) :
+    GoodBranch ps f sc.pot ∨
+    TopGateIsGood sc k0 ∨ TopGateIsBad sc k0 cout ∨ TopGateIsBad sc k0 (!cout) := by
+  by_cases hout : sc.core.isOutWire_bool ⟨M + k0.val, by omega⟩ = true
+  · -- `k0` is the output wire ⇒ branching on `pG0` makes `f` constant on BOTH sides!
+    left
+    let pG0 := QuadPoly.ofOp2Aff (sc.core.gates k0).op (sc.wires l) (sc.wires r)
+    have hpG0 : ∀ x, pG0.eval x = sc.core.evalWire (fun u => (sc.wires u).eval x) ⟨M + k0.val, by omega⟩ := fun x => by
+      dsimp only [pG0]; rw [QuadPoly.eval_ofOp2Aff, Circuit.evalWire_gate]
+      have h1 : sc.core.evalWire (fun u => (sc.wires u).eval x) (Circuit.castWire k0.isLt (sc.core.gates k0).lhs) = (sc.wires l).eval x := by
+        rw [Circuit.evalWire_input_of_lt _ _ _ (by dsimp [Circuit.castWire]; omega)]
+        exact congrArg (fun u => (sc.wires u).eval x) (Fin.ext hl0)
+      have h2 : sc.core.evalWire (fun u => (sc.wires u).eval x) (Circuit.castWire k0.isLt (sc.core.gates k0).rhs) = (sc.wires r).eval x := by
+        rw [Circuit.evalWire_input_of_lt _ _ _ (by dsimp [Circuit.castWire]; omega)]
+        exact congrArg (fun u => (sc.wires u).eval x) (Fin.ext hr0)
+      rw [h1, h2]
+    have hconst : ∀ (ps' : List (QuadPoly n)) (cv : Bool),
+        (∀ x, inVariety ps' x = true → inVariety ps x = true ∧ pG0.eval x = cv) →
+        BranchResult ps' f sc.pot 102 := by
+      intro ps' cv hps'; left
+      unfold Circuit.isOutWire_bool at hout
+      cases hco : sc.core.out with
+      | const b => exact ⟨b, fun x hx => by rw [← hM.valid.2 x (hps' x hx).1]; unfold Circuit.eval; rw [hco]⟩
+      | wire ow neg =>
+        rw [hco] at hout; have how : ow = ⟨M + k0.val, by omega⟩ := Fin.ext (beq_iff_eq.mp hout)
+        refine ⟨Op2.applyNeg neg cv, fun x hx => ?_⟩
+        rw [← hM.valid.2 x (hps' x hx).1]; unfold Circuit.eval; rw [hco]; dsimp only
+        rw [how, ← hpG0 x, (hps' x hx).2]
+    exact goodBranch_102_102 pG0 (QuadPoly.RankAtMostTwo.ofGate _ _ _)
+      (hconst (pG0 :: ps) false (fun x hx => let h := (inVariety_cons_iff _ _ x).mp hx; ⟨h.2, h.1⟩))
+      (hconst (pG0.not :: ps) true (fun x hx => let h := (inVariety_cons_not_iff _ _ x).mp hx; ⟨h.2, h.1⟩))
+  · have hout_f : sc.core.isOutWire_bool ⟨M + k0.val, by omega⟩ = false := Bool.eq_false_iff.mpr hout
+    have hfo_pos : 1 ≤ sc.core.fanout ⟨M + k0.val, by omega⟩ := by
+      rcases hM.all_alive k0 with h | h; exact h; rw [hout_f] at h; cases h
+    by_cases hfo2 : 2 ≤ sc.core.fanout ⟨M + k0.val, by omega⟩
+    · exact Or.inr (Or.inl ⟨hout_f, Or.inl hfo2⟩)
+    · have hfo1 : sc.core.fanout ⟨M + k0.val, by omega⟩ = 1 := by omega
+      rcases sc.core.exists_unique_reader_of_fanout_one hM.all_nonDeg hM.all_lhs_ne_rhs ⟨M + k0.val, by omega⟩ hfo1 with
+        ⟨kQ, hrQ, _⟩
+      let wQ := sc.core.otherOperand ⟨M + k0.val, by omega⟩ kQ
+      have ⟨hwQ_ne, hwQ_in⟩ := sc.core.otherOperand_spec ⟨M + k0.val, by omega⟩ kQ (hM.all_lhs_ne_rhs kQ) hrQ
+      by_cases hzm1 : ∃ hlt : wQ.val < M, sc.isMle1 ⟨wQ.val, hlt⟩ = true
+      · rcases hzm1 with ⟨hltM, hzm1⟩
+        let z : Fin M := ⟨wQ.val, hltM⟩
+        have hQin : ((sc.core.gates kQ).lhs.val = M + k0.val ∧ (sc.core.gates kQ).rhs.val = z.val) ∨
+            ((sc.core.gates kQ).rhs.val = M + k0.val ∧ (sc.core.gates kQ).lhs.val = z.val) := by
+          rcases hwQ_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
+          · exact Or.inl ⟨h1, congrArg Fin.val h2⟩
+          · exact Or.inr ⟨h1, congrArg Fin.val h2⟩
+        cases hQx : (sc.core.gates kQ).op.isXor
+        · -- `kQ` is NONLINEAR!
+          have hQnl := Op2.not_deg_not_xor_isNonlinear _ (hM.all_nonDeg kQ) hQx
+          rcases Op2.nonlinear_exact_spec (sc.core.gates kQ).op hQnl with ⟨clQ, crQ, _, _, _, _, _, hcanL, hcanR, _, _⟩
+          rcases hQin with ⟨h1, h2⟩ | ⟨h1, h2⟩
+          · by_cases hc : clQ = cout
+            · subst hc; exact Or.inr (Or.inr (Or.inl ⟨hout_f, hfo1, kQ, z, hzm1, Or.inl ⟨h1, h2, hcanL⟩⟩))
+            · have hc' : clQ = !cout := by cases clQ <;> cases cout <;> simp at hc ⊢
+              subst hc'; exact Or.inr (Or.inr (Or.inr ⟨hout_f, hfo1, kQ, z, hzm1, Or.inl ⟨h1, h2, hcanL⟩⟩))
+          · by_cases hc : crQ = cout
+            · subst hc; exact Or.inr (Or.inr (Or.inl ⟨hout_f, hfo1, kQ, z, hzm1, Or.inr ⟨h1, h2, hcanR⟩⟩))
+            · have hc' : crQ = !cout := by cases crQ <;> cases cout <;> simp at hc ⊢
+              subst hc'; exact Or.inr (Or.inr (Or.inr ⟨hout_f, hfo1, kQ, z, hzm1, Or.inr ⟨h1, h2, hcanR⟩⟩))
+        · -- `kQ` is XOR reading `z ∈ M_{≤1}` ⇒ `q_branch_universal` closes IMMEDIATELY!
+          exact Or.inl (q_branch_universal hM k0 kQ l r z hlr hl0 hr0 hnosh hl_df hl_out hr_df hr_out hfo1 hout_f hQx hQin hzm1)
+      · -- `wQ` is NOT an `M_{≤1}` wire ⇒ `TopGateIsGood sc k0`!
+        refine Or.inr (Or.inl ⟨hout_f, Or.inr ⟨hfo1, kQ, hrQ, fun z hz => ?_⟩⟩)
+        have hltz := z.isLt
+        rcases hwQ_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
+        · dsimp only at h1
+          have h2v : (sc.core.gates kQ).rhs.val = wQ.val := congrArg Fin.val h2
+          refine ⟨by omega, fun heq => ?_⟩
+          have hwlt : wQ.val < M := by omega
+          apply hzm1; refine ⟨hwlt, ?_⟩
+          have hfin : (⟨wQ.val, hwlt⟩ : Fin M) = z := Fin.ext (h2v.symm.trans heq)
+          rw [hfin]; exact hz
+        · dsimp only at h1
+          have h2v : (sc.core.gates kQ).lhs.val = wQ.val := congrArg Fin.val h2
+          refine ⟨fun heq => ?_, by omega⟩
+          have hwlt : wQ.val < M := by omega
+          apply hzm1; refine ⟨hwlt, ?_⟩
+          have hfin : (⟨wQ.val, hwlt⟩ : Fin M) = z := Fin.ext (h2v.symm.trans heq)
+          rw [hfin]; exact hz
+
+private theorem branch_on_outWire {n M gL gA : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {sc : SemiCircuit n M gL gA} (hM : SemiCircuit.MinimalSC ps f M gL gA sc)
+    (w : Fin M) (hout : sc.core.isOutWire_bool ⟨w.val, by omega⟩ = true) :
+    GoodBranch ps f sc.pot := by
+  let p := QuadPoly.ofAff (sc.wires w)
+  unfold Circuit.isOutWire_bool at hout
+  cases hco : sc.core.out with
+  | const b =>
+    left; refine ⟨b, fun x hx => ?_⟩
+    rw [← hM.valid.2 x hx]; unfold Circuit.eval; rw [hco]
+  | wire ow neg =>
+    rw [hco] at hout
+    have how : ow = ⟨w.val, by omega⟩ := Fin.ext (beq_iff_eq.mp hout)
+    have h0 : BranchResult (p :: ps) f sc.pot 102 := by
+      left; refine ⟨Op2.applyNeg neg false, fun x hx => ?_⟩
+      have ⟨hp0, hps⟩ := (inVariety_cons_iff p ps x).mp hx
+      rw [QuadPoly.eval_ofAff] at hp0
+      rw [← hM.valid.2 x hps]; unfold Circuit.eval; rw [hco]; dsimp only
+      rw [how, Circuit.evalWire_input_of_lt _ _ _ w.isLt]
+      have hfin : (⟨w.val, w.isLt⟩ : Fin M) = w := rfl
+      rw [hfin, hp0]
+    have h1 : BranchResult (p.not :: ps) f sc.pot 102 := by
+      left; refine ⟨Op2.applyNeg neg true, fun x hx => ?_⟩
+      have ⟨hp1, hps⟩ := (inVariety_cons_not_iff p ps x).mp hx
+      rw [QuadPoly.eval_ofAff] at hp1
+      rw [← hM.valid.2 x hps]; unfold Circuit.eval; rw [hco]; dsimp only
+      rw [how, Circuit.evalWire_input_of_lt _ _ _ w.isLt]
+      have hfin : (⟨w.val, w.isLt⟩ : Fin M) = w := rfl
+      rw [hfin, hp1]
+    exact goodBranch_102_102 p (QuadPoly.RankAtMostTwo.ofAff _) h0 h1
+
+private theorem lin_branch_m1_goodBranch {n M gL gA : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {sc : SemiCircuit n M gL gA} (hM : SemiCircuit.MinimalSC ps f M gL gA sc)
+    (b : Fin M) (hb_m1 : sc.isMle1 b = false)
+    (hcase : 2 ≤ (((List.finRange gA).filter (sc.core.gateReads ⟨b.val, by omega⟩)).filter (GateOtherIsM1 sc b)).length ∨
+      (1 ≤ (((List.finRange gA).filter (sc.core.gateReads ⟨b.val, by omega⟩)).filter (GateOtherIsM1 sc b)).length ∧
+       3 ≤ degL sc.es b + sc.core.fanout ⟨b.val, by omega⟩)) :
+    GoodBranch ps f sc.pot := by
+  let reads := (List.finRange gA).filter (sc.core.gateReads ⟨b.val, by omega⟩)
+  let p0 := QuadPoly.ofAff ((sc.wires b).addConst false)
+  let p1 := QuadPoly.ofAff ((sc.wires b).addConst true)
+  have hp_eq : ∀ x, inVariety (p1 :: ps) x = inVariety (p0.not :: ps) x := fun x => by
+    simp only [inVariety_cons, QuadPoly.eval_not, p0, p1, QuadPoly.eval_ofAff, AffForm.eval_addConst]
+    cases (sc.wires b).eval x <;> rfl
+  have hbr0 := lin_branch_drop hM b hb_m1 false
+  have hbr1 := branchResult_equiv hp_eq (lin_branch_drop hM b hb_m1 true)
+  let S_can0 := reads.filter (fun k => GateOtherIsM1 sc b k && GateCanBy sc.core b false k)
+  let S_non0 := reads.filter (fun k => GateOtherIsM1 sc b k && !GateCanBy sc.core b false k)
+  let S_can1 := reads.filter (fun k => GateOtherIsM1 sc b k && GateCanBy sc.core b true k)
+  let S_non1 := reads.filter (fun k => GateOtherIsM1 sc b k && !GateCanBy sc.core b true k)
+  let S_norm := reads.filter (fun k => !GateOtherIsM1 sc b k)
+  have hcan_flip : ∀ k ∈ reads, GateOtherIsM1 sc b k = true →
+      GateCanBy sc.core b true k = !(GateCanBy sc.core b false k) := by
+    intro k hk hm1k
+    have hrk := (List.mem_filter.mp hk).2
+    have ⟨hl_lt, hr_lt⟩ : (sc.core.gates k).lhs.val < M ∧ (sc.core.gates k).rhs.val < M := by
+      unfold GateOtherIsM1 at hm1k
+      by_cases hl : (sc.core.gates k).lhs.val = b.val
+      · simp only [hl, beq_self_eq_true, ↓reduceIte] at hm1k
+        by_cases hrl : (sc.core.gates k).rhs.val < M
+        · exact ⟨by rw [hl]; exact b.isLt, hrl⟩
+        · simp [hrl] at hm1k
+      · simp only [beq_false_of_ne hl, Bool.false_eq_true, ↓reduceIte] at hm1k
+        by_cases hr' : (sc.core.gates k).rhs.val = b.val
+        · simp only [hr', beq_self_eq_true, ↓reduceIte] at hm1k
+          by_cases hll : (sc.core.gates k).lhs.val < M
+          · exact ⟨hll, by rw [hr']; exact b.isLt⟩
+          · simp [hll] at hm1k
+        · simp [beq_false_of_ne hr'] at hm1k
+    exact gateCanBy_not_of_nonlinear sc.core b k (hM.all_lhs_ne_rhs k) (hM.top_isNonlinear k hl_lt hr_lt) hrk
+  have hlen_swap1 : S_can1.length = S_non0.length := by
+    have hfilt : ∀ l0 : List (Fin gA), (∀ k ∈ l0, k ∈ reads) →
+        l0.filter (fun k => GateOtherIsM1 sc b k && GateCanBy sc.core b true k) =
+        l0.filter (fun k => GateOtherIsM1 sc b k && !GateCanBy sc.core b false k) := by
+      intro l0; induction l0 with
+      | nil => intro _; rfl
+      | cons a tl ih =>
+        intro hsub; simp only [List.filter_cons]
+        rw [ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy))]
+        cases hm : GateOtherIsM1 sc b a
+        · simp
+        · simp [hcan_flip a (hsub a List.mem_cons_self) hm]
+    exact congrArg List.length (hfilt reads (fun _ h => h))
+  have hlen_swap2 : S_non1.length = S_can0.length := by
+    have hfilt : ∀ l0 : List (Fin gA), (∀ k ∈ l0, k ∈ reads) →
+        l0.filter (fun k => GateOtherIsM1 sc b k && !GateCanBy sc.core b true k) =
+        l0.filter (fun k => GateOtherIsM1 sc b k && GateCanBy sc.core b false k) := by
+      intro l0; induction l0 with
+      | nil => intro _; rfl
+      | cons a tl ih =>
+        intro hsub; simp only [List.filter_cons]
+        rw [ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy))]
+        cases hm : GateOtherIsM1 sc b a
+        · simp
+        · simp [hcan_flip a (hsub a List.mem_cons_self) hm]
+    exact congrArg List.length (hfilt reads (fun _ h => h))
+  have hsum_m1 : S_can0.length + S_non0.length = (reads.filter (GateOtherIsM1 sc b)).length := by
+    have hgen : ∀ l0 : List (Fin gA),
+        (l0.filter (fun k => GateOtherIsM1 sc b k && GateCanBy sc.core b false k)).length +
+        (l0.filter (fun k => GateOtherIsM1 sc b k && !GateCanBy sc.core b false k)).length =
+        (l0.filter (GateOtherIsM1 sc b)).length := by
+      intro l0; induction l0 with
+      | nil => simp
+      | cons a tl ih =>
+        simp only [List.filter_cons]
+        cases GateOtherIsM1 sc b a <;> cases GateCanBy sc.core b false a <;> simp <;> omega
+    exact hgen reads
+  have hsum_reads : (reads.filter (GateOtherIsM1 sc b)).length + S_norm.length = sc.core.fanout ⟨b.val, by omega⟩ := by
+    have hsp := list_filter_split_length (GateOtherIsM1 sc b) reads
+    have hfo := sc.core.fanout_eq_filter_reads hM.all_nonDeg hM.all_lhs_ne_rhs ⟨b.val, by omega⟩
+    dsimp only [S_norm, reads] at hsp hfo ⊢; omega
+  dsimp only [reads] at hsum_m1 hsum_reads
+  change BranchResult (p0 :: ps) f sc.pot
+    (41 + 20 * degL sc.es b + 61 * S_can0.length + 10 * S_non0.length + 20 * S_norm.length + _) at hbr0
+  change BranchResult (p0.not :: ps) f sc.pot
+    (41 + 20 * degL sc.es b + 61 * S_can1.length + 10 * S_non1.length + 20 * S_norm.length + _) at hbr1
+  by_cases hm2 : 2 ≤ (((List.finRange gA).filter (sc.core.gateReads ⟨b.val, by omega⟩)).filter (GateOtherIsM1 sc b)).length
+  · by_cases hc0 : 2 ≤ S_can0.length
+    · exact goodBranch_162_60 p0 (QuadPoly.RankAtMostTwo.ofAff _) (BranchResult.mono (by omega) hbr0) (BranchResult.mono (by omega) hbr1)
+    · by_cases hc1 : 2 ≤ S_non0.length
+      · exact goodBranch_60_162 p0 (QuadPoly.RankAtMostTwo.ofAff _) (BranchResult.mono (by omega) hbr0) (BranchResult.mono (by omega) hbr1)
+      · exact goodBranch_102_102 p0 (QuadPoly.RankAtMostTwo.ofAff _) (BranchResult.mono (by omega) hbr0) (BranchResult.mono (by omega) hbr1)
+  · have ⟨hm1, h3⟩ : 1 ≤ (((List.finRange gA).filter (sc.core.gateReads ⟨b.val, by omega⟩)).filter (GateOtherIsM1 sc b)).length ∧
+        3 ≤ degL sc.es b + sc.core.fanout ⟨b.val, by omega⟩ := by
+      rcases hcase with h | h; exact absurd h hm2; exact h
+    have hmb1 : (((List.finRange gA).filter (sc.core.gateReads ⟨b.val, by omega⟩)).filter (GateOtherIsM1 sc b)).length = 1 := by omega
+    by_cases hc0 : 1 ≤ S_can0.length
+    · exact goodBranch_132_91 p0 (QuadPoly.RankAtMostTwo.ofAff _) (BranchResult.mono (by omega) hbr0) (BranchResult.mono (by omega) hbr1)
+    · exact goodBranch_91_132 p0 (QuadPoly.RankAtMostTwo.ofAff _) (BranchResult.mono (by omega) hbr0) (BranchResult.mono (by omega) hbr1)
+
+private theorem lin_branch_regB_goodBranch {n M gL gA : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {sc : SemiCircuit n M gL gA} (hM : SemiCircuit.MinimalSC ps f M gL gA sc)
+    (hRegB : ∀ k : Fin gA, (hl : (sc.core.gates k).lhs.val < M) → (hr : (sc.core.gates k).rhs.val < M) →
+      sc.isMle1 ⟨(sc.core.gates k).lhs.val, hl⟩ = false ∧ sc.isMle1 ⟨(sc.core.gates k).rhs.val, hr⟩ = false)
+    (w : Fin M) (hw_m1 : sc.isMle1 w = false)
+    (k0 : Fin gA) (hl0_lt : (sc.core.gates k0).lhs.val < M) (hr0_lt : (sc.core.gates k0).rhs.val < M)
+    (hk0_r : sc.core.gateReads ⟨w.val, by omega⟩ k0 = true)
+    (h3 : 3 ≤ degL sc.es w + sc.core.fanout ⟨w.val, by omega⟩) :
+    GoodBranch ps f sc.pot := by
+  let reads := (List.finRange gA).filter (sc.core.gateReads ⟨w.val, by omega⟩)
+  let p0 := QuadPoly.ofAff ((sc.wires w).addConst false)
+  let p1 := QuadPoly.ofAff ((sc.wires w).addConst true)
+  have hp_eq : ∀ x, inVariety (p1 :: ps) x = inVariety (p0.not :: ps) x := fun x => by
+    simp only [inVariety_cons, QuadPoly.eval_not, p0, p1, QuadPoly.eval_ofAff, AffForm.eval_addConst]
+    cases (sc.wires w).eval x <;> rfl
+  have hbr0 := lin_branch_drop hM w hw_m1 false
+  have hbr1 := branchResult_equiv hp_eq (lin_branch_drop hM w hw_m1 true)
+  have hno_m1 : ∀ k ∈ reads, GateOtherIsM1 sc w k = false := by
+    intro k hk; cases hm : GateOtherIsM1 sc w k
+    · rfl
+    · exfalso; unfold GateOtherIsM1 at hm
+      by_cases hl : (sc.core.gates k).lhs.val = w.val
+      · simp only [hl, beq_self_eq_true, ↓reduceIte] at hm
+        by_cases hrl : (sc.core.gates k).rhs.val < M
+        · simp only [hrl, ↓reduceDIte] at hm
+          have hfalse := (hRegB k (by rw [hl]; exact w.isLt) hrl).2
+          rw [hfalse] at hm; cases hm
+        · simp [hrl] at hm
+      · simp only [beq_false_of_ne hl, Bool.false_eq_true, ↓reduceIte] at hm
+        by_cases hr' : (sc.core.gates k).rhs.val = w.val
+        · simp only [hr', beq_self_eq_true, ↓reduceIte] at hm
+          by_cases hll : (sc.core.gates k).lhs.val < M
+          · simp only [hll, ↓reduceDIte] at hm
+            have hfalse := (hRegB k hll (by rw [hr']; exact w.isLt)).1
+            rw [hfalse] at hm; cases hm
+          · simp [hll] at hm
+        · simp [beq_false_of_ne hr'] at hm
+  have hcan_nil : ∀ cv : Bool, reads.filter (fun k => GateOtherIsM1 sc w k && GateCanBy sc.core w cv k) = [] := by
+    intro cv; have hgen : ∀ l0 : List (Fin gA), (∀ k ∈ l0, GateOtherIsM1 sc w k = false) →
+        l0.filter (fun k => GateOtherIsM1 sc w k && GateCanBy sc.core w cv k) = [] := by
+      intro l0; induction l0 with
+      | nil => intro _; rfl
+      | cons a tl ih =>
+        intro hall; simp only [List.filter_cons, hall a List.mem_cons_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
+        exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
+    exact hgen reads hno_m1
+  have hnorm_eq : (reads.filter (fun k => !GateOtherIsM1 sc w k)).length = sc.core.fanout ⟨w.val, by omega⟩ := by
+    have hgen : ∀ l0 : List (Fin gA), (∀ k ∈ l0, GateOtherIsM1 sc w k = false) →
+        l0.filter (fun k => !GateOtherIsM1 sc w k) = l0 := by
+      intro l0; induction l0 with
+      | nil => intro _; rfl
+      | cons a tl ih =>
+        intro hall; simp only [List.filter_cons, hall a List.mem_cons_self, Bool.not_false, ↓reduceIte]
+        rw [ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))]
+    rw [hgen reads hno_m1, ← sc.core.fanout_eq_filter_reads hM.all_nonDeg hM.all_lhs_ne_rhs ⟨w.val, by omega⟩]
+  have hk0_mem : k0 ∈ reads := List.mem_filter.mpr ⟨List.mem_finRange k0, hk0_r⟩
+  have hflip := gateCanBy_not_of_nonlinear sc.core w k0 (hM.all_lhs_ne_rhs k0) (hM.top_isNonlinear k0 hl0_lt hr0_lt) hk0_r
+  cases hc0 : GateCanBy sc.core w false k0
+  · rw [hc0] at hflip
+    have hany1 : reads.any (GateCanBy sc.core w true) = true :=
+      List.any_eq_true.mpr ⟨k0, hk0_mem, hflip⟩
+    have hnil1 := hcan_nil true
+    dsimp only at hbr0 hbr1
+    rw [hnil1, hany1] at hbr1
+    have hd0 : 101 ≤ 41 + 20 * degL sc.es w +
+        61 * (reads.filter (fun k => GateOtherIsM1 sc w k && GateCanBy sc.core w false k)).length +
+        10 * (reads.filter (fun k => GateOtherIsM1 sc w k && !GateCanBy sc.core w false k)).length +
+        20 * (reads.filter (fun k => !GateOtherIsM1 sc w k)).length +
+        (if reads.filter (fun k => GateOtherIsM1 sc w k && GateCanBy sc.core w false k) = [] ∧
+            reads.any (GateCanBy sc.core w false) = true then 10 else 0) := by omega
+    have hd1 : 111 ≤ 41 + 20 * degL sc.es w + 61 * ([] : List (Fin gA)).length +
+        10 * (reads.filter (fun k => GateOtherIsM1 sc w k && !GateCanBy sc.core w true k)).length +
+        20 * (reads.filter (fun k => !GateOtherIsM1 sc w k)).length +
+        (if ([] : List (Fin gA)) = [] ∧ true = true then 10 else 0) := by simp; omega
+    exact goodBranch_101_111 p0 (QuadPoly.RankAtMostTwo.ofAff _) (BranchResult.mono hd0 hbr0) (BranchResult.mono hd1 hbr1)
+  · have hany0 : reads.any (GateCanBy sc.core w false) = true :=
+      List.any_eq_true.mpr ⟨k0, hk0_mem, hc0⟩
+    have hnil0 := hcan_nil false
+    dsimp only at hbr0 hbr1
+    rw [hnil0, hany0] at hbr0
+    have hd0 : 111 ≤ 41 + 20 * degL sc.es w + 61 * ([] : List (Fin gA)).length +
+        10 * (reads.filter (fun k => GateOtherIsM1 sc w k && !GateCanBy sc.core w false k)).length +
+        20 * (reads.filter (fun k => !GateOtherIsM1 sc w k)).length +
+        (if ([] : List (Fin gA)) = [] ∧ true = true then 10 else 0) := by simp; omega
+    have hd1 : 101 ≤ 41 + 20 * degL sc.es w +
+        61 * (reads.filter (fun k => GateOtherIsM1 sc w k && GateCanBy sc.core w true k)).length +
+        10 * (reads.filter (fun k => GateOtherIsM1 sc w k && !GateCanBy sc.core w true k)).length +
+        20 * (reads.filter (fun k => !GateOtherIsM1 sc w k)).length +
+        (if reads.filter (fun k => GateOtherIsM1 sc w k && GateCanBy sc.core w true k) = [] ∧
+            reads.any (GateCanBy sc.core w true) = true then 10 else 0) := by omega
+    exact goodBranch_111_101 p0 (QuadPoly.RankAtMostTwo.ofAff _) (BranchResult.mono hd0 hbr0) (BranchResult.mono hd1 hbr1)
+
+private theorem g0_branch_dispatch_noTwin {n M gL gA : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {sc : SemiCircuit n M gL gA} (hM : SemiCircuit.MinimalSC ps f M gL gA sc)
+    (k0 : Fin gA) (l r : Fin M) (hlr : l ≠ r)
+    (hl0 : (sc.core.gates k0).lhs.val = l.val) (hr0 : (sc.core.gates k0).rhs.val = r.val)
+    (hnosh : ∀ j : Fin gL, ¬ ((sc.es j).has l = true ∧ (sc.es j).has r = true))
+    (hno_lr_m1 : ∀ j : Fin gA, j ≠ k0 →
+      (sc.core.gateReads ⟨l.val, by omega⟩ j = true ∨ sc.core.gateReads ⟨r.val, by omega⟩ j = true) →
+      ∀ u : Fin M, sc.isMle1 u = true →
+        (sc.core.gates j).lhs.val ≠ u.val ∧ (sc.core.gates j).rhs.val ≠ u.val)
+    (hl_df : degL sc.es l + sc.core.fanout ⟨l.val, by omega⟩ ≤ 2)
+    (hl_out : sc.core.isOutWire_bool ⟨l.val, by omega⟩ = false)
+    (hr_df : degL sc.es r + sc.core.fanout ⟨r.val, by omega⟩ ≤ 2)
+    (hr_out : sc.core.isOutWire_bool ⟨r.val, by omega⟩ = false) :
+    let reads_lr := (List.finRange gA).filter (fun j =>
+      (j != k0) && (sc.core.gateReads ⟨l.val, by omega⟩ j || sc.core.gateReads ⟨r.val, by omega⟩ j))
+    let base_nc := 20 * (degL sc.es l + degL sc.es r) +
+      (if sc.isMle1 l then 31 else 41) + (if sc.isMle1 r then 31 else 41) + 20 * reads_lr.length
+    GoodBranch ps f sc.pot ∨
+    ∃ p : QuadPoly n, p.RankAtMostTwo ∧
+      ((BranchResult (p :: ps) f sc.pot (40 + lrGain sc l + lrGain sc r) ∧
+       BranchResult (p.not :: ps) f sc.pot (base_nc + 40)) ∨
+      (BranchResult (p :: ps) f sc.pot (81 + lrGain sc l + lrGain sc r) ∧
+       BranchResult (p.not :: ps) f sc.pot (base_nc + 30)) ∨
+      (BranchResult (p :: ps) f sc.pot (30 + lrGain sc l + lrGain sc r) ∧
+       BranchResult (p.not :: ps) f sc.pot (base_nc + 71))) := by
+  intro reads_lr base_nc
+  have hnl := hM.top_isNonlinear k0 (by rw [hl0]; exact l.isLt) (by rw [hr0]; exact r.isLt)
+  rcases Op2.nonlinear_exact_spec _ hnl with ⟨cl, cr, cout, _, _, _, hncout, _, _, _, _⟩
+  let pG0 := QuadPoly.ofOp2Aff (sc.core.gates k0).op (sc.wires l) (sc.wires r)
+  let p := if cout then pG0.not else pG0
+  have ⟨hps0, hps1⟩ := g0_quad_poly_spec sc ps k0 l r cl cr cout hl0 hr0 hncout
+  have hc_cout := g0_branch_cout hM k0 l r hlr cout hl0 hr0 hnosh hl_df hl_out hr_df hr_out hps0
+  have hc_ncout := g0_branch_not_cout_noTwin hM k0 l r hlr cl cr cout hl0 hr0 hnosh hno_lr_m1 hps1
+  rcases classify_top_gate_consumer hM k0 l r hlr cout hl0 hr0 hnosh hl_df hl_out hr_df hr_out with
+    hgb | hG | hB0 | hB1
+  · exact Or.inl hgb
+  · exact Or.inr ⟨p, (QuadPoly.RankAtMostTwo.ofGate _ _ _).signed _, Or.inl ⟨hc_cout.1 hG, hc_ncout.1 hG⟩⟩
+  · exact Or.inr ⟨p, (QuadPoly.RankAtMostTwo.ofGate _ _ _).signed _, Or.inr (Or.inl ⟨hc_cout.2.1 hB0, hc_ncout.2.1 hB0⟩)⟩
+  · exact Or.inr ⟨p, (QuadPoly.RankAtMostTwo.ofGate _ _ _).signed _, Or.inr (Or.inr ⟨hc_cout.2.2 hB1, hc_ncout.2.2 hB1⟩)⟩
+
+private theorem g0_branch_twin_solve {n M gL gA : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {sc : SemiCircuit n M gL gA} (hM : SemiCircuit.MinimalSC ps f M gL gA sc)
+    (k0 kH : Fin gA) (hk0H : k0 ≠ kH) (l r : Fin M) (hlr : l ≠ r)
+    (hl0 : (sc.core.gates k0).lhs.val = l.val) (hr0 : (sc.core.gates k0).rhs.val = r.val)
+    (hH_in : ((sc.core.gates kH).lhs.val = l.val ∧ (sc.core.gates kH).rhs.val = r.val) ∨
+             ((sc.core.gates kH).lhs.val = r.val ∧ (sc.core.gates kH).rhs.val = l.val))
+    (hl_m1 : sc.isMle1 l = false) (hr_m1 : sc.isMle1 r = false)
+    (hnosh : ∀ j : Fin gL, ¬ ((sc.es j).has l = true ∧ (sc.es j).has r = true))
+    (hl_df : degL sc.es l + sc.core.fanout ⟨l.val, by omega⟩ ≤ 2)
+    (hl_out : sc.core.isOutWire_bool ⟨l.val, by omega⟩ = false)
+    (hr_df : degL sc.es r + sc.core.fanout ⟨r.val, by omega⟩ ≤ 2)
+    (hr_out : sc.core.isOutWire_bool ⟨r.val, by omega⟩ = false) :
+    GoodBranch ps f sc.pot := by
+  have hgain_ge : ∀ w : Fin M, 10 ≤ lrGain sc w := fun w => by
+    unfold lrGain; split; omega; split; omega; omega
+  have hnl0 := hM.top_isNonlinear k0 (by rw [hl0]; exact l.isLt) (by rw [hr0]; exact r.isLt)
+  rcases Op2.nonlinear_exact_spec _ hnl0 with ⟨cl0, cr0, cout0, _, _, _, hncout0, _, _, _, _⟩
+  let pG0 := QuadPoly.ofOp2Aff (sc.core.gates k0).op (sc.wires l) (sc.wires r)
+  let p0 := if cout0 then pG0.not else pG0
+  have ⟨hps0_a, hps0_b⟩ := g0_quad_poly_spec sc ps k0 l r cl0 cr0 cout0 hl0 hr0 hncout0
+  have hc0_cout := g0_branch_cout hM k0 l r hlr cout0 hl0 hr0 hnosh hl_df hl_out hr_df hr_out hps0_a
+  have hc0_ncout := g0_branch_not_cout_twin hM k0 kH hk0H l r hlr cl0 cr0 cout0 hl0 hr0 hH_in hl_m1 hr_m1 hnosh hps0_b
+  rcases classify_top_gate_consumer hM k0 l r hlr cout0 hl0 hr0 hnosh hl_df hl_out hr_df hr_out with
+    hgb | hG0 | hB0_0 | hB0_1
+  · exact hgb
+  · -- `k0` is Good: classify `kH`! If `kH` is Bad, swap to `kH` as primary!
+    have hsolve_kH : ∀ (lH rH : Fin M), lH ≠ rH →
+        (sc.core.gates kH).lhs.val = lH.val → (sc.core.gates kH).rhs.val = rH.val →
+        (((sc.core.gates k0).lhs.val = lH.val ∧ (sc.core.gates k0).rhs.val = rH.val) ∨
+         ((sc.core.gates k0).lhs.val = rH.val ∧ (sc.core.gates k0).rhs.val = lH.val)) →
+        sc.isMle1 lH = false → sc.isMle1 rH = false →
+        (∀ j : Fin gL, ¬ ((sc.es j).has lH = true ∧ (sc.es j).has rH = true)) →
+        degL sc.es lH + sc.core.fanout ⟨lH.val, by omega⟩ ≤ 2 → sc.core.isOutWire_bool ⟨lH.val, by omega⟩ = false →
+        degL sc.es rH + sc.core.fanout ⟨rH.val, by omega⟩ ≤ 2 → sc.core.isOutWire_bool ⟨rH.val, by omega⟩ = false →
+        GoodBranch ps f sc.pot := by
+      intro lH rH hneH hlH hrH h0_in hlHm1 hrHm1 hnoshH hlHdf hlHo hrHdf hrHo
+      have hnlH := hM.top_isNonlinear kH (by rw [hlH]; exact lH.isLt) (by rw [hrH]; exact rH.isLt)
+      rcases Op2.nonlinear_exact_spec _ hnlH with ⟨clH, crH, coutH, _, _, _, hncoutH, _, _, _, _⟩
+      let pGH := QuadPoly.ofOp2Aff (sc.core.gates kH).op (sc.wires lH) (sc.wires rH)
+      let pH := if coutH then pGH.not else pGH
+      have ⟨hpsH_a, hpsH_b⟩ := g0_quad_poly_spec sc ps kH lH rH clH crH coutH hlH hrH hncoutH
+      have hcH_cout := g0_branch_cout hM kH lH rH hneH coutH hlH hrH hnoshH hlHdf hlHo hrHdf hrHo hpsH_a
+      have hcH_ncout := g0_branch_not_cout_twin hM kH k0 hk0H.symm lH rH hneH clH crH coutH hlH hrH h0_in hlHm1 hrHm1 hnoshH hpsH_b
+      rcases classify_top_gate_consumer hM kH lH rH hneH coutH hlH hrH hnoshH hlHdf hlHo hrHdf hrHo with
+        hgbH | hGH | hBH_0 | hBH_1
+      · exact hgbH
+      · exact goodBranch_60_162 p0 ((QuadPoly.RankAtMostTwo.ofGate _ _ _).signed _)
+          (BranchResult.mono (by have := hgain_ge l; have := hgain_ge r; omega) (hc0_cout.1 hG0))
+          (hc0_ncout.1 hG0 hGH)
+      · exact goodBranch_91_132 pH ((QuadPoly.RankAtMostTwo.ofGate _ _ _).signed _)
+          (BranchResult.mono (by have := hgain_ge lH; have := hgain_ge rH; omega) (hcH_cout.2.1 hBH_0))
+          (hcH_ncout.2.1 hBH_0)
+      · exact goodBranch_50_193 pH ((QuadPoly.RankAtMostTwo.ofGate _ _ _).signed _)
+          (BranchResult.mono (by have := hgain_ge lH; have := hgain_ge rH; omega) (hcH_cout.2.2 hBH_1))
+          (hcH_ncout.2.2 hBH_1)
+    rcases hH_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
+    · exact hsolve_kH l r hlr h1 h2 (Or.inl ⟨hl0, hr0⟩) hl_m1 hr_m1 hnosh hl_df hl_out hr_df hr_out
+    · exact hsolve_kH r l hlr.symm h1 h2 (Or.inr ⟨hl0, hr0⟩) hr_m1 hl_m1
+        (fun j h => hnosh j ⟨h.2, h.1⟩) hr_df hr_out hl_df hl_out
+  · exact goodBranch_91_132 p0 ((QuadPoly.RankAtMostTwo.ofGate _ _ _).signed _)
+      (BranchResult.mono (by have := hgain_ge l; have := hgain_ge r; omega) (hc0_cout.2.1 hB0_0))
+      (hc0_ncout.2.1 hB0_0)
+  · exact goodBranch_50_193 p0 ((QuadPoly.RankAtMostTwo.ofGate _ _ _).signed _)
+      (BranchResult.mono (by have := hgain_ge l; have := hgain_ge r; omega) (hc0_cout.2.2 hB0_1))
+      (hc0_ncout.2.2 hB0_1)
+
+theorem minimalSC_goodBranch {n M gL gA : Nat} {ps : List (QuadPoly n)} {f : (Fin n → Bool) → Bool}
+    {sc : SemiCircuit n M gL gA} (hM : SemiCircuit.MinimalSC ps f M gL gA sc) :
+    GoodBranch ps f sc.pot := by
+  by_cases hgA0 : gA = 0
+  · subst hgA0
+    cases hco : sc.core.out with
+    | const b =>
+      left; refine ⟨b, fun x hx => ?_⟩
+      rw [← hM.valid.2 x hx]; unfold Circuit.eval; rw [hco]
+    | wire ow neg =>
+      have how_lt : ow.val < M := by have := ow.isLt; omega
+      let w : Fin M := ⟨ow.val, how_lt⟩
+      have hout : sc.core.isOutWire_bool ⟨w.val, by omega⟩ = true := by
+        unfold Circuit.isOutWire_bool; rw [hco]; simp [w]
+      exact branch_on_outWire hM w hout
+  · have hgA_pos : 0 < gA := Nat.pos_of_ne_zero hgA0
+    -- Split into Regime A (`∃` top gate with an `M_{≤1}` input) vs Regime B (no top gate has an `M_{≤1}` input)!
+    by_cases hRegA : ∃ k : Fin gA, ∃ (hl : (sc.core.gates k).lhs.val < M) (hr : (sc.core.gates k).rhs.val < M),
+        sc.isMle1 ⟨(sc.core.gates k).lhs.val, hl⟩ = true ∨ sc.isMle1 ⟨(sc.core.gates k).rhs.val, hr⟩ = true
+    · -- **REGIME A:** Top gate `k0(l, r)` with `l ∈ M_{≤1} ∨ r ∈ M_{≤1}`!
+      rcases hRegA with ⟨k0, hl_lt, hr_lt, hlr_m1⟩
+      let l : Fin M := ⟨(sc.core.gates k0).lhs.val, hl_lt⟩
+      let r : Fin M := ⟨(sc.core.gates k0).rhs.val, hr_lt⟩
+      have hl0 : (sc.core.gates k0).lhs.val = l.val := rfl
+      have hr0 : (sc.core.gates k0).rhs.val = r.val := rfl
+      have hlr : l ≠ r := fun h => by
+        have hv : l.val = r.val := congrArg Fin.val h
+        exact hM.all_lhs_ne_rhs k0 (Fin.ext hv)
+      have hnosh : ∀ j : Fin gL, ¬ ((sc.es j).has l = true ∧ (sc.es j).has r = true) := by
+        intro j ⟨h1, h2⟩
+        rcases hlr_m1 with hm1 | hm1
+        · have hd0 := (isMle1_spec_minimal hM l hm1).1
+          rw [(degL_eq_zero_iff sc.es l).mp hd0 j] at h1; cases h1
+        · have hd0 := (isMle1_spec_minimal hM r hm1).1
+          rw [(degL_eq_zero_iff sc.es r).mp hd0 j] at h2; cases h2
+      by_cases hl_out : sc.core.isOutWire_bool ⟨l.val, by omega⟩ = true
+      · exact branch_on_outWire hM l hl_out
+      · by_cases hr_out : sc.core.isOutWire_bool ⟨r.val, by omega⟩ = true
+        · exact branch_on_outWire hM r hr_out
+        · have hl_out_f : sc.core.isOutWire_bool ⟨l.val, by omega⟩ = false := Bool.eq_false_iff.mpr hl_out
+          have hr_out_f : sc.core.isOutWire_bool ⟨r.val, by omega⟩ = false := Bool.eq_false_iff.mpr hr_out
+          by_cases hboth_m1 : sc.isMle1 l = true ∧ sc.isMle1 r = true
+          · -- **Case 1:** Both `l, r ∈ M_{≤1}`!
+            have ⟨hdl, hfol, _⟩ := isMle1_spec_minimal hM l hboth_m1.1
+            have ⟨hdr, hfor, _⟩ := isMle1_spec_minimal hM r hboth_m1.2
+            have hno_other : ∀ j : Fin gA, j ≠ k0 →
+                sc.core.gateReads ⟨l.val, by omega⟩ j = false ∧ sc.core.gateReads ⟨r.val, by omega⟩ j = false := by
+              intro j hne
+              have hl_ec : 1 ≤ sc.core.essContrib ⟨l.val, by omega⟩ k0 := by
+                have ⟨h1, h2⟩ := (Op2.nonDegenerate_iff_depBoth _).mp (hM.all_nonDeg k0)
+                unfold Circuit.essContrib; simp [h1, h2, hl0]
+              have hr_ec : 1 ≤ sc.core.essContrib ⟨r.val, by omega⟩ k0 := by
+                have ⟨h1, h2⟩ := (Op2.nonDegenerate_iff_depBoth _).mp (hM.all_nonDeg k0)
+                unfold Circuit.essContrib; simp [h1, h2, hr0]
+              have hz_l := SemiCircuit.essContrib_zero_of_ne_of_le sc.core ⟨l.val, by omega⟩ k0
+                (by rw [hM.essFanout_eq_fanout]; omega) j hne
+              have hz_r := SemiCircuit.essContrib_zero_of_ne_of_le sc.core ⟨r.val, by omega⟩ k0
+                (by rw [hM.essFanout_eq_fanout]; omega) j hne
+              rw [sc.core.essContrib_eq_reads _ j (hM.all_nonDeg j) (hM.all_lhs_ne_rhs j)] at hz_l hz_r
+              constructor <;> (cases h : sc.core.gateReads _ j; rfl; simp [h] at hz_l hz_r)
+            have hno_lr_m1 : ∀ j : Fin gA, j ≠ k0 →
+                (sc.core.gateReads ⟨l.val, by omega⟩ j = true ∨ sc.core.gateReads ⟨r.val, by omega⟩ j = true) →
+                ∀ u : Fin M, sc.isMle1 u = true →
+                  (sc.core.gates j).lhs.val ≠ u.val ∧ (sc.core.gates j).rhs.val ≠ u.val := by
+              intro j hne hrj
+              have ⟨h1, h2⟩ := hno_other j hne
+              rcases hrj with h | h <;> simp [h1, h2] at h
+            rcases g0_branch_dispatch_noTwin hM k0 l r hlr hl0 hr0 hnosh hno_lr_m1
+              (by omega) hl_out_f (by omega) hr_out_f with hgb | ⟨p, hrank, hbr⟩
+            · exact hgb
+            · have hgl : lrGain sc l = 31 := by unfold lrGain; simp [hboth_m1.1]
+              have hgr : lrGain sc r = 31 := by unfold lrGain; simp [hboth_m1.2]
+              rcases hbr with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
+              · exact goodBranch_102_102 p hrank (BranchResult.mono (by omega) h0)
+                  (BranchResult.mono (by simp [hboth_m1.1, hboth_m1.2]; omega) h1)
+              · exact goodBranch_132_91 p hrank (BranchResult.mono (by omega) h0)
+                  (BranchResult.mono (by simp [hboth_m1.1, hboth_m1.2]; omega) h1)
+              · exact goodBranch_91_132 p hrank (BranchResult.mono (by omega) h0)
+                  (BranchResult.mono (by simp [hboth_m1.1, hboth_m1.2]; omega) h1)
+          · -- **Case 2:** Exactly one of `{l, r}` is `M_{≤1}`, the other `b` has `isMle1 b = false`!
+            have hCase2 : ∀ (a b : Fin M), sc.isMle1 a = true → sc.isMle1 b = false →
+                ((l = a ∧ r = b) ∨ (l = b ∧ r = a)) →
+                sc.core.isOutWire_bool ⟨b.val, by omega⟩ = false → GoodBranch ps f sc.pot := by
+              intro a b ha_m1 hb_m1 hpair hb_out_f
+              have ⟨hda, hfoa, _⟩ := isMle1_spec_minimal hM a ha_m1
+              have hkb_r : sc.core.gateReads ⟨b.val, by omega⟩ k0 = true := by
+                unfold Circuit.gateReads; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hl0, hr0]
+              have hka_r : sc.core.gateReads ⟨a.val, by omega⟩ k0 = true := by
+                unfold Circuit.gateReads; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hl0, hr0]
+              have hkb_m1 : GateOtherIsM1 sc b k0 = true := by
+                unfold GateOtherIsM1
+                rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
+                · rw [h1] at hl0; rw [h2] at hr0
+                  have hne_ab : a.val ≠ b.val := fun h => hlr (by rw [h1, h2]; exact Fin.ext h)
+                  simp only [hl0, hr0, beq_false_of_ne hne_ab, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, a.isLt, ↓reduceDIte]
+                  exact ha_m1
+                · rw [h1] at hl0; rw [h2] at hr0
+                  simp only [hl0, hr0, beq_self_eq_true, ↓reduceIte, a.isLt, ↓reduceDIte]
+                  exact ha_m1
+              let reads_b := (List.finRange gA).filter (sc.core.gateReads ⟨b.val, by omega⟩)
+              let M1_b := reads_b.filter (GateOtherIsM1 sc b)
+              have hk0_in_M1b : k0 ∈ M1_b :=
+                List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange k0, hkb_r⟩, hkb_m1⟩
+              have hmb_pos : 1 ≤ M1_b.length := by
+                cases h : M1_b with | nil => rw [h] at hk0_in_M1b; cases hk0_in_M1b | cons _ _ => simp
+              by_cases hlin : 2 ≤ M1_b.length ∨ 3 ≤ degL sc.es b + sc.core.fanout ⟨b.val, by omega⟩
+              · exact lin_branch_m1_goodBranch hM b hb_m1 (by
+                  rcases hlin with h | h; exact Or.inl h; exact Or.inr ⟨hmb_pos, h⟩)
+              · have hmb1 : M1_b.length = 1 := by omega
+                have hdfb_ge2 := degL_add_fanout_ge2_of_not_m1 hM b hb_m1 hb_out_f
+                have hdfb2 : degL sc.es b + sc.core.fanout ⟨b.val, by omega⟩ = 2 := by omega
+                have hfb_pos : 1 ≤ sc.core.fanout ⟨b.val, by omega⟩ := by
+                  rw [sc.core.fanout_eq_filter_reads hM.all_nonDeg hM.all_lhs_ne_rhs ⟨b.val, by omega⟩]
+                  change 1 ≤ reads_b.length
+                  have hmem : k0 ∈ reads_b := List.mem_filter.mpr ⟨List.mem_finRange k0, hkb_r⟩
+                  cases h : reads_b with | nil => rw [h] at hmem; cases hmem | cons _ _ => simp
+                have hno_a_other : ∀ j : Fin gA, j ≠ k0 → sc.core.gateReads ⟨a.val, by omega⟩ j = false := by
+                  intro j hne
+                  have ha_ec : 1 ≤ sc.core.essContrib ⟨a.val, by omega⟩ k0 := by
+                    rw [sc.core.essContrib_eq_reads _ k0 (hM.all_nonDeg k0) (hM.all_lhs_ne_rhs k0), hka_r]; simp
+                  have hz := SemiCircuit.essContrib_zero_of_ne_of_le sc.core ⟨a.val, by omega⟩ k0
+                    (by rw [hM.essFanout_eq_fanout]; omega) j hne
+                  rw [sc.core.essContrib_eq_reads _ j (hM.all_nonDeg j) (hM.all_lhs_ne_rhs j)] at hz
+                  cases h : sc.core.gateReads ⟨a.val, by omega⟩ j; rfl; simp [h] at hz
+                have hno_lr_m1 : ∀ j : Fin gA, j ≠ k0 →
+                    (sc.core.gateReads ⟨l.val, by omega⟩ j = true ∨ sc.core.gateReads ⟨r.val, by omega⟩ j = true) →
+                    ∀ u : Fin M, sc.isMle1 u = true →
+                      (sc.core.gates j).lhs.val ≠ u.val ∧ (sc.core.gates j).rhs.val ≠ u.val := by
+                  intro j hne hrj u hum1
+                  have hrj_b : sc.core.gateReads ⟨b.val, by omega⟩ j = true := by
+                    have hna := hno_a_other j hne
+                    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2] at hrj
+                    · rcases hrj with h | h; rw [hna] at h; cases h; exact h
+                    · rcases hrj with h | h; exact h; rw [hna] at h; cases h
+                  have hnot_m1 : GateOtherIsM1 sc b j = false := by
+                    cases hm : GateOtherIsM1 sc b j
+                    · rfl
+                    · exfalso
+                      have hj_in : j ∈ M1_b := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange j, hrj_b⟩, hm⟩
+                      have hcov := nodup_length_le_of_cover' (fun x => x) [k0, j] M1_b
+                        (List.nodup_cons.mpr ⟨by simp [hne.symm], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
+                        (fun z hz => by
+                          simp at hz; rcases hz with h | h
+                          · exact ⟨k0, hk0_in_M1b, h.symm⟩
+                          · exact ⟨j, hj_in, h.symm⟩)
+                      simp at hcov; omega
+                  have hbu : b.val ≠ u.val := fun h => by
+                    have : b = u := Fin.ext h; rw [this, hum1] at hb_m1; cases hb_m1
+                  unfold Circuit.gateReads at hrj_b; simp only [Bool.or_eq_true, beq_iff_eq] at hrj_b
+                  unfold GateOtherIsM1 at hnot_m1
+                  rcases hrj_b with hjl | hjr
+                  · simp only [hjl, beq_self_eq_true, ↓reduceIte] at hnot_m1
+                    refine ⟨by omega, fun hru => ?_⟩
+                    have hlt : (sc.core.gates j).rhs.val < M := hru ▸ u.isLt
+                    simp only [hlt, ↓reduceDIte] at hnot_m1
+                    have hfe : (⟨(sc.core.gates j).rhs.val, hlt⟩ : Fin M) = u := Fin.ext hru
+                    rw [hfe, hum1] at hnot_m1; cases hnot_m1
+                  · have hne_lb : (sc.core.gates j).lhs.val ≠ b.val := fun h => hM.all_lhs_ne_rhs j (Fin.ext (h.trans hjr.symm))
+                    simp only [beq_false_of_ne hne_lb, Bool.false_eq_true, ↓reduceIte, hjr, beq_self_eq_true] at hnot_m1
+                    refine ⟨fun hlu => ?_, by omega⟩
+                    have hlt : (sc.core.gates j).lhs.val < M := hlu ▸ u.isLt
+                    simp only [hlt, ↓reduceDIte] at hnot_m1
+                    have hfe : (⟨(sc.core.gates j).lhs.val, hlt⟩ : Fin M) = u := Fin.ext hlu
+                    rw [hfe, hum1] at hnot_m1; cases hnot_m1
+                have hdl_df : degL sc.es l + sc.core.fanout ⟨l.val, by omega⟩ ≤ 2 := by
+                  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1] <;> omega
+                have hdr_df : degL sc.es r + sc.core.fanout ⟨r.val, by omega⟩ ≤ 2 := by
+                  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h2] <;> omega
+                rcases g0_branch_dispatch_noTwin hM k0 l r hlr hl0 hr0 hnosh hno_lr_m1
+                  hdl_df hl_out_f hdr_df hr_out_f with hgb | ⟨p, hrank, hbr⟩
+                · exact hgb
+                · have hm1_sum : (if sc.isMle1 l then 31 else 41) + (if sc.isMle1 r then 31 else 41) = 72 := by
+                    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [ha_m1, hb_m1]
+                  have hga_eq : lrGain sc a = 31 := by unfold lrGain; simp [ha_m1]
+                  have hlr_gain_sum : lrGain sc l + lrGain sc r = lrGain sc a + lrGain sc b := by
+                    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
+                  by_cases hdb0 : degL sc.es b = 0
+                  · have hfob2 : sc.core.fanout ⟨b.val, by omega⟩ = 2 := by omega
+                    have hgb_eq : lrGain sc b = 10 := by unfold lrGain; simp [hb_m1, hdb0]
+                    have hrlr_ge1 : 1 ≤ ((List.finRange gA).filter (fun j =>
+                        (j != k0) && (sc.core.gateReads ⟨l.val, by omega⟩ j || sc.core.gateReads ⟨r.val, by omega⟩ j))).length := by
+                      have hfo_len : reads_b.length = 2 := by
+                        rw [← sc.core.fanout_eq_filter_reads hM.all_nonDeg hM.all_lhs_ne_rhs ⟨b.val, by omega⟩]; exact hfob2
+                      have hex : ∃ j ∈ reads_b, j ≠ k0 := by
+                        refine Classical.byContradiction (fun hno => ?_)
+                        have hcov := nodup_length_le_of_cover' (fun x => x) reads_b [k0]
+                          (nodup_filter_wq _ _ (List.nodup_finRange gA))
+                          (fun x hx => ⟨k0, List.mem_cons_self, by
+                            by_cases hx0 : x = k0; exact hx0.symm; exact absurd ⟨x, hx, hx0⟩ hno⟩)
+                        simp at hcov; omega
+                      rcases hex with ⟨j, hj, hjne⟩
+                      have hj_in : j ∈ (List.finRange gA).filter (fun j =>
+                          (j != k0) && (sc.core.gateReads ⟨l.val, by omega⟩ j || sc.core.gateReads ⟨r.val, by omega⟩ j)) := by
+                        refine List.mem_filter.mpr ⟨List.mem_finRange j, ?_⟩
+                        have hjb := (List.mem_filter.mp hj).2
+                        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
+                        refine ⟨hjne, ?_⟩
+                        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2]
+                        · exact Or.inr hjb
+                        · exact Or.inl hjb
+                      cases h : (List.finRange gA).filter (fun j =>
+                          (j != k0) && (sc.core.gateReads ⟨l.val, by omega⟩ j || sc.core.gateReads ⟨r.val, by omega⟩ j)) with
+                      | nil => rw [h] at hj_in; cases hj_in
+                      | cons _ _ => simp
+                    rcases hbr with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
+                    · exact goodBranch_81_132 p hrank (BranchResult.mono (by omega) h0) (BranchResult.mono (by omega) h1)
+                    · exact goodBranch_102_102 p hrank (BranchResult.mono (by omega) h0) (BranchResult.mono (by omega) h1)
+                    · exact goodBranch_60_162 p hrank (BranchResult.mono (by omega) h0) (BranchResult.mono (by omega) h1)
+                  · have hdb1 : degL sc.es b = 1 := by omega
+                    have hfob1 : sc.core.fanout ⟨b.val, by omega⟩ = 1 := by omega
+                    have hgb_eq : lrGain sc b = 20 := by unfold lrGain; simp [hb_m1, hdb1, hfob1]
+                    have hdeg_sum : degL sc.es l + degL sc.es r = 1 := by
+                      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
+                    rcases hbr with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
+                    · exact goodBranch_91_132 p hrank (BranchResult.mono (by omega) h0) (BranchResult.mono (by omega) h1)
+                    · exact goodBranch_102_102 p hrank (BranchResult.mono (by omega) h0) (BranchResult.mono (by omega) h1)
+                    · exact goodBranch_81_132 p hrank (BranchResult.mono (by omega) h0) (BranchResult.mono (by omega) h1)
+            cases hlm : sc.isMle1 l
+            · rcases hlr_m1 with h | h
+              · rw [hlm] at h; cases h
+              · exact hCase2 r l h hlm (Or.inr ⟨rfl, rfl⟩) hl_out_f
+            · have hrm : sc.isMle1 r = false := by
+                cases h : sc.isMle1 r; rfl; exact absurd ⟨hlm, h⟩ hboth_m1
+              exact hCase2 l r hlm hrm (Or.inl ⟨rfl, rfl⟩) hr_out_f
+    · -- **REGIME B:** NO top gate has an `M_{≤1}` input!
+      have hRegB : ∀ k : Fin gA, (hl : (sc.core.gates k).lhs.val < M) → (hr : (sc.core.gates k).rhs.val < M) →
+          sc.isMle1 ⟨(sc.core.gates k).lhs.val, hl⟩ = false ∧ sc.isMle1 ⟨(sc.core.gates k).rhs.val, hr⟩ = false := by
+        intro k hl hr
+        constructor
+        · cases h : sc.isMle1 ⟨(sc.core.gates k).lhs.val, hl⟩; rfl; exact absurd ⟨k, hl, hr, Or.inl h⟩ hRegA
+        · cases h : sc.isMle1 ⟨(sc.core.gates k).rhs.val, hr⟩; rfl; exact absurd ⟨k, hl, hr, Or.inr h⟩ hRegA
+      let k0 : Fin gA := ⟨0, hgA_pos⟩
+      have hl_lt : (sc.core.gates k0).lhs.val < M := by have := (sc.core.gates k0).lhs.isLt; dsimp [k0] at this; omega
+      have hr_lt : (sc.core.gates k0).rhs.val < M := by have := (sc.core.gates k0).rhs.isLt; dsimp [k0] at this; omega
+      let l : Fin M := ⟨(sc.core.gates k0).lhs.val, hl_lt⟩
+      let r : Fin M := ⟨(sc.core.gates k0).rhs.val, hr_lt⟩
+      have hl0 : (sc.core.gates k0).lhs.val = l.val := rfl
+      have hr0 : (sc.core.gates k0).rhs.val = r.val := rfl
+      have hlr : l ≠ r := fun h => by
+        have hv : l.val = r.val := congrArg Fin.val h
+        exact hM.all_lhs_ne_rhs k0 (Fin.ext hv)
+      have ⟨hl_m1, hr_m1⟩ := hRegB k0 hl_lt hr_lt
+      by_cases hsh : ∃ j0 : Fin gL, (sc.es j0).has l = true ∧ (sc.es j0).has r = true
+      · rcases hsh with ⟨j0, hjl, hjr⟩
+        exact sharedHe_z_branch hM hRegB k0 l r hlr hl0 hr0 j0 hjl hjr
+      · have hnosh : ∀ j : Fin gL, ¬ ((sc.es j).has l = true ∧ (sc.es j).has r = true) :=
+          fun j h => hsh ⟨j, h⟩
+        by_cases hl_out : sc.core.isOutWire_bool ⟨l.val, by omega⟩ = true
+        · exact branch_on_outWire hM l hl_out
+        · by_cases hr_out : sc.core.isOutWire_bool ⟨r.val, by omega⟩ = true
+          · exact branch_on_outWire hM r hr_out
+          · have hl_out_f : sc.core.isOutWire_bool ⟨l.val, by omega⟩ = false := Bool.eq_false_iff.mpr hl_out
+            have hr_out_f : sc.core.isOutWire_bool ⟨r.val, by omega⟩ = false := Bool.eq_false_iff.mpr hr_out
+            by_cases hl3 : 3 ≤ degL sc.es l + sc.core.fanout ⟨l.val, by omega⟩
+            · -- **Case 3 (on `l`):**
+              have hkl_r : sc.core.gateReads ⟨l.val, by omega⟩ k0 = true := by unfold Circuit.gateReads; simp [hl0]
+              exact lin_branch_regB_goodBranch hM hRegB l hl_m1 k0 hl_lt hr_lt hkl_r hl3
+            · by_cases hr3 : 3 ≤ degL sc.es r + sc.core.fanout ⟨r.val, by omega⟩
+              · -- **Case 3 (on `r`):**
+                have hkr_r : sc.core.gateReads ⟨r.val, by omega⟩ k0 = true := by unfold Circuit.gateReads; simp [hr0]
+                exact lin_branch_regB_goodBranch hM hRegB r hr_m1 k0 hl_lt hr_lt hkr_r hr3
+              · -- **Case 4:** `degL + fanout = 2` on BOTH `l` and `r`!
+                have hl_df2 : degL sc.es l + sc.core.fanout ⟨l.val, by omega⟩ = 2 := by
+                  have := degL_add_fanout_ge2_of_not_m1 hM l hl_m1 hl_out_f; omega
+                have hr_df2 : degL sc.es r + sc.core.fanout ⟨r.val, by omega⟩ = 2 := by
+                  have := degL_add_fanout_ge2_of_not_m1 hM r hr_m1 hr_out_f; omega
+                by_cases htwin : ∃ kH : Fin gA, kH ≠ k0 ∧
+                    sc.core.gateReads ⟨l.val, by omega⟩ kH = true ∧ sc.core.gateReads ⟨r.val, by omega⟩ kH = true
+                · -- **Case 4-Twin:**
+                  rcases htwin with ⟨kH, hkH_ne0, hkHl, hkHr⟩
+                  have hH_in : ((sc.core.gates kH).lhs.val = l.val ∧ (sc.core.gates kH).rhs.val = r.val) ∨
+                      ((sc.core.gates kH).lhs.val = r.val ∧ (sc.core.gates kH).rhs.val = l.val) := by
+                    unfold Circuit.gateReads at hkHl hkHr; simp only [Bool.or_eq_true, beq_iff_eq] at hkHl hkHr
+                    have hne_lr : l.val ≠ r.val := fun h => hlr (Fin.ext h)
+                    rcases hkHl with h1 | h1 <;> rcases hkHr with h2 | h2
+                    · omega
+                    · exact Or.inl ⟨h1, h2⟩
+                    · exact Or.inr ⟨h2, h1⟩
+                    · omega
+                  exact g0_branch_twin_solve hM k0 kH hkH_ne0.symm l r hlr hl0 hr0 hH_in hl_m1 hr_m1 hnosh
+                    (by omega) hl_out_f (by omega) hr_out_f
+                · -- **Case 4-NoTwin:** `base_nc = 122`, `lrGain l + lrGain r ≥ 20`!
+                  have hno_lr_m1 : ∀ j : Fin gA, j ≠ k0 →
+                      (sc.core.gateReads ⟨l.val, by omega⟩ j = true ∨ sc.core.gateReads ⟨r.val, by omega⟩ j = true) →
+                      ∀ u : Fin M, sc.isMle1 u = true →
+                        (sc.core.gates j).lhs.val ≠ u.val ∧ (sc.core.gates j).rhs.val ≠ u.val := by
+                    intro j _ hrj u hum1
+                    have hlt_u := u.isLt
+                    unfold Circuit.gateReads at hrj; simp only [Bool.or_eq_true, beq_iff_eq] at hrj
+                    constructor <;> intro heq
+                    · rcases hrj with (h1 | h1) | (h1 | h1)
+                      · have : u = l := Fin.ext (heq.symm.trans h1); rw [this, hl_m1] at hum1; cases hum1
+                      · have hfalse := (hRegB j (heq ▸ hlt_u) (h1 ▸ l.isLt)).1
+                        have : (⟨(sc.core.gates j).lhs.val, heq ▸ hlt_u⟩ : Fin M) = u := Fin.ext heq
+                        rw [this, hum1] at hfalse; cases hfalse
+                      · have : u = r := Fin.ext (heq.symm.trans h1); rw [this, hr_m1] at hum1; cases hum1
+                      · have hfalse := (hRegB j (heq ▸ hlt_u) (h1 ▸ r.isLt)).1
+                        have : (⟨(sc.core.gates j).lhs.val, heq ▸ hlt_u⟩ : Fin M) = u := Fin.ext heq
+                        rw [this, hum1] at hfalse; cases hfalse
+                    · rcases hrj with (h1 | h1) | (h1 | h1)
+                      · have hfalse := (hRegB j (h1 ▸ l.isLt) (heq ▸ hlt_u)).2
+                        have : (⟨(sc.core.gates j).rhs.val, heq ▸ hlt_u⟩ : Fin M) = u := Fin.ext heq
+                        rw [this, hum1] at hfalse; cases hfalse
+                      · have : u = l := Fin.ext (heq.symm.trans h1); rw [this, hl_m1] at hum1; cases hum1
+                      · have hfalse := (hRegB j (h1 ▸ r.isLt) (heq ▸ hlt_u)).2
+                        have : (⟨(sc.core.gates j).rhs.val, heq ▸ hlt_u⟩ : Fin M) = u := Fin.ext heq
+                        rw [this, hum1] at hfalse; cases hfalse
+                      · have : u = r := Fin.ext (heq.symm.trans h1); rw [this, hr_m1] at hum1; cases hum1
+                  have hrlr_len : ((List.finRange gA).filter (fun j =>
+                      (j != k0) && (sc.core.gateReads ⟨l.val, by omega⟩ j || sc.core.gateReads ⟨r.val, by omega⟩ j))).length + 2 =
+                      sc.core.fanout ⟨l.val, by omega⟩ + sc.core.fanout ⟨r.val, by omega⟩ := by
+                    rw [sc.core.fanout_eq_filter_reads hM.all_nonDeg hM.all_lhs_ne_rhs ⟨l.val, by omega⟩,
+                        sc.core.fanout_eq_filter_reads hM.all_nonDeg hM.all_lhs_ne_rhs ⟨r.val, by omega⟩]
+                    have hkl0 : sc.core.gateReads ⟨l.val, by omega⟩ k0 = true := by unfold Circuit.gateReads; simp [hl0]
+                    have hkr0 : sc.core.gateReads ⟨r.val, by omega⟩ k0 = true := by unfold Circuit.gateReads; simp [hr0]
+                    have hgen : ∀ l0 : List (Fin gA), l0.Nodup →
+                        (l0.filter (fun j => (j != k0) && (sc.core.gateReads ⟨l.val, by omega⟩ j || sc.core.gateReads ⟨r.val, by omega⟩ j))).length +
+                        (if k0 ∈ l0 then 2 else 0) =
+                        (l0.filter (sc.core.gateReads ⟨l.val, by omega⟩)).length +
+                        (l0.filter (sc.core.gateReads ⟨r.val, by omega⟩)).length := by
+                      intro l0; induction l0 with
+                      | nil => intro _; simp
+                      | cons a tl ih =>
+                        intro hn; rw [List.nodup_cons] at hn; have hrec := ih hn.2
+                        simp only [List.filter_cons, List.mem_cons]
+                        by_cases ha : a = k0
+                        · rw [ha] at hn ⊢
+                          have hnot : (if k0 ∈ tl then 2 else 0) = 0 := by split; exact absurd ‹_› hn.1; rfl
+                          rw [hnot] at hrec; simp [hkl0, hkr0]; omega
+                        · have hne_b : (a != k0) = true := bne_iff_ne.mpr ha
+                          simp only [hne_b, Bool.true_and, Ne.symm ha, false_or]
+                          cases h1 : sc.core.gateReads ⟨l.val, by omega⟩ a <;>
+                            cases h2 : sc.core.gateReads ⟨r.val, by omega⟩ a
+                          · simp; omega
+                          · simp; omega
+                          · simp; omega
+                          · exact absurd ⟨a, ha, h1, h2⟩ htwin
+                    have h := hgen (List.finRange gA) (List.nodup_finRange gA)
+                    simp only [List.mem_finRange, ↓reduceIte] at h; exact h
+                  rcases g0_branch_dispatch_noTwin hM k0 l r hlr hl0 hr0 hnosh hno_lr_m1
+                    (by omega) hl_out_f (by omega) hr_out_f with hgb | ⟨p, hrank, hbr⟩
+                  · exact hgb
+                  · have hgl : 10 ≤ lrGain sc l := by unfold lrGain; split; omega; split; omega; omega
+                    have hgr : 10 ≤ lrGain sc r := by unfold lrGain; split; omega; split; omega; omega
+                    have hlm_f : sc.isMle1 l = false := hl_m1
+                    have hrm_f : sc.isMle1 r = false := hr_m1
+                    have hbase : 20 * (degL sc.es l + degL sc.es r) +
+                        (if sc.isMle1 l then 31 else 41) + (if sc.isMle1 r then 31 else 41) +
+                        20 * ((List.finRange gA).filter (fun j =>
+                          (j != k0) && (sc.core.gateReads ⟨l.val, by omega⟩ j || sc.core.gateReads ⟨r.val, by omega⟩ j))).length = 122 := by
+                      simp only [hlm_f, hrm_f, Bool.false_eq_true, ↓reduceIte]; omega
+                    rcases hbr with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
+                    · exact goodBranch_60_162 p hrank (BranchResult.mono (by omega) h0)
+                        (BranchResult.mono (by omega) h1)
+                    · exact goodBranch_91_132 p hrank (BranchResult.mono (by omega) h0)
+                        (BranchResult.mono (by omega) h1)
+                    · exact goodBranch_50_193 p hrank (BranchResult.mono (by omega) h0)
+                        (BranchResult.mono (by omega) h1)
+
+theorem weighted_quad_elim_bound {n K s : Nat} {f : (Fin n → Bool) → Bool}
+    (hD : QuadDisperser K s f) (hs : 1 ≤ s) :
+    ∀ (Φ : Nat) (ps : List (QuadPoly n)) (M gL gA : Nat) (sc : SemiCircuit n M gL gA),
+      Admissible ps → sc.ValidOn ps f →
+      sc.pot ≤ Φ →
+      50 * ps.length + Φ + 50 ≤ 50 * K →
+      (varCard ps) ^ 102 ≤ (4 * s) ^ 102 * 2 ^ Φ := by
+  have hmain : ∀ (B Φ : Nat), Φ ≤ B →
+      ∀ (ps : List (QuadPoly n)) (M gL gA : Nat) (sc : SemiCircuit n M gL gA),
+        Admissible ps → sc.ValidOn ps f →
+        sc.pot ≤ Φ →
+        50 * ps.length + Φ + 50 ≤ 50 * K →
+        (varCard ps) ^ 102 ≤ (4 * s) ^ 102 * 2 ^ Φ := by
+    intro B; induction B with
+    | zero =>
+      intro Φ hle ps M gL gA sc hranks hval hpot hK
+      have h0 : Φ = 0 := by omega
+      subst h0
+      rcases SemiCircuit.exists_minimalSC sc hval with ⟨Mm, gLm, gAm, scm, hM, hpot_m⟩
+      rcases minimalSC_goodBranch hM with ⟨b, hb⟩ | ⟨p, d0, d1, hrank, h50, h51, _, hbr0, hbr1⟩
+      · have hcard := quadDisperser_varCard_lt_of_const hD ps hranks (by omega) b hb
+        have h1 : varCard ps ≤ 4 * s := by omega
+        calc (varCard ps) ^ 102 ≤ (4 * s) ^ 102 := Nat.pow_le_pow_left h1 102
+          _ = (4 * s) ^ 102 * 2 ^ 0 := by simp
+      · rw [varCard_split ps p]
+        have ha : varCard (p :: ps) ≤ s := by
+          rcases hbr0 with ⟨b, hb⟩ | ⟨_, _, _, sc', _, hp'⟩
+          · exact quadDisperser_varCard_lt_of_const hD (p :: ps) (Admissible.cons hrank hranks) (by simp; omega) b hb
+          · omega
+        have hb : varCard (p.not :: ps) ≤ s := by
+          rcases hbr1 with ⟨b, hb⟩ | ⟨_, _, _, sc', _, hp'⟩
+          · exact quadDisperser_varCard_lt_of_const hD (p.not :: ps) (Admissible.cons hrank.flip hranks) (by simp; omega) b hb
+          · omega
+        have h1 : varCard (p :: ps) + varCard (p.not :: ps) ≤ 4 * s := by omega
+        calc (varCard (p :: ps) + varCard (p.not :: ps)) ^ 102 ≤ (4 * s) ^ 102 := Nat.pow_le_pow_left h1 102
+          _ = (4 * s) ^ 102 * 2 ^ 0 := by simp
+    | succ B ih =>
+      intro Φ hle ps M gL gA sc hranks hval hpot hK
+      rcases SemiCircuit.exists_minimalSC sc hval with ⟨Mm, gLm, gAm, scm, hM, hpot_m⟩
+      rcases minimalSC_goodBranch hM with ⟨b, hb⟩ | ⟨p, d0, d1, hrank, h50, h51, ⟨p0, q0, Q0, hp0, hq0, hsum, hc0, hc1⟩, hbr0, hbr1⟩
+      · have hcard := quadDisperser_varCard_lt_of_const hD ps hranks (by omega) b hb
+        have h1 : varCard ps ≤ 4 * s := by omega
+        have hpow : 1 ≤ 2 ^ Φ := Nat.one_le_pow Φ 2 (by omega)
+        calc (varCard ps) ^ 102 ≤ (4 * s) ^ 102 := Nat.pow_le_pow_left h1 102
+          _ = (4 * s) ^ 102 * 1 := (Nat.mul_one _).symm
+          _ ≤ (4 * s) ^ 102 * 2 ^ Φ := Nat.mul_le_mul_left _ hpow
+      · rw [varCard_split ps p]
+        rcases hbr0 with ⟨b0, hb0⟩ | ⟨M0, gL0, gA0, sc0, hv0, hp0'⟩ <;>
+          rcases hbr1 with ⟨b1, hb1⟩ | ⟨M1, gL1, gA1, sc1, hv1, hp1'⟩
+        · have ha := quadDisperser_varCard_lt_of_const hD (p :: ps) (Admissible.cons hrank hranks) (by simp; omega) b0 hb0
+          have hb := quadDisperser_varCard_lt_of_const hD (p.not :: ps) (Admissible.cons hrank.flip hranks) (by simp; omega) b1 hb1
+          have h1 : varCard (p :: ps) + varCard (p.not :: ps) ≤ 4 * s := by omega
+          have hpow : 1 ≤ 2 ^ Φ := Nat.one_le_pow Φ 2 (by omega)
+          calc (varCard (p :: ps) + varCard (p.not :: ps)) ^ 102 ≤ (4 * s) ^ 102 := Nat.pow_le_pow_left h1 102
+            _ = (4 * s) ^ 102 * 1 := (Nat.mul_one _).symm
+            _ ≤ (4 * s) ^ 102 * 2 ^ Φ := Nat.mul_le_mul_left _ hpow
+        · have ha := quadDisperser_varCard_lt_of_const hD (p :: ps) (Admissible.cons hrank hranks) (by simp; omega) b0 hb0
+          have hd1 : d1 ≤ Φ := by omega
+          have hb := ih (Φ - d1) (by omega) (p.not :: ps) M1 gL1 gA1 sc1 (Admissible.cons hrank.flip hranks) hv1 (by omega) (by simp; omega)
+          exact nat_kraft_const_branch ha (by omega) hd1 hb
+        · have hb := quadDisperser_varCard_lt_of_const hD (p.not :: ps) (Admissible.cons hrank.flip hranks) (by simp; omega) b1 hb1
+          have hd0 : d0 ≤ Φ := by omega
+          have ha := ih (Φ - d0) (by omega) (p :: ps) M0 gL0 gA0 sc0 (Admissible.cons hrank hranks) hv0 (by omega) (by simp; omega)
+          rw [Nat.add_comm]
+          exact nat_kraft_const_branch hb (by omega) hd0 ha
+        · have hd0 : d0 ≤ Φ := by omega
+          have hd1 : d1 ≤ Φ := by omega
+          have ha := ih (Φ - d0) (by omega) (p :: ps) M0 gL0 gA0 sc0 (Admissible.cons hrank hranks) hv0 (by omega) (by simp; omega)
+          have hb := ih (Φ - d1) (by omega) (p.not :: ps) M1 gL1 gA1 sc1 (Admissible.cons hrank.flip hranks) hv1 (by omega) (by simp; omega)
+          exact nat_kraft_step hp0 hq0 hsum hd0 hd1 hc0 hc1 ha hb
+  exact fun Φ => hmain Φ Φ (Nat.le_refl Φ)
+
+theorem theorem_quad_disperser_305n {n K s g : Nat} {f : (Fin n → Bool) → Bool}
+    (hD : QuadDisperser K s f) (hK : 102 * n + 50 ≤ 50 * K) (hs : 1 ≤ s)
+    (c : Circuit n g) (hcomp : c.Computes f) :
+    2 ^ (61 * n) ≤ (4 * s) ^ 102 * 2 ^ (20 * g) := by
+  by_cases hg : 61 * n ≤ 20 * g
+  · have hpow : 2 ^ (61 * n) ≤ 2 ^ (20 * g) := Nat.pow_le_pow_right (by omega) hg
+    have h4s : 1 ≤ (4 * s) ^ 102 := Nat.one_le_pow 102 (4 * s) (by omega)
+    calc 2 ^ (61 * n) ≤ 2 ^ (20 * g) := hpow
+      _ = 1 * 2 ^ (20 * g) := (Nat.one_mul _).symm
+      _ ≤ (4 * s) ^ 102 * 2 ^ (20 * g) := Nat.mul_le_mul_right _ h4s
+  · let sc0 : SemiCircuit n n 0 g := {
+      wires := AffForm.var
+      es    := Fin.elim0
+      core  := c
+      indep := fun _ _ j => Fin.elim0 j
+    }
+    have hval0 : sc0.ValidOn [] f := by
+      refine ⟨fun _ _ j => Fin.elim0 j, fun x _ => ?_⟩
+      have hvar : (fun w : Fin n => (AffForm.var w).eval x) = x := funext (fun w => AffForm.eval_var w x)
+      change c.eval (fun w => (AffForm.var w).eval x) = f x
+      rw [hvar]; exact hcomp x
+    have hpot0 : sc0.pot ≤ 20 * g + 41 * n := by
+      unfold SemiCircuit.pot; omega
+    have hbd := weighted_quad_elim_bound hD hs (20 * g + 41 * n) [] n 0 g sc0 (by simp [Admissible]) hval0 hpot0 (by simp; omega)
+    rw [varCard_nil n, ← Nat.pow_mul, Nat.mul_comm n 102] at hbd
+    have h102 : 2 ^ (102 * n) = 2 ^ (61 * n) * 2 ^ (41 * n) := by
+      rw [← Nat.pow_add, show 61 * n + 41 * n = 102 * n by omega]
+    have h20 : 2 ^ (20 * g + 41 * n) = 2 ^ (20 * g) * 2 ^ (41 * n) := Nat.pow_add 2 (20 * g) (41 * n)
+    rw [h102, h20, ← Nat.mul_assoc] at hbd
+    exact Nat.le_of_mul_le_mul_right hbd (Nat.pow_pos (by omega))
+
+theorem theorem_quad_disperser_305n_log {n K s t g : Nat} {f : (Fin n → Bool) → Bool}
+    (hD : QuadDisperser K s f) (hK : 102 * n + 50 ≤ 50 * K) (hs : 1 ≤ s)
+    (ht : 4 * s ≤ 2 ^ t) (c : Circuit n g) (hcomp : c.Computes f) :
+    61 * n ≤ 20 * g + 102 * t := by
+  have h1 := theorem_quad_disperser_305n hD hK hs c hcomp
+  have h2 : (4 * s) ^ 102 ≤ 2 ^ (102 * t) := by
+    have hp := Nat.pow_le_pow_left ht 102
+    rw [← Nat.pow_mul, Nat.mul_comm t 102] at hp; exact hp
+  have h3 : 2 ^ (61 * n) ≤ 2 ^ (20 * g + 102 * t) := by
+    rw [Nat.pow_add, Nat.mul_comm (2 ^ (20 * g))]
+    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
+  refine Classical.byContradiction (fun hgt => ?_)
+  have hlt : 20 * g + 102 * t < 61 * n := by omega
+  have hpow : 2 ^ (20 * g + 102 * t) < 2 ^ (61 * n) := Nat.pow_lt_pow_right (by omega) hlt
+  omega
+
+theorem theorem_quad_disperser_305n_sizeGe {n K s t : Nat} {f : (Fin n → Bool) → Bool}
+    (hD : QuadDisperser K s f) (hK : 102 * n + 50 ≤ 50 * K) (hs : 1 ≤ s)
+    (ht : 4 * s ≤ 2 ^ t) :
+    Circuit.SizeGe f ((61 * n - 102 * t + 19) / 20) := by
+  intro g c hcomp
+  have h := theorem_quad_disperser_305n_log hD hK hs ht c hcomp
+  omega
+
+theorem quad_extractor_hamming_ball_305n_log {n K s b t g : Nat} {f h : (Fin n → Bool) → Bool}
+    (hE : QuadExtractor K s b h) (hdist : funcHammingDist f h < b)
+    (hK : 102 * n + 50 ≤ 50 * K) (hs : 1 ≤ s) (ht : 4 * s ≤ 2 ^ t)
+    (c : Circuit n g) (hcomp : c.Computes f) :
+    61 * n ≤ 20 * g + 102 * t :=
+  theorem_quad_disperser_305n_log (quadDisperser_of_hammingDist_lt hE hdist) hK hs ht c hcomp
+
+theorem quad_extractor_hamming_ball_305n {n K s b t : Nat} {f h : (Fin n → Bool) → Bool}
+    (hE : QuadExtractor K s b h) (hdist : funcHammingDist f h < b)
+    (hK : 102 * n + 50 ≤ 50 * K) (hs : 1 ≤ s) (ht : 4 * s ≤ 2 ^ t) :
+    Circuit.SizeGe f ((61 * n - 102 * t + 19) / 20) :=
+  theorem_quad_disperser_305n_sizeGe (quadDisperser_of_hammingDist_lt hE hdist) hK hs ht
+
+end RankTwo
+
 end McspLean
~~~~~~~

</details>

<a id="src-ranklean-replay-rank-two-py"></a>

<details>
<summary>ranklean/replay_rank_two.py</summary>

<!-- master-source ranklean/replay_rank_two.py 9bd3cb4e45e84ec083be53250fe6333cc396db162cdc3ab09a08a74c0452f17e -->
~~~~~~~python
"""Apply the patch in a temporary copy and compile all nine sources with Lean 4.36."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time


HERE = Path(__file__).resolve().parent
SHA256 = {
    "AffineGateElim": "0ccadd176ec3297f47ea0e15cbaf69c9a9bad2aaa66b290e0e0b815b014c52c4",
    "AffineMaps": "ddbda52a8443a9c1c003562582b6c2f71acef2d56a1879787b845bf0a3ac1741",
    "AffinePairTest": "fe8dfc3dffaecef5cc91c318fefda15a15116be8f85bd9f5bfac0847e467ede4",
    "B2Circuit": "f74187c4b023aa37d713e6260d1c3153e6122a5d3555d2b65c6953d2ea64453d",
    "CircuitCounting": "7fde508b2b01f08e94b8d78b7230e8395d8e9f8ee180db15b36798157141be86",
    "FiniteR0Impossibility": "3bc315edcf0ce8079c6643f5acb138622ae895ddc945aef901d0a3ebcffeea18",
    "LevinHardness": "f10eeb32fb0dd59137b0663d67c480a471d13ff820d89a1343a926a5dd460f1c",
    "ParamSpaceElim": "237b38728ec7328db8d48e33eb5bd66268917f3e3b77302f2b555885a18d6f2f",
    "WeightedQuadElim": "f9619f3a3b90c88e43520873910ac00b67bae67bee5709cf5d3560bc30666352",
}


def run(command, cwd, env):
    process = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if process.stdout:
        print(process.stdout, end="", flush=True)
    process.check_returncode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="pinned project containing McspLean/")
    parser.add_argument("--workdir", type=Path, default=None, help="parent for the temporary build")
    args = parser.parse_args()
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="rank-two-", dir=args.workdir) as temporary:
        base = Path(temporary).resolve()
        folder = base / "McspLean"
        folder.mkdir()
        deps = {}
        for name, known in SHA256.items():
            source = (args.checkout / "McspLean" / (name + ".lean")).read_bytes().replace(b"\r\n", b"\n")
            if hashlib.sha256(source).hexdigest() != known:
                raise ValueError(f"Pinned source digest mismatch for {name}")
            (folder / (name + ".lean")).write_bytes(source)
            deps[name] = set(re.findall(r"^import McspLean\.(\w+)", source.decode("utf-8"), re.M))
        environment = os.environ.copy()
        environment["LEAN_PATH"] = str(base)
        run(["git", "init", "--quiet", str(base)], base, environment)
        run(["git", "apply", "--check", str(HERE / "rank-two.patch")], base, environment)
        run(["git", "apply", str(HERE / "rank-two.patch")], base, environment)
        lean = ["lean", "+leanprover/lean4:v4.36.0"]
        run(lean + ["--version"], base, environment)
        print("All nine pinned source digests match. Patch applied to a fresh copy.", flush=True)
        done = set()
        while len(done) < len(deps):
            ready = next(name for name in deps if name not in done and deps[name] <= done)
            file = folder / (ready + ".lean")
            command = lean + ["-j", "3", "-DwarningAsError=true", "-R", str(base)]
            run(command + ["-o", str(file.with_suffix(".olean")), str(file)], base, environment)
            done.add(ready)
            print(f"Compiled McspLean.{ready}.", flush=True)
        run(lean + ["-DwarningAsError=true", str(HERE / "Audit.lean")], base, environment)
        run(lean + ["-DwarningAsError=true", str(HERE / "PolarIdentity.lean")], base, environment)
        print(f"Source-only build and axiom audit passed in {time.monotonic() - started:.1f} seconds.",
              flush=True)


if __name__ == "__main__":
    main()
~~~~~~~

</details>
