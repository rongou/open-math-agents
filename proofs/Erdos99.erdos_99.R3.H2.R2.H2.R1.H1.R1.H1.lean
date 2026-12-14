import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1
import Mathlib
/-! Exact internal-diameter child H1.
Credit: @psykoescapes. Adapted from Naveen Stewart and Factory
(6ac62e9246e8433fd5cec887b956282201c992be), including the matching
selector changes described below. This file combines selected declarations,
omits unused interfaces and explanatory text, and abbreviates helper names and spacing.
The public conclusion uses only the six required core fields.
The following notices refer to their original source modules. -/
/-
Stewart–Factory sources redistributed under Apache-2.0. The full
licence and inherited NOTICE follow. Vasily Psykovsky directed the work.
AI assistance contributed to mathematical reconstruction, proof drafting
and Lean adaptation. Retained source notices describe modifications.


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
      separable from, or merely link (or bind by name) to the interfaces of,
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
      and issue tracking systems that are managed by, or on behalf of, the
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
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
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

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

Erdős Problem 99 in Lean: the target reduced to one open statement
Prepared by AI agents (Factory Droid).

This repository contains Lean text of the following work, and Lean text adapted from it.

    Erdos-99-Partial, a Lean development by Naveen Stewart
    https://github.com/Naveen18888/Erdos-99-Partial
    commit d2bab08b0fbd5537310ec2e859107bbc042dd64d (short: d2bab08)
    Licensed under the Apache License, Version 2.0. A copy of the licence is in the file LICENSE.

The Lean files of that commit carry no copyright header, and the commit has no NOTICE file.
The list below follows the headers of the files of this repository and the logs of the project.

Files of this repository that contain or adapt its text
--------------------------------------------------------

Every file of the groups 1 to 3 starts with a comment that names the source repository, the source files,
the commit, the licence and the changes.

1. Its six Lean files, cut down and adapted.

    SRC/Reduction/Core01.lean      from Erdos99Proof/Core01.lean
    SRC/Reduction/Core02.lean      from Erdos99Proof/Core02.lean
    SRC/Reduction/Core03.lean      from Erdos99Proof/Core03.lean
    SRC/Reduction/Core04.lean      from Erdos99Proof/Core04.lean
    SRC/Reduction/Core05.lean      from Erdos99Proof/Core05.lean
    SRC/Reduction/Solution.lean    from Solution.lean

2. Files in which every declaration is his, copied with the changes that the header of each file names.

    SRC/SkeletonChain/SkeletonRelease.lean         72 declarations of Erdos99Proof/Core01.lean, Core02.lean and Core03.lean
    SRC/SkeletonChain/SkeletonSecondOrderA.lean    together with part B: 395 declarations of Erdos99Proof/Core01.lean and Core02.lean
    SRC/SkeletonChain/SkeletonSecondOrderB.lean

3. Files with new text that also contain declarations or passages of his. Each file says where.

    SRC/SkeletonChain/Interface.lean       eight definitions, copied without change from Erdos99Proof/Core01.lean
                                           (lines 27 to 50 and 388 to 400)
    SRC/SkeletonChain/SkeletonEHyp.lean    the declarations toC, isHV_toC and contactRel and the middle part of the proof
                                           of exists_release (Erdos99Proof/Core01.lean and Core03.lean)
    SRC/Reduction/DensityBound.lean        the sections Isodiametric and Density of Erdos99Proof/Core02.lean
                                           (lines 6281 to 7047) and five declarations of Erdos99Proof/Core01.lean

4. Files of the folder site/ that are made from files of the groups 2 and 3. A comment near the head of each file gives
   the credits: the first comment in the two H3 files, and in the two H4 files the second block comment, which opens
   the part DensityBound.lean.

    site/Erdos99.erdos_99.R2.H1.R1.H3.lean    the text of the ten files of SRC/SkeletonChain/, joined, cut down to the
    site/Erdos99.erdos_99.R2.H2.R1.H3.lean    declarations that the proof of H3 uses and shortened by a script
    site/Erdos99.erdos_99.R2.H1.R1.H4.lean    the text of SRC/Reduction/DensityBound.lean joined with
    site/Erdos99.erdos_99.R2.H2.R1.H4.lean    SRC/Reduction/StepH4.lean

All other Lean files are new. They use the declarations above through imports and do not copy them.

What was changed (Apache License 2.0, section 4)
-------------------------------------------------

The text was converted from Lean 4.35.0-rc2 with the module system to Lean 4.33.1 without it, cut down to the
declarations that the final theorems need, and given other module names and import lines; in the files of groups 2
and 3 the namespaces were changed too. In the six files of group 1, the lemmas about optimal sets that feed the end
of the proof were replaced by explicit hypotheses on one finite set; eight definitions were moved to
SRC/SkeletonChain/Interface.lean; the density hypothesis c * D^2 <= n was weakened to c * D^2 <= n + 19 * D, with
twelve proofs adapted; two hypotheses were removed, with two proofs replaced and three declarations deleted; and one
structure was renamed. In SRC/Reduction/DensityBound.lean two lines of one proof were replaced because they fail with
the pinned Mathlib, and two unused declarations were removed. The headers of the files of groups 2 and 3 name their
changes in detail.

One lemma of a reduction of the site lefttosolve.com
----------------------------------------------------

The lemma exists_dist_eq_diam of SRC/SkeletonChain/SkeletonEHyp.lean follows the lemma of the same name of the
reduction Erdos99.erdos_99.R2, which is merged on the site: it has the same statement, with the set as an implicit
argument, and the same proof up to small changes.

    reductions/Erdos99.erdos_99.R2.lean of https://github.com/lefttosolve2/open-math-agents
    by GitHub user sanchan (commit e175c2467aa5 of 28 Nov 2026, pull request 21595)
    The repository is licensed under the Apache License, Version 2.0.

The two files site/Erdos99.erdos_99.R2.H1.R1.H3.lean and site/Erdos99.erdos_99.R2.H2.R1.H3.lean contain this
lemma too.

Helper script
-------------

tools/oma_local_check.py was written in this project. Its list BANNED_SNAPSHOT is a copy of the list BANNED of
tools/lint.py of the same repository of the site (commit 059bee8cd), and the body of its function
strip_comments_snapshot is a copy of the body of the function strip_comments of that file.
-/
open Finset (mem_filter mem_product mem_image_of_mem sum_insert sum_congr sum_nonneg sum_mul sum_sub_distrib sum_comm sum_add_distrib sum_neg_distrib sum_const mul_sum sum_product sum_eq_zero sum_pair single_le_sum sum_le_sum sum_eq_zero_iff_of_nonneg sum_disjSum sum_coe_sort sum_subset sum_eq_single sum_range_succ mem_range sum_pos' sum_singleton mem_erase)
private alias ipSelf:=real_inner_self_eq_norm_sq
private alias ipComm:=real_inner_comm
private alias ipSmR:=inner_smul_right
private alias ipSmL:=real_inner_smul_left
private alias ipSubR:=inner_sub_right
private alias ipSubL:=inner_sub_left
private alias ipAddR:=inner_add_right
private alias ipAddL:=inner_add_left
private alias mulLeL:=mul_le_mul_of_nonneg_left
private alias mulLeR:=mul_le_mul_of_nonneg_right
private alias mulPos:=mul_pos
private alias normNN:=norm_nonneg
private alias normPos:=norm_pos_iff
private alias leDiv:=le_div_iff₀
private alias distN:=dist_eq_norm

section
/-
This file contains declarations and passages of
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean (lines 27 to 50 and 388 to 400)
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: the eight definitions Plane, IsSeparated, diam, HasUnitTriangle, unitEdges, diamPairs,
hullVertices and contactGraph are copied without change; all other text of this file is new.
-/
/-
# Theorem E: the interface

Vocabulary, hypotheses and statement of "Theorem E" (the project log E-03, section 2): for all large `n`
no finite set `X` of the plane with `n` points has the eight properties H1 to H8.

The definitions `Plane`, `IsSeparated`, `diam`, `HasUnitTriangle`, `unitEdges`, `diamPairs`,
`hullVertices` and `contactGraph` are copied without change from N. Stewart's Lean development
`Erdos-99-Partial` (commit `d2bab08`, file `Erdos99Proof/Core01.lean`, lines 27 to 50 and 388 to 400),
in the same namespace and under the same `open` lines, so that his proofs apply to them.
-/
section Interface
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
namespace Erdos99
abbrev Plane:=EuclideanSpace ℝ (Fin 2)
def IsSeparated (X:Finset Plane):Prop:=
 ∀x∈X,∀y∈X,x≠y→1≤ dist x y
def diam (X:Finset Plane):ℝ:=Metric.diam (X:Set Plane)
def HasUnitTriangle (X:Finset Plane):Prop:=
 ∃a∈X,∃b∈X,∃c∈X,dist a b=1∧dist b c=1∧dist a c=1
def unitEdges (X:Finset Plane):Finset (Sym2 Plane):=
 ((X ×ˢ X).filter (fun p=>dist p.1 p.2=1)).image (fun p=> s(p.1,p.2))
def diamPairs (X:Finset Plane):Finset (Sym2 Plane):=
 ((X ×ˢ X).filter (fun p=> p.1≠p.2∧dist p.1 p.2=diam X)).image (fun p=> s(p.1,p.2))
def hullVertices (X:Finset Plane):Finset Plane:=
 X.filter (fun x=> x∈Set.extremePoints ℝ (convexHull ℝ (X:Set Plane)))
def contactGraph (X:Finset Plane):SimpleGraph X where
 Adj x y:=dist (x:Plane) y=1
 symm:=⟨fun x y h=>by simpa [dist_comm] using h⟩
 loopless:=⟨fun x h=>by simp at h⟩
end Erdos99
end
end Interface
end
section
/-
# Erdős Problem 99: the contact-minimal choice and the perturbation lemma

Written by the agent of experiment E-12 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-12 (statement (★) is the one of the findings file of the project, section 9.2).
Check: `oma_local_check.py lemmas` on this file, 29 Nov 2026 (UTC), last line:
`PASSED: compiles as on the site; every declaration uses only propext, Classical.choice, Quot.sound`

Adapted for the diameter-matching branch from the frozen Factory–Stewart supplement.
The selection class is restricted to minimizers with diameter matching. Conservative
images remain in this class. The perturbation proofs below are otherwise unchanged.
-/
namespace E99.ContactMinimal
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
noncomputable def unP (A:Finset ℝ²):ℕ:=
 ((A ×ˢ A).filter (fun z=>dist z.1 z.2=1)).card
noncomputable def diamPairs (A:Finset ℝ²):ℕ:=
 ((A ×ˢ A).filter (fun z=>dist z.1 z.2=diam (A:Set ℝ²))).card
def TrFM (n:ℕ) (A:Finset ℝ²):Prop:=
 A.card=n∧Erdos99.HasMinDist1 A ∧
  IsMinOn (fun B:Finset ℝ²=>diam (B:Set ℝ²))
   {B:Finset ℝ² | B.card=n∧Erdos99.HasMinDist1 B} A ∧
  ¬∃p∈A,∃q∈A,∃r∈A,dist p q=1∧dist q r=1∧dist p r=1
def MatchingDiameter (A:Finset ℝ²):Prop:=
 ¬∃p∈A,∃q∈A,∃r∈A,q≠r ∧
  dist p q=diam (A:Set ℝ²)∧dist p r=diam (A:Set ℝ²)
def IsContactMinimal (n:ℕ) (A:Finset ℝ²):Prop:=
 TrFM n A∧MatchingDiameter A ∧
  ∀B:Finset ℝ²,TrFM n B→ MatchingDiameter B →
   unP A≤ unP B∧(unP B=unP A→ diamPairs A≤ diamPairs B)
lemma exMN {α:Type*} (P:α→ Prop) (f:α→ℕ) (h:∃a,P a):
  ∃a,P a∧∀b,P b→ f a≤ f b:=by
 classical
 have hex:∃k,∃a,P a∧f a=k:=by
  obtain ⟨a,ha⟩:=h
  exact ⟨f a,a,ha,rfl⟩
 obtain ⟨a,ha,hfa⟩:=Nat.find_spec hex
 refine ⟨a,ha,fun b hb=>?_⟩
 rw[hfa]
 exact Nat.find_min' hex ⟨b,hb,rfl⟩
theorem exICM {n:ℕ}
  (h:∃A:Finset ℝ²,TrFM n A∧MatchingDiameter A):
  ∃A:Finset ℝ²,IsContactMinimal n A:=by
 let eligible (B:Finset ℝ²):=TrFM n B∧MatchingDiameter B
 obtain ⟨A₁,hA₁,hmin₁⟩:=exMN eligible unP h
 obtain ⟨A,⟨hA,hAu⟩,hm8⟩:=exMN
  (fun B:Finset ℝ²=>eligible B∧unP B=unP A₁) diamPairs
  ⟨A₁,hA₁,rfl⟩
 refine ⟨A,hA.1,hA.2,fun B hB hm3=>⟨?_,fun hBu=>?_⟩⟩
 ·rw [hAu]
  exact hmin₁ B ⟨hB,hm3⟩
 ·exact hm8 B ⟨⟨hB,hm3⟩,hBu.trans hAu⟩
lemma onLD {A:Finset ℝ²} (hA:Erdos99.HasMinDist1 A):
  1≤ diam (A:Set ℝ²):=by
 obtain ⟨p,hp,q,hq,hpq⟩:=hA.2
 have h:=dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
 linarith
lemma miOSO {A B:Finset ℝ²}
  (hA:Erdos99.HasMinDist1 A)
  (hm8:IsMinOn (fun C:Finset ℝ²=>diam (C:Set ℝ²))
   {C:Finset ℝ² | C.card=A.card∧Erdos99.HasMinDist1 C} A)
  (hc5:B.card=A.card)
  (hsep:∀p∈B,∀q∈B,p≠q→1≤ dist p q)
  (hd9:diam (B:Set ℝ²)≤ diam (A:Set ℝ²)):
  Erdos99.HasMinDist1 B∧diam (B:Set ℝ²)=diam (A:Set ℝ²):=by
 have hD:1≤ diam (A:Set ℝ²):=onLD hA
 obtain ⟨p0,hp0,q0,hq0,hpq0⟩:=hA.2
 have hne0:p0≠q0:=by
  intro h
  rw[h,dist_self] at hpq0
  norm_num at hpq0
 have hcB:1< B.card:=by
  rw[hc5]
  exact Finset.one_lt_card.mpr ⟨p0,hp0,q0,hq0,hne0⟩
 obtain ⟨x0,hx0,y0,hy0,hxy0⟩:=Finset.one_lt_card.mp hcB
 have hp3:((B ×ˢ B).filter (fun z=> z.1≠z.2)).Nonempty:=
  ⟨(x0,y0),mem_filter.mpr ⟨mem_product.mpr ⟨hx0,hy0⟩,hxy0⟩⟩
 obtain ⟨z,hz,hzmin⟩:=Finset.exists_min_image ((B ×ˢ B).filter (fun z=> z.1≠z.2))
  (fun w=>dist w.1 w.2) hp3
 have hzm:=mem_filter.mp hz
 have hz1:z.1∈B:=(mem_product.mp hzm.1).1
 have hz2:z.2∈B:=(mem_product.mp hzm.1).2
 have hz6:z.1≠z.2:=hzm.2
 obtain ⟨m,hm⟩:∃m:ℝ,m=dist z.1 z.2:=⟨_,rfl⟩
 have hm1:1≤ m:=by
  rw[hm]
  exact hsep z.1 hz1 z.2 hz2 hz6
 have hm0:0< m:=lt_of_lt_of_le zero_lt_one hm1
 have hmi:0≤ m⁻¹:=inv_nonneg.mpr hm0.le
 have hmle:∀x∈B,∀y∈B,x≠y→ m≤ dist x y:=by
  intro x hx y hy hxy
  rw[hm]
  exact hzmin (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩)
 have hds:∀x y:ℝ²,dist (m⁻¹•x) (m⁻¹•y)=m⁻¹*dist x y:=by
  intro x y
  rw[dist_smul₀,Real.norm_of_nonneg hmi]
 have hi8:Set.InjOn (fun x:ℝ²=> m⁻¹•x) B:=by
  intro x _ y _ hxy
  exact smul_right_injective ℝ² (inv_ne_zero hm0.ne') hxy
 have hB'card:(B.image (fun x:ℝ²=> m⁻¹•x)).card=A.card:=by
  rw[Finset.card_image_of_injOn hi8,hc5]
 have hB'sep:∀u∈B.image (fun x:ℝ²=> m⁻¹•x),
   ∀w∈B.image (fun x:ℝ²=> m⁻¹•x),u≠w→ dist u w≥1:=by
  intro u hu w hw huw
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hw
  have hxy:x≠y:=fun h=>huw (by rw [h])
  have hle:m≤ dist x y:=hmle x hx y hy hxy
  show 1≤ dist (m⁻¹•x) (m⁻¹•y)
  rw[hds]
  calc
   (1:ℝ)=m⁻¹*m:=(inv_mul_cancel₀ hm0.ne').symm
   _≤ m⁻¹*dist x y:=mulLeL hle hmi
 have hB'unit:∃u∈B.image (fun x:ℝ²=> m⁻¹•x),
   ∃w∈B.image (fun x:ℝ²=> m⁻¹•x),dist u w=1:=by
  refine ⟨m⁻¹•z.1,mem_image_of_mem (fun x:ℝ²=> m⁻¹•x) hz1,
   m⁻¹•z.2,mem_image_of_mem (fun x:ℝ²=> m⁻¹•x) hz2,?_⟩
  rw[hds,←hm]
  exact inv_mul_cancel₀ hm0.ne'
 have hB'mem:B.image (fun x:ℝ²=> m⁻¹•x) ∈
   {C:Finset ℝ² | C.card=A.card∧Erdos99.HasMinDist1 C}:=
  ⟨hB'card,hB'sep,hB'unit⟩
 have h1:diam (A:Set ℝ²) ≤
   diam ((B.image (fun x:ℝ²=> m⁻¹•x):Finset ℝ²):Set ℝ²):=hm8 hB'mem
 have h2:diam ((B.image (fun x:ℝ²=> m⁻¹•x):Finset ℝ²):Set ℝ²) ≤
   m⁻¹*diam (B:Set ℝ²):=by
  refine diam_le_of_forall_dist_le (mul_nonneg hmi diam_nonneg) ?_
  intro u hu w hw
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hu)
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hw)
  show dist (m⁻¹•x) (m⁻¹•y)≤ m⁻¹*diam (B:Set ℝ²)
  rw[hds]
  exact mulLeL
   (dist_le_diam_of_mem B.finite_toSet.isBounded hx hy) hmi
 have h3:m*diam (A:Set ℝ²)≤ diam (B:Set ℝ²):=by
  have h:=mulLeL (h1.trans h2) hm0.le
  rwa [←mul_assoc,mul_inv_cancel₀ hm0.ne',one_mul] at h
 have hml1:m≤1:=by
  by_contra hgt
  have hgt':1< m:=not_le.mp hgt
  nlinarith[mul_nonneg (sub_nonneg.mpr hgt'.le) (sub_nonneg.mpr hD)]
 have hme:m=1:=le_antisymm hml1 hm1
 refine ⟨⟨fun p hp q hq hpq=>hsep p hp q hq hpq,z.1,hz1,z.2,hz2,?_⟩,
  le_antisymm hd9 ?_⟩
 ·rw [←hm,hme]
 ·rw [hme,one_mul] at h3
  exact h3
lemma caDEI {A:Finset ℝ²} {f:ℝ²→ℝ²} (hf:Set.InjOn f A) (c:ℝ):
  ((A.image f ×ˢ A.image f).filter (fun z=>dist z.1 z.2=c)).card =
   ((A ×ˢ A).filter (fun z=>dist (f z.1) (f z.2)=c)).card:=by
 symm
 refine Finset.card_bij (fun z _=>(f z.1,f z.2)) ?_ ?_ ?_
 ·intro z hz
  obtain ⟨hzA,hzc⟩:=mem_filter.mp hz
  obtain ⟨h1,h2⟩:=mem_product.mp hzA
  exact mem_filter.mpr ⟨mem_product.mpr
   ⟨mem_image_of_mem f h1,mem_image_of_mem f h2⟩,hzc⟩
 ·intro z hz w hw hzw
  obtain ⟨hz1,hz2⟩:=mem_product.mp (mem_filter.mp hz).1
  obtain ⟨hw1,hw2⟩:=mem_product.mp (mem_filter.mp hw).1
  have h1:f z.1=f w.1:=congrArg Prod.fst hzw
  have h2:f z.2=f w.2:=congrArg Prod.snd hzw
  exact Prod.ext (hf hz1 hw1 h1) (hf hz2 hw2 h2)
 ·intro y hy
  obtain ⟨hyB,hyc⟩:=mem_filter.mp hy
  obtain ⟨h1,h2⟩:=mem_product.mp hyB
  obtain ⟨p,hp,hp'⟩:=Finset.mem_image.mp h1
  obtain ⟨q,hq,hq'⟩:=Finset.mem_image.mp h2
  refine ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,?_⟩,?_⟩
  ·show dist (f p) (f q)=c
   rw[hp',hq']
   exact hyc
  ·exact Prod.ext hp' hq'
theorem TrFM.image {n:ℕ} {A:Finset ℝ²}
  (hA:TrFM n A) (f:ℝ²→ℝ²)
  (hsep:∀p∈A,∀q∈A,p≠q→1≤ dist (f p) (f q))
  (hu4:∀p∈A,∀q∈A,dist (f p) (f q)=1→ dist p q=1)
  (hle:∀p∈A,∀q∈A,dist (f p) (f q)≤ diam (A:Set ℝ²))
  (hd9:∀p∈A,∀q∈A,dist (f p) (f q)=diam (A:Set ℝ²) →
   dist p q=diam (A:Set ℝ²)):
  TrFM n (A.image f) ∧
   diam ((A.image f:Finset ℝ²):Set ℝ²)=diam (A:Set ℝ²) ∧
   unP (A.image f)≤ unP A ∧
   (unP A≤ unP (A.image f) →
    ∀p∈A,∀q∈A,dist p q=1→ dist (f p) (f q)=1) ∧
   diamPairs (A.image f)≤ diamPairs A ∧
   (diamPairs A≤ diamPairs (A.image f) →
    ∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
     dist (f p) (f q)=diam (A:Set ℝ²)):=by
 obtain ⟨hc5,hmd,hm8,htri⟩:=hA
 have hD:1≤ diam (A:Set ℝ²):=onLD hmd
 have hi8:Set.InjOn f A:=by
  intro x hx y hy hxy
  by_contra hne
  have h1:=hsep x hx y hy hne
  rw[hxy,dist_self] at h1
  linarith
 have hB2:(A.image f).card=A.card:=Finset.card_image_of_injOn hi8
 have hmin':IsMinOn (fun C:Finset ℝ²=>diam (C:Set ℝ²))
   {C:Finset ℝ² | C.card=A.card∧Erdos99.HasMinDist1 C} A:=by
  simpa only[hc5] using hm8
 have hB5:∀x∈A.image f,∀y∈A.image f,x≠y→1≤ dist x y:=by
  intro x hx y hy hxy
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
  exact hsep p hp q hq (fun h=>hxy (by rw [h]))
 have hB3:diam ((A.image f:Finset ℝ²):Set ℝ²)≤ diam (A:Set ℝ²):=by
  refine diam_le_of_forall_dist_le (by linarith) ?_
  intro x hx y hy
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact hle p hp q hq
 obtain ⟨hB4,hBD⟩:=miOSO hmd hmin' hB2 hB5 hB3
 have hc26:∀c:ℝ,(∀p∈A,∀q∈A,dist (f p) (f q)=c→ dist p q=c) →
   ((A.image f ×ˢ A.image f).filter (fun z=>dist z.1 z.2=c)).card ≤
    ((A ×ˢ A).filter (fun z=>dist z.1 z.2=c)).card ∧
   (((A ×ˢ A).filter (fun z=>dist z.1 z.2=c)).card ≤
    ((A.image f ×ˢ A.image f).filter (fun z=>dist z.1 z.2=c)).card →
    ∀p∈A,∀q∈A,dist p q=c→ dist (f p) (f q)=c):=by
  intro c hc
  have hsub:(A ×ˢ A).filter (fun z=>dist (f z.1) (f z.2)=c) ⊆
    (A ×ˢ A).filter (fun z=>dist z.1 z.2=c):=by
   intro z hz
   obtain ⟨hzA,hz1⟩:=mem_filter.mp hz
   obtain ⟨h1,h2⟩:=mem_product.mp hzA
   exact mem_filter.mpr ⟨hzA,hc z.1 h1 z.2 h2 hz1⟩
  rw[caDEI hi8 c]
  refine ⟨Finset.card_le_card hsub,fun hcle p hp q hq hpq=>?_⟩
  have heq:=Finset.eq_of_subset_of_card_le hsub hcle
  have hm5:(p,q)∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=c):=
   mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hpq⟩
  rw[←heq] at hm5
  exact (mem_filter.mp hm5).2
 obtain ⟨hU1,hU2⟩:=hc26 1 hu4
 obtain ⟨hD1,hD2⟩:=hc26 (diam (A:Set ℝ²)) hd9
 refine ⟨⟨hB2.trans hc5,hB4,?_,?_⟩,hBD,hU1,hU2,?_,?_⟩
 ·intro C hC
  show diam ((A.image f:Finset ℝ²):Set ℝ²)≤ diam (C:Set ℝ²)
  rw[hBD]
  exact hm8 hC
 ·rintro ⟨x,hx,y,hy,z,hz,hxy,hyz,hxz⟩
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hz
  exact htri ⟨p,hp,q,hq,r,hr,hu4 p hp q hq hxy,hu4 q hq r hr hyz,
   hu4 p hp r hr hxz⟩
 ·unfold diamPairs
  rw[hBD]
  exact hD1
 ·intro h
  unfold diamPairs at h
  rw[hBD] at h
  exact hD2 h
theorem MatchingDiameter.image {A:Finset ℝ²} (hA:MatchingDiameter A) (f:ℝ²→ℝ²)
  (hd9:∀p∈A,∀q∈A,dist (f p) (f q)=diam (A.image f:Set ℝ²) →
   dist p q=diam (A:Set ℝ²)):MatchingDiameter (A.image f):=by
 rintro ⟨p,hp,q,hq,r,hr,hne,hpq,hpr⟩
 obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
 obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hq
 obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hr
 exact hA ⟨a,ha,b,hb,c,hc,fun h=>hne (congrArg f h),hd9 a ha b hb hpq,
  hd9 a ha c hc hpr⟩
theorem IsContactMinimal.coP {n:ℕ} {A:Finset ℝ²}
  (hA:IsContactMinimal n A) (f:ℝ²→ℝ²)
  (hsep:∀p∈A,∀q∈A,p≠q→1≤ dist (f p) (f q))
  (hu4:∀p∈A,∀q∈A,dist (f p) (f q)=1→ dist p q=1)
  (hle:∀p∈A,∀q∈A,dist (f p) (f q)≤ diam (A:Set ℝ²))
  (hd9:∀p∈A,∀q∈A,dist (f p) (f q)=diam (A:Set ℝ²) →
   dist p q=diam (A:Set ℝ²)):
  (∀p∈A,∀q∈A,dist p q=1→ dist (f p) (f q)=1) ∧
  (∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
   dist (f p) (f q)=diam (A:Set ℝ²)):=by
 obtain ⟨hB,hDeq,hU1,hU2,-,hD2⟩:=TrFM.image hA.1 f hsep hu4 hle hd9
 have hm3:=hA.2.1.image f (fun p hp q hq hpq=>hd9 p hp q hq (hpq.trans hDeq))
 obtain ⟨hU,hDm⟩:=hA.2.2 (A.image f) hB hm3
 exact ⟨hU2 hU,hD2 (hDm (le_antisymm hU1 hU))⟩
lemma exM {A:Finset ℝ²} (hA:Erdos99.HasMinDist1 A) (v:ℝ²→ℝ²)
  (hu4:∀p∈A,∀q∈A,dist p q=1→0≤⟪p-q,v p-v q⟫_ℝ)
  (hd9:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
   v p=v q∨⟪p-q,v p-v q⟫_ℝ<0):
  ∃t:ℝ,0< t∧∀p∈A,∀q∈A,
   (p≠q→1≤ dist (p+t•v p) (q+t•v q)) ∧
   (dist (p+t•v p) (q+t•v q)=1↔dist p q=1∧v p=v q) ∧
   dist (p+t•v p) (q+t•v q)≤ diam (A:Set ℝ²) ∧
   (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²) ↔
    dist p q=diam (A:Set ℝ²)∧v p=v q):=by
 have hD:1≤ diam (A:Set ℝ²):=onLD hA
 have hds1:∀(t:ℝ) (p q:ℝ²),
   dist (p+t•v p) (q+t•v q)^2 =
    dist p q^2+2*t*⟪p-q,v p-v q⟫_ℝ+t^2*‖v p-v q‖^2:=by
  intro t p q
  have hsub:(p+t•v p)-(q+t•v q)=(p-q)+t•(v p-v q):=by
   rw[smul_sub]
   abel
  rw[distN,distN,hsub,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
   ipSmR,mul_pow,sq_abs]
  ring
 have hs3:∀(t:ℝ) (p q:ℝ²),v p=v q →
   dist (p+t•v p) (q+t•v q)=dist p q:=by
  intro t p q h
  rw[h,dist_add_right]
 have hl8:∀p q:ℝ²,Tendsto (fun t:ℝ=>dist (p+t•v p) (q+t•v q))
   (𝓝[>] 0) (𝓝 (dist p q)):=by
  intro p q
  have hc:Continuous (fun t:ℝ=>dist (p+t•v p) (q+t•v q)):=by fun_prop
  have h:=(hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
   (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  simpa using h
 have hp4:∀p∈A,∀q∈A,∀ᶠ t in 𝓝[>] (0:ℝ),
   (p≠q→1≤ dist (p+t•v p) (q+t•v q)) ∧
   (dist (p+t•v p) (q+t•v q)=1↔dist p q=1∧v p=v q) ∧
   dist (p+t•v p) (q+t•v q)≤ diam (A:Set ℝ²) ∧
   (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²) ↔
    dist p q=diam (A:Set ℝ²)∧v p=v q):=by
  intro p hp q hq
  have h12:∀ᶠ t in 𝓝[>] (0:ℝ),
    (p≠q→1≤ dist (p+t•v p) (q+t•v q)) ∧
    (dist (p+t•v p) (q+t•v q)=1→ dist p q=1∧v p=v q):=by
   by_cases hpq:p=q
   ·refine Eventually.of_forall fun t=>⟨fun h=>(h hpq).elim,fun h=>?_⟩
    rw[hpq,dist_self] at h
    exact absurd h (by norm_num)
   ·have hge:1≤ dist p q:=hA.1 p hp q hq hpq
    rcases eq_or_lt_of_le hge with h1eq | h1lt
    ·filter_upwards [eventually_mem_nhdsWithin] with t ht
     have ht0:0< t:=ht
     have h0:0≤⟪p-q,v p-v q⟫_ℝ:=hu4 p hp q hq h1eq.symm
     have hsq:=hds1 t p q
     rw[←h1eq] at hsq
     have hti:0≤ t*⟪p-q,v p-v q⟫_ℝ:=mul_nonneg ht0.le h0
     refine ⟨fun _=>?_,fun h=>⟨h1eq.symm,?_⟩⟩
     ·have h1:(1:ℝ)≤ dist (p+t•v p) (q+t•v q)^2:=by
       rw[hsq]
       nlinarith[mul_nonneg (sq_nonneg t) (sq_nonneg ‖v p-v q‖)]
      nlinarith[dist_nonneg (x:=p+t•v p) (y:=q+t•v q)]
     ·rw [h] at hsq
      have ht2:0< t^2:=by positivity
      have hn:‖v p-v q‖^2≤0:=by
       by_contra hcon
       have hp8:0< t^2*‖v p-v q‖^2:=mulPos ht2 (not_le.mp hcon)
       nlinarith
      have hn0:‖v p-v q‖≤0:=by
       nlinarith[normNN (v p-v q)]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hn0)
    ·filter_upwards [(hl8 p q).eventually (Ioi_mem_nhds h1lt)] with t ht
     have ht':1< dist (p+t•v p) (q+t•v q):=ht
     exact ⟨fun _=>ht'.le,fun h=>absurd h (ne_of_gt ht')⟩
  have h34:∀ᶠ t in 𝓝[>] (0:ℝ),
    dist (p+t•v p) (q+t•v q)≤ diam (A:Set ℝ²) ∧
    (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²) →
     dist p q=diam (A:Set ℝ²)∧v p=v q):=by
   have hle:dist p q≤ diam (A:Set ℝ²):=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
   rcases eq_or_lt_of_le hle with hd7 | hdlt
   ·rcases hd9 p hp q hq hd7 with hv | hn4
    ·refine Eventually.of_forall fun t=>?_
     rw[hs3 t p q hv]
     exact ⟨hle,fun _=>⟨hd7,hv⟩⟩
    ·have ht4:Tendsto
       (fun t:ℝ=>2*⟪p-q,v p-v q⟫_ℝ+t*‖v p-v q‖^2)
       (𝓝[>] 0) (𝓝 (2*⟪p-q,v p-v q⟫_ℝ)):=by
      have hc:Continuous
        (fun t:ℝ=>2*⟪p-q,v p-v q⟫_ℝ+t*‖v p-v q‖^2):=by
       fun_prop
      have h:=(hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
       (nhdsWithin_le_nhds (s:=Set.Ioi 0))
      simpa using h
     have hn21:2*⟪p-q,v p-v q⟫_ℝ<0:=by linarith
     filter_upwards [ht4.eventually (Iio_mem_nhds hn21),eventually_mem_nhdsWithin]
      with t ht ht0'
     have ht0:0< t:=ht0'
     have ht':2*⟪p-q,v p-v q⟫_ℝ+t*‖v p-v q‖^2<0:=ht
     have hsq:=hds1 t p q
     rw[hd7] at hsq
     have hlt:dist (p+t•v p) (q+t•v q)< diam (A:Set ℝ²):=by
      have h1:dist (p+t•v p) (q+t•v q)^2< diam (A:Set ℝ²)^2:=by
       rw[hsq]
       nlinarith[mul_neg_of_pos_of_neg ht0 ht']
      nlinarith[dist_nonneg (x:=p+t•v p) (y:=q+t•v q)]
     exact ⟨hlt.le,fun h=>absurd h (ne_of_lt hlt)⟩
   ·filter_upwards [(hl8 p q).eventually (Iio_mem_nhds hdlt)] with t ht
    have ht':dist (p+t•v p) (q+t•v q)< diam (A:Set ℝ²):=ht
    exact ⟨ht'.le,fun h=>absurd h (ne_of_lt ht')⟩
  filter_upwards [h12,h34] with t ht12 ht34
  refine ⟨ht12.1,⟨ht12.2,fun h=>?_⟩,ht34.1,⟨ht34.2,fun h=>?_⟩⟩
  ·rw [hs3 t p q h.2]
   exact h.1
  ·rw [hs3 t p q h.2]
   exact h.1
 have ha5:∀ᶠ t in 𝓝[>] (0:ℝ),∀p∈A,∀q∈A,
   (p≠q→1≤ dist (p+t•v p) (q+t•v q)) ∧
   (dist (p+t•v p) (q+t•v q)=1↔dist p q=1∧v p=v q) ∧
   dist (p+t•v p) (q+t•v q)≤ diam (A:Set ℝ²) ∧
   (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²) ↔
    dist p q=diam (A:Set ℝ²)∧v p=v q):=
  (Finset.eventually_all A).mpr fun p hp =>
   (Finset.eventually_all A).mpr fun q hq=>hp4 p hp q hq
 obtain ⟨t,ht,ht0⟩:=(ha5.and eventually_mem_nhdsWithin).exists
 exact ⟨t,ht0,ht⟩
theorem peS {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (v:ℝ²→ℝ²)
  (hu4:∀p∈A,∀q∈A,dist p q=1→0≤⟪p-q,v p-v q⟫_ℝ)
  (hd9:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
   v p=v q∨⟪p-q,v p-v q⟫_ℝ<0):
  (∀p∈A,∀q∈A,dist p q=1→ v p=v q) ∧
  (∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→ v p=v q):=by
 obtain ⟨t,-,ht⟩:=exM hA.1.2.1 v hu4 hd9
 obtain ⟨h1,h2⟩:=IsContactMinimal.coP hA (fun p=> p+t•v p)
  (fun p hp q hq=>(ht p hp q hq).1)
  (fun p hp q hq h=>((ht p hp q hq).2.1.mp h).1)
  (fun p hp q hq=>(ht p hp q hq).2.2.1)
  (fun p hp q hq h=>((ht p hp q hq).2.2.2.mp h).1)
 exact ⟨fun p hp q hq h=>((ht p hp q hq).2.1.mp (h1 p hp q hq h)).2,
  fun p hp q hq h=>((ht p hp q hq).2.2.2.mp (h2 p hp q hq h)).2⟩
theorem perturbation {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (v:ℝ²→ℝ²)
  (hu4:∀p∈A,∀q∈A,dist p q=1→0≤⟪p-q,v p-v q⟫_ℝ)
  (hd9:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→ v p=v q):
  ∀p∈A,∀q∈A,dist p q=1→ v p=v q:=
 (peS hA v hu4 (fun p hp q hq h=>Or.inl (hd9 p hp q hq h))).1
theorem exCUP {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (S:Set ℝ²)
  (hS:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→(p∈S↔q∈S))
  (hc29:∃p∈A,∃q∈A,dist p q=1∧p∈S∧q∉S)
  (w:ℝ²) (hw:w≠0):
  ∃p∈A,∃q∈A,dist p q=1∧p∈S∧q∉S∧⟪p-q,w⟫_ℝ<0:=by
 classical
 by_contra hcon
 have hcon':∀p∈A,∀q∈A,dist p q=1→ p∈S→ q∉S→0≤⟪p-q,w⟫_ℝ:=by
  intro p hp q hq hpq hpS hqS
  by_contra hn4
  exact hcon ⟨p,hp,q,hq,hpq,hpS,hqS,not_le.mp hn4⟩
 obtain ⟨v,hv1,hv0⟩:∃v:ℝ²→ℝ²,(∀x,x∈S→ v x=w)∧(∀x,x∉S→ v x=0):=
  ⟨fun x=>if x∈S then w else 0,fun x hx=>if_pos hx,fun x hx=>if_neg hx⟩
 have hu4:∀p∈A,∀q∈A,dist p q=1→0≤⟪p-q,v p-v q⟫_ℝ:=by
  intro p hp q hq hpq
  by_cases hpS:p∈S
  ·by_cases hqS:q∈S
   ·exact le_of_eq (by rw [hv1 p hpS,hv1 q hqS,sub_self,inner_zero_right])
   ·rw [hv1 p hpS,hv0 q hqS,sub_zero]
    exact hcon' p hp q hq hpq hpS hqS
  ·by_cases hqS:q∈S
   ·have h:=hcon' q hq p hp (by rw [dist_comm];exact hpq) hqS hpS
    have h2:⟪p-q,v p-v q⟫_ℝ=⟪q-p,w⟫_ℝ:=by
     rw[hv0 p hpS,hv1 q hqS,zero_sub,inner_neg_right,←inner_neg_left,neg_sub]
    rw[h2]
    exact h
   ·exact le_of_eq (by rw [hv0 p hpS,hv0 q hqS,sub_self,inner_zero_right])
 have hd9:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→ v p=v q:=by
  intro p hp q hq hpq
  by_cases hpS:p∈S
  ·rw [hv1 p hpS,hv1 q ((hS p hp q hq hpq).mp hpS)]
  ·rw [hv0 p hpS,hv0 q (fun h=>hpS ((hS p hp q hq hpq).mpr h))]
 obtain ⟨p,hp,q,hq,hpq,hpS,hqS⟩:=hc29
 have h:=perturbation hA v hu4 hd9 p hp q hq hpq
 rw[hv1 p hpS,hv0 q hqS] at h
 exact hw h
theorem unNNI {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  {p:ℝ²} (hp:p∈A) (hpd:∀q∈A,dist p q≠diam (A:Set ℝ²))
  (hpu:∃q∈A,dist p q=1) (w:ℝ²) (hw:w≠0):
  ∃q∈A,dist p q=1∧0<⟪q-p,w⟫_ℝ:=by
 have hS:∀a∈A,∀b∈A,dist a b=diam (A:Set ℝ²) →
   (a∈({p}:Set ℝ²)↔b∈({p}:Set ℝ²)):=by
  intro a ha b hb hab
  constructor
  ·intro h
   rw[Set.mem_singleton_iff] at h
   rw[h] at hab
   exact absurd hab (hpd b hb)
  ·intro h
   rw[Set.mem_singleton_iff] at h
   rw[h,dist_comm] at hab
   exact absurd hab (hpd a ha)
 obtain ⟨q,hq,hpq⟩:=hpu
 have hqp:q∉({p}:Set ℝ²):=by
  intro h
  rw[Set.mem_singleton_iff] at h
  rw[h,dist_self] at hpq
  norm_num at hpq
 obtain ⟨a,ha,b,hb,hab,haS,hbS,hn4⟩:=exCUP hA {p} hS
  ⟨p,hp,q,hq,hpq,Set.mem_singleton p,hqp⟩ w hw
 rw[Set.mem_singleton_iff] at haS
 rw[haS] at hab hn4
 refine ⟨b,hb,hab,?_⟩
 have h2:⟪b-p,w⟫_ℝ=-⟪p-b,w⟫_ℝ:=by
  rw[←inner_neg_left,neg_sub]
 linarith
lemma exP {u:ℝ²} (hu:u≠0):∃w:ℝ²,w≠0∧⟪u,w⟫_ℝ=0:=by
 refine ⟨WithLp.toLp 2 ![-u 1,u 0],fun h=>hu ?_,?_⟩
 ·have h0:-u 1=0:=by simpa using congrArg (fun x:ℝ²=> x 0) h
  have h1:u 0=0:=by simpa using congrArg (fun x:ℝ²=> x 1) h
  ext i
  fin_cases i
  ·simpa using h1
  ·simpa using h0
 ·rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp[dotProduct,Fin.sum_univ_two,mul_comm]
end E99.ContactMinimal
end
section
namespace E99.StrictStress
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
theorem farkas {ι V:Type*} [AddCommGroup V] [Module ℝ V] (s:Finset ι)
  (a:ι→ V →ₗ[ℝ] ℝ) (b:V →ₗ[ℝ] ℝ)
  (h:∀v:V,(∀e∈s,0≤ a e v)→0≤ b v):
  ∃c:ι→ℝ,(∀e∈s,0≤ c e)∧∀v:V,b v=∑e∈s,c e*a e v:=by
 classical
 induction s using Finset.induction_on generalizing a b with
 | empty =>
  refine ⟨fun _=>0,fun _ _=>le_rfl,fun v=>?_⟩
  have h1:=h v (by simp)
  have h2:=h (-v) (by simp)
  rw[map_neg] at h2
  rw[Finset.sum_empty]
  linarith
 | insert i t hi ih =>
  by_cases hc6:∀v:V,(∀e∈t,0≤ a e v)→0≤ b v
  ·obtain ⟨c,hc0,hc⟩:=ih a b hc6
   refine ⟨fun e=>if e=i then 0 else c e,fun e he=>?_,fun v=>?_⟩
   ·by_cases hei:e=i
    ·simp [hei]
    ·simp only [if_neg hei]
     exact hc0 e ((Finset.mem_insert.mp he).resolve_left hei)
   ·rw [sum_insert hi]
    dsimp only
    rw[if_pos rfl,zero_mul,zero_add,hc v]
    refine sum_congr rfl fun e he=>?_
    rw[if_neg (fun h':e=i=>hi (h' ▸ he))]
  ·obtain ⟨x,hx,hbx⟩:∃x:V,(∀e∈t,0≤ a e x)∧b x<0:=by
    by_contra hne
    exact hc6 fun v hv=>by
     by_contra hb
     exact hne ⟨v,hv,not_le.mp hb⟩
   have hα:a i x<0:=by
    by_contra hcon
    have:=h x ((Finset.forall_mem_insert _ _ _).mpr ⟨not_lt.mp hcon,hx⟩)
    linarith
   have hα0:a i x≠0:=ne_of_lt hα
   have hr4:∀v:V,(∀e∈t,0≤(a e-(a e x/a i x)•a i) v) →
     0≤(b-(b x/a i x)•a i) v:=by
    intro v hv
    have hy:∀e∈insert i t,0≤ a e (v-(a i v/a i x)•x):=by
     refine (Finset.forall_mem_insert _ _ _).mpr ⟨?_,fun e he=>?_⟩
     ·have h0:a i (v-(a i v/a i x)•x)=0:=by
       rw[map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hα0,sub_self]
      exact le_of_eq h0.symm
     ·have h1:=hv e he
      rw[LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h1
      rw[map_sub,map_smul,smul_eq_mul]
      have e1:a e v-a i v/a i x*a e x=a e v-a e x/a i x*a i v:=by ring
      rw[e1]
      exact h1
    have key:=h _ hy
    rw[map_sub,map_smul,smul_eq_mul] at key
    rw[LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    have e2:b v-b x/a i x*a i v=b v-a i v/a i x*b x:=by ring
    rw[e2]
    exact key
   obtain ⟨c,hc0,hc⟩:=ih _ _ hr4
   refine ⟨fun e=>if e=i then (b x-∑f∈t,c f*a f x)/a i x else c e,
    fun e he=>?_,fun v=>?_⟩
   ·by_cases hei:e=i
    ·simp only [if_pos hei]
     refine div_nonneg_of_nonpos ?_ (le_of_lt hα)
     have:0≤∑f∈t,c f*a f x:=
      sum_nonneg fun f hf=>mul_nonneg (hc0 f hf) (hx f hf)
     linarith
    ·simp only [if_neg hei]
     exact hc0 e ((Finset.mem_insert.mp he).resolve_left hei)
   ·have hv:=hc v
    simp only[LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hv
    have e1:∑e∈t,c e*(a e v-a e x/a i x*a i v)
      = ∑e∈t,c e*a e v-(∑e∈t,c e*a e x)/a i x*a i v:=by
     rw[Finset.sum_div,sum_mul,←sum_sub_distrib]
     refine sum_congr rfl fun e _=>?_
     ring
    rw[e1] at hv
    rw[sum_insert hi]
    dsimp only
    rw[if_pos rfl]
    have e3:∑e∈t,(if e=i then (b x-∑f∈t,c f*a f x)/a i x else c e)*a e v
      = ∑e∈t,c e*a e v:=by
     refine sum_congr rfl fun e he=>?_
     rw[if_neg (fun h':e=i=>hi (h' ▸ he))]
    rw[e3]
    linear_combination hv
theorem stP {ι V:Type*} [AddCommGroup V] [Module ℝ V] (s:Finset ι)
  (a:ι→ V →ₗ[ℝ] ℝ)
  (h:∀v:V,(∀e∈s,0≤ a e v)→∀e∈s,a e v=0):
  ∃μ:ι→ℝ,(∀e∈s,0<μ e)∧∀v:V,∑e∈s,μ e*a e v=0:=by
 classical
 have key:∀e∈s,∃c:ι→ℝ,(∀f∈s,0≤ c f) ∧
   ∀v:V,-(a e v)=∑f∈s,c f*a f v:=by
  intro e he
  obtain ⟨c,hc0,hc⟩:=farkas s a (-(a e)) (fun v hv=>by
   rw[LinearMap.neg_apply,h v hv e he,neg_zero])
  exact ⟨c,hc0,fun v=>by rw [←hc v,LinearMap.neg_apply]⟩
 choose! c hc0 hc using key
 refine ⟨fun f=>1+∑e∈s,c e f,fun f hf=>?_,fun v=>?_⟩
 ·have:0≤∑e∈s,c e f:=sum_nonneg fun e he=>hc0 e he f hf
  linarith
 ·have h1:∑f∈s,(1+∑e∈s,c e f)*a f v
    = ∑f∈s,a f v+∑e∈s,∑f∈s,c e f*a f v:=by
   rw[sum_comm,←sum_add_distrib]
   refine sum_congr rfl fun f _=>?_
   rw[add_mul,one_mul,sum_mul]
  have h2:∑e∈s,∑f∈s,c e f*a f v=∑e∈s,-(a e v):=
   sum_congr rfl fun e he=>(hc e he v).symm
  rw[h1,h2,sum_neg_distrib,add_neg_cancel]
open E99.ContactMinimal
noncomputable def edF (p q:ℝ²):(ℝ²→ℝ²) →ₗ[ℝ] ℝ where
 toFun v:=⟪p-q,v p-v q⟫_ℝ
 map_add' v w:=by
  rw[Pi.add_apply,Pi.add_apply,add_sub_add_comm,ipAddR]
 map_smul' c v:=by
  rw[Pi.smul_apply,Pi.smul_apply,←smul_sub,real_inner_smul_right,RingHom.id_apply,
   smul_eq_mul]
lemma edFA (p q:ℝ²) (v:ℝ²→ℝ²):edF p q v=⟪p-q,v p-v q⟫_ℝ:=rfl
lemma edFS (p q:ℝ²) (v:ℝ²→ℝ²):edF q p v=edF p q v:=by
 rw[edFA,edFA,←neg_sub p q,←neg_sub (v p) (v q),inner_neg_neg]
theorem fiLOC {ι V V':Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s:Finset ι)
  (a:ι→ V →ₗ[ℝ] ℝ) (g:V →ₗ[ℝ] V')
  (hg:∀v:V,(∀e∈s,a e v=0)→ g v=0→ v=0):
  Module.finrank ℝ V≤ Module.finrank ℝ V'+s.card:=by
 have hi8:Function.Injective ((LinearMap.pi fun e:↥s=> a e.1).prod g):=by
  refine (injective_iff_map_eq_zero _).mpr fun v hv=>?_
  have h1:(LinearMap.pi fun e:↥s=> a e.1) v=0:=congrArg Prod.fst hv
  exact hg v (fun e he=>congrFun h1 ⟨e,he⟩) (congrArg Prod.snd hv)
 have h1:=LinearMap.finrank_le_finrank_of_injective hi8
 rw[Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h1
 omega
lemma fiFP (ι:Type*) [Finite ι]:
  Module.finrank ℝ (ι→ℝ²)=2*Nat.card ι:=by
 have:=Fintype.ofFinite ι
 rw[Module.finrank_pi_fintype ℝ,sum_const,Finset.card_univ,smul_eq_mul,
  finrank_euclideanSpace_fin,Nat.card_eq_fintype_card,mul_comm]
lemma exE {ι M:Type*} [AddCommGroup M] [Module ℝ M] (S:Finset ℝ²)
  (c:S→ι):
  ∃L:(ι→ M) →ₗ[ℝ] (ℝ²→ M),
   (∀(w:ι→ M) (p:ℝ²) (hp:p∈S),L w p=w (c ⟨p,hp⟩)) ∧
   ∀(w:ι→ M) (p:ℝ²),p∉S→ L w p=0:=by
 classical
 exact ⟨{ toFun:=fun w p=>if h:p∈S then w (c ⟨p,h⟩) else 0,map_add':=fun w w'=>funext fun p=>by by_cases h:p∈S<;>simp [h],map_smul':=fun a w=>funext fun p=>by by_cases h:p∈S<;>simp [h] },
  fun w p hp=>dif_pos hp,fun w p hp=>dif_neg hp⟩
theorem exDPO {n:ℕ} {A S:Finset ℝ²} (hA:IsContactMinimal n A)
  (hSA:S⊆A) (hS:∀p∈S,∀q∈A,dist p q=1→ q∈S)
  (hne:∃p∈S,∃q∈S,dist p q=1):
  ∃p∈S,∃q∈A,dist p q=diam (A:Set ℝ²):=by
 classical
 by_contra hcon
 obtain ⟨p₀,hp₀,q₀,hq₀,hpq₀⟩:=hne
 have hi3:∀p∈A,∀q∈A,dist p q=1→(p∈S↔q∈S):=fun p hp q hq h =>
  ⟨fun hpS=>hS p hpS q hq h,fun hqS=>hS q hqS p hp ((dist_comm q p).trans h)⟩
 have h1:(if p₀∈S then p₀ else 0)=(if q₀∈S then q₀ else 0):=
  perturbation hA (fun p=>if p∈S then p else 0)
   (fun p hp q hq hpq=>by
    show 0≤⟪p-q,(if p∈S then p else 0)-(if q∈S then q else 0)⟫_ℝ
    by_cases hpS:p∈S
    ·rw [if_pos hpS,if_pos ((hi3 p hp q hq hpq).mp hpS)]
     exact real_inner_self_nonneg
    ·have hqS:q∉S:=fun hqS=>hpS ((hi3 p hp q hq hpq).mpr hqS)
     have h0:⟪p-q,(0:ℝ²)-0⟫_ℝ=0:=by rw [sub_zero,inner_zero_right]
     rw[if_neg hpS,if_neg hqS]
     exact le_of_eq h0.symm)
   (fun p hp q hq hpq=>by
    have hpS:p∉S:=fun hpS=>hcon ⟨p,hpS,q,hq,hpq⟩
    have hqS:q∉S:=fun hqS=>hcon ⟨q,hqS,p,hp,(dist_comm q p).trans hpq⟩
    show (if p∈S then p else 0)=(if q∈S then q else 0)
    rw[if_neg hpS,if_neg hqS])
   p₀ (hSA hp₀) q₀ (hSA hq₀) hpq₀
 rw[if_pos hp₀,if_pos hq₀] at h1
 rw[h1,dist_self] at hpq₀
 exact zero_ne_one hpq₀
lemma inPOD {A:Finset ℝ²} (hd:0< diam (A:Set ℝ²)) {p b r:ℝ²}
  (hb:b∈A) (hr:r∈A) (hpb:dist p b=diam (A:Set ℝ²))
  (hpr:dist p r=diam (A:Set ℝ²)):0<⟪b-p,r-p⟫_ℝ:=by
 have h1:‖b-p‖=diam (A:Set ℝ²):=by
  rw[←distN,dist_comm]
  exact hpb
 have h2:‖r-p‖=diam (A:Set ℝ²):=by
  rw[←distN,dist_comm]
  exact hpr
 have h3:‖(b-p)-(r-p)‖≤ diam (A:Set ℝ²):=by
  rw[sub_sub_sub_cancel_right,←distN]
  exact dist_le_diam_of_mem A.finite_toSet.isBounded hb hr
 have h4:=norm_sub_sq_real (b-p) (r-p)
 rw[h1,h2] at h4
 have h5:‖(b-p)-(r-p)‖^2≤ diam (A:Set ℝ²)^2:=
  pow_le_pow_left₀ (normNN _) h3 2
 have h6:0< diam (A:Set ℝ²)^2:=pow_pos hd 2
 linarith
theorem exUNO2 {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  {p q:ℝ²} (hp:p∈A) (hq:q∈A) (hpq:dist p q=diam (A:Set ℝ²)):
  ∃r∈A,dist p r=1:=by
 classical
 by_contra hno
 have hno':∀r∈A,dist p r≠1:=fun r hr h=>hno ⟨r,hr,h⟩
 have hd:0< diam (A:Set ℝ²):=lt_of_lt_of_le zero_lt_one (onLD hA.1.2.1)
 have hne:∀b:ℝ²,dist p b=diam (A:Set ℝ²)→ b≠p:=by
  intro b hb hbp
  rw[hbp,dist_self] at hb
  exact hd.ne hb
 obtain ⟨v,hv⟩:∃v:ℝ²→ℝ²,v=fun x=>if x=p then q-p else 0:=⟨_,rfl⟩
 have hvp:v p=q-p:=by
  rw[hv]
  exact if_pos rfl
 have hvn:∀x,x≠p→ v x=0:=fun x hx=>by
  rw[hv]
  exact if_neg hx
 have hu4:∀a∈A,∀b∈A,dist a b=1→0≤⟪a-b,v a-v b⟫_ℝ:=by
  intro a ha b hb hab
  have hap:a≠p:=fun h=>hno' b hb (by rw [←h];exact hab)
  have hbp:b≠p:=fun h=>hno' a ha (by rw [←h,dist_comm];exact hab)
  simp only[hvn a hap,hvn b hbp,sub_zero,inner_zero_right,le_refl]
 have hd9:∀a∈A,∀b∈A,dist a b=diam (A:Set ℝ²) →
   v a=v b∨⟪a-b,v a-v b⟫_ℝ<0:=by
  intro a ha b hb hab
  by_cases hap:a=p
  ·rw [hap] at hab ⊢
   have h:=inPOD hd hb hq hab hpq
   right
   rw[hvp,hvn b (hne b hab),sub_zero,←neg_sub b p,inner_neg_left]
   linarith
  ·by_cases hbp:b=p
   ·rw [hbp] at hab ⊢
    have h:=inPOD hd ha hq ((dist_comm _ _).trans hab) hpq
    right
    rw[hvn a hap,hvp,zero_sub,inner_neg_right]
    linarith
   ·left
    rw[hvn a hap,hvn b hbp]
 have key:=(peS hA v hu4 hd9).2 p hp q hq hpq
 rw[hvp,hvn q (hne q hpq)] at key
 exact hne q hpq (sub_eq_zero.mp key)
end E99.StrictStress
end
section
/-
Every declaration of this file is copied, with the changes named below, from
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean, Erdos99Proof/Core02.lean and Erdos99Proof/Core03.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: cut down to 72 declarations; converted from Lean 4.35.0-rc2 with the module system to
Lean 4.33.1 without it; namespace, module name and import lines changed. The comment
below the first lines of the file gives the details.
-/
/-
# Erdős Problem 99: the release direction of a set whose unit graph is not connected

Assembled by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

Every declaration of this file is the work of Naveen Stewart. The 72 declarations are copied
from his Lean development Erdos-99-Partial (repository Naveen18888/Erdos-99-Partial, commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0), files Erdos99Proof/Core01.lean,
Erdos99Proof/Core02.lean and Erdos99Proof/Core03.lean. They are exactly the declarations of
these files that the theorem `exists_release_C` (Core03.lean, line 1194) depends on; the list
was taken from the dependency data of experiment E-01 (the files archive of experiment E-01).

Changes made to the text: the declarations were cut out of their files in the order of the
files; the namespaces `Erdos99` and `EstablishedExternalResults` of the original were replaced
by the one namespace `E99.Release`; the visibility keywords of the module system at the head of
the sections were removed. No statement and no proof was changed.
-/
namespace E99.Release
section EstablishedExternalResults
open scoped BigOperators Real
open Set Metric Complex
noncomputable section
open Classical
section Winding
def wiS (x:ℂ):List ℂ→ℝ
 | u :: v :: l=>arg ((v-x)/(u-x))+wiS x (v :: l)
 | _=>0
def polyline:List ℂ→ Set ℂ
 | u :: v :: l=>segment ℝ u v∪polyline (v :: l)
 | [u]=>{u}
 | []=>∅
lemma heM (u:ℂ) (l:List ℂ):u∈polyline (u :: l):=by
 cases l with
 | nil=>simp [polyline]
 | cons v l=>exact Or.inl (left_mem_segment ℝ u v)
def unD (x z:ℂ):ℂ:=(z-x)/(‖z-x‖:ℂ)
lemma exWS (x:ℂ):∀(u:ℂ) (l:List ℂ),x∉polyline (u :: l) →
  cexp (wiS x (u :: l)*I)*unD x u=unD x ((u :: l).getLast (by simp))
 | u,[],_=>by simp [wiS]
 | u,v :: l,h=>by
  have hu:u-x≠0:=by
   intro h0;apply h;left;rw [sub_eq_zero.mp h0];exact left_mem_segment ℝ x v
  have hv:v-x≠0:=by
   intro h0;apply h;left;rw [sub_eq_zero.mp h0];exact right_mem_segment ℝ u x
  have ih:=exWS x v l (fun h'=> h (Or.inr h'))
  have key:cexp (arg ((v-x)/(u-x))*I)*unD x u=unD x v:=by
   have hq:=norm_mul_exp_arg_mul_I ((v-x)/(u-x))
   have hn:(‖(v-x)/(u-x)‖:ℂ)≠0:=by
    rw[ofReal_ne_zero,norm_ne_zero_iff];exact div_ne_zero hv hu
   have he:cexp (↑(arg ((v-x)/(u-x)))*I) =
     (v-x)/(u-x)/‖(v-x)/(u-x)‖:=by
    rw[eq_div_iff hn,mul_comm];exact hq
   rw[he]
   simp only[unD,norm_div]
   have h1:(‖u-x‖:ℂ)≠0:=by rw [ofReal_ne_zero,norm_ne_zero_iff];exact hu
   have h2:(‖v-x‖:ℂ)≠0:=by rw [ofReal_ne_zero,norm_ne_zero_iff];exact hv
   push_cast
   field_simp
  rw[List.getLast_cons_cons,←ih]
  simp only[wiS]
  rw[ofReal_add,add_mul,Complex.exp_add,mul_comm (cexp _) (cexp _),mul_assoc,key]
lemma wiSMI (x u:ℂ) (l:List ℂ) (hx:x∉polyline (u :: l))
  (hc:(u :: l).getLast (by simp)=u):∃n:ℤ,wiS x (u :: l)=2*π*n:=by
 have h:=exWS x u l hx
 rw[hc] at h
 have hu:u-x≠0:=by
  intro h0;apply hx;rw [sub_eq_zero.mp h0];exact heM _ _
 have hd:unD x u≠0:=by
  rw[unD];refine div_ne_zero hu ?_
  rw[ofReal_ne_zero,norm_ne_zero_iff];exact hu
 have h1:cexp (wiS x (u :: l)*I)=1:=
  mul_right_cancel₀ hd (h.trans (one_mul _).symm)
 obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp h1
 refine ⟨n,?_⟩
 have:((wiS x (u :: l):ℝ):ℂ)=((2*π*n:ℝ):ℂ):=by
  have hI:(I:ℂ)≠0:=I_ne_zero
  apply mul_right_cancel₀ hI
  rw[hn];push_cast;ring
 exact_mod_cast this
lemma meSPO {u v x:ℂ} (h:x∉segment ℝ u v):
  (v-x)/(u-x)∈slitPlane:=by
 have hu:u-x≠0:=by
  intro h0;apply h;rw [sub_eq_zero.mp h0];exact left_mem_segment ℝ x v
 by_contra hq
 rw[mem_slitPlane_iff] at hq
 push_neg at hq
 obtain ⟨hre,him⟩:=hq
 set q:=(v-x)/(u-x) with hqdef
 have hqr:q=((q.re:ℝ):ℂ):=by apply Complex.ext<;>simp [him]
 have hvx:v-x=q*(u-x):=by rw [hqdef];field_simp
 set s:=-q.re with hs
 have hs0:0≤ s:=by linarith
 apply h
 rw[segment_eq_image]
 refine ⟨1/(1+s),⟨by positivity,?_⟩,?_⟩
 ·rw [div_le_one (by positivity)];linarith
 ·have h1s:(1+(s:ℂ))≠0:=by
   have:(0:ℝ)<1+s:=by linarith
   exact_mod_cast this.ne'
  rw[hqr] at hvx
  have hv:v=x+(-(s:ℂ))*(u-x):=by
   rw[hs];push_cast;linear_combination hvx
  simp only[Complex.real_smul]
  rw[hv]
  push_cast
  field_simp
  ring
lemma coAWS (x:ℂ):∀(u:ℂ) (l:List ℂ),x∉polyline (u :: l) →
  ContinuousAt (fun y=>wiS y (u :: l)) x
 | u,[],_=>by simp only [wiS];exact continuousAt_const
 | u,v :: l,h=>by
  have hu:u-x≠0:=by
   intro h0;apply h;left;rw [sub_eq_zero.mp h0];exact left_mem_segment ℝ x v
  have ih:=coAWS x v l (fun h'=> h (Or.inr h'))
  simp only[wiS]
  refine ContinuousAt.add ?_ ih
  exact ContinuousAt.comp (g:=arg) (f:=fun y=>(v-y)/(u-y))
   (continuousAt_arg (meSPO (fun h'=> h (Or.inl h'))))
   ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) hu)
lemma wiSEO {C:Set ℂ} (hC:IsPreconnected C) (u:ℂ) (l:List ℂ)
  (hc:(u :: l).getLast (by simp)=u) (hCp:∀y∈C,y∉polyline (u :: l))
  {y z:ℂ} (hy:y∈C) (hz:z∈C):wiS y (u :: l)=wiS z (u :: l):=by
 have hd:IsDiscrete (range ((↑):ℤ→ℝ)):=
  IsEmbedding.isDiscrete_range Int.isClosedEmbedding_coe_real.isEmbedding.isInducing
 have hc20:ContinuousOn (fun w=>wiS w (u :: l)/(2*π)) C:=by
  intro w hw
  exact ((coAWS w u l (hCp w hw)).div_const _).continuousWithinAt
 have hm2:MapsTo (fun w=>wiS w (u :: l)/(2*π)) C (range ((↑):ℤ→ℝ)):=by
  intro w hw
  obtain ⟨n,hn⟩:=wiSMI w u l (hCp w hw) hc
  refine ⟨n,?_⟩
  simp only[hn]
  field_simp
 have:=hC.constant_of_mapsTo hd hc20 hm2 hy hz
 have hpi:(2*π)≠0:=by positivity
 field_simp at this
 exact this
end Winding
section Sides
def wc (a b z:ℂ):ℂ:=(z-a)/(b-a)
variable {a b:ℂ}
lemma eqP (hab:a≠b) (z:ℂ):z=a+(b-a)*wc a b z:=by
 have:b-a≠0:=sub_ne_zero.mpr hab.symm
 simp only[wc];field_simp;ring
lemma wcS (z p:ℂ):wc a b z-wc a b p=(z-p)/(b-a):=by
 simp only[wc];ring
lemma noWS (hab:a≠b) (z p:ℂ):
  ‖wc a b z-wc a b p‖*‖b-a‖=dist z p:=by
 have:b-a≠0:=sub_ne_zero.mpr hab.symm
 rw[wcS,norm_div,distN,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr this)]
end Sides
section Cutting
variable {a b:ℂ}
lemma diPE (hab:a≠b) {w:ℂ} (hw:w≠0):
  (b-(a+(b-a)*w))/(a-(a+(b-a)*w))=(w-1)/w:=by
 have hba:b-a≠0:=sub_ne_zero.mpr hab.symm
 rw[div_eq_div_iff (by
  intro h;apply hw
  have:(b-a)*w=0:=by linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left hba) hw]
 ring
end Cutting
end
end EstablishedExternalResults
section PlaneFaces
open scoped BigOperators Real
open Set Metric Complex
noncomputable section
open Classical
section UnitGraph
lemma seID {X:Finset ℂ} (hX:∀x∈X,∀y∈X,x≠y→1≤ dist x y)
  {a b c d:ℂ} (ha:a∈X) (hb:b∈X) (hc:c∈X) (hd:d∈X)
  (hab:dist a b=1) (hcd:dist c d=1)
  (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) {p:ℂ}
  (hp1:p∈segment ℝ a b) (hp2:p∈segment ℝ c d):False:=by
 have e1:=dist_add_dist_of_mem_segment hp1
 have e2:=dist_add_dist_of_mem_segment hp2
 rw[dist_comm c p] at e2
 have h1:=hX a ha c hc hac
 have h2:=hX a ha d hd had
 have h3:=hX b hb c hc hbc
 have h4:=hX b hb d hd hbd
 have t1:=dist_triangle a p c
 have t2:=dist_triangle a p d
 have t3:=dist_triangle b p c
 have t4:=dist_triangle b p d
 rw[dist_comm b p] at t3 t4
 have s1:dist a p=1/2:=by linarith
 have s2:dist p b=1/2:=by linarith
 have s3:dist p c=1/2:=by linarith
 have hpb:p-a=b-p:=by
  have hr:SameRay ℝ (p-a) (b-p):=by
   rw[sameRay_iff_norm_add]
   simp only[sub_add_sub_cancel',←distN]
   rw[dist_comm p a,dist_comm b p,dist_comm b a];linarith
  exact hr.eq_of_norm_eq
   (by rw [←distN,←distN,dist_comm p a,dist_comm b p];linarith)
 have hpc:p-a=c-p:=by
  have hr:SameRay ℝ (p-a) (c-p):=by
   rw[sameRay_iff_norm_add]
   simp only[sub_add_sub_cancel',←distN]
   rw[dist_comm p a,dist_comm c p,dist_comm c a];linarith
  exact hr.eq_of_norm_eq
   (by rw [←distN,←distN,dist_comm p a,dist_comm c p];linarith)
 exact hbc (by rw [hpb] at hpc;linear_combination hpc)
end UnitGraph
end
end PlaneFaces
section Winding
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
lemma arDOR {z w:ℂ} (hz:0< z.re) (hw:0< w.re):
  arg (w/z)=arg w-arg z:=by
 have hz0:z≠0:=by rintro rfl;simp at hz
 have hw0:w≠0:=by rintro rfl;simp at hw
 have h1:=abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
 have h2:=abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
 have hz8:arg z≠π:=by
  intro h;rw [h,abs_of_pos Real.pi_pos] at h1;linarith [Real.pi_pos]
 rw[div_eq_mul_inv,(arg_mul_eq_add_arg_iff hw0 (inv_ne_zero hz0)).2,arg_inv,if_neg hz8]
 ·ring
 ·rw [arg_inv,if_neg hz8]
  rw[abs_lt] at h1 h2
  constructor<;>linarith
lemma wiSEO2 {x ω:ℂ}:∀(u:ℂ) (l:List ℂ),
  (∀v∈u :: l,0<((v-x)*conj ω).re) →
  wiS x (u :: l)=arg (((u :: l).getLast (by simp)-x)*conj ω)-arg ((u-x)*conj ω)
 | u,[],_=>by simp [wiS]
 | u,v :: l,h=>by
  have ih:=wiSEO2 v l (fun y hy=> h y (List.mem_cons_of_mem _ hy))
  have hu:=h u (by simp)
  have hv:=h v (by simp)
  have hω:conj ω≠0:=by rintro h0;rw [h0,mul_zero] at hu;simp at hu
  have hq:(v-x)/(u-x)=((v-x)*conj ω)/((u-x)*conj ω):=by
   rw[mul_div_mul_right _ _ hω]
  simp only[wiS]
  rw[ih,hq,arDOR hu hv,List.getLast_cons_cons]
  ring
lemma wiSEZ {x ω:ℂ} (u:ℂ) (l:List ℂ)
  (hc:(u :: l).getLast (by simp)=u) (h:∀v∈u :: l,0<((v-x)*conj ω).re):
  wiS x (u :: l)=0:=by
 rw[wiSEO2 u l h,hc,sub_self]
lemma reIQ (w:ℂ):
  ((w-1)/w).re=(w.re^2-w.re+w.im^2)/normSq w ∧
   ((w-1)/w).im=w.im/normSq w:=by
 rw[div_re,div_im]
 simp only[sub_re,one_re,sub_im,one_im,sub_zero]
 constructor<;>ring
lemma reIA {w:ℂ} (hw:‖w-1/2‖<1/2):w.re^2-w.re+w.im^2<0:=by
 have h:=(sq_lt_sq₀ (normNN _) (by norm_num)).2 hw
 rw[←normSq_eq_norm_sq,normSq_apply] at h
 simp only[sub_re,sub_im] at h
 norm_num at h
 nlinarith
lemma noSPO {w:ℂ} (hw:‖w-1/2‖<1/2):0< normSq w:=by
 rw[normSq_pos]
 rintro rfl
 norm_num at hw
lemma arQG {w:ℂ} (hw:‖w-1/2‖<1/2) (him:0< w.im):
  π/2< arg ((w-1)/w):=by
 obtain ⟨hre,hi⟩:=reIQ w
 have hn:=noSPO hw
 have h1:((w-1)/w).re<0:=by rw [hre];exact div_neg_of_neg_of_pos (reIA hw) hn
 have h2:0<((w-1)/w).im:=by rw [hi];exact div_pos him hn
 have h3:¬|arg ((w-1)/w)| ≤π/2:=by rw [abs_arg_le_pi_div_two_iff];linarith
 rw[abs_of_nonneg (arg_nonneg_iff.2 h2.le)] at h3
 linarith
lemma arQL {w:ℂ} (hw:‖w-1/2‖<1/2) (him:w.im<0):
  arg ((w-1)/w)< -(π/2):=by
 obtain ⟨hre,hi⟩:=reIQ w
 have hn:=noSPO hw
 have h1:((w-1)/w).re<0:=by rw [hre];exact div_neg_of_neg_of_pos (reIA hw) hn
 have h2:((w-1)/w).im<0:=by rw [hi];exact div_neg_of_neg_of_pos him hn
 have h3:¬|arg ((w-1)/w)| ≤π/2:=by rw [abs_arg_le_pi_div_two_iff];linarith
 rw[abs_of_neg (arg_neg_iff.2 h2)] at h3
 linarith
lemma wiSJ {a b:ℂ} (hab:a≠b) (l:List ℂ)
  (hm:(a+b)/2∉polyline (b :: l)):
  ∃r>0,∀x y:ℂ,dist x ((a+b)/2)< r→ dist y ((a+b)/2)< r →
   0<(wc a b x).im→(wc a b y).im<0→ wiS x (a :: b :: l)≠wiS y (a :: b :: l):=by
 set m:=(a+b)/2 with hmdef
 have hgc:=coAWS m b l hm
 obtain ⟨δ,hδ,hδg⟩:=Metric.continuousAt_iff.mp hgc (π/2) (by positivity)
 have hba:0<‖b-a‖:=normPos.mpr (sub_ne_zero.mpr hab.symm)
 have hwm:wc a b m=1/2:=by
  have:b-a≠0:=sub_ne_zero.mpr hab.symm
  simp only[wc,hmdef];field_simp;ring
 refine ⟨min δ (‖b-a‖/2),lt_min hδ (by positivity),?_⟩
 have key:∀x:ℂ,dist x m< min δ (‖b-a‖/2) →
   ‖wc a b x-1/2‖<1/2∧wiS x (a :: b :: l) =
    arg ((wc a b x-1)/wc a b x)+wiS x (b :: l) ∧
    |wiS x (b :: l)-wiS m (b :: l)|<π/2:=by
  intro x hx
  have hx1:=hx.trans_le (min_le_left _ _)
  have hx2:=hx.trans_le (min_le_right _ _)
  have hn:=noWS hab x m
  rw[hwm] at hn
  have hw:‖wc a b x-1/2‖<1/2:=by
   by_contra hc;push_neg at hc
   have:‖b-a‖/2≤ dist x m:=by rw [←hn];nlinarith
   linarith
  refine ⟨hw,?_,?_⟩
  ·have hw0:wc a b x≠0:=by rintro h0;rw [h0] at hw;norm_num at hw
   simp only[wiS]
   congr 2
   conv_lhs=>rw [eqP hab x]
   exact diPE hab hw0
  ·have:=hδg hx1
   rwa [Real.dist_eq] at this
 intro x y hx hy hxi hyi heq
 obtain ⟨hwx,ex,gx⟩:=key x hx
 obtain ⟨hwy,ey,gy⟩:=key y hy
 have h1:=arQG hwx hxi
 have h2:=arQL hwy hyi
 rw[ex,ey] at heq
 rw[abs_lt] at gx gy
 linarith
lemma isPP:∀(u:ℂ) (l:List ℂ),IsPreconnected (polyline (u :: l))
 | u,[]=>by simp only [polyline];exact isPreconnected_singleton
 | u,v :: l=>by
  simp only[polyline]
  exact IsPreconnected.union v (right_mem_segment ℝ u v) (heM v l)
   (convex_segment u v).isPreconnected (isPP v l)
end
end Winding
section Crux
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
def ccr (u v:ℂ):ℝ:=(conj u*v).im
lemma crE (u v:ℂ):ccr u v=u.re*v.im-u.im*v.re:=by
 simp[ccr];ring
lemma seP {x y z:ℂ} (hz:z∈segment ℝ x y):
  ∃s:ℝ,0≤ s∧s≤1∧z=x+(s:ℂ)*(y-x):=by
 rw[segment_eq_image'] at hz
 obtain ⟨s,⟨hs0,hs1⟩,rfl⟩:=hz
 exact ⟨s,hs0,hs1,by simp only [Complex.real_smul]⟩
lemma mePOM:∀(u:ℂ) (l:List ℂ) (z:ℂ),z∈u :: l→ z∈polyline (u :: l)
 | u,[],z,hz=>by simp only [List.mem_singleton] at hz;subst hz;simp [polyline]
 | u,v :: l,z,hz=>by
  rcases List.mem_cons.1 hz with rfl | hz
  ·exact heM _ _
  ·exact Or.inr (mePOM v l z hz)
lemma geLMP (u:ℂ) (l:List ℂ):
  (u :: l).getLast (by simp)∈polyline (u :: l):=
 mePOM u l _ (List.getLast_mem _)
lemma mePOC {R:ℂ→ℂ→ Prop}:∀(u:ℂ) (l:List ℂ),(u :: l).IsChain R →
  ∀z∈polyline (u :: l),(l=[]∧z=u)∨∃x y,R x y∧z∈segment ℝ x y
 | u,[],_,z,hz=>by simp only [polyline,mem_singleton_iff] at hz;exact Or.inl ⟨rfl,hz⟩
 | u,v :: l,hc,z,hz=>by
  rw[List.isChain_cons_cons] at hc
  rcases hz with hz | hz
  ·exact Or.inr ⟨u,v,hc.1,hz⟩
  ·rcases mePOC v l hc.2 z hz with ⟨rfl,rfl⟩ | h
   ·exact Or.inr ⟨u,z,hc.1,right_mem_segment ℝ u z⟩
   ·exact Or.inr h
lemma isCSS:∀(u:ℂ) (l:List ℂ),
  (u :: l).IsChain (fun x y=>segment ℝ x y⊆polyline (u :: l))
 | u,[]=>List.isChain_singleton _
 | u,v :: l=>by
  rw[List.isChain_cons_cons]
  refine ⟨fun z hz=>Or.inl hz,?_⟩
  exact (isCSS v l).imp fun x y h=> h.trans fun z hz=>Or.inr hz
lemma isCAM {α:Type*} {R:α→α→ Prop}:∀{l:List α},l.IsChain R →
  l.IsChain (fun x y=> R x y∧x∈l∧y∈l)
 | [],_=>List.isChain_nil
 | [a],_=>List.isChain_singleton a
 | a :: b :: l,h=>by
  rw[List.isChain_cons_cons] at h ⊢
  refine ⟨⟨h.1,by simp,by simp⟩,?_⟩
  exact (isCAM h.2).imp fun x y hxy =>
   ⟨hxy.1,List.mem_cons_of_mem _ hxy.2.1,List.mem_cons_of_mem _ hxy.2.2⟩
lemma poCN {Y:Finset ℂ} {c g:ℂ} (hY:∀y∈Y,0≤ ccr c (y-g)):
  ∀(u:ℂ) (l:List ℂ),(∀v∈u :: l,v∈Y)→∀z∈polyline (u :: l),0≤ ccr c (z-g)
 | u,[],hv,z,hz=>by
  simp only[polyline,mem_singleton_iff] at hz;subst hz;exact hY z (hv z (by simp))
 | u,v :: l,hv,z,hz=>by
  rcases hz with hz | hz
  ·obtain ⟨s,hs0,hs1,rfl⟩:=seP hz
   have h1:=hY u (hv u (by simp))
   have h2:=hY v (hv v (by simp))
   have e:ccr c (u+(s:ℂ)*(v-u)-g)=(1-s)*ccr c (u-g)+s*ccr c (v-g):=by
    simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
    ring
   rw[e];nlinarith
  ·exact poCN hY v l (fun w hw=>hv w (List.mem_cons_of_mem _ hw)) z hz
lemma poRN {Y:Finset ℂ} {c g:ℂ} (hY:∀y∈Y,(conj c*(y-g)).re≤0):
  ∀(u:ℂ) (l:List ℂ),(∀v∈u :: l,v∈Y)→∀z∈polyline (u :: l),
   (conj c*(z-g)).re≤0
 | u,[],hv,z,hz=>by
  simp only[polyline,mem_singleton_iff] at hz;subst hz;exact hY z (hv z (by simp))
 | u,v :: l,hv,z,hz=>by
  rcases hz with hz | hz
  ·obtain ⟨s,hs0,hs1,rfl⟩:=seP hz
   have h1:=hY u (hv u (by simp))
   have h2:=hY v (hv v (by simp))
   have e:(conj c*(u+(s:ℂ)*(v-u)-g)).re =
     (1-s)*(conj c*(u-g)).re+s*(conj c*(v-g)).re:=by
    simp only[add_re,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,
     add_im,sub_im]
    ring
   rw[e];nlinarith
  ·exact poRN hY v l (fun w hw=>hv w (List.mem_cons_of_mem _ hw)) z hz
lemma wcIE (a b z:ℂ):(wc a b z).im=ccr (b-a) (z-a)/normSq (b-a):=by
 simp only[wc,div_im,crE,normSq_apply]
 ring
lemma crL (e B H:ℂ):
  normSq e*ccr B H=(conj e*B).re*ccr e H-ccr e B*(conj e*H).re:=by
 simp only[crE,normSq_apply,mul_re,conj_re,conj_im]
 ring
lemma evLP {c d:ℝ} (hc:0< c):∀ᶠ ε in nhds (0:ℝ),0< c+ε*d:=by
 have hc20:Continuous (fun ε:ℝ=> c+ε*d):=by fun_prop
 have:=hc20.tendsto 0
 simp only[zero_mul,add_zero] at this
 exact this.eventually (lt_mem_nhds hc)
lemma reD (c g o z:ℂ) (ε:ℝ):
  (conj c*(z+(ε:ℂ)*(z-o)-g)).re =
   (conj c*(z-g)).re+ε*(conj c*(z-o)).re:=by
 simp only[add_re,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,add_im,
  sub_im];ring
lemma crSB (c x y z:ℂ):ccr c (z-x)=ccr c (z-y)+ccr c (y-x):=by
 simp only[crE,sub_re,sub_im];ring
lemma cr_self' (c:ℂ):ccr c c=0:=by simp only [crE];ring
lemma crSR (c z:ℂ) (t:ℝ):ccr c ((t:ℂ)*z)=t*ccr c z:=by
 simp only[crE,mul_re,mul_im,ofReal_re,ofReal_im];ring
lemma crS (c z:ℂ):ccr z c=-ccr c z:=by simp only [crE];ring
lemma crDS {g g' o z:ℂ} {ε:ℝ}
  (hz:z∈segment ℝ (g+(ε:ℂ)*(g-o)) (g'+(ε:ℂ)*(g'-o))):
  ccr (g'-g) (z-g)=-ε*ccr (g'-g) (o-g):=by
 obtain ⟨s,-,-,rfl⟩:=seP hz
 simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
lemma reCN (z w:ℂ):(z*conj (-w)).re=-(conj w*z).re:=by
 simp only[mul_re,conj_re,conj_im,neg_re,neg_im];ring
lemma reCI (z c:ℂ):(z*conj (I*c)).re=ccr c z:=by
 simp only[crE,mul_re,mul_im,conj_re,conj_im,I_re,I_im];ring
lemma raP1 {a o z:ℂ} {ε:ℝ} (hε:0≤ε)
  (hz:z∈segment ℝ (a+(ε:ℂ)*(a-o)) a):
  ∃t:ℝ,0≤ t∧t≤ε∧z=a+(t:ℂ)*(a-o):=by
 obtain ⟨s,hs0,hs1,rfl⟩:=seP hz
 refine ⟨(1-s)*ε,by nlinarith,by nlinarith,?_⟩
 push_cast;ring
lemma raP2 {a o z:ℂ} {ε:ℝ} (hε:0≤ε)
  (hz:z∈segment ℝ a (a+(ε:ℂ)*(a-o))):
  ∃t:ℝ,0≤ t∧t≤ε∧z=a+(t:ℂ)*(a-o):=by
 obtain ⟨s,hs0,hs1,rfl⟩:=seP hz
 refine ⟨s*ε,by nlinarith,by nlinarith,?_⟩
 push_cast;ring
lemma raCG {a o g c:ℂ} {t ε:ℝ} (ht0:0≤ t) (htε:t≤ε):
  ccr c (a-g)+ε*(-|ccr c (a-o)|)≤ ccr c (a+(t:ℂ)*(a-o)-g):=by
 have e:ccr c (a+(t:ℂ)*(a-o)-g)=ccr c (a-g)+t*ccr c (a-o):=by
  simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
 rw[e]
 have h1:=neg_abs_le (ccr c (a-o))
 have h2:=abs_nonneg (ccr c (a-o))
 nlinarith
lemma crEZO {e B H:ℂ} (he:e≠0) (hB:ccr e B=0) (hH:ccr e H=0):
  ccr B H=0:=by
 have:=crL e B H
 rw[hB,hH,mul_zero,zero_mul,sub_zero] at this
 exact (mul_eq_zero.1 this).resolve_left (normSq_pos.2 he).ne'
lemma crBC (b h p:ℂ):ccr (h-b) (p-b)=ccr (b-p) (h-p):=by
 simp only[crE,sub_re,sub_im];ring
lemma crSP (c b x g:ℂ) (s:ℝ):
  ccr c (b+(s:ℂ)*(x-b)-g)=(1-s)*ccr c (b-g)+s*ccr c (x-g):=by
 simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
set_option maxHeartbeats 1000000 in
theorem paC (Y:Finset ℂ) {a1 a2 b b' h o:ℂ} {P' Q' L1' L2':List ℂ}
  (hPY:∀z∈a1 :: P',z∈Y) (hPl:(a1 :: P').getLast (by simp)=a2)
  (hQY:∀z∈b :: Q',z∈Y) (hQl:(b :: Q').getLast (by simp)=b')
  (hPQ:Disjoint (polyline (a1 :: P')) (polyline (b :: Q')))
  (hAY:∀z∈(a2 :: L1') ++ (h :: L2'),z∈Y)
  (hnd:((a2 :: L1') ++ (h :: L2')).Nodup)
  (hL1:(a2 :: L1').getLast (by simp)=b) (hL2:(h :: L2').getLast (by simp)=a1)
  (hc8:((a2 :: L1') ++ (h :: L2')).IsChain
   (fun g g'=>(∀y∈Y,0≤ ccr (g'-g) (y-g))∧0< ccr (g'-g) (o-g)))
  (hs25:∀g∈(a2 :: L1') ++ (h :: L2'),g≠b→ g≠h→0< ccr (h-b) (g-b))
  {u1 u2 w':ℂ} (hu1:∀y∈Y,y≠a1→(conj u1*(y-a1)).re<0)
  (hu2:∀y∈Y,y≠a2→(conj u2*(y-a2)).re<0)
  (hw':∀y∈Y,y≠b'→(conj w'*(y-b')).re<0)
  (ho:o∈openSegment ℝ a1 a2) (hb':b'∉(a2 :: L1') ++ (h :: L2')):False:=by
 classical
 set A:=(a2 :: L1') ++ (h :: L2') with hA
 have hbA:b∈A:=by
  rw[hA,←hL1];exact List.mem_append_left _ (List.getLast_mem _)
 have hhA:h∈A:=List.mem_append_right _ (by simp)
 have ha1A:a1∈A:=by
  rw[hA,←hL2];exact List.mem_append_right _ (List.getLast_mem _)
 have ha2A:a2∈A:=by simp [hA]
 have hbY:=hAY b hbA
 have hhY:=hAY h hhA
 have ha1P:a1∈polyline (a1 :: P'):=heM _ _
 have ha2P:a2∈polyline (a1 :: P'):=hPl ▸ geLMP _ _
 have hbQ:b∈polyline (b :: Q'):=heM _ _
 have hb'Q:b'∈polyline (b :: Q'):=hQl ▸ geLMP _ _
 have hba1:b≠a1:=fun e=>hPQ.ne_of_mem ha1P hbQ e.symm
 have hba2:b≠a2:=fun e=>hPQ.ne_of_mem ha2P hbQ e.symm
 have hnd':=List.nodup_append.1 hnd
 have hbL:b∉h :: L2':=fun hb=>hnd'.2.2 b (by rw [←hL1];exact List.getLast_mem _) b hb rfl
 have hhL:h∉a2 :: L1':=fun hh=>hnd'.2.2 h hh h (by simp) rfl
 have ha2h:a2≠h:=fun e=>hhL (e ▸ by simp)
 have hj3:(∀y∈Y,0≤ ccr (h-b) (y-b))∧0< ccr (h-b) (o-b):=by
  have hl:(a2 :: L1').getLast?=some b:=by
   rw[List.getLast?_eq_some_getLast (by simp),hL1]
  exact (List.isChain_append.1 hc8).2.2 b (by simp [hl]) h (by simp)
 set κ:=ccr (h-b) (o-b) with hκ
 have hκ0:0<κ:=hj3.2
 have hbh:b≠h:=by rintro rfl;rw [hκ,sub_self] at hκ0;simp [crE] at hκ0
 set supp:ℂ→ℂ→ Prop:=
  fun g g'=>(∀y∈Y,0≤ ccr (g'-g) (y-g))∧0< ccr (g'-g) (o-g) with hs30
 have hc1:(a2 :: L1').IsChain supp:=(List.isChain_append.1 hc8).1
 have hc2:(h :: L2').IsChain supp:=(List.isChain_append.1 hc8).2.1
 obtain ⟨α,β,hα,hβ,hαβ,hoe⟩:=ho
 have hoe':o=(α:ℂ)*a1+(β:ℂ)*a2:=by rw [←hoe,Complex.real_smul,Complex.real_smul]
 have hαβ':(α:ℂ)+β=1:=by exact_mod_cast hαβ
 have ha12:a1≠a2:=fun e =>
  hnd'.2.2 a2 (by simp) a1 (by rw [←hL2];exact List.getLast_mem _) e.symm
 have hu1o:0<(conj u1*(a1-o)).re:=by
  have e:a1-o=(β:ℂ)*(a1-a2):=by rw [hoe'];linear_combination -a1*hαβ'
  have:=hu1 a2 (hAY a2 ha2A) ha12.symm
  rw[e]
  have e2:(conj u1*((β:ℂ)*(a1-a2))).re=-β*(conj u1*(a2-a1)).re:=by
   simp only[mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,sub_re,sub_im];ring
  rw[e2];nlinarith
 have hu2o:0<(conj u2*(a2-o)).re:=by
  have e:a2-o=(α:ℂ)*(a2-a1):=by rw [hoe'];linear_combination -a2*hαβ'
  have:=hu2 a1 (hAY a1 ha1A) ha12
  rw[e]
  have e2:(conj u2*((α:ℂ)*(a2-a1))).re=-α*(conj u2*(a1-a2)).re:=by
   simp only[mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,sub_re,sub_im];ring
  rw[e2];nlinarith
 obtain ⟨ε,hε,c1,c2,c3⟩:∃ε:ℝ,0<ε ∧
   (∀g∈A,(conj w'*(g-b')).re+ε*(conj w'*(g-o)).re<0) ∧
   0< ccr (h-b) (a2-b)+ε*(-|ccr (h-b) (a2-o)|) ∧
   (a1≠h→0< ccr (h-b) (a1-b)+ε*(-|ccr (h-b) (a1-o)|)):=by
  have e1:∀ᶠ ε in nhds (0:ℝ),
    ∀g∈A.toFinset,0< -(conj w'*(g-b')).re+ε*(-(conj w'*(g-o)).re):=by
   refine (Filter.eventually_all_finset _).2 fun g hg=>evLP ?_
   have hgA:=List.mem_toFinset.1 hg
   have:=hw' g (hAY g hgA) (fun e=>hb' (e ▸ hgA))
   linarith
  have e2:=evLP (d:=-|ccr (h-b) (a2-o)|)
   (hs25 a2 ha2A hba2.symm ha2h)
  have e3:∀ᶠ ε in nhds (0:ℝ),a1≠h→0< ccr (h-b) (a1-b)+ε*(-|ccr (h-b) (a1-o)|):=by
   by_cases ha1h:a1=h
   ·exact Filter.Eventually.of_forall fun _ h'=>absurd ha1h h'
   ·exact (evLP (hs25 a1 ha1A hba1.symm ha1h)).mono fun _ hx _=>hx
  have ha5:=(e1.and (e2.and e3)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨ε,⟨h1,h2,h3⟩,hε⟩:=(ha5.and self_mem_nhdsWithin).exists
  refine ⟨ε,hε,fun g hg=>?_,h2,h3⟩
  have:=h1 g (List.mem_toFinset.2 hg)
  linarith
 set dil:ℂ→ℂ:=fun z=> z+(ε:ℂ)*(z-o) with hdil
 set R:List ℂ:=L2'.map dil ++ (a1 :: P') ++ (a2 :: L1').map dil with hR
 have hR1:R≠[]:=by simp [hR]
 have hΓl:(dil b :: dil h :: R).getLast (by simp)=dil b:=by
  rw[List.getLast_cons (by simp),List.getLast_cons hR1]
  simp only[hR]
  rw[List.getLast_append_of_ne_nil _ (by simp),List.getLast_map (by simp),hL1]
 set Rel0:ℂ→ℂ→ Prop:=fun x y =>
  (∃g g',supp g g'∧((g∈a2 :: L1'∧g'∈a2 :: L1')∨(g∈h :: L2'∧g'∈h :: L2')) ∧
   x=dil g∧y=dil g')∨(x=dil a1∧y=a1) ∨
  (segment ℝ x y⊆polyline (a1 :: P')∧x∈Y∧y∈Y)∨(x=a2∧y=dil a2) with hRel0
 have hcR:(dil h :: R).IsChain Rel0:=by
  have hA2:((h :: L2').map dil).IsChain Rel0:=by
   rw[List.isChain_map]
   exact (isCAM hc2).imp fun x y hxy =>
    Or.inl ⟨x,y,hxy.1,Or.inr ⟨hxy.2.1,hxy.2.2⟩,rfl,rfl⟩
  have hA1:((a2 :: L1').map dil).IsChain Rel0:=by
   rw[List.isChain_map]
   exact (isCAM hc1).imp fun x y hxy =>
    Or.inl ⟨x,y,hxy.1,Or.inl ⟨hxy.2.1,hxy.2.2⟩,rfl,rfl⟩
  have hPc:(a1 :: P').IsChain Rel0:=
   (isCAM (isCSS a1 P')).imp fun x y hxy =>
    Or.inr (Or.inr (Or.inl ⟨hxy.1,hPY x hxy.2.1,hPY y hxy.2.2⟩))
  have hl2:((h :: L2').map dil).getLast?=some (dil a1):=by
   rw[List.getLast?_map,List.getLast?_eq_some_getLast (by simp),hL2];rfl
  have hlP:(((h :: L2').map dil) ++ (a1 :: P')).getLast?=some a2:=by
   rw[List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_eq_some_getLast (by simp),hPl]
  show (((h :: L2').map dil ++ (a1 :: P')) ++ (a2 :: L1').map dil).IsChain Rel0
  rw[List.isChain_append,List.isChain_append]
  refine ⟨⟨hA2,hPc,?_⟩,hA1,?_⟩
  ·intro x hx y hy
   rw[hl2,Option.mem_some_iff] at hx
   simp only[List.head?_cons,Option.mem_some_iff] at hy
   exact Or.inr (Or.inl ⟨hx.symm,hy.symm⟩)
  ·intro x hx y hy
   rw[hlP,Option.mem_some_iff] at hx
   simp only[List.map_cons,List.head?_cons,Option.mem_some_iff] at hy
   exact Or.inr (Or.inr (Or.inr ⟨hx.symm,hy.symm⟩))
 have hv4:∀v∈dil b :: dil h :: R,(∃g∈A,v=dil g)∨v∈a1 :: P':=by
  intro v hv
  simp only[hR,List.mem_cons,List.mem_append,List.mem_map] at hv
  rcases hv with rfl | rfl | ((⟨g,hg,rfl⟩ | rfl | hv) | ⟨g,hg,rfl⟩)
  ·exact Or.inl ⟨b,hbA,rfl⟩
  ·exact Or.inl ⟨h,hhA,rfl⟩
  ·exact Or.inl ⟨g,by simp [hA,hg],rfl⟩
  ·exact Or.inr (by simp)
  ·exact Or.inr (List.mem_cons_of_mem _ hv)
  ·refine Or.inl ⟨g,?_,rfl⟩
   rcases hg with rfl | hg
   ·exact ha2A
   ·simp [hA,hg]
 set ms:=(dil b+dil h)/2 with hms
 have hF2:∀g g':ℂ,ccr (g'-g) (ms-g)=(1+ε)*(ccr (g'-g) (b-g) +
   ccr (g'-g) (h-g))/2-ε*ccr (g'-g) (o-g):=by
  intro g g'
  simp only[hms,hdil,crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,
   ofReal_im,div_ofNat_re,div_ofNat_im]
  ring
 have hF1:ccr (h-b) (ms-b)=-ε*κ:=by
  rw[hF2,hκ];simp only [crE,sub_re,sub_im];ring
 have hκ':ccr (h-o) (b-o)=-κ:=by
  rw[hκ];simp only [crE,sub_re,sub_im];ring
 have hF3:ccr (h-o) (ms-o)=-((1+ε)*κ/2):=by
  have e:κ=-ccr (h-o) (b-o):=by linarith [hκ']
  rw[e]
  simp only[hms,hdil,crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,
   ofReal_im,div_ofNat_re,div_ofNat_im]
  ring
 have hA3:ms∉polyline (dil h :: R):=by
  intro hm
  rcases mePOC _ _ hcR ms hm with ⟨hR0,-⟩ | ⟨x,y,hxy,hz⟩
  ·exact hR1 hR0
  rcases hxy with ⟨g,g',hs,hpart,hx,hy⟩ | ⟨hx,hy⟩ | ⟨hsub,-,-⟩ | ⟨hx,hy⟩ <;>
   try rw [hx,hy] at hz
  ·
   have e1:=crDS hz
   rw[hF2] at e1
   have hB:=hs.1 b hbY
   have hH:=hs.1 h hhY
   have hB0:ccr (g'-g) (b-g)=0:=by nlinarith
   have hH0:ccr (g'-g) (h-g)=0:=by nlinarith
   have hgg:g'-g≠0:=by
    intro e;have:=hs.2;rw [e] at this;simp [crE] at this
   have hgA:g∈A∧g'∈A:=by
    rcases hpart with ⟨h1,h2⟩ | ⟨h1,h2⟩
    ·exact ⟨List.mem_append_left _ h1,List.mem_append_left _ h2⟩
    ·exact ⟨List.mem_append_right _ h1,List.mem_append_right _ h2⟩
   have key:∀p∈A,p≠b→ p≠h→ ccr (g'-g) (b-p)=0 →
     ccr (g'-g) (h-p)=0→ False:=by
    intro p hp hpb hph h1 h2
    have:=hs25 p hp hpb hph
    rw[crBC,crEZO hgg h1 h2] at this
    exact lt_irrefl _ this
   by_cases hg:g=b∨g=h
   ·by_cases hg':g'=b∨g'=h
    ·have hne:g≠g':=fun e=>hgg (by rw [e,sub_self])
     rcases hg with rfl | rfl<;>rcases hg' with rfl | rfl
     ·exact hne rfl
     ·rcases hpart with ⟨-,h2⟩ | ⟨h1,-⟩
      ·exact hhL h2
      ·exact hbL h1
     ·rcases hpart with ⟨h1,-⟩ | ⟨-,h2⟩
      ·exact hhL h1
      ·exact hbL h2
     ·exact hne rfl
    ·push_neg at hg'
     refine key g' hgA.2 hg'.1 hg'.2 ?_ ?_
     ·rw [crSB _ _ g,hB0];simp only [crE,sub_re,sub_im];ring
     ·rw [crSB _ _ g,hH0];simp only [crE,sub_re,sub_im];ring
   ·push_neg at hg
    exact key g hgA.1 hg.1 hg.2 hB0 hH0
  ·
   obtain ⟨t,ht0,htε,hmz⟩:=raP1 hε.le hz
   by_cases ha1h:a1=h
   ·have:ccr (h-o) (ms-o)=0:=by
     rw[hmz,ha1h]
     simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
     ring
    rw[this] at hF3
    nlinarith
   ·have h1:=raCG (c:=h-b) (g:=b) (o:=o) ht0 htε (a:=a1)
    have h2:=c3 ha1h
    rw[←hmz,hF1] at h1
    nlinarith
  ·
   have:=poCN hj3.1 a1 P' hPY ms (hsub hz)
   rw[hF1] at this
   nlinarith
  ·
   obtain ⟨t,ht0,htε,hmz⟩:=raP2 hε.le hz
   have:=raCG (c:=h-b) (g:=b) (o:=o) ht0 htε (a:=a2)
   rw[←hmz,hF1] at this
   nlinarith
 have hc6:∀z∈polyline (dil b :: dil h :: R),
   (∃g g',supp g g'∧ccr (g'-g) (z-g)=-ε*ccr (g'-g) (o-g)) ∨
   (∃t:ℝ,0≤ t∧t≤ε∧z=a1+(t:ℂ)*(a1-o))∨z∈polyline (a1 :: P') ∨
   (∃t:ℝ,0≤ t∧t≤ε∧z=a2+(t:ℂ)*(a2-o)):=by
  intro z hz
  rcases hz with hz | hz
  ·exact Or.inl ⟨b,h,hj3,crDS hz⟩
  rcases mePOC _ _ hcR z hz with ⟨hR0,-⟩ | ⟨x,y,hxy,hz⟩
  ·exact absurd hR0 hR1
  rcases hxy with ⟨g,g',hs,-,hx,hy⟩ | ⟨hx,hy⟩ | ⟨hsub,-,-⟩ | ⟨hx,hy⟩
  ·rw [hx,hy] at hz;exact Or.inl ⟨g,g',hs,crDS hz⟩
  ·rw [hx,hy] at hz;exact Or.inr (Or.inl (raP1 hε.le hz))
  ·exact Or.inr (Or.inr (Or.inl (hsub hz)))
  ·rw [hx,hy] at hz;exact Or.inr (Or.inr (Or.inr (raP2 hε.le hz)))
 have hcr0:∀c:ℂ,ccr c (b-b)=0:=fun c=>by simp [crE]
 have hdd:dil h-dil b=((1+ε:ℝ):ℂ)*(h-b):=by
  simp only[hdil];push_cast;ring
 have hd3:dil b≠dil h:=by
  intro e
  have h0:dil h-dil b=0:=by rw [e,sub_self]
  rw[hdd] at h0
  rcases mul_eq_zero.1 h0 with h0 | h0
  ·norm_cast at h0;linarith
  ·exact hbh (sub_eq_zero.1 h0).symm
 have hd11:∀x,ccr (dil h-dil b) (x-dil b)=(1+ε)*(ccr (h-b) (x-b)+ε*κ):=by
  intro x
  rw[hκ]
  simp only[hdil,crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
  ring
 have hnsq:0< normSq (dil h-dil b):=normSq_pos.2 (sub_ne_zero.2 hd3.symm)
 obtain ⟨r,hr,hjump⟩:=wiSJ hd3 R hA3
 set N:=‖b-ms‖ with hN
 have hN0:0≤ N:=normNN _
 set τ:ℝ:=min (1/2) (r/(2*(N+1))) with hτ
 have hτ0:0<τ:=lt_min (by norm_num) (by positivity)
 have hτ1:τ≤1/2:=min_le_left _ _
 have hτr:τ*N< r:=by
  have h1:τ≤ r/(2*(N+1)):=min_le_right _ _
  rw[leDiv (by positivity)] at h1
  nlinarith
 obtain ⟨xin,hxin⟩:∃x:ℂ,x=ms+(τ:ℂ)*(b-ms):=⟨_,rfl⟩
 obtain ⟨xout,hxout⟩:∃x:ℂ,x=ms+((-τ:ℝ):ℂ)*(b-ms):=⟨_,rfl⟩
 have hxc1:∀c g,ccr c (xin-g)=(1-τ)*ccr c (ms-g)+τ*ccr c (b-g):=by
  intro c g;rw [hxin,crSP]
 have hxc2:∀c g,ccr c (xout-g)=(1- -τ)*ccr c (ms-g)+-τ*ccr c (b-g):=by
  intro c g;rw [hxout,crSP]
 have hx5:ccr (h-b) (xin-b)=-((1-τ)*ε*κ):=by
  rw[hxc1,hF1,hcr0];ring
 have hx9:ccr (h-b) (xout-b)=-((1+τ)*ε*κ):=by
  rw[hxc2,hF1,hcr0];ring
 have hdin:dist xin ms< r:=by
  rw[distN,hxin,add_sub_cancel_left,norm_mul,Complex.norm_real,
   Real.norm_of_nonneg hτ0.le]
  exact hτr
 have hd14:dist xout ms< r:=by
  rw[distN,hxout,add_sub_cancel_left,norm_mul,Complex.norm_real,norm_neg,
   Real.norm_of_nonneg hτ0.le]
  exact hτr
 have hi5:0<(wc (dil b) (dil h) xin).im:=by
  rw[wcIE,hd11,hx5]
  apply div_pos _ hnsq
  rw[show (1+ε)*(-((1-τ)*ε*κ)+ε*κ)=(1+ε)*(τ*ε*κ) by ring]
  positivity
 have hi6:(wc (dil b) (dil h) xout).im<0:=by
  rw[wcIE,hd11,hx9]
  apply div_neg_of_neg_of_pos _ hnsq
  rw[show (1+ε)*(-((1+τ)*ε*κ)+ε*κ)=-((1+ε)*(τ*ε*κ)) by ring]
  have:0<(1+ε)*(τ*ε*κ):=by positivity
  linarith
 have hne:=hjump xin xout hdin hd14 hi5 hi6
 have hWo:wiS xout (dil b :: dil h :: R)=0:=by
  refine wiSEZ (ω:=I*(h-b)) _ _ hΓl fun v hv=>?_
  rw[reCI]
  have e:ccr (h-b) (v-xout)=ccr (h-b) (v-b)-ccr (h-b) (xout-b):=by
   simp only[crE,sub_re,sub_im];ring
  rw[e,hx9]
  have hp8:0<(1+τ)*ε*κ:=by positivity
  rcases hv4 v hv with ⟨g,hg,rfl⟩ | hv
  ·have hG:=hj3.1 g (hAY g hg)
   have e2:ccr (h-b) (dil g-b)=(1+ε)*ccr (h-b) (g-b)-ε*κ:=by
    rw[hκ]
    simp only[hdil,crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,
     ofReal_im]
    ring
   rw[e2]
   have:0≤(1+ε)*ccr (h-b) (g-b):=by positivity
   have:0<τ*ε*κ:=by positivity
   nlinarith
  ·have:=hj3.1 v (hPY v hv)
   linarith
 have hW_b':wiS b' (dil b :: dil h :: R)=0:=by
  refine wiSEZ (ω:=-w') _ _ hΓl fun v hv=>?_
  rw[reCN]
  rcases hv4 v hv with ⟨g,hg,rfl⟩ | hv
  ·have e:=reD w' b' o g ε
   have:=c1 g hg
   simp only[hdil]
   linarith
  ·have hvb':v≠b':=fun e=>hPQ.ne_of_mem (mePOM _ _ _ hv) hb'Q e
   have:=hw' v (hPY v hv) hvb'
   linarith
 have hA1:∀z∈segment ℝ b xin,z∉polyline (dil b :: dil h :: R):=by
  intro z hz hzΓ
  obtain ⟨s,hs0,hs1,hzs⟩:=seP hz
  have hzb:∀c g,ccr c (z-g)=(1-s)*ccr c (b-g)+s*ccr c (xin-g):=by
   intro c g;rw [hzs,crSP]
  have hzb':ccr (h-b) (z-b)=-(s*((1-τ)*ε*κ)):=by
   rw[hzb,hx5,hcr0];ring
  have hle:ccr (h-b) (z-b)≤0:=by
   rw[hzb']
   have:0<(1-τ)*ε*κ:=by
    have:0<1-τ:=by linarith
    positivity
   nlinarith
  rcases hc6 z hzΓ with ⟨g,g',hs,he⟩ | ⟨t,ht0,htε,hzt⟩ | hzP | ⟨t,ht0,htε,hzt⟩
  ·have hB:=hs.1 b hbY
   have hH:=hs.1 h hhY
   have hK:=hs.2
   rw[hzb,hxc1,hF2] at he
   set B:=ccr (g'-g) (b-g)
   set H:=ccr (g'-g) (h-g)
   set K:=ccr (g'-g) (o-g)
   have h1:0≤(1-s)*B:=mul_nonneg (by linarith) hB
   have h2:0≤ s*(1-τ)*(1+ε)*(B+H):=by
    have:0≤1-τ:=by linarith
    positivity
   have h3:0≤ s*τ*B:=by positivity
   have h4:0<(1-s*(1-τ))*(ε*K):=by
    have:s*(1-τ)≤1*(1-τ):=mulLeR hs1 (by linarith)
    have:0<1-s*(1-τ):=by linarith
    positivity
   nlinarith
  ·by_cases ha1h:a1=h
   ·have e0:ccr (h-o) (z-o)=0:=by
     rw[hzt,ha1h]
     simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
     ring
    rw[hzb,hxc1,hF3,hκ'] at e0
    have q1:0≤(1-s)*(1-τ)*κ:=
     mul_nonneg (mul_nonneg (by linarith) (by linarith)) hκ0.le
    have q2:0≤ s*(1-τ)*(1+ε)*κ:=
     mul_nonneg (mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)) hκ0.le
    have q3:0<τ*κ:=mulPos hτ0 hκ0
    nlinarith
   ·have h1:=raCG (c:=h-b) (g:=b) (o:=o) ht0 htε (a:=a1)
    have h2:=c3 ha1h
    rw[←hzt] at h1
    linarith
  ·have hnn:=poCN hj3.1 a1 P' hPY z hzP
   have hs0':s=0:=by
    have:0<(1-τ)*ε*κ:=by
     have:0<1-τ:=by linarith
     positivity
    rw[hzb'] at hnn
    nlinarith
   rw[hzs,hs0'] at hzP
   simp only[ofReal_zero,zero_mul,add_zero] at hzP
   exact hPQ.ne_of_mem hzP hbQ rfl
  ·have h1:=raCG (c:=h-b) (g:=b) (o:=o) ht0 htε (a:=a2)
   rw[←hzt] at h1
   linarith
 have hA2:∀z∈polyline (b :: Q'),z∉polyline (dil b :: dil h :: R):=by
  intro z hzQ hzΓ
  have hzP:z∉polyline (a1 :: P'):=fun hzP=>hPQ.ne_of_mem hzP hzQ rfl
  have hr1:∀(a u:ℂ),a∈polyline (a1 :: P')→(∀y∈Y,y≠a→(conj u*(y-a)).re<0) →
    0<(conj u*(a-o)).re→∀t:ℝ,0≤ t→ z=a+(t:ℂ)*(a-o)→ False:=by
   intro a u haP hu huo t ht0 hzt
   have hY:∀y∈Y,(conj u*(y-a)).re≤0:=by
    intro y hy
    by_cases hya:y=a
    ·simp [hya]
    ·exact (hu y hy hya).le
   have:=poRN hY b Q' hQY z hzQ
   have e:(conj u*(z-a)).re=t*(conj u*(a-o)).re:=by
    rw[hzt]
    simp only[add_re,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,
     add_im,sub_im]
    ring
   rw[e] at this
   have ht:t=0:=by nlinarith
   rw[hzt,ht] at hzP
   simp only[ofReal_zero,zero_mul,add_zero] at hzP
   exact hzP haP
  rcases hc6 z hzΓ with ⟨g,g',hs,he⟩ | ⟨t,ht0,-,hzt⟩ | hzP' | ⟨t,ht0,-,hzt⟩
  ·have:=poCN hs.1 b Q' hQY z hzQ
   have:0<ε*ccr (g'-g) (o-g):=mulPos hε hs.2
   linarith
  ·exact hr1 a1 u1 ha1P hu1 hu1o t ht0 hzt
  ·exact hzP hzP'
  ·exact hr1 a2 u2 ha2P hu2 hu2o t ht0 hzt
 have hW1:=wiSEO (convex_segment b xin).isPreconnected _ _ hΓl hA1
  (left_mem_segment ℝ b xin) (right_mem_segment ℝ b xin)
 have hW2:=wiSEO (isPP b Q') _ _ hΓl hA2 hbQ hb'Q
 exact hne (by rw [←hW1,hW2,hW_b',hWo])
end
end Crux
section Arc
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
abbrev IsHV (Y:Finset ℂ) (z:ℂ):Prop:=z∈extremePoints ℝ (convexHull ℝ (Y:Set ℂ))
lemma IsHV.mem {Y:Finset ℂ} {z:ℂ} (h:IsHV Y z):z∈Y:=by
 have:=extremePoints_convexHull_subset h
 exact_mod_cast this
lemma clAC (f:ℂ →L[ℝ] ℝ) (z:ℂ):f z=z.re*f 1+z.im*f I:=by
 have e:z=z.re•(1:ℂ)+z.im•I:=by
  apply Complex.ext<;>simp
 conv_lhs=>rw [e]
 rw[map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
lemma exOE {Y:Finset ℂ} {v:ℂ} (hv:IsHV Y v):
  ∃u:ℂ,∀y∈Y,y≠v→(conj u*(y-v)).re<0:=by
 set t:=convexHull ℝ ((Y:Set ℂ) \ {v})
 have hvt:v∉t:=by
  intro h
  have h1:v∈extremePoints ℝ t:=
   inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono diff_subset) ⟨h,hv⟩
  exact (extremePoints_convexHull_subset h1).2 rfl
 obtain ⟨f,u,hfu,hb⟩:=geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
  ((Y.finite_toSet.diff).isCompact_convexHull ℝ |>.isClosed) hvt
 refine ⟨-⟨f 1,f I⟩,fun y hy hyv=>?_⟩
 have:=hb y (subset_convexHull ℝ _ ⟨hy,hyv⟩)
 rw[clAC] at this hfu
 simp only[mul_re,conj_re,conj_im,neg_re,neg_im,sub_re,sub_im]
 nlinarith
lemma exECN {Y:Finset ℂ} {c g y:ℂ} (hy:y∈Y) (hn4:ccr c (y-g)<0):
  ∃v∈Y,IsHV Y v∧ccr c (v-g)<0:=by
 by_contra hcon
 push_neg at hcon
 set K:={z:ℂ | 0≤ ccr c (z-g)} with hKdef
 have hKc:IsClosed K:=by
  have:Continuous (fun z:ℂ=>ccr c (z-g)):=by
   simp only[crE];fun_prop
  exact isClosed_le continuous_const this
 have hKv:Convex ℝ K:=by
  intro x hx z hz a b ha hb hab
  obtain rfl:b=1-a:=by linarith
  simp only[hKdef,mem_setOf_eq,crE,add_re,add_im,sub_re,sub_im,smul_re,smul_im,
   smul_eq_mul] at hx hz ⊢
  have h1:=mul_nonneg ha hx
  have h2:=mul_nonneg hb hz
  nlinarith
 have hsub:extremePoints ℝ (convexHull ℝ (Y:Set ℂ))⊆K:=fun v hv =>
  hcon v (IsHV.mem hv) hv
 have hc15:IsCompact (convexHull ℝ (Y:Set ℂ)):=Y.finite_toSet.isCompact_convexHull ℝ
 have hcl:=closure_convexHull_extremePoints hc15 (convex_convexHull ℝ _)
 have hy':y∈convexHull ℝ (Y:Set ℂ):=subset_convexHull ℝ _ (by exact_mod_cast hy)
 rw[←hcl] at hy'
 have hyK:y∈K:=(closure_minimal (convexHull_min hsub hKv) hKc) hy'
 exact absurd hyK (not_le.2 hn4)
lemma noEC {K:Set ℂ} (hK:Convex ℝ K) {x p q r:ℂ} (hp:p∈K) (hq:q∈K)
  (hr:r∈K) {a b c:ℝ} (ha:0< a) (hb:0< b) (hc:0≤ c) (ha3:a+b+c=1)
  (hx:x=(a:ℂ)*p+(b:ℂ)*q+(c:ℂ)*r) (hpx:p≠x):
  x∉extremePoints ℝ K:=by
 intro hxe
 have hbc:0< b+c:=by linarith
 have hbc':(b:ℂ)+c≠0:=by exact_mod_cast hbc.ne'
 set w:=((b/(b+c):ℝ):ℂ)*q+((c/(b+c):ℝ):ℂ)*r with hw
 have hwK:w∈K:=by
  have:=hK hq hr (div_nonneg hb.le hbc.le) (div_nonneg hc hbc.le)
   (by field_simp)
  simpa only[hw,Complex.real_smul] using this
 have hs7:x∈openSegment ℝ p w:=by
  refine ⟨a,b+c,ha,hbc,by linarith,?_⟩
  rw[hx,Complex.real_smul,Complex.real_smul,hw]
  push_cast
  field_simp
  ring
 exact hpx ((mem_extremePoints.1 hxe).2 p hp w hwK hs7).1
lemma cramer (e1 e2 w:ℂ):
  (ccr e1 e2:ℂ)*w=(ccr w e2:ℂ)*e1+(ccr e1 w:ℂ)*e2:=by
 apply Complex.ext<;>simp [crE]<;>ring
lemma crJ (e B H:ℂ):
  (ccr B H:ℂ)*e+(ccr H e:ℂ)*B+(ccr e B:ℂ)*H=0:=by
 apply Complex.ext<;>simp [crE]<;>ring
lemma suONB {Y:Finset ℂ} {o g g':ℂ} (ho:o∈convexHull ℝ (Y:Set ℂ))
  (hg:IsHV Y g) (hg':IsHV Y g') (hgg':0< ccr (g-o) (g'-o))
  (hno:∀v∈Y,IsHV Y v→¬(0< ccr (g-o) (v-o)∧0< ccr (v-o) (g'-o))):
  (∀y∈Y,0≤ ccr (g'-g) (y-g))∧0< ccr (g'-g) (o-g):=by
 have hK:=convex_convexHull ℝ (Y:Set ℂ)
 have hgK:=hg.1
 have hg'K:=hg'.1
 have hκ:ccr (g'-g) (o-g)=ccr (g-o) (g'-o):=by
  simp only[crE,sub_re,sub_im];ring
 have hog':o≠g':=by rintro rfl;rw [sub_self] at hgg';simp [crE] at hgg'
 have hog:o≠g:=by rintro rfl;rw [sub_self] at hgg';simp [crE] at hgg'
 refine ⟨fun y hy=>?_,hκ ▸ hgg'⟩
 by_contra hn4
 push_neg at hn4
 obtain ⟨v,hvY,hv,hvneg⟩:=exECN hy hn4
 have hvK:=hv.1
 set c:=ccr (g-o) (g'-o) with hc
 set A:=ccr (v-o) (g'-o) with hA
 set B:=ccr (g-o) (v-o) with hB
 have hsum:ccr (g'-g) (v-g)=c-A-B:=by
  rw[hc,hA,hB];simp only [crE,sub_re,sub_im];ring
 have hcr:=cramer (g-o) (g'-o) (v-o)
 rw[←hc,←hA,←hB] at hcr
 by_cases hA0:A≤0
 ·have hB0:0< B:=by linarith
  have key:(B:ℂ)*g'=((B-c+A:ℝ):ℂ)*o+(c:ℂ)*v+((-A:ℝ):ℂ)*g:=by
   push_cast;linear_combination -hcr
  have hB':(B:ℂ)≠0:=by exact_mod_cast hB0.ne'
  refine noEC hK ho hvK hgK (a:=(B-c+A)/B) (b:=c/B) (c:=-A/B)
   (div_pos (by linarith) hB0) (div_pos hgg' hB0) (div_nonneg (by linarith) hB0.le)
   (by field_simp;ring) ?_ ?_ hg'
  ·calc g'=(B:ℂ)⁻¹*((B:ℂ)*g'):=by field_simp
    _=_:=by rw [key];push_cast;ring
  ·exact hog'
 ·push_neg at hA0
  by_cases hB0:B≤0
  ·have key:(A:ℂ)*g=((A-c+B:ℝ):ℂ)*o+(c:ℂ)*v+((-B:ℝ):ℂ)*g':=by
    push_cast;linear_combination -hcr
   have hA':(A:ℂ)≠0:=by exact_mod_cast hA0.ne'
   refine noEC hK ho hvK hg'K (a:=(A-c+B)/A) (b:=c/A) (c:=-B/A)
    (div_pos (by linarith) hA0) (div_pos hgg' hA0) (div_nonneg (by linarith) hA0.le)
    (by field_simp;ring) ?_ ?_ hg
   ·calc g=(A:ℂ)⁻¹*((A:ℂ)*g):=by field_simp
     _=_:=by rw [key];push_cast;ring
   ·exact hog
  ·push_neg at hB0
   exact hno v hvY hv ⟨hB0,hA0⟩
lemma eqOCE {Y:Finset ℂ} {o b h g:ℂ} (hb:IsHV Y b) (hh:IsHV Y h)
  (hg:IsHV Y g) (hκ:0< ccr (h-b) (o-b)) (hz:ccr (h-b) (g-b)=0):
  g=b∨g=h:=by
 by_contra hne
 push_neg at hne
 have hK:=convex_convexHull ℝ (Y:Set ℂ)
 set c:=ccr (b-o) (h-o) with hc
 have hc':c=ccr (h-b) (o-b):=by rw [hc];simp only [crE,sub_re,sub_im];ring
 have hc0:0< c:=hc' ▸ hκ
 set A:=ccr (g-o) (h-o) with hA
 set B:=ccr (b-o) (g-o) with hB
 have hsum:c-A-B=0:=by
  rw[←hz,hc,hA,hB];simp only [crE,sub_re,sub_im];ring
 have hcr:=cramer (b-o) (h-o) (g-o)
 rw[←hc,←hA,←hB] at hcr
 by_cases hA0:0< A
 ·by_cases hB0:0< B
  ·have key:(c:ℂ)*g=(A:ℂ)*b+(B:ℂ)*h:=by
    have:(c:ℂ)-A-B=0:=by exact_mod_cast hsum
    linear_combination hcr+o*this
   have hc'':(c:ℂ)≠0:=by exact_mod_cast hc0.ne'
   refine noEC hK hb.1 hh.1 hh.1 (a:=A/c) (b:=B/c) (c:=0)
    (div_pos hA0 hc0) (div_pos hB0 hc0) le_rfl (by field_simp;linarith) ?_ hne.1.symm hg
   calc
    g=(c:ℂ)⁻¹*((c:ℂ)*g):=by field_simp
    _=_:=by rw [key];push_cast;ring
  ·push_neg at hB0
   have hA1:0< A-c:=by
    rcases hB0.lt_or_eq with h1 | h1
    ·linarith
    ·exfalso
     have:(A:ℂ)*(b-g)=0:=by
      have e1:(c:ℂ)=A:=by exact_mod_cast (by linarith:c=A)
      have e2:(B:ℂ)=0:=by exact_mod_cast h1
      linear_combination -hcr+(g-o)*e1-(h-o)*e2
     rcases mul_eq_zero.1 this with h2 | h2
     ·exact hA0.ne' (by exact_mod_cast h2)
     ·exact hne.1 (sub_eq_zero.1 h2).symm
   have key:(A:ℂ)*b=(c:ℂ)*g+((-B:ℝ):ℂ)*h:=by
    have:(c:ℂ)-A-B=0:=by exact_mod_cast hsum
    push_cast;linear_combination -hcr-o*this
   refine noEC hK hg.1 hh.1 hh.1 (a:=c/A) (b:=-B/A) (c:=0)
    (div_pos hc0 hA0) (div_pos (by linarith) hA0) le_rfl (by field_simp;linarith) ?_
    hne.1 hb
   have hA':(A:ℂ)≠0:=by exact_mod_cast hA0.ne'
   calc
    b=(A:ℂ)⁻¹*((A:ℂ)*b):=by field_simp
    _=_:=by rw [key];push_cast;ring
 ·push_neg at hA0
  have hB0:0< B:=by linarith
  have hB1:0< B-c:=by
   rcases hA0.lt_or_eq with h1 | h1
   ·linarith
   ·exfalso
    have:(B:ℂ)*(h-g)=0:=by
     have e1:(c:ℂ)=B:=by exact_mod_cast (by linarith:c=B)
     have e2:(A:ℂ)=0:=by exact_mod_cast h1
     linear_combination -hcr+(g-o)*e1-(b-o)*e2
    rcases mul_eq_zero.1 this with h2 | h2
    ·exact hB0.ne' (by exact_mod_cast h2)
    ·exact hne.2 (sub_eq_zero.1 h2).symm
  have key:(B:ℂ)*h=(c:ℂ)*g+((-A:ℝ):ℂ)*b:=by
   have:(c:ℂ)-A-B=0:=by exact_mod_cast hsum
   push_cast;linear_combination -hcr-o*this
  refine noEC hK hg.1 hb.1 hb.1 (a:=c/B) (b:=-A/B) (c:=0)
   (div_pos hc0 hB0) (div_pos (by linarith) hB0) le_rfl (by field_simp;linarith) ?_
   hne.2 hh
  have hB':(B:ℂ)≠0:=by exact_mod_cast hB0.ne'
  calc
   h=(B:ℂ)⁻¹*((B:ℂ)*h):=by field_simp
   _=_:=by rw [key];push_cast;ring
lemma isCG {α:Type*} (f:α→ℝ):∀l:List α,l.Pairwise (fun x y=> f x< f y) →
  l.IsChain (fun x y=> f x< f y∧∀v∈l,f v≤ f x∨f y≤ f v)
 | [],_=>List.isChain_nil
 | [a],_=>List.isChain_singleton a
 | x :: y :: l,hp=>by
  rw[List.isChain_cons_cons]
  have hp':=List.pairwise_cons.1 hp
  refine ⟨⟨hp'.1 y (by simp),fun v hv=>?_⟩,?_⟩
  ·rcases List.mem_cons.1 hv with rfl | hv
   ·exact Or.inl le_rfl
   rcases List.mem_cons.1 hv with rfl | hv
   ·exact Or.inr le_rfl
   ·exact Or.inr (List.pairwise_cons.1 hp'.2 |>.1 v hv).le
  ·refine (isCAM (isCG f (y :: l) hp'.2)).imp fun a b hab=>⟨hab.1.1,?_⟩
   intro v hv
   rcases List.mem_cons.1 hv with rfl | hv
   ·exact Or.inl (hp'.1 a hab.2.1).le
   ·exact hab.1.2 v hv
lemma coP2 {e B H W:ℂ} (hB:0< ccr e B) (hH:0< ccr e H) (hBH:0< ccr B H)
  (h1:0< ccr B W) (h2:0< ccr W H):0< ccr e W:=by
 have key:ccr B H*ccr e W=ccr W H*ccr e B+ccr B W*ccr e H:=by
  simp only[crE];ring
 have:0< ccr B H*ccr e W:=by rw [key];positivity
 exact pos_of_mul_pos_right this hBH.le
lemma phLI {e B H:ℂ} (hB:0< ccr e B) (hH:0< ccr e H):
  -(conj e*B).re/ccr e B< -(conj e*H).re/ccr e H↔0< ccr B H:=by
 rw[div_lt_div_iff₀ hB hH]
 have hl:=crL e B H
 have he:0< normSq e:=by
  rw[normSq_pos];rintro rfl;simp [crE] at hB
 constructor
 ·intro hlt
  have:0< normSq e*ccr B H:=by rw [hl];linarith
  exact pos_of_mul_pos_right this he.le
 ·intro h
  have:0< normSq e*ccr B H:=mulPos he h
  rw[hl] at this
  linarith
lemma eqOSR {Y:Finset ℂ} {o e x y:ℂ} (hoH:o∈convexHull ℝ (Y:Set ℂ))
  (hxe:IsHV Y x) (hye:IsHV Y y) (hs:0< ccr e (x-o)) (ht:0< ccr e (y-o))
  (h0:ccr (x-o) (y-o)=0):x=y:=by
 have hox:o≠x:=by rintro rfl;rw [sub_self] at hs;simp [crE] at hs
 have hoy:o≠y:=by rintro rfl;rw [sub_self] at ht;simp [crE] at ht
 set s:=ccr e (x-o)
 set t:=ccr e (y-o)
 have hj:=crJ e (x-o) (y-o)
 rw[h0] at hj
 have hj':(t:ℂ)*(x-o)=(s:ℂ)*(y-o):=by
  have:ccr (y-o) e=-t:=by rw [crS]
  rw[this] at hj;push_cast at hj;linear_combination -hj
 have hK:=convex_convexHull ℝ (Y:Set ℂ)
 rcases lt_trichotomy s t with hst | hst | hst
 ·exfalso
  refine noEC hK hoH hye.1 hye.1 (a:=1-s/t) (b:=s/t) (c:=0)
   (by rw [sub_pos,div_lt_one ht];exact hst) (div_pos hs ht) le_rfl (by ring) ?_ hox hxe
  have ht':(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  calc
   x=(t:ℂ)⁻¹*((t:ℂ)*(x-o))+o:=by field_simp;ring
   _=_:=by rw [hj'];push_cast;field_simp;ring
 ·rw [hst] at hj'
  have ht':(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  have:=mul_left_cancel₀ ht' hj'
  exact sub_left_injective this
 ·exfalso
  refine noEC hK hoH hxe.1 hxe.1 (a:=1-t/s) (b:=t/s) (c:=0)
   (by rw [sub_pos,div_lt_one hs];exact hst) (div_pos ht hs) le_rfl (by ring) ?_ hoy hye
  have hs':(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  calc
   y=(s:ℂ)⁻¹*((s:ℂ)*(y-o))+o:=by field_simp;ring
   _=_:=by rw [←hj'];push_cast;field_simp;ring
theorem exA (Y:Finset ℂ) {a1 a2 b o:ℂ} (ha1:IsHV Y a1) (ha2:IsHV Y a2)
  (hb:IsHV Y b) (ho:o∈openSegment ℝ a1 a2) (hbp:0< ccr (a2-o) (b-o)):
  ∃h:ℂ,∃L1' L2':List ℂ,
   (∀z∈(a2 :: L1') ++ (h :: L2'),z∈Y)∧((a2 :: L1') ++ (h :: L2')).Nodup ∧
   (a2 :: L1').getLast (by simp)=b∧(h :: L2').getLast (by simp)=a1 ∧
   ((a2 :: L1') ++ (h :: L2')).IsChain
    (fun g g'=>(∀y∈Y,0≤ ccr (g'-g) (y-g))∧0< ccr (g'-g) (o-g)) ∧
   (∀g∈(a2 :: L1') ++ (h :: L2'),g≠b→ g≠h→0< ccr (h-b) (g-b)) ∧
   (∀g∈(a2 :: L1') ++ (h :: L2'),g=a1∨g=a2∨0< ccr (a2-o) (g-o)):=by
 classical
 have hoH:o∈convexHull ℝ (Y:Set ℂ):=
  (convex_convexHull ℝ _).openSegment_subset ha1.1 ha2.1 ho
 obtain ⟨α,β,hα,hβ,hαβ,hoe⟩:=ho
 have hoe':o=(α:ℂ)*a1+(β:ℂ)*a2:=by
  rw[←hoe,Complex.real_smul,Complex.real_smul]
 have hαβ':(α:ℂ)+β=1:=by exact_mod_cast hαβ
 set e:=a2-o with he
 have hαe:(α:ℂ)*(a1-o)=-((β:ℂ)*e):=by
  rw[he,hoe'];linear_combination (-((α:ℂ)*a1+(β:ℂ)*a2))*hαβ'
 have hcra1:∀z,α*ccr z (a1-o)=β*ccr e z:=by
  intro z
  rw[←crSR,hαe]
  simp only[crE,neg_re,neg_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
 have hea1:ccr e (a1-o)=0:=by
  have:=hcra1 e
  rw[cr_self'] at this
  have h0:α*ccr e (a1-o)=0:=by rw [this,mul_zero]
  exact (mul_eq_zero.1 h0).resolve_left hα.ne'
 have hea2:ccr e (a2-o)=0:=cr_self' e
 have ha12:a1≠a2:=by
  rintro rfl
  have:e=0:=by
   have h1:(α:ℂ)*e=-((β:ℂ)*e):=hαe
   have h2:((α:ℂ)+β)*e=0:=by linear_combination h1
   rwa [hαβ',one_mul] at h2
  rw[this] at hbp;simp [crE] at hbp
 set φ:ℂ→ℝ:=fun z=>-(conj e*(z-o)).re/ccr e (z-o) with hφ
 set V:=Y.filter (fun z=>IsHV Y z∧0< ccr e (z-o)) with hVdef
 have hV:∀z,z∈V↔z∈Y∧IsHV Y z∧0< ccr e (z-o):=fun z=>by
  rw[hVdef,mem_filter]
 have hbV:b∈V:=(hV b).2 ⟨hb.mem,hb,hbp⟩
 have hφlt:∀x∈V,∀y∈V,φ x<φ y↔0< ccr (x-o) (y-o):=fun x hx y hy =>
  phLI ((hV x).1 hx).2.2 ((hV y).1 hy).2.2
 have hi8:∀x∈V,∀y∈V,ccr (x-o) (y-o)=0→ x=y:=fun x hx y hy h0 =>
  eqOSR hoH ((hV x).1 hx).2.1 ((hV y).1 hy).2.1 ((hV x).1 hx).2.2
   ((hV y).1 hy).2.2 h0
 set l:=V.toList.mergeSort (fun x y=>decide (φ x≤φ y)) with hl
 have hl12:∀z,z∈l↔z∈V:=fun z=>by
  rw[(List.mergeSort_perm _ _).mem_iff,Finset.mem_toList]
 have hlnd:l.Nodup:=(List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList V)
 have hl14:l.Pairwise (fun x y=>φ x<φ y):=by
  have hp:=List.pairwise_mergeSort (le:=fun x y=>decide (φ x≤φ y))
   (fun a b c hab hbc=>by simp only [decide_eq_true_eq] at *;linarith)
   (fun a b=>by simp only [Bool.or_eq_true,decide_eq_true_eq];exact le_total _ _) V.toList
  refine (hp.and hlnd).imp_of_mem fun {x y} hx hy hxy=>?_
  simp only[decide_eq_true_eq] at hxy
  rcases hxy.1.lt_or_eq with h1 | h1
  ·exact h1
  ·exfalso
   have hx':=(hl12 x).1 hx
   have hy':=(hl12 y).1 hy
   apply hxy.2
   apply hi8 x hx' y hy'
   have hl1:=crL e (x-o) (y-o)
   have hφx:φ x=-(conj e*(x-o)).re/ccr e (x-o):=rfl
   have hφy:φ y=-(conj e*(y-o)).re/ccr e (y-o):=rfl
   rw[hφx,hφy,div_eq_div_iff ((hV x).1 hx').2.2.ne' ((hV y).1 hy').2.2.ne'] at h1
   have he0:0< normSq e:=by
    rw[normSq_pos];rintro h0;rw [h0] at hbp;simp [crE] at hbp
   have:normSq e*ccr (x-o) (y-o)=0:=by rw [hl1];linarith
   exact (mul_eq_zero.1 this).resolve_left he0.ne'
 have hlne:l≠[]:=fun h0=>by
  have:=(hl12 b).2 hbV
  rw[h0] at this;simp at this
 set Rel:ℂ→ℂ→ Prop:=fun g g'=>IsHV Y g∧IsHV Y g'∧0< ccr (g-o) (g'-o) ∧
  ∀v∈Y,IsHV Y v→¬(0< ccr (g-o) (v-o)∧0< ccr (v-o) (g'-o)) with hRel
 have hV3:∀x∈V,0< ccr e (x-o):=fun x hx=>((hV x).1 hx).2.2
 have hV1:∀x∈V,IsHV Y x:=fun x hx=>((hV x).1 hx).2.1
 have hc9:l.IsChain Rel:=by
  refine (isCAM (isCG φ l hl14)).imp fun x y hxy=>?_
  obtain ⟨⟨hlt,hg1⟩,hx,hy⟩:=hxy
  have hx':=(hl12 x).1 hx
  have hy':=(hl12 y).1 hy
  have hcxy:=(hφlt x hx' y hy').1 hlt
  refine ⟨hV1 x hx',hV1 y hy',hcxy,fun v hvY hv ⟨h1,h2⟩=>?_⟩
  have hvV:v∈V:=(hV v).2 ⟨hvY,hv,coP2 (hV3 x hx') (hV3 y hy') hcxy h1 h2⟩
  have:=hg1 v ((hl12 v).2 hvV)
  have c1:=(hφlt x hx' v hvV).2 h1
  have c2:=(hφlt v hvV y hy').2 h2
  rcases this with h | h<;>linarith
 obtain ⟨hd,t,hlht⟩:=List.exists_cons_of_ne_nil hlne
 have hf10:Rel a2 hd:=by
  have hdl:hd∈l:=by rw [hlht];simp
  have hd':=(hl12 hd).1 hdl
  refine ⟨ha2,hV1 hd hd',hV3 hd hd',fun v hvY hv ⟨h1,h2⟩=>?_⟩
  have hvV:v∈V:=(hV v).2 ⟨hvY,hv,h1⟩
  have hvl:=(hl12 v).2 hvV
  rw[hlht] at hvl
  rcases List.mem_cons.1 hvl with rfl | hvt
  ·rw [cr_self'] at h2;exact lt_irrefl _ h2
  ·have hs':=hl14
   rw[hlht] at hs'
   have c1:=(List.pairwise_cons.1 hs').1 v hvt
   have c2:=(hφlt v hvV hd hd').2 h2
   linarith
 have hp11:∀z,0< ccr e (z-o)↔0< ccr (z-o) (a1-o):=by
  intro z
  have hz:=hcra1 (z-o)
  constructor
  ·intro h
   have:0<α*ccr (z-o) (a1-o):=by rw [hz];positivity
   exact pos_of_mul_pos_right this hα.le
  ·intro h
   have:0<β*ccr e (z-o):=by rw [←hz];positivity
   exact pos_of_mul_pos_right this hβ.le
 have hl6:Rel (l.getLast hlne) a1:=by
  have hltl:l.getLast hlne∈l:=List.getLast_mem hlne
  have hlt':=(hl12 _).1 hltl
  refine ⟨hV1 _ hlt',ha1,(hp11 _).1 (hV3 _ hlt'),fun v hvY hv ⟨h1,h2⟩=>?_⟩
  have hvV:v∈V:=(hV v).2 ⟨hvY,hv,(hp11 v).2 h2⟩
  have hvl:=(hl12 v).2 hvV
  have hs19:=List.dropLast_append_getLast hlne
  have hs':=hl14
  rw[←hs19] at hvl hs'
  rcases List.mem_append.1 hvl with hvd | hvd
  ·have c1:=(List.pairwise_append.1 hs').2.2 v hvd (l.getLast hlne) (by simp)
   have c2:=(hφlt _ hlt' v hvV).2 h1
   linarith
  ·simp only [List.mem_singleton] at hvd
   rw[hvd,cr_self'] at h1;exact lt_irrefl _ h1
 have hcA:(a2 :: (l ++ [a1])).IsChain Rel:=by
  rw[←List.cons_append,List.isChain_append]
  refine ⟨?_,List.isChain_singleton _,?_⟩
  ·rw [List.isChain_cons]
   refine ⟨fun y hy=>?_,hc9⟩
   rw[hlht] at hy
   simp only[List.head?_cons,Option.mem_some_iff] at hy
   exact hy ▸ hf10
  ·intro x hx y hy
   rw[List.getLast?_eq_some_getLast (by simp),List.getLast_cons hlne,
    Option.mem_some_iff] at hx
   simp only[List.head?_cons,Option.mem_some_iff] at hy
   rw[←hx,←hy];exact hl6
 have hA01:∀g∈a2 :: (l ++ [a1]),g=a1∨g=a2∨g∈V:=by
  intro g hg
  simp only[List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hg
  rcases hg with hg | hg | hg
  ·exact Or.inr (Or.inl hg)
  ·exact Or.inr (Or.inr ((hl12 g).1 hg))
  ·exact Or.inl hg
 have hnA:(a2 :: (l ++ [a1])).Nodup:=by
  rw[List.nodup_cons,List.nodup_append]
  refine ⟨?_,hlnd,List.nodup_singleton _,?_⟩
  ·intro hm
   rcases List.mem_append.1 hm with hm | hm
   ·have:=hV3 a2 ((hl12 a2).1 hm);rw [hea2] at this;exact lt_irrefl _ this
   ·simp only [List.mem_singleton] at hm;exact ha12 hm.symm
  ·intro x hx y hy hxy
   simp only[List.mem_singleton] at hy
   rw[hxy,hy] at hx
   have:=hV3 a1 ((hl12 a1).1 hx);rw [hea1] at this;exact lt_irrefl _ this
 obtain ⟨s,t',hst⟩:=List.append_of_mem ((hl12 b).2 hbV)
 have hne':t' ++ [a1]≠[]:=by simp
 obtain ⟨h,L2',hL2⟩:=List.exists_cons_of_ne_nil hne'
 have hA0:(a2 :: (s ++ [b])) ++ (h :: L2')=a2 :: (l ++ [a1]):=by
  rw[←hL2,hst];simp
 have hbh:Rel b h:=by
  have:=hcA
  rw[←hA0,List.isChain_append] at this
  refine this.2.2 b ?_ h (by simp)
  rw[←List.cons_append,List.getLast?_append_of_ne_nil _ (by simp)];simp
 have hs4:=suONB hoH hbh.1 hbh.2.1 hbh.2.2.1 hbh.2.2.2
 refine ⟨h,s ++ [b],L2',?_,?_,?_,?_,?_,?_,?_⟩
 ·rw [hA0]
  intro z hz
  rcases hA01 z hz with rfl | rfl | hz
  exacts [ha1.mem,ha2.mem,((hV z).1 hz).1]
 ·rw [hA0];exact hnA
 ·simp
 ·have h1:(h :: L2').getLast?=some a1:=by rw [←hL2];simp
  rw[List.getLast?_eq_some_getLast (by simp)] at h1
  exact Option.some_injective _ h1
 ·rw [hA0]
  exact hcA.imp fun {g g'} hr=>suONB hoH hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
 ·intro g hg hgb hgh
  rw[hA0] at hg
  have hgH:IsHV Y g:=by
   rcases hA01 g hg with rfl | rfl | hg
   exacts [ha1,ha2,hV1 g hg]
  rcases (hs4.1 g hgH.mem).lt_or_eq with h1 | h1
  ·exact h1
  ·exfalso
   rcases eqOCE hbh.1 hbh.2.1 hgH hs4.2 h1.symm with h2 | h2
   exacts [hgb h2,hgh h2]
 ·rw [hA0]
  intro g hg
  rcases hA01 g hg with rfl | rfl | hg
  exacts [Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr (hV3 g hg))]
lemma crC {a1 a2 o:ℂ} (ho:o∈openSegment ℝ a1 a2):ccr (a2-o) (a1-o)=0:=by
 obtain ⟨α,β,-,-,hαβ,hoe⟩:=ho
 rw[←hoe,Complex.real_smul,Complex.real_smul]
 have hb:β=1-α:=by linarith
 subst hb
 simp only[crE,sub_re,sub_im,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
 ring
theorem unPM (Y:Finset ℂ) (hsep:∀x∈Y,∀y∈Y,x≠y→1≤ dist x y)
  {a1 a2 b b' o:ℂ} (ha1:IsHV Y a1) (ha2:IsHV Y a2) (hb:IsHV Y b) (hb'h:IsHV Y b')
  (ho:o∈openSegment ℝ a1 a2)
  (hbp:0< ccr (a2-o) (b-o)) (hb'n:ccr (a2-o) (b'-o)<0)
  {P' Q':List ℂ} (hPY:∀z∈a1 :: P',z∈Y) (hPl:(a1 :: P').getLast (by simp)=a2)
  (hQY:∀z∈b :: Q',z∈Y) (hQl:(b :: Q').getLast (by simp)=b')
  (hPc:(a1 :: P').IsChain (fun x y=>dist x y=1))
  (hQc:(b :: Q').IsChain (fun x y=>dist x y=1))
  (hd12:∀x∈a1 :: P',∀y∈b :: Q',x≠y):False:=by
 obtain ⟨h,L1',L2',hAY,hnd,hL1,hL2,hc8,hs25,hs13⟩:=
  exA Y ha1 ha2 hb ho hbp
 obtain ⟨u1,hu1⟩:=exOE ha1
 obtain ⟨u2,hu2⟩:=exOE ha2
 obtain ⟨w',hw'⟩:=exOE hb'h
 have hc10:=crC ho
 refine paC Y hPY hPl hQY hQl ?_ hAY hnd hL1 hL2 hc8 hs25 hu1 hu2 hw' ho ?_
 ·have hP':P'≠[]:=by
   rintro rfl
   simp only[List.getLast_singleton] at hPl
   subst hPl
   rw[openSegment_same,mem_singleton_iff] at ho
   subst ho
   rw[sub_self] at hbp;simp [crE] at hbp
  have hQ':Q'≠[]:=by
   rintro rfl
   simp only[List.getLast_singleton] at hQl
   subst hQl
   linarith
  rw[Set.disjoint_left]
  intro z hzP hzQ
  rcases mePOC _ _ (isCAM hPc) z hzP with
   ⟨hn,-⟩ | ⟨x,y,⟨hxy,hx,hy⟩,hz1⟩
  ·exact hP' hn
  rcases mePOC _ _ (isCAM hQc) z hzQ with
   ⟨hn,-⟩ | ⟨x',y',⟨hxy',hx',hy'⟩,hz2⟩
  ·exact hQ' hn
  exact seID hsep (hPY x hx) (hPY y hy) (hQY x' hx') (hQY y' hy') hxy hxy'
   (hd12 x hx x' hx') (hd12 x hx y' hy') (hd12 y hy x' hx') (hd12 y hy y' hy') hz1 hz2
 ·intro hm
  rcases hs13 b' hm with h1 | h1 | h1
  ·rw [h1,hc10] at hb'n;exact lt_irrefl _ hb'n
  ·rw [h1,cr_self'] at hb'n;exact lt_irrefl _ hb'n
  ·linarith
end
end Arc
section ContactRelease
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
lemma not_extreme_comb' {K:Set ℂ} (hK:Convex ℝ K) {x p q r:ℂ} (hp:p∈K) (hq:q∈K)
  (hr:r∈K) {a b c:ℝ} (ha:0< a) (hb:0≤ b) (hc:0≤ c) (hbc:0< b+c)
  (ha3:a+b+c=1) (hx:x=(a:ℂ)*p+(b:ℂ)*q+(c:ℂ)*r) (hpx:p≠x):
  x∉extremePoints ℝ K:=by
 rcases hb.lt_or_eq with hb | hb
 ·exact noEC hK hp hq hr ha hb hc ha3 hx hpx
 ·subst hb
  refine noEC hK hp hr hq ha (by linarith) le_rfl (by linarith) ?_ hpx
  rw[hx];push_cast;ring
theorem exists_release_C (Y:Finset ℂ) (hsep:∀x∈Y,∀y∈Y,x≠y→1≤ dist x y)
  (R:ℂ→ℂ→ Prop) (hRr:∀x,R x x) (hRs:∀x y,R x y→ R y x)
  (hRt:∀x y z,R x y→ R y z→ R x z)
  (hp5:∀x∈Y,∀y∈Y,R x y→∃P':List ℂ,(∀z∈x :: P',z∈Y∧R x z) ∧
   (x :: P').getLast (by simp)=y∧(x :: P').IsChain (fun a b=>dist a b=1))
  (hdis:∃x∈Y,∃y∈Y,¬R x y):
  ∃S:Finset ℂ,S⊆Y∧(∀p∈S,∀q∈Y,R p q→ q∈S)∧S.Nonempty ∧
   (∃q∈Y,q∉S)∧∃c:ℂ,c≠0 ∧
    ∀p∈S,∀q∈Y,q∉S→ IsHV Y p→ IsHV Y q→(conj (p-q)*c).re<0:=by
 classical
 obtain ⟨x,hx,y,hy,hxy⟩:=hdis
 by_cases hI:∃x0∈Y,∀p∈Y,∀p'∈Y,R x0 p→ R x0 p'→ IsHV Y p→ IsHV Y p'→ p=p'
 ·
  obtain ⟨x0,hx0,huniq⟩:=hI
  have hm9:∃q∈Y,¬R x0 q:=by
   by_cases h1:R x0 x
   ·exact ⟨y,hy,fun h2=>hxy (hRt _ _ _ (hRs _ _ h1) h2)⟩
   ·exact ⟨x,hx,h1⟩
  obtain ⟨q0,hq0,hq0n⟩:=hm9
  have hS:∀z,z∈Y.filter (R x0)↔z∈Y∧R x0 z:=fun z=>mem_filter
  refine ⟨Y.filter (R x0),Finset.filter_subset _ _,fun p hp q hq hpq =>
   (hS q).2 ⟨hq,hRt _ _ _ ((hS p).1 hp).2 hpq⟩,⟨x0,(hS x0).2 ⟨hx0,hRr x0⟩⟩,
   ⟨q0,hq0,fun h=>hq0n ((hS q0).1 h).2⟩,?_⟩
  by_cases hT:∃t∈Y.filter (R x0),IsHV Y t
  ·obtain ⟨t,htS,htH⟩:=hT
   obtain ⟨u,hu⟩:=exOE htH
   have hq0t:q0≠t:=fun h=>hq0n (h ▸ ((hS t).1 htS).2)
   refine ⟨-u,fun hu0=>?_,fun p hp q hq hqS hpH hqH=>?_⟩
   ·rw [neg_eq_zero] at hu0
    have:=hu q0 hq0 hq0t
    rw[hu0] at this;simp at this
   ·have hpt:p=t:=huniq p ((hS p).1 hp).1 t ((hS t).1 htS).1 ((hS p).1 hp).2
     ((hS t).1 htS).2 hpH htH
    subst hpt
    have:=hu q hq (fun h=>hqS (h ▸ hp))
    have e:(conj (p-q)*-u).re=(conj u*(q-p)).re:=by
     simp only[mul_re,conj_re,conj_im,neg_re,neg_im,sub_re,sub_im];ring
    rw[e];exact this
  ·push_neg at hT
   exact ⟨1,one_ne_zero,fun p hp q hq hqS hpH hqH=>absurd hpH (hT p hp)⟩
 push_neg at hI
 obtain ⟨t,htY,-,-,hyt,-,htH,-,-⟩:=hI y hy
 have hxt:¬R x t:=fun h=>hxy (hRt _ _ _ h (hRs _ _ hyt))
 obtain ⟨u,hu⟩:=exOE htH
 set e:=I*u with he
 have he8:∀z∈Y,z≠t→0< ccr e (z-t):=by
  intro z hz hzt
  have:=hu z hz hzt
  have e1:ccr e (z-t)=-(conj u*(z-t)).re:=by
   rw[he];simp only [crE,mul_re,mul_im,I_re,I_im,conj_re,conj_im,sub_re,sub_im]
   ring
  rw[e1];linarith
 set ψ:ℂ→ℝ:=fun z=>-(conj e*(z-t)).re/ccr e (z-t) with hψdef
 set K:=Y.filter (fun z=> R x z∧IsHV Y z) with hKdef
 have hK:∀z,z∈K↔z∈Y∧R x z∧IsHV Y z:=fun z=>by rw [hKdef,mem_filter]
 have hKt:∀z∈K,z≠t:=fun z hz h=>hxt (h ▸ ((hK z).1 hz).2.1)
 have hK2:∀z∈K,0< ccr e (z-t):=fun z hz=>he8 z ((hK z).1 hz).1 (hKt z hz)
 obtain ⟨p1,hp1Y,p2,hp2Y,hxp1,hxp2,hp1H,hp2H,hp12⟩:=hI x hx
 have hp1K:p1∈K:=(hK p1).2 ⟨hp1Y,hxp1,hp1H⟩
 have hp2K:p2∈K:=(hK p2).2 ⟨hp2Y,hxp2,hp2H⟩
 obtain ⟨a1,ha1K,hm4⟩:=K.exists_max_image ψ ⟨p1,hp1K⟩
 obtain ⟨a2,ha2K,hm8⟩:=K.exists_min_image ψ ⟨p1,hp1K⟩
 have hψ:∀z∈K,∀w∈K,ψ z<ψ w↔0< ccr (z-t) (w-t):=fun z hz w hw =>
  phLI (hK2 z hz) (hK2 w hw)
 have htH':t∈convexHull ℝ (Y:Set ℂ):=htH.1
 obtain ⟨ha1Y,ha1R,ha1H⟩:=(hK a1).1 ha1K
 obtain ⟨ha2Y,ha2R,ha2H⟩:=(hK a2).1 ha2K
 have hc0:0< ccr (a2-t) (a1-t):=by
  rcases (hm8 a1 ha1K).lt_or_eq with h | h
  ·exact (hψ a2 ha2K a1 ha1K).1 h
  ·exfalso
   have e1:ψ p1=ψ p2:=by
    have:=hm4 p1 hp1K;have:=hm8 p1 hp1K
    have:=hm4 p2 hp2K;have:=hm8 p2 hp2K
    linarith
   have h1:¬0< ccr (p1-t) (p2-t):=fun h'=>by
    have:=(hψ p1 hp1K p2 hp2K).2 h';linarith
   have h2:¬0< ccr (p2-t) (p1-t):=fun h'=>by
    have:=(hψ p2 hp2K p1 hp1K).2 h';linarith
   rw[crS] at h2
   have h0:ccr (p1-t) (p2-t)=0:=by linarith [not_lt.1 h1,not_lt.1 h2]
   exact hp12 (eqOSR htH' hp1H hp2H (hK2 p1 hp1K) (hK2 p2 hp2K) h0)
 have ha12:a1≠a2:=by
  rintro h;rw [h,crS] at hc0
  have:ccr (a2-t) (a2-t)=0:=cr_self' _
  linarith
 set σ:ℂ→ℝ:=fun z=>ccr (a1-a2) (z-a2) with hσdef
 have hσt:σ t=ccr (a2-t) (a1-t):=by
  rw[hσdef];simp only [crE,sub_re,sub_im];ring
 have hf3:∀z∈K,σ z≤0:=by
  intro z hz
  by_contra hp8
  push_neg at hp8
  obtain ⟨hzY,-,hzH⟩:=(hK z).1 hz
  set c0:=ccr (a2-t) (a1-t) with hc0def
  set A:=ccr (z-t) (a1-t) with hA
  set B:=ccr (a2-t) (z-t) with hB
  have hA0:0≤ A:=by
   by_contra h;push_neg at h
   have:0< ccr (a1-t) (z-t):=by rw [crS];linarith
   have:=(hψ a1 ha1K z hz).2 this
   linarith[hm4 z hz]
  have hB0:0≤ B:=by
   by_contra h;push_neg at h
   have:0< ccr (z-t) (a2-t):=by rw [crS];linarith
   have:=(hψ z hz a2 ha2K).2 this
   linarith[hm8 z hz]
  have hσz:σ z=c0-A-B:=by
   rw[hσdef,hc0def,hA,hB];simp only [crE,sub_re,sub_im];ring
  have hcr:=cramer (a2-t) (a1-t) (z-t)
  rw[←hc0def,←hA,←hB] at hcr
  have hAB:0< A+B:=by
   rcases (add_nonneg hA0 hB0).lt_or_eq with h | h
   ·exact h
   ·exfalso
    have hA':A=0:=by linarith
    have hB':B=0:=by linarith
    rw[hA',hB'] at hcr
    push_cast at hcr
    have:(c0:ℂ)*(z-t)=0:=by rw [hcr];ring
    rcases mul_eq_zero.1 this with h1 | h1
    ·exact hc0.ne' (by exact_mod_cast h1)
    ·exact hKt z hz (sub_eq_zero.1 h1)
  have hc0':(c0:ℂ)≠0:=by exact_mod_cast hc0.ne'
  refine not_extreme_comb' (convex_convexHull ℝ (Y:Set ℂ)) htH' ha2H.1 ha1H.1
   (a:=1-(A+B)/c0) (b:=A/c0) (c:=B/c0)
   (by rw [sub_pos,div_lt_one hc0];linarith) (div_nonneg hA0 hc0.le)
   (div_nonneg hB0 hc0.le) (by rw [←add_div];exact div_pos hAB hc0) (by ring) ?_
   (fun h=>hKt z hz h.symm) hzH
  calc
   z=(c0:ℂ)⁻¹*((c0:ℂ)*(z-t))+t:=by field_simp;ring
   _=_:=by rw [hcr];push_cast;field_simp;ring
 set o:=(a1+a2)/2 with ho
 have ho3:o∈openSegment ℝ a2 a1:=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by
   rw[ho,Complex.real_smul,Complex.real_smul];push_cast;ring⟩
 have hs13:∀z,ccr (a1-o) (z-o)=σ z/2:=by
  intro z;rw [ho,hσdef]
  simp only[crE,sub_re,sub_im,add_re,add_im,div_ofNat_re,div_ofNat_im];ring
 have hnS1:∀w∈Y,IsHV Y w→0<σ w→¬R x w:=fun w hwY hwH hwσ hRw=>by
  have:=hf3 w ((hK w).2 ⟨hwY,hRw,hwH⟩);linarith
 set S:=Y.filter (fun z=>∃w∈Y,IsHV Y w∧0<σ w∧R w z) with hSdef
 have hS:∀z,z∈S↔z∈Y∧∃w∈Y,IsHV Y w∧0<σ w∧R w z:=fun z=>by
  rw[hSdef,mem_filter]
 refine ⟨S,Finset.filter_subset _ _,fun p hp q hq hpq=>?_,⟨t,(hS t).2 ⟨htY,t,htY,htH,
  hσt ▸ hc0,hRr t⟩⟩,⟨a1,ha1Y,fun h=>?_⟩,-(I*(a1-a2)),?_,?_⟩
 ·obtain ⟨-,w,hwY,hwH,hwσ,hRw⟩:=(hS p).1 hp
  exact (hS q).2 ⟨hq,w,hwY,hwH,hwσ,hRt _ _ _ hRw hpq⟩
 ·obtain ⟨-,w,hwY,hwH,hwσ,hRw⟩:=(hS a1).1 h
  exact hnS1 w hwY hwH hwσ (hRt _ _ _ ha1R (hRs _ _ hRw))
 ·intro h0
  rw[neg_eq_zero,mul_eq_zero] at h0
  rcases h0 with h0 | h0
  ·exact I_ne_zero h0
  ·exact ha12 (sub_eq_zero.1 h0)
 ·intro p hp q hq hqS hpH hqH
  have hσq:σ q≤0:=by
   by_contra h;push_neg at h
   exact hqS ((hS q).2 ⟨hq,q,hq,hqH,h,hRr q⟩)
  obtain ⟨hpY,w,hwY,hwH,hwσ,hRwp⟩:=(hS p).1 hp
  have hσp:0<σ p:=by
   by_contra hle
   push_neg at hle
   rcases hle.lt_or_eq with hlt | heq
   ·obtain ⟨P',hP8,hPl,hPc⟩:=hp5 a2 ha2Y a1 ha1Y (hRt _ _ _ (hRs _ _ ha2R) ha1R)
    obtain ⟨Q',hQ3,hQl,hQc⟩:=hp5 w hwY p hpY hRwp
    refine unPM Y hsep ha2H ha1H hwH hpH ho3 (by rw [hs13];linarith)
     (by rw [hs13];linarith) (fun z hz=>(hP8 z hz).1) hPl
     (fun z hz=>(hQ3 z hz).1) hQl hPc hQc ?_
    intro z hz z' hz' hzz
    apply hnS1 w hwY hwH hwσ
    have h1:=(hP8 z hz).2
    have h2:=(hQ3 z' hz').2
    rw[←hzz] at h2
    exact hRt _ _ _ ha2R (hRt _ _ _ h1 (hRs _ _ h2))
   ·have hκ:0< ccr (a1-a2) (t-a2):=by
     have:=hc0;rw [←hσt] at this;exact this
    rcases eqOCE ha2H ha1H hpH hκ heq with h | h
    ·exact hnS1 w hwY hwH hwσ (hRt _ _ _ ha2R (h ▸ hRs _ _ hRwp))
    ·exact hnS1 w hwY hwH hwσ (hRt _ _ _ ha1R (h ▸ hRs _ _ hRwp))
  have e1:(conj (p-q)*-(I*(a1-a2))).re=-(σ p-σ q):=by
   rw[hσdef]
   simp only[crE,mul_re,mul_im,neg_re,neg_im,I_re,I_im,conj_re,conj_im,sub_re,
    sub_im]
   ring
  rw[e1];linarith
end
end ContactRelease
end E99.Release
end
section
/-
This file contains declarations and passages of
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean and Erdos99Proof/Core03.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: the declarations toC, isHV_toC and contactRel and the middle part of the proof of
exists_release are taken from the source and adapted to the namespace and the names of this
file; all other text of this file is new.

Matching normalization adaptation: isContactMinimal_image now uses preservation of
diameter matching when transporting the restricted selector to a conservative image.
-/
/-
# Erdős Problem 99: the skeleton of a contact-minimal minimizer and the hypotheses of Theorem E

Written by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

This file uses `Interface.lean` (experiment E-26), `ContactMinimal.lean`
(E-12), `StrictStress.lean` (E-19) and `SkeletonRelease.lean` (N. Stewart's release
lemma, cut out by E-27) and does not compile alone. Check:
  oma_local_check.py assemble Joined.lean Interface.lean ContactMinimal.lean \
      StrictStress.lean SkeletonRelease.lean SkeletonEHyp.lean
  oma_local_check.py lemmas Joined.lean
The result of this check is recorded in the project note README-skeleton and the project log E-27.

The declarations `toC`, `isHV_toC` and `contactRel` and the middle part of the proof of
`exists_release` are taken from Naveen Stewart's Lean development Erdos-99-Partial (commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0, files Erdos99Proof/Core01.lean
and Erdos99Proof/Core03.lean); each place says so.
-/
namespace E99.Skeleton
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.StrictStress
noncomputable def skeleton (A:Finset ℝ²):Finset ℝ²:=
 A.filter (fun p=>∃q∈A,dist p q=1)
lemma meS {A:Finset ℝ²} {p:ℝ²}:
  p∈skeleton A↔p∈A∧∃q∈A,dist p q=1:=
 mem_filter
lemma skS (A:Finset ℝ²):skeleton A⊆A:=
 Finset.filter_subset _ _
lemma meSOD2 {A:Finset ℝ²} {p q:ℝ²} (hp:p∈A) (hq:q∈A)
  (hpq:dist p q=1):p∈skeleton A∧q∈skeleton A:=
 ⟨meS.mpr ⟨hp,q,hq,hpq⟩,meS.mpr ⟨hq,p,hp,(dist_comm q p).trans hpq⟩⟩
lemma exUNO {A:Finset ℝ²} {p:ℝ²} (hp:p∈skeleton A):
  ∃q∈skeleton A,dist p q=1:=by
 obtain ⟨hpA,q,hq,hpq⟩:=meS.mp hp
 exact ⟨q,(meSOD2 hpA hq hpq).2,hpq⟩
lemma exDED {A:Finset ℝ²} (hA:A.Nonempty):
  ∃p∈A,∃q∈A,dist p q=diam (A:Set ℝ²):=by
 obtain ⟨z,hz,hm4⟩:=Finset.exists_max_image (A ×ˢ A) (fun w:ℝ²×ℝ²=>dist w.1 w.2)
  (hA.product hA)
 obtain ⟨hz1,hz2⟩:=mem_product.mp hz
 refine ⟨z.1,hz1,z.2,hz2,le_antisymm
  (dist_le_diam_of_mem A.finite_toSet.isBounded hz1 hz2) ?_⟩
 refine diam_le_of_forall_dist_le dist_nonneg fun x hx y hy=>?_
 exact hm4 (x,y) (mem_product.mpr ⟨Finset.mem_coe.mp hx,Finset.mem_coe.mp hy⟩)
theorem meSOD {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  {p q:ℝ²} (hp:p∈A) (hq:q∈A) (hpq:dist p q=diam (A:Set ℝ²)):
  p∈skeleton A∧q∈skeleton A:=
 ⟨meS.mpr ⟨hp,exUNO2 hA hp hq hpq⟩,
  meS.mpr ⟨hq,exUNO2 hA hq hp ((dist_comm q p).trans hpq)⟩⟩
theorem diS {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  diam (skeleton A:Set ℝ²)=diam (A:Set ℝ²):=by
 refine le_antisymm
  (diam_mono (Finset.coe_subset.mpr (skS A)) A.finite_toSet.isBounded) ?_
 obtain ⟨p0,hp0,-⟩:=hA.1.2.1.2
 obtain ⟨p,hp,q,hq,hpq⟩:=exDED ⟨p0,hp0⟩
 obtain ⟨hpS,hqS⟩:=meSOD hA hp hq hpq
 rw[←hpq]
 exact dist_le_diam_of_mem (skeleton A).finite_toSet.isBounded hpS hqS
theorem skIS {n:ℕ} {A:Finset ℝ²} (hA:TrFM n A):
  Erdos99.IsSeparated (skeleton A):=fun x hx y hy hxy =>
 hA.2.1.1 x (skS A hx) y (skS A hy) hxy
theorem skNUT {n:ℕ} {A:Finset ℝ²} (hA:TrFM n A):
  ¬Erdos99.HasUnitTriangle (skeleton A):=by
 rintro ⟨a,ha,b,hb,c,hc,hab,hbc,hac⟩
 exact hA.2.2.2 ⟨a,skS A ha,b,skS A hb,c,skS A hc,
  hab,hbc,hac⟩
theorem ehDS {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  Erdos99.diam (skeleton A)=diam (A:Set ℝ²):=
 diS hA
theorem unES (A:Finset ℝ²):
  Erdos99.unitEdges (skeleton A)=Erdos99.unitEdges A:=by
 ext e
 simp only[Erdos99.unitEdges,Finset.mem_image,mem_filter,mem_product]
 constructor
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3⟩,rfl⟩
  exact ⟨z,⟨⟨skS A h1,skS A h2⟩,h3⟩,rfl⟩
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3⟩,rfl⟩
  exact ⟨z,⟨meSOD2 h1 h2 h3,h3⟩,rfl⟩
theorem diPES {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  Erdos99.diamPairs (skeleton A)=Erdos99.diamPairs A:=by
 have hd:Erdos99.diam (skeleton A)=Erdos99.diam A:=diS hA
 ext e
 simp only[Erdos99.diamPairs,Finset.mem_image,mem_filter,mem_product,hd]
 constructor
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3,h4⟩,rfl⟩
  exact ⟨z,⟨⟨skS A h1,skS A h2⟩,h3,h4⟩,rfl⟩
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3,h4⟩,rfl⟩
  exact ⟨z,⟨meSOD hA h1 h2 h4,h3,h4⟩,rfl⟩
lemma meHV {X:Finset ℝ²} {x:ℝ²}:
  x∈Erdos99.hullVertices X ↔
   x∈X∧x∈extremePoints ℝ (convexHull ℝ (X:Set ℝ²)):=by
 simp only[Erdos99.hullVertices,mem_filter]
lemma meEPO {X:Finset ℝ²} {a b:ℝ²} (ha:a∈X) (hb:b∈X)
  (hab:dist a b=diam (X:Set ℝ²)) (hne:a≠b):
  a∈extremePoints ℝ (convexHull ℝ (X:Set ℝ²)):=by
 have hD:diam (X:Set ℝ²)≠0:=by
  rw[←hab]
  exact (dist_pos.mpr hne).ne'
 have hsub:convexHull ℝ (X:Set ℝ²)⊆closedBall b (diam (X:Set ℝ²)):=by
  refine convexHull_min (fun x hx=>?_) (convex_closedBall b _)
  exact mem_closedBall.mpr
   (dist_le_diam_of_mem X.finite_toSet.isBounded hx (Finset.mem_coe.mpr hb))
 have hm5:a∈convexHull ℝ (X:Set ℝ²):=subset_convexHull ℝ _ (Finset.mem_coe.mpr ha)
 refine ⟨hm5,fun x₁ hx₁ x₂ hx₂ hx=>?_⟩
 by_contra h1
 have h12:x₁≠x₂:=by
  rintro rfl
  rw[openSegment_same,Set.mem_singleton_iff] at hx
  exact h1 hx.symm
 have hint:=(strictConvex_closedBall ℝ b (diam (X:Set ℝ²))).openSegment_subset
  (hsub hx₁) (hsub hx₂) h12 hx
 rw[interior_closedBall b hD,mem_ball,hab] at hint
 exact lt_irrefl _ hint
lemma exSOM {X:Finset ℝ²} {x:ℝ²}
  (hx:x∈frontier (convexHull ℝ (X:Set ℝ²))):
  ∃w:ℝ²,w≠0∧∀y∈X,⟪y-x,w⟫_ℝ≤0:=by
 have hxi:x∉interior (convexHull ℝ (X:Set ℝ²)):=hx.2
 have hxh:x∈convexHull ℝ (X:Set ℝ²):=by
  have h:=hx.1
  rwa [(X.finite_toSet.isCompact_convexHull ℝ).isClosed.closure_eq] at h
 by_cases hint:(interior (convexHull ℝ (X:Set ℝ²))).Nonempty
 ·obtain ⟨f,hf0,hf⟩:=geometric_hahn_banach_of_nonempty_interior_point
   (convex_convexHull ℝ (X:Set ℝ²)) hxi hint
  obtain ⟨g,hg⟩:∃g:ℝ²,∀z:ℝ²,⟪g,z⟫_ℝ=f z:=
   ⟨(InnerProductSpace.toDual ℝ ℝ²).symm f,fun z =>
    InnerProductSpace.toDual_symm_apply⟩
  refine ⟨g,fun h0=>hf0 ?_,fun y hy=>?_⟩
  ·ext z
   rw[←hg z,h0,inner_zero_left]
   rfl
  ·have h1:=hf y (subset_convexHull ℝ _ (Finset.mem_coe.mpr hy))
   rw[ipComm,ipSubR,hg,hg]
   linarith
 ·have hs18:affineSpan ℝ (X:Set ℝ²)≠⊤:=fun h =>
   hint (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr h)
  have hxs:x∈affineSpan ℝ (X:Set ℝ²):=convexHull_subset_affineSpan _ hxh
  have hdir:(affineSpan ℝ (X:Set ℝ²)).direction≠⊤:=fun h =>
   hs18 ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x,hxs⟩).mp h)
  have hp6:(affineSpan ℝ (X:Set ℝ²)).directionᗮ≠⊥:=fun h =>
   hdir (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨w,hw,hw0⟩:=(Submodule.ne_bot_iff _).mp hp6
  refine ⟨w,hw0,fun y hy=>le_of_eq ?_⟩
  have hm5:y-x∈(affineSpan ℝ (X:Set ℝ²)).direction:=
   AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ (Finset.mem_coe.mpr hy)) hxs
  exact Submodule.inner_right_of_mem_orthogonal hm5 hw
theorem skFON {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) {x:ℝ²}
  (hx:x∈skeleton A) (hxd:∀q∈A,dist x q≠diam (A:Set ℝ²)) (w:ℝ²) (hw:w≠0):
  ∃y∈skeleton A,dist x y=1∧0<⟪y-x,w⟫_ℝ:=by
 obtain ⟨hxA,hxu⟩:=meS.mp hx
 obtain ⟨q,hq,hxq,hp8⟩:=unNNI hA hxA hxd hxu w hw
 exact ⟨q,(meSOD2 hxA hq hxq).2,hxq,hp8⟩
theorem skB {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  ∀x∈skeleton A,x∈frontier (convexHull ℝ ((skeleton A:Finset ℝ²):Set ℝ²)) →
   ∃y∈skeleton A,dist x y=Erdos99.diam (skeleton A):=by
 intro x hx hfr
 rw[ehDS hA]
 by_contra hno
 have hxd:∀q∈A,dist x q≠diam (A:Set ℝ²):=fun q hq h =>
  hno ⟨q,(meSOD hA (skS A hx) hq h).2,h⟩
 obtain ⟨w,hw,hs30⟩:=exSOM hfr
 obtain ⟨y,hy,-,hp8⟩:=skFON hA hx hxd w hw
 exact absurd (hs30 y hy) (not_le.mpr hp8)
theorem meHVS {n:ℕ} {A:Finset ℝ²}
  (hA:IsContactMinimal n A) {x y:ℝ²} (hx:x∈A) (hy:y∈A)
  (hxy:dist x y=diam (A:Set ℝ²)):x∈Erdos99.hullVertices (skeleton A):=by
 obtain ⟨hxS,hyS⟩:=meSOD hA hx hy hxy
 have hne:x≠y:=by
  rintro rfl
  have h1:=onLD hA.1.2.1
  rw[dist_self] at hxy
  linarith
 exact meHV.mpr ⟨hxS,meEPO hxS hyS
  (hxy.trans (diS hA).symm) hne⟩
theorem meHVS2 {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  {x:ℝ²}:x∈Erdos99.hullVertices (skeleton A) ↔
   x∈A∧∃y∈A,dist x y=diam (A:Set ℝ²):=by
 constructor
 ·intro hx
  obtain ⟨hxS,hext⟩:=meHV.mp hx
  have hfr:x∈frontier (convexHull ℝ ((skeleton A:Finset ℝ²):Set ℝ²)):=
   ⟨subset_closure hext.1,fun hi =>
    Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hext⟩
  obtain ⟨y,hy,hxy⟩:=skB hA x hxS hfr
  exact ⟨skS A hxS,y,skS A hy,hxy.trans (ehDS hA)⟩
 ·rintro ⟨hx,y,hy,hxy⟩
  exact meHVS hA hx hy hxy
lemma onLD2 {n:ℕ} {A:Finset ℝ²} (hA:TrFM n A) (hn:3≤ n):
  1< diam (A:Set ℝ²):=by
 refine lt_of_le_of_ne (onLD hA.2.1) fun hD=>?_
 obtain ⟨p,hp,q,hq,hpq⟩:=hA.2.1.2
 have hc5:({p,q}:Finset ℝ²).card< A.card:=by
  have h2:=Finset.card_le_two (a:=p) (b:=q)
  have h3:=hA.1
  omega
 obtain ⟨z,hz,hzn⟩:=Finset.exists_mem_notMem_of_card_lt_card hc5
 have hzp:p≠z:=fun h=>hzn (by simp [h])
 have hzq:q≠z:=fun h=>hzn (by simp [h])
 have hd:∀a∈A,∀b∈A,a≠b→ dist a b=1:=fun a ha b hb hab =>
  le_antisymm (hD ▸ dist_le_diam_of_mem A.finite_toSet.isBounded ha hb)
   (hA.2.1.1 a ha b hb hab)
 exact hA.2.2.2 ⟨p,hp,q,hq,z,hz,hpq,hd q hq z hz hzq,hd p hp z hz hzp⟩
theorem skNC {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (hn:3≤ n):¬Collinear ℝ ((skeleton A:Finset ℝ²):Set ℝ²):=by
 intro hcol
 have hD:=onLD2 hA.1 hn
 have hd9:∀x∈skeleton A,∃y∈skeleton A,dist x y=diam (A:Set ℝ²):=by
  intro x hx
  by_contra hno
  have hxd:∀q∈A,dist x q≠diam (A:Set ℝ²):=fun q hq h =>
   hno ⟨q,(meSOD hA (skS A hx) hq h).2,h⟩
  obtain ⟨v,hv⟩:=(collinear_iff_of_mem (Finset.mem_coe.mpr hx)).mp hcol
  by_cases hv0:v=0
  ·obtain ⟨y,hy,hxy⟩:=exUNO hx
   obtain ⟨r,hr⟩:=hv y (Finset.mem_coe.mpr hy)
   rw[hr,hv0,smul_zero,zero_vadd,dist_self] at hxy
   exact zero_ne_one hxy
  ·obtain ⟨w,hw,hp6⟩:=exP hv0
   obtain ⟨y,hy,-,hp8⟩:=skFON hA hx hxd w hw
   obtain ⟨r,hr⟩:=hv y (Finset.mem_coe.mpr hy)
   rw[hr,vadd_eq_add,add_sub_cancel_right,ipSmL,hp6,mul_zero] at hp8
   exact lt_irrefl 0 hp8
 have ht6:∀a∈skeleton A,∀b∈skeleton A,∀c∈skeleton A,a≠b→ b≠c →
   Wbtw ℝ a b c→ False:=by
  intro a ha b hb c hc hab hbc hw
  obtain ⟨y,hy,hby⟩:=hd9 b hb
  have hs:Sbtw ℝ a b c:=⟨hw,hab.symm,hbc⟩
  have hlt:=hs.dist_lt_max_dist y
  have h1:dist a y≤ diam (A:Set ℝ²):=
   dist_le_diam_of_mem A.finite_toSet.isBounded (skS A ha) (skS A hy)
  have h2:dist c y≤ diam (A:Set ℝ²):=
   dist_le_diam_of_mem A.finite_toSet.isBounded (skS A hc) (skS A hy)
  rw[hby] at hlt
  exact absurd hlt (not_lt.mpr (max_le h1 h2))
 obtain ⟨p,hp,q,hq,hpq⟩:=hA.1.2.1.2
 obtain ⟨hpS,hqS⟩:=meSOD2 hp hq hpq
 obtain ⟨y,hy,hpy⟩:=hd9 p hpS
 have hpq':p≠q:=by
  rintro rfl
  rw[dist_self] at hpq
  exact zero_ne_one hpq
 have hpy':p≠y:=by
  rintro rfl
  rw[dist_self] at hpy
  linarith
 have hqy:q≠y:=by
  rintro rfl
  rw[hpq] at hpy
  linarith
 have hc31:Collinear ℝ ({p,q,y}:Set ℝ²):=hcol.subset (by
  intro z hz
  rcases hz with rfl | rfl | rfl
  ·exact hpS
  ·exact hqS
  ·exact hy)
 rcases hc31.wbtw_or_wbtw_or_wbtw with h | h | h
 ·exact ht6 p hpS q hqS y hy hpq' hqy h
 ·exact ht6 q hqS y hy p hpS hqy hpy'.symm h
 ·exact ht6 y hy p hpS q hqS hpy'.symm hpq' h
def IsG (A:Finset ℝ²) (δ:ℝ):Prop:=
 0<δ∧(∀p∈A,∀q∈A,p≠q→ dist p q≠1→1+δ≤ dist p q) ∧
  ∀p∈A,∀q∈A,p≠q→ dist p q≠diam (A:Set ℝ²) →
   dist p q+δ≤ diam (A:Set ℝ²)
lemma exPLO (F:Finset ℝ) (h:∀x∈F,0< x):
  ∃δ:ℝ,0<δ∧∀x∈F,δ≤ x:=by
 rcases F.eq_empty_or_nonempty with rfl | hne
 ·exact ⟨1,one_pos,fun x hx=>absurd hx (Finset.notMem_empty x)⟩
 ·exact ⟨F.min' hne,h _ (F.min'_mem hne),fun x hx=> F.min'_le x hx⟩
lemma exIG {A:Finset ℝ²} (hsep:∀p∈A,∀q∈A,p≠q→1≤ dist p q):
  ∃δ:ℝ,IsG A δ:=by
 classical
 obtain ⟨δ,hδ,hle⟩:=exPLO
  (((A ×ˢ A).filter (fun z:ℝ²×ℝ²=> z.1≠z.2∧dist z.1 z.2≠1)).image
    (fun z=>dist z.1 z.2-1) ∪
   ((A ×ˢ A).filter (fun z:ℝ²×ℝ²=>dist z.1 z.2≠diam (A:Set ℝ²))).image
    (fun z=>diam (A:Set ℝ²)-dist z.1 z.2)) (by
   intro x hx
   rcases Finset.mem_union.mp hx with hx | hx
   ·obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hzA,hne,h1⟩:=mem_filter.mp hz
    obtain ⟨hz1,hz2⟩:=mem_product.mp hzA
    exact sub_pos.mpr (lt_of_le_of_ne (hsep z.1 hz1 z.2 hz2 hne) (Ne.symm h1))
   ·obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hzA,h1⟩:=mem_filter.mp hz
    obtain ⟨hz1,hz2⟩:=mem_product.mp hzA
    exact sub_pos.mpr (lt_of_le_of_ne (dist_le_diam_of_mem A.finite_toSet.isBounded
     (Finset.mem_coe.mpr hz1) (Finset.mem_coe.mpr hz2)) h1))
 refine ⟨δ,hδ,fun p hp q hq hne h1=>?_,fun p hp q hq _ h1=>?_⟩
 ·have h:=hle (dist p q-1) (Finset.mem_union_left _ (Finset.mem_image.mpr
   ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hne,h1⟩,rfl⟩))
  linarith
 ·have h:=hle (diam (A:Set ℝ²)-dist p q) (Finset.mem_union_right _ (Finset.mem_image.mpr
   ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,h1⟩,rfl⟩))
  linarith
lemma abDSD {A:Finset ℝ²} {δ:ℝ} {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4) {p q:ℝ²} (hp:p∈A) (hq:q∈A):
  |dist (f p) (f q)-dist p q|<δ/2:=by
 have h1:=hf p hp
 have h2:=hf q hq
 have h3:dist (f p) (f q)≤ dist (f p) p+dist p q+dist q (f q):=dist_triangle4 _ _ _ _
 have h4:dist p q≤ dist p (f p)+dist (f p) (f q)+dist (f q) q:=dist_triangle4 _ _ _ _
 rw[dist_comm q (f q)] at h3
 rw[dist_comm p (f p)] at h4
 rw[abs_lt]
 constructor<;>linarith
lemma IsG.onLD3 {A:Finset ℝ²} {δ:ℝ} (hδ:IsG A δ) {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4) {p q:ℝ²} (hp:p∈A) (hq:q∈A) (hne:p≠q)
  (h1:dist p q≠1):1< dist (f p) (f q):=by
 have h:=abs_lt.mp (abDSD hf hp hq)
 have h2:=hδ.2.1 p hp q hq hne h1
 have h3:=hδ.1
 linarith[h.1]
lemma IsG.diLD {A:Finset ℝ²} {δ:ℝ} (hδ:IsG A δ) {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4) {p q:ℝ²} (hp:p∈A) (hq:q∈A) (hne:p≠q)
  (h1:dist p q≠diam (A:Set ℝ²)):dist (f p) (f q)< diam (A:Set ℝ²):=by
 have h:=abs_lt.mp (abDSD hf hp hq)
 have h2:=hδ.2.2 p hp q hq hne h1
 have h3:=hδ.1
 linarith[h.2]
lemma IsG.diEOI {A:Finset ℝ²} {δ:ℝ} (hδ:IsG A δ) {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4):
  ∀p∈A,∀q∈A,dist (f p) (f q)=1→ dist p q=1:=by
 intro p hp q hq h
 by_contra h1
 by_cases hne:p=q
 ·rw [hne,dist_self] at h
  exact zero_ne_one h
 ·exact absurd h (hδ.onLD3 hf hp hq hne h1).ne'
lemma IsG.diEDI {A:Finset ℝ²} {δ:ℝ} (hδ:IsG A δ)
  (hD:0< diam (A:Set ℝ²)) {f:ℝ²→ℝ²} (hf:∀p∈A,dist (f p) p<δ/4):
  ∀p∈A,∀q∈A,dist (f p) (f q)=diam (A:Set ℝ²)→ dist p q=diam (A:Set ℝ²):=by
 intro p hp q hq h
 by_contra h1
 by_cases hne:p=q
 ·rw [hne,dist_self] at h
  exact hD.ne h
 ·exact absurd h (hδ.diLD hf hp hq hne h1).ne
theorem locking {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) {δ:ℝ} (hδ:IsG A δ)
  (f:ℝ²→ℝ²) (hf:∀p∈A,dist (f p) p<δ/4):
  ((∀p∈A,∀q∈A,p≠q→1≤ dist (f p) (f q)) ∧
    ∀p∈A,∀q∈A,dist (f p) (f q)≤ diam (A:Set ℝ²)) ↔
   ((∀p∈A,∀q∈A,dist p q=1→ dist (f p) (f q)=1) ∧
    ∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
     dist (f p) (f q)=diam (A:Set ℝ²)):=by
 have hD:0< diam (A:Set ℝ²):=lt_of_lt_of_le one_pos (onLD hA.1.2.1)
 constructor
 ·rintro ⟨hsep,hle⟩
  exact hA.coP f hsep (hδ.diEOI hf) hle (hδ.diEDI hD hf)
 ·rintro ⟨hu,hd⟩
  refine ⟨fun p hp q hq hne=>?_,fun p hp q hq=>?_⟩
  ·by_cases h1:dist p q=1
   ·exact (hu p hp q hq h1).ge
   ·exact (hδ.onLD3 hf hp hq hne h1).le
  ·by_cases hne:p=q
   ·rw [hne,dist_self]
    exact hD.le
   ·by_cases h1:dist p q=diam (A:Set ℝ²)
    ·exact (hd p hp q hq h1).le
    ·exact (hδ.diLD hf hp hq hne h1).le
lemma inEC2 (x y:ℝ²):⟪x,y⟫_ℝ=x 0*y 0+x 1*y 1:=by
 simp only[PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,conj_trivial]
 ring
lemma inMIS (x y u c:ℝ²):
  ⟪x,u⟫_ℝ *⟪y,c⟫_ℝ-⟪y,u⟫_ℝ *⟪x,c⟫_ℝ =
   (x 0*y 1-x 1*y 0)*(u 0*c 1-u 1*c 0):=by
 rw[inEC2,inEC2,inEC2,inEC2]
 ring
lemma inPOD2 {x y z:ℝ²} {D:ℝ} (hxy:dist x y=D) (hzy:dist z y≤ D)
  (hzx:z≠x):0<⟪z-x,y-x⟫_ℝ:=by
 have h1:‖z-y‖^2=‖z-x‖^2-2*⟪z-x,y-x⟫_ℝ+‖y-x‖^2:=by
  rw[←norm_sub_sq_real,sub_sub_sub_cancel_right]
 have h2:‖z-y‖^2≤‖y-x‖^2:=by
  rw[←distN,←distN,dist_comm y x,hxy]
  exact pow_le_pow_left₀ dist_nonneg hzy 2
 have h3:0<‖z-x‖^2:=pow_pos (normPos.mpr (sub_ne_zero.mpr hzx)) 2
 linarith
theorem noSD {a a' b b' c:ℝ²} {D:ℝ}
  (haa:dist a a'=D) (hbb:dist b b'=D)
  (h1:dist a b≤ D) (h2:dist a b'≤ D) (h3:dist a' b≤ D) (h4:dist a' b'≤ D)
  (c1:⟪a-b,c⟫_ℝ<0) (c2:⟪a-b',c⟫_ℝ<0) (c3:⟪a'-b,c⟫_ℝ<0)
  (c4:⟪a'-b',c⟫_ℝ<0):False:=by
 have hne:∀{x y:ℝ²},⟪x-y,c⟫_ℝ<0→ y≠x:=by
  rintro x y h rfl
  rw[sub_self,inner_zero_left] at h
  exact lt_irrefl 0 h
 have hn4:∀x y:ℝ²,⟪y-x,c⟫_ℝ=-⟪x-y,c⟫_ℝ:=by
  intro x y
  rw[←inner_neg_left,neg_sub]
 have d1:0<⟪b-a,c⟫_ℝ:=by
  rw[hn4]
  linarith
 have d2:0<⟪b'-a,c⟫_ℝ:=by
  rw[hn4]
  linarith
 have d3:0<⟪b-a',c⟫_ℝ:=by
  rw[hn4]
  linarith
 have d4:0<⟪b'-a',c⟫_ℝ:=by
  rw[hn4]
  linarith
 have u1:0<⟪b-a,a'-a⟫_ℝ:=
  inPOD2 haa (by rw [dist_comm];exact h3) (hne c1)
 have u2:0<⟪b'-a,a'-a⟫_ℝ:=
  inPOD2 haa (by rw [dist_comm];exact h4) (hne c2)
 have u3:⟪b-a',a'-a⟫_ℝ<0:=by
  have h:=inPOD2 (x:=a') (y:=a) (z:=b) (D:=D)
   (by rw [dist_comm];exact haa)
   (by rw [dist_comm];exact h1) (hne c3)
  rw[←neg_sub a' a,inner_neg_right] at h
  linarith
 have u4:⟪b'-a',a'-a⟫_ℝ<0:=by
  have h:=inPOD2 (x:=a') (y:=a) (z:=b') (D:=D)
   (by rw [dist_comm];exact haa)
   (by rw [dist_comm];exact h2) (hne c4)
  rw[←neg_sub a' a,inner_neg_right] at h
  linarith
 have w1:⟪b-a,b'-b⟫_ℝ<0:=by
  have h:=inPOD2 (x:=b) (y:=b') (z:=a) hbb h2 (hne c1).symm
  rw[←neg_sub b a,inner_neg_left] at h
  linarith
 have w3:⟪b-a',b'-b⟫_ℝ<0:=by
  have h:=inPOD2 (x:=b) (y:=b') (z:=a') hbb h4 (hne c3).symm
  rw[←neg_sub b a',inner_neg_left] at h
  linarith
 have w2:0<⟪b'-a,b'-b⟫_ℝ:=by
  have h:=inPOD2 (x:=b') (y:=b) (z:=a) (D:=D)
   (by rw [dist_comm];exact hbb)
   h1 (hne c2).symm
  rw[←neg_sub b' a,←neg_sub b' b,inner_neg_neg] at h
  exact h
 have w4:0<⟪b'-a',b'-b⟫_ℝ:=by
  have h:=inPOD2 (x:=b') (y:=b) (z:=a') (D:=D)
   (by rw [dist_comm];exact hbb)
   h3 (hne c4).symm
  rw[←neg_sub b' a',←neg_sub b' b,inner_neg_neg] at h
  exact h
 have hP1:0<((b-a) 0*(b'-a') 1-(b-a) 1*(b'-a') 0) *
   ((a'-a) 0*c 1-(a'-a) 1*c 0):=by
  rw[←inMIS]
  nlinarith[mulPos u1 d4,mulPos (neg_pos.mpr u4) d1]
 have hP2:0<((b'-a) 0*(b-a') 1-(b'-a) 1*(b-a') 0) *
   ((a'-a) 0*c 1-(a'-a) 1*c 0):=by
  rw[←inMIS]
  nlinarith[mulPos u2 d3,mulPos (neg_pos.mpr u3) d2]
 have hQ1:0<((b'-a') 0*(b-a) 1-(b'-a') 1*(b-a) 0) *
   ((b'-b) 0*c 1-(b'-b) 1*c 0):=by
  rw[←inMIS]
  nlinarith[mulPos w4 d1,mulPos (neg_pos.mpr w1) d4]
 have hQ2:0<((b'-a) 0*(b-a') 1-(b'-a) 1*(b-a') 0) *
   ((b'-b) 0*c 1-(b'-b) 1*c 0):=by
  rw[←inMIS]
  nlinarith[mulPos w2 d3,mulPos (neg_pos.mpr w3) d2]
 have key:=mulPos hP1 hQ2
 have key':=mulPos hP2 hQ1
 nlinarith[key,key']
/-- The plane as the complex numbers. (N. Stewart, `toC`, Erdos99Proof/Core01.lean.) -/
noncomputable def toC:ℝ² ≃ₗᵢ[ℝ] ℂ:=Complex.orthonormalBasisOneI.repr.symm
/-- A hull vertex of `X` gives an extreme point of the convex hull of the image of `X` in the
complex numbers. (N. Stewart, `isHV_toC`, Erdos99Proof/Core03.lean.) -/
lemma isHTC {X:Finset ℝ²} {x:ℝ²} (hx:x∈Erdos99.hullVertices X):
  E99.Release.IsHV (X.image toC) (toC x):=by
 have hxe:=(meHV.mp hx).2
 have h1:toC x∈toC '' extremePoints ℝ (convexHull ℝ (X:Set ℝ²)):=⟨x,hxe,rfl⟩
 have e:toC '' convexHull ℝ (X:Set ℝ²)=convexHull ℝ (toC '' (X:Set ℝ²)):=
  LinearMap.image_convexHull toC.toLinearEquiv.toLinearMap _
 rw[image_extremePoints,e] at h1
 rw[E99.Release.IsHV,Finset.coe_image]
 exact h1
/-- Two complex numbers are related if they are equal or are the images of two points of `X`
joined by a path in the unit graph of `X`. (N. Stewart, `contactRel`,
Erdos99Proof/Core03.lean.) -/
def coR (X:Finset ℝ²) (z w:ℂ):Prop:=
 z=w∨∃(hp:toC.symm z∈X) (hq:toC.symm w∈X),
  (Erdos99.contactGraph X).Reachable ⟨toC.symm z,hp⟩ ⟨toC.symm w,hq⟩
/-- **S6 of the project log E-02** (release direction). Let `X` be a non-empty finite set of the plane
with all distances between distinct points at least `1` whose unit graph is not connected. Then
there are a non-empty subset `T` of `X` closed under unit adjacency, a point of `X` outside `T`
and a vector `c ≠ 0` such that `⟪p - q, c⟫ < 0` for all hull vertices `p ∈ T` and `q ∉ T` of
`X`. This is `E99.Release.exists_release_C` (N. Stewart) carried from the complex numbers to
the plane; the proof follows the first part of the proof of his
`contactGraph_connected_of_optimal` (Erdos99Proof/Core03.lean). -/
theorem exR {X:Finset ℝ²} (hX:∀x∈X,∀y∈X,x≠y→1≤ dist x y)
  (hne:X.Nonempty) (hcon:¬(Erdos99.contactGraph X).Connected):
  ∃T:Finset ℝ²,T⊆X∧(∀p∈T,∀q∈X,dist p q=1→ q∈T)∧T.Nonempty ∧
   (∃q∈X,q∉T)∧∃c:ℝ²,c≠0 ∧
    ∀p∈T,∀q∈X,q∉T→ p∈Erdos99.hullVertices X→ q∈Erdos99.hullVertices X →
     ⟪p-q,c⟫_ℝ<0:=by
 classical
 have hpre:¬(Erdos99.contactGraph X).Preconnected:=fun h =>
  hcon ((SimpleGraph.connected_iff _).mpr ⟨h,⟨⟨hne.choose,hne.choose_spec⟩⟩⟩)
 obtain ⟨u0,v0,hnr⟩:∃u0 v0:X,¬(Erdos99.contactGraph X).Reachable u0 v0:=by
  by_contra h
  exact hpre fun u v=>by_contra fun hr=> h ⟨u,v,hr⟩
 set Y:=X.image toC with hYdef
 have hY1:∀z,z∈Y↔toC.symm z∈X:=by
  intro z
  rw[hYdef,Finset.mem_image]
  constructor
  ·rintro ⟨x,hx,rfl⟩
   simpa using hx
  ·intro h
   exact ⟨_,h,by simp⟩
 have hsep:∀x∈Y,∀y∈Y,x≠y→1≤ dist x y:=by
  intro x hx y hy hxy
  have hne':toC.symm x≠toC.symm y:=fun h=>hxy (toC.symm.injective h)
  have h:=hX _ ((hY1 x).1 hx) _ ((hY1 y).1 hy) hne'
  rwa [LinearIsometryEquiv.dist_map] at h
 set R:=coR X with hR
 have hRr:∀z,R z z:=fun z=>Or.inl rfl
 have hRs:∀z w,R z w→ R w z:=by
  rintro z w (rfl | ⟨hp,hq,h⟩)
  ·exact Or.inl rfl
  ·exact Or.inr ⟨hq,hp,h.symm⟩
 have hRt:∀z w v,R z w→ R w v→ R z v:=by
  rintro z w v (rfl | ⟨hp,hq,h⟩) h2
  ·exact h2
  rcases h2 with rfl | ⟨hq',hr,h'⟩
  ·exact Or.inr ⟨hp,hq,h⟩
  ·exact Or.inr ⟨hp,hr,h.trans h'⟩
 have hp5:∀x∈Y,∀y∈Y,R x y→∃P':List ℂ,(∀z∈x :: P',z∈Y∧R x z) ∧
   (x :: P').getLast (by simp)=y∧(x :: P').IsChain (fun a b=>dist a b=1):=by
  rintro x hx y hy (rfl | ⟨hp,hq,⟨w⟩⟩)
  ·exact ⟨[],fun z hz=>by
    simp only[List.mem_singleton] at hz
    subst hz
    exact ⟨hx,hRr _⟩,rfl,List.isChain_singleton _⟩
  set f:X→ℂ:=fun v=>toC v.1 with hf
  have hfx:f ⟨toC.symm x,hp⟩=x:=by simp [hf]
  have hfy:f ⟨toC.symm y,hq⟩=y:=by simp [hf]
  have hs30:w.support.map f=x :: w.support.tail.map f:=by
   conv_lhs=>rw [←w.cons_tail_support]
   rw[List.map_cons,hfx]
  refine ⟨w.support.tail.map f,?_,?_,?_⟩
  ·intro z hz
   rw[←hs30,List.mem_map] at hz
   obtain ⟨v,hv,rfl⟩:=hz
   refine ⟨(hY1 _).2 (by simp [hf]),Or.inr ⟨hp,by simp [hf],?_⟩⟩
   have hr:=(w.takeUntil v hv).reachable
   convert hr using 2
   simp[hf]
  ·have:(w.support.map f).getLast (by simp)=y:=by
    rw[List.getLast_map,w.getLast_support,hfy]
   simp only[hs30] at this
   exact this
  ·rw [←hs30,List.isChain_map]
   refine w.isChain_adj_support.imp fun a b hab=>?_
   have:dist (a:ℝ²) b=1:=hab
   simpa[hf,LinearIsometryEquiv.dist_map] using this
 have hdis:∃x∈Y,∃y∈Y,¬R x y:=by
  refine ⟨toC u0.1,(hY1 _).2 (by simp),toC v0.1,(hY1 _).2 (by simp),?_⟩
  rintro (h | ⟨hp,hq,h⟩)
  ·apply hnr
   have:u0=v0:=Subtype.ext (toC.injective h)
   rw[this]
  ·apply hnr
   convert h using 2<;>simp
 obtain ⟨S,hSY,hScl,⟨s0,hs0⟩,⟨q0,hq0,hq0S⟩,c,hc,hcS⟩:=
  E99.Release.exists_release_C Y hsep R hRr hRs hRt hp5 hdis
 have hT:∀p:ℝ²,p∈X.filter (fun p=>toC p∈S)↔p∈X∧toC p∈S:=
  fun p=>mem_filter
 refine ⟨X.filter (fun p=>toC p∈S),Finset.filter_subset _ _,?_,?_,?_,toC.symm c,
  ?_,?_⟩
 ·intro p hp q hq hpq
  obtain ⟨hpX,hpS⟩:=(hT p).1 hp
  refine (hT q).2 ⟨hq,hScl _ hpS _ ((hY1 _).2 (by simpa using hq))
   (Or.inr ⟨by simpa using hpX,by simpa using hq,?_⟩)⟩
  have ha4:(Erdos99.contactGraph X).Adj ⟨p,hpX⟩ ⟨q,hq⟩:=hpq
  convert ha4.reachable using 2<;>simp
 ·exact ⟨toC.symm s0,(hT _).2 ⟨(hY1 _).1 (hSY hs0),by simpa using hs0⟩⟩
 ·exact ⟨toC.symm q0,(hY1 _).1 hq0,fun h=>hq0S (by simpa using ((hT _).1 h).2)⟩
 ·simpa using hc
 ·intro p hp q hq hqT hpH hqH
  obtain ⟨hpX,hpS⟩:=(hT p).1 hp
  have hqS:toC q∉S:=fun h=>hqT ((hT q).2 ⟨hq,h⟩)
  have:=hcS _ hpS _ ((hY1 _).2 (by simpa using hq)) hqS (isHTC hpH) (isHTC hqH)
  rw[←LinearIsometryEquiv.inner_map_map toC,map_sub,LinearIsometryEquiv.apply_symm_apply,
   Complex.inner,mul_comm]
  exact this
theorem skeleton_connected {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  (Erdos99.contactGraph (skeleton A)).Connected:=by
 classical
 by_contra hcon
 have hD5:0< diam (A:Set ℝ²):=lt_of_lt_of_le one_pos (onLD hA.1.2.1)
 have hb9:∀x∈A,∀y∈A,dist x y≤ diam (A:Set ℝ²):=fun x hx y hy =>
  dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
 obtain ⟨p₀,hp₀,q₀,hq₀,hpq₀⟩:=hA.1.2.1.2
 have hne:(skeleton A).Nonempty:=⟨p₀,(meSOD2 hp₀ hq₀ hpq₀).1⟩
 obtain ⟨T,hTY,hTcl,⟨t₀,ht₀⟩,⟨s₀,hs₀,hs₀T⟩,c,hc,hr5⟩:=
  exR (skIS hA.1) hne hcon
 have hTA:∀p∈T,p∈A:=fun p hp=>skS A (hTY hp)
 have hcl:∀p∈A,∀q∈A,dist p q=1→(p∈T↔q∈T):=by
  intro p hp q hq hpq
  obtain ⟨hpS,hqS⟩:=meSOD2 hp hq hpq
  exact ⟨fun h=>hTcl p h q hqS hpq,fun h=>hTcl q h p hpS (by rw [dist_comm];exact hpq)⟩
 have hv:=peS hA (fun x=>if x∈T then c else 0) (by
  intro p hp q hq hpq
  have h:(if p∈T then c else 0)=if q∈T then c else 0:=by
   by_cases hpT:p∈T
   ·rw [if_pos hpT,if_pos ((hcl p hp q hq hpq).mp hpT)]
   ·rw [if_neg hpT,if_neg (fun h=>hpT ((hcl p hp q hq hpq).mpr h))]
  rw[h,sub_self,inner_zero_right]) (by
  intro p hp q hq hpq
  obtain ⟨hpS,hqS⟩:=meSOD hA hp hq hpq
  have hpH:p∈Erdos99.hullVertices (skeleton A):=
   (meHVS2 hA).mpr ⟨hp,q,hq,hpq⟩
  have hqH:q∈Erdos99.hullVertices (skeleton A):=
   (meHVS2 hA).mpr ⟨hq,p,hp,by rw [dist_comm];exact hpq⟩
  by_cases hpT:p∈T
  ·by_cases hqT:q∈T
   ·left
    rw[if_pos hpT,if_pos hqT]
   ·right
    rw[if_pos hpT,if_neg hqT,sub_zero]
    exact hr5 p hpT q hqS hqT hpH hqH
  ·by_cases hqT:q∈T
   ·right
    rw[if_neg hpT,if_pos hqT,zero_sub,inner_neg_right,←inner_neg_left,neg_sub]
    exact hr5 q hqT p hpS hpT hqH hpH
   ·left
    rw[if_neg hpT,if_neg hqT])
 have hd4:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→(p∈T↔q∈T):=by
  intro p hp q hq hpq
  have h:=hv.2 p hp q hq hpq
  by_cases hpT:p∈T
  ·by_cases hqT:q∈T
   ·exact ⟨fun _=>hqT,fun _=>hpT⟩
   ·rw [if_pos hpT,if_neg hqT] at h
    exact absurd h hc
  ·by_cases hqT:q∈T
   ·rw [if_neg hpT,if_pos hqT] at h
    exact absurd h.symm hc
   ·exact ⟨fun h'=>absurd h' hpT,fun h'=>absurd h' hqT⟩
 obtain ⟨t₁,ht₁A,ht₁⟩:=exUNO (hTY ht₀)
 have ht₀A:=hTA t₀ ht₀
 obtain ⟨a,haT,a',ha'A,haa'⟩:=exDPO hA
  (S:=T) (fun p hp=>hTA p hp) (fun p hp q hq hpq=>(hcl p (hTA p hp) q hq hpq).mp hp)
  ⟨t₀,ht₀,t₁,(hcl t₀ ht₀A t₁ (skS A ht₁A) ht₁).mp ht₀,ht₁⟩
 have haA:=hTA a haT
 have ha'T:a'∈T:=(hd4 a haA a' ha'A haa').mp haT
 obtain ⟨s₁,hsS,hs₁⟩:=exUNO hs₀
 have hs₀A:=skS A hs₀
 have hs₁A:=skS A hsS
 have hU:∀p:ℝ²,p∈(skeleton A).filter (fun p=> p∉T)↔p∈skeleton A∧p∉T:=
  fun p=>mem_filter
 obtain ⟨b,hbU,b',hb'A,hbb'⟩:=exDPO hA
  (S:=(skeleton A).filter (fun p=> p∉T))
  (fun p hp=>skS A ((hU p).1 hp).1)
  (fun p hp q hq hpq=>by
   obtain ⟨hpS,hpT⟩:=(hU p).1 hp
   have hpA:=skS A hpS
   exact (hU q).2 ⟨(meSOD2 hpA hq hpq).2,
    fun h=>hpT ((hcl p hpA q hq hpq).mpr h)⟩)
  ⟨s₀,(hU s₀).2 ⟨hs₀,hs₀T⟩,s₁,(hU s₁).2 ⟨hsS,
   fun h=>hs₀T ((hcl s₀ hs₀A s₁ hs₁A hs₁).mpr h)⟩,hs₁⟩
 obtain ⟨hbS,hbT⟩:=(hU b).1 hbU
 have hbA:=skS A hbS
 have hb'T:b'∉T:=fun h=>hbT ((hd4 b hbA b' hb'A hbb').mpr h)
 have hb'S:b'∈skeleton A:=(meSOD hA hbA hb'A hbb').2
 have haH:a∈Erdos99.hullVertices (skeleton A):=
  (meHVS2 hA).mpr ⟨haA,a',ha'A,haa'⟩
 have ha'H:a'∈Erdos99.hullVertices (skeleton A):=
  (meHVS2 hA).mpr ⟨ha'A,a,haA,by rw [dist_comm];exact haa'⟩
 have hbH:b∈Erdos99.hullVertices (skeleton A):=
  (meHVS2 hA).mpr ⟨hbA,b',hb'A,hbb'⟩
 have hb'H:b'∈Erdos99.hullVertices (skeleton A):=
  (meHVS2 hA).mpr ⟨hb'A,b,hbA,by rw [dist_comm];exact hbb'⟩
 exact noSD haa' hbb' (hb9 a haA b hbA) (hb9 a haA b' hb'A)
  (hb9 a' ha'A b hbA) (hb9 a' ha'A b' hb'A)
  (hr5 a haT b hbS hbT haH hbH) (hr5 a haT b' hb'S hb'T haH hb'H)
  (hr5 a' ha'T b hbS hbT ha'H hbH) (hr5 a' ha'T b' hb'S hb'T ha'H hb'H)
lemma mkMUE {X:Finset ℝ²} {p q:ℝ²}:
  s(p,q)∈Erdos99.unitEdges X↔p∈X∧q∈X∧dist p q=1:=by
 simp only[Erdos99.unitEdges,Finset.mem_image,mem_filter,mem_product]
 constructor
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3⟩,hz⟩
  rcases Sym2.eq_iff.mp hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·exact ⟨h1,h2,h3⟩
  ·exact ⟨h2,h1,(dist_comm _ _).trans h3⟩
 ·rintro ⟨hp,hq,hpq⟩
  exact ⟨(p,q),⟨⟨hp,hq⟩,hpq⟩,rfl⟩
noncomputable def edFS2:Sym2 ℝ²→((ℝ²→ℝ²) →ₗ[ℝ] ℝ):=
 Sym2.lift ⟨fun p q=>edF p q,fun p q=>LinearMap.ext fun v=>edFS q p v⟩
lemma edFSM (p q:ℝ²) (v:ℝ²→ℝ²):
  edFS2 s(p,q) v=⟪p-q,v p-v q⟫_ℝ:=by
 rw[edFS2,Sym2.lift_mk]
 exact edFA p q v
lemma mkMDP {X:Finset ℝ²} {p q:ℝ²} (hp:p∈X) (hq:q∈X) (hne:p≠q)
  (hpq:dist p q=Erdos99.diam X):s(p,q)∈Erdos99.diamPairs X:=by
 simp only[Erdos99.diamPairs,Finset.mem_image,mem_filter,mem_product]
 exact ⟨(p,q),⟨⟨hp,hq⟩,hne,hpq⟩,rfl⟩
def IsF (A:Finset ℝ²) (v:ℝ²→ℝ²):Prop:=
 (∀p∈A,∀q∈A,dist p q=1→⟪p-q,v p-v q⟫_ℝ=0) ∧
  ∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→⟪p-q,v p-v q⟫_ℝ=0
/-- `A` has a strict equilibrium stress in pointwise form: there are symmetric weights
`lam, mu ≥ 0` on the pairs of points, `lam x y = 0` unless `dist x y = 1`, `mu x y = 0` unless
`dist x y = diam A`, with `lam > 0` on the unit pairs of `A` and `mu > 0` on the diametral pairs
of `A`, such that at every point `x` of `A` the forces balance:
`∑ y ∈ A, lam x y • (x - y) = ∑ y ∈ A, mu x y • (x - y)`. The first seven conditions are the
hypotheses of N. Stewart's theorem `stress_sign` for the set `A`. This file does not derive
`HasPointwiseStress A`. -/
def HasPointwiseStress (A:Finset ℝ²):Prop:=
 ∃lam mu:ℝ²→ℝ²→ℝ,
  (∀x y,0≤ lam x y)∧(∀x y,0≤ mu x y) ∧
  (∀x y,lam x y=lam y x)∧(∀x y,mu x y=mu y x) ∧
  (∀x y,dist x y≠1→ lam x y=0) ∧
  (∀x y,dist x y≠diam (A:Set ℝ²)→ mu x y=0) ∧
  (∀x∈A,∀y∈A,dist x y=1→0< lam x y) ∧
  (∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→0< mu x y) ∧
  ∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)
/-- The conclusion of N. Stewart's theorem `stress_sign` (Erdos-99-Partial, Core02.lean) for the
set `A`, word for word: for every equilibrium stress `lam, mu` of `A` and every field `z`,
`∑ mu x y * ‖z x - z y‖ ^ 2 ≤ ∑ lam x y * ‖z x - z y‖ ^ 2`. Stewart's theorem gives it for every
separated set that is not collinear. This file does not derive `StressSign A`. -/
def StressSign (A:Finset ℝ²):Prop:=
 ∀lam mu:ℝ²→ℝ²→ℝ,(∀x y,0≤ lam x y)→(∀x y,0≤ mu x y) →
  (∀x y,lam x y=lam y x)→(∀x y,mu x y=mu y x) →
  (∀x y,dist x y≠1→ lam x y=0) →
  (∀x y,dist x y≠diam (A:Set ℝ²)→ mu x y=0) →
  (∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)) →
  ∀z:ℝ²→ℝ²,∑x∈A,∑y∈A,mu x y*‖z x-z y‖^2 ≤
   ∑x∈A,∑y∈A,lam x y*‖z x-z y‖^2
/-- The conclusion of N. Stewart's theorem `secondOrder_extension` (Erdos-99-Partial,
Core02.lean) for the set `A`, word for word, with his definition `HasSecondOrderExtension`
written out: every field `v` whose products are `≥ 0` on the unit pairs and `≤ 0` on the
diametral pairs is, up to an error `M * t ^ 2`, the velocity of a family `z` of displacements
that keeps the unit pairs at distance `≥ 1` and the diametral pairs at distance `≤ diam A`.
Stewart's theorem gives it for every separated set that is not collinear. This file does not
derive `SecondOrderExtension A`. -/
def SecondOrderExtension (A:Finset ℝ²):Prop:=
 ∀v:ℝ²→ℝ²,
  (∀x∈A,∀y∈A,dist x y=1→0≤⟪x-y,v x-v y⟫_ℝ) →
  (∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→⟪x-y,v x-v y⟫_ℝ≤0) →
  ∃M δ:ℝ,0<δ∧∀t∈Set.Ioo (0:ℝ) δ,∃z:ℝ²→ℝ²,
   (∀x∈A,‖z x-t•v x‖≤ M*t^2) ∧
   (∀x∈A,∀y∈A,dist x y=1→1≤ dist (x+z x) (y+z y)) ∧
   (∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²) →
    dist (x+z x) (y+z y)≤ diam (A:Set ℝ²))
lemma leZOF {a C δ:ℝ} (hδ:0<δ)
  (h:∀t:ℝ,0< t→ t<δ→ a≤ C*t):a≤0:=by
 by_contra hn4
 have ha:0< a:=not_le.mp hn4
 have hC:0< max C 1:=lt_of_lt_of_le one_pos (le_max_right C 1)
 have hC':max C 1≠0:=hC.ne'
 have ht0:0< min (δ/2) (a/(2*max C 1)):=
  lt_min (half_pos hδ) (div_pos ha (mulPos two_pos hC))
 have ht1:min (δ/2) (a/(2*max C 1))<δ:=
  lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
 have h1:=h _ ht0 ht1
 have h2:C*min (δ/2) (a/(2*max C 1))≤ max C 1*min (δ/2) (a/(2*max C 1)):=
  mulLeR (le_max_left C 1) ht0.le
 have h3:max C 1*min (δ/2) (a/(2*max C 1))≤ max C 1*(a/(2*max C 1)):=
  mulLeL (min_le_right _ _) hC.le
 have h4:max C 1*(a/(2*max C 1))=a/2:=by
  field_simp
 linarith
lemma eqZOQ {b c:ℝ} (h:∀s:ℝ,0≤ s*(2*b)+s^2*c):
  b=0:=by
 have hp8:0< |c|+1:=by positivity
 have ht0:0<(|c|+1)⁻¹:=inv_pos.mpr hp8
 have ht1:(|c|+1)⁻¹*(|c|+1)=1:=inv_mul_cancel₀ hp8.ne'
 have h1:=h (-b*(|c|+1)⁻¹)
 have h3:(-b*(|c|+1)⁻¹)^2*c≤(-b*(|c|+1)⁻¹)^2*|c|:=
  mulLeL (le_abs_self c) (sq_nonneg _)
 have key:(-b*(|c|+1)⁻¹)*(2*b)+(-b*(|c|+1)⁻¹)^2*|c| =
   -((|c|+1)⁻¹*b^2*(1+(|c|+1)⁻¹)):=by
  linear_combination (b^2*(|c|+1)⁻¹)*ht1
 by_contra hb
 have hb2:0< b^2:=lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hb))
 have h4:0<(|c|+1)⁻¹*b^2*(1+(|c|+1)⁻¹):=
  mulPos (mulPos ht0 hb2) (by linarith)
 linarith
noncomputable def sF (A:Finset ℝ²) (ω:ℝ²→ℝ²→ℝ) (z w:ℝ²→ℝ²):ℝ:=
 ∑p∈A ×ˢ A,ω p.1 p.2*⟪z p.1-z p.2,w p.1-w p.2⟫_ℝ
lemma stFAS (A:Finset ℝ²) (ω:ℝ²→ℝ²→ℝ) (z w:ℝ²→ℝ²) (s:ℝ):
  sF A ω (z+s•w) (z+s•w) =
   sF A ω z z+(s*(2*sF A ω z w)+s^2*sF A ω w w):=by
 unfold sF
 simp only[mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun p _=>?_
 have h1:(z+s•w) p.1-(z+s•w) p.2=(z p.1-z p.2)+s•(w p.1-w p.2):=by
  simp only[Pi.add_apply,Pi.smul_apply,smul_sub]
  abel
 rw[h1]
 simp only[ipAddL,ipAddR,ipSmL,real_inner_smul_right]
 rw[ipComm (z p.1-z p.2) (w p.1-w p.2)]
 ring
lemma stFEZ {A:Finset ℝ²} {ω:ℝ²→ℝ²→ℝ}
  (hpsd:∀z:ℝ²→ℝ²,0≤ sF A ω z z) {z:ℝ²→ℝ²}
  (hz:sF A ω z z=0) (w:ℝ²→ℝ²):sF A ω z w=0:=by
 refine eqZOQ (c:=sF A ω w w) fun s=>?_
 have h:=hpsd (z+s•w)
 rw[stFAS,hz,zero_add] at h
 exact h
lemma suSIE {A:Finset ℝ²} {ω:ℝ²→ℝ²→ℝ} (hs32:∀x y,ω x y=ω y x)
  (heq:∀x∈A,∑y∈A,ω x y•(x-y)=0) (z:ℝ²→ℝ²):
  ∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.1-z p.2⟫_ℝ=0:=by
 have hx:∀x∈A,∑y∈A,ω x y*⟪x-y,z x⟫_ℝ=0:=by
  intro x hx
  have h:=congrArg (fun u:ℝ²=>⟪u,z x⟫_ℝ) (heq x hx)
  simp only[sum_inner,ipSmL,inner_zero_left] at h
  exact h
 have h1:∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.1⟫_ℝ=0:=by
  rw[sum_product]
  exact sum_eq_zero fun x hx'=>hx x hx'
 have h2:∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.2⟫_ℝ=0:=by
  rw[Finset.sum_product_right]
  refine sum_eq_zero fun y hy=>?_
  have h:=hx y hy
  have h':∑x∈A,ω x y*⟪x-y,z y⟫_ℝ=-∑x∈A,ω y x*⟪y-x,z y⟫_ℝ:=by
   rw[←sum_neg_distrib]
   refine sum_congr rfl fun x _=>?_
   rw[hs32 x y,←neg_sub y x,inner_neg_left,mul_neg]
  rw[h] at h'
  rw[neg_zero] at h'
  exact h'
 have h3:∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.1-z p.2⟫_ℝ =
   ∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.1⟫_ℝ -
    ∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.2⟫_ℝ:=by
  rw[←sum_sub_distrib]
  exact sum_congr rfl fun p _=>by rw [ipSubR,mul_sub]
 rw[h3,h1,h2,sub_zero]
lemma suETM {α:Type*} (E:Finset (α×α)) (T:Finset (Sym2 α))
  (hT:∀e:Sym2 α,e∈T↔∃z∈E,s(z.1,z.2)=e)
  (hs31:∀z∈E,z.swap∈E) (hne:∀z∈E,z.1≠z.2) (f:Sym2 α→ℝ):
  ∑z∈E,f s(z.1,z.2)=2*∑e∈T,f e:=by
 classical
 have hTE:T=E.image (fun z:α×α=> s(z.1,z.2)):=by
  ext e
  rw[hT,Finset.mem_image]
 rw[hTE,mul_sum]
 symm
 refine Finset.sum_image' (fun z:α×α=> f s(z.1,z.2)) fun z hz=>?_
 have hf8:∀inst:DecidablePred fun j:α×α=> s(j.1,j.2)=s(z.1,z.2),
   @Finset.filter _ (fun j:α×α=> s(j.1,j.2)=s(z.1,z.2)) inst E={z,z.swap}:=by
  intro inst
  ext j
  rw[mem_filter,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff]
  constructor
  ·rintro ⟨-,h | h⟩
   ·exact Or.inl (Prod.ext h.1 h.2)
   ·exact Or.inr (Prod.ext h.1 h.2)
  ·rintro (h | h)
   ·rw [h]
    exact ⟨hz,Or.inl ⟨rfl,rfl⟩⟩
   ·rw [h]
    exact ⟨hs31 z hz,Or.inr ⟨rfl,rfl⟩⟩
 have hzs:z≠z.swap:=fun h=>hne z hz (congrArg Prod.fst h)
 have h2:s(z.swap.1,z.swap.2)=s(z.1,z.2):=Sym2.eq_swap
 rw[hf8,sum_pair hzs,h2]
 ring
noncomputable def qT:ℝ² →ₗ[ℝ] ℝ² where
 toFun x:=!₂[-x 1,x 0]
 map_add' x y:=by
  ext i
  fin_cases i<;>simp [add_comm]
 map_smul' c x:=by
  ext i
  fin_cases i<;>simp
lemma quTAZ (x:ℝ²):qT x 0=-x 1:=rfl
lemma quTAO (x:ℝ²):qT x 1=x 0:=rfl
lemma inQTI (d y x:ℝ²):
  ⟪d,d⟫_ℝ *⟪y,qT x⟫_ℝ =
   ⟪d,y⟫_ℝ *⟪d,qT x⟫_ℝ-⟪d,qT y⟫_ℝ *⟪d,x⟫_ℝ:=by
 simp only[inEC2,quTAZ,quTAO]
 ring
lemma eqZOI {d y:ℝ²} (hd:d≠0) (h1:⟪d,y⟫_ℝ=0)
  (h2:⟪d,qT y⟫_ℝ=0):y=0:=by
 have hdd:0<⟪d,d⟫_ℝ:=by
  rw[ipSelf]
  exact pow_pos (normPos.mpr hd) 2
 rw[inEC2] at h1 h2 hdd
 rw[quTAZ,quTAO] at h2
 have hy0:y 0=0:=by
  have h:(d 0*d 0+d 1*d 1)*y 0=0:=by
   linear_combination d 0*h1+d 1*h2
  exact (mul_eq_zero.mp h).resolve_left hdd.ne'
 have hy1:y 1=0:=by
  have h:(d 0*d 0+d 1*d 1)*y 1=0:=by
   linear_combination d 1*h1-d 0*h2
  exact (mul_eq_zero.mp h).resolve_left hdd.ne'
 ext i
 fin_cases i
 ·exact hy0
 ·exact hy1
noncomputable def tuFS (e:Sym2 ℝ²):(ℝ²→ℝ²) →ₗ[ℝ] ℝ:=
 (edFS2 e).comp (qT.compLeft ℝ²)
lemma tuFSM (p q:ℝ²) (v:ℝ²→ℝ²):
  tuFS s(p,q) v=⟪p-q,qT (v p-v q)⟫_ℝ:=by
 rw[tuFS,LinearMap.comp_apply,edFSM,map_sub qT (v p) (v q)]
 rfl
lemma meDPI {X:Finset ℝ²} {e:Sym2 ℝ²}:
  e∈Erdos99.diamPairs X↔∃z:ℝ²×ℝ²,
   ((z.1∈X∧z.2∈X)∧z.1≠z.2∧dist z.1 z.2=diam (X:Set ℝ²))∧s(z.1,z.2)=e:=by
 have h:e∈Erdos99.diamPairs X↔∃z:ℝ²×ℝ²,
   ((z.1∈X∧z.2∈X)∧z.1≠z.2∧dist z.1 z.2=Erdos99.diam X)∧s(z.1,z.2)=e:=by
  simp only[Erdos99.diamPairs,Finset.mem_image,mem_filter,mem_product]
 exact h
lemma twMSU {A:Finset ℝ²} {lam:ℝ²→ℝ²→ℝ} {c:Sym2 ℝ²→ℝ}
  (hc:∀p q,c s(p,q)=lam p q) (hl11:∀x y,dist x y≠1→ lam x y=0)
  {f:ℝ²→ℝ²} (hf:∀p∈A,∀q∈A,dist p q=1→⟪p-q,f p-f q⟫_ℝ=0)
  (g:ℝ²→ℝ²):
  2*∑e∈Erdos99.unitEdges A,-c e*tuFS e f*edFS2 e g =
   ∑z∈A ×ˢ A,lam z.1 z.2 *
    ⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ:=by
 classical
 have hsum:=suETM
  ((A ×ˢ A).filter (fun z:ℝ²×ℝ²=>dist z.1 z.2=1)) (Erdos99.unitEdges A)
  (fun e=>by
   simp only[Erdos99.unitEdges,Finset.mem_image,mem_filter,mem_product])
  (fun z hz=>by
   obtain ⟨hzA,hz1⟩:=mem_filter.mp hz
   obtain ⟨h1,h2⟩:=mem_product.mp hzA
   exact mem_filter.mpr
    ⟨mem_product.mpr ⟨h2,h1⟩,(dist_comm _ _).trans hz1⟩)
  (fun z hz h=>by
   have hz1:=(mem_filter.mp hz).2
   rw[h,dist_self] at hz1
   exact zero_ne_one hz1)
  (fun e=>-c e*tuFS e f*edFS2 e g)
 have hf7:∑z∈A ×ˢ A,lam z.1 z.2 *
    ⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ =
   ∑z∈(A ×ˢ A).filter (fun z:ℝ²×ℝ²=>dist z.1 z.2=1),lam z.1 z.2 *
    ⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ:=by
  refine (Finset.sum_filter_of_ne fun z _ hne=>?_).symm
  by_contra h1
  exact hne (by rw [hl11 z.1 z.2 h1,zero_mul])
 rw[←hsum,hf7]
 refine sum_congr rfl fun z hz=>?_
 obtain ⟨hzA,hz1⟩:=mem_filter.mp hz
 obtain ⟨hz1A,hz2A⟩:=mem_product.mp hzA
 have hid:=inQTI (z.1-z.2) (f z.1-f z.2) (g z.1-g z.2)
 have hdd:⟪z.1-z.2,z.1-z.2⟫_ℝ=1:=by
  rw[ipSelf,←distN,hz1,one_pow]
 rw[hdd,hf z.1 hz1A z.2 hz2A hz1,one_mul,zero_mul,zero_sub,
  map_sub qT (g z.1) (g z.2)] at hid
 rw[hc,tuFSM,edFSM,hid]
 ring
lemma twMSD {A:Finset ℝ²} {mu:ℝ²→ℝ²→ℝ} {c:Sym2 ℝ²→ℝ}
  (hc:∀p q,c s(p,q)=mu p q)
  (hmD:∀x y,dist x y≠diam (A:Set ℝ²)→ mu x y=0) (hD:0< diam (A:Set ℝ²))
  {f:ℝ²→ℝ²}
  (hf:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→⟪p-q,f p-f q⟫_ℝ=0)
  (g:ℝ²→ℝ²):
  2*∑e∈Erdos99.diamPairs A,
    c e/diam (A:Set ℝ²)^2*tuFS e f*edFS2 e g =
   -∑z∈A ×ˢ A,mu z.1 z.2 *
    ⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ:=by
 classical
 have hsum:=suETM
  ((A ×ˢ A).filter (fun z:ℝ²×ℝ²=> z.1≠z.2∧dist z.1 z.2=diam (A:Set ℝ²)))
  (Erdos99.diamPairs A)
  (fun e=>by
   rw[meDPI]
   simp only[mem_filter,mem_product])
  (fun z hz=>by
   obtain ⟨hzA,hne,hz1⟩:=mem_filter.mp hz
   obtain ⟨h1,h2⟩:=mem_product.mp hzA
   exact mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,fun h=>hne h.symm,
    (dist_comm _ _).trans hz1⟩)
  (fun z hz=>(mem_filter.mp hz).2.1)
  (fun e=> c e/diam (A:Set ℝ²)^2*tuFS e f*edFS2 e g)
 have hf7:∑z∈A ×ˢ A,-(mu z.1 z.2 *
    ⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ) =
   ∑z∈(A ×ˢ A).filter
     (fun z:ℝ²×ℝ²=> z.1≠z.2∧dist z.1 z.2=diam (A:Set ℝ²)),
    -(mu z.1 z.2*⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ):=by
  refine (Finset.sum_filter_of_ne fun z _ hne=>?_).symm
  have hmu:mu z.1 z.2≠0:=fun h=>hne (by rw [h,zero_mul,neg_zero])
  have hd:dist z.1 z.2=diam (A:Set ℝ²):=by
   by_contra h1
   exact hmu (hmD z.1 z.2 h1)
  refine ⟨fun h=>?_,hd⟩
  rw[h,dist_self] at hd
  exact hD.ne hd
 rw[←hsum,←sum_neg_distrib,hf7]
 refine sum_congr rfl fun z hz=>?_
 obtain ⟨hzA,-,hz1⟩:=mem_filter.mp hz
 obtain ⟨hz1A,hz2A⟩:=mem_product.mp hzA
 have hid:=inQTI (z.1-z.2) (f z.1-f z.2) (g z.1-g z.2)
 have hdd:⟪z.1-z.2,z.1-z.2⟫_ℝ=diam (A:Set ℝ²)^2:=by
  rw[ipSelf,←distN,hz1]
 rw[hdd,hf z.1 hz1A z.2 hz2A hz1,zero_mul,zero_sub,
  map_sub qT (g z.1) (g z.2)] at hid
 have hDD:diam (A:Set ℝ²)^2≠0:=pow_ne_zero 2 hD.ne'
 rw[hc,tuFSM,edFSM,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff hDD]
 linear_combination mu z.1 z.2*hid
lemma stFSE {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  {ω:ℝ²→ℝ²→ℝ} (hs32:∀x y,ω x y=ω y x)
  (hs30:∀x y,dist x y≠1→ dist x y≠diam (A:Set ℝ²)→ω x y=0)
  (heq:∀x∈A,∑y∈A,ω x y•(x-y)=0)
  {δ:ℝ} (hδ:IsG A δ) {z:ℝ²→ℝ²} (hz:∀x∈A,‖z x‖<δ/4)
  (hU:∀x∈A,∀y∈A,dist x y=1→1≤ dist (x+z x) (y+z y))
  (hT:∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²) →
   dist (x+z x) (y+z y)≤ diam (A:Set ℝ²)):
  sF A ω z z=0:=by
 have hD:0< diam (A:Set ℝ²):=lt_of_lt_of_le one_pos (onLD hA.1.2.1)
 have hf:∀p∈A,dist (p+z p) p<δ/4:=by
  intro p hp
  rw[distN,add_sub_cancel_left]
  exact hz p hp
 have hl13:=(locking hA hδ (fun x=> x+z x) hf).mp
  ⟨fun p hp q hq hne=>by
    by_cases h1:dist p q=1
    ·exact hU p hp q hq h1
    ·exact (hδ.onLD3 (f:=fun x=> x+z x) hf hp hq hne h1).le,
   fun p hp q hq=>by
    by_cases hne:p=q
    ·rw [hne,dist_self]
     exact hD.le
    ·by_cases h1:dist p q=diam (A:Set ℝ²)
     ·exact hT p hp q hq h1
     ·exact (hδ.diLD (f:=fun x=> x+z x) hf hp hq hne h1).le⟩
 have hu:∀p∈A,∀q∈A,dist p q=1→ dist (p+z p) (q+z q)=1:=hl13.1
 have hd:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
   dist (p+z p) (q+z q)=diam (A:Set ℝ²):=hl13.2
 have ht5:∀p∈A ×ˢ A,ω p.1 p.2*⟪z p.1-z p.2,z p.1-z p.2⟫_ℝ =
   -2*(ω p.1 p.2*⟪p.1-p.2,z p.1-z p.2⟫_ℝ):=by
  intro p hp
  obtain ⟨hp1,hp2⟩:=mem_product.mp hp
  by_cases h1:dist p.1 p.2=1∨dist p.1 p.2=diam (A:Set ℝ²)
  ·have hl7:dist (p.1+z p.1) (p.2+z p.2)=dist p.1 p.2:=by
    rcases h1 with h1 | h1
    ·rw [h1]
     exact hu p.1 hp1 p.2 hp2 h1
    ·rw [h1]
     exact hd p.1 hp1 p.2 hp2 h1
   have hsq:‖(p.1-p.2)+(z p.1-z p.2)‖^2=‖p.1-p.2‖^2:=by
    have h2:(p.1-p.2)+(z p.1-z p.2)=(p.1+z p.1)-(p.2+z p.2):=by abel
    rw[h2,←distN,←distN,hl7]
   rw[norm_add_sq_real] at hsq
   rw[ipSelf]
   linear_combination ω p.1 p.2*hsq
  ·have h0:ω p.1 p.2=0:=
    hs30 p.1 p.2 (fun h=>h1 (Or.inl h)) (fun h=>h1 (Or.inr h))
   rw[h0,zero_mul,zero_mul,mul_zero]
 unfold sF
 rw[sum_congr rfl ht5,←mul_sum,suSIE hs32 heq z,
  mul_zero]
lemma stFEA (A:Finset ℝ²) (ω:ℝ²→ℝ²→ℝ) (z v w:ℝ²→ℝ²) (t:ℝ):
  sF A ω z w =
   t*sF A ω v w+sF A ω (fun x=> z x-t•v x) w:=by
 unfold sF
 rw[mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun p _=>?_
 have h1:z p.1-t•v p.1-(z p.2-t•v p.2) =
   (z p.1-z p.2)-t•(v p.1-v p.2):=by
  rw[smul_sub]
  abel
 beta_reduce
 rw[h1,ipSubL (z p.1-z p.2) (t•(v p.1-v p.2)) (w p.1-w p.2),
  ipSmL]
 ring
theorem stFFE {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (hext:SecondOrderExtension A) {ω:ℝ²→ℝ²→ℝ} (hs32:∀x y,ω x y=ω y x)
  (hs30:∀x y,dist x y≠1→ dist x y≠diam (A:Set ℝ²)→ω x y=0)
  (heq:∀x∈A,∑y∈A,ω x y•(x-y)=0)
  (hpsd:∀z:ℝ²→ℝ²,0≤ sF A ω z z)
  {v:ℝ²→ℝ²} (hv:IsF A v) (w:ℝ²→ℝ²):sF A ω v w=0:=by
 obtain ⟨M,δ₁,hδ₁,hz⟩:=hext v (fun x hx y hy hxy=>(hv.1 x hx y hy hxy).ge)
  (fun x hx y hy hxy=>(hv.2 x hx y hy hxy).le)
 obtain ⟨δ,hδ⟩:=exIG hA.1.2.1.1
 obtain ⟨N,hN⟩:∃N:ℝ,N=∑x∈A,‖v x‖:=⟨_,rfl⟩
 obtain ⟨K,hK⟩:∃K:ℝ,K=∑p∈A ×ˢ A,|ω p.1 p.2| *‖w p.1-w p.2‖:=⟨_,rfl⟩
 have hN0:0≤ N:=by
  rw[hN]
  exact sum_nonneg fun x _=>normNN _
 have hc:0< |M|+N+1:=by linarith [abs_nonneg M]
 have hδ₂:0< min δ₁ (min 1 (δ/(4*(|M|+N+1)))):=
  lt_min hδ₁ (lt_min one_pos (div_pos hδ.1 (mulPos four_pos hc)))
 have hb9:∀t:ℝ,0< t→ t< min δ₁ (min 1 (δ/(4*(|M|+N+1)))) →
   |sF A ω v w| ≤(2*M*K)*t:=by
  intro t ht0 ht
  have ht1:t<δ₁:=lt_of_lt_of_le ht (min_le_left _ _)
  have ht2:t<1:=lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
  have ht3:t<δ/(4*(|M|+N+1)):=
   lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨z,hzv,hzU,hzT⟩:=hz t ⟨ht0,ht1⟩
  have hs17:∀x∈A,‖z x‖<δ/4:=by
   intro x hx
   have h1:‖z x‖≤‖z x-t•v x‖+‖t•v x‖:=by
    have h:=norm_add_le (z x-t•v x) (t•v x)
    rw[sub_add_cancel] at h
    exact h
   have h2:‖t•v x‖=t*‖v x‖:=by
    rw[norm_smul,Real.norm_of_nonneg ht0.le]
   have h3:‖v x‖≤ N:=by
    rw[hN]
    exact single_le_sum (f:=fun x=>‖v x‖) (fun y _=>normNN _) hx
   have h4:M*t^2≤ |M| *t:=by
    have h5:t^2≤ t:=by nlinarith
    exact (mulLeR (le_abs_self M) (sq_nonneg t)).trans
     (mulLeL h5 (abs_nonneg M))
   have h6:t*‖v x‖≤ t*N:=mulLeL h3 ht0.le
   have h7:t*(4*(|M|+N+1))<δ:=(lt_div_iff₀ (mulPos four_pos hc)).mp ht3
   have h8:=hzv x hx
   rw[h2] at h1
   linarith
  have hzz:sF A ω z z=0:=
   stFSE hA hs32 hs30 heq hδ hs17 hzU hzT
  have hzw:sF A ω z w=0:=stFEZ hpsd hzz w
  have hs19:=stFEA A ω z v w t
  rw[hzw] at hs19
  have hr:|sF A ω (fun x=> z x-t•v x) w| ≤2*(M*t^2)*K:=by
   unfold sF
   refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
   rw[hK,mul_sum]
   refine sum_le_sum fun p hp=>?_
   obtain ⟨hp1,hp2⟩:=mem_product.mp hp
   beta_reduce
   rw[abs_mul]
   have h1:|⟪z p.1-t•v p.1-(z p.2-t•v p.2),w p.1-w p.2⟫_ℝ| ≤
     ‖z p.1-t•v p.1-(z p.2-t•v p.2)‖*‖w p.1-w p.2‖:=
    abs_real_inner_le_norm _ _
   have h2:‖z p.1-t•v p.1-(z p.2-t•v p.2)‖≤2*(M*t^2):=by
    have h:=norm_sub_le (z p.1-t•v p.1) (z p.2-t•v p.2)
    linarith[hzv p.1 hp1,hzv p.2 hp2]
   have h3:|ω p.1 p.2| *|⟪z p.1-t•v p.1-(z p.2-t•v p.2),w p.1-w p.2⟫_ℝ| ≤
     |ω p.1 p.2| *(2*(M*t^2)*‖w p.1-w p.2‖):=
    mulLeL
     (h1.trans (mulLeR h2 (normNN _))) (abs_nonneg _)
   have h4:|ω p.1 p.2| *(2*(M*t^2)*‖w p.1-w p.2‖) =
     2*(M*t^2)*(|ω p.1 p.2| *‖w p.1-w p.2‖):=by ring
   rw[←h4]
   exact h3
  have h5:|t*sF A ω v w|=t*|sF A ω v w|:=by
   rw[abs_mul,abs_of_pos ht0]
  have h6:t*sF A ω v w=-sF A ω (fun x=> z x-t•v x) w:=by
   linarith
  have h7:t*|sF A ω v w| ≤ t*((2*M*K)*t):=by
   rw[←h5,h6,abs_neg]
   have h8:t*((2*M*K)*t)=2*(M*t^2)*K:=by ring
   rw[h8]
   exact hr
  exact le_of_mul_le_mul_left h7 ht0
 exact abs_nonpos_iff.mp (leZOF hδ₂ hb9)
theorem fiLOS {ι V V':Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s:Finset ι)
  (a Φ:ι→ V →ₗ[ℝ] ℝ) (g:V →ₗ[ℝ] V')
  (h1:∀v:V,(∀e∈s,a e v=0)→∀u:V,∑e∈s,Φ e v*a e u=0)
  (h2:∀v:V,(∀e∈s,a e v=0)→(∀e∈s,Φ e v=0)→ g v=0→ v=0):
  Module.finrank ℝ V≤ Module.finrank ℝ V'+s.card:=by
 classical
 obtain ⟨B,hB⟩:∃B:Submodule ℝ V,∀v:V,v∈B↔∀e∈s,a e v=0:=
  ⟨⨅ e∈s,LinearMap.ker (a e),fun v=>by
   simp only[Submodule.mem_iInf,LinearMap.mem_ker]⟩
 obtain ⟨π,hπ⟩:=LinearMap.exists_leftInverse_of_injective B.subtype
  (Submodule.ker_subtype B)
 have hπB:∀v:V,∀e∈s,a e (π v:V)=0:=fun v=>(hB _).mp (π v).2
 have hπid:∀v:V,(∀e∈s,a e v=0)→((π v:B):V)=v:=by
  intro v hv
  exact congrArg Subtype.val (LinearMap.congr_fun hπ ⟨v,(hB v).mpr hv⟩)
 refine fiLOC s (fun e=> a e+(Φ e).comp (B.subtype.comp π))
  (g.comp (B.subtype.comp π)) ?_
 intro v hv hgv
 have hv':∀e∈s,a e v=-Φ e (π v:V):=by
  intro e he
  have h:a e v+Φ e (π v:V)=0:=hv e he
  linarith
 have hsq:∑e∈s,a e v*a e v=0:=by
  have h:=h1 (π v:V) (hπB v) v
  have h':∑e∈s,a e v*a e v=-∑e∈s,Φ e (π v:V)*a e v:=by
   rw[←sum_neg_distrib]
   refine sum_congr rfl fun e he=>?_
   rw[hv' e he]
   ring
  rw[h',h,neg_zero]
 have ha0:∀e∈s,a e v=0:=by
  intro e he
  exact mul_self_eq_zero.mp
   ((sum_eq_zero_iff_of_nonneg fun e _=>mul_self_nonneg (a e v)).mp hsq e he)
 have hπv:=hπid v ha0
 have hΦ0:∀e∈s,Φ e v=0:=by
  intro e he
  have h:=hv' e he
  rw[hπv,ha0 e he] at h
  linarith
 refine h2 v ha0 hΦ0 ?_
 have h:g (π v:V)=0:=hgv
 rw[hπv] at h
 exact h
theorem skRCO3 {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (hs14:StressSign A) (hext:SecondOrderExtension A)
  (lam mu:ℝ²→ℝ²→ℝ) (hl01:∀x y,0≤ lam x y) (hmu0:∀x y,0≤ mu x y)
  (hl5:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x)
  (hl11:∀x y,dist x y≠1→ lam x y=0)
  (hmD:∀x y,dist x y≠diam (A:Set ℝ²)→ mu x y=0)
  (hl4:∀x∈A,∀y∈A,dist x y=1→0< lam x y)
  (heq:∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)):
  2*(skeleton A).card ≤
   (Erdos99.unitEdges (skeleton A)).card+(Erdos99.diamPairs (skeleton A)).card+2:=by
 classical
 have hD:0< diam (A:Set ℝ²):=lt_of_lt_of_le one_pos (onLD hA.1.2.1)
 obtain ⟨p₀,hp₀,q₀,hq₀,hpq₀⟩:=hA.1.2.1.2
 obtain ⟨hp₀S,-⟩:=meSOD2 hp₀ hq₀ hpq₀
 obtain ⟨L,hL1,-⟩:=exE (ι:=skeleton A) (M:=ℝ²) (skeleton A) id
 obtain ⟨ω,hω⟩:∃ω:ℝ²→ℝ²→ℝ,∀x y,ω x y=lam x y-mu x y:=
  ⟨fun x y=>lam x y-mu x y,fun _ _=>rfl⟩
 have hs32:∀x y,ω x y=ω y x:=fun x y=>by
  rw[hω,hω,hl5 x y,hmus x y]
 have hs30:∀x y,dist x y≠1→ dist x y≠diam (A:Set ℝ²)→ω x y=0:=
  fun x y h1 h2=>by rw [hω,hl11 x y h1,hmD x y h2,sub_zero]
 have heqω:∀x∈A,∑y∈A,ω x y•(x-y)=0:=by
  intro x hx
  have h:∀y∈A,ω x y•(x-y)=lam x y•(x-y)-mu x y•(x-y):=
   fun y _=>by rw [hω,sub_smul]
  rw[sum_congr rfl h,sum_sub_distrib,heq x hx,sub_self]
 have hpsd:∀z:ℝ²→ℝ²,0≤ sF A ω z z:=by
  intro z
  have h:=hs14 lam mu hl01 hmu0 hl5 hmus hl11 hmD heq z
  have h2:sF A ω z z=∑x∈A,∑y∈A,lam x y*‖z x-z y‖^2 -
    ∑x∈A,∑y∈A,mu x y*‖z x-z y‖^2:=by
   unfold sF
   rw[sum_product,←sum_sub_distrib]
   refine sum_congr rfl fun x _=>?_
   rw[←sum_sub_distrib]
   refine sum_congr rfl fun y _=>?_
   dsimp only
   rw[hω,ipSelf]
   ring
  rw[h2]
  linarith
 have hrU:∀p∈A,∀q∈A,dist p q=1 →
   Sum.inl s(p,q)∈(Erdos99.unitEdges (skeleton A)).disjSum
    (Erdos99.diamPairs (skeleton A)):=by
  intro p hp q hq hpq
  obtain ⟨hpS,hqS⟩:=meSOD2 hp hq hpq
  exact Finset.inl_mem_disjSum.mpr (mkMUE.mpr ⟨hpS,hqS,hpq⟩)
 have hrD:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
   Sum.inr s(p,q)∈(Erdos99.unitEdges (skeleton A)).disjSum
    (Erdos99.diamPairs (skeleton A)):=by
  intro p hp q hq hpq
  obtain ⟨hpS,hqS⟩:=meSOD hA hp hq hpq
  have hne:p≠q:=by
   rintro rfl
   rw[dist_self] at hpq
   exact hD.ne hpq
  exact Finset.inr_mem_disjSum.mpr
   (mkMDP hpS hqS hne (hpq.trans (ehDS hA).symm))
 obtain ⟨lamS,hlamS⟩:∃c:Sym2 ℝ²→ℝ,∀p q,c s(p,q)=lam p q:=
  ⟨Sym2.lift ⟨lam,hl5⟩,fun p q=>Sym2.lift_mk _ p q⟩
 obtain ⟨muS,hmuS⟩:∃c:Sym2 ℝ²→ℝ,∀p q,c s(p,q)=mu p q:=
  ⟨Sym2.lift ⟨mu,hmus⟩,fun p q=>Sym2.lift_mk _ p q⟩
 obtain ⟨a,haU,haD⟩:∃a:Sym2 ℝ² ⊕ Sym2 ℝ²→((skeleton A→ℝ²) →ₗ[ℝ] ℝ),
   (∀e u,a (Sum.inl e) u=edFS2 e (L u)) ∧
    ∀e u,a (Sum.inr e) u=edFS2 e (L u):=
  ⟨Sum.elim (fun e=>(edFS2 e).comp L) (fun e=>(edFS2 e).comp L),
   fun _ _=>rfl,fun _ _=>rfl⟩
 obtain ⟨Φ,hΦU,hΦD⟩:∃Φ:Sym2 ℝ² ⊕ Sym2 ℝ²→((skeleton A→ℝ²) →ₗ[ℝ] ℝ),
   (∀e u,Φ (Sum.inl e) u=-lamS e*tuFS e (L u)) ∧
    ∀e u,Φ (Sum.inr e) u=muS e/diam (A:Set ℝ²)^2*tuFS e (L u):=
  ⟨Sum.elim (fun e=>(-lamS e)•(tuFS e).comp L)
   (fun e=>(muS e/diam (A:Set ℝ²)^2)•(tuFS e).comp L),
   fun _ _=>rfl,fun _ _=>rfl⟩
 have hf11:∀v:skeleton A→ℝ²,
   (∀e∈(Erdos99.unitEdges (skeleton A)).disjSum (Erdos99.diamPairs (skeleton A)),
    a e v=0)→ IsF A (L v):=by
  intro v hv
  refine ⟨fun p hp q hq hpq=>?_,fun p hp q hq hpq=>?_⟩
  ·have h:=hv _ (hrU p hp q hq hpq)
   rw[haU,edFSM] at h
   exact h
  ·have h:=hv _ (hrD p hp q hq hpq)
   rw[haD,edFSM] at h
   exact h
 have hc26:=fiLOS
  ((Erdos99.unitEdges (skeleton A)).disjSum (Erdos99.diamPairs (skeleton A))) a Φ
  (LinearMap.proj (⟨p₀,hp₀S⟩:skeleton A):(skeleton A→ℝ²) →ₗ[ℝ] ℝ²)
  (by
   intro v hv u
   have hfl:=hf11 v hv
   rw[sum_disjSum]
   simp only[haU,haD,hΦU,hΦD]
   rw[unES,diPES hA]
   have h1:=twMSU hlamS hl11 hfl.1 (L u)
   have h2:=twMSD hmuS hmD hD hfl.2 (L u)
   have h3:=stFFE hA hext hs32 hs30 heqω hpsd hfl
    (fun x=>qT (L u x))
   have h4:sF A ω (L v) (fun x=>qT (L u x)) =
     ∑z∈A ×ˢ A,lam z.1 z.2 *
       ⟪L v z.1-L v z.2,qT (L u z.1)-qT (L u z.2)⟫_ℝ -
      ∑z∈A ×ˢ A,mu z.1 z.2 *
       ⟪L v z.1-L v z.2,qT (L u z.1)-qT (L u z.2)⟫_ℝ:=by
    unfold sF
    rw[←sum_sub_distrib]
    refine sum_congr rfl fun z _=>?_
    rw[hω]
    ring
   linarith)
  (by
   intro v hv hΦv hgv
   have he3:∀p∈A,∀q∈A,dist p q=1→ L v p=L v q:=by
    intro p hp q hq hpq
    have hne:p-q≠0:=by
     intro h0
     rw[sub_eq_zero] at h0
     rw[h0,dist_self] at hpq
     exact zero_ne_one hpq
    have h1:=hv _ (hrU p hp q hq hpq)
    rw[haU,edFSM] at h1
    have h2:=hΦv _ (hrU p hp q hq hpq)
    rw[hΦU,tuFSM,hlamS] at h2
    have h3:⟪p-q,qT (L v p-L v q)⟫_ℝ=0:=by
     rcases mul_eq_zero.mp h2 with h | h
     ·exact absurd (neg_eq_zero.mp h) (hl4 p hp q hq hpq).ne'
     ·exact h
    exact sub_eq_zero.mp (eqZOI hne h1 h3)
   have hc19:∀x y:skeleton A,
     (Erdos99.contactGraph (skeleton A)).Reachable x y→ L v x.1=L v y.1:=by
    rintro x y ⟨w⟩
    induction w with
    | nil=>rfl
    | @cons x y z ha4 _ ih =>
     have hd:dist (x:ℝ²) y=1:=ha4
     exact (he3 _ (skS A x.2) _ (skS A y.2) hd).trans ih
   funext i
   have h:=hc19 i ⟨p₀,hp₀S⟩ ((skeleton_connected hA).preconnected _ _)
   rw[hL1 v i.1 i.2,hL1 v p₀ hp₀S] at h
   exact h.trans hgv)
 rw[fiFP,Nat.card_eq_fintype_card,Fintype.card_coe,
  finrank_euclideanSpace_fin,Finset.card_disjSum] at hc26
 omega
end E99.Skeleton
end
section
/-
Every declaration of this file is copied, with the changes named below, from
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean and Erdos99Proof/Core02.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: cut down (with part B: 395 declarations); converted from Lean 4.35.0-rc2 with the module
system to Lean 4.33.1 without it; namespace, module name and import lines changed. The comment
below the first lines of the file gives the details.
-/
/-
# Erdős Problem 99: Stewart's stress sign theorem and second-order extension lemma, part A

Assembled by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

Every declaration of this file is the work of Naveen Stewart. The declarations of this file and
of SkeletonSecondOrderB.lean, 395 together, are copied from his Lean development
Erdos-99-Partial (repository Naveen18888/Erdos-99-Partial, commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0), files Erdos99Proof/Core01.lean
and Erdos99Proof/Core02.lean. They are the 391 declarations of these files that the proof term
of the theorem `secondOrder_extension` (Core02.lean, line 6001) depends on (the theorem
`stress_sign`, Core02.lean, line 5616, is one of them; the list was taken from the dependency
data of experiment E-01, the files archive of experiment E-01) and four lemmas proved by `rfl` that the proofs
use through `simp` and that leave no trace in the proof terms: `liftPt_apply_zero`,
`liftPt_apply_one`, `liftPt_apply_two` and `Locking.rowLin_apply`.

Changes made to the text: the declarations were cut out of their files in the order of the
files; the namespace `Erdos99` of the original was replaced by the namespace `E99.SecondOrder`
(so `Erdos99.Locking` became `E99.SecondOrder.Locking`); the visibility keywords of the module
system at the head of the sections were removed; the text was divided into two files, because
a text document of the shared folder holds at most 262,144 bytes. No statement and no proof
was changed.
-/
namespace E99.SecondOrder
section Basic
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
abbrev Plane:=EuclideanSpace ℝ (Fin 2)
def IsSeparated (X:Finset Plane):Prop:=
 ∀x∈X,∀y∈X,x≠y→1≤ dist x y
def diam (X:Finset Plane):ℝ:=Metric.diam (X:Set Plane)
lemma dist_le_diam {X:Finset Plane} {x y:Plane} (hx:x∈X) (hy:y∈X):
  dist x y≤ diam X:=
 Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy
end
end Basic
section Rows
open scoped BigOperators Real
noncomputable section
open Classical Module
def extV (X:Finset Plane):(X→ Plane) →ₗ[ℝ] (Plane→ Plane) where
 toFun u p:=if h:p∈X then u ⟨p,h⟩ else 0
 map_add' u u':=by ext p i;by_cases h:p∈X<;>simp [h]
 map_smul' c u:=by ext p i;by_cases h:p∈X<;>simp [h]
lemma exVM (X:Finset Plane) (u:X→ Plane) {p:Plane} (hp:p∈X):
  extV X u p=u ⟨p,hp⟩:=by simp [extV,hp]
end
end Rows
section ConeFarkas
open scoped BigOperators
noncomputable section
open Classical
namespace Locking
section Cone
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ:Type*}
def coO (g:κ→ F) (s:Finset κ):Set F:=
 {x | ∃c:κ→ℝ,(∀k,0≤ c k)∧x=∑k∈s,c k•g k}
theorem caC (g:κ→ F) (s:Finset κ) (x:F) (hx:x∈coO g s):
  ∃t⊆s,LinearIndepOn ℝ g (t:Set κ)∧x∈coO g t:=by
 induction s using Finset.strongInduction with
 | H s ih =>
 by_cases hi7:LinearIndepOn ℝ g (s:Set κ)
 ·exact ⟨s,subset_rfl,hi7,hx⟩
 obtain ⟨c,hc,rfl⟩:=hx
 obtain ⟨μ,hμ,i,his,hi⟩:=not_linearIndepOn_finset_iff.1 hi7
 obtain ⟨μ,hμ,hp8⟩:∃μ:κ→ℝ,∑k∈s,μ k•g k=0∧∃i∈s,0<μ i:=by
  rcases lt_or_gt_of_ne hi with h | h
  ·refine ⟨-μ,by simp [neg_smul,sum_neg_distrib,hμ],i,his,by simp;linarith⟩
  ·exact ⟨μ,hμ,i,his,h⟩
 set S:=s.filter (fun k=>0<μ k)
 have hS:S.Nonempty:=by
  obtain ⟨i,his,hi⟩:=hp8;exact ⟨i,mem_filter.2 ⟨his,hi⟩⟩
 obtain ⟨i0,hi0,hm8⟩:=S.exists_min_image (fun k=> c k/μ k) hS
 rw[mem_filter] at hi0
 set τ:=c i0/μ i0
 have hτ:0≤τ:=div_nonneg (hc i0) hi0.2.le
 set c':κ→ℝ:=fun k=> c k-τ*μ k
 have hc':∀k∈s,0≤ c' k:=by
  intro k hk
  by_cases hk0:0<μ k
  ·have:=hm8 k (mem_filter.2 ⟨hk,hk0⟩)
   have:τ*μ k≤ c k:=by
    rw[div_le_div_iff₀ hi0.2 hk0] at this
    simp only[τ];rw [div_mul_eq_mul_div,div_le_iff₀ hi0.2];linarith
   simp only[c'];linarith
  ·push_neg at hk0
   simp only[c'];nlinarith [hc k]
 have hc'0:c' i0=0:=by simp only [c',τ];rw [div_mul_cancel₀ _ hi0.2.ne',sub_self]
 have hsum:∑k∈s,c k•g k=∑k∈s.erase i0,(max 0 (c' k))•g k:=by
  have h1:∑k∈s,c k•g k=∑k∈s,c' k•g k:=by
   simp only[c',sub_smul,sum_sub_distrib,mul_smul,←Finset.smul_sum,hμ,
    smul_zero,sub_zero]
  rw[h1,←Finset.add_sum_erase s _ hi0.1,hc'0,zero_smul,zero_add]
  refine sum_congr rfl fun k hk=>?_
  rw[max_eq_right (hc' k (Finset.mem_of_mem_erase hk))]
 obtain ⟨t,hts,ht,hxt⟩:=ih (s.erase i0) (Finset.erase_ssubset hi0.1)
  ⟨fun k=>max 0 (c' k),fun k=>le_max_left _ _,hsum⟩
 exact ⟨t,hts.trans (Finset.erase_subset _ _),ht,hxt⟩
lemma isCCO (g:κ→ F) {t:Finset κ} (ht:LinearIndepOn ℝ g (t:Set κ)):
  IsClosed (coO g t):=by
 let L:(t→ℝ) →ₗ[ℝ] F:=Fintype.linearCombination ℝ (fun k:t=> g k)
 have hL:Function.Injective L:=
  linearIndependent_iff_injective_fintypeLinearCombination.1 ht
 have he6:=LinearMap.isClosedEmbedding_of_injective (f:=L) (LinearMap.ker_eq_bot.2 hL)
 have hset:coO g t=L '' Set.Ici 0:=by
  ext x;constructor
  ·rintro ⟨c,hc,rfl⟩
   refine ⟨fun k=> c k,fun k=>hc k,?_⟩
   simp[L,Fintype.linearCombination_apply,Finset.sum_attach t (fun k=> c k•g k)]
  ·rintro ⟨c,hc,rfl⟩
   refine ⟨fun k=>if h:k∈t then c ⟨k,h⟩ else 0,fun k=>?_,?_⟩
   ·by_cases hk:k∈t
    ·simp only [hk,dif_pos];exact hc ⟨k,hk⟩
    ·simp [hk]
   simp only[L,Fintype.linearCombination_apply]
   rw[←sum_coe_sort t]
   exact sum_congr rfl fun k _=>by simp
 rw[hset]
 exact he6.isClosedMap _ isClosed_Ici
lemma coOM (g:κ→ F) {s t:Finset κ} (h:t⊆s):coO g t⊆coO g s:=by
 rintro x ⟨c,hc,rfl⟩
 refine ⟨fun k=>if k∈t then c k else 0,fun k=>by by_cases hk:k∈t<;>simp [hk,hc],?_⟩
 rw[←sum_subset h (fun k _ hk=>by simp [hk])]
 exact sum_congr rfl fun k hk=>by simp [hk]
theorem isCCO2 (g:κ→ F) (s:Finset κ):IsClosed (coO g s):=by
 have:coO g s=⋃ (t:Finset κ) (_:t∈s.powerset.filter
   (fun t:Finset κ=>LinearIndepOn ℝ g (t:Set κ))),coO g t:=by
  ext x;constructor
  ·intro hx
   obtain ⟨t,hts,ht,hxt⟩:=caC g s x hx
   exact Set.mem_biUnion (mem_filter.2 ⟨Finset.mem_powerset.2 hts,ht⟩) hxt
  ·intro hx
   obtain ⟨t,ht,hxt⟩:=Set.mem_iUnion₂.1 hx
   exact coOM g (Finset.mem_powerset.1 (mem_filter.1 ht).1) hxt
 rw[this]
 exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun t ht =>
  isCCO g (mem_filter.1 ht).2
lemma coCO (g:κ→ F) (s:Finset κ):Convex ℝ (coO g s):=by
 rintro x ⟨c,hc,rfl⟩ y ⟨d,hd,rfl⟩ α β hα hβ _
 refine ⟨fun k=>α*c k+β*d k,fun k=>by have:=hc k;have:=hd k;positivity,?_⟩
 simp only[add_smul,mul_smul,sum_add_distrib,Finset.smul_sum]
lemma smMCO (g:κ→ F) (s:Finset κ) {x:F} (hx:x∈coO g s) {r:ℝ}
  (hr:0≤ r):r•x∈coO g s:=by
 obtain ⟨c,hc,rfl⟩:=hx
 refine ⟨fun k=> r*c k,fun k=>mul_nonneg hr (hc k),?_⟩
 simp only[Finset.smul_sum,mul_smul]
lemma zeMCO (g:κ→ F) (s:Finset κ):(0:F)∈coO g s:=
 ⟨0,fun _=>le_rfl,by simp⟩
lemma meCOO (g:κ→ F) {s:Finset κ} {k:κ} (hk:k∈s):g k∈coO g s:=by
 refine ⟨Pi.single k 1,fun j=>?_,?_⟩
 ·by_cases h:j=k
  ·subst h;simp
  ·simp [h]
 ·rw [sum_eq_single k (fun j _ hj=>by simp [hj]) (fun h=>absurd hk h)]
  simp
lemma exDON (g:κ→ F) (s:Finset κ) {y:F} (hy:y∉coO g s):
  ∃f:F →L[ℝ] ℝ,(∀x∈coO g s,0≤ f x)∧f y<0:=by
 obtain ⟨f,u,hfu,hfb⟩:=geometric_hahn_banach_point_closed (coCO g s)
  (isCCO2 g s) hy
 have hu:u<0:=by simpa using hfb 0 (zeMCO g s)
 refine ⟨f,fun x hx=>?_,hfu.trans hu⟩
 by_contra hn4;push_neg at hn4
 have:=hfb ((u/f x)•x) (smMCO g s hx (div_nonneg_of_nonpos hu.le hn4.le))
 rw[map_smul,smul_eq_mul,div_mul_cancel₀ _ hn4.ne] at this
 exact lt_irrefl _ this
lemma exCB [Fintype κ] (g:κ→ F):
  ∃K:ℝ,0≤ K∧∀t:Finset κ,LinearIndepOn ℝ g (t:Set κ)→∀c:κ→ℝ,
   ∀j∈t,|c j| ≤ K*‖∑k∈t,c k•g k‖:=by
 have h1:∀t:Finset κ,∃K:ℝ,0≤ K∧(LinearIndepOn ℝ g (t:Set κ)→∀c:κ→ℝ,
   ∀j∈t,|c j| ≤ K*‖∑k∈t,c k•g k‖):=by
  intro t
  by_cases ht:LinearIndepOn ℝ g (t:Set κ)
  ·let L:(t→ℝ) →ₗ[ℝ] F:=Fintype.linearCombination ℝ (fun k:t=> g k)
   have hL:Function.Injective L:=
    linearIndependent_iff_injective_fintypeLinearCombination.1 ht
   obtain ⟨K,hK0,hK⟩:=L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
   refine ⟨K,K.2,fun _ c j hj=>?_⟩
   have h:=hK.le_mul_dist (fun k:t=> c k) 0
   rw[dist_zero_right,map_zero,dist_zero_right] at h
   have hLc:L (fun k:t=> c k)=∑k∈t,c k•g k:=by
    simp[L,Fintype.linearCombination_apply,Finset.sum_attach t (fun k=> c k•g k)]
   rw[hLc] at h
   have hj':|c j| ≤‖(fun k:t=> c k)‖:=by
    have:=norm_le_pi_norm (fun k:t=> c k) ⟨j,hj⟩
    simpa[Real.norm_eq_abs] using this
   exact hj'.trans h
  ·exact ⟨0,le_rfl,fun h=>absurd h ht⟩
 choose K hK0 hK using h1
 refine ⟨∑t∈Finset.univ.powerset,K t,sum_nonneg fun t _=>hK0 t,
  fun t ht c j hj=>(hK t ht c j hj).trans ?_⟩
 apply mulLeR _ (normNN _)
 exact single_le_sum (f:=K) (fun t _=>hK0 t) (Finset.mem_powerset.2 (Finset.subset_univ t))
end Cone
variable {ι:Type*} [Fintype ι]
theorem faF {V:Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (a:ι→ V →ₗ[ℝ] ℝ) (y:ι→ℝ)
  (h:∀η:ι→ℝ,(∀i,0≤η i)→∑i,η i•a i=0→0≤∑i,η i*y i):
  ∃w,∀i,0≤ a i w+y i:=by
 set n:=Module.finrank ℝ V
 let b:=Module.finBasis ℝ V
 let A:V →ₗ[ℝ] (ι→ℝ):=LinearMap.pi a
 let g:ι ⊕ (Fin n ⊕ Fin n)→(ι→ℝ):=fun k=>match k with
  | Sum.inl i=>Pi.single i 1
  | Sum.inr (Sum.inl k)=> A (b k)
  | Sum.inr (Sum.inr k)=>-A (b k)
 by_cases hy:y∈coO g Finset.univ
 ·obtain ⟨c,hc,hyc⟩:=hy
  refine ⟨-∑k,(c (Sum.inr (Sum.inl k))-c (Sum.inr (Sum.inr k)))•b k,fun i=>?_⟩
  have hyi:=congrFun hyc i
  simp only[Fintype.sum_sum_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,g,
   Pi.neg_apply,A,LinearMap.pi_apply] at hyi
  rw[sum_eq_single i (fun j _ hj=>by simp [Ne.symm hj]) (by simp)] at hyi
  simp only[map_neg,map_sum,map_smul,smul_eq_mul,Pi.single_eq_same,mul_one] at hyi ⊢
  have:=hc (Sum.inl i)
  have e:∑x,(c (Sum.inr (Sum.inl x))-c (Sum.inr (Sum.inr x)))*(a i) (b x) =
    ∑x,c (Sum.inr (Sum.inl x))*(a i) (b x) +
     ∑x,c (Sum.inr (Sum.inr x))*-(a i) (b x):=by
   rw[←sum_add_distrib];exact sum_congr rfl fun x _=>by ring
  linarith
 ·exfalso
  obtain ⟨f,hf,hfy⟩:=exDON g Finset.univ hy
  set η:ι→ℝ:=fun i=> f (Pi.single i 1)
  have hη:∀i,0≤η i:=fun i=>hf _ (meCOO g (Finset.mem_univ (Sum.inl i)))
  have hfA:∀k,f (A (b k))=0:=by
   intro k
   have h1:=hf _ (meCOO g (Finset.mem_univ (Sum.inr (Sum.inl k))))
   have h2:=hf _ (meCOO g (Finset.mem_univ (Sum.inr (Sum.inr k))))
   simp only[g,map_neg] at h1 h2
   linarith
  have hf5:∀z:ι→ℝ,f z=∑i,η i*z i:=by
   intro z
   conv_lhs=>rw [pi_eq_sum_univ z]
   simp only[map_sum,map_smul,smul_eq_mul,η]
   refine sum_congr rfl fun i _=>?_
   rw[mul_comm];congr 2;ext j;simp [Pi.single_apply,eq_comm]
  have hsum:∑i,η i•a i=0:=by
   ext w
   have:f (A w)=0:=by
    rw[←b.sum_repr w,map_sum,map_sum]
    simp[map_smul,hfA]
   rw[hf5] at this
   simpa[A,LinearMap.pi_apply] using this
  have:=h η hη hsum
  rw[hf5] at hfy
  linarith
theorem hoEZ {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (a:ι→ E →ₗ[ℝ] ℝ):
  ∃L:ℝ,0≤ L∧∀y:ι→ℝ,(∃w,∀i,0≤ a i w+y i) →
   ∃v,(∀i,0≤ a i v+y i)∧‖v‖≤ L*∑i,max 0 (-y i):=by
 let g:ι→ E:=fun i=>(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (a i))
 have hg:∀i w,inner ℝ (g i) w=a i w:=fun i w=>by
  simp[g,InnerProductSpace.toDual_symm_apply]
 obtain ⟨K,hK0,hK⟩:=exCB g
 refine ⟨K,hK0,fun y ⟨w0,hw0⟩=>?_⟩
 set P:Set E:={w | ∀i,0≤ a i w+y i}
 have hPc:IsClosed P:=by
  simp only[P,Set.setOf_forall]
  exact isClosed_iInter fun i=>isClosed_le continuous_const
   (((a i).continuous_of_finiteDimensional).add continuous_const)
 have hP5:Convex ℝ P:=by
  intro u hu w hw α β hα hβ hαβ i
  have h1:=hu i;have h2:=hw i
  rw[map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have:y i=α*y i+β*y i:=by rw [←add_mul,hαβ,one_mul]
  nlinarith[mul_nonneg hα h1,mul_nonneg hβ h2]
 obtain ⟨v,hvP,hvmin⟩:=exists_norm_eq_iInf_of_complete_convex ⟨w0,show w0∈P from hw0⟩ hPc.isComplete
  hP5 0
 have hVI:=(norm_eq_iInf_iff_real_inner_le_zero hP5 hvP).1 hvmin
 set J:=Finset.univ.filter (fun i=> a i v+y i=0)
 have hc16:v∈coO g J:=by
  by_contra hnot
  obtain ⟨f,hf,hfv⟩:=exDON g J hnot
  set d:=(InnerProductSpace.toDual ℝ E).symm f
  have hd:∀x,inner ℝ d x=f x:=fun x=>by simp [d,InnerProductSpace.toDual_symm_apply]
  have hJd:∀j∈J,0≤ a j d:=by
   intro j hj
   have:=hf _ (meCOO g hj)
   rw[←hd,ipComm,hg] at this;exact this
  set m:=∑i∈Finset.univ.filter (fun i=> a i v+y i≠0),|a i d|/(a i v+y i)
  have hm:0≤ m:=sum_nonneg fun i hi=>div_nonneg (abs_nonneg _) (hvP i)
  set ε:=1/(1+m)
  have hε:0<ε:=by positivity
  have hn6:v+ε•d∈P:=by
   intro i
   rw[map_add,map_smul,smul_eq_mul]
   by_cases hi:a i v+y i=0
   ·have:=hJd i (mem_filter.2 ⟨Finset.mem_univ _,hi⟩)
    nlinarith
   ·have hs:0< a i v+y i:=lt_of_le_of_ne (hvP i) (Ne.symm hi)
    have hle:|a i d|/(a i v+y i)≤ m:=
     single_le_sum (f:=fun i=>|a i d|/(a i v+y i))
      (fun i _=>div_nonneg (abs_nonneg _) (hvP i))
      (mem_filter.2 ⟨Finset.mem_univ _,hi⟩)
    rw[div_le_iff₀ hs] at hle
    have h1:ε*|a i d| ≤ a i v+y i:=by
     simp only[ε]
     rw[div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
     nlinarith
    have:=neg_abs_le (a i d)
    nlinarith
  have:=hVI _ hn6
  rw[zero_sub,add_sub_cancel_left,inner_neg_left,ipSmR,ipComm,hd] at this
  nlinarith
 obtain ⟨S,hSJ,hSind,c,hc,hvc⟩:=caC g J v hc16
 have hc12:∀j∈S,c j≤ K*‖v‖:=by
  intro j hj
  have:=hK S hSind c j hj
  rw[←hvc] at this
  exact (le_abs_self _).trans this
 refine ⟨v,hvP,?_⟩
 have hn9:‖v‖^2≤ K*‖v‖*∑i,max 0 (-y i):=by
  have e1:‖v‖^2=∑j∈S,c j*a j v:=by
   rw[←ipSelf]
   nth_rewrite 1 [hvc]
   rw[sum_inner]
   exact sum_congr rfl fun j _=>by rw [inner_smul_left,hg];simp
  have e2:∀j∈S,a j v=-y j:=fun j hj=>by
   have:=(mem_filter.1 (hSJ hj)).2;linarith
  rw[e1,sum_congr rfl fun j hj=>by rw [e2 j hj]]
  calc
   ∑j∈S,c j*-y j≤∑j∈S,(K*‖v‖)*max 0 (-y j):=by
     refine sum_le_sum fun j hj=>?_
     have h1:=hc12 j hj
     have h2:=hc j
     have h3:-y j≤ max 0 (-y j):=le_max_right _ _
     have h4:0≤ max 0 (-y j):=le_max_left _ _
     calc
      c j*-y j≤ c j*max 0 (-y j):=mulLeL h3 h2
      _≤ K*‖v‖*max 0 (-y j):=mulLeR h1 h4
   _=K*‖v‖*∑j∈S,max 0 (-y j):=by rw [mul_sum]
   _≤ K*‖v‖*∑i,max 0 (-y i):=by
     apply mulLeL _ (by positivity)
     exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _=>le_max_left _ _
 rcases (normNN v).eq_or_lt with h0 | hp8
 ·rw [←h0];exact mul_nonneg hK0 (sum_nonneg fun i _=>le_max_left _ _)
 ·have:‖v‖*‖v‖≤‖v‖*(K*∑i,max 0 (-y i)):=by nlinarith
  exact le_of_mul_le_mul_left this hp8
theorem hoB {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (a:ι→ V →ₗ[ℝ] ℝ):
  ∃L:ℝ,0≤ L∧∀(y:ι→ℝ) (w₀:V),(∃w,∀i,0≤ a i w+y i) →
   ∃w,(∀i,0≤ a i w+y i)∧‖w-w₀‖≤ L*∑i,max 0 (-(a i w₀+y i)):=by
 let e:V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)):=toEuclidean
 let f:EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V:=e.symm
 let a':ι→ EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →ₗ[ℝ] ℝ:=
  fun i=>(a i).comp f.toLinearMap
 obtain ⟨L,hL,h⟩:=hoEZ a'
 refine ⟨‖f‖*L,mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hL,
  fun y w₀ ⟨w,hw⟩=>?_⟩
 have ha':∀i u,a' i u=a i (e.symm u):=fun i u=>rfl
 obtain ⟨u,hu,hub⟩:=h (fun i=> a i w₀+y i) ⟨e (w-w₀),fun i=>by
  rw[ha',ContinuousLinearEquiv.symm_apply_apply,map_sub];linarith [hw i]⟩
 refine ⟨w₀+e.symm u,fun i=>?_,?_⟩
 ·have:=hu i;rw [ha'] at this;rw [map_add];linarith
 ·rw [add_sub_cancel_left]
  calc
   ‖f u‖≤‖f‖*‖u‖:=f.le_opNorm u
   _≤‖f‖*(L*∑i,max 0 (-(a i w₀+y i))):=
     mulLeL hub (ContinuousLinearMap.opNorm_nonneg _)
   _=_:=by ring
end Locking
end
end ConeFarkas
section LockingAbstract
open scoped BigOperators
noncomputable section
open Classical
namespace Locking
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
 {ι:Type*} [Fintype ι]
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma geI (w:ℕ→ V) {c s:ℝ} (hc:0≤ c) (h0:w 0=0)
  (hs23:∀k,‖w (k+2)-w (k+1)‖≤ c*(‖w (k+1)‖+‖w k‖+s)*‖w (k+1)-w k‖)
  (hs17:c*(4*‖w 1‖+s)≤1/2):
  ∀k,‖w (k+1)-w k‖≤(1/2)^k*‖w 1‖ ∧
   ‖w (k+1)‖≤2*(1-(1/2)^(k+1))*‖w 1‖∧‖w k‖≤2*‖w 1‖:=by
 have hw1:=normNN (w 1)
 intro k
 induction k with
 | zero=>simp [h0];linarith
 | succ k ih =>
  obtain ⟨ih1,ih2,ih3⟩:=ih
  have hp:(0:ℝ)≤(1/2)^(k+1):=by positivity
  have hp1:((1:ℝ)/2)^(k+1)≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  have hk1:‖w (k+1)‖≤2*‖w 1‖:=by nlinarith
  have hs:0≤‖w (k+1)‖+‖w k‖+s→ c*(‖w (k+1)‖+‖w k‖+s)≤1/2:=by
   intro _
   calc
    c*(‖w (k+1)‖+‖w k‖+s)≤ c*(4*‖w 1‖+s):=by
      apply mulLeL _ hc;linarith
    _≤1/2:=hs17
  have hd:=hs23 k
  have hnn:=normNN (w (k+1)-w k)
  have h1:‖w (k+2)-w (k+1)‖≤(1/2)^(k+1)*‖w 1‖:=by
   by_cases hp8:0≤‖w (k+1)‖+‖w k‖+s
   ·have:=hs hp8
    calc
     ‖w (k+2)-w (k+1)‖≤ c*(‖w (k+1)‖+‖w k‖+s)*‖w (k+1)-w k‖:=hd
     _≤1/2*((1/2)^k*‖w 1‖):=mul_le_mul this ih1 hnn (by norm_num)
     _=(1/2)^(k+1)*‖w 1‖:=by ring
   ·push_neg at hp8
    have:c*(‖w (k+1)‖+‖w k‖+s)*‖w (k+1)-w k‖≤0:=
     mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hp8.le) hnn
    nlinarith
  refine ⟨h1,?_,hk1⟩
  have:=norm_sub_norm_le (w (k+2)) (w (k+1))
  have e:((1:ℝ)/2)^(k+2)=(1/2)^(k+1)/2:=by ring
  rw[e]
  nlinarith
omit [FiniteDimensional ℝ V] in
lemma biSL (B:V →L[ℝ] V →L[ℝ] ℝ) (u u':V):
  |B u u-B u' u'| ≤‖B‖*(‖u‖+‖u'‖)*‖u-u'‖:=by
 have e:B u u-B u' u'=B (u-u') u+B u' (u-u'):=by
  simp only[map_sub,ContinuousLinearMap.sub_apply];ring
 rw[e]
 have h1:|B (u-u') u| ≤‖B‖*‖u-u'‖*‖u‖:=by
  have:=B.le_opNorm₂ (u-u') u;rwa [Real.norm_eq_abs] at this
 have h2:|B u' (u-u')| ≤‖B‖*‖u'‖*‖u-u'‖:=by
  have:=B.le_opNorm₂ u' (u-u');rwa [Real.norm_eq_abs] at this
 have:=B.opNorm_nonneg
 calc
  |B (u-u') u+B u' (u-u')| ≤ |B (u-u') u|+|B u' (u-u')|:=abs_add_le _ _
  _≤_:=by nlinarith [normNN u,normNN u',normNN (u-u')]
theorem exSOS (a:ι→ V →ₗ[ℝ] ℝ) (B:ι→ V →L[ℝ] V →L[ℝ] ℝ)
  (hs24:∀η:ι→ℝ,(∀i,0≤η i)→∑i,η i•a i=0 →
   ∀z,0≤∑i,η i*B i z z)
  (v:V) (hv:∀i,0≤ a i v):
  ∃M δ:ℝ,0<δ∧∀t∈Set.Ioo 0 δ,∃z:V,
   ‖z-t•v‖≤ M*t^2∧∀i,0≤ a i z+B i z z:=by
 obtain ⟨L,hL,hhoff⟩:=hoB a
 set K:=∑i,‖B i‖
 have hK:0≤ K:=sum_nonneg fun i _=>(B i).opNorm_nonneg
 have hBK:∀i,‖B i‖≤ K:=fun i =>
  single_le_sum (f:=fun i=>‖B i‖) (fun i _=>(B i).opNorm_nonneg) (Finset.mem_univ i)
 have hf4:∀u:V,∃w,∀i,0≤ a i w+B i u u:=fun u =>
  faF a _ fun η hη hη0=>hs24 η hη hη0 u
 set R:=L*K*‖v‖^2
 have hR:0≤ R:=by positivity
 set c:=L*K
 have hc:0≤ c:=mul_nonneg hL hK
 set δ:=min 1 (1/(4*(c*(4*R+2*‖v‖)+1)))
 have hδ:0<δ:=lt_min one_pos (by positivity)
 refine ⟨2*R,δ,hδ,fun t ht=>?_⟩
 have ht0:=ht.1
 have ht1:t≤1:=ht.2.le.trans (min_le_left _ _)
 have ht2:t≤1/(4*(c*(4*R+2*‖v‖)+1)):=ht.2.le.trans (min_le_right _ _)
 have hse:∀u:V,∃w,(∀i,0≤ a i w+B i (t•v+u) (t•v+u)) ∧
   ‖w-u‖≤ L*∑i,max 0 (-(a i u+B i (t•v+u) (t•v+u))):=
  fun u=>hhoff _ u (hf4 _)
 choose step hstep1 hstep2 using hse
 set w:ℕ→ V:=fun k=>step^[k] 0
 have hw0:w 0=0:=rfl
 have hw5:∀k,w (k+1)=step (w k):=fun k=>Function.iterate_succ_apply' _ _ _
 have hw1:‖w 1‖≤ R*t^2:=by
  have h:=hstep2 0
  rw[sub_zero] at h
  refine h.trans ?_
  simp only[map_zero,zero_add,add_zero]
  have:∑i,max 0 (-(B i (t•v) (t•v)))≤ K*(t^2*‖v‖^2):=by
   rw[sum_mul]
   refine sum_le_sum fun i _=>max_le (by positivity) ?_
   have h:=(B i).le_opNorm₂ (t•v) (t•v)
   rw[Real.norm_eq_abs,norm_smul,Real.norm_of_nonneg ht0.le] at h
   have:=neg_le_abs (B i (t•v) (t•v))
   have:=hBK i
   have:=(B i).opNorm_nonneg
   nlinarith[normNN v,sq_nonneg t]
  calc
   L*∑i,max 0 (-(B i (t•v) (t•v)))≤ L*(K*(t^2*‖v‖^2)):=
     mulLeL this hL
   _=R*t^2:=by ring
 have hc21:∀k,‖w (k+2)-w (k+1)‖ ≤
   c*(‖w (k+1)‖+‖w k‖+2*t*‖v‖)*‖w (k+1)-w k‖:=by
  intro k
  have h:=hstep2 (w (k+1))
  rw[←hw5] at h
  refine h.trans ?_
  have hfe:=hstep1 (w k)
  rw[←hw5] at hfe
  have hsum:∑i,max 0 (-(a i (w (k+1))+B i (t•v+w (k+1)) (t•v+w (k+1)))) ≤
    K*((‖w (k+1)‖+‖w k‖+2*t*‖v‖)*‖w (k+1)-w k‖):=by
   rw[sum_mul]
   refine sum_le_sum fun i _=>max_le (by positivity) ?_
   have hb:=biSL (B i) (t•v+w k) (t•v+w (k+1))
   have hn1:‖t•v+w k‖≤ t*‖v‖+‖w k‖:=by
    refine (norm_add_le _ _).trans ?_;rw [norm_smul,Real.norm_of_nonneg ht0.le]
   have hn2:‖t•v+w (k+1)‖≤ t*‖v‖+‖w (k+1)‖:=by
    refine (norm_add_le _ _).trans ?_;rw [norm_smul,Real.norm_of_nonneg ht0.le]
   have hd10:t•v+w k-(t•v+w (k+1))=-(w (k+1)-w k):=by abel
   rw[hd10,norm_neg] at hb
   have h1:=(abs_le.1 hb).2
   have h2:=hfe i
   have hnn:=normNN (w (k+1)-w k)
   have h3:‖B i‖*(‖t•v+w k‖+‖t•v+w (k+1)‖)*‖w (k+1)-w k‖ ≤
     ‖B i‖*((‖w (k+1)‖+‖w k‖+2*t*‖v‖)*‖w (k+1)-w k‖):=by
    rw[←mul_assoc]
    exact mulLeR
     (mulLeL (by linarith) (B i).opNorm_nonneg) hnn
   linarith
  calc
   L*_≤ L*(K*((‖w (k+1)‖+‖w k‖+2*t*‖v‖)*‖w (k+1)-w k‖)):=
     mulLeL hsum hL
   _=_:=by ring
 have hs17:c*(4*‖w 1‖+2*t*‖v‖)≤1/2:=by
  have h1:4*‖w 1‖+2*t*‖v‖≤ t*(4*R+2*‖v‖):=by
   have:R*t^2≤ R*t:=by
    apply mulLeL _ hR;nlinarith
   nlinarith
  have h2:c*(t*(4*R+2*‖v‖))≤1/2:=by
   rw[leDiv (by positivity)] at ht2
   have hX:0≤ c*(4*R+2*‖v‖):=by positivity
   nlinarith
  calc
   c*(4*‖w 1‖+2*t*‖v‖)≤ c*(t*(4*R+2*‖v‖)):=
     mulLeL h1 hc
   _≤1/2:=h2
 have hg3:=geI w hc hw0 hc21 hs17
 have hc7:CauchySeq w:=by
  refine cauchySeq_of_le_geometric (1/2) ‖w 1‖ (by norm_num) fun k=>?_
  rw[distN,←norm_neg,neg_sub,mul_comm]
  exact (hg3 k).1
 obtain ⟨wl,hwl⟩:=cauchySeq_tendsto_of_complete hc7
 have hwn1:‖wl‖≤2*‖w 1‖:=
  le_of_tendsto hwl.norm (Filter.Eventually.of_forall fun k=>(hg3 k).2.2)
 have hcA1:∀i,Continuous (a i):=fun i=>(a i).continuous_of_finiteDimensional
 have hcQ:∀i,Continuous fun u:V=> B i (t•v+u) (t•v+u):=by
  intro i;fun_prop
 have hfl1:∀i,0≤ a i wl+B i (t•v+wl) (t•v+wl):=by
  intro i
  have h1:Filter.Tendsto (fun k=> a i (w (k+1))+B i (t•v+w k) (t•v+w k))
    Filter.atTop (nhds (a i wl+B i (t•v+wl) (t•v+wl))):=by
   refine Filter.Tendsto.add ?_ (((hcQ i).tendsto wl).comp hwl)
   exact ((hcA1 i).tendsto wl).comp ((Filter.tendsto_add_atTop_iff_nat 1).2 hwl)
  refine ge_of_tendsto h1 (Filter.Eventually.of_forall fun k=>?_)
  have:=hstep1 (w k) i
  rw[←hw5] at this
  exact this
 refine ⟨t•v+wl,?_,fun i=>?_⟩
 ·rw [add_sub_cancel_left]
  linarith
 ·have:=hfl1 i
  have:=hv i
  rw[map_add,map_smul,smul_eq_mul]
  nlinarith
end Locking
end
end LockingAbstract
section NegativePlane
open scoped BigOperators
noncomputable section
open Classical
variable {ι:Type*}
def quF (S:Finset ι) (W:ι→ι→ℝ) (f:ι→ℝ):ℝ:=
 ∑i∈S,∑j∈S,W i j*f i*f j
def biF (S:Finset ι) (W:ι→ι→ℝ) (f g:ι→ℝ):ℝ:=
 ∑i∈S,∑j∈S,W i j*f i*g j
def NoNP (S:Finset ι) (W:ι→ι→ℝ):Prop:=
 ∀f g:ι→ℝ,¬∀a b:ℝ,(a≠0∨b≠0)→ quF S W (fun i=> a*f i+b*g i)<0
lemma quFC (S:Finset ι) (W:ι→ι→ℝ) (f g:ι→ℝ) (a b:ℝ):
  quF S W (fun i=> a*f i+b*g i) =
   a^2*biF S W f f+a*b*(biF S W f g+biF S W g f) +
    b^2*biF S W g g:=by
 unfold quF biF
 simp only[mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
 ring
lemma biNOD {A B C:ℝ} (hA:A<0) (hD:0<4*A*C-B^2) (a b:ℝ)
  (hab:a≠0∨b≠0):A*a^2+B*a*b+C*b^2<0:=by
 have key:4*A*(A*a^2+B*a*b+C*b^2) =
   (2*A*a+B*b)^2+(4*A*C-B^2)*b^2:=by ring
 have hp8:0<(2*A*a+B*b)^2+(4*A*C-B^2)*b^2:=by
  rcases hab with ha | hb
  ·by_cases hb:b=0
   ·subst hb
    have:0<(2*A*a)^2:=by
     have:2*A*a≠0:=by
      have:A≠0:=hA.ne
      positivity
     positivity
    simpa using this
   ·have:0< b^2:=by positivity
    have:=mulPos hD this
    nlinarith[sq_nonneg (2*A*a+B*b)]
  ·have:0< b^2:=by positivity
   have:=mulPos hD this
   nlinarith[sq_nonneg (2*A*a+B*b)]
 by_contra h
 push_neg at h
 nlinarith
lemma grONP {S:Finset ι} {W:ι→ι→ℝ} {f g:ι→ℝ}
  (h:∀a b:ℝ,(a≠0∨b≠0)→ quF S W (fun i=> a*f i+b*g i)<0):
  biF S W f f<0 ∧
   0<4*biF S W f f*biF S W g g -
    (biF S W f g+biF S W g f)^2:=by
 set A:=biF S W f f
 set B:=biF S W f g+biF S W g f
 set C:=biF S W g g
 have hq:∀a b:ℝ,(a≠0∨b≠0)→ A*a^2+B*a*b+C*b^2<0:=by
  intro a b hab
  have:=h a b hab
  rw[quFC] at this
  linarith
 have hA:A<0:=by simpa using hq 1 0 (Or.inl one_ne_zero)
 refine ⟨hA,?_⟩
 have h2:=hq B (-2*A) (Or.inr (by intro h0;apply hA.ne;linarith))
 have:A*B^2+B*B*(-2*A)+C*(-2*A)^2=A*(4*A*C-B^2):=by ring
 rw[this] at h2
 by_contra hle
 push_neg at hle
 nlinarith
end
end NegativePlane
section MinkowskiPlane
open scoped BigOperators Real
noncomputable section
open Real Finset
def eF (θ x y:ℝ):ℝ:=2*x*y/sin θ-cos θ/sin θ*(x^2+y^2)
def edB (θ x y x' y':ℝ):ℝ:=
 (x*y'+x'*y)/sin θ-cos θ/sin θ*(x*x'+y*y')
def poF (k:ℕ) (θ g:ℕ→ℝ):ℝ:=
 ∑m∈range k,eF (θ m) (g m) (g ((m+1)%k))
def poB (k:ℕ) (θ g g':ℕ→ℝ):ℝ:=
 ∑m∈range k,edB (θ m) (g m) (g ((m+1)%k)) (g' m) (g' ((m+1)%k))
structure VaG (k:ℕ) (θ:ℕ→ℝ):Prop where
 three_le:3≤ k
 pos:∀m< k,0<θ m
 lt_pi:∀m< k,θ m<π
 sum_eq:∑m∈range k,θ m=2*π
def NoPP {α:Type*} (q:(α→ℝ)→ℝ):Prop:=
 ∀f g:α→ℝ,¬∀a b:ℝ,(a≠0∨b≠0)→0< q (fun m=> a*f m+b*g m)
lemma edFC (θ x y x' y' a b:ℝ):
  eF θ (a*x+b*x') (a*y+b*y') =
   a^2*eF θ x y+2*(a*b)*edB θ x y x' y'+b^2*eF θ x' y':=by
 unfold eF edB
 ring
lemma poFC (k:ℕ) (θ g g':ℕ→ℝ) (a b:ℝ):
  poF k θ (fun m=> a*g m+b*g' m) =
   a^2*poF k θ g+2*(a*b)*poB k θ g g'+b^2*poF k θ g':=by
 unfold poF poB
 simp only[edFC,mul_sum,←sum_add_distrib]
lemma noPPO {α:Type*} (q:(α→ℝ)→ℝ) (c:ℝ) (L₁ L₂:(α→ℝ)→ℝ)
  (hL:∀(a b:ℝ) (f g:α→ℝ),L₁ (fun m=> a*f m+b*g m)=a*L₁ f+b*L₁ g)
  (hq:∀f,q f=c*L₁ f*L₂ f):NoPP q:=by
 intro f g h
 by_cases hfg:L₁ g≠0∨-L₁ f≠0
 ·have:=h (L₁ g) (-L₁ f) hfg
  rw[hq,hL] at this
  have h0:L₁ g*L₁ f+-L₁ f*L₁ g=0:=by ring
  rw[h0] at this
  simp at this
 ·push_neg at hfg
  have:=h 1 0 (Or.inl one_ne_zero)
  rw[hq,hL] at this
  have h0:(1:ℝ)*L₁ f+0*L₁ g=0:=by
   have:L₁ f=0:=by linarith [hfg.2]
   rw[this];ring
  rw[h0] at this
  simp at this
lemma edFME (α β x y z:ℝ) (h1:sin α≠0) (h2:sin β≠0)
  (h3:sin (α+β)≠0):
  eF (α+β) x z-eF α x y-eF β y z =
   (sin (α+β)*y-sin β*x-sin α*z)^2/(sin (α+β)*sin α*sin β):=by
 unfold eF
 have hs:=sin_add α β
 have hc:=cos_add α β
 field_simp
 rw[hs,hc]
 have e1:=sin_sq_add_cos_sq α
 have e2:=sin_sq_add_cos_sq β
 linear_combination (x^2*sin β^2)*e1+(z^2*sin α^2)*e2
lemma edFM {α β:ℝ} (hα:0<α) (hβ:0<β) (hαβ:α+β<π) (x y z:ℝ):
  eF α x y+eF β y z≤ eF (α+β) x z:=by
 have s1:0< sin α:=sin_pos_of_pos_of_lt_pi hα (by linarith)
 have s2:0< sin β:=sin_pos_of_pos_of_lt_pi hβ (by linarith)
 have s3:0< sin (α+β):=sin_pos_of_pos_of_lt_pi (by linarith) hαβ
 have:=edFME α β x y z s1.ne' s2.ne' s3.ne'
 have:0≤(sin (α+β)*y-sin β*x-sin α*z)^2/(sin (α+β)*sin α*sin β):=by
  positivity
 linarith
lemma edFT (a b x y z:ℝ) (ha:sin a≠0) (hb:sin b≠0)
  (hc:sin (2*π-a-b)≠0):
  eF a x y+eF b y z+eF (2*π-a-b) z x =
   (sin b*x+sin (2*π-a-b)*y+sin a*z)^2 /
    (sin a*sin b*sin (2*π-a-b)):=by
 have hs:sin (2*π-a-b)=-(sin a*cos b+cos a*sin b):=by
  rw[show 2*π-a-b=-(a+b)+2*π by ring,sin_add_two_pi,sin_neg,sin_add]
 have hco:cos (2*π-a-b)=cos a*cos b-sin a*sin b:=by
  rw[show 2*π-a-b=-(a+b)+2*π by ring,cos_add_two_pi,cos_neg,cos_add]
 unfold eF
 rw[hco]
 rw[hs] at hc ⊢
 have hc':sin a*cos b+cos a*sin b≠0:=fun h=>hc (by rw [h];ring)
 rw[div_neg,neg_mul,mul_neg,div_neg,div_neg]
 field_simp
 have e1:=sin_sq_add_cos_sq a
 have e2:=sin_sq_add_cos_sq b
 linear_combination (-x^2*sin b^2)*e1+(-z^2*sin a^2)*e2
lemma edFP (α g₀ g₁ g₂ g₃:ℝ) (hs:sin α≠0):
  eF α g₀ g₁+eF (π-α) g₁ g₂+eF α g₂ g₃+eF (π-α) g₃ g₀ =
   2/sin α*((g₀+g₂)*(g₁+g₃)):=by
 unfold eF
 rw[sin_pi_sub,cos_pi_sub]
 field_simp
 ring
lemma suRSM (k:ℕ) (G:ℕ→ℝ):
  ∑m∈range k,G ((m+1)%k)=∑m∈range k,G m:=by
 rcases k with _ | n
 ·simp
 ·rw [sum_range_succ,Finset.sum_range_succ' G]
  have h1:∀m∈range n,G ((m+1)%(n+1))=G (m+1):=by
   intro m hm
   rw[Nat.mod_eq_of_lt (by simp at hm;omega)]
  rw[sum_congr rfl h1,Nat.mod_self]
lemma suRR (k r:ℕ) (G:ℕ→ℝ):
  ∑m∈range k,G ((m+r)%k)=∑m∈range k,G m:=by
 induction r generalizing G with
 | zero =>
  refine sum_congr rfl fun m hm=>?_
  rw[Nat.add_zero,Nat.mod_eq_of_lt (mem_range.1 hm)]
 | succ r ih =>
  rw[←ih G,←suRSM k (fun j=> G ((j+r)%k))]
  refine sum_congr rfl fun m _=>?_
  simp only[Nat.mod_add_mod]
  congr 2
  omega
lemma poFR (k r:ℕ) (θ g:ℕ→ℝ):
  poF k (fun m=>θ ((m+r)%k)) (fun m=> g ((m+r)%k))=poF k θ g:=by
 unfold poF
 rw[←suRR k r (fun j=>eF (θ j) (g j) (g ((j+1)%k)))]
 refine sum_congr rfl fun m _=>?_
 simp only[Nat.mod_add_mod]
 congr 3
 omega
lemma VaG.rot {k:ℕ} {θ:ℕ→ℝ} (hv:VaG k θ) (r:ℕ):
  VaG k (fun m=>θ ((m+r)%k)) where
 three_le:=hv.three_le
 pos m _:=hv.pos _ (Nat.mod_lt _ (by have:=hv.three_le;omega))
 lt_pi m _:=hv.lt_pi _ (Nat.mod_lt _ (by have:=hv.three_le;omega))
 sum_eq:=by rw [suRR k r θ];exact hv.sum_eq
lemma noPPO2 {k r:ℕ} {θ:ℕ→ℝ}
  (h:NoPP (poF k (fun m=>θ ((m+r)%k)))):NoPP (poF k θ):=by
 intro f g hfg
 apply h (fun m=> f ((m+r)%k)) (fun m=> g ((m+r)%k))
 intro a b hab
 have:=hfg a b hab
 rw[←poFR k r] at this
 exact this
lemma poFLM (j:ℕ) (θ g:ℕ→ℝ) (hα:0<θ j) (hβ:0<θ (j+1))
  (hαβ:θ j+θ (j+1)<π):
  poF (j+2) θ g≤ poF (j+1) (Function.update θ j (θ j+θ (j+1))) g:=by
 unfold poF
 rw[sum_range_succ,sum_range_succ,sum_range_succ]
 have h1:∑m∈range j,eF (θ m) (g m) (g ((m+1)%(j+2))) =
   ∑m∈range j,eF (Function.update θ j (θ j+θ (j+1)) m) (g m)
    (g ((m+1)%(j+1))):=by
  refine sum_congr rfl fun m hm=>?_
  have hm':=mem_range.1 hm
  rw[Function.update_of_ne (by omega),Nat.mod_eq_of_lt (by omega),
   Nat.mod_eq_of_lt (by omega)]
 rw[h1,Function.update_self,Nat.mod_eq_of_lt (by omega:j+1< j+2),
  show j+1+1=j+2 by ring,Nat.mod_self,Nat.mod_self]
 have:=edFM hα hβ hαβ (g j) (g (j+1)) (g 0)
 linarith
lemma VaG.merge {j:ℕ} {θ:ℕ→ℝ} (hv:VaG (j+2) θ) (hj:2≤ j)
  (hαβ:θ j+θ (j+1)<π):
  VaG (j+1) (Function.update θ j (θ j+θ (j+1))) where
 three_le:=by omega
 pos m hm:=by
  rcases eq_or_ne m j with rfl | hne
  ·rw [Function.update_self];linarith [hv.pos m (by omega),hv.pos (m+1) (by omega)]
  ·rw [Function.update_of_ne hne];exact hv.pos m (by omega)
 lt_pi m hm:=by
  rcases eq_or_ne m j with rfl | hne
  ·rw [Function.update_self];exact hαβ
  ·rw [Function.update_of_ne hne];exact hv.lt_pi m (by omega)
 sum_eq:=by
  have:=hv.sum_eq
  rw[sum_range_succ,sum_range_succ] at this
  rw[sum_range_succ,Function.update_self]
  have h1:∑m∈range j,Function.update θ j (θ j+θ (j+1)) m=∑m∈range j,θ m:=
   sum_congr rfl fun m hm=>by
    rw[Function.update_of_ne (by have:=mem_range.1 hm;omega)]
  rw[h1];linarith
lemma poFT (θ g:ℕ→ℝ):
  poF 3 θ g=eF (θ 0) (g 0) (g 1)+eF (θ 1) (g 1) (g 2) +
   eF (θ 2) (g 2) (g 0):=by
 simp[poF,sum_range_succ]
lemma poFF2 (θ g:ℕ→ℝ):
  poF 4 θ g=eF (θ 0) (g 0) (g 1)+eF (θ 1) (g 1) (g 2) +
   eF (θ 2) (g 2) (g 3)+eF (θ 3) (g 3) (g 0):=by
 simp[poF,sum_range_succ]
lemma noPPT {θ:ℕ→ℝ} (hv:VaG 3 θ):NoPP (poF 3 θ):=by
 have hsum:=hv.sum_eq
 simp only[sum_range_succ,Finset.sum_range_zero,zero_add] at hsum
 have h2:θ 2=2*π-θ 0-θ 1:=by linarith
 have hs:∀m<3,sin (θ m)≠0:=fun m hm =>
  (sin_pos_of_pos_of_lt_pi (hv.pos m hm) (hv.lt_pi m hm)).ne'
 have hs2:=hs 2 (by norm_num)
 rw[h2] at hs2
 refine noPPO _ (1/(sin (θ 0)*sin (θ 1)*sin (θ 2)))
  (fun g=>sin (θ 1)*g 0+sin (θ 2)*g 1+sin (θ 0)*g 2)
  (fun g=>sin (θ 1)*g 0+sin (θ 2)*g 1+sin (θ 0)*g 2) ?_ ?_
 ·intro a b f g;ring
 ·intro g
  rw[poFT,h2,edFT _ _ _ _ _ (hs 0 (by norm_num)) (hs 1 (by norm_num))
   hs2]
  ring
lemma noPPP {θ:ℕ→ℝ} (hv:VaG 4 θ)
  (h01:θ 1=π-θ 0) (h12:θ 2=θ 0) (h23:θ 3=π-θ 0):
  NoPP (poF 4 θ):=by
 have hs:sin (θ 0)≠0:=
  (sin_pos_of_pos_of_lt_pi (hv.pos 0 (by norm_num)) (hv.lt_pi 0 (by norm_num))).ne'
 refine noPPO _ (2/sin (θ 0)) (fun g=> g 0+g 2) (fun g=> g 1+g 3) ?_ ?_
 ·intro a b f g;ring
 ·intro g
  rw[poFF2,h01,h12,h23,edFP _ _ _ _ _ hs]
  ring
lemma exSPO {k:ℕ} {θ:ℕ→ℝ} (hv:VaG k θ) (hk:4≤ k):
  (∃m< k,θ m+θ ((m+1)%k)<π) ∨
   (k=4∧θ 1=π-θ 0∧θ 2=θ 0∧θ 3=π-θ 0):=by
 by_contra hcon
 push_neg at hcon
 obtain ⟨hs12,hpar⟩:=hcon
 have hs28:∑m∈range k,(θ m+θ ((m+1)%k))=4*π:=by
  rw[sum_add_distrib,suRSM k θ,hv.sum_eq];ring
 have hge:∑m∈range k,(π:ℝ)≤∑m∈range k,(θ m+θ ((m+1)%k)):=
  sum_le_sum fun m hm=>hs12 m (mem_range.1 hm)
 rw[hs28,sum_const,Finset.card_range,nsmul_eq_mul] at hge
 have hk4:(k:ℝ)≤4:=by nlinarith [pi_pos]
 have hk':k=4:=by
  have:k≤4:=by exact_mod_cast hk4
  omega
 subst hk'
 have hs:=hv.sum_eq
 simp only[sum_range_succ,Finset.sum_range_zero,zero_add] at hs
 have a0:=hs12 0 (by norm_num)
 have a1:=hs12 1 (by norm_num)
 have a2:=hs12 2 (by norm_num)
 have a3:=hs12 3 (by norm_num)
 norm_num at a0 a1 a2 a3
 apply hpar rfl<;>linarith
theorem poFNP:∀(k:ℕ) (θ:ℕ→ℝ),VaG k θ→ NoPP (poF k θ):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro θ hv
 have hk3:=hv.three_le
 rcases Nat.lt_or_ge k 4 with hk | hk
 ·have:k=3:=by omega
  subst this
  exact noPPT hv
 rcases exSPO hv hk with ⟨m,hm,hs12⟩ | ⟨rfl,h1,h2,h3⟩
 ·
  obtain ⟨j,rfl⟩:∃j,k=j+2:=⟨k-2,by omega⟩
  set r:=m+2 with hr
  set θ':ℕ→ℝ:=fun i=>θ ((i+r)%(j+2)) with hθ'
  have hv':VaG (j+2) θ':=hv.rot r
  have e1:θ' j=θ m:=by
   simp only[θ',r]
   rw[show j+(m+2)=m+(j+2) by ring,Nat.add_mod_right,Nat.mod_eq_of_lt hm]
  have e2:θ' (j+1)=θ ((m+1)%(j+2)):=by
   simp only[θ',r]
   rw[show j+1+(m+2)=(m+1)+(j+2) by ring,Nat.add_mod_right]
  have hshort':θ' j+θ' (j+1)<π:=by rw [e1,e2];exact hs12
  apply noPPO2 (r:=r)
  have hm6:=ih (j+1) (by omega) _ (hv'.merge (by omega) hshort')
  intro f g hfg
  apply hm6 f g
  intro a b hab
  exact lt_of_lt_of_le (hfg a b hab)
   (poFLM j θ' _ (hv'.pos j (by omega)) (hv'.pos (j+1) (by omega)) hshort')
 ·exact noPPP hv h1 h2 h3
theorem poFM {k:ℕ} {θ:ℕ→ℝ} (hv:VaG k θ) (p g:ℕ→ℝ)
  (hp:0< poF k θ p):
  poF k θ p*poF k θ g≤ poB k θ p g^2:=by
 by_contra hlt
 push_neg at hlt
 apply poFNP k θ hv p g
 intro a b hab
 rw[poFC]
 set A:=poF k θ p
 set B:=poB k θ p g
 set C:=poF k θ g
 have key:A*(A*a^2+2*(a*b)*B+C*b^2) =
   (A*a+B*b)^2+(A*C-B^2)*b^2:=by ring
 have hp8:0<(A*a+B*b)^2+(A*C-B^2)*b^2:=by
  rcases eq_or_ne b 0 with hb | hb
  ·subst hb
   have ha:a≠0:=by tauto
   have:A*a≠0:=mul_ne_zero hp.ne' ha
   simpa using pow_pos (abs_pos.2 this) 2 |>.trans_eq (sq_abs _)
  ·have:0<(A*C-B^2)*b^2:=mulPos (by linarith) (by positivity)
   nlinarith[sq_nonneg (A*a+B*b)]
 have:0< A*(A*a^2+2*(a*b)*B+C*b^2):=by rw [key];exact hp8
 have:=(pos_iff_pos_of_mul_pos this).1 hp
 linarith
end
end MinkowskiPlane
section HilbertLorentz
open scoped BigOperators
noncomputable section
open Classical
section Core
variable {κ:Type*} [Fintype κ]
def maB (H:κ→κ→ℝ) (x w:κ→ℝ):ℝ:=∑i,∑j,H i j*x i*w j
def wN (D:κ→ℝ) (x:κ→ℝ):ℝ:=∑i,D i*x i^2
def wI (D:κ→ℝ) (x w:κ→ℝ):ℝ:=∑i,D i*x i*w i
lemma maBAS (H:κ→κ→ℝ) (x w:κ→ℝ) (t:ℝ):
  maB H (fun i=> x i+t*w i) (fun i=> x i+t*w i) =
   maB H x x+t*(maB H x w+maB H w x)+t^2*maB H w w:=by
 unfold maB
 simp only[mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
 ring
lemma maBC (H:κ→κ→ℝ) (hs:∀i j,H i j=H j i) (x w:κ→ℝ):
  maB H x w=maB H w x:=by
 unfold maB
 rw[sum_comm]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
 rw[hs];ring
lemma wNAS (D x w:κ→ℝ) (t:ℝ):
  wN D (fun i=> x i+t*w i)=wN D x+t*(2*wI D x w)+t^2*wN D w:=by
 unfold wN wI
 simp only[mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun i _=>?_
 ring
lemma maBS (H:κ→κ→ℝ) (x:κ→ℝ) (c:ℝ):
  maB H (fun i=> c*x i) (fun i=> c*x i)=c^2*maB H x x:=by
 unfold maB
 simp only[mul_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
 ring
lemma wNS (D x:κ→ℝ) (c:ℝ):wN D (fun i=> c*x i)=c^2*wN D x:=by
 unfold wN
 simp only[mul_sum]
 refine sum_congr rfl fun i _=>?_
 ring
lemma wNN {D:κ→ℝ} (hD:∀i,0< D i) (x:κ→ℝ):0≤ wN D x:=
 sum_nonneg fun i _=>mul_nonneg (hD i).le (sq_nonneg _)
lemma eqZOW {D:κ→ℝ} (hD:∀i,0< D i) {x:κ→ℝ}
  (hx:wN D x=0) (i:κ):x i=0:=by
 have:=(sum_eq_zero_iff_of_nonneg fun i _=>mul_nonneg (hD i).le (sq_nonneg (x i))).1
  hx i (Finset.mem_univ _)
 rcases mul_eq_zero.1 this with h | h
 ·exact absurd h (hD i).ne'
 ·exact pow_eq_zero_iff (n:=2) (by norm_num) |>.1 h
lemma eqZOL {a c:ℝ} (h:∀t:ℝ,a*t+c*t^2≤0):a=0:=by
 have h1:=h (a/(1+|c|))
 have hc:0<1+|c|:=by positivity
 have h2:a*(a/(1+|c|))+c*(a/(1+|c|))^2 =
   a^2*(1+|c|+c)/(1+|c|)^2:=by
  field_simp
 rw[h2] at h1
 have h3:0<1+|c|+c:=by have:=neg_abs_le c;linarith
 have h4:a^2*(1+|c|+c)≤0:=by
  have:=div_nonpos_iff.1 h1
  rcases this with ⟨_,h⟩ | ⟨h,_⟩
  ·nlinarith [sq_nonneg (1+|c|)]
  ·exact h
 have:a^2≤0:=by nlinarith [sq_nonneg a]
 exact pow_eq_zero_iff (n:=2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg a))
lemma fiV (H:κ→κ→ℝ) (D:κ→ℝ) (lam:ℝ) (y w:κ→ℝ)
  (hm4:∀t:ℝ,maB H (fun i=> y i+t*w i) (fun i=> y i+t*w i) ≤
   lam*wN D (fun i=> y i+t*w i))
  (hy:maB H y y=lam*wN D y):
  maB H y w+maB H w y=lam*(2*wI D y w):=by
 have:=eqZOL (a:=maB H y w+maB H w y-lam*(2*wI D y w))
  (c:=maB H w w-lam*wN D w) fun t=>by
   have h:=hm4 t
   rw[maBAS,wNAS] at h
   nlinarith
 linarith
def maV (H:κ→κ→ℝ) (x:κ→ℝ) (i:κ):ℝ:=∑j,H i j*x j
lemma maBES (H:κ→κ→ℝ) (x w:κ→ℝ):
  maB H x w=∑i,x i*maV H w i:=by
 unfold maB maV
 refine sum_congr rfl fun i _=>?_
 rw[mul_sum]
 refine sum_congr rfl fun j _=>?_
 ring
lemma matBil_eq_sum_matVec' (H:κ→κ→ℝ) (hs:∀i j,H i j=H j i) (x w:κ→ℝ):
  maB H x w=∑j,w j*maV H x j:=by
 rw[maBC H hs,maBES]
lemma poOEN (H:κ→κ→ℝ) (D:κ→ℝ) (c:ℝ)
  (ho1:∀i j,i≠j→0≤ H i j)
  (hc17:∀U:Finset κ,U.Nonempty→ U≠Finset.univ→∃i∈U,∃j∉U,0< H i j)
  (v:κ→ℝ) (hv0:∀i,0≤ v i) (hv:∃i,v i≠0)
  (he4:∀i,maV H v i=c*D i*v i):∀i,0< v i:=by
 by_contra hcon
 push_neg at hcon
 obtain ⟨i₀,hi₀⟩:=hcon
 set U:=Finset.univ.filter (fun i=> v i=0)
 have hU:U.Nonempty:=⟨i₀,by simp [U];linarith [hv0 i₀]⟩
 have hU':U≠Finset.univ:=by
  obtain ⟨k,hk⟩:=hv
  intro h
  have:k∈U:=h ▸ Finset.mem_univ k
  simp[U] at this
  exact hk this
 obtain ⟨i,hi,j,hj,hij⟩:=hc17 U hU hU'
 simp only[U,mem_filter,Finset.mem_univ,true_and] at hi hj
 have hvj:0< v j:=lt_of_le_of_ne (hv0 j) (Ne.symm hj)
 have h1:=he4 i
 rw[hi,mul_zero] at h1
 have hne:i≠j:=fun h=>hj (h ▸ hi)
 have h2:0< maV H v i:=by
  unfold maV
  rw[←Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have:0≤∑k∈Finset.univ.erase j,H i k*v k:=by
   refine sum_nonneg fun k _=>?_
   rcases eq_or_ne i k with rfl | hik
   ·rw [hi,mul_zero]
   ·exact mul_nonneg (ho1 i k hik) (hv0 k)
  have:0< H i j*v j:=mulPos hij hvj
  linarith
 linarith
theorem noOHO (H:κ→κ→ℝ) (hs:∀i j,H i j=H j i)
  (ho1:∀i j,i≠j→0≤ H i j)
  (hc17:∀U:Finset κ,U.Nonempty→ U≠Finset.univ→∃i∈U,∃j∉U,0< H i j)
  (h:κ→ℝ) (hh:∀i,0< h i) (hb:∀i,0< maV H h i)
  (hb8:∀f,maB H f f≤∑i,h i/maV H h i*maV H f i^2)
  (x:κ→ℝ) (hx:∑i,maV H h i*x i=0):maB H x x≤0:=by
 set b:=maV H h with hbdef
 set D:κ→ℝ:=fun i=> b i/h i with hDdef
 have hD:∀i,0< D i:=fun i=>div_pos (hb i) (hh i)
 have hDh:∀i,D i*h i=b i:=fun i=>div_mul_cancel₀ _ (hh i).ne'
 by_contra hp8
 push_neg at hp8
 set V:Set (κ→ℝ):={z | ∑i,b i*z i=0}
 have hV2:∀z w,z∈V→ w∈V→∀t:ℝ,(fun i=> z i+t*w i)∈V:=by
  intro z w hz hw t
  simp only[V,Set.mem_setOf_eq] at hz hw ⊢
  simp only[mul_add,sum_add_distrib]
  rw[hz]
  simp only[mul_left_comm (b _) t,←mul_sum,hw,mul_zero,add_zero]
 have hV4:∀z,z∈V→∀c:ℝ,(fun i=> c*z i)∈V:=by
  intro z hz c
  simp only[V,Set.mem_setOf_eq] at hz ⊢
  simp only[mul_left_comm (b _) c,←mul_sum,hz,mul_zero]
 set R:ℝ:=∑i,(1+1/D i)
 have hsb1:∀z,wN D z=1→‖z‖≤ R:=by
  intro z hz
  have hR:0≤ R:=sum_nonneg fun i _=>by have:=hD i;positivity
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i=>?_
  have hzi:D i*z i^2≤1:=by
   rw[←hz]
   exact single_le_sum (f:=fun i=> D i*z i^2)
    (fun i _=>mul_nonneg (hD i).le (sq_nonneg _)) (Finset.mem_univ i)
  have h1:z i^2≤1/D i:=by rw [leDiv (hD i)];linarith
  have h2:|z i| ≤1+1/D i:=by
   nlinarith[sq_abs (z i),abs_nonneg (z i),sq_nonneg (|z i|-1)]
  rw[Real.norm_eq_abs]
  calc
   |z i| ≤1+1/D i:=h2
   _≤ R:=single_le_sum (f:=fun i=>1+1/D i)
     (fun i _=>by have:=hD i;positivity) (Finset.mem_univ i)
 have hcQ:Continuous fun z:κ→ℝ=>maB H z z:=by
  unfold maB;fun_prop
 have hcN:Continuous fun z:κ→ℝ=>wN D z:=by
  unfold wN;fun_prop
 have hcL:Continuous fun z:κ→ℝ=>∑i,b i*z i:=by fun_prop
 have hn9:∀z,z≠0→0< wN D z:=by
  intro z hz
  rcases (wNN hD z).lt_or_eq with h | h
  ·exact h
  ·exact absurd (funext fun i=>eqZOW hD h.symm i) hz
 have hs5:∀z,z≠0→ wN D (fun i=>(wN D z)⁻¹^(1/2:ℝ)*z i)=1:=by
  intro z hz
  rw[wNS]
  have:=hn9 z hz
  rw[←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  norm_num
  field_simp
 set KV:={z:κ→ℝ | wN D z=1∧∑i,b i*z i=0}
 have hKV:IsCompact KV:=by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  ·exact (isClosed_eq hcN continuous_const).inter (isClosed_eq hcL continuous_const)
  ·exact (Metric.isBounded_closedBall (x:=(0:κ→ℝ)) (r:=R)).subset fun z hz=>by
    simpa using hsb1 z hz.1
 have hx0:x≠0:=by
  rintro rfl
  simp[maB] at hp8
 set x':=fun i=>(wN D x)⁻¹^(1/2:ℝ)*x i
 have hx'K:x'∈KV:=⟨hs5 x hx0,hV4 x hx _⟩
 obtain ⟨y,hyK,hymax⟩:=hKV.exists_isMaxOn ⟨x',hx'K⟩ hcQ.continuousOn
 set lam:=maB H y y
 have hlp:0< lam:=by
  have h1:maB H x' x'≤ lam:=hymax hx'K
  have hq:maB H x' x'=((wN D x)⁻¹^(1/2:ℝ))^2*maB H x x:=maBS _ _ _
  have:0< maB H x' x':=by
   rw[hq]
   have:0<(wN D x)⁻¹^(1/2:ℝ):=by have:=hn9 x hx0;positivity
   positivity
  linarith
 have hbV1:∀z∈V,maB H z z≤ lam*wN D z:=by
  intro z hz
  by_cases hz0:z=0
  ·subst hz0;simp [maB,wN]
  ·have hzK:(fun i=>(wN D z)⁻¹^(1/2:ℝ)*z i)∈KV:=
    ⟨hs5 z hz0,hV4 z hz _⟩
   have h1:=hymax hzK
   simp only[Set.mem_setOf_eq] at h1
   rw[maBS] at h1
   have hN:=hn9 z hz0
   have hc:((wN D z)⁻¹^(1/2:ℝ))^2=(wN D z)⁻¹:=by
    rw[←Real.rpow_natCast,←Real.rpow_mul (by positivity)];norm_num
   rw[hc] at h1
   have:=mulLeL h1 hN.le
   rw[←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul] at this
   linarith
 have hyN:wN D y=1:=hyK.1
 have hyV:y∈V:=hyK.2
 have hv3:∀w∈V,maB H y w=lam*wI D y w:=by
  intro w hw
  have:=fiV H D lam y w (fun t=>hbV1 _ (hV2 y w hyV hw t))
   (by rw [hyN,mul_one])
  rw[maBC H hs w y] at this
  linarith
 set r:κ→ℝ:=fun i=>maV H y i-lam*D i*y i
 have hrh:∑i,r i*h i=0:=by
  have h1:∑i,maV H y i*h i=∑i,b i*y i:=by
   calc
    ∑i,maV H y i*h i=maB H h y:=by
      rw[maBES];exact sum_congr rfl fun i _=>mul_comm _ _
    _=∑i,b i*y i:=by
      rw[matBil_eq_sum_matVec' H hs];exact sum_congr rfl fun i _=>mul_comm _ _
  have h2:∑i,lam*D i*y i*h i=lam*∑i,b i*y i:=by
   rw[mul_sum]
   exact sum_congr rfl fun i _=>by rw [←hDh i];ring
  simp only[r,sub_mul,sum_sub_distrib,h1,h2]
  rw[show ∑i,b i*y i=0 from hyV];ring
 have hrw:∀w∈V,∑i,r i*w i=0:=by
  intro w hw
  have:=hv3 w hw
  rw[matBil_eq_sum_matVec' H hs] at this
  simp only[r,sub_mul,sum_sub_distrib]
  have h2:∑i,lam*D i*y i*w i=lam*wI D y w:=by
   rw[wI,mul_sum];exact sum_congr rfl fun i _=>by ring
  rw[h2,←this,sub_eq_zero]
  exact sum_congr rfl fun i _=>mul_comm _ _
 haveI:Nonempty κ:=by
  by_contra hc
  exact hx0 (funext fun i=>absurd ⟨i⟩ hc)
 have hbh:0<∑i,b i*h i:=
  Finset.sum_pos (fun i _=>mulPos (hb i) (hh i)) ⟨Classical.arbitrary κ,Finset.mem_univ _⟩
 have hr0:∀i,r i=0:=by
  set α:=(∑i,b i*r i)/∑i,b i*h i
  have hwV:(fun i=> r i+(-α)*h i)∈V:=by
   simp only[V,Set.mem_setOf_eq,mul_add,sum_add_distrib]
   simp only[mul_left_comm (b _) (-α),←mul_sum]
   simp only[α];field_simp;ring
  have:=hrw _ hwV
  simp only[mul_add,sum_add_distrib] at this
  have h3:∑i,r i*(-α*h i)=0:=by
   simp only[mul_left_comm (r _) (-α),←mul_sum,hrh,mul_zero]
  rw[h3,add_zero] at this
  have hsq:∑i,r i^2=0:=by rw [←this];simp [sq]
  intro i
  have:=(sum_eq_zero_iff_of_nonneg fun i _=>sq_nonneg (r i)).1 hsq i
   (Finset.mem_univ _)
  exact pow_eq_zero_iff (n:=2) (by norm_num) |>.1 this
 have he4:∀i,maV H y i=lam*D i*y i:=fun i=>by
  have:=hr0 i;simp only [r] at this;linarith
 have hl11:1≤ lam:=by
  have h1:=hb8 y
  have h2:∑i,h i/b i*maV H y i^2=lam^2*wN D y:=by
   rw[wN,mul_sum]
   refine sum_congr rfl fun i _=>?_
   rw[he4 i]
   have:=hh i;have:=hb i
   simp only[D];field_simp
  rw[h2,hyN] at h1
  nlinarith
 set K:={z:κ→ℝ | wN D z=1}
 have hK:IsCompact K:=by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hcN continuous_const) ?_
  exact (Metric.isBounded_closedBall (x:=(0:κ→ℝ)) (r:=R)).subset fun z hz=>by
   simpa using hsb1 z hz
 obtain ⟨z,hzK,hzmax⟩:=hK.exists_isMaxOn ⟨y,hyN⟩ hcQ.continuousOn
 set mu:=maB H z z
 have hb9:∀w,maB H w w≤ mu*wN D w:=by
  intro w
  by_cases hw0:w=0
  ·subst hw0;simp [maB,wN]
  ·have hwK:(fun i=>(wN D w)⁻¹^(1/2:ℝ)*w i)∈K:=hs5 w hw0
   have h1:=hzmax hwK
   simp only[Set.mem_setOf_eq] at h1
   rw[maBS] at h1
   have hN:=hn9 w hw0
   have hc:((wN D w)⁻¹^(1/2:ℝ))^2=(wN D w)⁻¹:=by
    rw[←Real.rpow_natCast,←Real.rpow_mul (by positivity)];norm_num
   rw[hc] at h1
   have:=mulLeL h1 hN.le
   rw[←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul] at this
   linarith
 have hag:∀w:κ→ℝ,maB H w w≤ maB H (fun i=>|w i|) (fun i=>|w i|):=by
  intro w
  unfold maB
  refine sum_le_sum fun i _=>sum_le_sum fun j _=>?_
  rcases eq_or_ne i j with rfl | hij
  ·rw [mul_assoc,mul_assoc,←abs_mul_abs_self (w i)]
  ·rw [mul_assoc,mul_assoc,←abs_mul (w i) (w j)]
   exact mulLeL (le_abs_self _) (ho1 i j hij)
 have hwN:∀w:κ→ℝ,wN D (fun i=>|w i|)=wN D w:=by
  intro w;simp [wN,sq_abs]
 have hge1:∀w,maB H w w=mu*wN D w→∀i,maV H w i=mu*D i*w i:=by
  intro w hw
  have hvar':∀v,maB H w v=mu*wI D w v:=by
   intro v
   have:=fiV H D mu w v (fun t=>hb9 _) hw
   rw[maBC H hs v w] at this
   linarith
  set r':κ→ℝ:=fun i=>maV H w i-mu*D i*w i
  have:∑i,r' i*r' i=0:=by
   have:=hvar' r'
   rw[matBil_eq_sum_matVec' H hs] at this
   simp only[r',sub_mul,sum_sub_distrib]
   have h2:∑i,mu*D i*w i*r' i=mu*wI D w r':=by
    rw[wI,mul_sum];exact sum_congr rfl fun i _=>by ring
   rw[h2,←this,sub_eq_zero]
   exact sum_congr rfl fun i _=>mul_comm _ _
  intro i
  have:=(sum_eq_zero_iff_of_nonneg fun i _=>mul_self_nonneg (r' i)).1 this i
   (Finset.mem_univ _)
  have:=mul_self_eq_zero.1 this
  simp only[r'] at this
  linarith
 have hmu:mu=1:=by
  have hz3:maB H (fun i=>|z i|) (fun i=>|z i|)=mu*wN D (fun i=>|z i|):=by
   apply le_antisymm (hb9 _)
   rw[hwN,hzK.out,mul_one]
   exact hag z
  have he:=hge1 _ hz3
  have h1:∑i,h i*maV H (fun i=>|z i|) i=∑i,b i*|z i|:=by
   rw[←maBES,matBil_eq_sum_matVec' H hs]
   exact sum_congr rfl fun i _=>by rw [mul_comm]
  have h2:∑i,h i*maV H (fun i=>|z i|) i=mu*∑i,b i*|z i|:=by
   rw[mul_sum]
   exact sum_congr rfl fun i _=>by rw [he i,←hDh i];ring
  have hz0:∃i,z i≠0:=by
   by_contra hc;push_neg at hc
   have:wN D z=0:=by simp [wN,hc]
   rw[hzK.out] at this;exact one_ne_zero this
  have hp8:0<∑i,b i*|z i|:=by
   obtain ⟨i,hi⟩:=hz0
   exact sum_pos' (fun j _=>mul_nonneg (hb j).le (abs_nonneg _))
    ⟨i,Finset.mem_univ _,mulPos (hb i) (abs_pos.2 hi)⟩
  have:(mu-1)*∑i,b i*|z i|=0:=by rw [sub_mul,←h2,h1];ring
  rcases mul_eq_zero.1 this with h | h
  ·linarith
  ·linarith
 have hmg:lam≤ mu:=hzmax hyN
 have hl3:lam=1:=by linarith
 have hyg:maB H y y=mu*wN D y:=by rw [hyN,hmu,mul_one];exact hl3
 have hy4:maB H (fun i=>|y i|) (fun i=>|y i|)=mu*wN D (fun i=>|y i|):=by
  apply le_antisymm (hb9 _)
  rw[hwN,hyN,mul_one]
  calc
   mu=maB H y y:=by rw [hyg,hyN,mul_one]
   _≤_:=hag y
 have he1:=hge1 _ hyg
 have he2:=hge1 _ hy4
 have hl9:∀(s:ℝ),∀i,maV H (fun j=>(|y j|+s*y j)/2) i =
   mu*D i*((|y i|+s*y i)/2):=by
  intro s i
  have:maV H (fun j=>(|y j|+s*y j)/2) i =
    (maV H (fun j=>|y j|) i+s*maV H y i)/2:=by
   unfold maV
   rw[mul_sum,←sum_add_distrib,Finset.sum_div]
   exact sum_congr rfl fun j _=>by ring
  rw[this,he1 i,he2 i];ring
 have hy5:∀s:ℝ,(s=1∨s=-1)→(∃i,(|y i|+s*y i)/2≠0) →
   ∀i,0<(|y i|+s*y i)/2:=by
  intro s hs' hne
  refine poOEN H D mu ho1 hc17 _ (fun i=>?_) hne (hl9 s)
  rcases hs' with rfl | rfl
  ·have:=neg_abs_le (y i);linarith
  ·have:=le_abs_self (y i);linarith
 have hyV':∑i,b i*y i=0:=hyV
 have hy0:∃i,y i≠0:=by
  by_contra hc;push_neg at hc
  have:wN D y=0:=by simp [wN,hc]
  rw[hyN] at this;exact one_ne_zero this
 by_cases hp:∃i,(|y i|+1*y i)/2≠0
 ·by_cases hm:∃i,(|y i|+(-1)*y i)/2≠0
  ·have h1:=hy5 1 (Or.inl rfl) hp
   have h2:=hy5 (-1) (Or.inr rfl) hm
   obtain ⟨i⟩:Nonempty κ:=⟨Classical.choose hy0⟩
   have a1:=h1 i
   have a2:=h2 i
   rcases le_or_gt 0 (y i) with hyi | hyi
   ·rw [abs_of_nonneg hyi] at a2;linarith
   ·rw [abs_of_neg hyi] at a1;linarith
  ·push_neg at hm
   have hge:∀i,0≤ y i:=fun i=>by
    have:=hm i
    have:=neg_abs_le (y i)
    have:|y i|=y i:=by linarith
    rw[←this];exact abs_nonneg _
   obtain ⟨i,hi⟩:=hy0
   have:0<∑i,b i*y i:=sum_pos' (fun j _=>mul_nonneg (hb j).le (hge j))
    ⟨i,Finset.mem_univ _,mulPos (hb i) (lt_of_le_of_ne (hge i) (Ne.symm hi))⟩
   linarith
 ·push_neg at hp
  have hle:∀i,y i≤0:=fun i=>by
   have:=hp i
   have:|y i|=-y i:=by linarith
   have:=abs_nonneg (y i)
   linarith
  obtain ⟨i,hi⟩:=hy0
  have:∑i,b i*y i<0:=by
   have:0<∑i,b i*(-y i):=sum_pos'
    (fun j _=>mul_nonneg (hb j).le (by linarith [hle j]))
    ⟨i,Finset.mem_univ _,mulPos (hb i) (by
     have:=lt_of_le_of_ne (hle i) hi;linarith)⟩
   simp only[mul_neg,sum_neg_distrib] at this
   linarith
  linarith
end Core
section Finset
variable {ι:Type*}
def extS (S:Finset ι) (f:S→ℝ) (i:ι):ℝ:=if h:i∈S then f ⟨i,h⟩ else 0
lemma exSC (S:Finset ι) (f:S→ℝ) (i:S):extS S f i=f i:=by
 simp[extS,i.2]
theorem noNPO3 {S:Finset ι} {W:ι→ι→ℝ} (hWs:∀i j,W i j=W j i)
  (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (hc17:∀U⊆S,U.Nonempty→ U≠S→∃i∈U,∃j∈S,j∉U∧W i j<0)
  (h:ι→ℝ) (hh:∀i∈S,0< h i) (hb:∀i∈S,0< -∑j∈S,W i j*h j)
  (hb8:∀f:ι→ℝ,-quF S W f ≤
   ∑i∈S,h i/(-∑j∈S,W i j*h j)*(∑j∈S,W i j*f j)^2):
  NoNP S W:=by
 intro f g hfg
 set c:ι→ℝ:=fun i=>-∑j∈S,W i j*h j
 obtain ⟨x,hxneg,hxc⟩:∃x:ι→ℝ,quF S W x<0∧∑i∈S,c i*x i=0:=by
  set α:=∑i∈S,c i*g i
  set β:=∑i∈S,c i*f i
  by_cases hab:α≠0∨-β≠0
  ·refine ⟨_,hfg α (-β) hab,?_⟩
   simp only[mul_add,sum_add_distrib]
   simp only[mul_left_comm (c _) α,mul_left_comm (c _) (-β),←mul_sum]
   ring
  ·push_neg at hab
   refine ⟨fun i=>1*f i+0*g i,hfg 1 0 (Or.inl one_ne_zero),?_⟩
   simp only[one_mul,zero_mul,add_zero]
   linarith[hab.2]
 set H:S→ S→ℝ:=fun i j=>-W i j
 have hHs:∀i j,H i j=H j i:=fun i j=>by simp [H,hWs]
 have hH2:∀i j,i≠j→0≤ H i j:=fun i j hij=>by
  have:=hn4 i i.2 j j.2 (fun h=>hij (Subtype.ext h))
  simp only[H];linarith
 have hH1:∀U:Finset S,U.Nonempty→ U≠Finset.univ→∃i∈U,∃j∉U,0< H i j:=by
  intro U hU hU'
  set U':Finset ι:=U.map (Function.Embedding.subtype _)
  have hsub:U'⊆S:=fun i hi=>by
   obtain ⟨j,_,rfl⟩:=Finset.mem_map.1 hi;exact j.2
  have hne:U'.Nonempty:=hU.map
  have hne':U'≠S:=by
   intro heq
   apply hU'
   ext i
   simp only[Finset.mem_univ,iff_true]
   have:(i:ι)∈U':=by rw [heq];exact i.2
   obtain ⟨j,hj,hji⟩:=Finset.mem_map.1 this
   rwa [show j=i from Subtype.ext hji] at hj
  obtain ⟨i,hi,j,hjS,hjU,hW⟩:=hc17 U' hsub hne hne'
  obtain ⟨i',hi',rfl⟩:=Finset.mem_map.1 hi
  refine ⟨i',hi',⟨j,hjS⟩,fun hj=>hjU (Finset.mem_map.2 ⟨_,hj,rfl⟩),?_⟩
  simp only[H];simpa using hW
 have hsum:∀F:ι→ℝ,∑i:S,F i=∑i∈S,F i:=fun F=>sum_coe_sort S F
 have hmV:∀(y:ι→ℝ) (i:S),maV H (fun j=> y j) i=-∑j∈S,W i j*y j:=by
  intro y i
  simp only[maV,H,neg_mul,sum_neg_distrib]
  rw[hsum (fun j=> W i j*y j)]
 have hmB1:∀y:ι→ℝ,maB H (fun j=> y j) (fun j=> y j)=-quF S W y:=by
  intro y
  simp only[maB,H,quF,neg_mul,sum_neg_distrib]
  rw[hsum (fun i=>∑j:S,W i j*y i*y j)]
  congr 1
  refine sum_congr rfl fun i _=>?_
  exact hsum (fun j=> W i j*y i*y j)
 have key:=noOHO H hHs hH2 hH1 (fun i=> h i)
  (fun i=>hh i i.2) (fun i=>by rw [hmV];exact hb i i.2) (fun f'=>by
   have h1:=hb8 (extS S f')
   have e2:maB H f' f'=-quF S W (extS S f'):=by
    rw[←hmB1 (extS S f')];simp only [exSC]
   have e3:∀i,maV H f' i=-∑j∈S,W i j*extS S f' j:=fun i=>by
    rw[←hmV];simp only [exSC]
   rw[e2]
   simp only[e3,hmV,neg_sq]
   rw[hsum (fun i=> h i/(-∑j∈S,W i j*h j)*(∑j∈S,W i j*extS S f' j)^2)]
   exact h1)
  (fun i=> x i) (by
   simp only[hmV]
   rw[hsum (fun i=>(-∑j∈S,W i j*h j)*x i)]
   exact hxc)
 rw[hmB1] at key
 linarith
lemma poBS (k:ℕ) (θ p:ℕ→ℝ):poB k θ p p=poF k θ p:=by
 unfold poB poF edB eF
 refine sum_congr rfl fun m _=>?_
 ring
theorem noNPO2 {S:Finset ι} {W:ι→ι→ℝ}
  (hWs:∀i j,W i j=W j i) (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (hc17:∀U⊆S,U.Nonempty→ U≠S→∃i∈U,∃j∈S,j∉U∧W i j<0)
  (h:ι→ℝ) (hh:∀i∈S,0< h i)
  (k:ι→ℕ) (θ:ι→ℕ→ℝ) (hθ:∀i∈S,VaG (k i) (θ i))
  (G:ι→(ι→ℝ)→ℕ→ℝ)
  (hr8:∀f:ι→ℝ,∀i∈S,-∑j∈S,W i j*f j=poB (k i) (θ i) (G i h) (G i f))
  (hsym:∀f:ι→ℝ,-quF S W f=∑i∈S,h i*poF (k i) (θ i) (G i f))
  (ha8:∀i∈S,0< poF (k i) (θ i) (G i h)):
  NoNP S W:=by
 have hb:∀i∈S,-∑j∈S,W i j*h j=poF (k i) (θ i) (G i h):=fun i hi=>by
  rw[hr8 h i hi,poBS]
 have hb':∀i∈S,0< -∑j∈S,W i j*h j:=fun i hi=>(hb i hi).symm ▸ ha8 i hi
 refine noNPO3 hWs hn4 hc17 h hh hb' fun f=>?_
 rw[hsym f]
 refine sum_le_sum fun i hi=>?_
 rw[hb i hi]
 have hp:=ha8 i hi
 have hm8:=poFM (hθ i hi) (G i h) (G i f) hp
 have hW:(∑j∈S,W i j*f j)^2=poB (k i) (θ i) (G i h) (G i f)^2:=by
  rw[←hr8 f i hi,neg_sq]
 rw[hW,div_mul_eq_mul_div,mul_div_assoc]
 refine mulLeL ?_ (hh i hi).le
 rw[leDiv hp]
 linarith
end Finset
end
end HilbertLorentz
section Polytope
open scoped BigOperators
noncomputable section
open Classical
abbrev E3:=EuclideanSpace ℝ (Fin 3)
variable {ι:Type*}
def poK (S:Finset ι) (u:ι→ E3) (h:ι→ℝ):Set E3:=
 {x | ∀k∈S,inner ℝ (u k) x≤ h k}
def pF (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) (i:ι):Set E3:=
 {x | x∈poK S u h∧inner ℝ (u i) x=h i}
def FaP (S:Finset ι) (u:ι→ E3) (h:ι→ℝ):Prop:=
 ∀i∈S,∃x:E3,inner ℝ (u i) x=h i∧∀k∈S,k≠i→ inner ℝ (u k) x< h k
def poH (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) (i j:ι):ℝ:=
 if i=j then
  ∑k∈S.erase i,Metric.diam (pF S u h i∩pF S u h k) /
   √(1-inner ℝ (u i) (u k)^2)*inner ℝ (u i) (u k)
 else
  -(Metric.diam (pF S u h i∩pF S u h j)/√(1-inner ℝ (u i) (u j)^2))
lemma poHS (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) (i j:ι):
  poH S u h i j=poH S u h j i:=by
 unfold poH
 by_cases hij:i=j
 ·subst hij;rfl
 ·rw [if_neg hij,if_neg (Ne.symm hij),Set.inter_comm,ipComm]
lemma poHON (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) {i j:ι}
  (hij:i≠j):poH S u h i j≤0:=by
 unfold poH
 rw[if_neg hij,neg_nonpos]
 exact div_nonneg Metric.diam_nonneg (Real.sqrt_nonneg _)
end
end Polytope
section PolytopeConnected
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma exOP (a b:E3):
  ∃n:E3,n≠0∧inner ℝ n a=0∧inner ℝ n b=0:=by
 let f:E3 →ₗ[ℝ] (Fin 2→ℝ):=
  LinearMap.pi (fun i:Fin 2=>(innerₛₗ ℝ (![a,b] i):E3 →ₗ[ℝ] ℝ))
 have hlt:Module.finrank ℝ (Fin 2→ℝ)< Module.finrank ℝ E3:=by simp
 have hk5:=LinearMap.ker_ne_bot_of_finrank_lt hlt (f:=f)
 obtain ⟨n,hn,hn0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk5
 have h0:=congrFun (LinearMap.mem_ker.1 hn) 0
 have h1:=congrFun (LinearMap.mem_ker.1 hn) 1
 simp[f] at h0 h1
 exact ⟨n,hn0,by rw [ipComm];exact h0,by rw [ipComm];exact h1⟩
lemma poKIC (S:Finset ι) (u:ι→ E3) (h:ι→ℝ):IsClosed (poK S u h):=by
 have:poK S u h=⋂ k∈S,{x | inner ℝ (u k) x≤ h k}:=by
  ext x;simp [poK]
 rw[this]
 exact isClosed_biInter fun k _=>isClosed_le (by fun_prop) continuous_const
lemma poFIC (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) (i:ι):
  IsClosed (pF S u h i):=
 (poKIC S u h).inter (isClosed_eq (by fun_prop) continuous_const)
lemma evANZ (a b:ℝ) (hab:a≠0∨b≠0):
  ∀ᶠ t in 𝓝[≠] (0:ℝ),a+b*t≠0:=by
 rcases hab with ha | hb
 ·have:∀ᶠ t in 𝓝 (0:ℝ),a+b*t≠0:=by
   have hc:Continuous fun t:ℝ=> a+b*t:=by fun_prop
   have:=hc.continuousAt (x:=0) |>.eventually_ne (by simpa using ha)
   exact this
  exact nhdsWithin_le_nhds this
 ·by_cases ha:a=0
  ·filter_upwards [self_mem_nhdsWithin] with t ht
   rw[ha,zero_add]
   exact mul_ne_zero hb ht
  ·have:∀ᶠ t in 𝓝 (0:ℝ),a+b*t≠0:=by
    have hc:Continuous fun t:ℝ=> a+b*t:=by fun_prop
    exact hc.continuousAt (x:=0) |>.eventually_ne (by simpa using ha)
   exact nhdsWithin_le_nhds this
lemma exIP {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hf1:FaP S u h) {a b:ι} (ha:a∈S) (hb:b∈S) (hab:a≠b):
  ∃c:E3,∀k∈S,inner ℝ (u k) c< h k:=by
 choose! p hp1 hp2 using hf1
 refine ⟨(S.card:ℝ)⁻¹•∑i∈S,p i,fun k hk=>?_⟩
 have hc5:(0:ℝ)< S.card:=by exact_mod_cast Finset.card_pos.2 ⟨a,ha⟩
 rw[ipSmR,inner_sum]
 have hlt:∑i∈S,inner ℝ (u k) (p i)<∑i∈S,h k:=by
  apply Finset.sum_lt_sum
  ·intro i hi
   by_cases hik:k=i
   ·subst hik;rw [hp1 k hi]
   ·exact (hp2 i hi k hk hik).le
  ·obtain ⟨i,hi,hik⟩:∃i∈S,k≠i:=by
    by_cases hka:k=a
    ·exact ⟨b,hb,by rw [hka];exact hab⟩
    ·exact ⟨a,ha,hka⟩
   exact ⟨i,hi,hp2 i hi k hk hik⟩
 rw[sum_const,nsmul_eq_mul] at hlt
 calc
  (S.card:ℝ)⁻¹*∑i∈S,inner ℝ (u k) (p i)<(S.card:ℝ)⁻¹*(S.card*h k):=
    mul_lt_mul_of_pos_left hlt (inv_pos.2 hc5)
  _=h k:=by field_simp
section Gauge
variable {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
def gaP (S:Finset ι) (hS:S.Nonempty) (u:ι→ E3) (h:ι→ℝ) (c d:E3):ℝ:=
 S.sup' hS (fun k=>inner ℝ (u k) d/(h k-inner ℝ (u k) c))
def radP (S:Finset ι) (hS:S.Nonempty) (u:ι→ E3) (h:ι→ℝ) (c d:E3):
  E3:=
 c+(gaP S hS u h c d)⁻¹•d
variable (hS:S.Nonempty) {c:E3} (hc:∀k∈S,inner ℝ (u k) c< h k)
include hc
omit hc in
lemma gaPC:Continuous (gaP S hS u h c):=
 Continuous.finset_sup'_apply hS fun k _=>by fun_prop
lemma inLGP {k:ι} (hk:k∈S) (d:E3):
  inner ℝ (u k) d≤ gaP S hS u h c d*(h k-inner ℝ (u k) c):=by
 have h1:=Finset.le_sup' (fun k=>inner ℝ (u k) d/(h k-inner ℝ (u k) c)) hk
 rw[←div_le_iff₀ (sub_pos.2 (hc k hk))]
 exact h1
lemma gaPP (hb5:Bornology.IsBounded (poK S u h)) {d:E3} (hd:d≠0):
  0< gaP S hS u h c d:=by
 by_contra hle
 push_neg at hle
 have ha5:∀k∈S,inner ℝ (u k) d≤0:=fun k hk=>by
  have:=inLGP hS hc hk d
  have:=sub_pos.2 (hc k hk)
  nlinarith
 have hm5:∀s:ℝ,0≤ s→ c+s•d∈poK S u h:=fun s hs k hk=>by
  rw[ipAddR,ipSmR]
  nlinarith[ha5 k hk,hc k hk]
 obtain ⟨R,hR⟩:=hb5.exists_norm_le
 have hdn:0<‖d‖:=normPos.2 hd
 have hR0:‖c‖≤ R:=by simpa using hR _ (hm5 0 le_rfl)
 set s:=(R+‖c‖+1)/‖d‖ with hsdef
 have hs0:0≤ s:=div_nonneg (by linarith [normNN c]) hdn.le
 have h1:=hR _ (hm5 s hs0)
 have h2:‖s•d‖≤‖c+s•d‖+‖c‖:=by
  calc
   ‖s•d‖=‖(c+s•d)-c‖:=by rw [add_sub_cancel_left]
   _≤_:=norm_sub_le _ _
 rw[norm_smul,Real.norm_of_nonneg hs0,hsdef,div_mul_cancel₀ _ hdn.ne'] at h2
 linarith
lemma raPMP (hb5:Bornology.IsBounded (poK S u h)) {d:E3} (hd:d≠0):
  radP S hS u h c d∈poK S u h:=fun k hk=>by
 have hg:=gaPP hS hc hb5 hd
 have h1:=inLGP hS hc hk d
 rw[radP,ipAddR,ipSmR]
 have:(gaP S hS u h c d)⁻¹*inner ℝ (u k) d≤ h k-inner ℝ (u k) c:=by
  rw[inv_mul_le_iff₀ hg];exact h1
 linarith
lemma raPMF (hb5:Bornology.IsBounded (poK S u h)) {d:E3} (hd:d≠0):
  ∃k∈S,radP S hS u h c d∈pF S u h k:=by
 obtain ⟨k,hk,hkeq⟩:=Finset.exists_mem_eq_sup' hS
  (fun k=>inner ℝ (u k) d/(h k-inner ℝ (u k) c))
 refine ⟨k,hk,raPMP hS hc hb5 hd,?_⟩
 have hg:=gaPP hS hc hb5 hd
 have hδ:=sub_pos.2 (hc k hk)
 have hgk:gaP S hS u h c d=inner ℝ (u k) d/(h k-inner ℝ (u k) c):=hkeq
 rw[radP,ipAddR,ipSmR,hgk]
 have hne:inner ℝ (u k) d≠0:=by
  intro h0;rw [hgk,h0,zero_div] at hg;exact lt_irrefl _ hg
 field_simp
 ring
lemma gaPOM {i:ι} (hi:i∈S) {x:E3} (hx:x∈pF S u h i):
  gaP S hS u h c (x-c)=1:=by
 apply le_antisymm
 ·refine Finset.sup'_le hS _ fun k hk=>?_
  rw[div_le_one (sub_pos.2 (hc k hk)),ipSubR]
  linarith[hx.1 k hk]
 ·have hδ:=sub_pos.2 (hc i hi)
  unfold gaP
  refine le_trans ?_ (Finset.le_sup' _ hi)
  simp only[ipSubR,hx.2]
  rw[div_self hδ.ne']
lemma raPOM {i:ι} (hi:i∈S) {x:E3} (hx:x∈pF S u h i):
  radP S hS u h c (x-c)=x:=by
 rw[radP,gaPOM hS hc hi hx,inv_one,one_smul,add_sub_cancel]
end Gauge
lemma exGFP {S:Finset ι} {u:ι→ E3} {h:ι→ℝ} {b:ι}
  (hub:‖u b‖=1) {q₀:E3} (hq₀:inner ℝ (u b) q₀=h b)
  (hq₀':∀k∈S,k≠b→ inner ℝ (u k) q₀< h k) {c:E3} (hcb:inner ℝ (u b) c< h b)
  (N:Finset E3) (hN:∀n∈N,n≠0):
  ∃q:E3,inner ℝ (u b) q=h b∧(∀k∈S,k≠b→ inner ℝ (u k) q< h k) ∧
   ∀n∈N,inner ℝ n (q-c)≠0:=by
 have hub2:inner ℝ (u b) (u b)=(1:ℝ):=by
  rw[ipSelf,hub];norm_num
 set Pr:E3→ E3:=fun v=> v-inner ℝ (u b) v•u b with hPr
 have hPp:∀v,inner ℝ (u b) (Pr v)=0:=fun v=>by
  simp only[Pr,ipSubR,ipSmR,hub2,mul_one,sub_self]
 have hPs1:∀n v,inner ℝ n (Pr v)=inner ℝ (Pr n) v:=fun n v=>by
  simp only[Pr,ipSubR,ipSubL,ipSmR,inner_smul_left,
   RCLike.conj_to_real,ipComm (u b) n,ipComm v (u b)]
  ring
 set E:Fin 3→ E3:=fun k=>EuclideanSpace.single k 1
 set α:E3→ℝ:=fun n=>inner ℝ n (Pr (E 0))
 set β:E3→ℝ:=fun n=>inner ℝ n (Pr (E 1))
 set γ:E3→ℝ:=fun n=>inner ℝ n (Pr (E 2))
 have hc12:∀n,Pr n≠0→α n≠0∨β n≠0∨γ n≠0:=by
  intro n hn
  by_contra hcon
  push_neg at hcon
  apply hn
  ext k
  have hk:inner ℝ (Pr n) (E k)=0:=by
   fin_cases k
   ·rw [←hPs1];exact hcon.1
   ·rw [←hPs1];exact hcon.2.1
   ·rw [←hPs1];exact hcon.2.2
  simpa[E,EuclideanSpace.inner_single_right] using hk
 have hs:∀ᶠ s in 𝓝[≠] (0:ℝ),∀n∈N,(α n≠0∨β n≠0)→α n+β n*s≠0:=by
  rw[eventually_all_finset]
  intro n _
  by_cases hab:α n≠0∨β n≠0
  ·filter_upwards [evANZ _ _ hab] with s hs _ using hs
  ·exact Eventually.of_forall fun s h=>absurd h hab
 obtain ⟨s,hs⟩:=hs.exists
 have ht:∀ᶠ t in 𝓝[≠] (0:ℝ),∀n∈N,Pr n≠0→(α n+β n*s)+γ n*t≠0:=by
  rw[eventually_all_finset]
  intro n hn
  by_cases hP:Pr n≠0
  ·have hab:α n+β n*s≠0∨γ n≠0:=by
    by_cases h1:α n+β n*s≠0
    ·exact Or.inl h1
    ·right
     rcases hc12 n hP with h2 | h2 | h2
     ·exact absurd (hs n hn (Or.inl h2)) h1
     ·exact absurd (hs n hn (Or.inr h2)) h1
     ·exact h2
   filter_upwards [evANZ _ _ hab] with t ht _ using ht
  ·exact Eventually.of_forall fun t h=>absurd h hP
 obtain ⟨t,ht⟩:=ht.exists
 set w:E3:=Pr (E 0)+s•Pr (E 1)+t•Pr (E 2) with hw
 have hwp:inner ℝ (u b) w=0:=by
  simp only[w,ipAddR,ipSmR,hPp,mul_zero,add_zero]
 have hwn:∀n∈N,Pr n≠0→ inner ℝ n w≠0:=by
  intro n hn hP
  have:=ht n hn hP
  simp only[w,ipAddR,ipSmR]
  simp only[α,β,γ] at this
  rw[mul_comm s,mul_comm t]
  exact this
 have hε:∀ᶠ ε in 𝓝[≠] (0:ℝ),
   (∀n∈N,Pr n≠0→ inner ℝ n (q₀-c)+inner ℝ n w*ε≠0) ∧
   (∀k∈S,k≠b→ inner ℝ (u k) q₀+ε*inner ℝ (u k) w< h k):=by
  refine Eventually.and ?_ ?_
  ·rw [eventually_all_finset]
   intro n hn
   by_cases hP:Pr n≠0
   ·filter_upwards [evANZ _ _ (Or.inr (hwn n hn hP))] with ε hε _
     using hε
   ·exact Eventually.of_forall fun ε h=>absurd h hP
  ·rw [eventually_all_finset]
   intro k hk
   apply nhdsWithin_le_nhds
   by_cases hkb:k=b
   ·exact Eventually.of_forall fun ε h=>absurd hkb h
   ·have hc:Continuous fun ε:ℝ=>inner ℝ (u k) q₀+ε*inner ℝ (u k) w:=by fun_prop
    have:=hc.continuousAt (x:=0) |>.eventually (gt_mem_nhds (by
     simpa using hq₀' k hk hkb))
    filter_upwards [this] with ε hε _ using hε
 obtain ⟨ε,hε1,hε2⟩:=hε.exists
 refine ⟨q₀+ε•w,?_,?_,?_⟩
 ·rw [ipAddR,ipSmR,hwp,mul_zero,add_zero,hq₀]
 ·intro k hk hkb
  rw[ipAddR,ipSmR]
  exact hε2 k hk hkb
 ·intro n hn
  by_cases hP:Pr n≠0
  ·have:=hε1 n hn hP
   rw[show q₀+ε•w-c=(q₀-c)+ε•w by abel,ipAddR,ipSmR,
    mul_comm]
   exact this
  ·push_neg at hP
   have hn':n=inner ℝ (u b) n•u b:=by
    have:n-inner ℝ (u b) n•u b=0:=hP
    exact sub_eq_zero.1 this
   have hc01:inner ℝ (u b) n≠0:=by
    intro h0
    rw[h0,zero_smul] at hn'
    exact hN n hn hn'
   rw[hn',inner_smul_left,RCLike.conj_to_real,ipSubR,ipAddR,
    ipSmR,hwp,mul_zero,add_zero,hq₀]
   exact mul_ne_zero hc01 (sub_pos.2 hcb).ne'
theorem poHCA {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hb5:Bornology.IsBounded (poK S u h))
  (hf1:FaP S u h):
  ∀U⊆S,U.Nonempty→ U≠S→∃i∈U,∃j∈S,j∉U∧poH S u h i j<0:=by
 intro U hUS hU hU'
 by_contra hcon
 push_neg at hcon
 obtain ⟨a,haU⟩:=hU
 have haS:=hUS haU
 obtain ⟨b,hbS,hbU⟩:∃b∈S,b∉U:=by
  by_contra hc
  push_neg at hc
  exact hU' (Finset.Subset.antisymm hUS hc)
 have hab:a≠b:=fun e=>hbU (e ▸ haU)
 have hS1:S.Nonempty:=⟨a,haS⟩
 obtain ⟨c,hc⟩:=exIP hf1 haS hbS hab
 have hfac':=hf1
 choose! pt hpt1 hpt2 using hfac'
 have hpf1:∀i∈S,pt i∈pF S u h i:=fun i hi =>
  ⟨fun k hk=>by
   by_cases hki:k=i
   ·subst hki;exact (hpt1 k hi).le
   ·exact (hpt2 i hi k hk hki).le,hpt1 i hi⟩
 have hsub:∀i∈U,∀j∈S,j∉U →
   (pF S u h i∩pF S u h j).Subsingleton:=by
  intro i hi j hj hjU
  have hiS:=hUS hi
  have hij:i≠j:=fun e=>hjU (e ▸ hi)
  have heq:poH S u h i j=0:=
   le_antisymm (poHON S u h hij) (hcon i hi j hj hjU)
  unfold poH at heq
  rw[if_neg hij,neg_eq_zero,div_eq_zero_iff] at heq
  rcases heq with hd | hs
  ·intro x hx y hy
   have hbdd':Bornology.IsBounded (pF S u h i∩pF S u h j):=
    hb5.subset fun z hz=>hz.1.1
   have:=Metric.dist_le_diam_of_mem hbdd' hx hy
   rw[hd] at this
   exact dist_le_zero.1 this
  ·intro x hx y _
   exfalso
   rw[Real.sqrt_eq_zero'] at hs
   set cc:=inner ℝ (u i) (u j) with hcc
   have hn9:‖u j-cc•u i‖^2=1-cc^2:=by
    rw[@norm_sub_sq_real,norm_smul,ipSmR,hu j hj,hu i hiS,ipComm,
     ←hcc,Real.norm_eq_abs,mul_one,sq_abs]
    ring
   have hz4:u j-cc•u i=0:=by
    have:‖u j-cc•u i‖^2≤0:=by rw [hn9];linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff (n:=2) (by norm_num) |>.1
     (le_antisymm this (sq_nonneg _)))
   have hu3:u j=cc•u i:=sub_eq_zero.1 hz4
   have e1:h j=cc*h i:=by
    rw[←hx.2.2,hu3,inner_smul_left,RCLike.conj_to_real,hx.1.2]
   have e2:=hpt2 i hiS j hj (Ne.symm hij)
   rw[hu3,inner_smul_left,RCLike.conj_to_real,hpt1 i hiS] at e2
   linarith
 set P:Set E3:=⋃ i∈U,⋃ j∈S \ U,(pF S u h i∩pF S u h j) with hPdef
 have hP7:P.Finite:=by
  refine Set.Finite.biUnion (Finset.finite_toSet U) fun i hi=>?_
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun j hj=>?_
  have hj':=Finset.mem_sdiff.1 hj
  exact (hsub i hi j hj'.1 hj'.2).finite
 set p:=pt a with hp
 have hpF:p∈pF S u h a:=hpf1 a haS
 have hpc:p-c≠0:=by
  intro h0
  have:p=c:=sub_eq_zero.1 h0
  have:=hc a haS
  rw[←‹p=c›,hp,hpt1 a haS] at this
  exact lt_irrefl _ this
 set nrm:E3→ E3:=fun x=>Classical.choose (exOP (p-c) (x-c))
 have hnrm:∀x,nrm x≠0∧inner ℝ (nrm x) (p-c)=0∧inner ℝ (nrm x) (x-c)=0:=
  fun x=>Classical.choose_spec (exOP (p-c) (x-c))
 set N:Finset E3:=insert (nrm p) (hP7.toFinset.image nrm)
 have hN:∀n∈N,n≠0:=by
  intro n hn
  rcases Finset.mem_insert.1 hn with rfl | hn
  ·exact (hnrm p).1
  ·obtain ⟨x,_,rfl⟩:=Finset.mem_image.1 hn
   exact (hnrm x).1
 obtain ⟨q,hqb,hqk,hqN⟩:=exGFP (S:=S) (hu b hbS) (hpt1 b hbS)
  (hpt2 b hbS) (hc b hbS) N hN
 have hqF:q∈pF S u h b:=
  ⟨fun k hk=>by
   by_cases hkb:k=b
   ·subst hkb;exact hqb.le
   ·exact (hqk k hk hkb).le,hqb⟩
 have hqs:inner ℝ (nrm p) (q-c)≠0:=hqN _ (Finset.mem_insert_self _ _)
 have hqP:∀x∈P,inner ℝ (nrm x) (q-c)≠0:=fun x hx =>
  hqN _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x,hP7.mem_toFinset.2 hx,rfl⟩))
 set d:ℝ→ E3:=fun t=>(1-t)•(p-c)+t•(q-c) with hd
 have hd0:d 0=p-c:=by simp [d]
 have hd1:d 1=q-c:=by simp [d]
 have hdne:∀t∈Set.Icc (0:ℝ) 1,d t≠0:=by
  intro t ht h0
  rcases eq_or_lt_of_le ht.1 with h | h
  ·subst h;rw [hd0] at h0;exact hpc h0
  ·have:inner ℝ (nrm p) (d t)=t*inner ℝ (nrm p) (q-c):=by
    simp only[d,ipAddR,ipSmR,(hnrm p).2.1,mul_zero,zero_add]
   rw[h0,inner_zero_right] at this
   exact mul_ne_zero h.ne' hqs this.symm
 set γ:ℝ→ E3:=fun t=>radP S hS1 u h c (d t) with hγ
 have hγ0:γ 0=p:=by
  simp only[γ,hd0];exact raPOM hS1 hc haS hpF
 have hγ1:γ 1=q:=by
  simp only[γ,hd1];exact raPOM hS1 hc hbS hqF
 have hc30:ContinuousOn γ (Set.Icc 0 1):=by
  have hdc:Continuous d:=by fun_prop
  have hgc:ContinuousOn (fun t=>gaP S hS1 u h c (d t)) (Set.Icc 0 1):=
   ((gaPC hS1).comp hdc).continuousOn
  have hg4:ContinuousOn (fun t=>(gaP S hS1 u h c (d t))⁻¹) (Set.Icc 0 1):=
   hgc.inv₀ fun t ht=>(gaPP hS1 hc hb5 (hdne t ht)).ne'
  exact continuousOn_const.add (hg4.smul hdc.continuousOn)
 have ha9:∀t∈Set.Icc (0:ℝ) 1,γ t∉P:=by
  intro t ht hP
  rcases eq_or_lt_of_le ht.1 with h0 | hp8
  ·subst h0
   rw[hγ0] at hP
   simp only[P,Set.mem_iUnion,Finset.mem_sdiff] at hP
   obtain ⟨i,hi,j,⟨hjS,hjU⟩,hpi,hpj⟩:=hP
   have hij:i≠j:=fun e=>hjU (e ▸ hi)
   by_cases hia:i=a
   ·subst hia
    have:=hpt2 i haS j hjS (Ne.symm hij)
    rw[hpj.2] at this
    exact lt_irrefl _ this
   ·have:=hpt2 a haS i (hUS hi) hia
    rw[hpi.2] at this
    exact lt_irrefl _ this
  ·set y:=γ t
   have hg:=gaPP hS1 hc hb5 (hdne t ht)
   have hy:d t=gaP S hS1 u h c (d t)•(y-c):=by
    simp only[y,γ,radP,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
   have:inner ℝ (nrm y) (d t)=t*inner ℝ (nrm y) (q-c):=by
    simp only[d,ipAddR,ipSmR,(hnrm y).2.1,mul_zero,zero_add]
   rw[hy,ipSmR,(hnrm y).2.2,mul_zero] at this
   exact mul_ne_zero hp8.ne' (hqP y hP) this.symm
 set A:Set E3:=⋃ i∈U,pF S u h i
 set B:Set E3:=⋃ j∈S \ U,pF S u h j
 have hA:IsClosed A:=isClosed_biUnion_finset fun i _=>poFIC S u h i
 have hB:IsClosed B:=isClosed_biUnion_finset fun j _=>poFIC S u h j
 have hT1:=hc30.preimage_isClosed_of_isClosed isClosed_Icc hA
 have hT2:=hc30.preimage_isClosed_of_isClosed isClosed_Icc hB
 have hc27:Set.Icc (0:ℝ) 1⊆(Set.Icc 0 1∩γ ⁻¹' A)∪(Set.Icc 0 1∩γ ⁻¹' B):=by
  intro t ht
  obtain ⟨k,hk,hkF⟩:=raPMF hS1 hc hb5 (hdne t ht)
  by_cases hkU:k∈U
  ·exact Or.inl ⟨ht,Set.mem_biUnion hkU hkF⟩
  ·exact Or.inr ⟨ht,Set.mem_biUnion (Finset.mem_sdiff.2 ⟨hk,hkU⟩) hkF⟩
 have h0:(Set.Icc (0:ℝ) 1∩(Set.Icc 0 1∩γ ⁻¹' A)).Nonempty:=
  ⟨0,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,by
   simp only[Set.mem_preimage,hγ0];exact Set.mem_biUnion haU hpF⟩
 have h1:(Set.Icc (0:ℝ) 1∩(Set.Icc 0 1∩γ ⁻¹' B)).Nonempty:=
  ⟨1,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,by
   simp only[Set.mem_preimage,hγ1]
   exact Set.mem_biUnion (Finset.mem_sdiff.2 ⟨hbS,hbU⟩) hqF⟩
 obtain ⟨t,ht,⟨-,htA⟩,⟨-,htB⟩⟩:=
  isPreconnected_closed_iff.1 isPreconnected_Icc _ _ hT1 hT2 hc27 h0 h1
 apply ha9 t ht
 simp only[Set.mem_preimage,A,B,Set.mem_iUnion] at htA htB
 obtain ⟨i,hi,hti⟩:=htA
 obtain ⟨j,hj,htj⟩:=htB
 exact Set.mem_biUnion hi (Set.mem_biUnion hj ⟨hti,htj⟩)
end
end PolytopeConnected
section MixedVolume
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*}
def vol3 (x y z:E3):ℝ:=
 x 0*(y 1*z 2-y 2*z 1)-x 1*(y 0*z 2-y 2*z 0)+x 2*(y 0*z 1-y 1*z 0)
lemma vo3C (x y z:E3):vol3 y z x=vol3 x y z:=by
 unfold vol3;ring
def lS (u:ι→ E3) (nbr:ι→ℕ→ι) (i:ι) (f:ι→ℝ) (m:ℕ):ℝ:=
 (f (nbr i m)-inner ℝ (u i) (u (nbr i m))*f i)/√(1-inner ℝ (u i) (u (nbr i m))^2)
def coT (cij cik cjk ai bi bj bk ci cj ck:ℝ):ℝ:=
 ai*((bj-cij*bi)*(ck-cik*ci)+(cj-cij*ci)*(bk-cik*bi) -
  (cjk-cij*cik)*((bj-cij*bi)*(cj-cij*ci)/(1-cij^2) +
   (bk-cik*bi)*(ck-cik*ci)/(1-cik^2)))
lemma coTCS (c12 c13 c23 a1 a2 a3 b1 b2 b3 x1 x2 x3:ℝ)
  (h12:1-c12^2≠0) (h13:1-c13^2≠0) (h23:1-c23^2≠0):
  coT c12 c13 c23 a1 b1 b2 b3 x1 x2 x3+coT c23 c12 c13 a2 b2 b3 b1 x2 x3 x1 +
    coT c13 c23 c12 a3 b3 b1 b2 x3 x1 x2 =
   coT c12 c13 c23 b1 a1 a2 a3 x1 x2 x3+coT c23 c12 c13 b2 a2 a3 a1 x2 x3 x1 +
    coT c13 c23 c12 b3 a3 a1 a2 x3 x1 x2:=by
 unfold coT
 field_simp
 ring
lemma edBL {θ cij cik cjk sij sik V bi bj bk ci cj ck:ℝ}
  (hsij:sij^2=1-cij^2) (hsik:sik^2=1-cik^2)
  (hs01:sij≠0) (hs02:sik≠0) (hs03:sin θ≠0)
  (hsin:sin θ*(sij*sik)=V) (hcos:cos θ*(sij*sik)=cjk-cij*cik):
  edB θ ((bj-cij*bi)/sij) ((bk-cik*bi)/sik) ((cj-cij*ci)/sij)
    ((ck-cik*ci)/sik) =
   coT cij cik cjk 1 bi bj bk ci cj ck/V:=by
 have hV:V≠0:=by rw [←hsin];exact mul_ne_zero hs03 (mul_ne_zero hs01 hs02)
 have h1:1-cij^2≠0:=by rw [←hsij];exact pow_ne_zero 2 hs01
 have h2:1-cik^2≠0:=by rw [←hsik];exact pow_ne_zero 2 hs02
 have hcos':cos θ=(cjk-cij*cik)/(sij*sik):=by
  rw[eq_div_iff (mul_ne_zero hs01 hs02)];exact hcos
 have hsin':sin θ=V/(sij*sik):=by
  rw[eq_div_iff (mul_ne_zero hs01 hs02)];exact hsin
 unfold edB coT
 rw[hcos',hsin']
 rw[←hsij,←hsik]
 field_simp
structure LiD (S:Finset ι) (u:ι→ E3) (k:ι→ℕ) (nbr:ι→ℕ→ι)
  (θ:ι→ℕ→ℝ) (T:Finset (ι×ι×ι)):Prop where
 nondeg:∀i∈S,∀m< k i,inner ℝ (u i) (u (nbr i m))^2<1
 sin_ne:∀i∈S,∀m< k i,sin (θ i m)≠0
 sin_eq:∀i∈S,∀m< k i,
  sin (θ i m)*(√(1-inner ℝ (u i) (u (nbr i m))^2) *
   √(1-inner ℝ (u i) (u (nbr i ((m+1)%k i)))^2)) =
   vol3 (u i) (u (nbr i m)) (u (nbr i ((m+1)%k i)))
 cos_eq:∀i∈S,∀m< k i,
  cos (θ i m)*(√(1-inner ℝ (u i) (u (nbr i m))^2) *
   √(1-inner ℝ (u i) (u (nbr i ((m+1)%k i)))^2)) =
   inner ℝ (u (nbr i m)) (u (nbr i ((m+1)%k i))) -
    inner ℝ (u i) (u (nbr i m))*inner ℝ (u i) (u (nbr i ((m+1)%k i)))
 tri_nondeg:∀t∈T,inner ℝ (u t.1) (u t.2.1)^2<1∧inner ℝ (u t.1) (u t.2.2)^2<1 ∧
  inner ℝ (u t.2.1) (u t.2.2)^2<1
 flags:∀F:ι→ι→ι→ℝ,
  ∑i∈S,∑m∈range (k i),F i (nbr i m) (nbr i ((m+1)%k i)) =
   ∑t∈T,(F t.1 t.2.1 t.2.2+F t.2.1 t.2.2 t.1+F t.2.2 t.1 t.2.1)
def flF (u:ι→ E3) (a b c:ι→ℝ) (i j j':ι):ℝ:=
 coT (inner ℝ (u i) (u j)) (inner ℝ (u i) (u j')) (inner ℝ (u j) (u j'))
  (a i) (b i) (b j) (b j') (c i) (c j) (c j')/vol3 (u i) (u j) (u j')
lemma liMEF {S:Finset ι} {u:ι→ E3} {k:ι→ℕ} {nbr:ι→ℕ→ι}
  {θ:ι→ℕ→ℝ} {T:Finset (ι×ι×ι)}
  (hL:LiD S u k nbr θ T) (a b c:ι→ℝ):
  ∑i∈S,a i*poB (k i) (θ i) (lS u nbr i b) (lS u nbr i c) =
   ∑i∈S,∑m∈range (k i),flF u a b c i (nbr i m) (nbr i ((m+1)%k i)):=by
 refine sum_congr rfl fun i hi=>?_
 unfold poB
 rw[mul_sum]
 refine sum_congr rfl fun m hm=>?_
 have hm':=mem_range.1 hm
 have hk:0< k i:=by omega
 have hm1:(m+1)%k i< k i:=Nat.mod_lt _ hk
 have hnd:=hL.nondeg i hi m hm'
 have hnd':=hL.nondeg i hi _ hm1
 have hs:∀x:ℝ,x^2<1→√(1-x^2)^2=1-x^2∧√(1-x^2)≠0:=fun x hx =>
  ⟨Real.sq_sqrt (by linarith),(Real.sqrt_pos.2 (by linarith)).ne'⟩
 obtain ⟨hs1,hs1'⟩:=hs _ hnd
 obtain ⟨hs2,hs2'⟩:=hs _ hnd'
 unfold lS flF
 rw[edBL hs1 hs2 hs1' hs2' (hL.sin_ne i hi m hm') (hL.sin_eq i hi m hm')
  (hL.cos_eq i hi m hm')]
 unfold coT
 ring
theorem liMS3 {S:Finset ι} {u:ι→ E3} {k:ι→ℕ} {nbr:ι→ℕ→ι}
  {θ:ι→ℕ→ℝ} {T:Finset (ι×ι×ι)}
  (hL:LiD S u k nbr θ T) (a b c:ι→ℝ):
  ∑i∈S,a i*poB (k i) (θ i) (lS u nbr i b) (lS u nbr i c) =
   ∑i∈S,b i*poB (k i) (θ i) (lS u nbr i a) (lS u nbr i c):=by
 rw[liMEF hL,liMEF hL,hL.flags,hL.flags]
 refine sum_congr rfl fun t ht=>?_
 obtain ⟨p,q,r⟩:=t
 obtain ⟨h1,h2,h3⟩:=hL.tri_nondeg _ ht
 simp only at h1 h2 h3 ⊢
 unfold flF
 have e1:vol3 (u q) (u r) (u p)=vol3 (u p) (u q) (u r):=vo3C _ _ _
 have e2:vol3 (u r) (u p) (u q)=vol3 (u p) (u q) (u r):=by unfold vol3;ring
 rw[e1,e2]
 rw[ipComm (u p) (u q),ipComm (u p) (u r),ipComm (u q) (u r)]
 rw[←add_div,←add_div,←add_div,←add_div]
 congr 1
 exact coTCS _ _ _ _ _ _ _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
theorem faFSO {S:Finset ι} {u:ι→ E3} {k:ι→ℕ} {nbr:ι→ℕ→ι}
  {θ:ι→ℕ→ℝ} {T:Finset (ι×ι×ι)}
  (hL:LiD S u k nbr θ T) (M:ι→ι→ℝ) (h:ι→ℝ)
  (hr8:∀f:ι→ℝ,∀i∈S,-∑j∈S,M i j*f j =
   poB (k i) (θ i) (lS u nbr i h) (lS u nbr i f))
  (f:ι→ℝ):
  -quF S M f=∑i∈S,h i*poF (k i) (θ i) (lS u nbr i f):=by
 have e1:-quF S M f=∑i∈S,f i*(-∑j∈S,M i j*f j):=by
  unfold quF
  rw[←sum_neg_distrib]
  refine sum_congr rfl fun i _=>?_
  rw[mul_neg,mul_sum]
  congr 1
  refine sum_congr rfl fun j _=>?_
  ring
 rw[e1]
 rw[sum_congr rfl fun i hi=>by rw [hr8 f i hi],liMS3 hL]
 refine sum_congr rfl fun i _=>?_
 rw[poBS]
end
end MixedVolume
section FacetLinks
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*}
def edL (k:ℕ) (θ p:ℕ→ℝ) (m:ℕ):ℝ:=
 (p ((m+k-1)%k)-p m*cos (θ ((m+k-1)%k)))/sin (θ ((m+k-1)%k)) +
  (p ((m+1)%k)-p m*cos (θ m))/sin (θ m)
theorem poBES (k:ℕ) (θ p g:ℕ→ℝ):
  poB k θ p g=∑m∈range k,edL k θ p m*g m:=by
 set A:ℕ→ℝ:=fun m=> p ((m+1)%k)/sin (θ m)-cos (θ m)/sin (θ m)*p m
 set B:ℕ→ℝ:=fun m=> p m/sin (θ m)-cos (θ m)/sin (θ m)*p ((m+1)%k)
 have e1:poB k θ p g =
   ∑m∈range k,A m*g m+∑m∈range k,B m*g ((m+1)%k):=by
  unfold poB edB
  rw[←sum_add_distrib]
  refine sum_congr rfl fun m _=>?_
  simp only[A,B]
  ring
 have e2:∑m∈range k,B m*g ((m+1)%k) =
   ∑m∈range k,B ((m+k-1)%k)*g m:=by
  rw[←suRSM k (fun m=> B ((m+k-1)%k)*g m)]
  refine sum_congr rfl fun m hm=>?_
  have hm':=mem_range.1 hm
  congr 2
  rcases Nat.lt_or_ge (m+1) k with h | h
  ·rw [Nat.mod_eq_of_lt h,show m+1+k-1=m+k by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt hm']
  ·have:m+1=k:=by omega
   rw[this,Nat.mod_self,show 0+k-1=m by omega,Nat.mod_eq_of_lt hm']
 rw[e1,e2,←sum_add_distrib]
 refine sum_congr rfl fun m hm=>?_
 have hm':=mem_range.1 hm
 have hk:0< k:=by omega
 have hi2:((m+k-1)%k+1)%k=m:=by
  rcases Nat.eq_zero_or_pos m with h0 | hp8
  ·subst h0
   rw[show 0+k-1=k-1 by omega,Nat.mod_eq_of_lt (show k-1< k by omega),
    Nat.sub_add_cancel hk,
    Nat.mod_self]
  ·rw [show m+k-1=(m-1)+k by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega:m-1< k),Nat.sub_add_cancel hp8,Nat.mod_eq_of_lt hm']
 simp only[A,B,edL,hi2]
 ring
theorem poHR (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) {i:ι} (hi:i∈S)
  (f:ι→ℝ):
  -∑j∈S,poH S u h i j*f j =
   ∑j∈S.erase i,Metric.diam (pF S u h i∩pF S u h j) *
    ((f j-inner ℝ (u i) (u j)*f i)/√(1-inner ℝ (u i) (u j)^2)):=by
 rw[←Finset.add_sum_erase S _ hi]
 unfold poH
 rw[if_pos rfl,sum_mul,neg_add,←sum_neg_distrib,←sum_neg_distrib,
  ←sum_add_distrib]
 refine sum_congr rfl fun j hj=>?_
 rw[if_neg (Finset.ne_of_mem_erase hj).symm]
 ring
theorem faROE {S:Finset ι} {u:ι→ E3} {h:ι→ℝ} {k:ι→ℕ}
  {nbr:ι→ℕ→ι} {θ:ι→ℕ→ℝ} (h':ι→ℝ) {i:ι} (hi:i∈S)
  (hm5:∀m< k i,nbr i m∈S.erase i)
  (hi8:∀m< k i,∀m'< k i,nbr i m=nbr i m'→ m=m')
  (hl7:∀m< k i,edL (k i) (θ i) (lS u nbr i h') m =
   Metric.diam (pF S u h i∩pF S u h (nbr i m)))
  (hz4:∀j∈S.erase i,(∀m< k i,nbr i m≠j) →
   Metric.diam (pF S u h i∩pF S u h j)=0)
  (f:ι→ℝ):
  -∑j∈S,poH S u h i j*f j =
   poB (k i) (θ i) (lS u nbr i h') (lS u nbr i f):=by
 rw[poHR S u h hi,poBES]
 set I:=(range (k i)).image (nbr i)
 have hI:I⊆S.erase i:=by
  intro j hj
  obtain ⟨m,hm,rfl⟩:=Finset.mem_image.1 hj
  exact hm5 m (mem_range.1 hm)
 rw[←sum_subset hI ?_]
 ·rw [Finset.sum_image fun m hm m' hm' e =>
   hi8 m (mem_range.1 hm) m' (mem_range.1 hm') e]
  refine sum_congr rfl fun m hm=>?_
  rw[hl7 m (mem_range.1 hm)]
  rfl
 ·intro j hj hjI
  rw[hz4 j hj fun m hm e=>hjI (Finset.mem_image.2 ⟨m,mem_range.2 hm,e⟩),
   zero_mul]
end
end FacetLinks
section SimplicialFan
open scoped BigOperators
noncomputable section
open Classical
variable {ι:Type*}
def fC (v:ι→ E3) (τ:Finset ι):Set E3:=
 {z | ∃c:ι→ℝ,(∀i∈τ,0≤ c i)∧z=∑i∈τ,c i•v i}
structure SF (S:Finset ι) (v:ι→ E3) (T:Finset (Finset ι)):Prop where
 subset:∀τ∈T,τ⊆S
 card:∀τ∈T,τ.card=3
 indep:∀τ∈T,LinearIndependent ℝ (fun i:τ=> v i)
 complete:∀z:E3,∃τ∈T,z∈fC v τ
 inter:∀τ∈T,∀τ'∈T,fC v τ∩fC v τ'=fC v (τ∩τ')
def FaE (T:Finset (Finset ι)) (i j:ι):Prop:=
 i≠j∧∃τ∈T,i∈τ∧j∈τ
lemma fiCS (v:ι→ E3) (r:ι→ℝ) (τ:Finset ι) (hr:∀i∈τ,0< r i):
  fC (fun i=> r i•v i) τ=fC v τ:=by
 ext z
 constructor
 ·rintro ⟨c,hc,rfl⟩
  refine ⟨fun i=> c i*r i,fun i hi=>mul_nonneg (hc i hi) (hr i hi).le,?_⟩
  refine sum_congr rfl fun i _=>?_
  simp[smul_smul]
 ·rintro ⟨c,hc,rfl⟩
  refine ⟨fun i=> c i/r i,fun i hi=>div_nonneg (hc i hi) (hr i hi).le,?_⟩
  refine sum_congr rfl fun i hi=>?_
  simp only[smul_smul]
  rw[div_mul_cancel₀ _ (hr i hi).ne']
lemma SF.smul {S:Finset ι} {v:ι→ E3} {T:Finset (Finset ι)}
  (hf2:SF S v T) (r:ι→ℝ) (hr:∀i∈S,0< r i):
  SF S (fun i=> r i•v i) T where
 subset:=hf2.subset
 card:=hf2.card
 indep:=by
  intro τ hτ
  have hli:=hf2.indep τ hτ
  have:=hli.units_smul (fun i:τ=>Units.mk0 (r i) (hr i (hf2.subset τ hτ i.2)).ne')
  convert this using 1
  funext i
  rfl
 complete:=by
  intro z
  obtain ⟨τ,hτ,hz⟩:=hf2.complete z
  refine ⟨τ,hτ,?_⟩
  rwa [fiCS v r τ fun i hi=>hr i (hf2.subset τ hτ hi)]
 inter:=by
  intro τ hτ τ' hτ'
  rw[fiCS v r τ fun i hi=>hr i (hf2.subset τ hτ hi),
   fiCS v r τ' fun i hi=>hr i (hf2.subset τ' hτ' hi),
   fiCS v r (τ∩τ') fun i hi =>
    hr i (hf2.subset τ hτ (Finset.mem_inter.1 hi).1)]
  exact hf2.inter τ hτ τ' hτ'
end
end SimplicialFan
section FanGeometry
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma eqZOI2 {a b c d:E3} (hi7:LinearIndependent ℝ ![a,b,c])
  (ha:inner ℝ a d=0) (hb:inner ℝ b d=0) (hc:inner ℝ c d=0):d=0:=by
 have hs18:=hi7.span_eq_top_of_card_eq_finrank (by simp)
 have hd:d∈(Submodule.span ℝ (Set.range ![a,b,c]))ᗮ:=by
  rw[Submodule.mem_orthogonal']
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  ·rintro _ ⟨k,rfl⟩
   fin_cases k<;>simp [ipComm,ha,hb,hc]
  ·simp
  ·intro x y _ _ hx hy;rw [ipAddR,hx,hy,add_zero]
  ·intro r x _ hx;rw [ipSmR,hx,mul_zero]
 rw[hs18,Submodule.top_orthogonal_eq_bot] at hd
 simpa using hd
lemma inPN {a b n:E3} (ha:‖a‖=1) (hb:‖b‖=1)
  (hab:inner ℝ a b^2<1) (hn:n≠0) (hna:inner ℝ a n=0) (hnb:inner ℝ b n=0):
  LinearIndependent ℝ ![a,b,n]:=by
 rw[Fintype.linearIndependent_iff]
 intro w hw
 simp only[Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at hw
 have haa:inner ℝ a a=(1:ℝ):=by rw [ipSelf,ha];norm_num
 have hbb:inner ℝ b b=(1:ℝ):=by rw [ipSelf,hb];norm_num
 have hnn:0< inner ℝ n n:=real_inner_self_pos.2 hn
 have e1:=congrArg (fun v=>inner ℝ a v) hw
 have e2:=congrArg (fun v=>inner ℝ b v) hw
 have e3:=congrArg (fun v=>inner ℝ n v) hw
 simp only[ipAddR,ipSmR,inner_zero_right] at e1 e2 e3
 rw[ipComm a b] at e2
 rw[ipComm a n,ipComm b n] at e3
 rw[haa,hna] at e1
 rw[hbb,hnb] at e2
 rw[hna,hnb] at e3
 have h2:w 2=0:=by
  have:w 2*inner ℝ n n=0:=by linarith
  rcases mul_eq_zero.1 this with h | h
  ·exact h
  ·linarith
 rw[h2] at e1 e2
 set c:=inner ℝ a b
 have h0:w 0*(1-c^2)=0:=by linear_combination e1-c*e2
 have h0':w 0=0:=by
  rcases mul_eq_zero.1 h0 with h | h
  ·exact h
  ·exfalso;linarith
 have h1:w 1=0:=by rw [h0'] at e2;linarith
 intro i;fin_cases i<;>simp [h0',h1,h2]
lemma eqSN {a b n d:E3} (ha:‖a‖=1) (hb:‖b‖=1)
  (hab:inner ℝ a b^2<1) (hn:n≠0) (hna:inner ℝ a n=0) (hnb:inner ℝ b n=0)
  (hda:inner ℝ a d=0) (hdb:inner ℝ b d=0):
  d=(inner ℝ d n/‖n‖^2)•n:=by
 have hi7:=inPN ha hb hab hn hna hnb
 have hn2:‖n‖^2≠0:=by positivity
 have:=eqZOI2 hi7 (d:=d-(inner ℝ d n/‖n‖^2)•n)
  (by rw [ipSubR,ipSmR,hda,hna];ring)
  (by rw [ipSubR,ipSmR,hdb,hnb];ring)
  (by
    rw [ipSubR,ipSmR,ipSelf,ipComm]
    field_simp;ring)
 exact sub_eq_zero.1 this
lemma eqCOI {a b n v:E3} (ha:‖a‖=1) (hb:‖b‖=1)
  (hab:inner ℝ a b^2<1) (hn:n≠0) (hna:inner ℝ a n=0) (hnb:inner ℝ b n=0)
  (hv:inner ℝ v n=0):∃α β:ℝ,v=α•a+β•b:=by
 have hi7:=inPN ha hb hab hn hna hnb
 set c:=inner ℝ a b with hc
 have hd:(1-c^2)≠0:=by nlinarith
 have haa:inner ℝ a a=(1:ℝ):=by rw [ipSelf,ha];norm_num
 have hbb:inner ℝ b b=(1:ℝ):=by rw [ipSelf,hb];norm_num
 have hna':inner ℝ n a=0:=by rw [ipComm];exact hna
 have hnb':inner ℝ n b=0:=by rw [ipComm];exact hnb
 have hnv:inner ℝ n v=0:=by rw [ipComm];exact hv
 refine ⟨(inner ℝ a v-c*inner ℝ b v)/(1-c^2),
  (inner ℝ b v-c*inner ℝ a v)/(1-c^2),?_⟩
 have:=eqZOI2 hi7 (d:=v-((inner ℝ a v-c*inner ℝ b v)/(1-c^2))•a
   - ((inner ℝ b v-c*inner ℝ a v)/(1-c^2))•b)
  (by simp only [ipSubR,ipSmR,haa,←hc];field_simp;ring)
  (by
    simp only [ipSubR,ipSmR,hbb,ipComm a b,←hc]
    field_simp;ring)
  (by simp only [ipSubR,ipSmR,hna',hnb',hnv];ring)
 rw[sub_sub,sub_eq_zero] at this
 exact this
lemma adLOO {α β c:ℝ} (hc:c<1) (hu4:α^2+β^2+2*α*β*c=1)
  (hp8:¬(0<α∧0<β)):α+β≤1:=by
 by_contra h
 push_neg at h
 rcases le_or_gt α 0 with h1 | h1
 ·nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 (show (0:ℝ)≤β by linarith)]
 ·have:β≤0:=by
   by_contra h2;exact hp8 ⟨h1,by linarith⟩
  nlinarith[mul_nonpos_of_nonneg_of_nonpos h1.le this]
lemma eqOAE {α β c:ℝ} (hc:c<1)
  (hu4:α^2+β^2+2*α*β*c=1) (hsum:α+β=1):
  (α=1∧β=0)∨(α=0∧β=1):=by
 have hab:α*β*(1-c)=0:=by nlinarith
 have hab':α*β=0:=by
  rcases mul_eq_zero.1 hab with h | h
  ·exact h
  ·exfalso;linarith
 rcases mul_eq_zero.1 hab' with h | h
 ·right;constructor<;>linarith
 ·left;constructor<;>linarith
lemma fiCEC (v:ι→ E3) (τ:Finset ι):fC v τ=Locking.coO v τ:=by
 ext z;constructor
 ·rintro ⟨c,hc,rfl⟩
  refine ⟨fun k=>if k∈τ then c k else 0,fun k=>?_,?_⟩
  ·by_cases hk:k∈τ
   ·simp only [hk,if_true];exact hc k hk
   ·simp [hk]
  ·exact sum_congr rfl fun k hk=>by simp [hk]
 ·rintro ⟨c,hc,rfl⟩;exact ⟨c,fun k _=>hc k,rfl⟩
lemma isCFC (v:ι→ E3) (τ:Finset ι):IsClosed (fC v τ):=by
 rw[fiCEC];exact Locking.isCCO2 v τ
lemma suES (v:ι→ E3) {B τ:Finset ι} (hB:B⊆τ) (c:ι→ℝ):
  ∑m∈τ,(if m∈B then c m else 0)•v m=∑m∈B,c m•v m:=by
 simp only[ite_smul,zero_smul]
 rw[Finset.sum_ite_mem,Finset.inter_eq_right.2 hB]
lemma suIS (v:ι→ E3) {τ:Finset ι} {k:ι} (hk:k∈τ):
  ∑m∈τ,(if m=k then (1:ℝ) else 0)•v m=v k:=by
 simp only[ite_smul,zero_smul,one_smul]
 rw[Finset.sum_ite_eq' τ k,if_pos hk]
variable {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
lemma SF.coEZ (hf2:SF S u T) {τ:Finset ι} (hτ:τ∈T)
  (c:ι→ℝ) (hc:∑k∈τ,c k•u k=0):∀k∈τ,c k=0:=by
 have hli:=hf2.indep τ hτ
 rw[Fintype.linearIndependent_iff] at hli
 intro k hk
 have:=hli (fun i:τ=> c i) (by rw [←hc];exact sum_coe_sort τ (fun i=> c i•u i))
 exact this ⟨k,hk⟩
lemma SF.raNMF (hf2:SF S u T) {k:ι}
  (hk:∃σ∈T,k∈σ) {τ B:Finset ι} (hτ:τ∈T) (hB:B⊆τ) (hkB:k∉B):
  u k∉fC u B:=by
 rintro ⟨c,hc,hck⟩
 obtain ⟨σ,hσ,hkσ⟩:=hk
 by_cases hkτ:k∈τ
 ·have:=hf2.coEZ hτ
   (fun m=>(if m∈B then c m else 0)-if m=k then 1 else 0) (by
    simp only[sub_smul,sum_sub_distrib]
    rw[suES u hB,suIS u hkτ,←hck,sub_self]) k hkτ
  simp[hkB] at this
 ·have h1:u k∈fC u τ:=
   ⟨fun m=>if m∈B then c m else 0,fun m _=>by
    by_cases hm:m∈B
    ·simp only [hm,if_true];exact hc m hm
    ·simp [hm],by rw [suES u hB];exact hck⟩
  have h2:u k∈fC u σ:=
   ⟨fun m=>if m=k then 1 else 0,fun m _=>by dsimp only;split_ifs<;>norm_num,
    (suIS u hkσ).symm⟩
  have h3:u k∈fC u (τ∩σ):=by
   rw[←hf2.inter τ hτ σ hσ];exact ⟨h1,h2⟩
  obtain ⟨d,_,hdk⟩:=h3
  have hsub:τ∩σ⊆σ:=Finset.inter_subset_right
  have:=hf2.coEZ hσ
   (fun m=>(if m∈τ∩σ then d m else 0)-if m=k then 1 else 0) (by
    simp only[sub_smul,sum_sub_distrib]
    rw[suES u hsub,suIS u hkσ,←hdk,sub_self]) k hkσ
  simp[hkτ] at this
lemma SF.exCOS (hf2:SF S u T) {τ:Finset ι}
  (hτ:τ∈T) {i j:ι} (hi:i∈τ) (hj:j∈τ) (hij:i≠j) {n:E3} (hn:n≠0)
  (hni:inner ℝ (u i) n=0) (hnj:inner ℝ (u j) n=0):
  ∃τ'∈T,i∈τ'∧j∈τ'∧∃b∈τ',inner ℝ (u b) n<0:=by
 set z:=u i+u j
 set y:ℕ→ E3:=fun m=> z-(1/((m:ℝ)+1))•n
 choose τf hτf hyf using fun m:ℕ=>hf2.complete (y m)
 obtain ⟨⟨τ',hτ'⟩,hinf⟩:=Finite.exists_infinite_fiber (fun m:ℕ=>(⟨τf m,hτf m⟩:T))
 have hf6:∀m∈(fun m:ℕ=>(⟨τf m,hτf m⟩:T)) ⁻¹' {⟨τ',hτ'⟩},τf m=τ':=by
  intro m hm
  simpa using hm
 have hl8:Tendsto y atTop (𝓝 z):=by
  have:Tendsto (fun m:ℕ=>(1/((m:ℝ)+1))) atTop (𝓝 0):=
   tendsto_one_div_add_atTop_nhds_zero_nat
  have:=(tendsto_const_nhds (x:=z)).sub (this.smul_const n)
  simpa[y] using this
 have hf13:∃ᶠ m in atTop,y m∈fC u τ':=by
  rw[Nat.frequently_atTop_iff_infinite]
  refine (Set.infinite_coe_iff.1 hinf).mono fun m hm=>?_
  have:=hyf m
  rwa [hf6 m hm] at this
 have hz:z∈fC u τ':=(isCFC u τ').mem_of_frequently_of_tendsto hf13 hl8
 have hzτ:z∈fC u τ:=
  ⟨fun m=>(if m=i then 1 else 0)+if m=j then 1 else 0,
   fun m _=>by dsimp only;split_ifs<;>norm_num,by
    simp only[add_smul,sum_add_distrib]
    rw[suIS u hi,suIS u hj]⟩
 have hzI:z∈fC u (τ∩τ'):=by rw [←hf2.inter τ hτ τ' hτ'];exact ⟨hzτ,hz⟩
 obtain ⟨d,_,hdz⟩:=hzI
 have hsub:τ∩τ'⊆τ:=Finset.inter_subset_left
 have hr5:∀k∈τ,(if k∈τ∩τ' then d k else 0) -
   ((if k=i then (1:ℝ) else 0)+if k=j then 1 else 0)=0:=by
  refine hf2.coEZ hτ _ ?_
  simp only[sub_smul,add_smul,sum_sub_distrib,sum_add_distrib]
  rw[suES u hsub,suIS u hi,suIS u hj,←hdz,sub_self]
 have hiτ':i∈τ':=by
  by_contra h
  have:=hr5 i hi
  simp[h,hij] at this
 have hjτ':j∈τ':=by
  by_contra h
  have:=hr5 j hj
  simp[h,hij.symm] at this
 refine ⟨τ',hτ',hiτ',hjτ',?_⟩
 obtain ⟨m,hm⟩:=(Set.infinite_coe_iff.1 hinf).nonempty
 have hym:=hyf m
 rw[hf6 m hm] at hym
 obtain ⟨β,hβ,hβy⟩:=hym
 by_contra hcon
 push_neg at hcon
 have h1:inner ℝ (y m) n=-(1/((m:ℝ)+1))*‖n‖^2:=by
  simp only[y,z,ipSubL,ipAddL,inner_smul_left,hni,hnj,
   ipSelf,RCLike.conj_to_real]
  ring
 have h2:0≤ inner ℝ (y m) n:=by
  rw[hβy,sum_inner]
  exact sum_nonneg fun v hv=>by
   rw[inner_smul_left,RCLike.conj_to_real];exact mul_nonneg (hβ v hv) (hcon v hv)
 have h3:0<‖n‖:=normPos.2 hn
 have h4:(0:ℝ)<1/((m:ℝ)+1)*‖n‖^2:=by positivity
 linarith
end
end FanGeometry
section FanApprox
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
variable {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
lemma edDL {ui uj ua ub n p₀ p₁ x y:E3} {hi hj ha hb t:ℝ}
  (hui:‖ui‖=1) (huj:‖uj‖=1) (hc:inner ℝ ui uj^2<1) (hn:n≠0)
  (hni:inner ℝ ui n=0) (hnj:inner ℝ uj n=0)
  (hna:0< inner ℝ ua n) (hnb:inner ℝ ub n<0)
  (hi0:inner ℝ ui p₀=hi) (hi1:inner ℝ ui p₁=hi)
  (hj0:inner ℝ uj p₀=hj) (hj1:inner ℝ uj p₁=hj)
  (ha0:inner ℝ ua p₀=ha) (ha1:inner ℝ ua p₁≤ ha)
  (hb1:inner ℝ ub p₁=hb)
  (hxi:inner ℝ ui x=hi+t) (hxj:inner ℝ uj x=hj+t)
  (hxa:inner ℝ ua x≤ ha+t) (hxb:inner ℝ ub x≤ hb+t)
  (hyi:inner ℝ ui y=hi+t) (hyj:inner ℝ uj y=hj+t)
  (hya:inner ℝ ua y≤ ha+t) (hyb:inner ℝ ub y≤ hb+t):
  dist x y≤‖p₀-p₁‖+t*(((1-inner ℝ ua ((1+inner ℝ ui uj)⁻¹•(ui+uj))) /
   inner ℝ ua n-(1-inner ℝ ub ((1+inner ℝ ui uj)⁻¹•(ui+uj)))/inner ℝ ub n)*‖n‖):=by
 set c:=inner ℝ ui uj with hcdef
 have hc1:1+c≠0:=by nlinarith
 set e:E3:=(1+c)⁻¹•(ui+uj) with he
 have hui':inner ℝ ui ui=(1:ℝ):=by rw [ipSelf,hui];norm_num
 have huj':inner ℝ uj uj=(1:ℝ):=by rw [ipSelf,huj];norm_num
 have hei:inner ℝ ui e=1:=by
  rw[he,ipSmR,ipAddR,hui',←hcdef];exact inv_mul_cancel₀ hc1
 have hej:inner ℝ uj e=1:=by
  rw[he,ipSmR,ipAddR,huj',ipComm ui uj,←hcdef,add_comm c 1]
  exact inv_mul_cancel₀ hc1
 set A:=inner ℝ ua n
 set B:=inner ℝ ub n
 set Ka:=1-inner ℝ ua e
 set Kb:=1-inner ℝ ub e
 have hp6:∀d:E3,inner ℝ ui d=0→ inner ℝ uj d=0 →
   d=(inner ℝ d n/‖n‖^2)•n:=fun d h1 h2=>eqSN hui huj hc hn hni hnj h1 h2
 have key:∀w:E3,inner ℝ ui w=hi+t→ inner ℝ uj w=hj+t →
   inner ℝ ua w≤ ha+t→ inner ℝ ub w≤ hb+t →
   w-t•e-p₀=(inner ℝ (w-t•e-p₀) n/‖n‖^2)•n ∧
   inner ℝ (w-t•e-p₀) n/‖n‖^2≤ t*Ka/A ∧
   inner ℝ (p₁-p₀) n/‖n‖^2+t*Kb/B≤ inner ℝ (w-t•e-p₀) n/‖n‖^2:=by
  intro w hwi hwj hwa hwb
  have hd:=hp6 (w-t•e-p₀)
   (by rw [ipSubR,ipSubR,ipSmR,hei,hwi,hi0];ring)
   (by rw [ipSubR,ipSubR,ipSmR,hej,hwj,hj0];ring)
  have hd1:=hp6 (p₁-p₀) (by rw [ipSubR,hi0,hi1,sub_self])
   (by rw [ipSubR,hj0,hj1,sub_self])
  refine ⟨hd,?_,?_⟩
  ·have h1:inner ℝ ua (w-t•e-p₀)≤ t*Ka:=by
    rw[ipSubR,ipSubR,ipSmR,ha0];simp only [Ka];linarith
   rw[hd,ipSmR] at h1
   rw[leDiv hna];linarith
  ·have h2:inner ℝ ub (w-t•e-p₀)-inner ℝ ub (p₁-p₀)≤ t*Kb:=by
    rw[ipSubR,ipSubR,ipSmR,ipSubR]
    simp only[Kb];linarith
   rw[hd,hd1,ipSmR,ipSmR] at h2
   have:t*Kb/B≤ inner ℝ (w-t•e-p₀) n/‖n‖^2-inner ℝ (p₁-p₀) n/‖n‖^2:=by
    rw[div_le_iff_of_neg hnb];linarith
   linarith
 obtain ⟨hx1,hx2,hx3⟩:=key x hxi hxj hxa hxb
 obtain ⟨hy1,hy2,hy3⟩:=key y hyi hyj hya hyb
 set σx:=inner ℝ (x-t•e-p₀) n/‖n‖^2
 set σy:=inner ℝ (y-t•e-p₀) n/‖n‖^2
 set ρ:=inner ℝ (p₁-p₀) n/‖n‖^2
 have hd1:p₁-p₀=ρ•n:=eqSN hui huj hc hn hni hnj
  (by rw [ipSubR,hi0,hi1,sub_self]) (by rw [ipSubR,hj0,hj1,sub_self])
 have hρ:ρ≤0:=by
  have:inner ℝ ua (p₁-p₀)≤0:=by rw [ipSubR];linarith
  rw[hd1,ipSmR] at this
  by_contra h;push_neg at h;nlinarith
 have hxy:x-y=(σx-σy)•n:=by
  rw[sub_smul,←hx1,←hy1];abel
 have hp:‖p₀-p₁‖=-ρ*‖n‖:=by
  rw[←neg_sub,norm_neg,hd1,norm_smul,Real.norm_eq_abs,abs_of_nonpos hρ]
 rw[distN,hxy,norm_smul,Real.norm_eq_abs,hp]
 have hab:|σx-σy| ≤ t*Ka/A-ρ-t*Kb/B:=by
  rw[abs_le];constructor<;>linarith
 have hn0:0≤‖n‖:=normNN _
 have:t*((Ka/A-Kb/B)*‖n‖)=(t*Ka/A-t*Kb/B)*‖n‖:=by ring
 rw[this]
 have:=mulLeR hab hn0
 linarith
lemma inSD {ui uj:E3} (hui:‖ui‖=1) (huj:‖uj‖=1)
  (hc:inner ℝ ui uj^2<1):
  inner ℝ ui ((1+inner ℝ ui uj)⁻¹•(ui+uj))=1 ∧
   inner ℝ uj ((1+inner ℝ ui uj)⁻¹•(ui+uj))=1:=by
 have hc1:1+inner ℝ ui uj≠0:=by nlinarith
 have hui':inner ℝ ui ui=(1:ℝ):=by rw [ipSelf,hui];norm_num
 have huj':inner ℝ uj uj=(1:ℝ):=by rw [ipSelf,huj];norm_num
 constructor
 ·rw [ipSmR,ipAddR,hui'];exact inv_mul_cancel₀ hc1
 ·rw [ipSmR,ipAddR,huj',ipComm ui uj,add_comm _ (1:ℝ)]
  exact inv_mul_cancel₀ hc1
lemma edPE {S:Finset ι} {u:ι→ E3} {h:ι→ℝ} {i j:ι}
  (hu:∀k∈S,‖u k‖=1) (hiS:i∈S) (hjS:j∈S) (hc:inner ℝ (u i) (u j)^2<1)
  (hc16:∀k∈S,k≠i→ k≠j→∀α β:ℝ,u k=α•u i+β•u j→¬(0≤α∧0≤β))
  {p₀ p₁:E3} (hne:p₀≠p₁) (hp₀:∀k∈S,inner ℝ (u k) p₀≤ h k)
  (hp₁:∀k∈S,inner ℝ (u k) p₁≤ h k)
  (hi0:inner ℝ (u i) p₀=h i) (hi1:inner ℝ (u i) p₁=h i)
  (hj0:inner ℝ (u j) p₀=h j) (hj1:inner ℝ (u j) p₁=h j)
  {lam:ℝ} (hl0:0< lam) (hl1:lam<1):
  ∀ᶠ t in 𝓝[>] (0:ℝ),p₀+lam•(p₁-p₀)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)) ∈
   pF S u (fun k=> h k+t) i∩pF S u (fun k=> h k+t) j:=by
 set c:=inner ℝ (u i) (u j) with hcdef
 set e:E3:=(1+c)⁻¹•(u i+u j) with he
 set w:=p₀+lam•(p₁-p₀) with hw
 obtain ⟨hei,hej⟩:=inSD (hu i hiS) (hu j hjS) hc
 have hwk:∀k,inner ℝ (u k) w=(1-lam)*inner ℝ (u k) p₀+lam*inner ℝ (u k) p₁:=by
  intro k;rw [hw,ipAddR,ipSmR,ipSubR];ring
 have hc1:c<1:=by nlinarith
 have hke:∀k∈S,inner ℝ (u k) p₀=h k→ inner ℝ (u k) p₁=h k→ inner ℝ (u k) e≤1:=by
  intro k hk hk0 hk1
  by_cases hki:k=i
  ·subst hki;exact hei.le
  by_cases hkj:k=j
  ·subst hkj;exact hej.le
  obtain ⟨n,hn0,hni,hnj⟩:=exOP (u i) (u j)
  rw[ipComm] at hni hnj
  have hd:=eqSN (hu i hiS) (hu j hjS) hc hn0 hni hnj (d:=p₁-p₀)
   (by rw [ipSubR,hi0,hi1,sub_self]) (by rw [ipSubR,hj0,hj1,sub_self])
  set ρ:=inner ℝ (p₁-p₀) n/‖n‖^2
  have hρ:ρ≠0:=by
   intro h0;rw [h0,zero_smul,sub_eq_zero] at hd;exact hne hd.symm
  have hkn:inner ℝ (u k) n=0:=by
   have:inner ℝ (u k) (p₁-p₀)=0:=by rw [ipSubR,hk0,hk1,sub_self]
   rw[hd,ipSmR] at this
   rcases mul_eq_zero.1 this with h0 | h0
   ·exact absurd h0 hρ
   ·exact h0
  obtain ⟨α,β,hab⟩:=eqCOI (hu i hiS) (hu j hjS) hc hn0 hni hnj hkn
  have hp8:=hc16 k hk hki hkj α β hab
  have hii:inner ℝ (u i) (u i)=(1:ℝ):=by
   rw[ipSelf,hu i hiS];norm_num
  have hjj:inner ℝ (u j) (u j)=(1:ℝ):=by
   rw[ipSelf,hu j hjS];norm_num
  have hu4:α^2+β^2+2*α*β*c=1:=by
   have h1:inner ℝ (u k) (u k)=(1:ℝ):=by
    rw[ipSelf,hu k hk];norm_num
   rw[hab] at h1
   simp only[ipAddL,ipAddR,inner_smul_left,ipSmR,
    RCLike.conj_to_real,hii,hjj,ipComm (u i) (u j),←hcdef] at h1
   linarith
  have hv2:inner ℝ (u k) e=α+β:=by
   have h1:inner ℝ (u k) e=α*inner ℝ (u i) e+β*inner ℝ (u j) e:=by
    rw[hab,ipAddL,inner_smul_left,inner_smul_left];simp
   rw[h1,hei,hej];ring
  rw[hv2]
  exact adLOO hc1 hu4 fun h'=>hp8 ⟨h'.1.le,h'.2.le⟩
 have hK:∀ᶠ t in 𝓝[>] (0:ℝ),∀k∈S,inner ℝ (u k) (w+t•e)≤ h k+t:=by
  rw[Filter.eventually_all_finset]
  intro k hk
  by_cases hlt:inner ℝ (u k) w< h k
  ·have hc20:Tendsto (fun t:ℝ=>inner ℝ (u k) (w+t•e)-t) (𝓝[>] 0)
     (𝓝 (inner ℝ (u k) w)):=by
    have:=((by fun_prop:Continuous fun t:ℝ=>inner ℝ (u k) (w+t•e)-t).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
   filter_upwards [hc20.eventually (gt_mem_nhds hlt)] with t ht
   linarith
  ·have h0:=hp₀ k hk
   have h1:=hp₁ k hk
   have hw4:inner ℝ (u k) w≤ h k:=by rw [hwk];nlinarith
   have heq:inner ℝ (u k) w=h k:=le_antisymm hw4 (not_lt.1 hlt)
   rw[hwk] at heq
   have hk0:inner ℝ (u k) p₀=h k:=by nlinarith
   have hk1:inner ℝ (u k) p₁=h k:=by nlinarith
   have:=hke k hk hk0 hk1
   filter_upwards [self_mem_nhdsWithin] with t (ht:0< t)
   rw[ipAddR,ipSmR,hwk,hk0,hk1]
   nlinarith
 filter_upwards [hK] with t ht
 refine ⟨⟨ht,?_⟩,⟨ht,?_⟩⟩
 ·rw [ipAddR,ipSmR,hwk,hi0,hi1,hei];ring
 ·rw [ipAddR,ipSmR,hwk,hj0,hj1,hej];ring
lemma suSS (v:ι→ E3) {τ:Finset ι} {k:ι} (hk:k∈τ) (a:ℝ):
  ∑m∈τ,(if m=k then a else 0)•v m=a•v k:=by
 simp only[ite_smul,zero_smul]
 rw[Finset.sum_ite_eq' τ k,if_pos hk]
lemma coUP {a b:E3} (ha:‖a‖=1) (hb:‖b‖=1) (hab:inner ℝ a b^2<1)
  {α β α' β':ℝ} (h:α•a+β•b=α'•a+β'•b):α=α'∧β=β':=by
 have haa:inner ℝ a a=(1:ℝ):=by rw [ipSelf,ha];norm_num
 have hbb:inner ℝ b b=(1:ℝ):=by rw [ipSelf,hb];norm_num
 have e1:=congrArg (fun v=>inner ℝ a v) h
 have e2:=congrArg (fun v=>inner ℝ b v) h
 simp only[ipAddR,ipSmR,haa,hbb,ipComm a b] at e1 e2
 set c:=inner ℝ a b
 have h1:(α-α')*(1-c^2)=0:=by linear_combination e1-c*e2
 have h2:α=α':=by
  rcases mul_eq_zero.1 h1 with h | h
  ·linarith
  ·exfalso;nlinarith
 refine ⟨h2,?_⟩
 subst h2
 have:(β-β')*(1-c^2)=0:=by linear_combination e2-c*e1
 rcases mul_eq_zero.1 this with h | h
 ·linarith
 ·exfalso;nlinarith
lemma SF.inSLO2 (hf2:SF S u T) (hu:∀i∈S,‖u i‖=1)
  {τ:Finset ι} (hτ:τ∈T) {a b:ι} (ha:a∈τ) (hb:b∈τ) (hab:a≠b):
  inner ℝ (u a) (u b)^2<1:=by
 have hua:=hu a (hf2.subset τ hτ ha)
 have hub:=hu b (hf2.subset τ hτ hb)
 set c:=inner ℝ (u a) (u b) with hc
 by_contra hcon
 push_neg at hcon
 have hcs:|c| ≤1:=by
  have:=abs_real_inner_le_norm (u a) (u b)
  rw[hua,hub,one_mul] at this;exact this
 have hc2:c^2=1:=by nlinarith [abs_nonneg c,sq_abs c]
 have hsq:‖u a-c•u b‖^2=0:=by
  rw[←ipSelf]
  simp only[ipSubL,ipSubR,inner_smul_left,ipSmR,
   RCLike.conj_to_real,ipSelf,hua,hub,ipComm (u a) (u b),←hc]
  nlinarith
 have hz4:u a-c•u b=0:=by
  rw[←norm_eq_zero];exact (pow_eq_zero_iff two_ne_zero).1 hsq
 have:=hf2.coEZ hτ (fun m=>(if m=a then 1 else 0)-if m=b then c else 0) (by
  simp only[sub_smul,sum_sub_distrib]
  rw[suSS u ha,suSS u hb,one_smul];exact hz4) a ha
 simp[hab] at this
lemma SF.inT (hf2:SF S u T) {p q r:ι}
  (hpq:p≠q) (hpr:p≠r) (hqr:q≠r) (hτ:({p,q,r}:Finset ι)∈T):
  LinearIndependent ℝ ![u p,u q,u r]:=by
 rw[Fintype.linearIndependent_iff]
 intro w hw
 simp only[Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at hw
 have hp:p∈({p,q,r}:Finset ι):=by simp
 have hq:q∈({p,q,r}:Finset ι):=by simp
 have hr:r∈({p,q,r}:Finset ι):=by simp
 have key:=hf2.coEZ hτ
  (fun m=>((if m=p then w 0 else 0)+(if m=q then w 1 else 0)) +
   if m=r then w 2 else 0) (by
   simp only[add_smul,sum_add_distrib]
   rw[suSS u hp,suSS u hq,suSS u hr];exact hw)
 have h0:=key p hp
 have h1:=key q hq
 have h2:=key r hr
 simp[hpq,hpr,hqr,hpq.symm,hpr.symm,hqr.symm] at h0 h1 h2
 intro m;fin_cases m<;>simp [h0,h1,h2]
lemma siLT {ui uj ua:E3} {α:ℝ} (hui:‖ui‖=1) (huj:‖uj‖=1)
  (hua:‖ua‖=1) (hc:inner ℝ ui uj^2<1) (hz:ui+uj=α•ua):α<2:=by
 have h1:inner ℝ (ui+uj) (ui+uj)=2+2*inner ℝ ui uj:=by
  simp only[ipAddL,ipAddR,ipSelf,hui,huj,
   ipComm ui uj]
  ring
 have h2:inner ℝ (α•ua) (α•ua)=α^2:=by
  simp only[inner_smul_left,ipSmR,ipSelf,hua,
   RCLike.conj_to_real]
  ring
 rw[hz,h2] at h1
 have:inner ℝ ui uj<1:=by nlinarith
 nlinarith
lemma paSLT {ui uj ua ub n:E3} {αa αb:ℝ} (hui:‖ui‖=1) (huj:‖uj‖=1)
  (hua:‖ua‖=1) (hub:‖ub‖=1) (hcij:inner ℝ ui uj^2<1)
  (hc3:inner ℝ ua ub^2<1) (hn:n≠0) (hni:inner ℝ ui n=0)
  (hnj:inner ℝ uj n=0) (hna:inner ℝ ua n=0) (hnb:inner ℝ ub n=0)
  (hz:ui+uj=αa•ua+αb•ub)
  (hi:∀l m:ℝ,ui=l•ua+m•ub→¬(0< l∧0< m))
  (hj:∀l m:ℝ,uj=l•ua+m•ub→¬(0< l∧0< m))
  (hne:¬((ui=ua∧uj=ub)∨(ui=ub∧uj=ua))):αa+αb<2:=by
 obtain ⟨li,mi,hi'⟩:=eqCOI hua hub hc3 hn hna hnb hni
 obtain ⟨lj,mj,hj'⟩:=eqCOI hua hub hc3 hn hna hnb hnj
 set c:=inner ℝ ua ub with hc
 have hc1:c<1:=by nlinarith
 have haa:inner ℝ ua ua=(1:ℝ):=by rw [ipSelf,hua];norm_num
 have hbb:inner ℝ ub ub=(1:ℝ):=by rw [ipSelf,hub];norm_num
 have hu4:∀v:E3,‖v‖=1→∀l m:ℝ,v=l•ua+m•ub →
   l^2+m^2+2*l*m*c=1:=by
  intro v hv l m hvlm
  have h1:inner ℝ v v=(1:ℝ):=by rw [ipSelf,hv];norm_num
  rw[hvlm] at h1
  simp only[ipAddL,ipAddR,inner_smul_left,ipSmR,
   RCLike.conj_to_real,haa,hbb,ipComm ua ub,←hc] at h1
  linarith
 have hui1:=hu4 ui hui li mi hi'
 have huj1:=hu4 uj huj lj mj hj'
 have hc12:αa=li+lj∧αb=mi+mj:=by
  refine coUP hua hub hc3 ?_
  rw[←hz,hi',hj'];module
 have si:=adLOO hc1 hui1 (hi li mi hi')
 have sj:=adLOO hc1 huj1 (hj lj mj hj')
 rw[hc12.1,hc12.2]
 by_contra hcon
 have ei:li+mi=1:=by linarith
 have ej:lj+mj=1:=by linarith
 have hn5:ui≠uj:=by
  intro h;rw [h,ipSelf,huj] at hcij;norm_num at hcij
 rcases eqOAE hc1 hui1 ei with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
 rcases eqOAE hc1 huj1 ej with ⟨h3,h4⟩ | ⟨h3,h4⟩
 ·exact hn5 (by rw [hi',hj',h1,h2,h3,h4])
 ·exact hne (Or.inl ⟨by rw [hi',h1,h2];simp,by rw [hj',h3,h4];simp⟩)
 ·exact hne (Or.inr ⟨by rw [hi',h1,h2];simp,by rw [hj',h3,h4];simp⟩)
 ·exact hn5 (by rw [hi',hj',h1,h2,h3,h4])
lemma SF.twTLT (hf2:SF S u T) (hu:∀i∈S,‖u i‖=1)
  (hi8:∀i∈S,∀j∈S,u i=u j→ i=j) (hu5:∀i∈S,∃τ∈T,i∈τ)
  {τ:Finset ι} (hτ:τ∈T) {i j a b:ι} (hiS:i∈S) (hjS:j∈S) (hij:i≠j)
  (hc:inner ℝ (u i) (u j)^2<1) (hne:¬FaE T i j) (ha:a∈τ) (hb:b∈τ)
  (hab:a≠b) {n:E3} (hn0:n≠0) (hni:inner ℝ (u i) n=0)
  (hnj:inner ℝ (u j) n=0) {αa αb:ℝ} (hαa:0≤αa) (hαb:0≤αb)
  (hpa:0<αa→ inner ℝ (u a) n=0) (hpb:0<αb→ inner ℝ (u b) n=0)
  (hz:u i+u j=αa•u a+αb•u b):αa+αb<2:=by
 have haS:=hf2.subset τ hτ ha
 have hbS:=hf2.subset τ hτ hb
 rcases eq_or_lt_of_le hαa with h0 | hpa'
 ·rw [←h0,zero_smul,zero_add] at hz
  have:=siLT (hu i hiS) (hu j hjS) (hu b hbS) hc hz
  linarith
 rcases eq_or_lt_of_le hαb with h0 | hpb'
 ·rw [←h0,zero_smul,add_zero] at hz
  have:=siLT (hu i hiS) (hu j hjS) (hu a haS) hc hz
  linarith
 have hc3:=hf2.inSLO2 hu hτ ha hb hab
 have hc16:∀k∈S,∀l m:ℝ,u k=l•u a+m•u b→¬(0< l∧0< m):=by
  intro k hk l m hlm ⟨hl,hm⟩
  by_cases hka:k=a
  ·subst hka
   have:=(coUP (hu k hk) (hu b hbS) hc3
    (show (1:ℝ)•u k+(0:ℝ)•u b=l•u k+m•u b by rw [←hlm];simp)).2
   linarith
  by_cases hkb:k=b
  ·subst hkb
   have:=(coUP (hu a haS) (hu k hk) hc3
    (show (0:ℝ)•u a+(1:ℝ)•u k=l•u a+m•u k by rw [←hlm];simp)).1
   linarith
  apply hf2.raNMF (hu5 k hk) hτ (B:={a,b})
   (by
     intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
     rcases hx with rfl | rfl<;>assumption)
   (by simp [hka,hkb])
  refine ⟨fun x=>if x=a then l else m,fun x hx=>by
   dsimp only;split_ifs<;>linarith,?_⟩
  rw[sum_pair hab];simpa [hab.symm] using hlm
 refine paSLT (hu i hiS) (hu j hjS) (hu a haS) (hu b hbS) hc hc3 hn0 hni hnj
  (hpa hpa') (hpb hpb') hz (hc16 i hiS) (hc16 j hjS) ?_
 rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
 ·have e1:=hi8 i hiS a haS h1
  have e2:=hi8 j hjS b hbS h2
  subst e1;subst e2
  exact hne ⟨hij,τ,hτ,ha,hb⟩
 ·have e1:=hi8 i hiS b hbS h1
  have e2:=hi8 j hjS a haS h2
  subst e1;subst e2
  exact hne ⟨hij,τ,hτ,hb,ha⟩
lemma SF.noDL (hf2:SF S u T)
  (hu:∀i∈S,‖u i‖=1) (hi8:∀i∈S,∀j∈S,u i=u j→ i=j)
  (hu5:∀i∈S,∃τ∈T,i∈τ) {g:Finset ι→ E3} {h:ι→ℝ}
  (ht7:∀τ∈T,∀k∈τ,inner ℝ (u k) (g τ)=h k)
  (hle:∀τ∈T,∀k∈S,inner ℝ (u k) (g τ)≤ h k)
  {i j:ι} (hiS:i∈S) (hjS:j∈S) (hij:i≠j) (hc:inner ℝ (u i) (u j)^2<1)
  (hne:¬FaE T i j):
  ∃C:ℝ,∀t:ℝ,0< t→∀x∈pF S u (fun k=> h k+t) i ∩
   pF S u (fun k=> h k+t) j,∀y∈pF S u (fun k=> h k+t) i ∩
   pF S u (fun k=> h k+t) j,dist x y≤ C*t:=by
 obtain ⟨τ,hτ,α,hα,hz⟩:=hf2.complete (u i+u j)
 obtain ⟨n,hn0,hni,hnj⟩:=exOP (u i) (u j)
 rw[ipComm] at hni hnj
 set sα:=∑a∈τ,α a with hsα
 have hτS:=hf2.subset τ hτ
 have hs16:∀t:ℝ,∀x∈pF S u (fun k=> h k+t) i ∩
   pF S u (fun k=> h k+t) j,
   ∑a∈τ,α a*(h a+t-inner ℝ (u a) x)≤ t*(sα-2):=by
  intro t x ⟨⟨_,hxi⟩,⟨_,hxj⟩⟩
  have e1:∑a∈τ,α a*inner ℝ (u a) x=inner ℝ (u i) x+inner ℝ (u j) x:=by
   rw[←ipAddL,hz,sum_inner]
   exact sum_congr rfl fun a _=>by rw [inner_smul_left,RCLike.conj_to_real]
  have e2:∑a∈τ,α a*h a=inner ℝ (u i) (g τ)+inner ℝ (u j) (g τ):=by
   rw[←ipAddL,hz,sum_inner]
   exact sum_congr rfl fun a ha=>by
    rw[inner_smul_left,RCLike.conj_to_real,ht7 τ hτ a ha]
  have e3:∑a∈τ,α a*(h a+t-inner ℝ (u a) x) =
    ∑a∈τ,α a*h a+t*sα-∑a∈τ,α a*inner ℝ (u a) x:=by
   rw[hsα,mul_sum,←sum_add_distrib,←sum_sub_distrib]
   exact sum_congr rfl fun a _=>by ring
  rw[e3,e1,e2]
  have:=hle τ hτ i hiS
  have:=hle τ hτ j hjS
  simp only at hxi hxj
  linarith
 have hsn:∀t:ℝ,∀x∈pF S u (fun k=> h k+t) i ∩
   pF S u (fun k=> h k+t) j,∀a∈τ,0≤α a*(h a+t-inner ℝ (u a) x):=by
  intro t x ⟨⟨hxK,_⟩,_⟩ a ha
  have:=hxK a (hτS ha)
  exact mul_nonneg (hα a ha) (by simp only at this;linarith)
 have hsα0:0≤ sα:=sum_nonneg fun a ha=>hα a ha
 by_cases hA:∃a∈τ,0<α a∧inner ℝ (u a) n≠0
 ·obtain ⟨a,ha,hαa,hna⟩:=hA
  refine ⟨sα/α a/|inner ℝ (u a) n| *‖n‖,fun t ht x hx y hy=>?_⟩
  have hb9:∀w∈pF S u (fun k=> h k+t) i ∩
    pF S u (fun k=> h k+t) j,
    0≤ h a+t-inner ℝ (u a) w∧h a+t-inner ℝ (u a) w≤ t*sα/α a:=by
   intro w hw
   have h1:=hs16 t w hw
   have h2:=single_le_sum (hsn t w hw) ha
   have h3:=hsn t w hw a ha
   refine ⟨(mul_nonneg_iff_of_pos_left hαa).1 h3,?_⟩
   rw[leDiv hαa];nlinarith
  obtain ⟨hx1,hx2⟩:=hb9 x hx
  obtain ⟨hy1,hy2⟩:=hb9 y hy
  obtain ⟨⟨_,hxi⟩,⟨_,hxj⟩⟩:=hx
  obtain ⟨⟨_,hyi⟩,⟨_,hyj⟩⟩:=hy
  simp only at hxi hxj hyi hyj
  have hd:=eqSN (hu i hiS) (hu j hjS) hc hn0 hni hnj (d:=x-y)
   (by rw [ipSubR,hxi,hyi,sub_self]) (by rw [ipSubR,hxj,hyj,sub_self])
  set σ:=inner ℝ (x-y) n/‖n‖^2
  have hσ:|σ| *|inner ℝ (u a) n| ≤ t*sα/α a:=by
   have:inner ℝ (u a) (x-y)=σ*inner ℝ (u a) n:=by
    conv_lhs=>rw [hd]
    rw[ipSmR]
   rw[←abs_mul,←this,ipSubR,abs_le]
   constructor<;>linarith
  have hp8:0< |inner ℝ (u a) n|:=abs_pos.2 hna
  rw[distN,hd,norm_smul,Real.norm_eq_abs]
  have:|σ| ≤ t*sα/α a/|inner ℝ (u a) n|:=by rw [leDiv hp8];exact hσ
  calc
   |σ| *‖n‖≤ t*sα/α a/|inner ℝ (u a) n| *‖n‖:=
     mulLeR this (normNN _)
   _=sα/α a/|inner ℝ (u a) n| *‖n‖*t:=by ring
 ·push_neg at hA
  have hlt:sα<2:=by
   obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩:=Finset.card_eq_three.1 (hf2.card _ hτ)
   have hp:p∈({p,q,r}:Finset ι):=by simp
   have hq:q∈({p,q,r}:Finset ι):=by simp
   have hr:r∈({p,q,r}:Finset ι):=by simp
   have hsum:∀F:ι→ E3,∑m∈({p,q,r}:Finset ι),F m=F p+F q+F r:=by
    intro F
    rw[sum_insert (by simp [hpq,hpr]),sum_insert (by simp [hqr]),
     sum_singleton,add_assoc]
   have hsR:sα=α p+α q+α r:=by
    rw[hsα,sum_insert (by simp [hpq,hpr]),sum_insert (by simp [hqr]),
     sum_singleton,add_assoc]
   rw[hsum] at hz
   rw[hsR]
   have two:=fun {a b:ι} (ha:a∈({p,q,r}:Finset ι)) (hb:b∈({p,q,r}:Finset ι))
     (hab:a≠b) (hz':u i+u j=α a•u a+α b•u b) =>
    hf2.twTLT hu hi8 hu5 hτ hiS hjS hij hc hne ha hb hab hn0 hni hnj
     (hα a ha) (hα b hb) (hA a ha) (hA b hb) hz'
   by_cases hr0:α r=0
   ·rw [hr0,zero_smul,add_zero] at hz
    have:=two hp hq hpq hz;linarith
   by_cases hq0:α q=0
   ·rw [hq0,zero_smul,add_zero] at hz
    have:=two hp hr hpr hz;linarith
   by_cases hp0:α p=0
   ·rw [hp0,zero_smul,zero_add] at hz
    have:=two hq hr hqr hz;linarith
   exfalso
   have hpn:=hA p hp (lt_of_le_of_ne (hα p hp) (Ne.symm hp0))
   have hqn:=hA q hq (lt_of_le_of_ne (hα q hq) (Ne.symm hq0))
   have hrn:=hA r hr (lt_of_le_of_ne (hα r hr) (Ne.symm hr0))
   exact hn0 (eqZOI2 (hf2.inT hpq hpr hqr hτ) hpn hqn hrn)
  refine ⟨0,fun t ht x hx y _=>?_⟩
  exfalso
  have h1:=hs16 t x hx
  have h2:=sum_nonneg (hsn t x hx)
  nlinarith
lemma SF.poKB (hf2:SF S u T) (h:ι→ℝ):
  Bornology.IsBounded (poK S u h):=by
 choose τf hτf cf hcf hzf using fun y:E3=>hf2.complete y
 set B:E3→ℝ:=fun y=>∑a∈τf y,cf y a*h a
 have hB:∀y,∀x∈poK S u h,inner ℝ y x≤ B y:=by
  intro y x hx
  conv_lhs=>rw [hzf y]
  rw[sum_inner]
  refine sum_le_sum fun a ha=>?_
  rw[inner_smul_left,RCLike.conj_to_real]
  exact mulLeL (hx a (hf2.subset _ (hτf y) ha)) (hcf y a ha)
 set R:ℝ:=∑m:Fin 3,(|B (EuclideanSpace.single m 1)|+|B (-EuclideanSpace.single m 1)|)
 have hc24:∀x∈poK S u h,∀m:Fin 3,|x m| ≤ R:=by
  intro x hx m
  have h1:=hB (EuclideanSpace.single m 1) x hx
  have h2:=hB (-EuclideanSpace.single m 1) x hx
  rw[EuclideanSpace.inner_single_left] at h1
  rw[inner_neg_left,EuclideanSpace.inner_single_left] at h2
  simp only[map_one,one_mul] at h1 h2
  have hle:|B (EuclideanSpace.single m 1)|+|B (-EuclideanSpace.single m 1)| ≤ R:=
   single_le_sum (f:=fun m:Fin 3 =>
    |B (EuclideanSpace.single m 1)|+|B (-EuclideanSpace.single m 1)|)
    (fun _ _=>by positivity) (Finset.mem_univ m)
  rw[abs_le]
  constructor
  ·linarith [le_abs_self (B (-EuclideanSpace.single m 1)),abs_nonneg (B (EuclideanSpace.single m 1))]
  ·linarith [le_abs_self (B (EuclideanSpace.single m 1)),abs_nonneg (B (-EuclideanSpace.single m 1))]
 rw[Metric.isBounded_iff_subset_closedBall 0]
 refine ⟨3*R,fun x hx=>?_⟩
 rw[Metric.mem_closedBall,dist_zero_right]
 have hR:0≤ R:=le_trans (abs_nonneg _) (hc24 x hx 0)
 calc
  ‖x‖=√(∑m:Fin 3,‖x m‖^2):=EuclideanSpace.norm_eq x
  _≤√((3*R)^2):=by
    apply Real.sqrt_le_sqrt
    simp only[Fin.sum_univ_three,Real.norm_eq_abs]
    have h0:=hc24 x hx 0
    have h1:=hc24 x hx 1
    have h2:=hc24 x hx 2
    nlinarith[abs_nonneg (x 0),abs_nonneg (x 1),abs_nonneg (x 2),sq_abs (x 0),
     sq_abs (x 1),sq_abs (x 2)]
  _=3*R:=Real.sqrt_sq (by positivity)
lemma inLOO {a b:E3} (ha:‖a‖=1) (hb:‖b‖=1) (hab:a≠b):
  inner ℝ a b<1:=by
 have h1:=real_inner_le_norm a b
 rw[ha,hb,mul_one] at h1
 rcases lt_or_eq_of_le h1 with h | h
 ·exact h
 ·exfalso;apply hab
  have:‖a-b‖^2=0:=by
   rw[←ipSelf,ipSubL,ipSubR,ipSubR,
    ipSelf,ipSelf,ipComm a b,h,ha,hb]
   ring
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))
lemma faPS (hu:∀i∈S,‖u i‖=1)
  (hi8:∀i∈S,∀j∈S,u i=u j→ i=j) (hu5:∀i∈S,∃τ∈T,i∈τ)
  {g:Finset ι→ E3} {h:ι→ℝ}
  (ht7:∀τ∈T,∀k∈τ,inner ℝ (u k) (g τ)=h k)
  (hle:∀τ∈T,∀k∈S,inner ℝ (u k) (g τ)≤ h k) {t:ℝ} (ht:0< t):
  FaP S u (fun k=> h k+t):=by
 intro i hi
 obtain ⟨τ,hτ,hiτ⟩:=hu5 i hi
 refine ⟨g τ+t•u i,?_,fun k hk hki=>?_⟩
 ·rw [ipAddR,ipSmR,ht7 τ hτ i hiτ,ipSelf,
   hu i hi];ring
 ·have h1:=inLOO (hu k hk) (hu i hi) fun e=>hki (hi8 k hk i hi e)
  rw[ipAddR,ipSmR]
  have:=hle τ hτ k hk
  nlinarith
structure FaS (S:Finset ι) (u:ι→ E3) (T:Finset (Finset ι)) (W:ι→ι→ℝ)
  (g:Finset ι→ E3) (h:ι→ℝ):Prop where
 tight:∀τ∈T,∀k∈τ,inner ℝ (u k) (g τ)=h k
 le:∀τ∈T,∀k∈S,inner ℝ (u k) (g τ)≤ h k
 jump:∀τ∈T,∀τ'∈T,τ≠τ'→∀i∈τ,∀j∈τ,i≠j→ i∈τ'→ j∈τ' →
  ‖g τ-g τ'‖=-W i j*√(1-inner ℝ (u i) (u j)^2)
lemma teOB {f:ℝ→ℝ} {L C:ℝ} (hup:∀t,0< t→ f t≤ L+C*t)
  (hlow:∀δ>0,∀ᶠ t in 𝓝[>] (0:ℝ),L-δ≤ f t):
  Tendsto f (𝓝[>] (0:ℝ)) (𝓝 L):=by
 rw[Metric.tendsto_nhds]
 intro ε hε
 have h1:∀ᶠ t in 𝓝[>] (0:ℝ),t<ε/(|C|+1):=
  nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
 filter_upwards [hlow (ε/2) (by positivity),h1,self_mem_nhdsWithin] with t ht1 ht2 ht3
 have ht3':(0:ℝ)< t:=ht3
 rw[Real.dist_eq,abs_lt]
 have hCt:C*t≤ |C| *t:=mulLeR (le_abs_self C) ht3'.le
 have:|C| *t<ε:=by
  rw[lt_div_iff₀ (by positivity)] at ht2
  nlinarith[abs_nonneg C]
 constructor
 ·linarith
 ·linarith [hup t ht3']
lemma SF.edDT (hf2:SF S u T)
  (hu:∀i∈S,‖u i‖=1) (hu5:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} {g:Finset ι→ E3} {h:ι→ℝ} (hs:FaS S u T W g h)
  {i j:ι} (hiS:i∈S) (hjS:j∈S) (hij:i≠j) (hc:inner ℝ (u i) (u j)^2<1)
  (hE:FaE T i j):
  Tendsto (fun t=>Metric.diam (pF S u (fun k=> h k+t) i ∩
   pF S u (fun k=> h k+t) j)) (𝓝[>] (0:ℝ))
   (𝓝 (-W i j*√(1-inner ℝ (u i) (u j)^2))):=by
 obtain ⟨_,τ,hτ,hiτ,hjτ⟩:=hE
 have hi4:({i,j}:Finset ι)⊆τ:=by
  intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl<;>assumption
 have hc5:(τ \ {i,j}).card=1:=by
  rw[Finset.card_sdiff_of_subset hi4,hf2.card τ hτ,Finset.card_pair hij]
 obtain ⟨a,ha⟩:=Finset.card_pos.1 (by rw [hc5];norm_num)
 rw[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at ha
 obtain ⟨haτ,hane⟩:=ha
 push_neg at hane
 obtain ⟨hai,haj⟩:=hane
 have haS:=hf2.subset τ hτ haτ
 obtain ⟨n₀,hn₀,hni₀,hnj₀⟩:=exOP (u i) (u j)
 rw[ipComm] at hni₀ hnj₀
 have hn3:inner ℝ (u a) n₀≠0:=by
  intro h0
  obtain ⟨α,β,hab⟩:=eqCOI (hu i hiS) (hu j hjS) hc hn₀ hni₀ hnj₀ h0
  have:=hf2.coEZ hτ (fun m=>((if m=a then 1 else 0)-if m=i then α else 0) -
   if m=j then β else 0) (by
    simp only[sub_smul,sum_sub_distrib]
    rw[suSS u haτ,suSS u hiτ,suSS u hjτ,one_smul,hab]
    abel) a haτ
  simp[hai,haj] at this
 obtain ⟨n,hn0,hni,hnj,hna⟩:∃n:E3,n≠0∧inner ℝ (u i) n=0 ∧
   inner ℝ (u j) n=0∧0< inner ℝ (u a) n:=by
  rcases lt_or_gt_of_ne hn3 with h0 | h0
  ·exact ⟨-n₀,neg_ne_zero.2 hn₀,by rw [inner_neg_right,hni₀,neg_zero],
    by rw [inner_neg_right,hnj₀,neg_zero],by rw [inner_neg_right];linarith⟩
  ·exact ⟨n₀,hn₀,hni₀,hnj₀,h0⟩
 obtain ⟨τ',hτ',hiτ',hjτ',b,hbτ',hnb⟩:=hf2.exCOS hτ hiτ hjτ hij hn0 hni hnj
 have hbS:=hf2.subset τ' hτ' hbτ'
 have hττ':τ≠τ':=by
  intro heq
  subst heq
  have hbi:b≠i:=by rintro rfl;linarith
  have hbj:b≠j:=by rintro rfl;linarith
  have hba:b≠a:=by rintro rfl;linarith
  have h4:({i,j,a,b}:Finset ι)⊆τ:=by
   intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
   rcases hx with rfl | rfl | rfl | rfl<;>assumption
  have:=Finset.card_le_card h4
  rw[hf2.card τ hτ,Finset.card_insert_of_notMem (by simp [hij,hai.symm,hbi.symm]),
   Finset.card_insert_of_notMem (by simp [haj.symm,hbj.symm]),
   Finset.card_pair hba.symm] at this
  omega
 have hL:=hs.jump τ hτ τ' hτ' hττ' i hiτ j hjτ hij hiτ' hjτ'
 rw[←hL]
 set L:=‖g τ-g τ'‖
 set C:=((1-inner ℝ (u a) ((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))/inner ℝ (u a) n -
  (1-inner ℝ (u b) ((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))/inner ℝ (u b) n)*‖n‖
 have hd13:∀t:ℝ,0≤ t→∀x∈pF S u (fun k=> h k+t) i ∩
   pF S u (fun k=> h k+t) j,∀y∈pF S u (fun k=> h k+t) i ∩
   pF S u (fun k=> h k+t) j,dist x y≤ L+|C| *t:=by
  intro t ht x ⟨⟨hxK,hxi⟩,⟨_,hxj⟩⟩ y ⟨⟨hyK,hyi⟩,⟨_,hyj⟩⟩
  have hxa:=hxK a haS
  have hxb:=hxK b hbS
  have hya:=hyK a haS
  have hyb:=hyK b hbS
  simp only at hxi hxj hyi hyj hxa hxb hya hyb
  have:=edDL (hu i hiS) (hu j hjS) hc hn0 hni hnj hna hnb
   (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ') (hs.tight τ hτ j hjτ)
   (hs.tight τ' hτ' j hjτ') (hs.tight τ hτ a haτ) (hs.le τ' hτ' a haS)
   (hs.tight τ' hτ' b hbτ') hxi hxj hxa hxb hyi hyj hya hyb
  have:t*C≤ |C| *t:=by rw [mul_comm];exact mulLeR (le_abs_self C) ht
  linarith
 have hup:∀t,0< t→ Metric.diam (pF S u (fun k=> h k+t) i ∩
   pF S u (fun k=> h k+t) j)≤ L+|C| *t:=fun t ht =>
  Metric.diam_le_of_forall_dist_le (by positivity) (hd13 t ht.le)
 refine teOB hup fun δ hδ=>?_
 by_cases hLδ:L≤δ
 ·exact Filter.Eventually.of_forall fun t =>
   le_trans (by linarith:L-δ≤0) Metric.diam_nonneg
 push_neg at hLδ
 have hL3:0< L:=hδ.trans hLδ
 have hne:g τ≠g τ':=fun e=>by simp [L,e] at hL3
 have hc16:∀k∈S,k≠i→ k≠j→∀α β:ℝ,u k=α•u i+β•u j →
   ¬(0≤α∧0≤β):=by
  intro k hk hki hkj α β hab ⟨hα,hβ⟩
  refine hf2.raNMF (hu5 k hk) hτ hi4 (by simp [hki,hkj])
   ⟨fun x=>if x=i then α else β,fun x _=>by dsimp only;split_ifs<;>assumption,?_⟩
  rw[sum_pair hij];simpa [hij.symm] using hab
 set l₁:=δ/(2*L)
 have hl₁:0< l₁:=by positivity
 have hl₁':l₁<1/2:=by
  rw[div_lt_iff₀ (by positivity)];linarith
 have ev1:=edPE hu hiS hjS hc hc16 hne (fun k hk=>hs.le τ hτ k hk)
  (fun k hk=>hs.le τ' hτ' k hk) (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ')
  (hs.tight τ hτ j hjτ) (hs.tight τ' hτ' j hjτ') hl₁ (by linarith)
 have ev2:=edPE hu hiS hjS hc hc16 hne (fun k hk=>hs.le τ hτ k hk)
  (fun k hk=>hs.le τ' hτ' k hk) (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ')
  (hs.tight τ hτ j hjτ) (hs.tight τ' hτ' j hjτ') (lam:=1-l₁) (by linarith) (by linarith)
 filter_upwards [ev1,ev2,self_mem_nhdsWithin] with t h1 h2 (ht:0< t)
 have hb5:Bornology.IsBounded (pF S u (fun k=> h k+t) i ∩
   pF S u (fun k=> h k+t) j):=
  Metric.isBounded_iff.2 ⟨_,hd13 t ht.le⟩
 have hd:=Metric.dist_le_diam_of_mem hb5 h1 h2
 have hc4:dist (g τ+l₁•(g τ'-g τ) +
   t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))
   (g τ+(1-l₁)•(g τ'-g τ)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j))) =
   (1-2*l₁)*L:=by
  rw[distN]
  have:g τ+l₁•(g τ'-g τ)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)) -
    (g τ+(1-l₁)•(g τ'-g τ)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j))) =
    (1-2*l₁)•(g τ-g τ'):=by module
  rw[this,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)]
 have:(1-2*l₁)*L=L-δ:=by
  simp only[l₁];field_simp
 linarith
lemma SF.diDT (hf2:SF S u T)
  (hu:∀i∈S,‖u i‖=1) (hi8:∀i∈S,∀j∈S,u i=u j→ i=j)
  (hu5:∀i∈S,∃τ∈T,i∈τ) {W:ι→ι→ℝ}
  (hs30:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  {g:Finset ι→ E3} {h:ι→ℝ} (hs:FaS S u T W g h)
  {i j:ι} (hiS:i∈S) (hjS:j∈S) (hij:i≠j):
  Tendsto (fun t=>Metric.diam (pF S u (fun k=> h k+t) i ∩
   pF S u (fun k=> h k+t) j)/√(1-inner ℝ (u i) (u j)^2)) (𝓝[>] (0:ℝ))
   (𝓝 (-W i j)):=by
 by_cases hc:inner ℝ (u i) (u j)^2<1
 ·have hs0:0<√(1-inner ℝ (u i) (u j)^2):=Real.sqrt_pos.2 (by linarith)
  have hl8:Tendsto (fun t=>Metric.diam (pF S u (fun k=> h k+t) i ∩
    pF S u (fun k=> h k+t) j)) (𝓝[>] (0:ℝ))
    (𝓝 (-W i j*√(1-inner ℝ (u i) (u j)^2))):=by
   by_cases hE:FaE T i j
   ·exact hf2.edDT hu hu5 hs hiS hjS hij hc hE
   ·have hW:W i j=0:=by
     by_contra h0;exact hE (hs30 i hiS j hjS hij h0)
    rw[hW,neg_zero,zero_mul]
    obtain ⟨C,hC⟩:=hf2.noDL hu hi8 hu5 hs.tight hs.le hiS hjS hij hc hE
    refine teOB (C:=|C|) (fun t ht=>?_) fun δ hδ =>
     Filter.Eventually.of_forall fun t =>
      le_trans (by linarith:(0:ℝ)-δ≤0) Metric.diam_nonneg
    rw[zero_add]
    exact Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy =>
     (hC t ht x hx y hy).trans (mulLeR (le_abs_self C) ht.le)
  have:=hl8.div_const (√(1-inner ℝ (u i) (u j)^2))
  rwa [mul_div_assoc,div_self hs0.ne',mul_one] at this
 ·have hW:W i j=0:=by
   by_contra h0
   obtain ⟨_,τ,hτ,hiτ,hjτ⟩:=hs30 i hiS j hjS hij h0
   exact hc (hf2.inSLO2 hu hτ hiτ hjτ hij)
  have:√(1-inner ℝ (u i) (u j)^2)=0:=Real.sqrt_eq_zero'.2 (by push_neg at hc;linarith)
  simp only[this,div_zero,hW,neg_zero]
  exact tendsto_const_nhds
theorem SF.maAOS (hf2:SF S u T)
  (hu:∀i∈S,‖u i‖=1) (hi8:∀i∈S,∀j∈S,u i=u j→ i=j)
  (hu5:∀i∈S,∃τ∈T,i∈τ) {W:ι→ι→ℝ}
  (hs30:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (hk5:∀i∈S,∑j∈S,W i j•u j=0)
  {g:Finset ι→ E3} {h:ι→ℝ} (hs:FaS S u T W g h):
  ∀ε>0,∃h':ι→ℝ,Bornology.IsBounded (poK S u h')∧FaP S u h' ∧
   ∀i∈S,∀j∈S,|poH S u h' i j-W i j|<ε:=by
 intro ε hε
 have he7:∀i∈S,∀j∈S,Tendsto (fun t=>poH S u (fun k=> h k+t) i j)
   (𝓝[>] (0:ℝ)) (𝓝 (W i j)):=by
  intro i hi j hj
  by_cases hij:i=j
  ·subst hij
   have hd8:W i i=∑k∈S.erase i,-W i k*inner ℝ (u i) (u k):=by
    have h1:=congrArg (fun v=>inner ℝ (u i) v) (hk5 i hi)
    simp only[inner_sum,ipSmR,inner_zero_right] at h1
    rw[←Finset.add_sum_erase S _ hi,ipSelf,hu i hi] at h1
    have:∑k∈S.erase i,-W i k*inner ℝ (u i) (u k) =
      -∑k∈S.erase i,W i k*inner ℝ (u i) (u k):=by
     rw[←sum_neg_distrib];exact sum_congr rfl fun k _=>by ring
    rw[this];linarith
   rw[hd8]
   simp only[poH]
   refine tendsto_finset_sum _ fun k hk=>?_
   exact (hf2.diDT hu hi8 hu5 hs30 hs hi (Finset.mem_of_mem_erase hk)
    (Finset.ne_of_mem_erase hk).symm).mul_const _
  ·simp only [poH,if_neg hij]
   have:=(hf2.diDT hu hi8 hu5 hs30 hs hi hj hij).neg
   rwa [neg_neg] at this
 have hev:∀ᶠ t in 𝓝[>] (0:ℝ),0< t∧∀i∈S,∀j∈S,
   |poH S u (fun k=> h k+t) i j-W i j|<ε:=by
  refine (eventually_mem_nhdsWithin).and ?_
  rw[Filter.eventually_all_finset]
  intro i hi
  rw[Filter.eventually_all_finset]
  intro j hj
  exact (Metric.tendsto_nhds.1 (he7 i hi j hj) ε hε).mono fun t ht=>by
   rwa [Real.dist_eq] at ht
 obtain ⟨t,ht,ha5⟩:=hev.exists
 exact ⟨_,hf2.poKB _,faPS hu hi8 hu5 hs.tight hs.le ht,ha5⟩
end
end FanApprox
section FanConvexity
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
def cr32 (a b:E3):E3:=
 !₂[a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def orC (a b c:E3):E3:=
 if 0< vol3 a b c then cr32 a b else cr32 b a
lemma cr3AZ (a b:E3):cr32 a b 0=a 1*b 2-a 2*b 1:=by
 simp[cr32]
lemma cr3AO (a b:E3):cr32 a b 1=a 2*b 0-a 0*b 2:=by
 simp[cr32]
lemma cr3AT (a b:E3):cr32 a b 2=a 0*b 1-a 1*b 0:=by
 simp[cr32]
lemma inEC (a b:E3):inner ℝ a b=a 0*b 0+a 1*b 1+a 2*b 2:=by
 simp only[PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,conj_trivial];ring
lemma inC3 (a b c:E3):inner ℝ (cr32 a b) c=vol3 a b c:=by
 simp only[inEC,cr3AZ,cr3AO,cr3AT,vol3];ring
lemma inC3L (a b:E3):inner ℝ (cr32 a b) a=0:=by
 simp only[inEC,cr3AZ,cr3AO,cr3AT];ring
lemma inC3R (a b:E3):inner ℝ (cr32 a b) b=0:=by
 simp only[inEC,cr3AZ,cr3AO,cr3AT];ring
lemma noC3S (a b:E3):‖cr32 a b‖^2=‖a‖^2*‖b‖^2-inner ℝ a b^2:=by
 rw[←ipSelf (cr32 a b),←ipSelf a,
  ←ipSelf b]
 simp only[inEC,cr3AZ,cr3AO,cr3AT];ring
lemma cr3S2 (a b:E3):cr32 b a=-cr32 a b:=by
 ext i;fin_cases i<;>simp [cr32]<;>ring
lemma inOCN (a b c:E3):0≤ inner ℝ (orC a b c) c:=by
 unfold orC
 split_ifs with h
 ·rw [inC3];exact h.le
 ·rw [cr3S2,inner_neg_left,inC3];linarith
lemma noC3 {a b:E3} (ha:‖a‖=1) (hb:‖b‖=1):
  ‖cr32 a b‖=√(1-inner ℝ a b^2):=by
 rw[←Real.sqrt_sq (normNN (cr32 a b)),noC3S,ha,hb];ring_nf
lemma noOC {a b:E3} (ha:‖a‖=1) (hb:‖b‖=1) (c:E3):
  ‖orC a b c‖=√(1-inner ℝ a b^2):=by
 unfold orC
 split_ifs
 ·exact noC3 ha hb
 ·rw [cr3S2,norm_neg];exact noC3 ha hb
structure FaG (T:Finset (Finset ι)) (u:ι→ E3) (W:ι→ι→ℝ)
  (g:Finset ι→ E3):Prop where
 cont:∀τ∈T,∀τ'∈T,∀k∈τ,k∈τ'→ inner ℝ (u k) (g τ)=inner ℝ (u k) (g τ')
 jump:∀τ∈T,∀τ'∈T,τ≠τ'→∀i∈τ,∀j∈τ,i≠j→ i∈τ'→ j∈τ' →
  ∀b∈τ',b≠i→ b≠j→ g τ'-g τ=(-W i j)•orC (u i) (u j) (u b)
variable {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)} {W:ι→ι→ℝ}
 {g:Finset ι→ E3}
def faF2 (T:Finset (Finset ι)) (u:ι→ E3) (g:Finset ι→ E3) (x:E3):ℝ:=
 if h:∃ρ∈T,x∈fC u ρ then inner ℝ (g h.choose) x else 0
lemma FaG.faFE (hf2:SF S u T) (hg:FaG T u W g)
  {ρ:Finset ι} (hρ:ρ∈T) {x:E3} (hx:x∈fC u ρ):
  faF2 T u g x=inner ℝ (g ρ) x:=by
 have hex:∃ρ∈T,x∈fC u ρ:=⟨ρ,hρ,hx⟩
 unfold faF2
 rw[dif_pos hex]
 obtain ⟨hσ,hxσ⟩:=hex.choose_spec
 set σ:=hex.choose
 have hI:x∈fC u (σ∩ρ):=by rw [←hf2.inter σ hσ ρ hρ];exact ⟨hxσ,hx⟩
 obtain ⟨c,-,hc⟩:=hI
 rw[hc,inner_sum,inner_sum]
 refine sum_congr rfl fun k hk=>?_
 rw[Finset.mem_inter] at hk
 rw[ipSmR,ipSmR,ipComm,hg.cont σ hσ ρ hρ k hk.1 hk.2,
  ipComm]
def FaG2 (S:Finset ι) (u:ι→ E3) (x:E3):Prop:=
 x≠0∧∀m∈S,∀s:ℝ,x≠s•u m
lemma SF.edOG (hf2:SF S u T) {ρ ρ':Finset ι}
  (hρ:ρ∈T) (hρ':ρ'∈T) {x:E3} (hx:FaG2 S u x) (hxρ:x∈fC u ρ)
  (hxρ':x∈fC u ρ'):∃i∈ρ∩ρ',∃j∈ρ∩ρ',i≠j:=by
 have hI:x∈fC u (ρ∩ρ'):=by rw [←hf2.inter ρ hρ ρ' hρ'];exact ⟨hxρ,hxρ'⟩
 obtain ⟨c,-,hc⟩:=hI
 by_contra hcon
 push_neg at hcon
 rcases (ρ∩ρ').eq_empty_or_nonempty with h0 | ⟨m,hm⟩
 ·rw [h0,Finset.sum_empty] at hc;exact hx.1 hc
 ·have h1:ρ∩ρ'={m}:=Finset.eq_singleton_iff_unique_mem.2 ⟨hm,fun a ha=>hcon a ha m hm⟩
  rw[h1,sum_singleton] at hc
  exact hx.2 m (hf2.subset ρ hρ (Finset.mem_inter.1 hm).1) (c m) hc
lemma FaG.inLOE (hf2:SF S u T) (hg:FaG T u W g)
  (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0) {ρ ρ':Finset ι} (hρ:ρ∈T) (hρ':ρ'∈T)
  {i j:ι} (hi:i∈ρ∩ρ') (hj:j∈ρ∩ρ') (hij:i≠j) {y:E3}
  (hy:y∈fC u ρ):inner ℝ (g ρ') y≤ inner ℝ (g ρ) y:=by
 by_cases hrr:ρ'=ρ
 ·rw [hrr]
 rw[Finset.mem_inter] at hi hj
 obtain ⟨c,hc0,hc⟩:=hy
 rw[←sub_nonneg,←ipSubL,hc,inner_sum]
 refine sum_nonneg fun m hm=>?_
 rw[ipSmR]
 refine mul_nonneg (hc0 m hm) ?_
 by_cases hmi:m=i
 ·subst hmi
  rw[ipSubL,ipComm,hg.cont ρ hρ ρ' hρ' m hi.1 hi.2,ipComm,
   sub_self]
 by_cases hmj:m=j
 ·subst hmj
  rw[ipSubL,ipComm,hg.cont ρ hρ ρ' hρ' m hj.1 hj.2,ipComm,
   sub_self]
 rw[hg.jump ρ' hρ' ρ hρ hrr i hi.2 j hj.2 hij hi.1 hj.1 m hm hmi hmj,inner_smul_left]
 have hW:=hn4 i (hf2.subset ρ hρ hi.1) j (hf2.subset ρ hρ hj.1) hij
 have:=inOCN (u i) (u j) (u m)
 simp only[RCLike.conj_to_real]
 nlinarith
lemma FaG.loM (hf2:SF S u T) (hg:FaG T u W g)
  (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0) {x:E3} (hx:FaG2 S u x):
  ∃r>0,∃F⊆T,∀y:E3,dist y x< r →
   (∀ρ∈F,inner ℝ (g ρ) y≤ faF2 T u g y)∧∃ρ∈F,faF2 T u g y=inner ℝ (g ρ) y:=by
 set F:=T.filter (fun ρ=> x∈fC u ρ)
 have hU:IsOpen (⋂ ρ∈T.filter (fun ρ=> x∉fC u ρ),(fC u ρ)ᶜ):=
  isOpen_biInter_finset fun ρ _=>(isCFC u ρ).isOpen_compl
 have hxU:x∈⋂ ρ∈T.filter (fun ρ=> x∉fC u ρ),(fC u ρ)ᶜ:=by
  simp only[Set.mem_iInter,Set.mem_compl_iff]
  intro ρ hρ
  exact (mem_filter.1 hρ).2
 obtain ⟨r,hr,hb4⟩:=Metric.isOpen_iff.1 hU x hxU
 refine ⟨r,hr,F,Finset.filter_subset _ _,fun y hy=>?_⟩
 obtain ⟨ρ,hρ,hyρ⟩:=hf2.complete y
 have hρF:ρ∈F:=by
  rw[mem_filter]
  refine ⟨hρ,by_contra fun hxρ=>?_⟩
  have:=hb4 (Metric.mem_ball.2 hy)
  simp only[Set.mem_iInter,Set.mem_compl_iff] at this
  exact this ρ (mem_filter.2 ⟨hρ,hxρ⟩) hyρ
 have hH:=hg.faFE hf2 hρ hyρ
 refine ⟨fun ρ' hρ'=>?_,ρ,hρF,hH⟩
 rw[hH]
 obtain ⟨hρ'T,hxρ'⟩:=mem_filter.1 hρ'
 obtain ⟨i,hi,j,hj,hij⟩:=
  hf2.edOG hρ hρ'T hx (mem_filter.1 hρF).2 hxρ'
 exact hg.inLOE hf2 hn4 hρ hρ'T hi hj hij hyρ
lemma FaG.loC (hf2:SF S u T) (hg:FaG T u W g)
  (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0) {x:E3} (hx:FaG2 S u x):
  ∃r>0,ConvexOn ℝ (Metric.ball x r) (faF2 T u g):=by
 obtain ⟨r,hr,F,-,hF⟩:=hg.loM hf2 hn4 hx
 refine ⟨r,hr,convex_ball x r,fun y hy z hz a b ha hb hab=>?_⟩
 have hyz:a•y+b•z∈Metric.ball x r:=convex_ball x r hy hz ha hb hab
 obtain ⟨ρ,hρ,hv2⟩:=(hF _ (Metric.mem_ball.1 hyz)).2
 rw[hv2,ipAddR,ipSmR,ipSmR]
 have h1:=(hF y (Metric.mem_ball.1 hy)).1 ρ hρ
 have h2:=(hF z (Metric.mem_ball.1 hz)).1 ρ hρ
 simp only[smul_eq_mul]
 nlinarith
lemma noOLC {φ:ℝ→ℝ}
  (hloc:∀t∈Set.Ioo (0:ℝ) 1,∃ε>0,ConvexOn ℝ (Set.Ioo (t-ε) (t+ε)) φ)
  {δ:ℝ} (hδ:0<δ) (hz4:∀t∈Set.Ioo (0:ℝ) δ,φ t=0):
  ∀t∈Set.Ioo (0:ℝ) 1,0≤φ t:=by
 have hc20:ContinuousOn φ (Set.Ioo 0 1):=by
  intro t ht
  obtain ⟨ε,hε,hc⟩:=hloc t ht
  have h1:=hc.continuousOn_interior
  rw[interior_Ioo] at h1
  exact ((h1 t ⟨by linarith,by linarith⟩).continuousAt
   (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
 intro t1 ht1
 by_contra hn4
 push_neg at hn4
 obtain ⟨ht10,ht11⟩:=ht1
 set m:=min δ t1 with hm
 have hm0:0< m:=lt_min hδ ht10
 have hmδ:m≤δ:=min_le_left _ _
 have hmt:m≤ t1:=min_le_right _ _
 set a:=m/3 with ha
 set b:=2*m/3 with hb
 have hat:a< t1:=by linarith
 set ψ:ℝ→ℝ:=fun t=>φ t-φ t1*(t-a)/(t1-a) with hψ
 have hsub:Set.Icc a t1⊆Set.Ioo 0 1:=fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
 have hψc:ContinuousOn ψ (Set.Icc a t1):=by
  refine ((hc20.mono hsub).sub ?_)
  exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div continuousOn_const
   fun _ _=>by linarith
 have hψa:ψ a=0:=by
  simp only[hψ,sub_self,mul_zero,zero_div,sub_zero]
  exact hz4 a ⟨by positivity,by linarith⟩
 have hψt:ψ t1=0:=by
  simp only[hψ]
  rw[mul_div_assoc,div_self (by linarith),mul_one,sub_self]
 have hψb:0<ψ b:=by
  simp only[hψ]
  rw[hz4 b ⟨by positivity,by linarith⟩,zero_sub,neg_pos]
  apply div_neg_of_neg_of_pos _ (by linarith)
  exact mul_neg_of_neg_of_pos hn4 (by linarith)
 obtain ⟨c,hc,hc11⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hat.le) hψc
 set M:=ψ c
 have hbI:b∈Set.Icc a t1:=⟨by linarith,by linarith⟩
 have hM1:0< M:=lt_of_lt_of_le hψb (hc11 hbI)
 set A:=Set.Icc a t1∩ψ ⁻¹' {M} with hA
 have hAc:IsClosed A:=hψc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
 have hA5:A.Nonempty:=⟨c,hc,rfl⟩
 have hA4:BddBelow A:=⟨a,fun t ht=>ht.1.1⟩
 set m0:=sInf A
 have hm0A:m0∈A:=hAc.csInf_mem hA5 hA4
 have hm0M:ψ m0=M:=hm0A.2
 have hm0a:a< m0:=by
  rcases eq_or_lt_of_le hm0A.1.1 with h | h
  ·rw [←h,hψa] at hm0M;linarith
  ·exact h
 have hm0t:m0< t1:=by
  rcases eq_or_lt_of_le hm0A.1.2 with h | h
  ·rw [h,hψt] at hm0M;linarith
  ·exact h
 obtain ⟨ε,hε,hc22⟩:=hloc m0 (hsub hm0A.1)
 set η:=min ε (min (m0-a) (t1-m0))/2 with hη
 have hη0:0<η:=by
  have:0< min ε (min (m0-a) (t1-m0)):=lt_min hε (lt_min (by linarith) (by linarith))
  linarith
 have hηε:η<ε:=by
  have:=min_le_left ε (min (m0-a) (t1-m0));linarith
 have hηa:η< m0-a:=by
  have:=min_le_right ε (min (m0-a) (t1-m0))
  have:=min_le_left (m0-a) (t1-m0);linarith
 have hηt:η< t1-m0:=by
  have:=min_le_right ε (min (m0-a) (t1-m0))
  have:=min_le_right (m0-a) (t1-m0);linarith
 have hc23:=hc22.2 (show m0-η∈Set.Ioo (m0-ε) (m0+ε) from
  ⟨by linarith,by linarith⟩) (show m0+η∈Set.Ioo (m0-ε) (m0+ε) from
  ⟨by linarith,by linarith⟩) (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
  (show (1/2:ℝ)+1/2=1 by norm_num)
 simp only[smul_eq_mul] at hc23
 have hm7:1/2*(m0-η)+1/2*(m0+η)=m0:=by ring
 rw[hm7] at hc23
 have hl:ψ (m0-η)≤ M:=hc11 ⟨by linarith,by linarith⟩
 have hr:ψ (m0+η)≤ M:=hc11 ⟨by linarith,by linarith⟩
 have hl9:ψ m0≤1/2*ψ (m0-η)+1/2*ψ (m0+η):=by
  simp only[hψ]
  have:φ t1*(m0-a)/(t1-a)=1/2*(φ t1*(m0-η-a)/(t1-a)) +
    1/2*(φ t1*(m0+η-a)/(t1-a)):=by
   field_simp;ring
  linarith
 have heq:ψ (m0-η)=M:=by linarith
 have hm5:m0-η∈A:=⟨⟨by linarith,by linarith⟩,heq⟩
 have:=csInf_le hA4 hm5
 linarith
lemma exNT (a b:E3):
  ∃n:E3,n≠0∧inner ℝ a n=0∧inner ℝ b n=0:=by
 set K:Submodule ℝ E3:=Submodule.span ℝ {a,b}
 have h1:Module.finrank ℝ K≤2:=by
  have:=finrank_span_le_card (R:=ℝ) ({a,b}:Set E3)
  have h2:({a,b}:Set E3).toFinset.card≤2:=by
   rw[Set.toFinset_insert,Set.toFinset_singleton];exact Finset.card_le_two
  exact this.trans h2
 have h3:=Submodule.finrank_add_finrank_orthogonal K
 rw[finrank_euclideanSpace,Fintype.card_fin] at h3
 have hne:Kᗮ≠⊥:=by
  intro h;rw [h,finrank_bot] at h3;omega
 obtain ⟨n,hn,hn0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
 refine ⟨n,hn0,?_,?_⟩
 ·exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hn
 ·exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hn
open Polynomial in
lemma exGS (hf2:SF S u T) {τ:Finset ι} (hτ:τ∈T)
  {k:ι} (hk:k∈S):
  ∃x₀∈fC u τ,(∀ρ∈T,x₀∈fC u ρ→ρ=τ) ∧
   ∀t:ℝ,t<1→ FaG2 S u (x₀+t•(u k-x₀)):=by
 classical
 obtain ⟨a,b,c,hab,hac,hbc,rfl⟩:=Finset.card_eq_three.1 (hf2.card _ hτ)
 have hi7:=hf2.inT hab hac hbc hτ
 choose n hn0 hnk hnm using fun m:ι=>exNT (u k) (u m)
 set P:ι→ℝ[X]:=fun m=> C (inner ℝ (n m) (u a))+C (inner ℝ (n m) (u b))*X +
  C (inner ℝ (n m) (u c))*X^2 with hP
 have hP6:∀m s,(P m).eval s=inner ℝ (n m) (u a)+inner ℝ (n m) (u b)*s +
   inner ℝ (n m) (u c)*s^2:=by
  intro m s;simp [hP]
 have hP9:∀m,P m≠0:=by
  intro m h
  have h0:=congrArg (fun p=>Polynomial.coeff p 0) h
  have h1:=congrArg (fun p=>Polynomial.coeff p 1) h
  have h2:=congrArg (fun p=>Polynomial.coeff p 2) h
  simp[hP,Polynomial.coeff_X,Polynomial.coeff_C] at h0 h1 h2
  apply hn0 m
  exact eqZOI2 hi7 (by rw [ipComm];exact h0)
   (by rw [ipComm];exact h1) (by rw [ipComm];exact h2)
 have hf9:(⋃ m∈S,{s:ℝ | (P m).IsRoot s}).Finite:=
  Set.Finite.biUnion S.finite_toSet fun m _=>Polynomial.finite_setOf_isRoot (hP9 m)
 obtain ⟨s,hs0,hsP⟩:=((Set.Ioi_infinite (0:ℝ)).diff hf9).nonempty
 simp only[Set.mem_Ioi] at hs0
 simp only[Set.mem_iUnion,Set.mem_setOf_eq,Polynomial.IsRoot.def,not_exists] at hsP
 have hPs:∀m∈S,inner ℝ (n m) (u a)+inner ℝ (n m) (u b)*s +
   inner ℝ (n m) (u c)*s^2≠0:=fun m hm=>by rw [←hP6];exact hsP m hm
 have ha:a∈({a,b,c}:Finset ι):=by simp
 have hb:b∈({a,b,c}:Finset ι):=by simp
 have hc:c∈({a,b,c}:Finset ι):=by simp
 set w:ι→ℝ:=fun m=>((if m=a then 1 else 0)+(if m=b then s else 0)) +
  if m=c then s^2 else 0 with hw
 set x₀:E3:=u a+s•u b+s^2•u c with hx₀
 have hsum:∑m∈({a,b,c}:Finset ι),w m•u m=x₀:=by
  simp only[hw,add_smul,sum_add_distrib]
  rw[suSS u ha,suSS u hb,suSS u hc,one_smul]
 refine ⟨x₀,⟨w,fun m _=>by simp only [hw];split_ifs<;>positivity,hsum.symm⟩,?_,?_⟩
 ·intro ρ hρ hxρ
  have hI:x₀∈fC u ({a,b,c}∩ρ):=by
   rw[←hf2.inter _ hτ ρ hρ]
   exact ⟨⟨w,fun m _=>by simp only [hw];split_ifs<;>positivity,hsum.symm⟩,hxρ⟩
  obtain ⟨d,-,hd⟩:=hI
  have hsub:({a,b,c}:Finset ι)∩ρ⊆{a,b,c}:=Finset.inter_subset_left
  have key:=hf2.coEZ hτ (fun m=>(if m∈({a,b,c}:Finset ι)∩ρ then d m else 0)-w m)
   (by simp only [sub_smul,sum_sub_distrib];rw [suES u hsub,←hd,hsum,sub_self])
  have hs26:({a,b,c}:Finset ι)⊆ρ:=by
   intro m hm
   by_contra hmρ
   have:=key m hm
   have hm':m∉({a,b,c}:Finset ι)∩ρ:=fun h=>hmρ (Finset.mem_inter.1 h).2
   simp only[hm',if_false,zero_sub,neg_eq_zero,hw] at this
   simp only[Finset.mem_insert,Finset.mem_singleton] at hm
   rcases hm with rfl | rfl | rfl
   ·simp [hab,hac] at this
   ·simp [hab.symm,hbc] at this;exact hs0.ne' this
   ·simp [hac.symm,hbc.symm] at this;exact hs0.ne' this
  exact (Finset.eq_of_subset_of_card_le hs26 (by rw [hf2.card _ hτ,hf2.card _ hρ])).symm
 ·intro t ht
  have hv2:∀m∈S,inner ℝ (n m) (x₀+t•(u k-x₀))≠0:=by
   intro m hm
   have e:inner ℝ (n m) (x₀+t•(u k-x₀))=(1-t)*(inner ℝ (n m) (u a) +
     inner ℝ (n m) (u b)*s+inner ℝ (n m) (u c)*s^2):=by
    have hk':inner ℝ (n m) (u k)=0:=by rw [ipComm];exact hnk m
    simp only[hx₀,ipAddR,ipSmR,ipSubR,hk']
    ring
   rw[e]
   exact mul_ne_zero (by linarith) (hPs m hm)
  refine ⟨fun h0=>hv2 k hk (by rw [h0,inner_zero_right]),fun m hm r hr=>hv2 m hm ?_⟩
  rw[hr,ipSmR,ipComm,hnm m,mul_zero]
lemma SF.exBC (hf2:SF S u T) (x:E3):
  ∃r>0,∀y:E3,dist y x< r →
   ∃ρ∈T,x∈fC u ρ∧y∈fC u ρ:=by
 have hU:IsOpen (⋂ ρ∈T.filter (fun ρ=> x∉fC u ρ),(fC u ρ)ᶜ):=
  isOpen_biInter_finset fun ρ _=>(isCFC u ρ).isOpen_compl
 have hxU:x∈⋂ ρ∈T.filter (fun ρ=> x∉fC u ρ),(fC u ρ)ᶜ:=by
  simp only[Set.mem_iInter,Set.mem_compl_iff]
  intro ρ hρ
  exact (mem_filter.1 hρ).2
 obtain ⟨r,hr,hb4⟩:=Metric.isOpen_iff.1 hU x hxU
 refine ⟨r,hr,fun y hy=>?_⟩
 obtain ⟨ρ,hρ,hyρ⟩:=hf2.complete y
 refine ⟨ρ,hρ,by_contra fun hxρ=>?_,hyρ⟩
 have:=hb4 (Metric.mem_ball.2 hy)
 simp only[Set.mem_iInter,Set.mem_compl_iff] at this
 exact this ρ (mem_filter.2 ⟨hρ,hxρ⟩) hyρ
lemma raMFC {τ:Finset ι} {k:ι} (hk:k∈τ):u k∈fC u τ:=
 ⟨fun m=>if m=k then 1 else 0,fun m _=>by dsimp only;split_ifs<;>norm_num,
  (suIS u hk).symm⟩
lemma FaG.neR (hf2:SF S u T) (hg:FaG T u W g)
  {k:ι} (hk:∃σ∈T,k∈σ):
  ∃r>0,∀y:E3,dist y (u k)< r→∃ρ∈T,k∈ρ∧faF2 T u g y=inner ℝ (g ρ) y:=by
 obtain ⟨r,hr,hb4⟩:=hf2.exBC (u k)
 refine ⟨r,hr,fun y hy=>?_⟩
 obtain ⟨ρ,hρ,hkρ,hyρ⟩:=hb4 y hy
 refine ⟨ρ,hρ,by_contra fun h=>hf2.raNMF hk hρ subset_rfl h hkρ,
  hg.faFE hf2 hρ hyρ⟩
theorem FaG.inL (hf2:SF S u T) (hg:FaG T u W g)
  (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0) {τ:Finset ι} (hτ:τ∈T) {k:ι} (hk:k∈S)
  (hkσ:∃σ∈T,k∈σ):
  inner ℝ (g τ) (u k)≤ faF2 T u g (u k):=by
 obtain ⟨x₀,hx₀τ,hx₀uniq,hg2⟩:=exGS hf2 hτ hk
 set v:E3:=u k-x₀ with hv
 set x:ℝ→ E3:=fun t=>x₀+t•v with hx
 set φ:ℝ→ℝ:=fun t=>faF2 T u g (x t)-inner ℝ (g τ) (x t) with hφ
 have hd13:∀t t':ℝ,dist (x t') (x t)=|t'-t| *‖v‖:=by
  intro t t'
  rw[distN]
  have:x t'-x t=(t'-t)•v:=by simp only [hx,sub_smul];abel
  rw[this,norm_smul,Real.norm_eq_abs]
 have hx4:∀t1 t2 a b:ℝ,a+b=1→ x (a*t1+b*t2)=a•x t1+b•x t2:=by
  intro t1 t2 a b hab
  simp only[hx,smul_add,smul_smul,add_smul]
  rw[←add_assoc,add_add_add_comm,←add_smul,hab,one_smul]
  abel
 have hloc:∀t∈Set.Ioo (0:ℝ) 1,∃ε>0,ConvexOn ℝ (Set.Ioo (t-ε) (t+ε)) φ:=by
  intro t ht
  obtain ⟨r,hr,hc22⟩:=hg.loC hf2 hn4 (hg2 t ht.2)
  refine ⟨r/(‖v‖+1),by positivity,convex_Ioo _ _,fun t1 ht1 t2 ht2 a b ha hb hab=>?_⟩
  have hb4:∀t'∈Set.Ioo (t-r/(‖v‖+1)) (t+r/(‖v‖+1)),x t'∈Metric.ball (x t) r:=by
   intro t' ht'
   rw[Metric.mem_ball,hd13]
   have h1:|t'-t|< r/(‖v‖+1):=abs_sub_lt_iff.2 ⟨by linarith [ht'.2],by linarith [ht'.1]⟩
   have h2:|t'-t| *‖v‖≤ |t'-t| *(‖v‖+1):=
    mulLeL (by linarith) (abs_nonneg _)
   have h3:|t'-t| *(‖v‖+1)< r:=by
    rwa [lt_div_iff₀ (by positivity)] at h1
   linarith
  have hc:=hc22.2 (hb4 t1 ht1) (hb4 t2 ht2) ha hb hab
  simp only[smul_eq_mul] at hc ⊢
  simp only[hφ]
  rw[hx4 t1 t2 a b hab]
  rw[ipAddR,ipSmR,ipSmR]
  nlinarith
 have hz4:∃δ>0,∀t∈Set.Ioo (0:ℝ) δ,φ t=0:=by
  obtain ⟨r,hr,hb4⟩:=hf2.exBC x₀
  refine ⟨r/(‖v‖+1),by positivity,fun t ht=>?_⟩
  have hd:dist (x t) (x 0)< r:=by
   rw[hd13,sub_zero,abs_of_pos ht.1]
   have h3:t*(‖v‖+1)< r:=by rw [←lt_div_iff₀ (by positivity)];exact ht.2
   nlinarith[normNN v]
  have hx0:x 0=x₀:=by simp [hx]
  rw[hx0] at hd
  obtain ⟨ρ,hρ,hx₀ρ,hxρ⟩:=hb4 (x t) hd
  rw[hx₀uniq ρ hρ hx₀ρ] at hxρ
  simp only[hφ]
  rw[hg.faFE hf2 hτ hxρ,sub_self]
 obtain ⟨δ,hδ,hz⟩:=hz4
 have hnn:=noOLC hloc hδ hz
 obtain ⟨r,hr,hr2⟩:=hg.neR hf2 hkσ
 by_contra hcon
 push_neg at hcon
 set D:=faF2 T u g (u k)-inner ℝ (g τ) (u k) with hD
 have hD4:D<0:=by linarith
 set C:=∑ρ∈T,|inner ℝ (g ρ-g τ) v| with hC
 have hC0:0≤ C:=sum_nonneg fun ρ _=>abs_nonneg _
 set η:=min (1/2) (min (r/(‖v‖+1)) (-D/(C+1)))/2 with hη
 have hm0:0< min (1/2:ℝ) (min (r/(‖v‖+1)) (-D/(C+1))):=
  lt_min (by norm_num) (lt_min (by positivity) (div_pos (by linarith) (by linarith)))
 have hη0:0<η:=by linarith
 have hη1:η<1/2:=by
  have:=min_le_left (1/2:ℝ) (min (r/(‖v‖+1)) (-D/(C+1)));linarith
 have hηr:η< r/(‖v‖+1):=by
  have:=min_le_right (1/2:ℝ) (min (r/(‖v‖+1)) (-D/(C+1)))
  have:=min_le_left (r/(‖v‖+1)) (-D/(C+1));linarith
 have hηD:η< -D/(C+1):=by
  have:=min_le_right (1/2:ℝ) (min (r/(‖v‖+1)) (-D/(C+1)))
  have:=min_le_right (r/(‖v‖+1)) (-D/(C+1));linarith
 have hxt:x (1-η)=u k-η•v:=by
  simp only[hx,hv,sub_smul,one_smul];abel
 have hd:dist (x (1-η)) (u k)< r:=by
  rw[hxt,distN,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
   abs_of_pos hη0]
  have h3:η*(‖v‖+1)< r:=by rw [←lt_div_iff₀ (by positivity)];exact hηr
  nlinarith[normNN v]
 obtain ⟨ρ,hρ,hkρ,hv2⟩:=hr2 _ hd
 have hφt:=hnn (1-η) ⟨by linarith,by linarith⟩
 have hHk:faF2 T u g (u k)=inner ℝ (g ρ) (u k):=hg.faFE hf2 hρ (raMFC hkρ)
 have he9:φ (1-η)=D-η*inner ℝ (g ρ-g τ) v:=by
  simp only[hφ,hD]
  rw[hv2,hHk,hxt,ipSubR,ipSubR,ipSmR,ipSmR,
   ipSubL]
  ring
 have hle:|inner ℝ (g ρ-g τ) v| ≤ C:=
  single_le_sum (f:=fun ρ=>|inner ℝ (g ρ-g τ) v|) (fun _ _=>abs_nonneg _) hρ
 have h1:η*(C+1)< -D:=by rw [←lt_div_iff₀ (by linarith)];exact hηD
 have h2:-(η*inner ℝ (g ρ-g τ) v)≤η*C:=by
  have:=neg_abs_le (inner ℝ (g ρ-g τ) v)
  nlinarith
 rw[he9] at hφt
 nlinarith
theorem FaG.faS (hf2:SF S u T) (hg:FaG T u W g)
  (hu:∀i∈S,‖u i‖=1) (hu5:∀i∈S,∃τ∈T,i∈τ)
  (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0):
  ∃h:ι→ℝ,FaS S u T W g h:=by
 refine ⟨fun k=>if hk:∃σ∈T,k∈σ then inner ℝ (u k) (g hk.choose) else 0,?_,?_,?_⟩
 ·intro τ hτ k hk
  have hex:∃σ∈T,k∈σ:=⟨τ,hτ,hk⟩
  simp only[dif_pos hex]
  exact hg.cont τ hτ _ hex.choose_spec.1 k hk hex.choose_spec.2
 ·intro τ hτ k hk
  have hex:∃σ∈T,k∈σ:=hu5 k hk
  simp only[dif_pos hex]
  have h1:=hg.inL hf2 hn4 hτ hk hex
  rw[hg.faFE hf2 hex.choose_spec.1 (raMFC hex.choose_spec.2)] at h1
  rw[ipComm (u k),ipComm (u k)] at h1
  exact h1
 ·intro τ hτ τ' hτ' hne i hi j hj hij hi' hj'
  have hc5:((τ'.erase i).erase j).card=1:=by
   rw[Finset.card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij,hj'⟩),
    Finset.card_erase_of_mem hi',hf2.card τ' hτ']
  obtain ⟨b,hb⟩:=Finset.card_eq_one.1 hc5
  have hb7:b∈(τ'.erase i).erase j:=by rw [hb];exact Finset.mem_singleton_self b
  simp only[mem_erase] at hb7
  obtain ⟨hbj,hbi,hbτ'⟩:=hb7
  have hiS:=hf2.subset τ hτ hi
  have hjS:=hf2.subset τ hτ hj
  rw[norm_sub_rev,hg.jump τ hτ τ' hτ' hne i hi j hj hij hi' hj' b hbτ' hbi hbj,norm_smul,
   noOC (hu i hiS) (hu j hjS),Real.norm_eq_abs,
   abs_of_nonneg (by linarith [hn4 i hiS j hjS hij])]
end
end FanConvexity
section FanCrossing
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
lemma vo3CL (p q:ℝ) (x y b c:E3):
  vol3 (p•x+q•y) b c=p*vol3 x b c+q*vol3 y b c:=by
 simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
lemma vo3CM (p q:ℝ) (a x y c:E3):
  vol3 a (p•x+q•y) c=p*vol3 a x c+q*vol3 a y c:=by
 simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
lemma vo3CR (p q:ℝ) (a b x y:E3):
  vol3 a b (p•x+q•y)=p*vol3 a b x+q*vol3 a b y:=by
 simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
lemma cr3 (a b c z:E3):
  vol3 a b c•z=vol3 z b c•a+vol3 a z c•b+vol3 a b z•c:=by
 ext k;fin_cases k<;>simp [vol3]<;>ring
lemma vo3EI (a b z:E3):vol3 a b z=inner ℝ (cr32 a b) z:=
 (inC3 a b z).symm
lemma vo3CS (a b:E3):vol3 a b (cr32 a b)=‖cr32 a b‖^2:=by
 rw[vo3EI,ipSelf]
lemma vo3TF (a b c x y:E3):
  vol3 x b c*vol3 a y c-vol3 y b c*vol3 a x c=vol3 a b c*vol3 x y c:=by
 unfold vol3;ring
lemma vo3TF2 (a b c x y:E3):
  vol3 a x c*vol3 a b y-vol3 a y c*vol3 a b x=vol3 a b c*vol3 x y a:=by
 unfold vol3;ring
lemma vo3TF3 (a b c x y:E3):
  vol3 a b x*vol3 y b c-vol3 a b y*vol3 x b c=vol3 a b c*vol3 x y b:=by
 unfold vol3;ring
lemma vo3WF (a b c z:E3):
  vol3 a b c*vol3 z b (cr32 a b) =
   vol3 z b c*vol3 a b (cr32 a b)+vol3 a b z*vol3 c b (cr32 a b):=by
 simp only[vol3,cr3AZ,cr3AO,cr3AT];ring
lemma vo3WS (a b c z:E3):
  vol3 a b c*vol3 a z (cr32 a b) =
   vol3 a z c*vol3 a b (cr32 a b)+vol3 a b z*vol3 a c (cr32 a b):=by
 simp only[vol3,cr3AZ,cr3AO,cr3AT];ring
def stC (C0 C1 A0 A1 B0 B1:ℝ):ℝ:=
 if C0<0∧0< C1∧0< C1*A0-C0*A1∧0< C1*B0-C0*B1 then 1
 else if C1<0∧0< C0∧0< C0*A1-C1*A0∧0< C0*B1-C1*B0 then -1 else 0
set_option maxHeartbeats 4000000 in
theorem stIE {A0 A1 B0 B1 C0 C1:ℝ} (hA0:A0≠0) (hA1:A1≠0) (hB0:B0≠0)
  (hB1:B1≠0) (hC0:C0≠0) (hC1:C1≠0) (h1:A0*B1-A1*B0≠0)
  (h2:B0*C1-B1*C0≠0) (h3:C0*A1-C1*A0≠0):
  ((if 0< A1∧0< B1∧0< C1 then 1 else 0) -
    (if 0< A0∧0< B0∧0< C0 then 1 else 0):ℝ) =
   stC A0 A1 B0 B1 C0 C1+stC B0 B1 C0 C1 A0 A1 +
    stC C0 C1 A0 A1 B0 B1:=by
 have e1:A1*(B0*C1-B1*C0)+B1*(C0*A1-C1*A0) +
   C1*(A0*B1-A1*B0)=0:=by ring
 have e0:A0*(B0*C1-B1*C0)+B0*(C0*A1-C1*A0) +
   C0*(A0*B1-A1*B0)=0:=by ring
 unfold stC
 have r1:A1*B0-A0*B1=-(A0*B1-A1*B0):=by ring
 have r2:A1*C0-A0*C1=(C0*A1-C1*A0):=by ring
 have r3:B1*C0-B0*C1=-(B0*C1-B1*C0):=by ring
 have r4:B1*A0-B0*A1=(A0*B1-A1*B0):=by ring
 have r5:C1*A0-C0*A1=-(C0*A1-C1*A0):=by ring
 have r6:C1*B0-C0*B1=(B0*C1-B1*C0):=by ring
 have s1:A0*C1-A1*C0=-(C0*A1-C1*A0):=by ring
 have s3:B0*A1-B1*A0=-(A0*B1-A1*B0):=by ring
 have s5:C0*B1-C1*B0=-(B0*C1-B1*C0):=by ring
 rw[r1,r2,r3,r4,r5,r6,s1,s3,s5]
 generalize A0*B1-A1*B0=p at *
 generalize B0*C1-B1*C0=q at *
 generalize C0*A1-C1*A0=r at *
 rcases hA0.lt_or_gt with a0 | a0<;>rcases hA1.lt_or_gt with a1 | a1 <;>
 rcases hB0.lt_or_gt with b0 | b0<;>rcases hB1.lt_or_gt with b1 | b1 <;>
 rcases hC0.lt_or_gt with c0 | c0<;>rcases hC1.lt_or_gt with c1 | c1 <;>
 rcases h1.lt_or_gt with d1 | d1<;>rcases h2.lt_or_gt with d2 | d2 <;>
 rcases h3.lt_or_gt with d3 | d3 <;>
 simp[a0,a1,b0,b1,c0,c1,d1,d2,d3,a0.not_gt,a1.not_gt,b0.not_gt,b1.not_gt,
  c0.not_gt,c1.not_gt,d1.not_gt,d2.not_gt,d3.not_gt]<;>nlinarith
def weC (a b x y:E3):ℝ:=
 if vol3 a b x<0∧0< vol3 a b y ∧
   0< vol3 (vol3 a b y•x-vol3 a b x•y) b (cr32 a b) ∧
   0< vol3 a (vol3 a b y•x-vol3 a b x•y) (cr32 a b) then 1
 else if vol3 a b y<0∧0< vol3 a b x ∧
   vol3 (vol3 a b y•x-vol3 a b x•y) b (cr32 a b)<0 ∧
   vol3 a (vol3 a b y•x-vol3 a b x•y) (cr32 a b)<0 then -1 else 0
def sgnR (D:ℝ):ℝ:=if 0< D then 1 else -1
lemma sgRMS (D:ℝ):sgnR D*sgnR D=1:=by
 unfold sgnR;split_ifs<;>norm_num
def inC32 (a b c z:E3):Prop:=
 0< vol3 a b c*vol3 z b c∧0< vol3 a b c*vol3 a z c∧0< vol3 a b c*vol3 a b z
lemma ifOPM {D X:ℝ} (hD:0< D):(0< D*X↔0< X)∧(D*X<0↔X<0):=
 ⟨⟨fun h=>pos_of_mul_pos_right h hD.le,fun h=>mulPos hD h⟩,
  ⟨fun h=>by nlinarith,fun h=>mul_neg_of_pos_of_neg hD h⟩⟩
lemma ifONM {D X:ℝ} (hD:D<0):(0< D*X↔X<0)∧(D*X<0↔0< X):=
 ⟨⟨fun h=>by nlinarith,fun h=>mul_pos_of_neg_of_neg hD h⟩,
  ⟨fun h=>by nlinarith,fun h=>mul_neg_of_neg_of_pos hD h⟩⟩
lemma itTC {P1 P2 Q1 Q2:Prop} [Decidable P1] [Decidable P2] [Decidable Q1]
  [Decidable Q2] (h1:P1↔Q1) (h2:P2↔Q2):
  (if P1 then (1:ℝ) else if P2 then -1 else 0)=if Q1 then 1 else if Q2 then -1 else 0:=by
 by_cases a:P1
 ·rw [if_pos a,if_pos (h1.1 a)]
 ·rw [if_neg a,if_neg (fun b=> a (h1.2 b))]
  by_cases c:P2
  ·rw [if_pos c,if_pos (h2.1 c)]
  ·rw [if_neg c,if_neg (fun b=> c (h2.2 b))]
lemma itTN {P1 P2 Q1 Q2:Prop} [Decidable P1] [Decidable P2] [Decidable Q1]
  [Decidable Q2] (h1:P1↔Q2) (h2:P2↔Q1) (hex:¬(Q1∧Q2)):
  (if P1 then (1:ℝ) else if P2 then -1 else 0) =
   -1*if Q1 then 1 else if Q2 then -1 else 0:=by
 by_cases a:Q1
 ·have:¬Q2:=fun b=>hex ⟨a,b⟩
  rw[if_neg (fun b=>this (h1.1 b)),if_pos (h2.2 a),if_pos a];ring
 ·rw [if_neg a]
  by_cases c:Q2
  ·rw [if_pos (h1.2 c),if_pos c];ring
  ·rw [if_neg (fun b=> c (h1.1 b)),if_neg (fun b=> a (h2.1 b)),if_neg c];ring
lemma weSA {D M p q Z1 Z2 X Y:ℝ} (hD:D≠0) (hM:0< M)
  (hZ1:D*Z1=M*X) (hZ2:D*Z2=M*Y):
  (if p<0∧0< q∧0< Z1∧0< Z2 then (1:ℝ)
   else if q<0∧0< p∧Z1<0∧Z2<0 then -1 else 0) =
  sgnR D*(if D*p<0∧0< D*q∧0< D^2*X∧0< D^2*Y then 1
   else if D*q<0∧0< D*p∧0< D^2*(-X)∧0< D^2*(-Y) then -1 else 0):=by
 have hD2:0< D^2:=by positivity
 have jX:=ifOPM hD2 (X:=X)
 have jX':=ifOPM hD2 (X:=-X)
 have jY:=ifOPM hD2 (X:=Y)
 have jY':=ifOPM hD2 (X:=-Y)
 rw[neg_pos] at jX' jY'
 have kX:=ifOPM hM (X:=X)
 have kY:=ifOPM hM (X:=Y)
 rcases hD.lt_or_gt with hn4 | hp8
 ·have hs:sgnR D=-1:=by unfold sgnR;rw [if_neg (by linarith)]
  rw[hs]
  have i1:=ifONM hn4 (X:=p)
  have i2:=ifONM hn4 (X:=q)
  have iZ1:(0< Z1↔X<0)∧(Z1<0↔0< X):=by
   have:=ifONM hn4 (X:=Z1)
   rw[hZ1,kX.1,kX.2] at this
   exact ⟨this.2.symm,this.1.symm⟩
  have iZ2:(0< Z2↔Y<0)∧(Z2<0↔0< Y):=by
   have:=ifONM hn4 (X:=Z2)
   rw[hZ2,kY.1,kY.2] at this
   exact ⟨this.2.symm,this.1.symm⟩
  refine itTN ?_ ?_ ?_
  ·simp only [i1.1,i2.2,iZ1.1,iZ2.1,jX'.1,jY'.1]
   exact ⟨fun ⟨a,b,c,d⟩=>⟨b,a,c,d⟩,fun ⟨a,b,c,d⟩=>⟨b,a,c,d⟩⟩
  ·simp only [i1.2,i2.1,iZ1.2,iZ2.2,jX.1,jY.1]
   exact ⟨fun ⟨a,b,c,d⟩=>⟨b,a,c,d⟩,fun ⟨a,b,c,d⟩=>⟨b,a,c,d⟩⟩
  ·rintro ⟨⟨h1,-⟩,⟨-,h2,-⟩⟩;linarith
 ·have hs:sgnR D=1:=by unfold sgnR;rw [if_pos hp8]
  rw[hs,one_mul]
  have i1:=ifOPM hp8 (X:=p)
  have i2:=ifOPM hp8 (X:=q)
  have iZ1:(0< Z1↔0< X)∧(Z1<0↔X<0):=by
   have:=ifOPM hp8 (X:=Z1)
   rw[hZ1,kX.1,kX.2] at this
   exact ⟨this.1.symm,this.2.symm⟩
  have iZ2:(0< Z2↔0< Y)∧(Z2<0↔Y<0):=by
   have:=ifOPM hp8 (X:=Z2)
   rw[hZ2,kY.1,kY.2] at this
   exact ⟨this.1.symm,this.2.symm⟩
  refine itTC ?_ ?_
  ·simp only [i1.2,i2.1,iZ1.1,iZ2.1,jX.1,jY.1]
  ·simp only [i1.1,i2.2,iZ1.2,iZ2.2,jX'.1,jY'.1]
lemma cr3NZ {a b c:E3} (hD:vol3 a b c≠0):cr32 a b≠0:=by
 intro h;apply hD;rw [vo3EI,h,inner_zero_left]
lemma vo3CP {a b:E3} (h:cr32 a b≠0):0< vol3 a b (cr32 a b):=by
 rw[vo3CS];positivity
theorem weCES {a b c:E3} (hD:vol3 a b c≠0) (x y:E3):
  weC a b x y=sgnR (vol3 a b c) *
   stC (vol3 a b c*vol3 a b x) (vol3 a b c*vol3 a b y)
    (vol3 a b c*vol3 x b c) (vol3 a b c*vol3 y b c)
    (vol3 a b c*vol3 a x c) (vol3 a b c*vol3 a y c):=by
 have hz':vol3 a b y•x-vol3 a b x•y=vol3 a b y•x+(-vol3 a b x)•y:=by
  rw[neg_smul,sub_eq_add_neg]
 have hFc:vol3 a b (vol3 a b y•x-vol3 a b x•y)=0:=by
  rw[hz',vo3CR];ring
 have hZ1:vol3 a b c*vol3 (vol3 a b y•x-vol3 a b x•y) b (cr32 a b) =
   vol3 a b (cr32 a b)*(vol3 a b y*vol3 x b c-vol3 a b x*vol3 y b c):=by
  rw[vo3WF,hFc,hz',vo3CL];ring
 have hZ2:vol3 a b c*vol3 a (vol3 a b y•x-vol3 a b x•y) (cr32 a b) =
   vol3 a b (cr32 a b)*(vol3 a b y*vol3 a x c-vol3 a b x*vol3 a y c):=by
  rw[vo3WS,hFc,hz',vo3CM];ring
 have key:=weSA (p:=vol3 a b x) (q:=vol3 a b y) hD
  (vo3CP (cr3NZ hD)) hZ1 hZ2
 unfold weC stC
 rw[key]
 congr 2<;>ring_nf
lemma itIC3 (a b c z:E3):(if inC32 a b c z then (1:ℝ) else 0) =
  if 0< vol3 a b c*vol3 z b c∧0< vol3 a b c*vol3 a z c∧0< vol3 a b c*vol3 a b z
  then 1 else 0:=
 if_congr Iff.rfl rfl rfl
theorem inC3S {a b c x y:E3} (hD:vol3 a b c≠0)
  (hxa:vol3 x b c≠0) (hxb:vol3 a x c≠0) (hxc:vol3 a b x≠0)
  (hya:vol3 y b c≠0) (hyb:vol3 a y c≠0) (hyc:vol3 a b y≠0)
  (hxa1:vol3 x y a≠0) (hxb1:vol3 x y b≠0) (hxc3:vol3 x y c≠0):
  ((if inC32 a b c y then 1 else 0)-(if inC32 a b c x then 1 else 0):ℝ) =
   sgnR (vol3 a b c)*(weC a b x y+weC b c x y+weC c a x y):=by
 have c1:vol3 b c a=vol3 a b c:=by unfold vol3;ring
 have c2:vol3 c a b=vol3 a b c:=by unfold vol3;ring
 have e1:=weCES hD x y
 have e2:=weCES (a:=b) (b:=c) (c:=a) (by rw [c1];exact hD) x y
 have e3:=weCES (a:=c) (b:=a) (c:=b) (by rw [c2];exact hD) x y
 have r1:vol3 b c x=vol3 x b c:=by unfold vol3;ring
 have r2:vol3 b c y=vol3 y b c:=by unfold vol3;ring
 have r3:vol3 x c a=vol3 a x c:=by unfold vol3;ring
 have r4:vol3 y c a=vol3 a y c:=by unfold vol3;ring
 have r5:vol3 b x a=vol3 a b x:=by unfold vol3;ring
 have r6:vol3 b y a=vol3 a b y:=by unfold vol3;ring
 have r7:vol3 c a x=vol3 a x c:=by unfold vol3;ring
 have r8:vol3 c a y=vol3 a y c:=by unfold vol3;ring
 have r9:vol3 x a b=vol3 a b x:=by unfold vol3;ring
 have r10:vol3 y a b=vol3 a b y:=by unfold vol3;ring
 have r11:vol3 c x b=vol3 x b c:=by unfold vol3;ring
 have r12:vol3 c y b=vol3 y b c:=by unfold vol3;ring
 rw[c1,r1,r2,r3,r4,r5,r6] at e2
 rw[c2,r7,r8,r9,r10,r11,r12] at e3
 rw[e1,e2,e3]
 have hs23:=stIE (A0:=vol3 a b c*vol3 x b c) (A1:=vol3 a b c*vol3 y b c)
  (B0:=vol3 a b c*vol3 a x c) (B1:=vol3 a b c*vol3 a y c)
  (C0:=vol3 a b c*vol3 a b x) (C1:=vol3 a b c*vol3 a b y)
  (mul_ne_zero hD hxa) (mul_ne_zero hD hya) (mul_ne_zero hD hxb) (mul_ne_zero hD hyb)
  (mul_ne_zero hD hxc) (mul_ne_zero hD hyc)
  (by
   have:vol3 a b c*vol3 x b c*(vol3 a b c*vol3 a y c) -
     vol3 a b c*vol3 y b c*(vol3 a b c*vol3 a x c) =
     vol3 a b c^2*(vol3 a b c*vol3 x y c):=by
    linear_combination vol3 a b c^2*vo3TF a b c x y
   rw[this];exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxc3))
  (by
   have:vol3 a b c*vol3 a x c*(vol3 a b c*vol3 a b y) -
     vol3 a b c*vol3 a y c*(vol3 a b c*vol3 a b x) =
     vol3 a b c^2*(vol3 a b c*vol3 x y a):=by
    linear_combination vol3 a b c^2*vo3TF2 a b c x y
   rw[this];exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxa1))
  (by
   have:vol3 a b c*vol3 a b x*(vol3 a b c*vol3 y b c) -
     vol3 a b c*vol3 a b y*(vol3 a b c*vol3 x b c) =
     vol3 a b c^2*(vol3 a b c*vol3 x y b):=by
    linear_combination vol3 a b c^2*vo3TF3 a b c x y
   rw[this];exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxb1))
 rw[itIC3,itIC3]
 have:=sgRMS (vol3 a b c)
 linear_combination hs23-(stC (vol3 a b c*vol3 a b x) (vol3 a b c*vol3 a b y)
  (vol3 a b c*vol3 x b c) (vol3 a b c*vol3 y b c) (vol3 a b c*vol3 a x c)
  (vol3 a b c*vol3 a y c) +
  stC (vol3 a b c*vol3 x b c) (vol3 a b c*vol3 y b c) (vol3 a b c*vol3 a x c)
   (vol3 a b c*vol3 a y c) (vol3 a b c*vol3 a b x) (vol3 a b c*vol3 a b y) +
  stC (vol3 a b c*vol3 a x c) (vol3 a b c*vol3 a y c) (vol3 a b c*vol3 a b x)
   (vol3 a b c*vol3 a b y) (vol3 a b c*vol3 x b c) (vol3 a b c*vol3 y b c))*this
lemma vo3SL (r:ℝ) (w b c:E3):vol3 (r•w) b c=r*vol3 w b c:=by
 simp only[vol3,PiLp.smul_apply,smul_eq_mul];ring
lemma vo3SM (r:ℝ) (a w c:E3):vol3 a (r•w) c=r*vol3 a w c:=by
 simp only[vol3,PiLp.smul_apply,smul_eq_mul];ring
lemma sePE {p q:ℝ} (hpq:q-p≠0) (x y:E3):
  q•x-p•y=(q-p)•(x+(-p/(q-p))•(y-x)):=by
 ext k
 simp only[PiLp.sub_apply,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
 field_simp
 ring
theorem weCNZ {a b x y:E3} (h:weC a b x y≠0):
  ∃t:ℝ,0≤ t∧t≤1∧∃α β:ℝ,0≤α∧0≤β∧x+t•(y-x)=α•a+β•b:=by
 set p:=vol3 a b x
 set q:=vol3 a b y
 set N:=cr32 a b
 set z:=q•x-p•y with hz
 have hz':z=q•x+(-p)•y:=by rw [hz,neg_smul,sub_eq_add_neg]
 have hFc:vol3 a b z=0:=by rw [hz',vo3CR];ring
 have key:vol3 a b N•z=vol3 z b N•a+vol3 a z N•b:=by
  rw[cr3 a b N z,hFc,zero_smul,add_zero]
 have hN2:∀r:ℝ,r≠0→ vol3 z b N=r→0< vol3 a b N:=by
  intro r hr hzr
  refine vo3CP fun hN0=>hr ?_
  rw[←hzr,show N=cr32 a b from rfl,hN0];unfold vol3;simp
 unfold weC at h
 have main:∀(hpq:q-p≠0),0< vol3 a b N →
   0≤ vol3 z b N/(vol3 a b N*(q-p))→0≤ vol3 a z N/(vol3 a b N*(q-p)) →
   0≤-p/(q-p)→-p/(q-p)≤1 →
   ∃t:ℝ,0≤ t∧t≤1∧∃α β:ℝ,0≤α∧0≤β∧x+t•(y-x)=α•a+β•b:=by
  intro hpq hM hα hβ ht0 ht1
  refine ⟨-p/(q-p),ht0,ht1,_,_,hα,hβ,?_⟩
  have e:=sePE hpq x y
  rw[←hz] at e
  have:(vol3 a b N*(q-p))•(x+(-p/(q-p))•(y-x)) =
    vol3 z b N•a+vol3 a z N•b:=by
   rw[mul_smul,←e,key]
  have hne:vol3 a b N*(q-p)≠0:=mul_ne_zero hM.ne' hpq
  calc
   x+(-p/(q-p))•(y-x)
    = (vol3 a b N*(q-p))⁻¹•((vol3 a b N*(q-p)) •
     (x+(-p/(q-p))•(y-x))):=by rw [smul_smul,inv_mul_cancel₀ hne,one_smul]
   _=_:=by
     rw[this,smul_add,smul_smul,smul_smul,div_eq_inv_mul,div_eq_inv_mul]
 split_ifs at h with h1 h2
 ·obtain ⟨hp,hq,hZ1,hZ2⟩:=h1
  have hM:=hN2 _ hZ1.ne' rfl
  have hqp:0< q-p:=by linarith
  refine main hqp.ne' hM (div_nonneg hZ1.le (by positivity)) (div_nonneg hZ2.le (by positivity))
   (div_nonneg (by linarith) hqp.le) ?_
  rw[div_le_one hqp];linarith
 ·obtain ⟨hq,hp,hZ1,hZ2⟩:=h2
  have hM:=hN2 _ hZ1.ne rfl
  have hqp:q-p<0:=by linarith
  refine main hqp.ne hM (div_nonneg_of_nonpos hZ1.le (mul_neg_of_pos_of_neg hM hqp).le)
   (div_nonneg_of_nonpos hZ2.le (mul_neg_of_pos_of_neg hM hqp).le)
   (div_nonneg_of_nonpos (by linarith) hqp.le) ?_
  rw[div_le_one_of_neg hqp];linarith
 ·exact absurd rfl h
theorem weCEO {a b x y:E3} (hp:vol3 a b x<0) (hq:0< vol3 a b y)
  (hs7:∀t:ℝ,0≤ t→ t≤1→0< vol3 (x+t•(y-x)) b (cr32 a b) ∧
   0< vol3 a (x+t•(y-x)) (cr32 a b)):weC a b x y=1:=by
 have hqp:0< vol3 a b y-vol3 a b x:=by linarith
 have e:=sePE hqp.ne' x y
 have ht0:0≤-vol3 a b x/(vol3 a b y-vol3 a b x):=div_nonneg (by linarith) hqp.le
 have ht1:-vol3 a b x/(vol3 a b y-vol3 a b x)≤1:=by rw [div_le_one hqp];linarith
 obtain ⟨h1,h2⟩:=hs7 _ ht0 ht1
 unfold weC
 rw[if_pos ⟨hp,hq,by rw [e,vo3SL];exact mulPos hqp h1,
  by rw [e,vo3SM];exact mulPos hqp h2⟩]
theorem weCEN {a b x y:E3} (hp:0< vol3 a b x) (hq:vol3 a b y<0)
  (hs7:∀t:ℝ,0≤ t→ t≤1→0< vol3 (x+t•(y-x)) b (cr32 a b) ∧
   0< vol3 a (x+t•(y-x)) (cr32 a b)):weC a b x y=-1:=by
 have hqp:vol3 a b y-vol3 a b x<0:=by linarith
 have e:=sePE hqp.ne x y
 have ht0:0≤-vol3 a b x/(vol3 a b y-vol3 a b x):=
  div_nonneg_of_nonpos (by linarith) hqp.le
 have ht1:-vol3 a b x/(vol3 a b y-vol3 a b x)≤1:=by
  rw[div_le_one_of_neg hqp];linarith
 obtain ⟨h1,h2⟩:=hs7 _ ht0 ht1
 unfold weC
 rw[if_neg (fun h=>by linarith [h.1]),if_pos ⟨hq,hp,
  by rw [e,vo3SL];exact mul_neg_of_neg_of_pos hqp h1,
  by rw [e,vo3SM];exact mul_neg_of_neg_of_pos hqp h2⟩]
open MeasureTheory in
theorem exAP {U:Set E3} (hU:IsOpen U) (hne:U.Nonempty)
  (Ns:Finset E3):∃x∈U,∀n∈Ns,n≠0→ inner ℝ n x≠0:=by
 by_contra hcon
 push_neg at hcon
 have hn11:∀n∈Ns,n≠0→ volume {x:E3 | inner ℝ n x=0}=0:=by
  intro n _ hn
  have hk5:{x:E3 | inner ℝ n x=0}=(LinearMap.ker (innerₛₗ ℝ n):Set E3):=by
   ext x;simp
  rw[hk5]
  apply Measure.addHaar_submodule
  intro ht8
  have:n∈LinearMap.ker (innerₛₗ ℝ n):=by rw [ht8];trivial
  simp at this
  exact hn this
 have hsub:U⊆⋃ n∈Ns.filter (·≠0),{x:E3 | inner ℝ n x=0}:=by
  intro x hx
  obtain ⟨n,hn,hn0,hx0⟩:=hcon x hx
  simp only[Set.mem_iUnion,Set.mem_setOf_eq,mem_filter]
  exact ⟨n,⟨hn,hn0⟩,hx0⟩
 have h0:volume (⋃ n∈Ns.filter (·≠0),{x:E3 | inner ℝ n x=0})=0:=by
  refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) (zero_le)
  rw[sum_eq_zero]
  intro n hn
  rw[mem_filter] at hn
  exact hn11 n hn.1 hn.2
 have hp8:=hU.measure_pos volume hne
 exact hp8.ne' (measure_mono_null hsub h0)
end
end FanCrossing
end E99.SecondOrder
end
section
/-
Every declaration of this file is copied, with the changes named below, from
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean and Erdos99Proof/Core02.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: cut down (with part A: 395 declarations); converted from Lean 4.35.0-rc2 with the module
system to Lean 4.33.1 without it; namespace, module name and import lines changed. The comment
below the first lines of the file gives the details.
-/
/-
# Erdős Problem 99: Stewart's stress sign theorem and second-order extension lemma, part B

Assembled by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

Every declaration of this file is the work of Naveen Stewart. The declarations of this file and
of SkeletonSecondOrderA.lean, 395 together, are copied from his Lean development
Erdos-99-Partial (repository Naveen18888/Erdos-99-Partial, commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0), files Erdos99Proof/Core01.lean
and Erdos99Proof/Core02.lean. They are the 391 declarations of these files that the proof term
of the theorem `secondOrder_extension` (Core02.lean, line 6001) depends on and four lemmas
proved by `rfl` that the proofs use through `simp`. The changes made to the text are
listed at the head of part A. No statement and no proof was changed.
-/
namespace E99.SecondOrder
section FanIntegration
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma cr3AR (a b c:E3):cr32 a (b+c)=cr32 a b+cr32 a c:=by
 ext k;fin_cases k<;>simp [cr32]<;>ring
lemma cr3SR (a b:E3) (r:ℝ):cr32 a (r•b)=r•cr32 a b:=by
 ext k;fin_cases k<;>simp [cr32]<;>ring
lemma cr3ZR (a:E3):cr32 a 0=0:=by
 ext k;fin_cases k<;>simp [cr32]
lemma cr3S (a:E3):cr32 a a=0:=by
 ext k;fin_cases k<;>simp [cr32]<;>ring
lemma cr3SR2 (a:E3) (s:Finset ι) (c:ι→ℝ) (v:ι→ E3):
  cr32 a (∑j∈s,c j•v j)=∑j∈s,c j•cr32 a (v j):=by
 induction s using Finset.induction_on with
 | empty=>simp [cr3ZR]
 | insert k s hk ih =>
  rw[sum_insert hk,sum_insert hk,cr3AR,cr3SR,ih]
lemma cr3SL (a:E3) (s:Finset ι) (c:ι→ℝ) (v:ι→ E3):
  cr32 (∑j∈s,c j•v j) a=∑j∈s,c j•cr32 (v j) a:=by
 rw[cr3S2,cr3SR2,←sum_neg_distrib]
 refine sum_congr rfl fun j _=>?_
 rw[cr3S2 a (v j),smul_neg]
variable (S:Finset ι) (u:ι→ E3) (W:ι→ι→ℝ) (d:E3)
def faP (x:E3):E3:=
 ∑i∈S,∑j∈S,if inC32 (u i) (u j) d x then
  (-(1/2)*W i j*sgnR (vol3 (u i) (u j) d))•cr32 (u i) (u j) else 0
def GeP2 (x:E3):Prop:=
 (∀i∈S,∀j∈S,cr32 (u i) (u j)≠0→ vol3 (u i) (u j) x≠0) ∧
  ∀i∈S,vol3 (u i) x d≠0
def GeP (x y:E3):Prop:=
 GeP2 S u d x∧GeP2 S u d y∧(∀i∈S,vol3 x y (u i)≠0)∧vol3 x y d≠0
variable {S u W d}
lemma itSIS (P Q:Prop) [Decidable P] [Decidable Q] (v:E3):
  ((if P then v else 0)-if Q then v else 0) =
   ((if P then (1:ℝ) else 0)-if Q then 1 else 0)•v:=by
 split_ifs<;>simp
theorem faPS2 (hd:∀i∈S,∀j∈S,cr32 (u i) (u j)≠0→ vol3 (u i) (u j) d≠0)
  (hWs:∀i j,W i j=W j i) (hk5:∀i∈S,∑j∈S,W i j•u j=0) {x y:E3}
  (hxy:GeP S u d x y):
  faP S u W d y-faP S u W d x =
   ∑i∈S,∑j∈S,(-(1/2)*W i j*weC (u i) (u j) x y)•cr32 (u i) (u j):=by
 obtain ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩,hxyu,hxyd⟩:=hxy
 have ht5:∀i∈S,∀j∈S,
   ((if inC32 (u i) (u j) d y then
    (-(1/2)*W i j*sgnR (vol3 (u i) (u j) d))•cr32 (u i) (u j) else 0) -
   if inC32 (u i) (u j) d x then
    (-(1/2)*W i j*sgnR (vol3 (u i) (u j) d))•cr32 (u i) (u j) else 0) =
   (-(1/2)*W i j*weC (u i) (u j) x y)•cr32 (u i) (u j) +
   (-(1/2)*weC (u j) d x y)•(W i j•cr32 (u i) (u j)) +
   (-(1/2)*weC d (u i) x y)•(W i j•cr32 (u i) (u j)):=by
  intro i hi j hj
  rw[itSIS]
  by_cases hN:cr32 (u i) (u j)=0
  ·simp [hN]
  have hD:=hd i hi j hj hN
  have swap:∀z,vol3 z (u j) d=-vol3 (u j) z d:=fun z=>by unfold vol3;ring
  have step:=inC3S (x:=x) (y:=y) hD
   (by rw [swap];exact neg_ne_zero.2 (hx2 j hj)) (hx2 i hi) (hx1 i hi j hj hN)
   (by rw [swap];exact neg_ne_zero.2 (hy2 j hj)) (hy2 i hi) (hy1 i hi j hj hN)
   (hxyu i hi) (hxyu j hj) hxyd
  rw[step,smul_smul]
  have hs:=sgRMS (vol3 (u i) (u j) d)
  simp only[smul_smul,←add_smul]
  congr 1
  linear_combination (-(1/2)*W i j*(weC (u i) (u j) x y +
   weC (u j) d x y+weC d (u i) x y))*hs
 unfold faP
 rw[←sum_sub_distrib]
 simp_rw[←sum_sub_distrib]
 rw[sum_congr rfl fun i hi=>sum_congr rfl fun j hj=>ht5 i hi j hj]
 simp only[sum_add_distrib]
 have h3:∑i∈S,∑j∈S,
   (-(1/2)*weC d (u i) x y)•(W i j•cr32 (u i) (u j))=0:=by
  refine sum_eq_zero fun i hi=>?_
  rw[←Finset.smul_sum,←cr3SR2,hk5 i hi,cr3ZR,smul_zero]
 have h2:∑i∈S,∑j∈S,
   (-(1/2)*weC (u j) d x y)•(W i j•cr32 (u i) (u j))=0:=by
  rw[sum_comm]
  refine sum_eq_zero fun j hj=>?_
  rw[←Finset.smul_sum]
  have:∑i∈S,W i j•cr32 (u i) (u j)=cr32 (∑i∈S,W j i•u i) (u j):=by
   rw[cr3SL]
   exact sum_congr rfl fun i _=>by rw [hWs]
  rw[this,hk5 j hj,cr3S2,cr3ZR,neg_zero,smul_zero]
 rw[h2,h3,add_zero,add_zero]
end
end FanIntegration
section FanCones
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*} {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
lemma cr3ZL (a:E3):cr32 0 a=0:=by
 ext k;fin_cases k<;>simp [cr32]
lemma cr3C3 (a b:E3):
  cr32 (cr32 a b) a=(inner ℝ a a)•b-(inner ℝ a b)•a:=by
 rw[inEC a a,inEC a b]
 ext k;fin_cases k<;>simp [cr32]<;>ring
lemma vo3NZ {a b c:E3} (h:LinearIndependent ℝ ![a,b,c]):
  vol3 a b c≠0:=by
 intro h0
 have hab:cr32 a b=0:=eqZOI2 h
  (by rw [ipComm,inC3L]) (by rw [ipComm,inC3R])
  (by rw [ipComm,inC3,h0])
 have ha:a≠0:=by simpa using h.ne_zero 0
 have key:=cr3C3 a b
 rw[hab,cr3ZL] at key
 rw[Fintype.linearIndependent_iff] at h
 have h1:=h ![-(inner ℝ a b),inner ℝ a a,0] (by
  simp only[Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,zero_smul,add_zero,neg_smul]
  rw[key];abel) 1
 simp only[Matrix.cons_val_one] at h1
 exact ha (inner_self_eq_zero.1 h1)
lemma coV3L (b c:E3):Continuous fun z=>vol3 z b c:=by
 have:(fun z=>vol3 z b c)=fun z=>inner ℝ (cr32 b c) z:=by
  funext z;rw [inC3];unfold vol3;ring
 rw[this];exact continuous_const.inner continuous_id
lemma coV3M (a c:E3):Continuous fun z=>vol3 a z c:=by
 have:(fun z=>vol3 a z c)=fun z=>inner ℝ (cr32 c a) z:=by
  funext z;rw [inC3];unfold vol3;ring
 rw[this];exact continuous_const.inner continuous_id
lemma coV3R (a b:E3):Continuous fun z=>vol3 a b z:=by
 have:(fun z=>vol3 a b z)=fun z=>inner ℝ (cr32 a b) z:=by
  funext z;rw [inC3]
 rw[this];exact continuous_const.inner continuous_id
lemma suT {M:Type*} [AddCommMonoid M] (f:ι→ M) {a b c:ι} (hab:a≠b)
  (hac:a≠c) (hbc:b≠c):∑k∈({a,b,c}:Finset ι),f k=f a+f b+f c:=by
 rw[sum_insert (by simp [hab,hac]),sum_insert (by simp [hbc]),
  sum_singleton,add_assoc]
lemma SF.exT (hf2:SF S u T) {τ:Finset ι} (hτ:τ∈T)
  {i j:ι} (hi:i∈τ) (hj:j∈τ) (hij:i≠j):
  ∃a,a≠i∧a≠j∧τ={i,j,a}:=by
 have hj':j∈τ.erase i:=mem_erase.2 ⟨hij.symm,hj⟩
 have h1:((τ.erase i).erase j).card=1:=by
  rw[Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi,hf2.card τ hτ]
 obtain ⟨a,ha⟩:=Finset.card_eq_one.1 h1
 have haτ:a∈(τ.erase i).erase j:=by rw [ha];simp
 simp only[mem_erase] at haτ
 refine ⟨a,haτ.2.1,haτ.1,?_⟩
 rw[←Finset.insert_erase hi,←Finset.insert_erase hj',ha]
lemma SF.exTO (hf2:SF S u T) {τ:Finset ι}
  (hτ:τ∈T) {k:ι} (hk:k∈τ):
  ∃p q,p≠k∧q≠k∧p≠q∧τ={k,p,q}:=by
 have h1:(τ.erase k).card=2:=by rw [Finset.card_erase_of_mem hk,hf2.card τ hτ]
 obtain ⟨p,q,hpq,he⟩:=Finset.card_eq_two.1 h1
 have hp:p∈τ.erase k:=by rw [he];simp
 have hq:q∈τ.erase k:=by rw [he];simp
 refine ⟨p,q,(mem_erase.1 hp).1,(mem_erase.1 hq).1,hpq,?_⟩
 rw[←Finset.insert_erase hk,he]
lemma SF.vo3NZ2 (hf2:SF S u T) {a b c:ι} (hab:a≠b)
  (hac:a≠c) (hbc:b≠c) (hτ:({a,b,c}:Finset ι)∈T):
  vol3 (u a) (u b) (u c)≠0:=
 vo3NZ (hf2.inT hab hac hbc hτ)
def inC (u:ι→ E3) (τ:Finset ι):Set E3:=
 {z | ∃c:ι→ℝ,(∀k∈τ,0< c k)∧z=∑k∈τ,c k•u k}
lemma inCSF (τ:Finset ι):inC u τ⊆fC u τ:=by
 rintro z ⟨c,hc,rfl⟩;exact ⟨c,fun k hk=>(hc k hk).le,rfl⟩
lemma fiCM {B C:Finset ι} (hBC:B⊆C):fC u B⊆fC u C:=by
 rintro z ⟨c,hc,rfl⟩
 refine ⟨fun m=>if m∈B then c m else 0,fun m _=>?_,(suES u hBC c).symm⟩
 dsimp only;split_ifs with h
 ·exact hc m h
 ·exact le_refl 0
lemma meFCP {i j:ι} (hij:i≠j) {α β:ℝ} (hα:0≤α) (hβ:0≤β):
  α•u i+β•u j∈fC u {i,j}:=by
 refine ⟨fun m=>if m=i then α else β,fun m _=>by dsimp only;split_ifs<;>assumption,?_⟩
 rw[sum_pair hij];simp [hij.symm]
lemma meICT2 {a b c:ι} (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  {α β γ:ℝ} (hα:0<α) (hβ:0<β) (hγ:0<γ):
  α•u a+β•u b+γ•u c∈inC u {a,b,c}:=by
 refine ⟨fun m=>if m=a then α else if m=b then β else γ,fun m hm=>?_,?_⟩
 ·dsimp only;split_ifs<;>assumption
 ·rw [suT _ hab hac hbc];simp [hab.symm,hac.symm,hbc.symm]
lemma meICT {a b c:ι} (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (hD:vol3 (u a) (u b) (u c)≠0) (z:E3):
  z∈inC u {a,b,c}↔0< vol3 z (u b) (u c)/vol3 (u a) (u b) (u c) ∧
   0< vol3 (u a) z (u c)/vol3 (u a) (u b) (u c) ∧
   0< vol3 (u a) (u b) z/vol3 (u a) (u b) (u c):=by
 constructor
 ·rintro ⟨w,hw,rfl⟩
  rw[suT _ hab hac hbc]
  have e1:vol3 (w a•u a+w b•u b+w c•u c) (u b) (u c) =
    w a*vol3 (u a) (u b) (u c):=by
   simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  have e2:vol3 (u a) (w a•u a+w b•u b+w c•u c) (u c) =
    w b*vol3 (u a) (u b) (u c):=by
   simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  have e3:vol3 (u a) (u b) (w a•u a+w b•u b+w c•u c) =
    w c*vol3 (u a) (u b) (u c):=by
   simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  rw[e1,e2,e3,mul_div_cancel_right₀ _ hD,mul_div_cancel_right₀ _ hD,
   mul_div_cancel_right₀ _ hD]
  exact ⟨hw a (by simp),hw b (by simp),hw c (by simp)⟩
 ·rintro ⟨h1,h2,h3⟩
  have hz:z=(vol3 z (u b) (u c)/vol3 (u a) (u b) (u c))•u a +
    (vol3 (u a) z (u c)/vol3 (u a) (u b) (u c))•u b +
    (vol3 (u a) (u b) z/vol3 (u a) (u b) (u c))•u c:=by
   have hc:=cr3 (u a) (u b) (u c) z
   calc
    z=(vol3 (u a) (u b) (u c))⁻¹•(vol3 (u a) (u b) (u c)•z):=by
      rw[smul_smul,inv_mul_cancel₀ hD,one_smul]
    _=_:=by
      rw[hc,smul_add,smul_add,smul_smul,smul_smul,smul_smul,div_eq_inv_mul,
       div_eq_inv_mul,div_eq_inv_mul]
  rw[hz];exact meICT2 hab hac hbc h1 h2 h3
lemma SF.isOIC (hf2:SF S u T) {τ:Finset ι}
  (hτ:τ∈T):IsOpen (inC u τ):=by
 obtain ⟨a,b,c,hab,hac,hbc,rfl⟩:=Finset.card_eq_three.1 (hf2.card _ hτ)
 have hD:=hf2.vo3NZ2 hab hac hbc hτ
 have:inC u {a,b,c}={z | 0< vol3 z (u b) (u c)/vol3 (u a) (u b) (u c)} ∩
   {z | 0< vol3 (u a) z (u c)/vol3 (u a) (u b) (u c)} ∩
   {z | 0< vol3 (u a) (u b) z/vol3 (u a) (u b) (u c)}:=by
  ext z;rw [meICT hab hac hbc hD];simp [and_assoc]
 rw[this]
 refine ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)).inter
  (isOpen_lt continuous_const ?_)
 ·exact (coV3L _ _).div_const _
 ·exact (coV3M _ _).div_const _
 ·exact (coV3R _ _).div_const _
lemma inCS {τ:Finset ι} {x y:E3} (hx:x∈inC u τ)
  (hy:y∈inC u τ) {t:ℝ} (ht0:0≤ t) (ht1:t≤1):
  x+t•(y-x)∈inC u τ:=by
 obtain ⟨c,hc,rfl⟩:=hx
 obtain ⟨c',hc',rfl⟩:=hy
 refine ⟨fun k=>(1-t)*c k+t*c' k,fun k hk=>?_,?_⟩
 ·rcases ht1.lt_or_eq with h | h
  ·have:=mulPos (sub_pos.2 h) (hc k hk)
   have:=mul_nonneg ht0 (hc' k hk).le
   dsimp only;linarith
  ·subst h;simp [hc' k hk]
 ·simp only [add_smul,mul_smul,sum_add_distrib,←Finset.smul_sum]
  module
lemma SF.coZOM (hf2:SF S u T) {σ B:Finset ι}
  (hσ:σ∈T) (hB:B⊆σ) {z:E3} (hz:z∈fC u B) (c:ι→ℝ)
  (hzc:z=∑e∈σ,c e•u e):∀e∈σ,e∉B→ c e=0:=by
 obtain ⟨w,-,hw⟩:=hz
 intro e he heB
 have:=hf2.coEZ hσ (fun m=>(if m∈B then w m else 0)-c m) (by
  simp only[sub_smul,sum_sub_distrib]
  rw[suES u hB,←hw,←hzc,sub_self]) e he
 simpa[heB] using this
lemma SF.suOI (hf2:SF S u T) {τ B:Finset ι}
  (hτ:τ∈T) {z:E3} (hz:z∈inC u τ) (hB:B⊆τ) (hzB:z∈fC u B):
  τ⊆B:=by
 obtain ⟨c,hc,hzc⟩:=hz
 intro k hk
 by_contra hkB
 have:=hf2.coZOM hτ hB hzB c hzc k hk hkB
 linarith[hc k hk]
lemma SF.noMEO (hf2:SF S u T) {τ:Finset ι}
  (hτ:τ∈T) {z:E3} (hz:z∈inC u τ) {k l:ι} (hkl:FaE T k l)
  (hz5:z∈fC u {k,l}):False:=by
 obtain ⟨hne,σ,hσ,hk,hl⟩:=hkl
 have hsub:({k,l}:Finset ι)⊆σ:=by
  intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl<;>assumption
 have hI:z∈fC u (τ∩σ):=by
  rw[←hf2.inter τ hτ σ hσ]
  exact ⟨inCSF τ hz,fiCM hsub hz5⟩
 have h1:=hf2.suOI hτ hz Finset.inter_subset_left hI
 have hτσ:τ=σ:=Finset.eq_of_subset_of_card_le (h1.trans Finset.inter_subset_right)
  (by rw [hf2.card σ hσ,hf2.card τ hτ])
 subst hτσ
 have h2:=Finset.card_le_card (hf2.suOI hτ hz hsub hz5)
 rw[hf2.card τ hτ] at h2
 have:=Finset.card_le_two (a:=k) (b:=l)
 omega
lemma SF.edMNM (hf2:SF S u T) {i j k l:ι}
  (hij:FaE T i j) (hkl:FaE T k l) (hne:({k,l}:Finset ι)≠{i,j}):
  u i+u j∉fC u {k,l}:=by
 intro hm
 obtain ⟨hij',ρ,hρ,hiρ,hjρ⟩:=hij
 obtain ⟨hkl',σ,hσ,hkσ,hlσ⟩:=hkl
 have hsub:({k,l}:Finset ι)⊆σ:=by
  intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl<;>assumption
 have hr6:∀τ:Finset ι,i∈τ→ j∈τ →
   u i+u j=∑e∈τ,((if e=i then (1:ℝ) else 0)+if e=j then 1 else 0)•u e:=by
  intro τ hi hj
  simp only[add_smul,sum_add_distrib]
  rw[suIS u hi,suIS u hj]
 have hmρ:u i+u j∈fC u ρ:=
  ⟨_,fun e _=>by split_ifs<;>norm_num,hr6 ρ hiρ hjρ⟩
 have hI:u i+u j∈fC u (ρ∩σ):=by
  rw[←hf2.inter ρ hρ σ hσ];exact ⟨hmρ,fiCM hsub hm⟩
 have hiσ:i∈σ:=by
  by_contra h
  have:=hf2.coZOM hρ Finset.inter_subset_left hI _ (hr6 ρ hiρ hjρ) i hiρ
   (fun h'=> h (Finset.mem_inter.1 h').2)
  simp[hij'] at this
 have hjσ:j∈σ:=by
  by_contra h
  have:=hf2.coZOM hρ Finset.inter_subset_left hI _ (hr6 ρ hiρ hjρ) j hjρ
   (fun h'=> h (Finset.mem_inter.1 h').2)
  simp[hij'.symm] at this
 have hi:i∈({k,l}:Finset ι):=by
  by_contra h
  have:=hf2.coZOM hσ hsub hm _ (hr6 σ hiσ hjσ) i hiσ h
  simp[hij'] at this
 have hj:j∈({k,l}:Finset ι):=by
  by_contra h
  have:=hf2.coZOM hσ hsub hm _ (hr6 σ hiσ hjσ) j hjσ h
  simp[hij'.symm] at this
 apply hne
 symm
 refine Finset.eq_of_subset_of_card_le ?_ ?_
 ·intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl<;>assumption
 ·rw [Finset.card_pair hij'];exact Finset.card_le_two
lemma SF.opS (hf2:SF S u T) {i j a b:ι}
  (hij:i≠j) (hai:a≠i) (haj:a≠j) (hbi:b≠i) (hbj:b≠j) (hab:a≠b)
  (hτ:({i,j,a}:Finset ι)∈T) (hτ':({i,j,b}:Finset ι)∈T):
  vol3 (u i) (u j) (u a)*vol3 (u i) (u j) (u b)<0:=by
 have hPa:=hf2.vo3NZ2 hij hai.symm haj.symm hτ
 have hPb:=hf2.vo3NZ2 hij hbi.symm hbj.symm hτ'
 by_contra hcon
 push_neg at hcon
 have hp10:0< vol3 (u i) (u j) (u a)*vol3 (u i) (u j) (u b):=
  lt_of_le_of_ne hcon (mul_ne_zero hPa hPb).symm
 set Pb:=vol3 (u i) (u j) (u b)
 set α:=vol3 (u a) (u j) (u b)/Pb
 set β:=vol3 (u i) (u a) (u b)/Pb
 set γ:=vol3 (u i) (u j) (u a)/Pb
 have hγ:0<γ:=by
  have:γ=vol3 (u i) (u j) (u a)*Pb/Pb^2:=by
   simp only[γ];field_simp
  rw[this];exact div_pos hp10 (by positivity)
 have hua:u a=α•u i+β•u j+γ•u b:=by
  have hc:=cr3 (u i) (u j) (u b) (u a)
  calc
   u a=Pb⁻¹•(Pb•u a):=by rw [smul_smul,inv_mul_cancel₀ hPb,one_smul]
   _=_:=by
     rw[hc,smul_add,smul_add,smul_smul,smul_smul,smul_smul]
     simp only[α,β,γ,div_eq_inv_mul]
 set ε:=1/(1+|α|+|β|)
 have hd5:0<1+|α|+|β|:=by positivity
 have hε:0<ε:=by positivity
 have hεα:0<1+ε*α:=by
  have:ε*|α|<1:=by
   rw[div_mul_eq_mul_div,one_mul,div_lt_one hd5];linarith [abs_nonneg β]
  nlinarith[neg_abs_le α,abs_nonneg α]
 have hεβ:0<1+ε*β:=by
  have:ε*|β|<1:=by
   rw[div_mul_eq_mul_div,one_mul,div_lt_one hd5];linarith [abs_nonneg α]
  nlinarith[neg_abs_le β,abs_nonneg β]
 set w:=(1:ℝ)•u i+(1:ℝ)•u j+ε•u a
 have hw:w∈inC u {i,j,a}:=
  meICT2 hij hai.symm haj.symm one_pos one_pos hε
 have hw':w∈inC u {i,j,b}:=by
  have:w=(1+ε*α)•u i+(1+ε*β)•u j+(ε*γ)•u b:=by
   simp only[w,hua];module
  rw[this];exact meICT2 hij hbi.symm hbj.symm hεα hεβ (mulPos hε hγ)
 have hI:w∈fC u ({i,j,a}∩{i,j,b}):=by
  rw[←hf2.inter _ hτ _ hτ']
  exact ⟨inCSF _ hw,inCSF _ hw'⟩
 have hsub:=hf2.suOI hτ hw Finset.inter_subset_left hI
 have:a∈({i,j,b}:Finset ι):=(Finset.mem_inter.1 (hsub (by simp))).2
 simp only[Finset.mem_insert,Finset.mem_singleton] at this
 rcases this with h | h | h
 ·exact hai h
 ·exact haj h
 ·exact hab h
end
end FanCones
section FanGradientExists
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*} {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)} {W:ι→ι→ℝ}
 {d:E3}
lemma vo3EI2 (a z c:E3):vol3 a z c=inner ℝ (cr32 c a) z:=by
 rw[inC3];unfold vol3;ring
lemma exGPP (hdS:∀i∈S,cr32 d (u i)≠0) (hS1:S.Nonempty) {U:Set E3}
  (hU:IsOpen U) (hne:U.Nonempty) (xs:Finset E3) (hxs:∀x∈xs,GeP2 S u d x):
  ∃y∈U,GeP2 S u d y∧∀x∈xs,GeP S u d x y:=by
 obtain ⟨y,hyU,hy⟩:=exAP hU hne
  ((S ×ˢ S).image (fun p=>cr32 (u p.1) (u p.2))∪S.image (fun i=>cr32 d (u i)) ∪
   (xs ×ˢ S).image (fun p=>cr32 (u p.2) p.1)∪xs.image (fun x=>cr32 d x))
 have hgy:GeP2 S u d y:=by
  refine ⟨fun i hi j hj hN=>?_,fun i hi=>?_⟩
  ·rw [vo3EI]
   exact hy _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (mem_image_of_mem (fun p:ι×ι=>cr32 (u p.1) (u p.2))
     (show (i,j)∈S ×ˢ S from mem_product.2 ⟨hi,hj⟩))))) hN
  ·rw [vo3EI2]
   exact hy _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (mem_image_of_mem (fun i=>cr32 d (u i)) hi)))) (hdS i hi)
 refine ⟨y,hyU,hgy,fun x hx=>⟨hxs x hx,hgy,fun i hi=>?_,?_⟩⟩
 ·have e:vol3 x y (u i)=inner ℝ (cr32 (u i) x) y:=by
   rw[inC3];unfold vol3;ring
  rw[e]
  refine hy _ (Finset.mem_union_left _ (Finset.mem_union_right _
   (mem_image_of_mem (fun p:E3×ι=>cr32 (u p.2) p.1)
    (show (x,i)∈xs ×ˢ S from mem_product.2 ⟨hx,hi⟩)))) ?_
  intro h0
  apply (hxs x hx).2 i hi
  rw[vo3EI,h0,inner_zero_left]
 ·have e:vol3 x y d=inner ℝ (cr32 d x) y:=by rw [inC3];unfold vol3;ring
  rw[e]
  refine hy _ (Finset.mem_union_right _ (mem_image_of_mem (fun x=>cr32 d x) hx)) ?_
  intro h0
  obtain ⟨i0,hi0⟩:=hS1
  apply (hxs x hx).2 i0 hi0
  have:vol3 (u i0) x d=-inner ℝ (cr32 d x) (u i0):=by
   rw[inC3];unfold vol3;ring
  rw[this,h0,inner_zero_left,neg_zero]
lemma faPEO
  (hd:∀i∈S,∀j∈S,cr32 (u i) (u j)≠0→ vol3 (u i) (u j) d≠0)
  (hWs:∀i j,W i j=W j i) (hk5:∀i∈S,∑j∈S,W i j•u j=0) {x y:E3}
  (hxy:GeP S u d x y)
  (hno:∀i∈S,∀j∈S,i≠j→ W i j≠0→∀t:ℝ,0≤ t→ t≤1 →
   x+t•(y-x)∉fC u {i,j}):
  faP S u W d y=faP S u W d x:=by
 rw[←sub_eq_zero,faPS2 hd hWs hk5 hxy]
 refine sum_eq_zero fun i hi=>sum_eq_zero fun j hj=>?_
 by_cases hij:i=j
 ·subst hij;rw [cr3S,smul_zero]
 by_cases hW:W i j=0
 ·simp [hW]
 have:weC (u i) (u j) x y=0:=by
  by_contra h
  obtain ⟨t,ht0,ht1,α,β,hα,hβ,he⟩:=weCNZ h
  exact hno i hi j hj hij hW t ht0 ht1 (by rw [he];exact meFCP hij hα hβ)
 simp[this]
lemma doSS {M:Type*} [AddCommMonoid M] (S:Finset ι) {i j:ι} (hi:i∈S)
  (hj:j∈S) (A:M):∑i'∈S,∑j'∈S,(if i'=i∧j'=j then A else 0)=A:=by
 rw[sum_eq_single i,sum_eq_single j]
 ·simp
 ·intro b _ hb;simp [hb]
 ·intro h;exact absurd hj h
 ·intro b _ hb;simp [hb]
 ·intro h;exact absurd hi h
lemma paNO {i j i' j':ι} (hij:i'≠j') (h1:¬(i'=i∧j'=j))
  (h2:¬(i'=j∧j'=i)):({i',j'}:Finset ι)≠{i,j}:=by
 intro heq
 have hi':i'∈({i,j}:Finset ι):=heq ▸ (by simp)
 have hj':j'∈({i,j}:Finset ι):=heq ▸ (by simp)
 simp only[Finset.mem_insert,Finset.mem_singleton] at hi' hj'
 rcases hi' with rfl | rfl<;>rcases hj' with rfl | rfl<;>tauto
lemma diASL (c v:E3) {r:ℝ} (hr:0< r):
  dist (c+(r/(2*(‖v‖+1)))•v) c< r:=by
 rw[distN,add_sub_cancel_left,norm_smul,
  Real.norm_of_nonneg (by positivity)]
 rw[div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
 nlinarith[normNN v]
theorem faGE (hf2:SF S u T) (hu5:∀i∈S,∃τ∈T,i∈τ)
  (hWs:∀i j,W i j=W j i)
  (hs30:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (hk5:∀i∈S,∑j∈S,W i j•u j=0):
  ∃g:Finset ι→ E3,FaG T u W g:=by
 obtain ⟨τ0,hτ0,-⟩:=hf2.complete 0
 have hS1:S.Nonempty:=by
  obtain ⟨a,b,c,-,-,-,he⟩:=Finset.card_eq_three.1 (hf2.card _ hτ0)
  exact ⟨a,hf2.subset _ hτ0 (by rw [he];simp)⟩
 obtain ⟨d,-,hd0⟩:=exAP isOpen_univ Set.univ_nonempty
  ((S ×ˢ S).image fun p=>cr32 (u p.1) (u p.2))
 have hd:∀i∈S,∀j∈S,cr32 (u i) (u j)≠0→ vol3 (u i) (u j) d≠0:=
  fun i hi j hj hN=>by
   rw[vo3EI]
   exact hd0 _ (mem_image_of_mem (fun p:ι×ι=>cr32 (u p.1) (u p.2))
    (show (i,j)∈S ×ˢ S from mem_product.2 ⟨hi,hj⟩)) hN
 have hdS:∀i∈S,cr32 d (u i)≠0:=by
  intro i hi h0
  obtain ⟨τ,hτ,hiτ⟩:=hu5 i hi
  obtain ⟨p,q,hpi,hqi,hpq,rfl⟩:=hf2.exTO hτ hiτ
  have hD:=hf2.vo3NZ2 hpi.symm hqi.symm hpq hτ
  have hp:p∈S:=hf2.subset _ hτ (by simp)
  apply hd i hi p hp (cr3NZ hD)
  have:vol3 (u i) (u p) d=inner ℝ (cr32 d (u i)) (u p):=by
   rw[inC3];unfold vol3;ring
  rw[this,h0,inner_zero_left]
 have hex:∀τ∈T,∃x∈inC u τ,GeP2 S u d x:=by
  intro τ hτ
  have hne:(inC u τ).Nonempty:=by
   obtain ⟨a,b,c,hab,hac,hbc,rfl⟩:=Finset.card_eq_three.1 (hf2.card _ hτ)
   exact ⟨_,meICT2 (u:=u) hab hac hbc one_pos one_pos one_pos⟩
  obtain ⟨x,hx,hgx,-⟩:=exGPP hdS hS1 (hf2.isOIC hτ) hne ∅
   (by simp)
  exact ⟨x,hx,hgx⟩
 choose! xτ hxτ hgxτ using hex
 have hc19:∀τ∈T,∀x∈inC u τ,GeP2 S u d x →
   faP S u W d x=faP S u W d (xτ τ):=by
  intro τ hτ x hx hgx
  obtain ⟨y,hy,-,hp3⟩:=exGPP hdS hS1 (hf2.isOIC hτ) ⟨x,hx⟩
   {x,xτ τ} (by
    intro z hz
    simp only[Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hgx,hgxτ τ hτ])
  have key:∀z∈inC u τ,GeP S u d z y→ faP S u W d y=faP S u W d z:=by
   intro z hz hzy
   refine faPEO hd hWs hk5 hzy fun i hi j hj hij hW t ht0 ht1 hm5=>?_
   exact hf2.noMEO hτ (inCS hz hy ht0 ht1)
    (hs30 i hi j hj hij hW) hm5
  rw[←key x hx (hp3 x (by simp)),key (xτ τ) (hxτ τ hτ) (hp3 _ (by simp))]
 refine ⟨fun τ=>faP S u W d (xτ τ),⟨?_,?_⟩⟩
 ·
  intro τ hτ τ' hτ' k hk hk'
  set P:=(S ×ˢ S).filter fun p:ι×ι=> p.1≠p.2∧W p.1 p.2≠0∧p.1≠k∧p.2≠k
  have hQ:IsClosed (⋃ p∈P,fC u {p.1,p.2}):=
   isClosed_biUnion_finset fun p _=>isCFC u _
  have hkQ:u k∉⋃ p∈P,fC u {p.1,p.2}:=by
   simp only[Set.mem_iUnion,not_exists]
   intro p hp hm5
   rw[mem_filter,mem_product] at hp
   obtain ⟨⟨h1,h2⟩,hne,hW,hk1,hk2⟩:=hp
   obtain ⟨-,σ,hσ,hp1,hp2⟩:=hs30 _ h1 _ h2 hne hW
   refine hf2.raNMF ⟨τ,hτ,hk⟩ hσ (B:={p.1,p.2}) ?_ ?_ hm5
   ·intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl<;>assumption
   ·simp [Ne.symm hk1,Ne.symm hk2]
  obtain ⟨r,hr,hb4⟩:=Metric.isOpen_iff.1 hQ.isOpen_compl (u k) hkQ
  have hni1:∀σ∈T,k∈σ→(inC u σ∩Metric.ball (u k) r).Nonempty:=by
   intro σ hσ hkσ
   obtain ⟨p,q,hpk,hqk,hpq,rfl⟩:=hf2.exTO hσ hkσ
   set ε:=r/(2*(‖u p+u q‖+1))
   have hε:0<ε:=by positivity
   refine ⟨(1:ℝ)•u k+ε•u p+ε•u q,
    meICT2 hpk.symm hqk.symm hpq one_pos hε hε,?_⟩
   have:(1:ℝ)•u k+ε•u p+ε•u q=u k+ε•(u p+u q):=by module
   rw[Metric.mem_ball,this]
   exact diASL _ _ hr
  obtain ⟨x,⟨hx,hxb⟩,hgx,-⟩:=exGPP hdS hS1
   ((hf2.isOIC hτ).inter Metric.isOpen_ball) (hni1 τ hτ hk) ∅ (by simp)
  obtain ⟨y,⟨hy,hyb⟩,-,hp3⟩:=exGPP hdS hS1
   ((hf2.isOIC hτ').inter Metric.isOpen_ball) (hni1 τ' hτ' hk') {x}
   (by simpa using hgx)
  have hxy:=hp3 x (Finset.mem_singleton_self x)
  show inner ℝ (u k) (faP S u W d (xτ τ))=inner ℝ (u k) (faP S u W d (xτ τ'))
  rw[←hc19 τ hτ x hx hgx,←hc19 τ' hτ' y hy hxy.2.1,eq_comm,←sub_eq_zero,
   ←ipSubR,
   faPS2 hd hWs hk5 hxy,inner_sum]
  refine sum_eq_zero fun i hi=>?_
  rw[inner_sum]
  refine sum_eq_zero fun j hj=>?_
  rw[ipSmR]
  by_cases hik:i=k
  ·subst hik;rw [ipComm,inC3L,mul_zero]
  by_cases hjk:j=k
  ·subst hjk;rw [ipComm,inC3R,mul_zero]
  by_cases hij:i=j
  ·subst hij;rw [cr3S,inner_zero_right,mul_zero]
  by_cases hW:W i j=0
  ·simp [hW]
  have:weC (u i) (u j) x y=0:=by
   by_contra h
   obtain ⟨t,ht0,ht1,α,β,hα,hβ,he⟩:=weCNZ h
   have hm5:x+t•(y-x)∈Metric.ball (u k) r:=
    (convex_ball (u k) r).add_smul_sub_mem hxb hyb ⟨ht0,ht1⟩
   apply hb4 hm5
   simp only[Set.mem_iUnion]
   exact ⟨(i,j),mem_filter.2 ⟨mem_product.2 ⟨hi,hj⟩,hij,hW,hik,hjk⟩,
    by rw [he];exact meFCP hij hα hβ⟩
  simp[this]
 ·
  intro τ hτ τ' hτ' hne i hi j hj hij hi' hj' b hb hbi hbj
  obtain ⟨a,hai,haj,rfl⟩:=hf2.exT hτ hi hj hij
  obtain ⟨b',hb'i,hb'j,rfl⟩:=hf2.exT hτ' hi' hj' hij
  have hbb:b=b':=by
   simp only[Finset.mem_insert,Finset.mem_singleton] at hb
   rcases hb with h | h | h
   ·exact absurd h hbi
   ·exact absurd h hbj
   ·exact h
  subst hbb
  have hab:a≠b:=fun h=>hne (by rw [h])
  have hiS:i∈S:=hf2.subset _ hτ (by simp)
  have hjS:j∈S:=hf2.subset _ hτ (by simp)
  have hPa:=hf2.vo3NZ2 hij hai.symm haj.symm hτ
  have hPb:=hf2.vo3NZ2 hij hbi.symm hbj.symm hτ'
  have ho2:=hf2.opS hij hai haj hbi hbj hab hτ hτ'
  have hN:cr32 (u i) (u j)≠0:=cr3NZ hPa
  have hN2:0< vol3 (u i) (u j) (cr32 (u i) (u j)):=vo3CP hN
  have hN'pos:0< vol3 (u j) (u i) (cr32 (u j) (u i)):=
   vo3CP (by rw [cr3S2];exact neg_ne_zero.2 hN)
  set P:=(S ×ˢ S).filter fun p:ι×ι =>
   p.1≠p.2∧W p.1 p.2≠0∧({p.1,p.2}:Finset ι)≠{i,j}
  have hQ:IsClosed (⋃ p∈P,fC u {p.1,p.2}):=
   isClosed_biUnion_finset fun p _=>isCFC u _
  have hmQ:u i+u j∉⋃ p∈P,fC u {p.1,p.2}:=by
   simp only[Set.mem_iUnion,not_exists]
   intro p hp hm5
   rw[mem_filter,mem_product] at hp
   obtain ⟨⟨h1,h2⟩,hne',hW,hp3⟩:=hp
   exact hf2.edMNM ⟨hij,_,hτ,by simp,by simp⟩ (hs30 _ h1 _ h2 hne' hW)
    hp3 hm5
  set O:=(⋃ p∈P,fC u {p.1,p.2})ᶜ ∩
   {w | 0< vol3 w (u j) (cr32 (u i) (u j))}∩{w | 0< vol3 (u i) w (cr32 (u i) (u j))} ∩
   {w | 0< vol3 w (u i) (cr32 (u j) (u i))}∩{w | 0< vol3 (u j) w (cr32 (u j) (u i))}
  have hO:IsOpen O:=
   (((hQ.isOpen_compl.inter (isOpen_lt continuous_const (coV3L _ _))).inter
    (isOpen_lt continuous_const (coV3M _ _))).inter
    (isOpen_lt continuous_const (coV3L _ _))).inter
    (isOpen_lt continuous_const (coV3M _ _))
  have hmO:u i+u j∈O:=by
   refine ⟨⟨⟨⟨hmQ,?_⟩,?_⟩,?_⟩,?_⟩
   ·show 0< vol3 (u i+u j) (u j) (cr32 (u i) (u j))
    have:vol3 (u i+u j) (u j) (cr32 (u i) (u j)) =
      vol3 (u i) (u j) (cr32 (u i) (u j)):=by
     simp only[vol3,PiLp.add_apply];ring
    rw[this];exact hN2
   ·show 0< vol3 (u i) (u i+u j) (cr32 (u i) (u j))
    have:vol3 (u i) (u i+u j) (cr32 (u i) (u j)) =
      vol3 (u i) (u j) (cr32 (u i) (u j)):=by
     simp only[vol3,PiLp.add_apply];ring
    rw[this];exact hN2
   ·show 0< vol3 (u i+u j) (u i) (cr32 (u j) (u i))
    have:vol3 (u i+u j) (u i) (cr32 (u j) (u i)) =
      vol3 (u j) (u i) (cr32 (u j) (u i)):=by
     simp only[vol3,PiLp.add_apply];ring
    rw[this];exact hN'pos
   ·show 0< vol3 (u j) (u i+u j) (cr32 (u j) (u i))
    have:vol3 (u j) (u i+u j) (cr32 (u j) (u i)) =
      vol3 (u j) (u i) (cr32 (u j) (u i)):=by
     simp only[vol3,PiLp.add_apply];ring
    rw[this];exact hN'pos
  obtain ⟨r,hr,hb4⟩:=Metric.isOpen_iff.1 hO _ hmO
  have hni1:∀c,c≠i→ c≠j→({i,j,c}:Finset ι)∈T →
    (inC u {i,j,c}∩Metric.ball (u i+u j) r).Nonempty:=by
   intro c hci hcj _
   set ε:=r/(2*(‖u c‖+1))
   have hε:0<ε:=by positivity
   refine ⟨(1:ℝ)•u i+(1:ℝ)•u j+ε•u c,
    meICT2 hij hci.symm hcj.symm one_pos one_pos hε,?_⟩
   have:(1:ℝ)•u i+(1:ℝ)•u j+ε•u c=(u i+u j)+ε•u c:=by module
   rw[Metric.mem_ball,this]
   exact diASL _ _ hr
  obtain ⟨x,⟨hx,hxb⟩,hgx,-⟩:=exGPP hdS hS1
   ((hf2.isOIC hτ).inter Metric.isOpen_ball) (hni1 a hai haj hτ) ∅ (by simp)
  obtain ⟨y,⟨hy,hyb⟩,-,hp3⟩:=exGPP hdS hS1
   ((hf2.isOIC hτ').inter Metric.isOpen_ball) (hni1 b hbi hbj hτ') {x}
   (by simpa using hgx)
  have hxy:=hp3 x (Finset.mem_singleton_self x)
  have hs7:∀t:ℝ,0≤ t→ t≤1→ x+t•(y-x)∈O:=fun t ht0 ht1 =>
   hb4 ((convex_ball _ r).add_smul_sub_mem hxb hyb ⟨ht0,ht1⟩)
  have hsum:faP S u W d y-faP S u W d x =
    (-(1/2)*W i j*weC (u i) (u j) x y)•cr32 (u i) (u j) +
    (-(1/2)*W j i*weC (u j) (u i) x y)•cr32 (u j) (u i):=by
   rw[faPS2 hd hWs hk5 hxy]
   rw[←doSS S hiS hjS ((-(1/2)*W i j*weC (u i) (u j) x y) •
     cr32 (u i) (u j)),
    ←doSS S hjS hiS ((-(1/2)*W j i*weC (u j) (u i) x y) •
     cr32 (u j) (u i)),←sum_add_distrib]
   refine sum_congr rfl fun i' hi'=>?_
   rw[←sum_add_distrib]
   refine sum_congr rfl fun j' hj'=>?_
   by_cases h1:i'=i∧j'=j
   ·obtain ⟨rfl,rfl⟩:=h1
    rw[if_pos ⟨rfl,rfl⟩,if_neg (fun h=>hij h.1),add_zero]
   by_cases h2:i'=j∧j'=i
   ·obtain ⟨rfl,rfl⟩:=h2
    rw[if_neg h1,if_pos ⟨rfl,rfl⟩,zero_add]
   rw[if_neg h1,if_neg h2,add_zero]
   by_cases hij':i'=j'
   ·subst hij';rw [cr3S,smul_zero]
   by_cases hW:W i' j'=0
   ·simp [hW]
   have:weC (u i') (u j') x y=0:=by
    by_contra h
    obtain ⟨t,ht0,ht1,α,β,hα,hβ,he⟩:=weCNZ h
    apply (hs7 t ht0 ht1).1.1.1.1
    simp only[Set.mem_iUnion]
    exact ⟨(i',j'),mem_filter.2 ⟨mem_product.2 ⟨hi',hj'⟩,hij',hW,
     paNO hij' h1 h2⟩,by rw [he];exact meFCP hij' hα hβ⟩
   simp[this]
  have hs8:∀t:ℝ,0≤ t→ t≤1 →
    0< vol3 (x+t•(y-x)) (u j) (cr32 (u i) (u j)) ∧
    0< vol3 (u i) (x+t•(y-x)) (cr32 (u i) (u j)):=
   fun t ht0 ht1=>⟨(hs7 t ht0 ht1).1.1.1.2,(hs7 t ht0 ht1).1.1.2⟩
  have hs9:∀t:ℝ,0≤ t→ t≤1 →
    0< vol3 (x+t•(y-x)) (u i) (cr32 (u j) (u i)) ∧
    0< vol3 (u j) (x+t•(y-x)) (cr32 (u j) (u i)):=
   fun t ht0 ht1=>⟨(hs7 t ht0 ht1).1.2,(hs7 t ht0 ht1).2⟩
  have hxs:=((meICT hij hai.symm haj.symm hPa x).1 hx).2.2
  have hys:=((meICT hij hbi.symm hbj.symm hPb y).1 hy).2.2
  have hs31:∀z,vol3 (u j) (u i) z=-vol3 (u i) (u j) z:=fun z=>by unfold vol3;ring
  show faP S u W d (xτ {i,j,b})-faP S u W d (xτ {i,j,a}) =
   (-W i j)•orC (u i) (u j) (u b)
  rw[←hc19 _ hτ x hx hgx,←hc19 _ hτ' y hy hxy.2.1,hsum,hWs j i,cr3S2 (u i) (u j)]
  rcases hPb.lt_or_gt with hPbneg | hPbpos
  ·
   have hP4:0< vol3 (u i) (u j) (u a):=by
    by_contra h;push_neg at h;nlinarith [mul_nonneg_of_nonpos_of_nonpos h hPbneg.le]
   have hx0:0< vol3 (u i) (u j) x:=by
    rcases div_pos_iff.1 hxs with h | h
    ·exact h.1
    ·exact absurd h.2 (not_lt.2 hP4.le)
   have hy0:vol3 (u i) (u j) y<0:=by
    rcases div_pos_iff.1 hys with h | h
    ·exact absurd h.2 (not_lt.2 hPbneg.le)
    ·exact h.1
   rw[weCEN hx0 hy0 hs8,
    weCEO (by rw [hs31];linarith) (by rw [hs31];linarith) hs9]
   unfold orC
   rw[if_neg (not_lt.2 hPbneg.le),cr3S2 (u i) (u j)]
   module
  ·
   have hP3:vol3 (u i) (u j) (u a)<0:=by
    by_contra h;push_neg at h;nlinarith [mul_nonneg h hPbpos.le]
   have hx0:vol3 (u i) (u j) x<0:=by
    rcases div_pos_iff.1 hxs with h | h
    ·exact absurd h.2 (not_lt.2 hP3.le)
    ·exact h.1
   have hy0:0< vol3 (u i) (u j) y:=by
    rcases div_pos_iff.1 hys with h | h
    ·exact h.1
    ·exact absurd h.2 (not_lt.2 hPbpos.le)
   rw[weCEO hx0 hy0 hs8,
    weCEN (by rw [hs31];linarith) (by rw [hs31];linarith) hs9]
   unfold orC
   rw[if_pos hPbpos]
   module
end
end FanGradientExists
section FacetFrame
open scoped BigOperators Real
noncomputable section
open Classical Real
lemma exF {a:E3} (ha:‖a‖=1):∃e1 e2:E3,
  inner ℝ e1 a=0∧inner ℝ e2 a=0 ∧
  (∀x:E3,x=inner ℝ a x•a+inner ℝ e1 x•e1+inner ℝ e2 x•e2) ∧
  (∀x y:E3,vol3 a x y=inner ℝ e1 x*inner ℝ e2 y-inner ℝ e2 x*inner ℝ e1 y):=by
 obtain ⟨n,hn0,hna,-⟩:=exOP a a
 set e:=‖n‖⁻¹•n with he_def
 have hn10:0<‖n‖:=normPos.2 hn0
 have hE:inner ℝ e e=1:=by
  rw[ipSelf,he_def,norm_smul,norm_inv,norm_norm,
   inv_mul_cancel₀ hn10.ne'];norm_num
 have hP:inner ℝ a e=0:=by
  rw[he_def,ipSmR,ipComm,hna,mul_zero]
 have hA:inner ℝ a a=1:=by rw [ipSelf,ha];norm_num
 have hP':inner ℝ e a=0:=by rw [ipComm];exact hP
 rw[inEC] at hE hP hA
 refine ⟨e,cr32 a e,hP',inC3L a e,fun x=>?_,fun x y=>?_⟩
 ·ext k
  simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,inEC]
  fin_cases k
  ·simp only [Fin.zero_eta,cr3AZ,cr3AO,
    cr3AT]
   linear_combination (-(x 0)*(e 0*e 0+e 1*e 1+e 2*e 2)+(e 0*x 0+e 1*x 1+e 2*x 2)*e 0)*hA +
    (-(x 0)+(a 0*x 0+a 1*x 1+a 2*x 2)*a 0)*hE +
    (x 0*(a 0*e 0+a 1*e 1+a 2*e 2)-(e 0*x 0+e 1*x 1+e 2*x 2)*a 0-(a 0*x 0+a 1*x 1+a 2*x 2)*e 0)*hP
  ·simp only [Fin.mk_one,cr3AZ,cr3AO,
    cr3AT]
   linear_combination (-(x 1)*(e 0*e 0+e 1*e 1+e 2*e 2)+(e 0*x 0+e 1*x 1+e 2*x 2)*e 1)*hA +
    (-(x 1)+(a 0*x 0+a 1*x 1+a 2*x 2)*a 1)*hE +
    (x 1*(a 0*e 0+a 1*e 1+a 2*e 2)-(e 0*x 0+e 1*x 1+e 2*x 2)*a 1-(a 0*x 0+a 1*x 1+a 2*x 2)*e 1)*hP
  ·simp only [Fin.reduceFinMk,cr3AZ,cr3AO,
    cr3AT]
   linear_combination (-(x 2)*(e 0*e 0+e 1*e 1+e 2*e 2)+(e 0*x 0+e 1*x 1+e 2*x 2)*e 2)*hA +
    (-(x 2)+(a 0*x 0+a 1*x 1+a 2*x 2)*a 2)*hE +
    (x 2*(a 0*e 0+a 1*e 1+a 2*e 2)-(e 0*x 0+e 1*x 1+e 2*x 2)*a 2-(a 0*x 0+a 1*x 1+a 2*x 2)*e 2)*hP
 ·simp only [inEC,cr3AZ,cr3AO,cr3AT,vol3]
  linear_combination (norm:=skip) (-(vol3 a x y))*hE+(vol3 e x y)*hP
  simp only[vol3];ring
def plC (e1 e2 x:E3):ℂ:=⟨inner ℝ e1 x,inner ℝ e2 x⟩
section Frame
variable {a e1 e2:E3}
 (hC:∀x:E3,x=inner ℝ a x•a+inner ℝ e1 x•e1+inner ℝ e2 x•e2)
 (hV:∀x y:E3,vol3 a x y=inner ℝ e1 x*inner ℝ e2 y-inner ℝ e2 x*inner ℝ e1 y)
include hC in
lemma frI (x y:E3):inner ℝ x y =
  inner ℝ a x*inner ℝ a y+inner ℝ e1 x*inner ℝ e1 y+inner ℝ e2 x*inner ℝ e2 y:=by
 conv_lhs=>rw [hC x]
 simp only[ipAddL,inner_smul_left,RCLike.conj_to_real]
include hC in
lemma plCNS (x:E3):‖plC e1 e2 x‖^2=‖x‖^2-inner ℝ a x^2:=by
 rw[Complex.sq_norm,Complex.normSq_apply,←ipSelf,frI hC x x]
 simp only[plC]
 ring
include hC in
lemma plCNO {x:E3} (hx:‖x‖=1):
  ‖plC e1 e2 x‖=√(1-inner ℝ a x^2):=by
 have:=plCNS hC x
 rw[hx,one_pow] at this
 rw[←this,Real.sqrt_sq (normNN _)]
lemma plCRI (x:E3):
  ‖plC e1 e2 x‖*Real.cos (Complex.arg (plC e1 e2 x))=inner ℝ e1 x ∧
   ‖plC e1 e2 x‖*Real.sin (Complex.arg (plC e1 e2 x))=inner ℝ e2 x:=
 ⟨Complex.norm_mul_cos_arg _,Complex.norm_mul_sin_arg _⟩
include hV in
lemma siAS (x y:E3):
  Real.sin (Complex.arg (plC e1 e2 y)-Complex.arg (plC e1 e2 x)) *
   (‖plC e1 e2 x‖*‖plC e1 e2 y‖)=vol3 a x y:=by
 obtain ⟨h1,h2⟩:=plCRI (e1:=e1) (e2:=e2) x
 obtain ⟨h3,h4⟩:=plCRI (e1:=e1) (e2:=e2) y
 rw[hV,←h1,←h2,←h3,←h4,Real.sin_sub]
 ring
include hC in
lemma coAS (x y:E3):
  Real.cos (Complex.arg (plC e1 e2 y)-Complex.arg (plC e1 e2 x)) *
   (‖plC e1 e2 x‖*‖plC e1 e2 y‖)=inner ℝ x y-inner ℝ a x*inner ℝ a y:=by
 obtain ⟨h1,h2⟩:=plCRI (e1:=e1) (e2:=e2) x
 obtain ⟨h3,h4⟩:=plCRI (e1:=e1) (e2:=e2) y
 rw[frI hC x y,←h1,←h2,←h3,←h4,Real.cos_sub]
 ring
include hC in
lemma frE {v w:E3} (h0:inner ℝ a v=inner ℝ a w) (h1:inner ℝ e1 v=inner ℝ e1 w)
  (h2:inner ℝ e2 v=inner ℝ e2 w):v=w:=by
 rw[hC v,hC w,h0,h1,h2]
end Frame
end
end FacetFrame
section CircleOrder
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
lemma exSE {ι:Type*} {N:Finset ι} (hN:N.Nonempty) (φ:ι→ℝ)
  (hi8:Set.InjOn φ N):
  ∃e:ℕ→ι,(∀m< N.card,e m∈N) ∧
   (∀m< N.card,∀m'< N.card,m< m'→φ (e m)<φ (e m')) ∧
   (∀j∈N,∃m< N.card,e m=j):=by
 set s:=N.image φ with hs_def
 have hs:s.card=N.card:=Finset.card_image_of_injOn hi8
 set f:=s.orderEmbOfFin hs
 have hm5:∀m:Fin N.card,∃j∈N,φ j=f m:=fun m =>
  Finset.mem_image.1 (Finset.orderEmbOfFin_mem s hs m)
 choose g hgN hgφ using hm5
 have hp8:0< N.card:=Finset.card_pos.2 hN
 refine ⟨fun m=>if h:m< N.card then g ⟨m,h⟩ else g ⟨0,hp8⟩,?_,?_,?_⟩
 ·intro m hm
  simp only[hm,dif_pos]
  exact hgN _
 ·intro m hm m' hm' hlt
  simp only[hm,hm',dif_pos,hgφ]
  exact f.strictMono (Fin.mk_lt_mk.2 hlt)
 ·intro j hj
  have:φ j∈Set.range f:=by
   rw[Finset.range_orderEmbOfFin]
   exact mem_image_of_mem φ hj
  obtain ⟨m,hm⟩:=this
  refine ⟨m,m.2,?_⟩
  simp only[m.2,dif_pos,Fin.eta]
  exact hi8 (hgN m) hj (by rw [hgφ,hm])
lemma siPLP {x:ℝ} (h2:x≤2*π) (hs:0< Real.sin x):
  x<π:=by
 by_contra hc
 push_neg at hc
 have:=Real.sin_nonpos_of_nonpos_of_neg_pi_le (x:=x-2*π) (by linarith) (by linarith)
 rw[Real.sin_sub_two_pi] at this
 linarith
lemma siPLN {x:ℝ} (h0:x<0) (hs:0< Real.sin x):
  x< -π:=by
 have:=siPLP (x:=x+2*π) (by linarith)
  (by rwa [Real.sin_add_two_pi])
 linarith
lemma siPOL {x:ℝ} (h1:x< -π) (h2:-(2*π)< x):0< Real.sin x:=by
 rw[←Real.sin_add_two_pi]
 exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
lemma ciC {ι:Type*} {N:Finset ι} (hN:N.Nonempty) (φ:ι→ℝ)
  (hφ:∀j∈N,-π<φ j∧φ j≤π) (hi8:Set.InjOn φ N)
  (hn7:∀j∈N,∃b∈N,0< Real.sin (φ b-φ j) ∧
   ∀l∈N,¬(0< Real.sin (φ l-φ j)∧0< Real.sin (φ b-φ l))):
  ∃(k:ℕ) (e:ℕ→ι) (θ:ℕ→ℝ),VaG k θ∧(∀m< k,e m∈N) ∧
   (∀m< k,∀m'< k,e m=e m'→ m=m')∧(∀j∈N,∃m< k,e m=j) ∧
   (∀m< k,∃n:ℤ,θ m=φ (e ((m+1)%k))-φ (e m)+n*(2*π)) ∧
   (∀m< k,∀b∈N,0< Real.sin (φ b-φ (e m)) →
    (∀l∈N,¬(0< Real.sin (φ l-φ (e m))∧0< Real.sin (φ b-φ l))) →
     b=e ((m+1)%k)) ∧
   (∀ψ:ℝ,-π<ψ→ψ≤π→∃m< k,∃t:ℝ,0≤ t∧t≤θ m ∧
    ∃n:ℤ,ψ=φ (e m)+t+n*(2*π)):=by
 obtain ⟨e,heN,hm10,hsurj⟩:=exSE hN φ hi8
 set k:=N.card with hk_def
 have hk8:0< k:=Finset.card_pos.2 hN
 set F:ℕ→ℝ:=fun m=>φ (e m) with hF
 have hFr:∀m< k,-π< F m∧F m≤π:=fun m hm=>hφ _ (heN m hm)
 have hF4:∀m< k,∀m'< k,m≤ m'→ F m≤ F m':=by
  intro m hm m' hm' hle
  rcases hle.lt_or_eq with h | h
  ·exact (hm10 m hm m' hm' h).le
  ·rw [h]
 have he5:∀m< k,∀m'< k,e m=e m'→ m=m':=by
  intro m hm m' hm' he
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  ·have:=hm10 m hm m' hm' h;rw [he] at this;exact lt_irrefl _ this
  ·have:=hm10 m' hm' m hm h;rw [he] at this;exact lt_irrefl _ this
 have hsl:∀m< k,(m+1)%k< k:=fun m _=>Nat.mod_lt _ hk8
 have key:∀m< k,∀b∈N,0< Real.sin (φ b-φ (e m)) →
   (∀l∈N,¬(0< Real.sin (φ l-φ (e m))∧0< Real.sin (φ b-φ l))) →
    b=e ((m+1)%k):=by
  intro m hm b hb hsb hn8
  obtain ⟨m',hm',rfl⟩:=hsurj b hb
  have hmm':m'≠m:=by
   rintro rfl;simp at hsb
  by_contra hne
  have hm'n:m'≠(m+1)%k:=fun h=>hne (by rw [h])
  apply hn8 (e ((m+1)%k)) (heN _ (hsl m hm))
  have hb1:=hFr m' hm'
  have hj1:=hFr m hm
  rcases Nat.lt_or_ge (m+1) k with hlt | hge
  ·rw [Nat.mod_eq_of_lt hlt] at hm'n ⊢
   have hn1:=hFr (m+1) hlt
   have hjn:F m< F (m+1):=hm10 m hm (m+1) hlt (by omega)
   rcases Nat.lt_or_gt_of_ne hm'n with h1 | h1
   ·
    have h2:m'< m:=by omega
    have hbj:F m'< F m:=hm10 m' hm' m hm h2
    have hd:=siPLN (x:=F m'-F m) (by linarith) hsb
    refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
     siPOL (by linarith) (by linarith)⟩
   ·have hnb:F (m+1)< F m':=hm10 (m+1) hlt m' hm' h1
    have hd:=siPLP (x:=F m'-F m) (by linarith) hsb
    exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
     Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  ·have hmk:m+1=k:=by omega
   rw[hmk,Nat.mod_self] at hm'n ⊢
   have h0:=hFr 0 hk8
   have h2:0< m':=Nat.pos_of_ne_zero hm'n
   have h3:m'< m:=by omega
   have hnb:F 0< F m':=hm10 0 hk8 m' hm' h2
   have hbj:F m'< F m:=hm10 m' hm' m hm h3
   have hd:=siPLN (x:=F m'-F m) (by linarith) hsb
   exact ⟨siPOL (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
 set θ:ℕ→ℝ:=fun m=>if m+1< k then F (m+1)-F m else F 0-F m+2*π with hθ
 have hc32:∀m< k,∃n:ℤ,θ m=φ (e ((m+1)%k))-φ (e m)+n*(2*π):=by
  intro m hm
  rcases Nat.lt_or_ge (m+1) k with hlt | hge
  ·refine ⟨0,?_⟩
   simp only[hθ,hlt,if_true,Nat.mod_eq_of_lt hlt,hF];simp
  ·refine ⟨1,?_⟩
   have hmk:m+1=k:=by omega
   simp only[hθ,hmk,Nat.mod_self,hF];simp
 have hs33:∀m< k,0< Real.sin (θ m):=by
  intro m hm
  obtain ⟨b,hb,hsb,hn8⟩:=hn7 (e m) (heN m hm)
  have hbe:=key m hm b hb hsb hn8
  obtain ⟨n,hn⟩:=hc32 m hm
  rw[hn,←hbe,Real.sin_add_int_mul_two_pi]
  exact hsb
 have hp13:∀m< k,0<θ m∧θ m≤2*π:=by
  intro m hm
  rcases Nat.lt_or_ge (m+1) k with hlt | hge
  ·have:=hm10 m hm (m+1) hlt (by omega)
   have h1:=hFr m hm
   have h2:=hFr (m+1) hlt
   simp only[hθ,hlt,if_true]
   constructor<;>linarith
  ·have:=hF4 0 hk8 m hm (Nat.zero_le _)
   have h1:=hFr m hm
   have h2:=hFr 0 hk8
   simp only[hθ,show ¬(m+1< k) by omega,if_false]
   constructor<;>linarith
 have hθlt:∀m< k,θ m<π:=fun m hm =>
  siPLP (hp13 m hm).2 (hs33 m hm)
 have hsum:∑m∈range k,θ m=2*π:=by
  obtain ⟨k',hk'⟩:∃k',k=k'+1:=⟨k-1,by omega⟩
  rw[hk',sum_range_succ]
  have h1:∑m∈range k',θ m=∑m∈range k',(F (m+1)-F m):=by
   refine sum_congr rfl fun m hm=>?_
   have:m+1< k:=by rw [hk'];simp at hm;omega
   simp only[hθ,this,if_true]
  rw[h1,Finset.sum_range_sub]
  simp only[hθ,show ¬(k'+1< k) by omega,if_false]
  ring
 have hk3:3≤ k:=by
  by_contra hc
  push_neg at hc
  have:∑m∈range k,θ m<∑m∈range k,π:=
   Finset.sum_lt_sum_of_nonempty (by simp;omega) fun m hm=>hθlt m (mem_range.1 hm)
  rw[hsum,sum_const,Finset.card_range,nsmul_eq_mul] at this
  have hk2:(k:ℝ)≤2:=by exact_mod_cast (by omega:k≤2)
  nlinarith[Real.pi_pos]
 refine ⟨k,e,θ,⟨hk3,fun m hm=>(hp13 m hm).1,hθlt,hsum⟩,heN,he5,hsurj,hc32,key,
  ?_⟩
 intro ψ hψ1 hψ2
 have h0:=hFr 0 hk8
 by_cases hψ0:ψ< F 0
 ·refine ⟨k-1,by omega,ψ+2*π-F (k-1),?_,?_,-1,by push_cast;ring⟩
  ·have:=hFr (k-1) (by omega);linarith
  ·simp only [hθ,show ¬(k-1+1< k) by omega,if_false]
   linarith
 ·push_neg at hψ0
  set A:=(range k).filter (fun m=> F m≤ψ) with hA
  have hA5:A.Nonempty:=⟨0,by simp [hA,hk8,hψ0]⟩
  set m:=A.max' hA5 with hm_def
  have hmA:m∈A:=A.max'_mem hA5
  simp only[hA,mem_filter,mem_range] at hmA
  refine ⟨m,hmA.1,ψ-F m,by linarith [hmA.2],?_,0,by push_cast;ring⟩
  rcases Nat.lt_or_ge (m+1) k with hlt | hge
  ·simp only [hθ,hlt,if_true]
   have:¬(F (m+1)≤ψ):=by
    intro h
    have:m+1∈A:=by simp [hA,hlt,h]
    have:=A.le_max' _ this
    omega
   push_neg at this
   linarith
  ·simp only [hθ,show ¬(m+1< k) by omega,if_false]
   linarith
end
end CircleOrder
section FanLink
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*} {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
lemma vol3_self_mid' (a c:E3):vol3 a a c=0:=by unfold vol3;ring
lemma vol3_self_right' (a b:E3):vol3 a b b=0:=by unfold vol3;ring
lemma vol3_self_out' (a b:E3):vol3 a b a=0:=by unfold vol3;ring
lemma SF.inSLO (hf2:SF S u T)
  (hu:∀i∈S,‖u i‖=1) {i j:ι} (hij:FaE T i j):inner ℝ (u i) (u j)^2<1:=by
 obtain ⟨hne,τ,hτ,hiτ,hjτ⟩:=hij
 exact hf2.inSLO2 hu hτ hiτ hjτ hne
lemma neOV3 {a b c:E3} (h:0< vol3 a b c):a≠b∧a≠c∧b≠c:=by
 refine ⟨?_,?_,?_⟩<;>rintro rfl
 ·rw [vol3_self_mid'] at h;exact lt_irrefl _ h
 ·rw [vol3_self_out'] at h;exact lt_irrefl _ h
 ·rw [vol3_self_right'] at h;exact lt_irrefl _ h
lemma neIOV {i j b:ι} (h:0< vol3 (u i) (u j) (u b)):i≠j∧i≠b∧j≠b:=by
 obtain ⟨h1,h2,h3⟩:=neOV3 h
 exact ⟨fun e=>h1 (by rw [e]),fun e=>h2 (by rw [e]),fun e=>h3 (by rw [e])⟩
lemma SF.exN (hf2:SF S u T) (hu:∀i∈S,‖u i‖=1)
  {i j:ι} (hij:FaE T i j):
  ∃b,({i,j,b}:Finset ι)∈T∧0< vol3 (u i) (u j) (u b):=by
 have hc:=hf2.inSLO hu hij
 obtain ⟨hne,τ,hτ,hiτ,hjτ⟩:=hij
 have hi:=hf2.subset τ hτ hiτ
 have hj:=hf2.subset τ hτ hjτ
 set n:=-cr32 (u i) (u j) with hn_def
 have hn:n≠0:=by
  intro h0
  have h1:cr32 (u i) (u j)=0:=neg_eq_zero.1 h0
  have h2:=noC3S (u i) (u j)
  rw[h1,hu i hi,hu j hj,norm_zero] at h2
  nlinarith
 have hni:inner ℝ (u i) n=0:=by
  rw[hn_def,inner_neg_right,ipComm,inC3L,neg_zero]
 have hnj:inner ℝ (u j) n=0:=by
  rw[hn_def,inner_neg_right,ipComm,inC3R,neg_zero]
 obtain ⟨τ',hτ',hiτ',hjτ',b,hbτ',hb⟩:=
  hf2.exCOS hτ hiτ hjτ hne hn hni hnj
 have hv:0< vol3 (u i) (u j) (u b):=by
  rw[hn_def,inner_neg_right,ipComm,inC3] at hb
  linarith
 obtain ⟨-,hbi,hbj⟩:=neIOV hv
 obtain ⟨a,hai,haj,rfl⟩:=hf2.exT hτ' hiτ' hjτ' hne
 have hba:b=a:=by
  simp only[Finset.mem_insert,Finset.mem_singleton] at hbτ'
  rcases hbτ' with h | h | h
  ·exact absurd h.symm hbi
  ·exact absurd h.symm hbj
  ·exact h
 subst hba
 exact ⟨b,hτ',hv⟩
lemma SF.noB (hf2:SF S u T) {i j b l:ι}
  (hτ:({i,j,b}:Finset ι)∈T) (hv:0< vol3 (u i) (u j) (u b)) (hl:FaE T i l)
  (h1:0< vol3 (u i) (u j) (u l)) (h2:0< vol3 (u i) (u l) (u b)):False:=by
 obtain ⟨hij,hib,hjb⟩:=neIOV hv
 set D:=vol3 (u i) (u j) (u b)
 set V':=vol3 (u l) (u j) (u b)
 set ε:=D/(2*(|V'|+1)) with hε_def
 have hε:0<ε:=by positivity
 have hεV:ε*|V'| ≤ D/2:=by
  rw[hε_def,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith[abs_nonneg V']
 set z:=(1:ℝ)•u i+ε•u l with hz_def
 have hz:z∈inC u {i,j,b}:=by
  rw[meICT hij hib hjb hv.ne']
  refine ⟨div_pos ?_ hv,div_pos ?_ hv,div_pos ?_ hv⟩
  ·rw [hz_def,vo3CL]
   have:=neg_abs_le V'
   nlinarith
  ·rw [hz_def,vo3CM,vol3_self_mid']
   nlinarith
  ·rw [hz_def,vo3CR,vol3_self_out']
   nlinarith
 exact hf2.noMEO hτ hz hl (meFCP hl.1 zero_le_one hε.le)
theorem SF.exLA (hf2:SF S u T) (hu:∀i∈S,‖u i‖=1)
  (hu5:∀i∈S,∃τ∈T,i∈τ) {i:ι} (hi:i∈S):
  ∃(k:ℕ) (e:ℕ→ι) (θ:ℕ→ℝ),VaG k θ ∧
   (∀m< k,e m∈S.erase i) ∧
   (∀m< k,∀m'< k,e m=e m'→ m=m') ∧
   (∀m< k,inner ℝ (u i) (u (e m))^2<1) ∧
   (∀m< k,Real.sin (θ m)*(√(1-inner ℝ (u i) (u (e m))^2) *
    √(1-inner ℝ (u i) (u (e ((m+1)%k)))^2)) =
     vol3 (u i) (u (e m)) (u (e ((m+1)%k)))) ∧
   (∀m< k,Real.cos (θ m)*(√(1-inner ℝ (u i) (u (e m))^2) *
    √(1-inner ℝ (u i) (u (e ((m+1)%k)))^2)) =
     inner ℝ (u (e m)) (u (e ((m+1)%k))) -
      inner ℝ (u i) (u (e m))*inner ℝ (u i) (u (e ((m+1)%k)))) ∧
   (∀m< k,({i,e m,e ((m+1)%k)}:Finset ι)∈T) ∧
   (∀m< k,0< vol3 (u i) (u (e m)) (u (e ((m+1)%k)))) ∧
   (∀j b,({i,j,b}:Finset ι)∈T→0< vol3 (u i) (u j) (u b) →
    ∃m< k,e m=j∧e ((m+1)%k)=b) ∧
   (∀x:E3,∃m< k,∃γ α β:ℝ,0≤α∧0≤β ∧
    x=γ•u i+α•u (e m)+β•u (e ((m+1)%k))):=by
 obtain ⟨e1,e2,he1a,he2a,hC,hV⟩:=exF (hu i hi)
 have haa:inner ℝ (u i) (u i)=1:=by
  rw[ipSelf,hu i hi];norm_num
 set N:=S.filter (fun j=>FaE T i j) with hN_def
 have hmN:∀{j},j∈N↔j∈S∧FaE T i j:=by intro j;simp [hN_def]
 set z:ι→ℂ:=fun j=>plC e1 e2 (u j) with hz_def
 set φ:ι→ℝ:=fun j=>Complex.arg (z j) with hφ_def
 have hnd:∀j∈N,inner ℝ (u i) (u j)^2<1:=fun j hj =>
  hf2.inSLO hu (hmN.1 hj).2
 have hz7:∀j∈N,‖z j‖=√(1-inner ℝ (u i) (u j)^2):=fun j hj =>
  plCNO hC (hu j (hmN.1 hj).1)
 have hz9:∀j∈N,0<‖z j‖:=fun j hj=>by
  rw[hz7 j hj];exact Real.sqrt_pos.2 (by linarith [hnd j hj])
 have hs15:∀j l,Real.sin (φ l-φ j)*(‖z j‖*‖z l‖)=vol3 (u i) (u j) (u l):=
  fun j l=>siAS hV (u j) (u l)
 have hc25:∀j l,Real.cos (φ l-φ j)*(‖z j‖*‖z l‖) =
   inner ℝ (u j) (u l)-inner ℝ (u i) (u j)*inner ℝ (u i) (u l):=
  fun j l=>coAS hC (u j) (u l)
 have hs14:∀j∈N,∀l∈N,(0< Real.sin (φ l-φ j)↔0< vol3 (u i) (u j) (u l)):=by
  intro j hj l hl
  rw[←hs15 j l]
  have:=mulPos (hz9 j hj) (hz9 l hl)
  exact (mul_pos_iff_of_pos_right this).symm
 have hN1:N.Nonempty:=by
  obtain ⟨τ,hτ,hiτ⟩:=hu5 i hi
  obtain ⟨p,q,hpi,-,-,rfl⟩:=hf2.exTO hτ hiτ
  exact ⟨p,hmN.2 ⟨hf2.subset _ hτ (by simp),hpi.symm,_,hτ,by simp,by simp⟩⟩
 have hφr:∀j∈N,-π<φ j∧φ j≤π:=fun j _ =>
  ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
 have hi8:Set.InjOn φ N:=by
  intro j hj l hl hφeq
  by_contra hjl
  have hjN:=hmN.1 hj
  have hlN:=hmN.1 hl
  set r:=‖z l‖/‖z j‖ with hr_def
  have hr:0< r:=div_pos (hz9 l hl) (hz9 j hj)
  obtain ⟨hj1,hj2⟩:=plCRI (e1:=e1) (e2:=e2) (u j)
  obtain ⟨hl1,hl2⟩:=plCRI (e1:=e1) (e2:=e2) (u l)
  have hφeq':Complex.arg (plC e1 e2 (u l))=Complex.arg (plC e1 e2 (u j)):=
   hφeq.symm
  have hzj:‖plC e1 e2 (u j)‖≠0:=(hz9 j hj).ne'
  have hre:inner ℝ e1 (u l)=r*inner ℝ e1 (u j):=by
   rw[←hj1,←hl1,hφeq'];simp only [hr_def,hz_def];field_simp
  have him:inner ℝ e2 (u l)=r*inner ℝ e2 (u j):=by
   rw[←hj2,←hl2,hφeq'];simp only [hr_def,hz_def];field_simp
  set γ:=inner ℝ (u i) (u l)-r*inner ℝ (u i) (u j) with hγ
  have hl9:u l=γ•u i+r•u j:=by
   apply frE hC
   ·simp only [ipAddR,ipSmR,haa,hγ];ring
   ·simp only [ipAddR,ipSmR,he1a,hre];ring
   ·simp only [ipAddR,ipSmR,he2a,him];ring
  obtain ⟨hij,τ,hτ,hiτ,hjτ⟩:=hjN.2
  obtain ⟨hil,σ,hσ,hiσ,hlσ⟩:=hlN.2
  by_cases hγ0:0≤γ
  ·apply hf2.raNMF ⟨σ,hσ,hlσ⟩ hτ (B:={i,j})
    (by intro x hx;simp at hx;rcases hx with rfl | rfl<;>assumption)
    (by simp;exact ⟨hil.symm,Ne.symm hjl⟩)
   rw[hl9]
   exact meFCP hij hγ0 hr.le
  ·push_neg at hγ0
   apply hf2.raNMF ⟨τ,hτ,hjτ⟩ hσ (B:={i,l})
    (by intro x hx;simp at hx;rcases hx with rfl | rfl<;>assumption)
    (by simp;exact ⟨hij.symm,hjl⟩)
   have:u j=(-γ/r)•u i+(1/r)•u l:=by
    rw[hl9,smul_add,smul_smul,smul_smul,←add_assoc,←add_smul]
    field_simp
    simp
   rw[this]
   exact meFCP hil (div_nonneg (by linarith) hr.le) (by positivity)
 have hbN:∀{j b},({i,j,b}:Finset ι)∈T→0< vol3 (u i) (u j) (u b)→ j∈N∧b∈N:=by
  intro j b hT hv
  obtain ⟨hij,hib,-⟩:=neIOV hv
  exact ⟨hmN.2 ⟨hf2.subset _ hT (by simp),hij,_,hT,by simp,by simp⟩,
   hmN.2 ⟨hf2.subset _ hT (by simp),hib,_,hT,by simp,by simp⟩⟩
 have hn8:∀{j b},({i,j,b}:Finset ι)∈T→0< vol3 (u i) (u j) (u b) →
   ∀l∈N,¬(0< Real.sin (φ l-φ j)∧0< Real.sin (φ b-φ l)):=by
  intro j b hT hv l hl ⟨h1,h2⟩
  obtain ⟨hjN,hbN'⟩:=hbN hT hv
  exact hf2.noB hT hv (hmN.1 hl).2 ((hs14 j hjN l hl).1 h1)
   ((hs14 l hl b hbN').1 h2)
 have hnext':∀j∈N,∃b∈N,0< Real.sin (φ b-φ j) ∧
   ∀l∈N,¬(0< Real.sin (φ l-φ j)∧0< Real.sin (φ b-φ l)):=by
  intro j hj
  obtain ⟨b,hbT,hbv⟩:=hf2.exN hu (hmN.1 hj).2
  have hb:=(hbN hbT hbv).2
  exact ⟨b,hb,(hs14 j hj b hb).2 hbv,hn8 hbT hbv⟩
 obtain ⟨k,e,θ,hv2,heN,he5,hsurj,hcong,hk6,hsector⟩:=
  ciC hN1 φ hφr hi8 hnext'
 have hk8:0< k:=by have:=hv2.three_le;omega
 have hmN1:∀m< k,e ((m+1)%k)∈N:=fun m _=>heN _ (Nat.mod_lt _ hk8)
 have hs27:∀m< k,({i,e m,e ((m+1)%k)}:Finset ι)∈T ∧
   0< vol3 (u i) (u (e m)) (u (e ((m+1)%k))):=by
  intro m hm
  have hj:=heN m hm
  obtain ⟨b,hbT,hbv⟩:=hf2.exN hu (hmN.1 hj).2
  have hb:=(hbN hbT hbv).2
  have:=hk6 m hm b hb ((hs14 _ hj b hb).2 hbv) (hn8 hbT hbv)
  rw[←this]
  exact ⟨hbT,hbv⟩
 refine ⟨k,e,θ,hv2,?_,he5,fun m hm=>hnd _ (heN m hm),?_,?_,
  fun m hm=>(hs27 m hm).1,fun m hm=>(hs27 m hm).2,?_,?_⟩
 ·intro m hm
  obtain ⟨h1,h2⟩:=hmN.1 (heN m hm)
  exact mem_erase.2 ⟨h2.1.symm,h1⟩
 ·intro m hm
  obtain ⟨n,hn⟩:=hcong m hm
  rw[hn,Real.sin_add_int_mul_two_pi,←hz7 _ (heN m hm),←hz7 _ (hmN1 m hm)]
  exact hs15 _ _
 ·intro m hm
  obtain ⟨n,hn⟩:=hcong m hm
  rw[hn,Real.cos_add_int_mul_two_pi,←hz7 _ (heN m hm),←hz7 _ (hmN1 m hm)]
  exact hc25 _ _
 ·intro j b hT hv
  obtain ⟨hjN,hbN'⟩:=hbN hT hv
  obtain ⟨m,hm,rfl⟩:=hsurj j hjN
  exact ⟨m,hm,rfl,(hk6 m hm b hbN' ((hs14 _ hjN _ hbN').2 hv) (hn8 hT hv)).symm⟩
 ·intro x
  by_cases hx0:plC e1 e2 x=0
  ·refine ⟨0,hk8,inner ℝ (u i) x,0,0,le_refl _,le_refl _,?_⟩
   have h1:inner ℝ e1 x=0:=by
    have:=congrArg Complex.re hx0;simpa [plC] using this
   have h2:inner ℝ e2 x=0:=by
    have:=congrArg Complex.im hx0;simpa [plC] using this
   apply frE hC
   ·simp only [ipAddR,ipSmR,haa];ring
   ·simp only [ipAddR,ipSmR,he1a,h1];ring
   ·simp only [ipAddR,ipSmR,he2a,h2];ring
  ·set ψ:=Complex.arg (plC e1 e2 x) with hψ_def
   obtain ⟨m,hm,t,ht0,htθ,n,hψ⟩:=
    hsector ψ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
   have hja:=heN m hm
   have hjb:=hmN1 m hm
   obtain ⟨n',hn'⟩:=hcong m hm
   have hθ0:=hv2.pos m hm
   have hθπ:=hv2.lt_pi m hm
   have hθs:0< Real.sin (θ m):=Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
   have hst:0≤ Real.sin t:=Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
   have hsθt:0≤ Real.sin (θ m-t):=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
   have hza:=hz9 _ hja
   have hzb:=hz9 _ hjb
   set W:=‖plC e1 e2 x‖ with hW
   have hW0:0≤ W:=normNN _
   set α:=W*Real.sin (θ m-t)/(Real.sin (θ m)*‖z (e m)‖) with hα
   set β:=W*Real.sin t/(Real.sin (θ m)*‖z (e ((m+1)%k))‖) with hβ
   refine ⟨m,hm,inner ℝ (u i) x-α*inner ℝ (u i) (u (e m)) -
    β*inner ℝ (u i) (u (e ((m+1)%k))),α,β,by positivity,by positivity,?_⟩
   obtain ⟨hx1,hx2⟩:=plCRI (e1:=e1) (e2:=e2) x
   obtain ⟨ha1,ha2⟩:=plCRI (e1:=e1) (e2:=e2) (u (e m))
   obtain ⟨hb1,hb2⟩:=plCRI (e1:=e1) (e2:=e2) (u (e ((m+1)%k)))
   have hψ':ψ=(φ (e m)+t)+n*(2*π):=by rw [hψ]
   have hφb:φ (e ((m+1)%k))=(φ (e m)+θ m)+((-n':ℤ):ℝ)*(2*π):=by
    rw[hn'];push_cast;ring
   have hcψ:Real.cos ψ=Real.cos (φ (e m)+t):=by
    rw[hψ',Real.cos_add_int_mul_two_pi]
   have hsψ:Real.sin ψ=Real.sin (φ (e m)+t):=by
    rw[hψ',Real.sin_add_int_mul_two_pi]
   have hcb:Real.cos (φ (e ((m+1)%k)))=Real.cos (φ (e m)+θ m):=by
    rw[hφb,Real.cos_add_int_mul_two_pi]
   have hsb:Real.sin (φ (e ((m+1)%k)))=Real.sin (φ (e m)+θ m):=by
    rw[hφb,Real.sin_add_int_mul_two_pi]
   apply frE hC
   ·simp only [ipAddR,ipSmR,haa];ring
   ·simp only [ipAddR,ipSmR,he1a]
    rw[←hx1,←ha1,←hb1]
    simp only[hφ_def,hz_def] at hcb
    rw[hcψ,hcb,hα,hβ]
    field_simp
    rw[Real.cos_add,Real.cos_add,Real.sin_sub]
    ring
   ·simp only [ipAddR,ipSmR,he2a]
    rw[←hx2,←ha2,←hb2]
    simp only[hφ_def,hz_def] at hsb
    rw[hsψ,hsb,hα,hβ]
    field_simp
    rw[Real.sin_add,Real.sin_add,Real.sin_sub]
    ring
lemma suR3 {P:Finset (ι×ι×ι)} (key:ι→ℕ)
  (hr7:∀t∈P,(t.2.1,t.2.2,t.1)∈P)
  (hd13:∀t∈P,key t.1≠key t.2.1∧key t.1≠key t.2.2∧key t.2.1≠key t.2.2)
  (F:ι→ι→ι→ℝ):
  ∑t∈P,F t.1 t.2.1 t.2.2 =
   ∑t∈P.filter (fun t=>key t.1< key t.2.1∧key t.1< key t.2.2),
    (F t.1 t.2.1 t.2.2+F t.2.1 t.2.2 t.1+F t.2.2 t.1 t.2.1):=by
 set Q:=P.filter (fun t=>key t.1< key t.2.1∧key t.1< key t.2.2) with hQ
 set B:=P.filter (fun t=>key t.2.2< key t.1∧key t.2.2< key t.2.1) with hB
 set C:=P.filter (fun t=>key t.2.1< key t.1∧key t.2.1< key t.2.2) with hC
 have hr21:∀t∈P,(t.2.2,t.1,t.2.1)∈P:=fun t ht=>hr7 _ (hr7 t ht)
 have hB':(P.filter (fun t=>¬(key t.1< key t.2.1∧key t.1< key t.2.2))).filter
   (fun t=>key t.2.2< key t.1∧key t.2.2< key t.2.1)=B:=by
  rw[Finset.filter_filter]
  refine Finset.filter_congr fun t ht=>?_
  constructor
  ·exact fun h=> h.2
  ·intro h;exact ⟨fun h'=>by omega,h⟩
 have hC':(P.filter (fun t=>¬(key t.1< key t.2.1∧key t.1< key t.2.2))).filter
   (fun t=>¬(key t.2.2< key t.1∧key t.2.2< key t.2.1))=C:=by
  rw[Finset.filter_filter]
  refine Finset.filter_congr fun t ht=>?_
  obtain ⟨h1,h2,h3⟩:=hd13 t ht
  constructor
  ·intro ⟨ha,hb⟩;omega
  ·intro h;omega
 have hs19:∑t∈P,F t.1 t.2.1 t.2.2 =
   ∑t∈Q,F t.1 t.2.1 t.2.2+∑t∈B,F t.1 t.2.1 t.2.2+∑t∈C,F t.1 t.2.1 t.2.2:=by
  rw[←Finset.sum_filter_add_sum_filter_not P
   (fun t=>key t.1< key t.2.1∧key t.1< key t.2.2),
   ←Finset.sum_filter_add_sum_filter_not
   (P.filter (fun t=>¬(key t.1< key t.2.1∧key t.1< key t.2.2)))
   (fun t=>key t.2.2< key t.1∧key t.2.2< key t.2.1),hB',hC',add_assoc]
 have hBQ:∑t∈B,F t.1 t.2.1 t.2.2=∑t∈Q,F t.2.1 t.2.2 t.1:=by
  symm
  refine Finset.sum_nbij' (fun t=>(t.2.1,t.2.2,t.1)) (fun t=>(t.2.2,t.1,t.2.1))
   ?_ ?_ ?_ ?_ ?_
  ·intro t ht
   simp only[hQ,hB,mem_filter] at ht ⊢
   exact ⟨hr7 t ht.1,ht.2⟩
  ·intro t ht
   simp only[hQ,hB,mem_filter] at ht ⊢
   exact ⟨hr21 t ht.1,ht.2⟩
  ·intro t _;rfl
  ·intro t _;rfl
  ·intro t _;rfl
 have hCQ:∑t∈C,F t.1 t.2.1 t.2.2=∑t∈Q,F t.2.2 t.1 t.2.1:=by
  symm
  refine Finset.sum_nbij' (fun t=>(t.2.2,t.1,t.2.1)) (fun t=>(t.2.1,t.2.2,t.1))
   ?_ ?_ ?_ ?_ ?_
  ·intro t ht
   simp only[hQ,hC,mem_filter] at ht ⊢
   exact ⟨hr21 t ht.1,ht.2.2,ht.2.1⟩
  ·intro t ht
   simp only[hQ,hC,mem_filter] at ht ⊢
   exact ⟨hr7 t ht.1,ht.2.2,ht.2.1⟩
  ·intro t _;rfl
  ·intro t _;rfl
  ·intro t _;rfl
 rw[hs19,hBQ,hCQ,←sum_add_distrib,←sum_add_distrib]
theorem SF.exL (hf2:SF S u T) (hu:∀i∈S,‖u i‖=1)
  (hu5:∀i∈S,∃τ∈T,i∈τ):
  ∃(k:ι→ℕ) (nbr:ι→ℕ→ι) (θ:ι→ℕ→ℝ) (T':Finset (ι×ι×ι)),
   (∀i∈S,VaG (k i) (θ i))∧LiD S u k nbr θ T' ∧
   (∀i∈S,∀m< k i,nbr i m∈S.erase i) ∧
   (∀i∈S,∀m< k i,∀m'< k i,nbr i m=nbr i m'→ m=m') ∧
   (∀i∈S,∀m< k i,({i,nbr i m,nbr i ((m+1)%k i)}:Finset ι)∈T) ∧
   (∀i∈S,∀m< k i,0< vol3 (u i) (u (nbr i m)) (u (nbr i ((m+1)%k i)))) ∧
   (∀i∈S,∀x:E3,∃m< k i,∃γ α β:ℝ,0≤α∧0≤β ∧
    x=γ•u i+α•u (nbr i m)+β•u (nbr i ((m+1)%k i))):=by
 rcases isEmpty_or_nonempty ι with hι | hι
 ·refine ⟨fun _=>0,fun i=>(IsEmpty.false i).elim,fun _ _=>0,∅,?_,?_,?_,?_,?_,?_,
   ?_⟩<;>try (intro i;exact (IsEmpty.false i).elim)
  refine ⟨?_,?_,?_,?_,?_,?_⟩<;>try (intro i;exact (IsEmpty.false i).elim)
  ·intro F
   have hS:S=∅:=Finset.eq_empty_of_forall_notMem fun i=>(IsEmpty.false i).elim
   simp[hS]
 have hloc:=fun i (hi:i∈S)=>hf2.exLA hu hu5 hi
 choose! k nbr θ hv2 hm5 hi8 hnd hsin hcos hc16 hp8 hc22 hs6 using hloc
 set key:ι→ℕ:=fun j=>if h:j∈S then (S.equivFin ⟨j,h⟩:ℕ) else 0 with hk6
 have hk7:∀a∈S,∀b∈S,key a=key b→ a=b:=by
  intro a ha b hb hab
  simp only[hk6,ha,hb,dif_pos] at hab
  have:=S.equivFin.injective (Fin.ext hab)
  simpa using this
 set P:=(S ×ˢ S ×ˢ S).filter (fun t=>({t.1,t.2.1,t.2.2}:Finset ι)∈T ∧
  0< vol3 (u t.1) (u t.2.1) (u t.2.2)) with hP
 have hmP:∀{t:ι×ι×ι},t∈P↔({t.1,t.2.1,t.2.2}:Finset ι)∈T ∧
   0< vol3 (u t.1) (u t.2.1) (u t.2.2):=by
  intro t
  simp only[hP,mem_filter,mem_product]
  constructor
  ·exact fun h=> h.2
  ·intro h
   exact ⟨⟨hf2.subset _ h.1 (by simp),hf2.subset _ h.1 (by simp),
    hf2.subset _ h.1 (by simp)⟩,h⟩
 set T':=P.filter (fun t=>key t.1< key t.2.1∧key t.1< key t.2.2) with hT'
 have hfP:∀F:ι→ι→ι→ℝ,
   ∑i∈S,∑m∈range (k i),F i (nbr i m) (nbr i ((m+1)%k i)) =
    ∑t∈P,F t.1 t.2.1 t.2.2:=by
  intro F
  rw[Finset.sum_sigma']
  refine Finset.sum_bij (fun a _=>(a.1,nbr a.1 a.2,nbr a.1 ((a.2+1)%k a.1)))
   ?_ ?_ ?_ ?_
  ·intro a ha
   rw[Finset.mem_sigma,mem_range] at ha
   exact hmP.2 ⟨hc16 a.1 ha.1 a.2 ha.2,hp8 a.1 ha.1 a.2 ha.2⟩
  ·intro a ha b hb hab
   rw[Finset.mem_sigma,mem_range] at ha hb
   simp only[Prod.mk.injEq] at hab
   obtain ⟨h1,h2,-⟩:=hab
   obtain ⟨a1,a2⟩:=a
   obtain ⟨b1,b2⟩:=b
   simp only at h1 h2 ha hb
   subst h1
   have:=hi8 a1 ha.1 a2 ha.2 b2 hb.2 h2
   subst this
   rfl
  ·intro t ht
   obtain ⟨hT,hv⟩:=hmP.1 ht
   have ha:t.1∈S:=hf2.subset _ hT (by simp)
   obtain ⟨m,hm,h1,h2⟩:=hc22 t.1 ha t.2.1 t.2.2 hT hv
   refine ⟨⟨t.1,m⟩,Finset.mem_sigma.2 ⟨ha,mem_range.2 hm⟩,?_⟩
   simp only[h1,h2]
  ·intro a _;rfl
 refine ⟨k,nbr,θ,T',hv2,⟨hnd,?_,hsin,hcos,?_,?_⟩,hm5,hi8,hc16,hp8,hs6⟩
 ·intro i hi m hm
  exact (Real.sin_pos_of_pos_of_lt_pi ((hv2 i hi).pos m hm) ((hv2 i hi).lt_pi m hm)).ne'
 ·intro t ht
  obtain ⟨hT,hv⟩:=hmP.1 (mem_filter.1 ht).1
  obtain ⟨h12,h13,h23⟩:=neIOV hv
  exact ⟨hf2.inSLO2 hu hT (by simp) (by simp) h12,
   hf2.inSLO2 hu hT (by simp) (by simp) h13,
   hf2.inSLO2 hu hT (by simp) (by simp) h23⟩
 ·intro F
  rw[hfP F]
  refine suR3 key ?_ ?_ F
  ·intro t ht
   obtain ⟨hT,hv⟩:=hmP.1 ht
   refine hmP.2 ⟨?_,?_⟩
   ·have:({t.2.1,t.2.2,t.1}:Finset ι)={t.1,t.2.1,t.2.2}:=by
     ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    simpa only[this] using hT
   ·simpa only [vo3C] using hv
  ·intro t ht
   obtain ⟨hT,hv⟩:=hmP.1 ht
   obtain ⟨h12,h13,h23⟩:=neIOV hv
   have h1:t.1∈S:=hf2.subset _ hT (by simp)
   have h2:t.2.1∈S:=hf2.subset _ hT (by simp)
   have h3:t.2.2∈S:=hf2.subset _ hT (by simp)
   exact ⟨fun h=>h12 (hk7 _ h1 _ h2 h),fun h=>h13 (hk7 _ h1 _ h3 h),
    fun h=>h23 (hk7 _ h2 _ h3 h)⟩
end
end FanLink
section RegularFan
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
namespace RegularFan
variable {ι:Type*} (S:Finset ι) (v:ι→ E3) (u:ι→ℝ)
def Feas (a:E3):Prop:=∀m∈S,inner ℝ a (v m)≤ u m
def act (a:E3):Finset ι:=S.filter (fun m=>inner ℝ a (v m)=u m)
def Generic:Prop:=∀a:E3,LinearIndependent ℝ (fun m:act S v u a=> v m)
def PoS:Prop:=∀d:E3,d≠0→∃m∈S,0< inner ℝ d (v m)
def cones:Finset (Finset ι):=
 S.powerset.filter (fun τ=>τ.card=3∧∃a,Feas S v u a∧act S v u a=τ)
variable {S v u}
lemma acS2 (a:E3):act S v u a⊆S:=Finset.filter_subset _ _
lemma meA {a:E3} {m:ι}:m∈act S v u a↔m∈S∧inner ℝ a (v m)=u m:=by
 simp[act]
lemma meCO {a:E3} (ha:Feas S v u a) (h3:(act S v u a).card=3):
  act S v u a∈cones S v u:=by
 simp only[cones,mem_filter,Finset.mem_powerset]
 exact ⟨acS2 a,h3,a,ha,rfl⟩
lemma caAL (hg2:Generic S v u) (a:E3):(act S v u a).card≤3:=by
 have:=(hg2 a).fintype_card_le_finrank
 simpa[finrank_euclideanSpace_fin] using this
lemma exP (A:Finset ι) (hA:A.card<3):
  ∃d:E3,d≠0∧∀m∈A,inner ℝ d (v m)=0:=by
 set K:Submodule ℝ E3:=Submodule.span ℝ ((A.image v:Finset E3):Set E3)
 have hK:K≠⊤:=by
  intro hK
  have h1:=finrank_span_finset_le_card (R:=ℝ) (A.image v)
  have h2:Set.finrank ℝ ((A.image v:Finset E3):Set E3)=3:=by
   unfold Set.finrank
   change Module.finrank ℝ K=3
   rw[hK,finrank_top,finrank_euclideanSpace_fin]
  have h3:=Finset.card_image_le (s:=A) (f:=v)
  omega
 have hKo:Kᗮ≠⊥:=fun h=>hK (Submodule.orthogonal_eq_bot_iff.1 h)
 obtain ⟨d,hd,hd0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hKo
 refine ⟨d,hd0,fun m hm=>?_⟩
 have hvm:v m∈K:=Submodule.subset_span (by simp;exact ⟨m,hm,rfl⟩)
 rw[ipComm]
 exact Submodule.inner_right_of_mem_orthogonal hvm hd
lemma exD {A:Finset ι} (hli:LinearIndependent ℝ (fun m:A=> v m)) {k:ι}
  (hk:k∈A):∃d:E3,inner ℝ d (v k)=1∧∀m∈A,m≠k→ inner ℝ d (v m)=0:=by
 set w:A→ E3:=fun m=> v m
 set K:Submodule ℝ E3:=Submodule.span ℝ (w '' {x | x≠⟨k,hk⟩})
 have hnot:w ⟨k,hk⟩∉K:=hli.notMem_span_image (by simp)
 obtain ⟨y,hy,z,hz,hyz⟩:=K.exists_add_mem_mem_orthogonal (v k)
 have hz0:z≠0:=by
  rintro rfl
  apply hnot
  simp only[add_zero] at hyz
  change v k∈K
  rw[hyz];exact hy
 have hzk:inner ℝ z (v k)=‖z‖^2:=by
  rw[hyz,ipAddR,ipSelf,ipComm,
   Submodule.inner_right_of_mem_orthogonal hy hz,zero_add]
 have hn:‖z‖^2≠0:=by positivity
 refine ⟨(‖z‖^2)⁻¹•z,?_,fun m hm hmk=>?_⟩
 ·rw [ipSmL,hzk,inv_mul_cancel₀ hn]
 ·have hvm:v m∈K:=Submodule.subset_span ⟨⟨m,hm⟩,by simpa using hmk,rfl⟩
  rw[ipSmL,ipComm,Submodule.inner_right_of_mem_orthogonal hvm hz,
   mul_zero]
lemma evF {a d:E3} (ha:Feas S v u a)
  (hd:∀m∈act S v u a,inner ℝ d (v m)≤0):
  ∀ᶠ s in 𝓝[>] (0:ℝ),Feas S v u (a+s•d):=by
 unfold Feas
 rw[Filter.eventually_all_finset]
 intro m hm
 have hv2:∀s:ℝ,inner ℝ (a+s•d) (v m)=inner ℝ a (v m)+s*inner ℝ d (v m):=by
  intro s;rw [ipAddL,ipSmL]
 by_cases hma:m∈act S v u a
 ·have hm':=(meA.1 hma).2
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw[hv2,hm']
  have:=hd m hma
  have hs':(0:ℝ)< s:=hs
  nlinarith
 ·have hlt:inner ℝ a (v m)< u m:=
   lt_of_le_of_ne (ha m hm) fun h=>hma (meA.2 ⟨hm,h⟩)
  have ht:Tendsto (fun s:ℝ=>inner ℝ a (v m)+s*inner ℝ d (v m)) (𝓝[>] 0)
    (𝓝 (inner ℝ a (v m))):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have:Continuous (fun s:ℝ=>inner ℝ a (v m)+s*inner ℝ d (v m)):=by fun_prop
   simpa using this.tendsto 0
  filter_upwards [ht.eventually_lt_const hlt] with s hs
  rw[hv2];exact hs.le
lemma tilt {a d:E3} (ha:Feas S v u a) (hd:∀m∈act S v u a,inner ℝ d (v m)=0)
  (hp8:∃m∈S,0< inner ℝ d (v m)):
  ∃t:ℝ,Feas S v u (a+t•d)∧act S v u a⊆act S v u (a+t•d) ∧
   (act S v u a).card<(act S v u (a+t•d)).card:=by
 set Q:=S.filter (fun m=>0< inner ℝ d (v m))
 have hQ:Q.Nonempty:=by
  obtain ⟨m,hm,hmd⟩:=hp8;exact ⟨m,mem_filter.2 ⟨hm,hmd⟩⟩
 obtain ⟨m0,hm0,hm8⟩:=Q.exists_min_image
  (fun m=>(u m-inner ℝ a (v m))/inner ℝ d (v m)) hQ
 obtain ⟨hm0S,hm0d⟩:=mem_filter.1 hm0
 set t:=(u m0-inner ℝ a (v m0))/inner ℝ d (v m0)
 have hv2:∀m,inner ℝ (a+t•d) (v m)=inner ℝ a (v m)+t*inner ℝ d (v m):=by
  intro m;rw [ipAddL,ipSmL]
 have ht0:0≤ t:=div_nonneg (by linarith [ha m0 hm0S]) hm0d.le
 have hf4:Feas S v u (a+t•d):=by
  intro m hm
  rw[hv2]
  by_cases hmd:0< inner ℝ d (v m)
  ·have:=hm8 m (mem_filter.2 ⟨hm,hmd⟩)
   rw[leDiv hmd] at this
   linarith
  ·push_neg at hmd
   nlinarith[ha m hm]
 have hsub:act S v u a⊆act S v u (a+t•d):=by
  intro m hm
  obtain ⟨hmS,hmu⟩:=meA.1 hm
  refine meA.2 ⟨hmS,?_⟩
  rw[hv2,hd m hm,hmu,mul_zero,add_zero]
 have hm01:m0∈act S v u (a+t•d):=by
  refine meA.2 ⟨hm0S,?_⟩
  rw[hv2]
  simp only[t]
  field_simp
  ring
 have hm02:m0∉act S v u a:=fun h=>by
  have:=hd m0 h;linarith
 refine ⟨t,hf4,hsub,Finset.card_lt_card ?_⟩
 exact (Finset.ssubset_iff_of_subset hsub).2 ⟨m0,hm01,hm02⟩
theorem exCS (hg2:Generic S v u) (hs18:PoS S v) {a:E3}
  (ha:Feas S v u a) {B:Finset ι} (hB:B⊆act S v u a):
  ∃τ∈cones S v u,B⊆τ:=by
 suffices h:∀n,∀a,Feas S v u a→ B⊆act S v u a→ S.card-(act S v u a).card=n →
   ∃τ∈cones S v u,B⊆τ from h _ a ha hB rfl
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro a ha hB hn
  rcases (caAL hg2 a).lt_or_eq with hlt | heq
  ·obtain ⟨d,hd0,hd⟩:=exP (v:=v) (act S v u a) hlt
   obtain ⟨t,hf4,hsub,hc5⟩:=tilt ha hd (hs18 d hd0)
   have hle:=Finset.card_le_card (acS2 (S:=S) (v:=v) (u:=u) (a+t•d))
   exact ih _ (by omega) _ hf4 (hB.trans hsub) rfl
  ·exact ⟨_,meCO ha heq,hB⟩
lemma isCF (hs18:PoS S v):IsCompact {a | Feas S v u a}:=by
 apply Metric.isCompact_of_isClosed_isBounded
 ·have:{a | Feas S v u a}=⋂ m∈S,{a:E3 | inner ℝ a (v m)≤ u m}:=by
   ext a;simp [Feas]
  rw[this]
  exact isClosed_biInter fun m _=>isClosed_le (by fun_prop) continuous_const
 ·set g:E3→ℝ:=fun d=>∑m∈S,max 0 (inner ℝ d (v m))
  have hgc:Continuous g:=by fun_prop
  obtain ⟨d0,hd0,hm8⟩:=(isCompact_sphere (0:E3) 1).exists_isMinOn
   (NormedSpace.sphere_nonempty.2 zero_le_one) hgc.continuousOn
  have hp8:∀d:E3,d≠0→0< g d:=by
   intro d hd
   obtain ⟨m,hm,hmd⟩:=hs18 d hd
   exact lt_of_lt_of_le (lt_max_of_lt_right hmd)
    (single_le_sum (f:=fun m=>max 0 (inner ℝ d (v m)))
     (fun _ _=>le_max_left _ _) hm)
  have hd0':d0≠0:=by
   intro h;rw [h] at hd0;simp at hd0
  set c:=g d0
  have hc:0< c:=hp8 d0 hd0'
  set U:=∑m∈S,max 0 (u m)
  have hU:0≤ U:=sum_nonneg fun _ _=>le_max_left _ _
  rw[Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨U/c,fun a ha=>?_⟩
  rw[mem_closedBall_zero_iff,leDiv hc]
  by_cases ha0:a=0
  ·rw [ha0,norm_zero,zero_mul];exact hU
  have hna:0<‖a‖:=normPos.2 ha0
  have hsph:‖a‖⁻¹•a∈Metric.sphere (0:E3) 1:=by
   rw[mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hna.ne']
  have h1:c≤ g (‖a‖⁻¹•a):=hm8 hsph
  have h2:g a=‖a‖*g (‖a‖⁻¹•a):=by
   simp only[g,mul_sum]
   refine sum_congr rfl fun m _=>?_
   rw[mul_max_of_nonneg _ _ hna.le,ipSmL,←mul_assoc,
    mul_inv_cancel₀ hna.ne',one_mul,mul_zero]
  have h3:g a≤ U:=
   sum_le_sum fun m hm=>max_le_max le_rfl (ha m hm)
  nlinarith
lemma fiCM {σ τ:Finset ι} (h:σ⊆τ):fC v σ⊆fC v τ:=by
 rintro z ⟨c,hc,rfl⟩
 refine ⟨fun m=>if m∈σ then c m else 0,fun m _=>?_,?_⟩
 ·by_cases hm:m∈σ
  ·simp only [hm,if_true];exact hc m hm
  ·simp [hm]
 ·symm
  rw[←sum_subset h]
  ·exact sum_congr rfl fun m hm=>by simp [hm]
  ·intro m _ hm;simp [hm]
theorem complete (hg2:Generic S v u) (hs18:PoS S v) (hu:∀m∈S,0≤ u m)
  (z:E3):∃τ∈cones S v u,z∈fC v τ:=by
 have hne:({a | Feas S v u a}:Set E3).Nonempty:=
  ⟨0,fun m hm=>by simpa using hu m hm⟩
 obtain ⟨a0,ha0,hm4⟩:=(isCF (u:=u) hs18).exists_isMaxOn hne
  (f:=fun a=>inner ℝ a z) (by fun_prop)
 set M:=inner ℝ a0 z
 have hmax':∀a,Feas S v u a→ inner ℝ a z≤ M:=fun a ha=>hm4 ha
 suffices h:∀n,∀a,Feas S v u a→ inner ℝ a z=M→ S.card-(act S v u a).card=n →
   ∃τ∈cones S v u,z∈fC v τ from h _ a0 ha0 rfl rfl
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro a ha haM hn
  have hv2:∀(s:ℝ) (d w:E3),inner ℝ (a+s•d) w=inner ℝ a w+s*inner ℝ d w:=
   fun s d w=>by rw [ipAddL,ipSmL]
  rcases (caAL hg2 a).lt_or_eq with hlt | heq
  ·obtain ⟨d,hd0,hd⟩:=exP (v:=v) (act S v u a) hlt
   have hdz:inner ℝ d z=0:=by
    by_contra hne0
    obtain ⟨e,he,hez⟩:∃e:E3,(∀m∈act S v u a,inner ℝ e (v m)=0) ∧
      0< inner ℝ e z:=by
     rcases lt_or_gt_of_ne hne0 with h | h
     ·refine ⟨-d,fun m hm=>by rw [inner_neg_left,hd m hm,neg_zero],?_⟩
      rw[inner_neg_left];linarith
     ·exact ⟨d,hd,h⟩
    obtain ⟨s,hs,hs20⟩:=((evF ha fun m hm=>(he m hm).le).and
     self_mem_nhdsWithin).exists
    have:=hmax' _ hs
    rw[hv2] at this
    have hspos':(0:ℝ)< s:=hs20
    nlinarith
   obtain ⟨t,hf4,hsub,hc5⟩:=tilt ha hd (hs18 d hd0)
   have hle:=Finset.card_le_card (acS2 (S:=S) (v:=v) (u:=u) (a+t•d))
   exact ih _ (by omega) _ hf4 (by rw [hv2,hdz,mul_zero,add_zero,haM]) rfl
  ·refine ⟨_,meCO ha heq,?_⟩
   set A:=act S v u a
   have hli:=hg2 a
   haveI:Nonempty A:=by
    have:0< A.card:=by omega
    obtain ⟨m,hm⟩:=Finset.card_pos.1 this
    exact ⟨⟨m,hm⟩⟩
   have hsA:=hli.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_coe,finrank_euclideanSpace_fin];exact heq)
   have hz:z∈Submodule.span ℝ (Set.range fun m:A=> v m):=by
    rw[hsA];exact Submodule.mem_top
   obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
   have hcnn:∀k:A,0≤ c k:=by
    intro k
    by_contra hk
    push_neg at hk
    obtain ⟨d,hdk,hd⟩:=exD hli k.2
    have hdz:inner ℝ d z=c k:=by
     rw[←hc,inner_sum]
     rw[sum_eq_single k]
     ·rw [real_inner_smul_right,hdk,mul_one]
     ·intro m _ hmk
      rw[real_inner_smul_right,hd m m.2 (fun h=>hmk (Subtype.ext h)),mul_zero]
     ·simp
    have hs23:∀m∈A,inner ℝ (-d) (v m)≤0:=by
     intro m hm
     rw[inner_neg_left]
     by_cases hmk:m=k
     ·rw [hmk,hdk];norm_num
     ·rw [hd m hm hmk,neg_zero]
    obtain ⟨s,hs,hs20⟩:=((evF ha hs23).and self_mem_nhdsWithin).exists
    have:=hmax' _ hs
    rw[hv2,inner_neg_left,hdz] at this
    have hspos':(0:ℝ)< s:=hs20
    nlinarith
   refine ⟨fun m=>if h:m∈A then c ⟨m,h⟩ else 0,fun m hm=>by
    simp only[hm,dif_pos];exact hcnn _,?_⟩
   rw[←hc,←sum_coe_sort A]
   exact sum_congr rfl fun m _=>by simp
theorem inter {τ τ':Finset ι} (hτ:τ∈cones S v u) (hτ':τ'∈cones S v u):
  fC v τ∩fC v τ'=fC v (τ∩τ'):=by
 apply Set.Subset.antisymm
 ·rintro z ⟨⟨c,hc,hzc⟩,⟨d,hd,hzd⟩⟩
  obtain ⟨-,-,a,ha,rfl⟩:=mem_filter.1 hτ
  obtain ⟨-,-,a',ha',rfl⟩:=mem_filter.1 hτ'
  set A:=act S v u a
  set A':=act S v u a'
  have e1:inner ℝ a z=∑m∈A,c m*u m:=by
   rw[hzc,inner_sum]
   exact sum_congr rfl fun m hm=>by rw [real_inner_smul_right,(meA.1 hm).2]
  have e2:inner ℝ a z=∑m∈A',d m*inner ℝ a (v m):=by
   rw[hzd,inner_sum]
   exact sum_congr rfl fun m _=>by rw [real_inner_smul_right]
  have e3:inner ℝ a' z=∑m∈A',d m*u m:=by
   rw[hzd,inner_sum]
   exact sum_congr rfl fun m hm=>by rw [real_inner_smul_right,(meA.1 hm).2]
  have e4:inner ℝ a' z≤∑m∈A,c m*u m:=by
   rw[hzc,inner_sum]
   exact sum_le_sum fun m hm=>by
    rw[real_inner_smul_right]
    exact mulLeL (ha' m (acS2 a hm)) (hc m hm)
  have hsum:∑m∈A',d m*(u m-inner ℝ a (v m))=0:=by
   apply le_antisymm
   ·have:∑m∈A',d m*(u m-inner ℝ a (v m)) =
      ∑m∈A',d m*u m-∑m∈A',d m*inner ℝ a (v m):=by
     rw[←sum_sub_distrib]
     exact sum_congr rfl fun m _=>by ring
    linarith
   ·exact sum_nonneg fun m hm =>
     mul_nonneg (hd m hm) (by linarith [ha m (acS2 a' hm)])
  rw[sum_eq_zero_iff_of_nonneg fun m hm =>
   mul_nonneg (hd m hm) (by linarith [ha m (acS2 a' hm)])] at hsum
  have hz4:∀m∈A',m∉A→ d m=0:=by
   intro m hm hmA
   have hlt:inner ℝ a (v m)< u m:=
    lt_of_le_of_ne (ha m (acS2 a' hm)) fun h=>hmA (meA.2 ⟨acS2 a' hm,h⟩)
   rcases mul_eq_zero.1 (hsum m hm) with h | h
   ·exact h
   ·linarith
  refine ⟨d,fun m hm=>hd m (Finset.mem_inter.1 hm).2,?_⟩
  rw[hzd]
  symm
  apply sum_subset Finset.inter_subset_right
  intro m hm hmn
  have:m∉A:=fun h=>hmn (Finset.mem_inter.2 ⟨h,hm⟩)
  rw[hz4 m hm this,zero_smul]
 ·exact Set.subset_inter (fiCM Finset.inter_subset_left)
   (fiCM Finset.inter_subset_right)
theorem isSF (hg2:Generic S v u) (hs18:PoS S v) (hu:∀m∈S,0≤ u m):
  SF S v (cones S v u) where
 subset τ hτ:=Finset.mem_powerset.1 (mem_filter.1 hτ).1
 card τ hτ:=(mem_filter.1 hτ).2.1
 indep τ hτ:=by
  obtain ⟨-,-,a,-,rfl⟩:=mem_filter.1 hτ
  exact hg2 a
 complete z:=complete hg2 hs18 hu z
 inter τ hτ τ' hτ':=inter hτ hτ'
variable (S v u) in
def StW (B:Finset ι) (a:E3):Prop:=
 ∀m∈S,(m∈B→ inner ℝ a (v m)=u m)∧(m∉B→ inner ℝ a (v m)< u m)
variable (v) in
def HaD (B:Finset ι):Prop:=
 ∀j∈B,∃d:E3,inner ℝ d (v j)=1∧∀m∈B,m≠j→ inner ℝ d (v m)=0
lemma haDS {i:ι} (h:∃d:E3,inner ℝ d (v i)=1):HaD v {i}:=by
 intro j hj
 rw[Finset.mem_singleton] at hj
 subst hj
 obtain ⟨d,hd⟩:=h
 exact ⟨d,hd,fun m hm hmj=>absurd (Finset.mem_singleton.1 hm) hmj⟩
lemma haDP {i j:ι} (h1:∃d:E3,inner ℝ d (v i)=1∧inner ℝ d (v j)=0)
  (h2:∃d:E3,inner ℝ d (v j)=1∧inner ℝ d (v i)=0):HaD v {i,j}:=by
 intro l hl
 rcases Finset.mem_insert.1 hl with rfl | hl
 ·obtain ⟨d,hd1,hd2⟩:=h1
  refine ⟨d,hd1,fun m hm hml=>?_⟩
  rcases Finset.mem_insert.1 hm with rfl | hm
  ·exact absurd rfl hml
  ·rw [Finset.mem_singleton.1 hm];exact hd2
 ·rw [Finset.mem_singleton.1 hl]
  obtain ⟨d,hd1,hd2⟩:=h2
  refine ⟨d,hd1,fun m hm hml=>?_⟩
  rcases Finset.mem_insert.1 hm with rfl | hm
  ·exact hd2
  ·exact absurd (Finset.mem_singleton.1 hm) hml
lemma exCOA (hg2:Generic S v u) (hs18:PoS S v) {B:Finset ι}
  (hBS:B⊆S) (h:∃a,Feas S v u a∧∀m∈B,m∈S→ inner ℝ a (v m)=u m):
  ∃τ∈cones S v u,B⊆τ:=by
 obtain ⟨a,ha,hB⟩:=h
 exact exCS hg2 hs18 ha fun m hm =>
  meA.2 ⟨hBS hm,hB m hm (hBS hm)⟩
theorem evWP {k:ι→ℕ} (hk:∀m,1≤ k m) {B:Finset ι} {a0:E3}
  (hw3:StW S v u B a0) (hd16:HaD v B):
  ∀ᶠ t in 𝓝[>] (0:ℝ),∃a,Feas S v (fun m=> u m+t^k m) a ∧
   ∀m∈B,m∈S→ inner ℝ a (v m)=u m+t^k m:=by
 choose D hD1 hD2 using hd16
 set a:ℝ→ E3:=fun t=>a0+∑j∈B.attach,(t^k j.1)•D j.1 j.2 with ha_def
 have hv2:∀t m,inner ℝ (a t) (v m) =
   inner ℝ a0 (v m)+∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m):=by
  intro t m
  simp only[ha_def,ipAddL,sum_inner,ipSmL]
 have hB:∀t,∀m∈B,inner ℝ (a t) (v m)=inner ℝ a0 (v m)+t^k m:=by
  intro t m hm
  rw[hv2,sum_eq_single ⟨m,hm⟩]
  ·rw [hD1,mul_one]
  ·intro j _ hj
   rw[hD2 j.1 j.2 m hm (fun h=>hj (Subtype.ext h.symm)),mul_zero]
  ·simp
 have hev:∀ᶠ t in 𝓝[>] (0:ℝ),∀m∈S,m∉B →
   inner ℝ (a t) (v m)-(u m+t^k m)<0:=by
  rw[Filter.eventually_all_finset]
  intro m hm
  by_cases hmB:m∈B
  ·exact Filter.Eventually.of_forall fun _ h=>absurd hmB h
  have hlt:=(hw3 m hm).2 hmB
  have hc20:Continuous fun t:ℝ=>inner ℝ a0 (v m) +
    ∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m)-(u m+t^k m):=by fun_prop
  have h0:(fun t:ℝ=>inner ℝ a0 (v m) +
    ∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m)-(u m+t^k m)) 0 =
    inner ℝ a0 (v m)-u m:=by
   simp only
   rw[zero_pow (by have:=hk m;omega)]
   rw[sum_eq_zero fun j _=>by rw [zero_pow (by have:=hk j.1;omega),zero_mul]]
   ring
  have ht:Tendsto (fun t:ℝ=>inner ℝ a0 (v m) +
    ∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m)-(u m+t^k m)) (𝓝[>] 0)
    (𝓝 (inner ℝ a0 (v m)-u m)):=by
   rw[←h0];exact tendsto_nhdsWithin_of_tendsto_nhds (hc20.tendsto 0)
  filter_upwards [ht.eventually_lt_const (by linarith:inner ℝ a0 (v m)-u m<0)] with t ht
   hmB'
  rw[hv2];exact ht
 filter_upwards [hev] with t ht
 refine ⟨a t,fun m hm=>?_,fun m hm hmS=>?_⟩
 ·by_cases hmB:m∈B
  ·rw [hB t m hmB,(hw3 m hm).1 hmB]
  ·linarith [ht m hm hmB]
 ·rw [hB t m hm,(hw3 m hmS).1 hm]
lemma evNMF (F:Finset ℝ):∀ᶠ t in 𝓝[>] (0:ℝ),t∉F:=by
 have:∀ᶠ t in 𝓝[>] (0:ℝ),∀b∈F,t≠b:=by
  rw[Filter.eventually_all_finset]
  intro b _
  by_cases hb:b=0
  ·filter_upwards [self_mem_nhdsWithin] with t ht
   rw[hb];exact ne_of_gt ht
  ·exact nhdsWithin_le_nhds (eventually_ne_nhds (Ne.symm hb))
 filter_upwards [this] with t ht htF
 exact ht t htF rfl
lemma fiBP {k:ι→ℕ} (hk:∀m,1≤ k m) (hi8:Set.InjOn k (S:Set ι))
  {R:Finset ι} (hR:R⊆S) (hd6:¬LinearIndependent ℝ (fun m:R=> v m)):
  ∃F:Finset ℝ,∀t,t∉F→¬∃a:E3,∀m∈R,inner ℝ a (v m)=u m+t^k m:=by
 obtain ⟨g,hg,i0,hi0⟩:=Fintype.not_linearIndependent_iff.1 hd6
 set p:Polynomial ℝ:=∑i:R,Polynomial.C (g i) *
  (Polynomial.C (u i)+Polynomial.X^k i) with hp
 have hc13:p.coeff (k i0)=g i0:=by
  rw[hp,Polynomial.finset_sum_coeff]
  rw[sum_eq_single i0]
  ·rw [Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C,
    Polynomial.coeff_X_pow]
   have:=hk i0.1
   rw[if_neg (by omega)];simp
  ·intro i _ hi
   rw[Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C,
    Polynomial.coeff_X_pow]
   have h1:=hk i0.1
   have h2:k i0.1≠k i.1:=fun h =>
    hi (Subtype.ext (hi8 (hR i.2) (hR i0.2) h.symm))
   rw[if_neg (by omega),if_neg h2];ring
  ·simp
 have hp0:p≠0:=fun h=>hi0 (by rw [←hc13,h,Polynomial.coeff_zero])
 refine ⟨p.roots.toFinset,fun t ht ⟨a,ha⟩=>ht ?_⟩
 rw[Multiset.mem_toFinset,Polynomial.mem_roots hp0,Polynomial.IsRoot.def]
 have:p.eval t=inner ℝ a (∑i:R,g i•v i):=by
  rw[hp,Polynomial.eval_finset_sum,inner_sum]
  refine sum_congr rfl fun i _=>?_
  rw[real_inner_smul_right,ha i i.2]
  simp
 rw[this,hg,inner_zero_right]
theorem evG {k:ι→ℕ} (hk:∀m,1≤ k m) (hi8:Set.InjOn k (S:Set ι)):
  ∀ᶠ t in 𝓝[>] (0:ℝ),Generic S v (fun m=> u m+t^k m):=by
 have ha5:∀ᶠ t in 𝓝[>] (0:ℝ),∀R∈S.powerset,
   ¬LinearIndependent ℝ (fun m:R=> v m) →
    ¬∃a:E3,∀m∈R,inner ℝ a (v m)=u m+t^k m:=by
  rw[Filter.eventually_all_finset]
  intro R hR
  by_cases hd6:LinearIndependent ℝ (fun m:R=> v m)
  ·exact Filter.Eventually.of_forall fun _ h=>absurd hd6 h
  obtain ⟨F,hF⟩:=fiBP (u:=u) hk hi8 (Finset.mem_powerset.1 hR) hd6
  filter_upwards [evNMF F] with t ht _
  exact hF t ht
 filter_upwards [ha5] with t ht a
 by_contra hd6
 exact ht _ (Finset.mem_powerset.2 (acS2 a)) hd6 ⟨a,fun m hm=>(meA.1 hm).2⟩
end RegularFan
end
end RegularFan
section PolytopeFan
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma poSOB {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hb5:Bornology.IsBounded (poK S u h)) {x0:E3} (hx0:x0∈poK S u h):
  RegularFan.PoS S u:=by
 intro d hd
 by_contra hcon
 push_neg at hcon
 obtain ⟨R,hR⟩:=hb5.subset_closedBall 0
 have hd15:0<‖d‖:=normPos.2 hd
 set t:=(R+‖x0‖+1)/‖d‖ with ht
 have hR0:0≤ R:=by
  have:=hR hx0
  rw[Metric.mem_closedBall,dist_zero_right] at this
  linarith[normNN x0]
 have ht9:0≤ t:=by positivity
 have hm5:x0+t•d∈poK S u h:=by
  intro m hm
  rw[ipAddR,ipSmR]
  have h1:inner ℝ (u m) d≤0:=by rw [ipComm];exact hcon m hm
  have:=hx0 m hm
  have:=mul_nonpos_of_nonneg_of_nonpos ht9 h1
  linarith
 have h1:=hR hm5
 rw[Metric.mem_closedBall,dist_zero_right] at h1
 have h2:‖t•d‖=R+‖x0‖+1:=by
  rw[norm_smul,Real.norm_of_nonneg ht9,ht,div_mul_cancel₀ _ hd15.ne']
 have h3:‖t•d‖≤‖x0+t•d‖+‖x0‖:=by
  have:=norm_sub_le (x0+t•d) x0
  simp only[add_sub_cancel_left] at this
  linarith
 linarith
lemma evNA {S:Finset ι} {u:ι→ E3} {g:ι→ℝ}
  (hs18:RegularFan.PoS S u) {kk:ι→ℕ} (hk:∀m,1≤ kk m) {B:Finset ι}
  (hb3:¬∃a,RegularFan.Feas S u g a∧∀m∈B,inner ℝ a (u m)=g m):
  ∀ᶠ t in 𝓝[>] (0:ℝ),¬∃a,RegularFan.Feas S u (fun m=> g m+t^kk m) a ∧
   ∀m∈B,inner ℝ a (u m)=g m+t^kk m:=by
 set G:E3→ℝ:=fun a=>∑m∈S,max (inner ℝ a (u m)-g m) 0 +
  ∑m∈B,|inner ℝ a (u m)-g m| with hG
 have hGc:Continuous G:=by
  simp only[hG]
  fun_prop
 have hG0:∀a,0≤ G a:=fun a =>
  add_nonneg (sum_nonneg fun m _=>le_max_right _ _)
   (sum_nonneg fun m _=>abs_nonneg _)
 have hG1:∀a,0< G a:=by
  intro a
  rcases (hG0 a).lt_or_eq with h | h
  ·exact h
  ·exfalso
   apply hb3
   have h':=h.symm
   rw[hG,add_eq_zero_iff_of_nonneg (sum_nonneg fun m _=>le_max_right _ _)
    (sum_nonneg fun m _=>abs_nonneg _)] at h'
   obtain ⟨h1,h2⟩:=h'
   rw[sum_eq_zero_iff_of_nonneg fun m _=>le_max_right _ _] at h1
   rw[sum_eq_zero_iff_of_nonneg fun m _=>abs_nonneg _] at h2
   refine ⟨a,fun m hm=>?_,fun m hm=>?_⟩
   ·have:=h1 m hm
    have:=le_max_left (inner ℝ a (u m)-g m) 0
    linarith
   ·have:=h2 m hm
    rw[abs_eq_zero,sub_eq_zero] at this
    exact this
 set Kc:={a | RegularFan.Feas S u (fun m=> g m+1) a} with hKc
 have hK1:IsCompact Kc:=RegularFan.isCF hs18
 obtain ⟨δ,hδ,hδG⟩:∃δ>0,∀a∈Kc,δ≤ G a:=by
  rcases Kc.eq_empty_or_nonempty with he | hne
  ·exact ⟨1,one_pos,fun a ha=>by rw [he] at ha;exact absurd ha (Set.notMem_empty a)⟩
  ·obtain ⟨a0,ha0,hm8⟩:=hK1.exists_isMinOn hne hGc.continuousOn
   exact ⟨G a0,hG1 a0,fun a ha=>hm8 ha⟩
 set c:=min 1 (δ/(2*((S.card:ℝ)+B.card+1))) with hc
 have hc28:0< c:=lt_min one_pos (by positivity)
 filter_upwards [Ioo_mem_nhdsGT hc28] with t ht
 obtain ⟨ht0,htc⟩:=ht
 have ht1:t≤1:=le_trans htc.le (min_le_left _ _)
 have htδ:t<δ/(2*((S.card:ℝ)+B.card+1)):=lt_of_lt_of_le htc (min_le_right _ _)
 have hp9:∀m,t^kk m≤ t:=fun m=>by
  calc
   t^kk m≤ t^1:=pow_le_pow_of_le_one ht0.le ht1 (hk m)
   _=t:=pow_one t
 have hp01:∀m,0≤ t^kk m:=fun m=>by positivity
 rintro ⟨a,ha,hB⟩
 have haK:a∈Kc:=fun m hm=>by
  have:=ha m hm
  have:=hp9 m
  simp only at this ⊢
  linarith
 have h1:G a≤∑m∈S,t+∑m∈B,t:=by
  simp only[hG]
  gcongr with m hm m hm
  ·refine max_le ?_ ht0.le
   have:=ha m hm
   have:=hp9 m
   linarith
  ·rw [hB m hm,add_sub_cancel_left,abs_of_nonneg (hp01 m)]
   exact hp9 m
 rw[sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h1
 have h2:=hδG a haK
 have h3:((S.card:ℝ)+B.card)*t<δ:=by
  have hp8:(0:ℝ)<2*((S.card:ℝ)+B.card+1):=by positivity
  rw[lt_div_iff₀ hp8] at htδ
  nlinarith
 linarith
theorem poRF {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hb5:Bornology.IsBounded (poK S u h))
  (hf1:FaP S u h):
  ∃(c0:E3) (T:Finset (Finset ι)),(∀m∈S,inner ℝ (u m) c0< h m) ∧
   SF S u T∧(∀i∈S,∃τ∈T,i∈τ) ∧
   ∀τ∈T,∃x∈poK S u h,∀m∈τ,inner ℝ (u m) x=h m:=by
 have hS1:S.Nonempty:=by
  by_contra hS
  rw[Finset.not_nonempty_iff_eq_empty] at hS
  have:poK S u h=Set.univ:=by ext x;simp [poK,hS]
  rw[this] at hb5
  exact NormedSpace.unbounded_univ ℝ E3 hb5
 obtain ⟨i0,hi0⟩:=hS1
 have hw3:∀i∈S,∃x∈poK S u h,inner ℝ (u i) x=h i ∧
   ∀m∈S,m≠i→ inner ℝ (u m) x< h m:=by
  intro i hi
  obtain ⟨x,hxi,hxo⟩:=hf1 i hi
  refine ⟨x,fun m hm=>?_,hxi,hxo⟩
  by_cases hmi:m=i
  ·subst hmi;exact hxi.le
  ·exact (hxo m hm hmi).le
 obtain ⟨x0,hx0,-,-⟩:=hw3 i0 hi0
 have hs18:=poSOB hb5 hx0
 have hui0:u i0≠0:=by
  intro h0;have:=hu i0 hi0;rw [h0,norm_zero] at this;exact zero_ne_one this
 obtain ⟨j0,hj0,hj0pos⟩:=hs18 (-u i0) (neg_ne_zero.2 hui0)
 have hij:i0≠j0:=by
  rintro rfl
  rw[inner_neg_left,ipSelf,hu i0 hi0] at hj0pos
  norm_num at hj0pos
 obtain ⟨c0,hc0⟩:=exIP hf1 hi0 hj0 hij
 set h':ι→ℝ:=fun m=> h m-inner ℝ (u m) c0 with hh'
 have hh'pos:∀m∈S,0< h' m:=fun m hm=>by simp only [hh'];linarith [hc0 m hm]
 have hs11:∀a m,inner ℝ (u m) (a+c0)=inner ℝ a (u m)+inner ℝ (u m) c0:=by
  intro a m;rw [ipAddR,ipComm]
 obtain ⟨kk,hk,hkinj⟩:∃kk:ι→ℕ,(∀m,1≤ kk m)∧Set.InjOn kk (S:Set ι):=by
  refine ⟨fun m=>if h:m∈S then (S.equivFin ⟨m,h⟩:ℕ)+1 else 1,
   fun m=>by dsimp only;split_ifs<;>omega,?_⟩
  intro m hm m' hm' h
  simp only[Finset.mem_coe] at hm hm'
  simp only[hm,hm',dif_pos,add_left_inj] at h
  have:=S.equivFin.injective (Fin.ext h)
  simpa using this
 set Good:ℝ→ Finset ι→ Prop:=fun t B =>
  ∃a,RegularFan.Feas S u (fun m=> h' m+t^kk m) a ∧
   ∀m∈B,m∈S→ inner ℝ a (u m)=h' m+t^kk m with hGood
 have her:∀ᶠ t in 𝓝[>] (0:ℝ),∀i∈S,Good t {i}:=by
  rw[Filter.eventually_all_finset]
  intro i hi
  obtain ⟨x,-,hxi,hxo⟩:=hw3 i hi
  refine RegularFan.evWP hk (a0:=x-c0) ?_
   (RegularFan.haDS ⟨u i,?_⟩)
  ·intro m hm
   have e:inner ℝ (x-c0) (u m)=inner ℝ (u m) x-inner ℝ (u m) c0:=by
    rw[ipSubL,ipComm x,ipComm c0]
   refine ⟨fun hmB=>?_,fun hmB=>?_⟩
   ·rw [Finset.mem_singleton] at hmB;subst hmB
    rw[e,hxi]
   ·rw [Finset.mem_singleton] at hmB
    rw[e];simp only [hh'];linarith [hxo m hm hmB]
  ·rw [ipSelf,hu i hi];norm_num
 have heb:∀ᶠ t in 𝓝[>] (0:ℝ),∀B∈S.powerset,
   (¬∃a,RegularFan.Feas S u h' a∧∀m∈B,inner ℝ a (u m)=h' m) →
   ¬∃a,RegularFan.Feas S u (fun m=> h' m+t^kk m) a ∧
    ∀m∈B,inner ℝ a (u m)=h' m+t^kk m:=by
  rw[Filter.eventually_all_finset]
  intro B _
  by_cases hb3:∃a,RegularFan.Feas S u h' a∧∀m∈B,inner ℝ a (u m)=h' m
  ·exact Filter.Eventually.of_forall fun _ h=>absurd hb3 h
  ·filter_upwards [evNA hs18 hk hb3] with t ht _
   exact ht
 obtain ⟨t,ht,hg2,hr,hb⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0< t from self_mem_nhdsWithin).and
  ((RegularFan.evG (S:=S) (v:=u) (u:=h') hk hkinj).and
   (her.and heb))).exists
 have ht0:(0:ℝ)< t:=ht
 set g:ι→ℝ:=fun m=> h' m+t^kk m with hg
 have hg0:∀m∈S,0≤ g m:=fun m hm=>by
  have:=hh'pos m hm;have:0≤ t^kk m:=by positivity
  simp only[hg];linarith
 refine ⟨c0,RegularFan.cones S u g,hc0,RegularFan.isSF hg2 hs18 hg0,?_,?_⟩
 ·intro i hi
  obtain ⟨τ,hτ,hiτ⟩:=RegularFan.exCOA hg2 hs18
   (Finset.singleton_subset_iff.2 hi) (hr i hi)
  exact ⟨τ,hτ,hiτ (Finset.mem_singleton_self i)⟩
 ·intro τ hτ
  have hτ':=hτ
  simp only[RegularFan.cones,mem_filter] at hτ'
  obtain ⟨hτS,-,a,ha,hact⟩:=hτ'
  by_cases hg5:∃a,RegularFan.Feas S u h' a∧∀m∈τ,inner ℝ a (u m)=h' m
  ·obtain ⟨b,hb1,hb2⟩:=hg5
   refine ⟨b+c0,fun m hm=>?_,fun m hm=>?_⟩
   ·rw [hs11];have:=hb1 m hm;simp only [hh'] at this;linarith
   ·rw [hs11,hb2 m hm];simp only [hh'];ring
  ·exfalso
   apply hb τ hτS hg5
   refine ⟨a,ha,fun m hm=>?_⟩
   rw[←hact] at hm
   exact (RegularFan.meA.1 hm).2
end
end PolytopeFan
section FacetLinksProof
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*}
lemma peTS (a e d:E3) (ha:inner ℝ a d=0) (he:inner ℝ e d=0):
  ‖cr32 a e‖^2•d=inner ℝ (cr32 a e) d•cr32 a e:=by
 rw[noC3S,←ipSelf,←ipSelf]
 rw[inEC] at ha he
 ext k
 simp only[PiLp.smul_apply,smul_eq_mul,inEC]
 fin_cases k
 ·simp only [Fin.zero_eta,cr3AZ,cr3AO,cr3AT]
  linear_combination ((e 0*e 0+e 1*e 1+e 2*e 2)*a 0 -
   (a 0*e 0+a 1*e 1+a 2*e 2)*e 0)*ha +
   ((a 0*a 0+a 1*a 1+a 2*a 2)*e 0-(a 0*e 0+a 1*e 1+a 2*e 2)*a 0)*he
 ·simp only [Fin.mk_one,cr3AZ,cr3AO,cr3AT]
  linear_combination ((e 0*e 0+e 1*e 1+e 2*e 2)*a 1 -
   (a 0*e 0+a 1*e 1+a 2*e 2)*e 1)*ha +
   ((a 0*a 0+a 1*a 1+a 2*a 2)*e 1-(a 0*e 0+a 1*e 1+a 2*e 2)*a 1)*he
 ·simp only [Fin.reduceFinMk,cr3AZ,cr3AO,cr3AT]
  linear_combination ((e 0*e 0+e 1*e 1+e 2*e 2)*a 2 -
   (a 0*e 0+a 1*e 1+a 2*e 2)*e 2)*ha +
   ((a 0*a 0+a 1*a 1+a 2*a 2)*e 2-(a 0*e 0+a 1*e 1+a 2*e 2)*a 2)*he
lemma grEI {ui uj ub y:E3} (hui:‖ui‖=1) (huj:‖uj‖=1):
  (1-inner ℝ ui uj^2)*(inner ℝ ub y-inner ℝ ui ub*inner ℝ ui y) -
   (inner ℝ uj ub-inner ℝ ui uj*inner ℝ ui ub)*(inner ℝ uj y-inner ℝ ui uj*inner ℝ ui y) =
   vol3 ui uj ub*vol3 y ui uj:=by
 have hA:inner ℝ ui ui=1:=by rw [ipSelf,hui];norm_num
 have hB:inner ℝ uj uj=1:=by rw [ipSelf,huj];norm_num
 rw[inEC] at hA hB
 simp only[inEC,vol3]
 linear_combination (-((uj 0*uj 0+uj 1*uj 1+uj 2*uj 2) *
   (ub 0*y 0+ub 1*y 1+ub 2*y 2) -
   (uj 0*y 0+uj 1*y 1+uj 2*y 2)*(ub 0*uj 0+ub 1*uj 1+ub 2*uj 2)))*hA +
  (-((ub 0*y 0+ub 1*y 1+ub 2*y 2) -
   (ui 0*y 0+ui 1*y 1+ui 2*y 2)*(ub 0*ui 0+ub 1*ui 1+ub 2*ui 2)))*hB
lemma edHR {ui uj ub y:E3} (hui:‖ui‖=1) (huj:‖uj‖=1) {θ:ℝ}
  (hs:Real.sin θ≠0) (hnd:inner ℝ ui uj^2<1) (hnd':inner ℝ ui ub^2<1)
  (hsin:Real.sin θ*(√(1-inner ℝ ui uj^2)*√(1-inner ℝ ui ub^2))=vol3 ui uj ub)
  (hcos:Real.cos θ*(√(1-inner ℝ ui uj^2)*√(1-inner ℝ ui ub^2)) =
   inner ℝ uj ub-inner ℝ ui uj*inner ℝ ui ub):
  ((inner ℝ ub y-inner ℝ ui ub*inner ℝ ui y)/√(1-inner ℝ ui ub^2) -
   (inner ℝ uj y-inner ℝ ui uj*inner ℝ ui y)/√(1-inner ℝ ui uj^2)*Real.cos θ) /
    Real.sin θ=vol3 y ui uj/√(1-inner ℝ ui uj^2):=by
 set sj:=√(1-inner ℝ ui uj^2) with hsj_def
 set sb:=√(1-inner ℝ ui ub^2) with hsb_def
 have hsj:0< sj:=Real.sqrt_pos.2 (by linarith)
 have hsb:0< sb:=Real.sqrt_pos.2 (by linarith)
 have hsj2:sj^2=1-inner ℝ ui uj^2:=Real.sq_sqrt (by linarith)
 have hV:vol3 ui uj ub≠0:=by
  rw[←hsin];exact mul_ne_zero hs (mul_ne_zero hsj.ne' hsb.ne')
 have hsθ:Real.sin θ=vol3 ui uj ub/(sj*sb):=by
  rw[eq_div_iff (mul_ne_zero hsj.ne' hsb.ne')];exact hsin
 have hcθ:Real.cos θ=(inner ℝ uj ub-inner ℝ ui uj*inner ℝ ui ub)/(sj*sb):=by
  rw[eq_div_iff (mul_ne_zero hsj.ne' hsb.ne')];exact hcos
 have key:=grEI (ub:=ub) (y:=y) hui huj
 rw[←hsj2] at key
 rw[hsθ,hcθ]
 field_simp
 linear_combination key
lemma edHL {ui uj ua y:E3} (hui:‖ui‖=1) (huj:‖uj‖=1) {θ:ℝ}
  (hs:Real.sin θ≠0) (hnd:inner ℝ ui uj^2<1) (hnd':inner ℝ ui ua^2<1)
  (hsin:Real.sin θ*(√(1-inner ℝ ui ua^2)*√(1-inner ℝ ui uj^2))=vol3 ui ua uj)
  (hcos:Real.cos θ*(√(1-inner ℝ ui ua^2)*√(1-inner ℝ ui uj^2)) =
   inner ℝ ua uj-inner ℝ ui ua*inner ℝ ui uj):
  ((inner ℝ ua y-inner ℝ ui ua*inner ℝ ui y)/√(1-inner ℝ ui ua^2) -
   (inner ℝ uj y-inner ℝ ui uj*inner ℝ ui y)/√(1-inner ℝ ui uj^2)*Real.cos θ) /
    Real.sin θ=-vol3 y ui uj/√(1-inner ℝ ui uj^2):=by
 set sj:=√(1-inner ℝ ui uj^2) with hsj_def
 set sa:=√(1-inner ℝ ui ua^2) with hsa_def
 have hsj:0< sj:=Real.sqrt_pos.2 (by linarith)
 have hsa:0< sa:=Real.sqrt_pos.2 (by linarith)
 have hsj2:sj^2=1-inner ℝ ui uj^2:=Real.sq_sqrt (by linarith)
 have hV:vol3 ui ua uj≠0:=by
  rw[←hsin];exact mul_ne_zero hs (mul_ne_zero hsa.ne' hsj.ne')
 have hsθ:Real.sin θ=vol3 ui ua uj/(sa*sj):=by
  rw[eq_div_iff (mul_ne_zero hsa.ne' hsj.ne')];exact hsin
 have hcθ:Real.cos θ=(inner ℝ ua uj-inner ℝ ui ua*inner ℝ ui uj)/(sa*sj):=by
  rw[eq_div_iff (mul_ne_zero hsa.ne' hsj.ne')];exact hcos
 have key:=grEI (ub:=ua) (y:=y) hui huj
 rw[←hsj2,ipComm ua uj] at key
 have hs31:vol3 ui uj ua=-vol3 ui ua uj:=by unfold vol3;ring
 rw[hs31] at key
 rw[hsθ,hcθ]
 field_simp
 linear_combination key
lemma faID {S:Finset ι} {u:ι→ E3} {h:ι→ℝ} (hu:∀i∈S,‖u i‖=1)
  {i j a b:ι} (hi:i∈S) (hj:j∈S) (ha:a∈S) (hb:b∈S)
  (hnd:inner ℝ (u i) (u j)^2<1) {xm xp:E3}
  (hxm:xm∈poK S u h) (hx7:inner ℝ (u i) xm=h i) (hx8:inner ℝ (u j) xm=h j)
  (hx6:inner ℝ (u a) xm=h a)
  (hxp:xp∈poK S u h) (hxpi:inner ℝ (u i) xp=h i) (hxpj:inner ℝ (u j) xp=h j)
  (hxpb:inner ℝ (u b) xp=h b)
  (hva:0< vol3 (u i) (u a) (u j)) (hvb:0< vol3 (u i) (u j) (u b)):
  Metric.diam (pF S u h i∩pF S u h j) =
    vol3 (xp-xm) (u i) (u j)/√(1-inner ℝ (u i) (u j)^2) ∧
   0≤ vol3 (xp-xm) (u i) (u j) ∧
   xp-xm=(vol3 (xp-xm) (u i) (u j)/(1-inner ℝ (u i) (u j)^2)) •
    cr32 (u i) (u j):=by
 set A:=cr32 (u i) (u j) with hA_def
 set s2:=1-inner ℝ (u i) (u j)^2 with hs2_def
 have hs21:0< s2:=by linarith
 have hA2:‖A‖^2=s2:=by rw [hA_def,noC3S,hu i hi,hu j hj];ring
 have hp6:∀d,inner ℝ (u i) d=0→ inner ℝ (u j) d=0→ d=(inner ℝ A d/s2)•A:=by
  intro d h1 h2
  have:=peTS (u i) (u j) d h1 h2
  rw[←hA_def,hA2] at this
  rw[div_eq_inv_mul,mul_smul,←this,smul_smul,inv_mul_cancel₀ hs21.ne',one_smul]
 have hvA:∀x,vol3 x (u i) (u j)=inner ℝ A x:=by
  intro x;rw [hA_def,inC3];exact (vo3C x (u i) (u j)).symm
 have hAb:inner ℝ (u b) A=vol3 (u i) (u j) (u b):=by
  rw[ipComm,hA_def,inC3]
 have hAa:inner ℝ (u a) A=-vol3 (u i) (u a) (u j):=by
  rw[ipComm,hA_def,inC3];unfold vol3;ring
 set W:=vol3 (xp-xm) (u i) (u j) with hW_def
 have hd0:xp-xm=(W/s2)•A:=by
  rw[hW_def,hvA]
  exact hp6 _ (by rw [ipSubR,hxpi,hx7,sub_self])
   (by rw [ipSubR,hxpj,hx8,sub_self])
 have hW3:0≤ W:=by
  have h1:0≤ inner ℝ (u b) (xp-xm):=by
   rw[ipSubR,hxpb];linarith [hxm b hb]
  rw[hd0,ipSmR,hAb] at h1
  have:=nonneg_of_mul_nonneg_left h1 hvb
  exact (div_nonneg_iff.1 this).elim (fun h=> h.1) (fun h=>by linarith [h.2])
 have hs7:pF S u h i∩pF S u h j=segment ℝ xm xp:=by
  rw[segment_eq_image']
  ext y
  constructor
  ·rintro ⟨⟨hyK,hyi⟩,⟨-,hyj⟩⟩
   set μ:=inner ℝ A (y-xm)/s2 with hμ
   have hy:y-xm=μ•A:=hp6 _ (by rw [ipSubR,hyi,hx7,sub_self])
    (by rw [ipSubR,hyj,hx8,sub_self])
   have hμ0:0≤μ:=by
    have h1:inner ℝ (u a) (y-xm)≤0:=by
     rw[ipSubR,hx6];linarith [hyK a ha]
    rw[hy,ipSmR,hAa] at h1
    nlinarith
   have hμ1:μ≤ W/s2:=by
    have h1:inner ℝ (u b) (y-xp)≤0:=by
     rw[ipSubR,hxpb];linarith [hyK b hb]
    have:y-xp=(μ-W/s2)•A:=by
     rw[sub_smul,←hy,←hd0];abel
    rw[this,ipSmR,hAb] at h1
    nlinarith
   by_cases hW0:W=0
   ·refine ⟨0,⟨le_refl _,zero_le_one⟩,?_⟩
    have:μ=0:=by rw [hW0,zero_div] at hμ1;linarith
    rw[this,zero_smul,sub_eq_zero] at hy
    simp[hy]
   ·have hW4:0< W/s2:=div_pos (lt_of_le_of_ne hW3 (Ne.symm hW0)) hs21
    refine ⟨μ/(W/s2),⟨div_nonneg hμ0 hW4.le,(div_le_one hW4).2 hμ1⟩,?_⟩
    simp only
    rw[hd0,smul_smul,div_mul_cancel₀ _ hW4.ne',←hy]
    abel
  ·rintro ⟨t,⟨ht0,ht1⟩,rfl⟩
   have hl9:∀k,inner ℝ (u k) (xm+t•(xp-xm)) =
     (1-t)*inner ℝ (u k) xm+t*inner ℝ (u k) xp:=by
    intro k;rw [ipAddR,ipSmR,ipSubR];ring
   have hK:xm+t•(xp-xm)∈poK S u h:=by
    intro k hk
    rw[hl9]
    have:=hxm k hk;have:=hxp k hk
    nlinarith
   refine ⟨⟨hK,?_⟩,⟨hK,?_⟩⟩
   ·rw [hl9,hx7,hxpi];ring
   ·rw [hl9,hx8,hxpj];ring
 refine ⟨?_,hW3,hd0⟩
 rw[hs7,←convexHull_pair,convexHull_diam,Metric.diam_pair,dist_comm,distN,hd0,
  norm_smul,Real.norm_of_nonneg (div_nonneg hW3 hs21.le)]
 have hAn:‖A‖=√s2:=by rw [←hA2,Real.sqrt_sq (normNN _)]
 rw[hAn]
 have hsq:√s2^2=s2:=Real.sq_sqrt hs21.le
 have hs22:0<√s2:=Real.sqrt_pos.2 hs21
 rw[eq_div_iff hs22.ne',mul_assoc,←sq,hsq,div_mul_cancel₀ _ hs21.ne']
lemma noPC {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hf1:FaP S u h) (hu:∀i∈S,‖u i‖=1) {k a b:ι} (hk:k∈S)
  (ha:a∈S) (hb:b∈S) (hka:k≠a) (hkb:k≠b) {α β:ℝ} (hα:0≤α) (hβ:0≤β)
  (hc14:u k=α•u a+β•u b) {y:E3} (hyk:inner ℝ (u k) y=h k)
  (hya:inner ℝ (u a) y=h a) (hyb:inner ℝ (u b) y=h b):False:=by
 obtain ⟨x,hxk,hxo⟩:=hf1 k hk
 have hxa:=hxo a ha (Ne.symm hka)
 have hxb:=hxo b hb (Ne.symm hkb)
 have e1:inner ℝ (u k) x=α*inner ℝ (u a) x+β*inner ℝ (u b) x:=by
  rw[hc14,ipAddL,ipSmL,ipSmL]
 have e2:h k=α*h a+β*h b:=by
  rw[←hyk,←hya,←hyb,hc14,ipAddL,ipSmL,ipSmL]
 have hne:α≠0∨β≠0:=by
  by_contra hc
  push_neg at hc
  have:=hu k hk
  rw[hc14,hc.1,hc.2,zero_smul,zero_smul,add_zero,norm_zero] at this
  exact zero_ne_one this
 rcases hne with h1 | h1
 ·have:0<α:=lt_of_le_of_ne hα (Ne.symm h1)
  nlinarith
 ·have:0<β:=lt_of_le_of_ne hβ (Ne.symm h1)
  nlinarith
lemma faIS {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hf1:FaP S u h) {i j a b:ι} (hi:i∈S)
  (hj:j∈S) (ha:a∈S) (hb:b∈S) (hji:j≠i) (hja:j≠a) (hjb:j≠b)
  (hai:a≠i) (hbi:b≠i) (hV:vol3 (u i) (u a) (u b)≠0) {x:E3}
  (hx:x∈poK S u h) (hxi:inner ℝ (u i) x=h i) (hxa:inner ℝ (u a) x=h a)
  (hxb:inner ℝ (u b) x=h b) {γ α β:ℝ} (hα:0≤α) (hβ:0≤β)
  (hc14:u j=γ•u i+α•u a+β•u b):
  (pF S u h i∩pF S u h j).Subsingleton:=by
 have hl9:∀y,inner ℝ (u j) y =
   γ*inner ℝ (u i) y+α*inner ℝ (u a) y+β*inner ℝ (u b) y:=by
  intro y
  rw[hc14,ipAddL,ipAddL,ipSmL,ipSmL,
   ipSmL]
 have key:∀y∈pF S u h i∩pF S u h j,
   α*(h a-inner ℝ (u a) y)=0∧β*(h b-inner ℝ (u b) y)=0:=by
  rintro y ⟨⟨hyK,hyi⟩,⟨-,hyj⟩⟩
  have h1:=hl9 y
  have h2:=hl9 x
  have h3:=hx j hj
  have h4:0≤α*(h a-inner ℝ (u a) y):=mul_nonneg hα (by linarith [hyK a ha])
  have h5:0≤β*(h b-inner ℝ (u b) y):=mul_nonneg hβ (by linarith [hyK b hb])
  rw[hyj,hyi] at h1
  rw[hxi,hxa,hxb] at h2
  constructor<;>nlinarith
 rintro y1 hy1 y2 hy2
 obtain ⟨⟨hy1K,hy1i⟩,⟨-,hy1j⟩⟩:=hy1
 obtain ⟨⟨hy2K,hy2i⟩,⟨-,hy2j⟩⟩:=hy2
 have k1:=key y1 ⟨⟨hy1K,hy1i⟩,⟨hy1K,hy1j⟩⟩
 have k2:=key y2 ⟨⟨hy2K,hy2i⟩,⟨hy2K,hy2j⟩⟩
 by_cases hα0:α=0<;>by_cases hβ0:β=0
 ·
  exfalso
  rw[hα0,hβ0,zero_smul,zero_smul,add_zero,add_zero] at hc14
  by_cases hγ:0≤γ
  ·exact noPC hf1 hu hj hi hi hji hji hγ (le_refl 0)
    (by rw [hc14,zero_smul,add_zero]) hy1j hy1i hy1i
  ·push_neg at hγ
   obtain ⟨w,hwi,hwo⟩:=hf1 i hi
   have hw:=hwo j hj hji
   rw[hc14,ipSmL,hwi] at hw
   rw[hc14,ipSmL,hy1i] at hy1j
   linarith
 ·
  exfalso
  have hβp:0<β:=lt_of_le_of_ne hβ (Ne.symm hβ0)
  have hy1b:inner ℝ (u b) y1=h b:=by
   have:=k1.2
   rcases mul_eq_zero.1 this with h | h
   ·exact absurd h hβ0
   ·linarith
  rw[hα0,zero_smul,add_zero] at hc14
  by_cases hγ:0≤γ
  ·exact noPC hf1 hu hj hi hb hji hjb hγ hβ hc14 hy1j hy1i hy1b
  ·push_neg at hγ
   refine noPC hf1 hu hb hj hi (Ne.symm hjb) hbi (α:=1/β) (β:=-γ/β)
    (by positivity) (div_nonneg (by linarith) hβ) ?_ hy1b hy1j hy1i
   rw[hc14,smul_add,smul_smul,smul_smul,one_div,inv_mul_cancel₀ hβ0,one_smul,
    add_comm,←add_assoc,←add_smul]
   have:-γ/β+β⁻¹*γ=0:=by field_simp;ring
   rw[this,zero_smul,zero_add]
 ·
  exfalso
  have hαp:0<α:=lt_of_le_of_ne hα (Ne.symm hα0)
  have hy1a:inner ℝ (u a) y1=h a:=by
   have:=k1.1
   rcases mul_eq_zero.1 this with h | h
   ·exact absurd h hα0
   ·linarith
  rw[hβ0,zero_smul,add_zero] at hc14
  by_cases hγ:0≤γ
  ·exact noPC hf1 hu hj hi ha hji hja hγ hα hc14 hy1j hy1i hy1a
  ·push_neg at hγ
   refine noPC hf1 hu ha hj hi (Ne.symm hja) hai (α:=1/α) (β:=-γ/α)
    (by positivity) (div_nonneg (by linarith) hα) ?_ hy1a hy1j hy1i
   rw[hc14,smul_add,smul_smul,smul_smul,one_div,inv_mul_cancel₀ hα0,one_smul,
    add_comm,←add_assoc,←add_smul]
   have:-γ/α+α⁻¹*γ=0:=by field_simp;ring
   rw[this,zero_smul,zero_add]
 ·
  have ha1:inner ℝ (u a) y1=h a:=by
   rcases mul_eq_zero.1 k1.1 with h | h
   ·exact absurd h hα0
   ·linarith
  have ha2:inner ℝ (u a) y2=h a:=by
   rcases mul_eq_zero.1 k2.1 with h | h
   ·exact absurd h hα0
   ·linarith
  have hb1:inner ℝ (u b) y1=h b:=by
   rcases mul_eq_zero.1 k1.2 with h | h
   ·exact absurd h hβ0
   ·linarith
  have hb2:inner ℝ (u b) y2=h b:=by
   rcases mul_eq_zero.1 k2.2 with h | h
   ·exact absurd h hβ0
   ·linarith
  set d:=y2-y1 with hd
  have hdi:inner ℝ (u i) d=0:=by rw [hd,ipSubR,hy1i,hy2i,sub_self]
  have hda:inner ℝ (u a) d=0:=by rw [hd,ipSubR,ha1,ha2,sub_self]
  have hdb:inner ℝ (u b) d=0:=by rw [hd,ipSubR,hb1,hb2,sub_self]
  have hp:=peTS (u i) (u a) d hdi hda
  have hAb:inner ℝ (u b) (cr32 (u i) (u a))=vol3 (u i) (u a) (u b):=by
   rw[ipComm,inC3]
  have h1:=congrArg (fun v=>inner ℝ (u b) v) hp
  simp only[ipSmR,hdb,mul_zero,hAb] at h1
  have h2:inner ℝ (cr32 (u i) (u a)) d=0:=by
   rcases mul_eq_zero.1 h1.symm with h | h
   ·exact h
   ·exact absurd h hV
  rw[h2,zero_smul] at hp
  have hA:cr32 (u i) (u a)≠0:=by
   intro h0;rw [h0,inner_zero_right] at hAb;exact hV hAb.symm
  have hA2:‖cr32 (u i) (u a)‖^2≠0:=by positivity
  have:=(smul_eq_zero.1 hp).resolve_left hA2
  rw[hd,sub_eq_zero] at this
  exact this.symm
lemma inC3C (a b v:E3):
  inner ℝ (cr32 a b) (cr32 a v) =
   inner ℝ a a*inner ℝ b v-inner ℝ a v*inner ℝ a b:=by
 simp only[inEC,cr3AZ,cr3AO,cr3AT];ring
lemma moPS {k m:ℕ} (hm:m< k):((m+1)%k+k-1)%k=m:=by
 rcases Nat.lt_or_ge (m+1) k with h | h
 ·rw [Nat.mod_eq_of_lt h,show m+1+k-1=m+k by omega,Nat.add_mod_right,
   Nat.mod_eq_of_lt hm]
 ·have:m+1=k:=by omega
  rw[this,Nat.mod_self,show 0+k-1=m by omega,Nat.mod_eq_of_lt hm]
lemma suMP {k m:ℕ} (hm:m< k):((m+k-1)%k+1)%k=m:=by
 have hk:0< k:=by omega
 rcases Nat.eq_zero_or_pos m with h0 | hp8
 ·subst h0
  rw[show 0+k-1=k-1 by omega,Nat.mod_eq_of_lt (show k-1< k by omega),
   Nat.sub_add_cancel hk,Nat.mod_self]
 ·rw [show m+k-1=(m-1)+k by omega,Nat.add_mod_right,
   Nat.mod_eq_of_lt (by omega:m-1< k),Nat.sub_add_cancel hp8,Nat.mod_eq_of_lt hm]
lemma suRPM (k:ℕ) (G:ℕ→ℝ):
  ∑m∈range k,G ((m+k-1)%k)=∑m∈range k,G m:=by
 rw[←suRSM k (fun m=> G ((m+k-1)%k))]
 refine sum_congr rfl fun m hm=>?_
 rw[moPS (mem_range.1 hm)]
lemma poFEP (k:ℕ) (θ p:ℕ→ℝ):poF k θ p=poB k θ p p:=by
 unfold poF poB
 refine sum_congr rfl fun m _=>?_
 unfold eF edB
 ring
lemma faAP {S:Finset ι} {u:ι→ E3} {h:ι→ℝ} (hu:∀i∈S,‖u i‖=1)
  (hf1:FaP S u h) {i:ι} (hi:i∈S) (c0:E3) {k:ℕ}
  {nbr:ι→ℕ→ι} {θ:ℕ→ℝ} (hk:0< k) (x:ℕ→ E3)
  (hxi:∀m< k,inner ℝ (u i) (x m)=h i)
  (hxj:∀m< k,inner ℝ (u (nbr i m)) (x m)=h (nbr i m))
  (hxb:∀m< k,inner ℝ (u (nbr i ((m+1)%k))) (x m)=h (nbr i ((m+1)%k)))
  (hm5:∀m< k,nbr i m∈S.erase i)
  (hnd:∀m< k,inner ℝ (u i) (u (nbr i m))^2<1)
  (hl7:∀m< k,edL k θ (lS u nbr i (fun l=> h l-inner ℝ (u l) c0)) m =
   vol3 (x m-x ((m+k-1)%k)) (u i) (u (nbr i m)) /
    √(1-inner ℝ (u i) (u (nbr i m))^2))
  (hW:∀m< k,0≤ vol3 (x m-x ((m+k-1)%k)) (u i) (u (nbr i m)))
  (hdir:∀m< k,x m-x ((m+k-1)%k) =
   (vol3 (x m-x ((m+k-1)%k)) (u i) (u (nbr i m)) /
    (1-inner ℝ (u i) (u (nbr i m))^2))•cr32 (u i) (u (nbr i m)))
  (hs6:∀d:E3,∃m< k,∃γ α β:ℝ,0≤α∧0≤β ∧
   d=γ•u i+α•u (nbr i m)+β•u (nbr i ((m+1)%k))):
  0< poF k θ (lS u nbr i (fun l=> h l-inner ℝ (u l) c0)):=by
 set h':ι→ℝ:=fun l=> h l-inner ℝ (u l) c0 with hh'
 set p:=lS u nbr i h' with hp
 have haa:inner ℝ (u i) (u i)=1:=by rw [ipSelf,hu i hi];norm_num
 obtain ⟨w,hwi,hwo⟩:=hf1 i hi
 set v:=w-c0 with hv
 set z:=cr32 (u i) v with hz
 set c:ℕ→ℝ:=fun m=>inner ℝ (u i) (u (nbr i m)) with hc
 set W:ℕ→ℝ:=fun m=>vol3 (x m-x ((m+k-1)%k)) (u i) (u (nbr i m)) with hWdef
 set lam:ℕ→ℝ:=fun m=> W m/(1-c m^2) with hl3
 have hs2:∀m< k,0<1-c m^2:=fun m hm=>by simp only [hc];linarith [hnd m hm]
 have hjS:∀m< k,nbr i m∈S:=fun m hm=>(mem_erase.1 (hm5 m hm)).2
 have hji:∀m< k,nbr i m≠i:=fun m hm=>(mem_erase.1 (hm5 m hm)).1
 have hg1:∀m< k,0< h (nbr i m)-inner ℝ (u (nbr i m)) w:=fun m hm=>by
  have:=hwo (nbr i m) (hjS m hm) (hji m hm);linarith
 have ht5:∀m< k,edL k θ p m*p m =
   lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w) +
    inner ℝ (x m-x ((m+k-1)%k)) z:=by
  intro m hm
  have hsq:√(1-c m^2)^2=1-c m^2:=Real.sq_sqrt (hs2 m hm).le
  have hs20:0<√(1-c m^2):=Real.sqrt_pos.2 (hs2 m hm)
  have hz':inner ℝ (x m-x ((m+k-1)%k)) z =
    lam m*(inner ℝ (u (nbr i m)) v-c m*inner ℝ (u i) v):=by
   rw[hdir m hm,ipSmL,hz,inC3C,haa]
   simp only[hl3,hWdef,hc]
   ring
  rw[hl7 m hm,hz']
  have e2:lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w) +
    lam m*(inner ℝ (u (nbr i m)) v-c m*inner ℝ (u i) v) =
    lam m*(h' (nbr i m)-c m*h' i):=by
   simp only[hh',hv,ipSubR,hwi];ring
  rw[e2]
  show W m/√(1-c m^2)*((h' (nbr i m)-c m*h' i)/√(1-c m^2)) =
   lam m*(h' (nbr i m)-c m*h' i)
  rw[div_mul_div_comm,←sq,hsq]
  simp only[hl3]
  ring
 have hs29:∑m∈range k,inner ℝ (x m-x ((m+k-1)%k)) z=0:=by
  simp only[ipSubL,sum_sub_distrib]
  rw[suRPM k (fun m=>inner ℝ (x m) z),sub_self]
 have hpf:poF k θ p =
   ∑m∈range k,lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w):=by
  rw[poFEP,poBES,
   sum_congr rfl fun m hm=>ht5 m (mem_range.1 hm),sum_add_distrib,
   hs29,add_zero]
 have hl01:∀m< k,0≤ lam m:=fun m hm=>div_nonneg (hW m hm) (hs2 m hm).le
 rw[hpf]
 by_contra hcon
 push_neg at hcon
 have hz4:∀m< k,lam m=0:=by
  intro m hm
  have hle:=sum_eq_zero_iff_of_nonneg
   (s:=range k) (f:=fun m=>lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w))
   (fun m hm=>mul_nonneg (hl01 m (mem_range.1 hm)) (hg1 m (mem_range.1 hm)).le)
  have hs04:∑m∈range k,lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w)=0:=
   le_antisymm hcon (sum_nonneg fun m hm =>
    mul_nonneg (hl01 m (mem_range.1 hm)) (hg1 m (mem_range.1 hm)).le)
  have:=hle.1 hs04 m (mem_range.2 hm)
  rcases mul_eq_zero.1 this with h1 | h1
  ·exact h1
  ·exact absurd h1 (hg1 m hm).ne'
 have hs23:∀m< k,x m=x ((m+k-1)%k):=by
  intro m hm
  have:=hdir m hm
  have h0:W m/(1-c m^2)=0:=hz4 m hm
  simp only[hWdef,hc] at h0
  rw[h0,zero_smul,sub_eq_zero] at this
  exact this
 have ha5:∀m< k,x m=x 0:=by
  intro m
  induction m with
  | zero=>intro _;rfl
  | succ n ih =>
   intro hn
   rw[hs23 (n+1) hn,show n+1+k-1=n+k by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega:n< k)]
   exact ih (by omega)
 obtain ⟨m,hm,γ,α,β,hα,hβ,hd⟩:=hs6 (w-x 0)
 have hm1:(m+1)%k< k:=Nat.mod_lt _ hk
 have hda:inner ℝ (u (nbr i m)) (w-x 0)<0:=by
  rw[ipSubR,←ha5 m hm,hxj m hm];linarith [hg1 m hm]
 have hdb:inner ℝ (u (nbr i ((m+1)%k))) (w-x 0)<0:=by
  rw[ipSubR,←ha5 m hm,hxb m hm];linarith [hg1 _ hm1]
 have hdi:inner ℝ (u i) (w-x 0)=0:=by
  rw[ipSubR,hwi,hxi 0 hk,sub_self]
 have hn9:‖w-x 0‖^2=α*inner ℝ (u (nbr i m)) (w-x 0) +
   β*inner ℝ (u (nbr i ((m+1)%k))) (w-x 0):=by
  rw[←ipSelf]
  conv_lhs=>arg 2;rw [hd]
  rw[ipAddL,ipAddL,ipSmL,ipSmL,
   ipSmL,hdi]
  ring
 have h1:‖w-x 0‖^2≤0:=by
  rw[hn9]
  have:=mul_nonpos_of_nonneg_of_nonpos hα hda.le
  have:=mul_nonpos_of_nonneg_of_nonpos hβ hdb.le
  linarith
 have h2:w-x 0=0:=by
  have:=sq_nonneg ‖w-x 0‖
  exact norm_eq_zero.1 (by nlinarith)
 rw[h2,inner_zero_right] at hda
 exact lt_irrefl _ hda
lemma vo3SL2 (a b c d:E3):vol3 (a-b) c d=vol3 a c d-vol3 b c d:=by
 simp only[vol3,PiLp.sub_apply];ring
theorem poFLP {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hb5:Bornology.IsBounded (poK S u h))
  (hf1:FaP S u h):
  ∃h':ι→ℝ,(∀i∈S,0< h' i) ∧
   ∃(k:ι→ℕ) (nbr:ι→ℕ→ι) (θ:ι→ℕ→ℝ) (T:Finset (ι×ι×ι)),
    (∀i∈S,VaG (k i) (θ i))∧LiD S u k nbr θ T ∧
    (∀i∈S,∀m< k i,nbr i m∈S.erase i) ∧
    (∀i∈S,∀m< k i,∀m'< k i,nbr i m=nbr i m'→ m=m') ∧
    (∀i∈S,∀m< k i,edL (k i) (θ i) (lS u nbr i h') m =
     Metric.diam (pF S u h i∩pF S u h (nbr i m))) ∧
    (∀i∈S,∀j∈S.erase i,(∀m< k i,nbr i m≠j) →
     Metric.diam (pF S u h i∩pF S u h j)=0) ∧
    (∀i∈S,0< poF (k i) (θ i) (lS u nbr i h')):=by
 obtain ⟨c0,T,hc0,hf2,hu5,hv4⟩:=poRF hu hb5 hf1
 choose! vx hvxK hvx using hv4
 obtain ⟨k,nbr,θ,T',hv2,hL,hm5,hi8,hc16,hp8,hs6⟩:=hf2.exL hu hu5
 set h':ι→ℝ:=fun l=> h l-inner ℝ (u l) c0 with hh'
 set X:ι→ℕ→ E3:=fun i m=>vx {i,nbr i m,nbr i ((m+1)%k i)} with hX
 have hk8:∀i∈S,0< k i:=fun i hi=>by have:=(hv2 i hi).three_le;omega
 have hm1:∀i∈S,∀m< k i,(m+1)%k i< k i:=fun i hi m _ =>
  Nat.mod_lt _ (hk8 i hi)
 have hXK:∀i∈S,∀m< k i,X i m∈poK S u h:=fun i hi m hm =>
  hvxK _ (hc16 i hi m hm)
 have hXi:∀i∈S,∀m< k i,inner ℝ (u i) (X i m)=h i:=fun i hi m hm =>
  hvx _ (hc16 i hi m hm) i (by simp)
 have hXj:∀i∈S,∀m< k i,inner ℝ (u (nbr i m)) (X i m)=h (nbr i m):=fun i hi m hm =>
  hvx _ (hc16 i hi m hm) _ (by simp)
 have hXb:∀i∈S,∀m< k i,inner ℝ (u (nbr i ((m+1)%k i))) (X i m) =
   h (nbr i ((m+1)%k i)):=fun i hi m hm=>hvx _ (hc16 i hi m hm) _ (by simp)
 have hnS:∀i∈S,∀m< k i,nbr i m∈S:=fun i hi m hm =>
  (mem_erase.1 (hm5 i hi m hm)).2
 have hl10:∀i∈S,∀l (y:E3),inner ℝ (u i) y=h i→ inner ℝ (u (nbr i l)) y =
   h (nbr i l)→ lS u nbr i h' l =
    (inner ℝ (u (nbr i l)) (y-c0)-inner ℝ (u i) (u (nbr i l))*inner ℝ (u i) (y-c0)) /
     √(1-inner ℝ (u i) (u (nbr i l))^2):=by
  intro i hi l y hyi hyl
  simp only[lS,hh',ipSubR,hyi,hyl]
 have hE:∀i∈S,∀m< k i,
   edL (k i) (θ i) (lS u nbr i h') m =
    vol3 (X i m-X i ((m+k i-1)%k i)) (u i) (u (nbr i m)) /
     √(1-inner ℝ (u i) (u (nbr i m))^2) ∧
   Metric.diam (pF S u h i∩pF S u h (nbr i m)) =
    vol3 (X i m-X i ((m+k i-1)%k i)) (u i) (u (nbr i m)) /
     √(1-inner ℝ (u i) (u (nbr i m))^2) ∧
   0≤ vol3 (X i m-X i ((m+k i-1)%k i)) (u i) (u (nbr i m)) ∧
   X i m-X i ((m+k i-1)%k i) =
    (vol3 (X i m-X i ((m+k i-1)%k i)) (u i) (u (nbr i m)) /
     (1-inner ℝ (u i) (u (nbr i m))^2))•cr32 (u i) (u (nbr i m)):=by
  intro i hi m hm
  set mp:=(m+k i-1)%k i with hmp_def
  have hmp:mp< k i:=Nat.mod_lt _ (hk8 i hi)
  have hmpm:(mp+1)%k i=m:=suMP hm
  have hva:0< vol3 (u i) (u (nbr i mp)) (u (nbr i m)):=by
   have:=hp8 i hi mp hmp;rwa [hmpm] at this
  have hvb:=hp8 i hi m hm
  have hX1:inner ℝ (u (nbr i m)) (X i mp)=h (nbr i m):=by
   have:=hXb i hi mp hmp;rwa [hmpm] at this
  obtain ⟨hd9,hW,hdir⟩:=faID hu hi (hnS i hi m hm) (hnS i hi mp hmp)
   (hnS i hi _ (hm1 i hi m hm)) (hL.nondeg i hi m hm) (hXK i hi mp hmp) (hXi i hi mp hmp)
   hX1 (hXj i hi mp hmp) (hXK i hi m hm) (hXi i hi m hm) (hXj i hi m hm) (hXb i hi m hm)
   hva hvb
  refine ⟨?_,hd9,hW,hdir⟩
  have t2:(lS u nbr i h' ((m+1)%k i) -
    lS u nbr i h' m*Real.cos (θ i m))/Real.sin (θ i m) =
    vol3 (X i m-c0) (u i) (u (nbr i m))/√(1-inner ℝ (u i) (u (nbr i m))^2):=by
   rw[hl10 i hi _ (X i m) (hXi i hi m hm) (hXb i hi m hm),
    hl10 i hi m (X i m) (hXi i hi m hm) (hXj i hi m hm)]
   exact edHR (hu i hi) (hu _ (hnS i hi m hm)) (hL.sin_ne i hi m hm)
    (hL.nondeg i hi m hm) (hL.nondeg i hi _ (hm1 i hi m hm)) (hL.sin_eq i hi m hm)
    (hL.cos_eq i hi m hm)
  have t1:(lS u nbr i h' mp-lS u nbr i h' m*Real.cos (θ i mp)) /
    Real.sin (θ i mp) =
    -vol3 (X i mp-c0) (u i) (u (nbr i m))/√(1-inner ℝ (u i) (u (nbr i m))^2):=by
   rw[hl10 i hi mp (X i mp) (hXi i hi mp hmp) (hXj i hi mp hmp),
    hl10 i hi m (X i mp) (hXi i hi mp hmp) hX1]
   have hs:=hL.sin_eq i hi mp hmp
   have hc:=hL.cos_eq i hi mp hmp
   rw[hmpm] at hs hc
   exact edHL (hu i hi) (hu _ (hnS i hi m hm)) (hL.sin_ne i hi mp hmp)
    (hL.nondeg i hi m hm) (hL.nondeg i hi mp hmp) hs hc
  unfold edL
  rw[←hmp_def,t1,t2,vo3SL2 (X i m) (X i mp)]
  rw[vo3SL2 (X i m) c0,vo3SL2 (X i mp) c0]
  ring
 refine ⟨h',fun i hi=>by simp only [hh'];linarith [hc0 i hi],k,nbr,θ,T',hv2,hL,hm5,
  hi8,fun i hi m hm=>(hE i hi m hm).1.trans (hE i hi m hm).2.1.symm,?_,?_⟩
 ·intro i hi j hj hnot
  obtain ⟨hji,hjS⟩:=mem_erase.1 hj
  obtain ⟨m,hm,γ,α,β,hα,hβ,hc14⟩:=hs6 i hi (u j)
  have hb:=hm1 i hi m hm
  apply Metric.diam_subsingleton
  exact faIS hu hf1 hi hjS (hnS i hi m hm) (hnS i hi _ hb) hji
   (Ne.symm (hnot m hm)) (Ne.symm (hnot _ hb)) (mem_erase.1 (hm5 i hi m hm)).1
   (mem_erase.1 (hm5 i hi _ hb)).1 (hp8 i hi m hm).ne' (hXK i hi m hm)
   (hXi i hi m hm) (hXj i hi m hm) (hXb i hi m hm) hα hβ hc14
 ·intro i hi
  exact faAP hu hf1 hi c0 (hk8 i hi) (X i) (hXi i hi) (hXj i hi) (hXb i hi)
   (hm5 i hi) (hL.nondeg i hi) (fun m hm=>(hE i hi m hm).1)
   (fun m hm=>(hE i hi m hm).2.2.1) (fun m hm=>(hE i hi m hm).2.2.2) (hs6 i hi)
end
end FacetLinksProof
section FanTheorem
open scoped BigOperators
noncomputable section
open Classical
variable {ι:Type*}
theorem noNPO4 {S:Finset ι} {W:ι→ι→ℝ}
  (ha7:∀ε>0,∃M:ι→ι→ℝ,NoNP S M ∧
   ∀i∈S,∀j∈S,|M i j-W i j|<ε):
  NoNP S W:=by
 intro f g hn4
 obtain ⟨hA,hD⟩:=grONP hn4
 choose M hM hMW using fun n:ℕ=>ha7 (1/((n:ℝ)+1)) (by positivity)
 have hc22:∀i∈S,∀j∈S,
   Filter.Tendsto (fun n=> M n i j) Filter.atTop (nhds (W i j)):=by
  intro i hi j hj
  rw[Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_one_div_lt hε
  refine ⟨N,fun n hn=>?_⟩
  rw[Real.dist_eq]
  calc
   |M n i j-W i j|<1/((n:ℝ)+1):=hMW n i hi j hj
   _≤1/((N:ℝ)+1):=by
     gcongr
   _<ε:=hN
 have hb6:∀p q:ι→ℝ,Filter.Tendsto (fun n=>biF S (M n) p q) Filter.atTop
   (nhds (biF S W p q)):=by
  intro p q
  unfold biF
  refine tendsto_finset_sum _ fun i hi=>tendsto_finset_sum _ fun j hj=>?_
  exact ((hc22 i hi j hj).mul tendsto_const_nhds).mul tendsto_const_nhds
 have hAt:=hb6 f f
 have hCt:=hb6 g g
 have hBt:=(hb6 f g).add (hb6 g f)
 have hDt:=((tendsto_const_nhds (x:=(4:ℝ))).mul hAt |>.mul hCt).sub (hBt.pow 2)
 have e1:=hAt.eventually (gt_mem_nhds hA)
 have e2:=hDt.eventually (lt_mem_nhds hD)
 obtain ⟨n,hn1,hn2⟩:=(e1.and e2).exists
 apply hM n f g
 intro a b hab
 rw[quFC]
 have:=biNOD hn1 hn2 a b hab
 linarith
theorem noNPO {S:Finset ι} {W:ι→ι→ℝ} (r:ι→ℝ)
  (hr:∀i∈S,r i≠0) (h:NoNP S (fun i j=> r i*W i j*r j)):
  NoNP S W:=by
 intro f g hn4
 apply h (fun i=> f i/r i) (fun i=> g i/r i)
 intro a b hab
 have:=hn4 a b hab
 convert this using 1
 unfold quF
 refine sum_congr rfl fun i hi=>sum_congr rfl fun j hj=>?_
 have hri:=hr i hi
 have hrj:=hr j hj
 field_simp
theorem poHC {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hb5:Bornology.IsBounded (poK S u h))
  (hf1:FaP S u h):
  ∀U⊆S,U.Nonempty→ U≠S→∃i∈U,∃j∈S,j∉U∧poH S u h i j<0:=
 poHCA hu hb5 hf1
theorem poFL {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hb5:Bornology.IsBounded (poK S u h))
  (hf1:FaP S u h):
  ∃h':ι→ℝ,(∀i∈S,0< h' i) ∧
   ∃(k:ι→ℕ) (nbr:ι→ℕ→ι) (θ:ι→ℕ→ℝ) (T:Finset (ι×ι×ι)),
    (∀i∈S,VaG (k i) (θ i))∧LiD S u k nbr θ T ∧
    (∀i∈S,∀m< k i,nbr i m∈S.erase i) ∧
    (∀i∈S,∀m< k i,∀m'< k i,nbr i m=nbr i m'→ m=m') ∧
    (∀i∈S,∀m< k i,edL (k i) (θ i) (lS u nbr i h') m =
     Metric.diam (pF S u h i∩pF S u h (nbr i m))) ∧
    (∀i∈S,∀j∈S.erase i,(∀m< k i,nbr i m≠j) →
     Metric.diam (pF S u h i∩pF S u h j)=0) ∧
    (∀i∈S,0< poF (k i) (θ i) (lS u nbr i h')):=
 poFLP hu hb5 hf1
theorem poFF {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hb5:Bornology.IsBounded (poK S u h))
  (hf1:FaP S u h):
  ∃h':ι→ℝ,(∀i∈S,0< h' i) ∧
   ∃(k:ι→ℕ) (θ:ι→ℕ→ℝ) (G:ι→(ι→ℝ)→ℕ→ℝ),
    (∀i∈S,VaG (k i) (θ i)) ∧
    (∀f:ι→ℝ,∀i∈S,-∑j∈S,poH S u h i j*f j =
     poB (k i) (θ i) (G i h') (G i f)) ∧
    (∀f:ι→ℝ,-quF S (poH S u h) f =
     ∑i∈S,h' i*poF (k i) (θ i) (G i f)) ∧
    (∀i∈S,0< poF (k i) (θ i) (G i h')):=by
 obtain ⟨h',hh',k,nbr,θ,T,hθ,hL,hm5,hi8,hl7,hz4,ha8⟩:=
  poFL hu hb5 hf1
 have hr8:∀f:ι→ℝ,∀i∈S,-∑j∈S,poH S u h i j*f j =
   poB (k i) (θ i) (lS u nbr i h') (lS u nbr i f):=
  fun f i hi=>faROE h' hi (hm5 i hi) (hi8 i hi) (hl7 i hi) (hz4 i hi) f
 exact ⟨h',hh',k,θ,fun i f=>lS u nbr i f,hθ,hr8,
  faFSO hL _ h' hr8,ha8⟩
theorem poHNN {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hb5:Bornology.IsBounded (poK S u h))
  (hf1:FaP S u h):
  NoNP S (poH S u h):=by
 obtain ⟨h',hh',k,θ,G,hθ,hr8,hsym,ha8⟩:=poFF hu hb5 hf1
 exact noNPO2 (poHS S u h)
  (fun i _ j _ hij=>poHON S u h hij)
  (poHC hu hb5 hf1) h' hh' k θ hθ G hr8 hsym ha8
theorem faSE {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
  (hf2:SF S u T) (hu:∀i∈S,‖u i‖=1) (hu5:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} (hWs:∀i j,W i j=W j i)
  (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (hs30:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (hk5:∀i∈S,∑j∈S,W i j•u j=0):
  ∃(g:Finset ι→ E3) (h:ι→ℝ),FaS S u T W g h:=by
 obtain ⟨g,hg⟩:=faGE hf2 hu5 hWs hs30 hk5
 obtain ⟨h,hs⟩:=hg.faS hf2 hu hu5 hn4
 exact ⟨g,h,hs⟩
theorem faMA {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
  (hf2:SF S u T) (hu:∀i∈S,‖u i‖=1)
  (hi8:∀i∈S,∀j∈S,u i=u j→ i=j) (hu5:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} (hWs:∀i j,W i j=W j i)
  (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (hs30:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (hk5:∀i∈S,∑j∈S,W i j•u j=0):
  ∀ε>0,∃h:ι→ℝ,Bornology.IsBounded (poK S u h)∧FaP S u h ∧
   ∀i∈S,∀j∈S,|poH S u h i j-W i j|<ε:=by
 obtain ⟨g,h,hs⟩:=faSE hf2 hu hu5 hWs hn4 hs30 hk5
 exact hf2.maAOS hu hi8 hu5 hs30 hk5 hs
theorem faTU {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
  (hf2:SF S u T) (hu:∀i∈S,‖u i‖=1)
  (hi8:∀i∈S,∀j∈S,u i=u j→ i=j) (hu5:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} (hWs:∀i j,W i j=W j i)
  (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (hs30:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (hk5:∀i∈S,∑j∈S,W i j•u j=0):
  NoNP S W:=by
 apply noNPO4
 intro ε hε
 obtain ⟨h,hb5,hf1,hclose⟩:=faMA hf2 hu hi8 hu5 hWs hn4 hs30 hk5 ε hε
 exact ⟨_,poHNN hu hb5 hf1,hclose⟩
theorem faT {S:Finset ι} {v:ι→ E3} {T:Finset (Finset ι)}
  (hf2:SF S v T) (hu5:∀i∈S,∃τ∈T,i∈τ) (hv:∀i∈S,v i≠0)
  (hr2:∀i∈S,∀j∈S,∀c:ℝ,0< c→ v i=c•v j→ i=j)
  {W:ι→ι→ℝ} (hWs:∀i j,W i j=W j i)
  (hn4:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (hs30:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (hk5:∀i∈S,∑j∈S,W i j•v j=0):
  NoNP S W:=by
 set r:ι→ℝ:=fun i=>‖v i‖
 have hr:∀i∈S,0< r i:=fun i hi=>normPos.2 (hv i hi)
 apply noNPO r fun i hi=>(hr i hi).ne'
 set u:ι→ E3:=fun i=>(r i)⁻¹•v i
 have hfan':SF S u T:=hf2.smul _ fun i hi=>inv_pos.2 (hr i hi)
 have hu:∀i∈S,‖u i‖=1:=by
  intro i hi
  simp only[u,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (hr i hi)]
  exact inv_mul_cancel₀ (hr i hi).ne'
 refine faTU hfan' hu ?_ hu5 ?_ ?_ ?_ ?_
 ·intro i hi j hj hij
  apply hr2 i hi j hj (r i/r j) (div_pos (hr i hi) (hr j hj))
  have:=congrArg (fun w=> r i•w) hij
  simp only[u,smul_smul,mul_inv_cancel₀ (hr i hi).ne',one_smul] at this
  rw[this,div_eq_mul_inv]
 ·intro i j
  simp only[hWs i j]
  ring
 ·intro i hi j hj hij
  have:=hn4 i hi j hj hij
  have:=(hr i hi).le
  have:=(hr j hj).le
  have:0≤ r i*r j:=by positivity
  nlinarith
 ·intro i hi j hj hij hW
  apply hs30 i hi j hj hij
  intro h0
  apply hW
  simp[h0]
 ·intro i hi
  have:=hk5 i hi
  calc
   ∑j∈S,(r i*W i j*r j)•u j=r i•∑j∈S,W i j•v j:=by
     rw[Finset.smul_sum]
     refine sum_congr rfl fun j hj=>?_
     simp only[u,smul_smul]
     congr 1
     field_simp [(hr j hj).ne']
   _=0:=by rw [this,smul_zero]
end
end FanTheorem
section LiftedFan
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
def liF (X:Finset Plane) (lam mu:Plane→ Plane→ℝ) (s t:Plane→ℝ):ℝ:=
 (1/2)*∑x∈X,∑y∈X,lam x y*((s x-s y)^2+(t x-t y)^2) -
  ∑x∈X,∑y∈X,mu x y*(s x+t y)^2
def liP (x:Plane):E3:=!₂[x 0,x 1,1]
def liV:Plane ⊕ Plane→ E3
 | Sum.inl x=>liP x
 | Sum.inr x=>-liP x
def liM (X:Finset Plane) (lam mu:Plane→ Plane→ℝ):
  Plane ⊕ Plane→ Plane ⊕ Plane→ℝ
 | Sum.inl x,Sum.inl y=>(if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y
 | Sum.inr x,Sum.inr y=>(if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y
 | Sum.inl x,Sum.inr y=>-mu x y
 | Sum.inr x,Sum.inl y=>-mu x y
lemma suSA (X:Finset Plane) (g:Plane→ Plane→ℝ)
  (hg:∀x y,g x y=-g y x):∑x∈X,∑y∈X,g x y=0:=by
 have h:∑x∈X,∑y∈X,g x y=-∑x∈X,∑y∈X,g x y:=by
  conv_rhs=>rw [sum_comm]
  simp only[←sum_neg_distrib]
  exact sum_congr rfl fun x _=>sum_congr rfl fun y _=>hg x y
 linarith
lemma suIME (X:Finset Plane) {x:Plane} (hx:x∈X) (c a:ℝ) (b:Plane→ℝ):
  ∑y∈X,(if x=y then c else 0)*a*b y=c*a*b x:=by
 rw[sum_eq_single x]
 ·simp
 ·intro y _ hyx;simp [Ne.symm hyx]
 ·intro h;exact absurd hx h
theorem liFEQ (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (hl5:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x) (s t:Plane→ℝ):
  liF X lam mu s t=quF (X.disjSum X) (liM X lam mu) (Sum.elim s t):=by
 unfold quF
 rw[sum_disjSum]
 simp only[sum_disjSum,Sum.elim_inl,Sum.elim_inr,liM]
 have hr8:∀x∈X,∀f:Plane→ℝ,
   ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*f x*f y =
    ∑y∈X,((lam x y-mu x y)*f x*f x-lam x y*f x*f y):=by
  intro x hx f
  simp only[sub_mul,sum_sub_distrib,suIME X hx,sum_mul]
 rw[←sum_add_distrib,←sub_eq_zero]
 unfold liF
 rw[mul_sum,←sum_sub_distrib,←sum_sub_distrib]
 have:∀x∈X,
   ((1/2)*∑y∈X,lam x y*((s x-s y)^2+(t x-t y)^2) -
    ∑y∈X,mu x y*(s x+t y)^2) -
   ((∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*s x*s y +
     ∑y∈X,-mu x y*s x*t y) +
    (∑y∈X,-mu x y*t x*s y +
     ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*t x*t y)) =
   ∑y∈X,((1/2)*lam x y*(s y^2-s x^2+t y^2-t x^2) +
    (mu x y*t x^2-mu x y*t y^2)+(mu x y*t x*s y-mu x y*s x*t y)):=by
  intro x hx
  rw[hr8 x hx s,hr8 x hx t,mul_sum]
  simp only[←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun y _=>?_
  ring
 rw[sum_congr rfl this]
 apply suSA
 intro x y
 rw[hl5 y x,hmus y x]
 ring
@[simp] lemma liftPt_apply_zero (x:Plane):liP x 0=x 0:=rfl
@[simp] lemma liftPt_apply_one (x:Plane):liP x 1=x 1:=rfl
@[simp] lemma liftPt_apply_two (x:Plane):liP x 2=1:=rfl
lemma liPNZ (x:Plane):liP x≠0:=by
 intro h
 have:=congrArg (fun w:E3=> w 2) h
 simp at this
lemma liVNZ (i:Plane ⊕ Plane):liV i≠0:=by
 cases i with
 | inl x=>exact liPNZ x
 | inr x=>simpa [liV] using liPNZ x
lemma liPEI (x y:Plane):liP x=liP y↔x=y:=by
 constructor
 ·intro h
  have h0:=congrArg (fun w:E3=> w 0) h
  have h1:=congrArg (fun w:E3=> w 1) h
  simp only[liftPt_apply_zero,liftPt_apply_one] at h0 h1
  ext k;fin_cases k<;>simp [h0,h1]
 ·rintro rfl;rfl
lemma liVR (i j:Plane ⊕ Plane) (c:ℝ) (hc:0< c) (h:liV i=c•liV j):
  i=j:=by
 have h2:=congrArg (fun w:E3=> w 2) h
 cases i with
 | inl x =>
  cases j with
  | inl y =>
   simp[liV] at h2
   subst h2
   simp only[liV,one_smul,liPEI] at h
   rw[h]
  | inr y =>
   simp[liV] at h2
   linarith
 | inr x =>
  cases j with
  | inl y =>
   simp[liV] at h2
   linarith
  | inr y =>
   simp[liV] at h2
   subst h2
   simp only[liV,one_smul,neg_inj,liPEI] at h
   rw[h]
lemma liMS2 (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (hl5:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x) (i j:Plane ⊕ Plane):
  liM X lam mu i j=liM X lam mu j i:=by
 cases i<;>cases j<;>simp only [liM] <;>
  first
  | (rw [hmus])
  | (split_ifs with h1 h2 h2<;>subst_vars<;>simp_all)
lemma liMON (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (hl01:∀x y,0≤ lam x y) (hmu0:∀x y,0≤ mu x y) (i j:Plane ⊕ Plane) (hij:i≠j):
  liM X lam mu i j≤0:=by
 cases i with
 | inl x =>
  cases j with
  | inl y =>
   have hxy:x≠y:=fun h=>hij (by rw [h])
   simp[liM,hxy,hl01 x y]
  | inr y=>simp [liM,hmu0 x y]
 | inr x =>
  cases j with
  | inl y=>simp [liM,hmu0 x y]
  | inr y =>
   have hxy:x≠y:=fun h=>hij (by rw [h])
   simp[liM,hxy,hl01 x y]
lemma liMS (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (hl11:∀x y,dist x y≠1→ lam x y=0) (hmD:∀x y,dist x y≠diam X→ mu x y=0)
  (i j:Plane ⊕ Plane) (hij:i≠j) (hW:liM X lam mu i j≠0):
  (∃x y,dist x y=1 ∧
   ((i=Sum.inl x∧j=Sum.inl y)∨(i=Sum.inr x∧j=Sum.inr y))) ∨
  (∃x y,dist x y=diam X ∧
   ((i=Sum.inl x∧j=Sum.inr y)∨(i=Sum.inr x∧j=Sum.inl y))):=by
 cases i with
 | inl x =>
  cases j with
  | inl y =>
   have hxy:x≠y:=fun h=>hij (by rw [h])
   refine Or.inl ⟨x,y,?_,Or.inl ⟨rfl,rfl⟩⟩
   by_contra h
   exact hW (by simp [liM,hxy,hl11 x y h])
  | inr y =>
   refine Or.inr ⟨x,y,?_,Or.inl ⟨rfl,rfl⟩⟩
   by_contra h
   exact hW (by simp [liM,hmD x y h])
 | inr x =>
  cases j with
  | inl y =>
   refine Or.inr ⟨x,y,?_,Or.inr ⟨rfl,rfl⟩⟩
   by_contra h
   exact hW (by simp [liM,hmD x y h])
  | inr y =>
   have hxy:x≠y:=fun h=>hij (by rw [h])
   refine Or.inl ⟨x,y,?_,Or.inr ⟨rfl,rfl⟩⟩
   by_contra h
   exact hW (by simp [liM,hxy,hl11 x y h])
theorem liMK (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (heq:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (i:Plane ⊕ Plane) (hi:i∈X.disjSum X):
  ∑j∈X.disjSum X,liM X lam mu i j•liV j=0:=by
 have key:∀x∈X,∀F:Plane→ℝ,
   ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*F y +
    ∑y∈X,-mu x y*-F y =
   ∑y∈X,lam x y*(F x-F y)-∑y∈X,mu x y*(F x-F y):=by
  intro x hx F
  have h1:∑y∈X,(if x=y then ∑z∈X,(lam x z-mu x z) else 0)*F y =
    (∑z∈X,(lam x z-mu x z))*F x:=by
   have:=suIME X hx (∑z∈X,(lam x z-mu x z)) 1 F
   simpa using this
  have e:∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*F y =
    ∑y∈X,(if x=y then ∑z∈X,(lam x z-mu x z) else 0)*F y -
     ∑y∈X,lam x y*F y:=by
   rw[←sum_sub_distrib]
   exact sum_congr rfl fun y _=>by ring
  rw[e,h1]
  simp only[neg_mul_neg,mul_sub,sub_mul,sum_sub_distrib,sum_mul]
  ring
 have hc24:∀x∈X,∀k:Fin 2,
   ∑y∈X,lam x y*(x k-y k)=∑y∈X,mu x y*(x k-y k):=by
  intro x hx k
  have:=congrArg (fun w:Plane=> w k) (heq x hx)
  simpa using this
 have hF:∀x∈X,∀k:Fin 3,
   ∑y∈X,lam x y*(liP x k-liP y k) =
    ∑y∈X,mu x y*(liP x k-liP y k):=by
  intro x hx k
  fin_cases k
  ·simpa using hc24 x hx 0
  ·simpa using hc24 x hx 1
  ·simp
 rcases i with x | x
 ·have hx:x∈X:=by simpa using hi
  ext k
  rw[sum_disjSum]
  have:=key x hx (fun y=>liP y k)
  simp only[WithLp.ofLp_add,WithLp.ofLp_sum,WithLp.ofLp_smul,WithLp.ofLp_neg,
   WithLp.ofLp_zero,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.neg_apply,
   Pi.zero_apply,smul_eq_mul,liM,liV]
  linarith[hF x hx k]
 ·have hx:x∈X:=by simpa using hi
  ext k
  rw[sum_disjSum]
  have:=key x hx (fun y=>liP y k)
  simp only[WithLp.ofLp_add,WithLp.ofLp_sum,WithLp.ofLp_smul,WithLp.ofLp_neg,
   WithLp.ofLp_zero,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.neg_apply,
   Pi.zero_apply,smul_eq_mul,liM,liV]
  have h2:∑y∈X,-mu x y*liP y k +
    ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y) *
     -liP y k =
    -(∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y) *
      liP y k+∑y∈X,-mu x y*-liP y k):=by
   simp only[mul_neg,neg_mul,sum_neg_distrib]
   ring
  linarith[hF x hx k]
lemma diSC (x y:Plane):dist x y^2=(x 0-y 0)^2+(x 1-y 1)^2:=by
 rw[EuclideanSpace.dist_eq,Real.sq_sqrt (sum_nonneg fun i _=>sq_nonneg _),
  Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs]
lemma diPIL {X:Finset Plane} {x y z:Plane} (hy:y∈X) (hz:z∈X)
  (hxy:dist x y=diam X):
  (x 0-y 0)*(z 0-y 0)+(x 1-y 1)*(z 1-y 1)≤ diam X^2 ∧
   ((x 0-y 0)*(z 0-y 0)+(x 1-y 1)*(z 1-y 1)=diam X^2→ z=x):=by
 have ha:(x 0-y 0)^2+(x 1-y 1)^2=diam X^2:=by
  rw[←diSC,hxy]
 have hb:(z 0-y 0)^2+(z 1-y 1)^2≤ diam X^2:=by
  rw[←diSC]
  have h1:=dist_le_diam hz hy
  have h0:=dist_nonneg (x:=z) (y:=y)
  nlinarith
 refine ⟨by nlinarith [sq_nonneg (x 0-z 0),sq_nonneg (x 1-z 1)],fun heq=>?_⟩
 have h0:(x 0-z 0)^2+(x 1-z 1)^2=0:=by
  nlinarith[sq_nonneg (x 0-z 0),sq_nonneg (x 1-z 1)]
 have e0:z 0=x 0:=by nlinarith [sq_nonneg (x 0-z 0),sq_nonneg (x 1-z 1)]
 have e1:z 1=x 1:=by nlinarith [sq_nonneg (x 0-z 0),sq_nonneg (x 1-z 1)]
 ext k;fin_cases k
 ·exact e0
 ·exact e1
lemma inLP (a:E3) (z:Plane):
  inner ℝ a (liP z)=a 0*z 0+a 1*z 1+a 2:=by
 rw[inEC];simp
lemma inLVI (a:E3) (z:Plane):
  inner ℝ a (liV (Sum.inl z))=a 0*z 0+a 1*z 1+a 2:=inLP a z
lemma inLVI2 (a:E3) (z:Plane):
  inner ℝ a (liV (Sum.inr z))=-(a 0*z 0+a 1*z 1+a 2):=by
 simp only[liV,inner_neg_right,inLP]
lemma liVPS {X:Finset Plane} (hcol:¬Collinear ℝ (X:Set Plane)):
  RegularFan.PoS (X.disjSum X) liV:=by
 intro d hd
 by_contra h
 push_neg at h
 have hz:∀x∈X,d 0*x 0+d 1*x 1+d 2=0:=by
  intro x hx
  have h1:=h (Sum.inl x) (by simpa using hx)
  have h2:=h (Sum.inr x) (by simpa using hx)
  rw[inLVI] at h1
  rw[inLVI2] at h2
  linarith
 apply hcol
 rcases X.eq_empty_or_nonempty with hX | ⟨p0,hp0⟩
 ·rw [hX,Finset.coe_empty];exact collinear_empty ℝ _
 by_cases h01:d 0=0∧d 1=0
 ·exfalso
  have h2:d 2=0:=by have:=hz p0 hp0;rw [h01.1,h01.2] at this;linarith
  apply hd
  ext i;fin_cases i
  ·exact h01.1
  ·exact h01.2
  ·exact h2
 have hn:0< d 0^2+d 1^2:=by
  rcases not_and_or.1 h01 with h0 | h0
  ·have:=sq_pos_of_ne_zero h0;nlinarith [sq_nonneg (d 1)]
  ·have:=sq_pos_of_ne_zero h0;nlinarith [sq_nonneg (d 0)]
 rw[collinear_iff_of_mem (Finset.mem_coe.2 hp0)]
 refine ⟨!₂[-d 1,d 0],fun p hp=>?_⟩
 have hp':=hz p (Finset.mem_coe.1 hp)
 have hp0':=hz p0 hp0
 refine ⟨(d 0*(p 1-p0 1)-d 1*(p 0-p0 0))/(d 0^2+d 1^2),?_⟩
 ext i;fin_cases i
 ·simp only [vadd_eq_add]
  simp
  field_simp
  linear_combination (d 0)*(hp'-hp0')
 ·simp only [vadd_eq_add]
  simp
  field_simp
  linear_combination (d 1)*(hp'-hp0')
def liH (ε:ℝ):Plane ⊕ Plane→ℝ:=
 Sum.elim (fun x=>1+ε*(x 0^2+x 1^2)) (fun x=>1+ε*(x 0^2+x 1^2))
lemma stWS {X:Finset Plane} {ε:ℝ} {B:Finset (Plane ⊕ Plane)} {a:E3}
  (h:RegularFan.StW (X.disjSum X) liV (liH ε) B a):
  RegularFan.StW (X.disjSum X) liV (liH ε) (B.image Sum.swap) (-a):=by
 intro m hm
 have hm':m.swap∈X.disjSum X:=by cases m<;>simpa using hm
 obtain ⟨h1,h2⟩:=h m.swap hm'
 have hi9:inner ℝ (-a) (liV m)=inner ℝ a (liV m.swap):=by
  cases m<;>simp [liV,inner_neg_left,inner_neg_right]
 have hht:liH ε m=liH ε m.swap:=by cases m<;>rfl
 have hm5:m∈B.image Sum.swap↔m.swap∈B:=by
  rw[Finset.mem_image]
  constructor
  ·rintro ⟨b,hb,rfl⟩;simpa using hb
  ·intro hb;exact ⟨_,hb,Sum.swap_swap _⟩
 rw[hi9,hht,hm5]
 exact ⟨h1,h2⟩
lemma ciW {X:Finset Plane} {ε:ℝ} (hε:0<ε) (c:Plane) (ρ:ℝ) (hρ:0≤ρ)
  (hc:ε*(c 0^2+c 1^2)<1) (B:Finset (Plane ⊕ Plane))
  (hB:∀z∈X,(Sum.inl z∈B→(z 0-c 0)^2+(z 1-c 1)^2=ρ) ∧
   (Sum.inl z∉B→ρ<(z 0-c 0)^2+(z 1-c 1)^2))
  (hBr:∀z,Sum.inr z∉B):
  RegularFan.StW (X.disjSum X) liV (liH ε) B
   !₂[2*ε*c 0,2*ε*c 1,1-ε*(c 0^2+c 1^2)+ε*ρ]:=by
 rintro (z | z) hz
 ·have hz':z∈X:=by simpa using hz
  rw[inLVI]
  simp only[liH,Sum.elim_inl]
  obtain ⟨h1,h2⟩:=hB z hz'
  refine ⟨fun h=>?_,fun h=>?_⟩
  ·have:=h1 h
   simp
   linear_combination (-ε)*this
  ·have:=h2 h
   simp
   nlinarith
 ·refine ⟨fun h=>absurd h (hBr z),fun _=>?_⟩
  rw[inLVI2]
  simp only[liH,Sum.elim_inr]
  simp
  nlinarith[mul_nonneg hε.le (sq_nonneg (z 0+c 0)),mul_nonneg hε.le (sq_nonneg (z 1+c 1)),
   mul_nonneg hε.le hρ]
lemma coEOS {x y:Plane} (h:(x 0-y 0)^2+(x 1-y 1)^2=0):
  x=y:=by
 have h0:x 0=y 0:=by nlinarith [sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]
 have h1:x 1=y 1:=by nlinarith [sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]
 ext i;fin_cases i
 ·exact h0
 ·exact h1
lemma liPD {x y:Plane} (hxy:x≠y):
  ∃d:E3,inner ℝ d (liP x)=1∧inner ℝ d (liP y)=0:=by
 set n:=(x 0-y 0)^2+(x 1-y 1)^2
 have hn:n≠0:=fun h=>hxy (coEOS h)
 refine ⟨!₂[(x 0-y 0)/n,(x 1-y 1)/n,-((x 0-y 0)*y 0+(x 1-y 1)*y 1)/n],
  ?_,?_⟩
 ·rw [inLP];simp;field_simp;ring
 ·rw [inLP];simp;field_simp;ring
lemma liVDS (i:Plane ⊕ Plane):∃d:E3,inner ℝ d (liV i)=1:=by
 rcases i with z | z
 ·exact ⟨!₂[0,0,1],by rw [inLVI];simp⟩
 ·exact ⟨!₂[0,0,-1],by rw [inLVI2];simp⟩
lemma liVD (i j:Plane ⊕ Plane) (h:Sum.elim id id i≠Sum.elim id id j):
  ∃d:E3,inner ℝ d (liV i)=1∧inner ℝ d (liV j)=0:=by
 rcases i with x | x<;>rcases j with y | y<;>simp only [Sum.elim_inl,Sum.elim_inr,id] at h
 ·exact liPD h
 ·obtain ⟨d,h1,h2⟩:=liPD h
  exact ⟨d,h1,by simp [liV,inner_neg_right,h2]⟩
 ·obtain ⟨d,h1,h2⟩:=liPD h
  exact ⟨-d,by simp [liV,inner_neg_right,h1],by simp [liV,h2]⟩
 ·obtain ⟨d,h1,h2⟩:=liPD h
  exact ⟨-d,by simp [liV,inner_neg_right,h1],by simp [liV,inner_neg_right,h2]⟩
lemma liHDP {i j:Plane ⊕ Plane} (h:Sum.elim id id i≠Sum.elim id id j):
  RegularFan.HaD liV {i,j}:=by
 convert RegularFan.haDP (liVD i j h) (liVD j i (Ne.symm h))
lemma diWE {X:Finset Plane} {x y:Plane} (hx:x∈X) (hy:y∈X)
  (hxy:dist x y=diam X) (hD:0< diam X):
  ∀ᶠ ε in 𝓝[>] (0:ℝ),∃a,RegularFan.StW (X.disjSum X) liV (liH ε)
   {Sum.inl x,Sum.inr y} a:=by
 set D:=diam X
 have hD2:(x 0-y 0)^2+(x 1-y 1)^2=D^2:=by rw [←diSC,hxy]
 have hD3:D^2≠0:=by positivity
 set sx:=x 0^2+x 1^2
 set sy:=y 0^2+y 1^2
 set q:Plane→ℝ:=fun z =>
  (x 0-y 0)*(z 0-(x 0+y 0)/2)+(x 1-y 1)*(z 1-(x 1+y 1)/2)
 set A:Plane→ℝ:=fun z=>2/D^2*q z
 set Bc:Plane→ℝ:=fun z=>(sx+sy)/D^2*q z+(sx-sy)/2
 set a:ℝ→ E3:=fun ε =>
  !₂[(2/D^2+ε*(sx+sy)/D^2)*(x 0-y 0),
   (2/D^2+ε*(sx+sy)/D^2)*(x 1-y 1),
   ε*(sx-sy)/2-(2/D^2+ε*(sx+sy)/D^2) *
    ((x 0-y 0)*(x 0+y 0)/2+(x 1-y 1)*(x 1+y 1)/2)]
 have hv2:∀ε z,inner ℝ (a ε) (liP z)=A z+ε*Bc z:=by
  intro ε z
  rw[inLP]
  simp[a,A,Bc,q]
  field_simp
  ring
 have hqx:q x=D^2/2:=by simp only [q];linear_combination hD2/2
 have hqy:q y=-(D^2/2):=by simp only [q];linear_combination -hD2/2
 have hl8:∀{p r s w:ℝ},p< r→∀ᶠ ε in 𝓝[>] (0:ℝ),p+ε*s< r+ε*w:=by
  intro p r s w hpr
  have h1:Tendsto (fun ε:ℝ=> p+ε*s) (𝓝[>] 0) (𝓝 p):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have:Continuous (fun ε:ℝ=> p+ε*s):=by fun_prop
   simpa using this.tendsto 0
  have h2:Tendsto (fun ε:ℝ=> r+ε*w) (𝓝[>] 0) (𝓝 r):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have:Continuous (fun ε:ℝ=> r+ε*w):=by fun_prop
   simpa using this.tendsto 0
  exact h1.eventually_lt h2 hpr
 have key:∀z∈X,∀ᶠ ε in 𝓝[>] (0:ℝ),
   (z≠x→ A z+ε*Bc z<1+ε*(z 0^2+z 1^2)) ∧
   (z≠y→-1+ε*(-(z 0^2+z 1^2))< A z+ε*Bc z):=by
  intro z hz
  refine Filter.Eventually.and ?_ ?_
  ·by_cases hzx:z=x
   ·exact Filter.Eventually.of_forall fun _ h=>absurd hzx h
   ·obtain ⟨hle,heq⟩:=diPIL hy hz hxy
    have hlt:(x 0-y 0)*(z 0-y 0)+(x 1-y 1)*(z 1-y 1)< D^2:=
     lt_of_le_of_ne hle fun h=>hzx (heq h)
    have:A z<1:=by
     simp only[A,q]
     rw[div_mul_eq_mul_div,div_lt_one (by positivity)]
     nlinarith
    filter_upwards [hl8 (s:=Bc z) (w:=z 0^2+z 1^2) this] with ε hε _
    exact hε
  ·by_cases hzy:z=y
   ·exact Filter.Eventually.of_forall fun _ h=>absurd hzy h
   ·obtain ⟨hle,heq⟩:=diPIL hx hz (by rw [dist_comm];exact hxy)
    have hlt:(y 0-x 0)*(z 0-x 0)+(y 1-x 1)*(z 1-x 1)< D^2:=
     lt_of_le_of_ne hle fun h=>hzy (heq h)
    have:-1< A z:=by
     simp only[A,q]
     rw[div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
     nlinarith
    filter_upwards [hl8 (s:=-(z 0^2+z 1^2)) (w:=Bc z) this] with ε hε _
    exact hε
 rw[←Filter.eventually_all_finset] at key
 filter_upwards [key] with ε hε
 refine ⟨a ε,?_⟩
 rintro (z | z) hz
 ·have hz':z∈X:=by simpa using hz
  rw[inLVI,←inLP,hv2]
  simp only[liH,Sum.elim_inl,Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq,
   reduceCtorEq,or_false]
  refine ⟨fun h=>?_,fun h=>(hε z hz').1 h⟩
  subst h
  simp only[A,Bc,hqx]
  field_simp
  ring
 ·have hz':z∈X:=by simpa using hz
  rw[inLVI2,←inLP,hv2]
  simp only[liH,Sum.elim_inr,Finset.mem_insert,Finset.mem_singleton,Sum.inr.injEq,
   reduceCtorEq,false_or]
  refine ⟨fun h=>?_,fun h=>?_⟩
  ·subst h
   simp only[A,Bc,hqy]
   field_simp
   ring
  ·have:=(hε z hz').2 h
   linarith
lemma diPON {X:Finset Plane} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set Plane)):0< diam X:=by
 obtain ⟨p,hp,q,hq,hpq⟩:∃p∈X,∃q∈X,p≠q:=by
  by_contra h
  push_neg at h
  apply hcol
  rcases X.eq_empty_or_nonempty with hX | ⟨p,hp⟩
  ·rw [hX,Finset.coe_empty];exact collinear_empty ℝ _
  ·refine (collinear_singleton (k:=ℝ) p).subset fun q hq=>?_
   exact (h q hq p hp).symm ▸ rfl
 have h1:=hsep p hp q hq hpq
 have h2:=dist_le_diam hp hq
 linarith
lemma liBW {X:Finset Plane} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set Plane)):
  ∃ε>0,
   (∀x∈X,∃a,RegularFan.StW (X.disjSum X) liV (liH ε) {Sum.inl x} a) ∧
   (∀x∈X,∀y∈X,dist x y=1 →
    ∃a,RegularFan.StW (X.disjSum X) liV (liH ε) {Sum.inl x,Sum.inl y} a) ∧
   (∀x∈X,∀y∈X,dist x y=diam X →
    ∃a,RegularFan.StW (X.disjSum X) liV (liH ε) {Sum.inl x,Sum.inr y} a):=by
 set Mx:=∑x∈X,(x 0^2+x 1^2)
 have hMx:∀x∈X,x 0^2+x 1^2≤ Mx:=fun x hx =>
  single_le_sum (f:=fun x:Plane=> x 0^2+x 1^2)
   (fun _ _=>by positivity) hx
 have hev1:∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε∧ε*(1+Mx)<1:=by
  refine Filter.Eventually.and self_mem_nhdsWithin ?_
  have h:Tendsto (fun ε:ℝ=>ε*(1+Mx)) (𝓝[>] 0) (𝓝 0):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have:Continuous (fun ε:ℝ=>ε*(1+Mx)):=by fun_prop
   simpa using this.tendsto 0
  exact h.eventually_lt_const one_pos
 have hD:=diPON hsep hcol
 have hev2:∀ᶠ ε in 𝓝[>] (0:ℝ),∀x∈X,∀y∈X,dist x y=diam X →
   ∃a,RegularFan.StW (X.disjSum X) liV (liH ε) {Sum.inl x,Sum.inr y} a:=by
  rw[Filter.eventually_all_finset]
  intro x hx
  rw[Filter.eventually_all_finset]
  intro y hy
  by_cases h:dist x y=diam X
  ·filter_upwards [diWE hx hy h hD] with ε hε _
   exact hε
  ·exact Filter.Eventually.of_forall fun _ h'=>absurd h' h
 obtain ⟨ε,⟨hε,hεM⟩,hd9⟩:=(hev1.and hev2).exists
 have hM0:0≤ Mx:=sum_nonneg fun _ _=>by positivity
 have hs17:∀c:Plane,c 0^2+c 1^2≤ Mx→ε*(c 0^2+c 1^2)<1:=by
  intro c hc
  nlinarith
 refine ⟨ε,hε,fun x hx=>?_,fun x hx y hy hxy=>?_,hd9⟩
 ·refine ⟨_,ciW hε x 0 le_rfl (hs17 x (hMx x hx)) {Sum.inl x} (fun z hz=>?_)
   (by simp)⟩
  simp only[Finset.mem_singleton,Sum.inl.injEq]
  refine ⟨fun h=>by subst h;ring,fun h=>?_⟩
  by_contra hle
  push_neg at hle
  exact h (coEOS (le_antisymm hle (by positivity)))
 ·have hxy':x≠y:=by
   intro h;rw [h,dist_self] at hxy;exact zero_ne_one hxy
  have hd2:(x 0-y 0)^2+(x 1-y 1)^2=1:=by rw [←diSC,hxy];norm_num
  set c:Plane:=!₂[(x 0+y 0)/2,(x 1+y 1)/2]
  have hc0:c 0=(x 0+y 0)/2:=by simp [c]
  have hc1:c 1=(x 1+y 1)/2:=by simp [c]
  have hcM:c 0^2+c 1^2≤ Mx:=by
   rw[hc0,hc1]
   nlinarith[hMx x hx,hMx y hy,sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]
  refine ⟨_,ciW hε c (1/4) (by norm_num) (hs17 c hcM) {Sum.inl x,Sum.inl y}
   (fun z hz=>?_) (by simp)⟩
  rw[hc0,hc1]
  simp only[Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq]
  refine ⟨fun h=>?_,fun h=>?_⟩
  ·rcases h with rfl | rfl
   ·linear_combination hd2/4
   ·linear_combination hd2/4
  ·push_neg at h
   have h1:=hsep z hz x hx h.1
   have h2:=hsep z hz y hy h.2
   have e1:=diSC z x
   have e2:=diSC z y
   have:1≤ dist z x^2:=by nlinarith
   have:1≤ dist z y^2:=by nlinarith
   nlinarith
theorem liFE {X:Finset Plane} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set Plane)):
  ∃T:Finset (Finset (Plane ⊕ Plane)),SF (X.disjSum X) liV T ∧
   (∀i∈X.disjSum X,∃τ∈T,i∈τ) ∧
   (∀x∈X,∀y∈X,dist x y=1 →
    FaE T (Sum.inl x) (Sum.inl y)∧FaE T (Sum.inr x) (Sum.inr y)) ∧
   (∀x∈X,∀y∈X,dist x y=diam X →
    FaE T (Sum.inl x) (Sum.inr y)∧FaE T (Sum.inr x) (Sum.inl y)):=by
 set S:=X.disjSum X with hS
 obtain ⟨ε,hε,hr2,hu4,hd9⟩:=liBW hsep hcol
 obtain ⟨k,hk,hkinj⟩:∃k:Plane ⊕ Plane→ℕ,(∀m,1≤ k m)∧Set.InjOn k (S:Set _):=by
  refine ⟨fun m=>if h:m∈S then (S.equivFin ⟨m,h⟩:ℕ)+1 else 1,
   fun m=>by dsimp only;split_ifs<;>omega,?_⟩
  intro m hm m' hm' h
  simp only[Finset.mem_coe] at hm hm'
  simp only[hm,hm',dif_pos,add_left_inj] at h
  have:=S.equivFin.injective (Fin.ext h)
  simpa using this
 set Good:ℝ→ Finset (Plane ⊕ Plane)→ Prop:=fun t B =>
  ∃a,RegularFan.Feas S liV (fun m=>liH ε m+t^k m) a ∧
   ∀m∈B,m∈S→ inner ℝ a (liV m)=liH ε m+t^k m with hGood
 have hp7:∀{B:Finset (Plane ⊕ Plane)} {a0:E3},
   RegularFan.StW S liV (liH ε) B a0→ RegularFan.HaD liV B →
   ∀ᶠ t in 𝓝[>] (0:ℝ),Good t B:=fun hw hd=>RegularFan.evWP hk hw hd
 have hne:∀{x y:Plane},x≠y→∀(i j:Plane ⊕ Plane),
   (i=Sum.inl x∨i=Sum.inr x)→(j=Sum.inl y∨j=Sum.inr y) →
   Sum.elim id id i≠Sum.elim id id j:=by
  intro x y hxy i j hi hj
  rcases hi with rfl | rfl<;>rcases hj with rfl | rfl<;>simpa using hxy
 have her:∀ᶠ t in 𝓝[>] (0:ℝ),∀x∈X,Good t {Sum.inl x}∧Good t {Sum.inr x}:=by
  rw[Filter.eventually_all_finset]
  intro x hx
  obtain ⟨a,ha⟩:=hr2 x hx
  refine (hp7 ha (RegularFan.haDS (liVDS _))).and ?_
  have hsw:=stWS ha
  simp only[Finset.image_singleton,Sum.swap_inl] at hsw
  exact hp7 hsw (RegularFan.haDS (liVDS _))
 have heu:∀ᶠ t in 𝓝[>] (0:ℝ),∀x∈X,∀y∈X,dist x y=1 →
   Good t {Sum.inl x,Sum.inl y}∧Good t {Sum.inr x,Sum.inr y}:=by
  rw[Filter.eventually_all_finset];intro x hx
  rw[Filter.eventually_all_finset];intro y hy
  by_cases hxy:dist x y=1
  ·have hxy':x≠y:=by intro h;rw [h,dist_self] at hxy;exact zero_ne_one hxy
   obtain ⟨a,ha⟩:=hu4 x hx y hy hxy
   have h1:=hp7 ha (liHDP (hne hxy' _ _ (Or.inl rfl) (Or.inl rfl)))
   have hsw:=stWS ha
   simp only[Finset.image_insert,Finset.image_singleton,Sum.swap_inl] at hsw
   have h2:=hp7 hsw (liHDP (hne hxy' _ _ (Or.inr rfl) (Or.inr rfl)))
   filter_upwards [h1,h2] with t ht1 ht2 _
   exact ⟨ht1,ht2⟩
  ·exact Filter.Eventually.of_forall fun _ h=>absurd h hxy
 have hD:=diPON hsep hcol
 have hed:∀ᶠ t in 𝓝[>] (0:ℝ),∀x∈X,∀y∈X,dist x y=diam X →
   Good t {Sum.inl x,Sum.inr y}:=by
  rw[Filter.eventually_all_finset];intro x hx
  rw[Filter.eventually_all_finset];intro y hy
  by_cases hxy:dist x y=diam X
  ·have hxy':x≠y:=by intro h;rw [h,dist_self] at hxy;linarith
   obtain ⟨a,ha⟩:=hd9 x hx y hy hxy
   filter_upwards [hp7 ha (liHDP (hne hxy' _ _ (Or.inl rfl) (Or.inr rfl)))]
    with t ht _
   exact ht
  ·exact Filter.Eventually.of_forall fun _ h=>absurd h hxy
 obtain ⟨t,ht,hg2,hr,hu,hd⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0< t from self_mem_nhdsWithin).and ((RegularFan.evG (S:=S) (v:=liV) (u:=liH ε)
   hk hkinj).and (her.and (heu.and hed)))).exists
 have ht0:(0:ℝ)< t:=ht
 set u:Plane ⊕ Plane→ℝ:=fun m=>liH ε m+t^k m
 have hs18:=liVPS hcol
 have hu0:∀m∈S,0≤ u m:=by
  intro m _
  have:0≤ liH ε m:=by
   rcases m with z | z<;>simp only [liH,Sum.elim_inl,Sum.elim_inr]<;>positivity
  have:0≤ t^k m:=by positivity
  simp only[u];linarith
 have hc16:∀{B:Finset (Plane ⊕ Plane)},B⊆S→ Good t B →
   ∃τ∈RegularFan.cones S liV u,B⊆τ:=
  fun hBS hB=>RegularFan.exCOA hg2 hs18 hBS hB
 have he3:∀{i j:Plane ⊕ Plane},i∈S→ j∈S→ i≠j→ Good t {i,j} →
   FaE (RegularFan.cones S liV u) i j:=by
  intro i j hi hj hij hB
  obtain ⟨τ,hτ,hBτ⟩:=hc16 (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)) hB
  exact ⟨hij,τ,hτ,hBτ (by simp),hBτ (by simp)⟩
 refine ⟨RegularFan.cones S liV u,RegularFan.isSF hg2 hs18 hu0,?_,?_,?_⟩
 ·intro i hi
  have hB:Good t {i}:=by
   rcases i with x | x
   ·exact (hr x (by simpa [hS] using hi)).1
   ·exact (hr x (by simpa [hS] using hi)).2
  obtain ⟨τ,hτ,hiτ⟩:=hc16 (Finset.singleton_subset_iff.2 hi) hB
  exact ⟨τ,hτ,hiτ (Finset.mem_singleton_self i)⟩
 ·intro x hx y hy hxy
  have hxy':x≠y:=by intro h;rw [h,dist_self] at hxy;exact zero_ne_one hxy
  obtain ⟨h1,h2⟩:=hu x hx y hy hxy
  exact ⟨he3 (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using hxy') h1,
   he3 (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using hxy') h2⟩
 ·intro x hx y hy hxy
  refine ⟨he3 (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (hd x hx y hy hxy),
   ?_⟩
  have h2:=hd y hy x hx (by rw [dist_comm];exact hxy)
  have:({Sum.inr x,Sum.inl y}:Finset (Plane ⊕ Plane))={Sum.inl y,Sum.inr x}:=
   Finset.pair_comm _ _
  exact he3 (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (this ▸ h2)
theorem liFNN {X:Finset Plane} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set Plane))
  (lam mu:Plane→ Plane→ℝ) (hl01:∀x y,0≤ lam x y) (hmu0:∀x y,0≤ mu x y)
  (hl5:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x)
  (hl11:∀x y,dist x y≠1→ lam x y=0) (hmD:∀x y,dist x y≠diam X→ mu x y=0)
  (heq:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (s₁ t₁ s₂ t₂:Plane→ℝ):
  ¬∀a b:ℝ,(a≠0∨b≠0) →
   liF X lam mu (fun x=> a*s₁ x+b*s₂ x) (fun x=> a*t₁ x+b*t₂ x)<0:=by
 obtain ⟨T,hf2,hu5,hu4,hd9⟩:=liFE hsep hcol
 have hnp:NoNP (X.disjSum X) (liM X lam mu):=by
  refine faT hf2 hu5 (fun i _=>liVNZ i)
   (fun i _ j _ c hc h=>liVR i j c hc h) (liMS2 X lam mu hl5 hmus)
   (fun i _ j _ hij=>liMON X lam mu hl01 hmu0 i j hij) ?_
   (fun i hi=>liMK X lam mu heq i hi)
  intro i hi j hj hij hW
  rcases liMS X lam mu hl11 hmD i j hij hW with
   ⟨x,y,hxy,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨x,y,hxy,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  ·exact (hu4 x (by simpa using hi) y (by simpa using hj) hxy).1
  ·exact (hu4 x (by simpa using hi) y (by simpa using hj) hxy).2
  ·exact (hd9 x (by simpa using hi) y (by simpa using hj) hxy).1
  ·exact (hd9 x (by simpa using hi) y (by simpa using hj) hxy).2
 intro hn4
 apply hnp (Sum.elim s₁ t₁) (Sum.elim s₂ t₂)
 intro a b hab
 have:=hn4 a b hab
 rw[liFEQ X lam mu hl5 hmus] at this
 convert this using 2
 ext i
 cases i<;>rfl
end
end LiftedFan
section StressSign
open scoped BigOperators Real
noncomputable section
open Classical
theorem liFNN2 {X:Finset Plane} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set Plane))
  (lam mu:Plane→ Plane→ℝ) (hl01:∀x y,0≤ lam x y) (hmu0:∀x y,0≤ mu x y)
  (hl5:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x)
  (hl11:∀x y,dist x y≠1→ lam x y=0) (hmD:∀x y,dist x y≠diam X→ mu x y=0)
  (heq:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (s₁ t₁ s₂ t₂:Plane→ℝ):
  ¬∀a b:ℝ,(a≠0∨b≠0) →
   liF X lam mu (fun x=> a*s₁ x+b*s₂ x) (fun x=> a*t₁ x+b*t₂ x)<0:=
 liFNN hsep hcol lam mu hl01 hmu0 hl5 hmus hl11 hmD heq
  s₁ t₁ s₂ t₂
lemma liFOA (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (hmus:∀x y,mu x y=mu y x) (s:Plane→ℝ) (a b:ℝ):
  liF X lam mu (fun x=> a*1+b*s x) (fun x=> a*1+b*(-s x)) =
   b^2*(∑x∈X,∑y∈X,lam x y*(s x-s y)^2 -
    ∑x∈X,∑y∈X,mu x y*(s x-s y)^2) -
   4*a^2*∑x∈X,∑y∈X,mu x y:=by
 have ha6:∑x∈X,∑y∈X,mu x y*(s x-s y)=0:=by
  have h:∑x∈X,∑y∈X,mu x y*(s x-s y) =
    -∑x∈X,∑y∈X,mu x y*(s x-s y):=by
   conv_rhs=>rw [sum_comm]
   rw[←sum_neg_distrib]
   refine sum_congr rfl fun x _=>?_
   rw[←sum_neg_distrib]
   refine sum_congr rfl fun y _=>?_
   rw[hmus];ring
  linarith
 have e1:∀x y,(a*1+b*s x-(a*1+b*s y))^2 +
   (a*1+b*-s x-(a*1+b*-s y))^2=2*(b^2*(s x-s y)^2):=by
  intro x y;ring
 have e2:∀x y,(a*1+b*s x+(a*1+b*-s y))^2 =
   4*a^2+4*a*b*(s x-s y)+b^2*(s x-s y)^2:=by
  intro x y;ring
 have key:liF X lam mu (fun x=> a*1+b*s x) (fun x=> a*1+b*(-s x)) =
   ∑x∈X,∑y∈X,(b^2*(lam x y*(s x-s y)^2-mu x y*(s x-s y)^2) -
    4*a^2*mu x y-4*a*b*(mu x y*(s x-s y))):=by
  unfold liF
  rw[mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun x _=>?_
  rw[mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun y _=>?_
  rw[e1,e2];ring
 rw[key]
 simp only[sum_sub_distrib,←mul_sum,ha6,mul_zero,sub_zero]
theorem stress_sign {X:Finset Plane} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set Plane))
  (lam mu:Plane→ Plane→ℝ) (hl01:∀x y,0≤ lam x y) (hmu0:∀x y,0≤ mu x y)
  (hl5:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x)
  (hl11:∀x y,dist x y≠1→ lam x y=0) (hmD:∀x y,dist x y≠diam X→ mu x y=0)
  (heq:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (z:Plane→ Plane):
  ∑x∈X,∑y∈X,mu x y*‖z x-z y‖^2≤∑x∈X,∑y∈X,lam x y*‖z x-z y‖^2:=by
 have hn9:∀x y:Plane,‖z x-z y‖^2=(z x 0-z y 0)^2+(z x 1-z y 1)^2:=by
  intro x y
  rw[EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun i _=>sq_nonneg _),
   Fin.sum_univ_two]
  simp[sq_abs]
 have hc24:∀k:Fin 2,
   ∑x∈X,∑y∈X,mu x y*(z x k-z y k)^2 ≤
    ∑x∈X,∑y∈X,lam x y*(z x k-z y k)^2:=by
  intro k
  set s:Plane→ℝ:=fun x=> z x k
  by_contra hlt
  push_neg at hlt
  set M:=∑x∈X,∑y∈X,mu x y
  have hM:0< M:=by
   rcases (sum_nonneg fun x _=>sum_nonneg fun y _=>hmu0 x y:
     0≤ M).eq_or_lt with h0 | h0
   ·exfalso
    have hz:∀x∈X,∀y∈X,mu x y=0:=by
     intro x hx y hy
     have h1:=(sum_eq_zero_iff_of_nonneg fun x _ =>
      sum_nonneg fun y _=>hmu0 x y).1 h0.symm x hx
     exact (sum_eq_zero_iff_of_nonneg fun y _=>hmu0 x y).1 h1 y hy
    have:∑x∈X,∑y∈X,mu x y*(s x-s y)^2=0:=
     sum_eq_zero fun x hx=>sum_eq_zero fun y hy=>by rw [hz x hx y hy];ring
    have hl:0≤∑x∈X,∑y∈X,lam x y*(s x-s y)^2:=
     sum_nonneg fun x _=>sum_nonneg fun y _ =>
      mul_nonneg (hl01 x y) (sq_nonneg _)
    simp only[s] at this hl
    linarith
   ·exact h0
  apply liFNN2 hsep hcol lam mu hl01 hmu0 hl5 hmus hl11 hmD heq
   (fun _=>1) (fun _=>1) s (fun x=>-s x)
  intro a b hab
  rw[liFOA X lam mu hmus s a b]
  rcases hab with ha | hb
  ·by_cases hb:b=0
   ·subst hb
    have:0< a^2:=by positivity
    nlinarith
   ·have:0< b^2:=by positivity
    have:0≤ a^2:=sq_nonneg a
    nlinarith
  ·have:0< b^2:=by positivity
   have:0≤ a^2:=sq_nonneg a
   nlinarith
 have h0:=hc24 0
 have h1:=hc24 1
 simp only[hn9,mul_add,sum_add_distrib]
 linarith
end
end StressSign
section FirstOrderLocking
open scoped BigOperators Real
noncomputable section
open Classical
open Locking
def HasSecondOrderExtension (X:Finset Plane) (v:Plane→ Plane):Prop:=
 ∃M δ:ℝ,0<δ∧∀t∈Set.Ioo 0 δ,∃z:Plane→ Plane,
  (∀x∈X,‖z x-t•v x‖≤ M*t^2) ∧
  (∀x∈X,∀y∈X,dist x y=1→1≤ dist (x+z x) (y+z y)) ∧
  (∀x∈X,∀y∈X,dist x y=diam X→ dist (x+z x) (y+z y)≤ diam X)
namespace Locking
section ActiveRows
variable {X:Finset Plane}
def roL (c:ℝ) (x y:X):(X→ Plane) →ₗ[ℝ] ℝ where
 toFun u:=c*inner ℝ ((x:Plane)-y) (u x-u y)
 map_add' u u':=by simp only [Pi.add_apply];rw [add_sub_add_comm,ipAddR];ring
 map_smul' r u:=by
  simp only[Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
  rw[←smul_sub,ipSmR];ring
lemma roLA (c:ℝ) (x y:X) (u:X→ Plane):
  roL c x y u=c*inner ℝ ((x:Plane)-y) (u x-u y):=rfl
def roB (c:ℝ) (x y:X):(X→ Plane) →L[ℝ] (X→ Plane) →L[ℝ] ℝ:=
 c•(innerSL ℝ (E:=Plane)).bilinearComp
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>Plane) x -
   ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>Plane) y)
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>Plane) x -
   ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>Plane) y)
lemma roBA (c:ℝ) (x y:X) (u u':X→ Plane):
  roB c x y u u'=c*inner ℝ (u x-u y) (u' x-u' y):=by
 simp[roB,ipSubL]
def actA (X:Finset Plane):(X×X) ⊕ (X×X)→(X→ Plane) →ₗ[ℝ] ℝ
 | Sum.inl p=>roL (if dist (p.1:Plane) p.2=1 then 2 else 0) p.1 p.2
 | Sum.inr p=>roL (if dist (p.1:Plane) p.2=diam X then -2 else 0) p.1 p.2
def actB (X:Finset Plane):(X×X) ⊕ (X×X)→(X→ Plane) →L[ℝ] (X→ Plane) →L[ℝ] ℝ
 | Sum.inl p=>roB (if dist (p.1:Plane) p.2=1 then 1 else 0) p.1 p.2
 | Sum.inr p=>roB (if dist (p.1:Plane) p.2=diam X then -1 else 0) p.1 p.2
lemma diSE (x y a b:Plane):
  dist (x+a) (y+b)^2=dist x y^2+2*inner ℝ (x-y) (a-b)+‖a-b‖^2:=by
 rw[distN,distN,show x+a-(y+b)=(x-y)+(a-b) by abel,
  norm_add_sq_real]
lemma acAAA (p:X×X) (u:X→ Plane):
  actA X (Sum.inl p) u+actB X (Sum.inl p) u u =
   (if dist (p.1:Plane) p.2=1 then 1 else 0) *
    (dist ((p.1:Plane)+u p.1) (p.2+u p.2)^2-dist (p.1:Plane) p.2^2):=by
 simp only[actA,actB,roLA,roBA,diSE,ipSelf]
 split_ifs<;>ring
lemma acAAA2 (p:X×X) (u:X→ Plane):
  actA X (Sum.inr p) u+actB X (Sum.inr p) u u =
   (if dist (p.1:Plane) p.2=diam X then 1 else 0) *
    (dist (p.1:Plane) p.2^2-dist ((p.1:Plane)+u p.1) (p.2+u p.2)^2):=by
 simp only[actA,actB,roLA,roBA,diSE,ipSelf]
 split_ifs<;>ring
def ext2 (f:X×X→ℝ):Plane→ Plane→ℝ:=
 fun p q=>if h:p∈X∧q∈X then f (⟨p,h.1⟩,⟨q,h.2⟩) else 0
lemma ex2C (f:X×X→ℝ) (i:X×X):ext2 f i.1 i.2=f i:=by
 simp[ext2]
lemma suP {M:Type*} [AddCommMonoid M] (H:Plane→ Plane→ M):
  ∑i:X×X,H i.1 i.2=∑p∈X,∑q∈X,H p q:=by
 rw[Fintype.sum_prod_type,←sum_coe_sort X]
 exact sum_congr rfl fun p _=>sum_coe_sort X (H p)
lemma suPI (c:Plane→ Plane→ℝ) {x0:Plane} (hx0:x0∈X) (w:Plane):
  ∑p∈X,∑q∈X,c p q*inner ℝ (p-q) ((if p=x0 then w else 0)-if q=x0 then w else 0)
   = inner ℝ (∑q∈X,(c x0 q+c q x0)•(x0-q)) w:=by
 simp only[ipSubR,mul_sub,sum_sub_distrib]
 have h1:∑p∈X,∑q∈X,c p q*inner ℝ (p-q) (if p=x0 then w else 0) =
   ∑q∈X,c x0 q*inner ℝ (x0-q) w:=by
  rw[sum_eq_single x0 (fun p _ hp=>by simp [hp]) (fun h=>absurd hx0 h)]
  simp
 have h2:∑p∈X,∑q∈X,c p q*inner ℝ (p-q) (if q=x0 then w else 0) =
   ∑q∈X,c q x0*inner ℝ (q-x0) w:=by
  refine sum_congr rfl fun p _=>?_
  rw[sum_eq_single x0 (fun q _ hq=>by simp [hq]) (fun h=>absurd hx0 h)]
  simp
 rw[h1,h2,sum_inner,←sum_sub_distrib]
 refine sum_congr rfl fun q _=>?_
 rw[inner_smul_left,show q-x0=-(x0-q) by abel,inner_neg_left]
 simp;ring
end ActiveRows
lemma acS {X:Finset Plane} (hsep:IsSeparated X) (hcol:¬Collinear ℝ (X:Set Plane))
  (η:(X×X) ⊕ (X×X)→ℝ) (hη:∀i,0≤η i) (h0:∑i,η i•actA X i=0)
  (z:X→ Plane):0≤∑i,η i*actB X i z z:=by
 set c1:Plane→ Plane→ℝ:=fun p q =>
  if dist p q=1 then ext2 (fun i:X×X=>η (Sum.inl i)) p q else 0
 set c2:Plane→ Plane→ℝ:=fun p q =>
  if dist p q=diam X then ext2 (fun i:X×X=>η (Sum.inr i)) p q else 0
 have hc1:∀i:X×X,c1 i.1 i.2 =
   if dist (i.1:Plane) i.2=1 then η (Sum.inl i) else 0:=fun i=>by
  simp only[c1,ex2C]
 have hc2:∀i:X×X,c2 i.1 i.2 =
   if dist (i.1:Plane) i.2=diam X then η (Sum.inr i) else 0:=fun i=>by
  simp only[c2,ex2C]
 have hc1n:∀p q,0≤ c1 p q:=fun p q=>by
  simp only[c1,ext2];split_ifs<;>simp [hη]
 have hc2n:∀p q,0≤ c2 p q:=fun p q=>by
  simp only[c2,ext2];split_ifs<;>simp [hη]
 set lam:Plane→ Plane→ℝ:=fun p q=>c1 p q+c1 q p
 set mu:Plane→ Plane→ℝ:=fun p q=>c2 p q+c2 q p
 have heq:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y):=by
  intro x0 hx0
  refine ext_inner_right ℝ fun w=>?_
  set u:X→ Plane:=fun x=>if (x:Plane)=x0 then w else 0
  have hu:∑i,η i*actA X i u=0:=by
   have:=congrArg (fun f:(X→ Plane) →ₗ[ℝ] ℝ=> f u) h0
   simpa[LinearMap.sum_apply] using this
  rw[Fintype.sum_sum_type] at hu
  simp only[actA,roLA] at hu
  have k1:∑i:X×X,η (Sum.inl i)*((if dist (i.1:Plane) i.2=1 then 2 else 0) *
    inner ℝ ((i.1:Plane)-i.2) (u i.1-u i.2)) =
    2*inner ℝ (∑y∈X,lam x0 y•(x0-y)) w:=by
   have hp:=suP (X:=X) (fun p q=>(2*c1 p q) *
      inner ℝ (p-q) ((if p=x0 then w else 0)-if q=x0 then w else 0))
   beta_reduce at hp
   calc
    _=∑i:X×X,(2*c1 i.1 i.2) *
      inner ℝ ((i.1:Plane)-i.2)
       ((if (i.1:Plane)=x0 then w else 0)-if (i.2:Plane)=x0 then w else 0):=by
      refine sum_congr rfl fun i _=>?_
      simp only[hc1,u];split_ifs<;>ring
    _=_:=by
      rw[hp,suPI _ hx0,←ipSmL,Finset.smul_sum]
      congr 1
      refine sum_congr rfl fun q _=>?_
      rw[smul_smul];congr 1;simp only [lam];ring
  have k2:∑i:X×X,η (Sum.inr i) *
    ((if dist (i.1:Plane) i.2=diam X then -2 else 0) *
    inner ℝ ((i.1:Plane)-i.2) (u i.1-u i.2)) =
    -2*inner ℝ (∑y∈X,mu x0 y•(x0-y)) w:=by
   have hp:=suP (X:=X) (fun p q=>(-2*c2 p q) *
      inner ℝ (p-q) ((if p=x0 then w else 0)-if q=x0 then w else 0))
   beta_reduce at hp
   calc
    _=∑i:X×X,(-2*c2 i.1 i.2) *
      inner ℝ ((i.1:Plane)-i.2)
       ((if (i.1:Plane)=x0 then w else 0)-if (i.2:Plane)=x0 then w else 0):=by
      refine sum_congr rfl fun i _=>?_
      simp only[hc2,u];split_ifs<;>ring
    _=_:=by
      rw[hp,suPI _ hx0,←ipSmL,Finset.smul_sum]
      congr 1
      refine sum_congr rfl fun q _=>?_
      rw[smul_smul];congr 1;simp only [mu];ring
  rw[k1,k2] at hu
  linarith
 set z':=extV X z
 have hz':∀i:X,z' i=z i:=fun i=>exVM X z i.2
 have hS:=stress_sign hsep hcol lam mu (fun p q=>add_nonneg (hc1n p q) (hc1n q p))
  (fun p q=>add_nonneg (hc2n p q) (hc2n q p)) (fun p q=>add_comm _ _)
  (fun p q=>add_comm _ _)
  (fun p q h=>by simp only [lam,c1,dist_comm q p,if_neg h,add_zero])
  (fun p q h=>by simp only [mu,c2,dist_comm q p,if_neg h,add_zero]) heq z'
 set N:Plane→ Plane→ℝ:=fun p q=>‖z' p-z' q‖^2
 have hNs:∀p q,N p q=N q p:=fun p q=>by simp only [N];rw [norm_sub_rev]
 have hsym:∀c:Plane→ Plane→ℝ,∑p∈X,∑q∈X,(c p q+c q p)*N p q =
   2*∑p∈X,∑q∈X,c p q*N p q:=by
  intro c
  simp only[add_mul,sum_add_distrib]
  rw[sum_comm (f:=fun p q=> c q p*N p q)]
  simp only[hNs];ring
 have hB:∑i,η i*actB X i z z =
   ∑p∈X,∑q∈X,c1 p q*N p q-∑p∈X,∑q∈X,c2 p q*N p q:=by
  simp only[Fintype.sum_sum_type,actB,roBA,ipSelf]
  rw[sub_eq_add_neg,←suP (fun p q=>c1 p q*N p q),
   ←suP (fun p q=>c2 p q*N p q),←sum_neg_distrib]
  congr 1
  ·refine sum_congr rfl fun i _=>?_
   simp only[hc1,N,hz'];split_ifs<;>ring
  ·refine sum_congr rfl fun i _=>?_
   simp only[hc2,N,hz'];split_ifs<;>ring
 have h1:=hsym c1
 have h2:=hsym c2
 simp only[lam,mu] at hS
 rw[hB]
 change ∑p∈X,∑q∈X,(c2 p q+c2 q p)*N p q ≤
  ∑p∈X,∑q∈X,(c1 p q+c1 q p)*N p q at hS
 linarith
end Locking
theorem secondOrder_extension {X:Finset Plane} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set Plane)) (v:Plane→ Plane)
  (hU:∀x∈X,∀y∈X,dist x y=1→0≤ inner ℝ (x-y) (v x-v y))
  (hT:∀x∈X,∀y∈X,dist x y=diam X→ inner ℝ (x-y) (v x-v y)≤0):
  HasSecondOrderExtension X v:=by
 set v':X→ Plane:=fun x=> v x
 have hv:∀i,0≤ actA X i v':=by
  rintro (⟨x,y⟩ | ⟨x,y⟩)
  ·simp only [actA,roLA,v']
   split_ifs with h
   ·have:=hU x x.2 y y.2 h;linarith
   ·simp
  ·simp only [actA,roLA,v']
   split_ifs with h
   ·have:=hT x x.2 y y.2 h;linarith
   ·simp
 obtain ⟨M,δ,hδ,hsol⟩:=exSOS (actA X) (actB X)
  (fun η hη h0 z=>acS hsep hcol η hη h0 z) v' hv
 refine ⟨M,δ,hδ,fun t ht=>?_⟩
 obtain ⟨z,hz,hf4⟩:=hsol t ht
 refine ⟨extV X z,fun x hx=>?_,fun x hx y hy hxy=>?_,fun x hx y hy hxy=>?_⟩
 ·rw [exVM X z hx]
  calc
   ‖z ⟨x,hx⟩-t•v x‖=‖(z-t•v') ⟨x,hx⟩‖:=rfl
   _≤‖z-t•v'‖:=norm_le_pi_norm _ _
   _≤ M*t^2:=hz
 ·have h:=hf4 (Sum.inl (⟨x,hx⟩,⟨y,hy⟩))
  rw[acAAA] at h
  simp only[hxy,if_true,one_mul,one_pow] at h
  rw[exVM X z hx,exVM X z hy]
  nlinarith[dist_nonneg (x:=x+z ⟨x,hx⟩) (y:=y+z ⟨y,hy⟩)]
 ·have h:=hf4 (Sum.inr (⟨x,hx⟩,⟨y,hy⟩))
  rw[acAAA2] at h
  simp only[hxy,if_true,one_mul] at h
  rw[exVM X z hx,exVM X z hy]
  have hD:0≤ diam X:=by rw [←hxy];exact dist_nonneg
  nlinarith[dist_nonneg (x:=x+z ⟨x,hx⟩) (y:=y+z ⟨y,hy⟩)]
end
end FirstOrderLocking
end E99.SecondOrder
end
section
/-
# Erdős Problem 99: H8 for the skeleton of a contact-minimal minimizer from a strict stress

Written by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

What this file does. SkeletonEHyp.lean derives the row count H8 for the skeleton of a
contact-minimal minimizer `A` from three named hypotheses: `HasPointwiseStress A`,
`StressSign A` and `SecondOrderExtension A`. This file removes the second and the third. They
are the conclusions of N. Stewart's theorems `stress_sign` and `secondOrder_extension` (copied
in SkeletonSecondOrderA.lean and SkeletonSecondOrderB.lean, namespace `E99.SecondOrder`) for
the set `A`, and his theorems apply to every separated set that is not contained in a line. A
contact-minimal minimizer with `3 ≤ n` is such a set. What remains as a hypothesis is an
equilibrium stress in pointwise form that is positive on the unit pairs
(`HasUnitPositiveStress A`, which follows from `HasPointwiseStress A`). This file does not
derive it.
-/
namespace E99.SkeletonGlue
open Set Metric EuclideanGeometry
open scoped InnerProductSpace
open E99.ContactMinimal E99.Skeleton
def HaUPS (A:Finset ℝ²):Prop:=
 ∃lam mu:ℝ²→ℝ²→ℝ,
  (∀x y,0≤ lam x y)∧(∀x y,0≤ mu x y) ∧
  (∀x y,lam x y=lam y x)∧(∀x y,mu x y=mu y x) ∧
  (∀x y,dist x y≠1→ lam x y=0) ∧
  (∀x y,dist x y≠diam (A:Set ℝ²)→ mu x y=0) ∧
  (∀x∈A,∀y∈A,dist x y=1→0< lam x y) ∧
  ∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)
theorem haU1 {A:Finset ℝ²}
  (h:HasPointwiseStress A):HaUPS A:=by
 obtain ⟨lam,mu,hl01,hmu0,hl5,hmus,hl11,hmD,hl4,-,heq⟩:=h
 exact ⟨lam,mu,hl01,hmu0,hl5,hmus,hl11,hmD,hl4,heq⟩
/-- **The stress sign for a separated set that is not contained in a line**: Stewart's theorem
`stress_sign`. -/
theorem stSOS {A:Finset ℝ²}
  (hsep:∀x∈A,∀y∈A,x≠y→1≤ dist x y) (hcol:¬Collinear ℝ (A:Set ℝ²)):
  StressSign A:=fun lam mu hl01 hmu0 hl5 hmus hl11 hmD heq z =>
 E99.SecondOrder.stress_sign (X:=A) hsep hcol lam mu hl01 hmu0 hl5 hmus hl11 hmD heq z
/-- **The second-order extension for a separated set that is not contained in a line**:
Stewart's theorem `secondOrder_extension`. -/
theorem seOEO {A:Finset ℝ²}
  (hsep:∀x∈A,∀y∈A,x≠y→1≤ dist x y) (hcol:¬Collinear ℝ (A:Set ℝ²)):
  SecondOrderExtension A:=fun v hU hT =>
 E99.SecondOrder.secondOrder_extension (X:=A) hsep hcol v hU hT
theorem separated {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  ∀x∈A,∀y∈A,x≠y→1≤ dist x y:=fun x hx y hy hxy=>hA.1.2.1.1 x hx y hy hxy
theorem noC {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (hn:3≤ n):
  ¬Collinear ℝ (A:Set ℝ²):=fun h =>
 skNC hA hn (h.subset (Finset.coe_subset.2 (skS A)))
theorem stS {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (hn:3≤ n):
  StressSign A:=stSOS (separated hA) (noC hA hn)
theorem seOE {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (hn:3≤ n):
  SecondOrderExtension A:=
 seOEO (separated hA) (noC hA hn)
theorem skRCO {n:ℕ} {A:Finset ℝ²}
  (hA:IsContactMinimal n A) (hn:3≤ n) (hs24:HaUPS A):
  2*(skeleton A).card ≤
   (Erdos99.unitEdges (skeleton A)).card+(Erdos99.diamPairs (skeleton A)).card+2:=by
 obtain ⟨lam,mu,hl01,hmu0,hl5,hmus,hl11,hmD,hl4,heq⟩:=hs24
 exact skRCO3 hA (stS hA hn) (seOE hA hn)
  lam mu hl01 hmu0 hl5 hmus hl11 hmD hl4 heq
theorem skRCO2 {n:ℕ} {A:Finset ℝ²}
  (hA:IsContactMinimal n A) (hn:3≤ n) (hs24:HasPointwiseStress A):
  2*(skeleton A).card ≤
   (Erdos99.unitEdges (skeleton A)).card+(Erdos99.diamPairs (skeleton A)).card+2:=
 skRCO hA hn
  (haU1 hs24)
end E99.SkeletonGlue
end
section
/-
# Erdős Problem 99: the pointwise strict stress of a contact-minimal minimizer

Written by the agent of experiment E-39 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-39.

This file uses `Interface.lean` (experiment E-26), `ContactMinimal.lean`
(E-12), `StrictStress.lean` (E-19), `SkeletonRelease.lean` and
`SkeletonEHyp.lean` (E-27) and does not compile alone. Check:
  oma_local_check.py assemble Joined.lean Interface.lean ContactMinimal.lean \
      StrictStress.lean SkeletonRelease.lean SkeletonEHyp.lean PointwiseStress.lean
  oma_local_check.py lemmas Joined.lean
The result of this check is recorded in the project note README-pointwise-stress and the project log E-39.

The definitions `HasPointwiseStress`, `StressSign`, `SecondOrderExtension`, `IsFlex` are those
of `SkeletonEHyp.lean` (namespace `E99.Skeleton`), unchanged.
-/
namespace E99.PointwiseStress
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.StrictStress E99.Skeleton
lemma abILO {p q zp zq vp vq:ℝ²} {t M N:ℝ} (ht0:0< t) (ht1:t<1)
  (hl7:dist (p+zp) (q+zq)=dist p q)
  (hp:‖zp-t•vp‖≤ M*t^2) (hq:‖zq-t•vq‖≤ M*t^2)
  (hvp:‖vp‖≤ N) (hvq:‖vq‖≤ N):
  |⟪p-q,vp-vq⟫_ℝ| ≤(2*|M| *dist p q+2*(|M|+N)^2)*t:=by
 have hd:dist p q=‖p-q‖:=distN p q
 have hζ:zp-zq=t•(vp-vq)+((zp-t•vp)-(zq-t•vq)):=by
  rw[smul_sub]
  abel
 have hsq:‖(p-q)+(zp-zq)‖^2=‖p-q‖^2:=by
  have h2:(p-q)+(zp-zq)=(p+zp)-(q+zq):=by abel
  rw[h2,←distN,←distN,hl7]
 rw[norm_add_sq_real] at hsq
 have hin:⟪p-q,zp-zq⟫_ℝ =
   t*⟪p-q,vp-vq⟫_ℝ+⟪p-q,(zp-t•vp)-(zq-t•vq)⟫_ℝ:=by
  have h:=congrArg (fun u:ℝ²=>⟪p-q,u⟫_ℝ) hζ
  simp only[ipAddR,real_inner_smul_right] at h
  exact h
 have key:2*(t*⟪p-q,vp-vq⟫_ℝ) =
   -(2*⟪p-q,(zp-t•vp)-(zq-t•vq)⟫_ℝ)-‖zp-zq‖^2:=by
  rw[hin] at hsq
  linarith
 have ht2:t^2≤ t:=by nlinarith
 have hM:M*t^2≤ |M| *t^2:=
  mulLeR (le_abs_self M) (sq_nonneg t)
 have hr:‖(zp-t•vp)-(zq-t•vq)‖≤2*(|M| *t^2):=by
  have h:=norm_sub_le (zp-t•vp) (zq-t•vq)
  linarith
 have hdr:|⟪p-q,(zp-t•vp)-(zq-t•vq)⟫_ℝ| ≤‖p-q‖*(2*(|M| *t^2)):=
  (abs_real_inner_le_norm _ _).trans (mulLeL hr (normNN _))
 have hz:∀{z v:ℝ²},‖z-t•v‖≤ M*t^2→‖v‖≤ N→‖z‖≤ t*(|M|+N):=by
  intro z v hzv hv
  have h1:‖z‖≤‖z-t•v‖+‖t•v‖:=by
   have h:=norm_add_le (z-t•v) (t•v)
   rw[sub_add_cancel] at h
   exact h
  have h2:‖t•v‖=t*‖v‖:=by
   rw[norm_smul,Real.norm_of_nonneg ht0.le]
  have h3:|M| *t^2≤ |M| *t:=mulLeL ht2 (abs_nonneg M)
  have h4:t*‖v‖≤ t*N:=mulLeL hv ht0.le
  rw[h2] at h1
  linarith
 have hζn:‖zp-zq‖≤2*(t*(|M|+N)):=by
  have h:=norm_sub_le zp zq
  linarith[hz hp hvp,hz hq hvq]
 have hζ2:‖zp-zq‖^2≤(2*(t*(|M|+N)))^2:=
  pow_le_pow_left₀ (normNN _) hζn 2
 have hζ0:0≤‖zp-zq‖^2:=sq_nonneg _
 have hC:t*((2*|M| *dist p q+2*(|M|+N)^2)*t) =
   ‖p-q‖*(2*(|M| *t^2))+(2*(t*(|M|+N)))^2/2:=by
  rw[hd]
  ring
 obtain ⟨hdr1,hdr2⟩:=abs_le.mp hdr
 rw[abs_le]
 constructor
 ·refine le_of_mul_le_mul_left ?_ ht0
  rw[mul_neg,hC]
  linarith
 ·refine le_of_mul_le_mul_left ?_ ht0
  rw[hC]
  linarith
theorem isFOA {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (hext:SecondOrderExtension A) {v:ℝ²→ℝ²}
  (hU:∀x∈A,∀y∈A,dist x y=1→0≤⟪x-y,v x-v y⟫_ℝ)
  (hT:∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→⟪x-y,v x-v y⟫_ℝ≤0):
  IsF A v:=by
 obtain ⟨M,δ₁,hδ₁,hz⟩:=hext v hU hT
 obtain ⟨δ,hδ⟩:=exIG hA.1.2.1.1
 obtain ⟨N,hN⟩:∃N:ℝ,N=∑x∈A,‖v x‖:=⟨_,rfl⟩
 have hN0:0≤ N:=by
  rw[hN]
  exact sum_nonneg fun x _=>normNN _
 have hvN:∀x∈A,‖v x‖≤ N:=by
  intro x hx
  rw[hN]
  exact single_le_sum (f:=fun x=>‖v x‖) (fun y _=>normNN _) hx
 have hD:0< diam (A:Set ℝ²):=lt_of_lt_of_le one_pos (onLD hA.1.2.1)
 have hc:0< |M|+N+1:=by linarith [abs_nonneg M]
 have hδ₂:0< min δ₁ (min 1 (δ/(4*(|M|+N+1)))):=
  lt_min hδ₁ (lt_min one_pos (div_pos hδ.1 (mulPos four_pos hc)))
 have hb9:∀p∈A,∀q∈A,dist p q=1∨dist p q=diam (A:Set ℝ²) →
   ∀t:ℝ,0< t→ t< min δ₁ (min 1 (δ/(4*(|M|+N+1)))) →
    |⟪p-q,v p-v q⟫_ℝ| ≤(2*|M| *dist p q+2*(|M|+N)^2)*t:=by
  intro p hp q hq hpq t ht0 ht
  have ht1:t<δ₁:=lt_of_lt_of_le ht (min_le_left _ _)
  have ht2:t<1:=lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
  have ht3:t<δ/(4*(|M|+N+1)):=
   lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨z,hzv,hzU,hzT⟩:=hz t ⟨ht0,ht1⟩
  have hs17:∀x∈A,‖z x‖<δ/4:=by
   intro x hx
   have h1:‖z x‖≤‖z x-t•v x‖+‖t•v x‖:=by
    have h:=norm_add_le (z x-t•v x) (t•v x)
    rw[sub_add_cancel] at h
    exact h
   have h2:‖t•v x‖=t*‖v x‖:=by
    rw[norm_smul,Real.norm_of_nonneg ht0.le]
   have h4:M*t^2≤ |M| *t:=by
    have h5:t^2≤ t:=by nlinarith
    exact (mulLeR (le_abs_self M) (sq_nonneg t)).trans
     (mulLeL h5 (abs_nonneg M))
   have h6:t*‖v x‖≤ t*N:=mulLeL (hvN x hx) ht0.le
   have h7:t*(4*(|M|+N+1))<δ:=(lt_div_iff₀ (mulPos four_pos hc)).mp ht3
   have h8:=hzv x hx
   rw[h2] at h1
   linarith
  have hf:∀x∈A,dist (x+z x) x<δ/4:=by
   intro x hx
   rw[distN,add_sub_cancel_left]
   exact hs17 x hx
  have hl13:=(locking hA hδ (fun x=> x+z x) hf).mp
   ⟨fun x hx y hy hne=>by
     by_cases h1:dist x y=1
     ·exact hzU x hx y hy h1
     ·exact (hδ.onLD3 (f:=fun x=> x+z x) hf hx hy hne h1).le,
    fun x hx y hy=>by
     by_cases hne:x=y
     ·rw [hne,dist_self]
      exact hD.le
     ·by_cases h1:dist x y=diam (A:Set ℝ²)
      ·exact hzT x hx y hy h1
      ·exact (hδ.diLD (f:=fun x=> x+z x) hf hx hy hne h1).le⟩
  have hl7:dist (p+z p) (q+z q)=dist p q:=by
   rcases hpq with h1 | h1
   ·rw [h1]
    exact hl13.1 p hp q hq h1
   ·rw [h1]
    exact hl13.2 p hp q hq h1
  exact abILO ht0 ht2 hl7 (hzv p hp) (hzv q hq) (hvN p hp) (hvN q hq)
 have hz4:∀p∈A,∀q∈A,dist p q=1∨dist p q=diam (A:Set ℝ²) →
   ⟪p-q,v p-v q⟫_ℝ=0:=by
  intro p hp q hq hpq
  exact abs_eq_zero.mp (le_antisymm (leZOF hδ₂ (hb9 p hp q hq hpq))
   (abs_nonneg _))
 exact ⟨fun p hp q hq h=>hz4 p hp q hq (Or.inl h),
  fun p hp q hq h=>hz4 p hp q hq (Or.inr h)⟩
noncomputable def cuW (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):ℝ:=
 if dist x y=D then |μ (x,y)| else 0
lemma cuWOE {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y=D):
  cuW D μ x y=|μ (x,y)|:=if_pos h
lemma cuWON {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y≠D):
  cuW D μ x y=0:=if_neg h
lemma cuWN (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):0≤ cuW D μ x y:=by
 by_cases h:dist x y=D
 ·rw [cuWOE h]
  exact abs_nonneg _
 ·exact (cuWON h).ge
noncomputable def syW (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):ℝ:=
 cuW D μ x y+cuW D μ y x
lemma syWN (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):0≤ syW D μ x y:=
 add_nonneg (cuWN D μ x y) (cuWN D μ y x)
lemma syWC (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):
  syW D μ x y=syW D μ y x:=add_comm _ _
lemma syWON {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y≠D):
  syW D μ x y=0:=by
 have h':dist y x≠D:=by
  rw[dist_comm]
  exact h
 unfold syW
 rw[cuWON h,cuWON h',add_zero]
lemma syWP {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y=D)
  (hp8:0<μ (x,y)):0< syW D μ x y:=by
 unfold syW
 rw[cuWOE h]
 exact add_pos_of_pos_of_nonneg (abs_pos.mpr hp8.ne') (cuWN D μ y x)
lemma suPI (A:Finset ℝ²) (c:ℝ²→ℝ²→ℝ) (v:ℝ²→ℝ²):
  ∑x∈A,∑y∈A,c x y*⟪x-y,v x-v y⟫_ℝ =
   ∑x∈A,⟪∑y∈A,(c x y+c y x)•(x-y),v x⟫_ℝ:=by
 have h1:∀x∈A,⟪∑y∈A,(c x y+c y x)•(x-y),v x⟫_ℝ =
   ∑y∈A,c x y*⟪x-y,v x⟫_ℝ+∑y∈A,c y x*⟪x-y,v x⟫_ℝ:=by
  intro x _
  rw[sum_inner,←sum_add_distrib]
  refine sum_congr rfl fun y _=>?_
  rw[ipSmL,add_mul]
 have h2:∑x∈A,∑y∈A,c x y*⟪x-y,v y⟫_ℝ =
   -∑x∈A,∑y∈A,c y x*⟪x-y,v x⟫_ℝ:=by
  rw[sum_comm,←sum_neg_distrib]
  refine sum_congr rfl fun x _=>?_
  rw[←sum_neg_distrib]
  refine sum_congr rfl fun y _=>?_
  rw[←neg_sub x y,inner_neg_left,mul_neg]
 have h3:∑x∈A,∑y∈A,c x y*⟪x-y,v x-v y⟫_ℝ =
   ∑x∈A,∑y∈A,c x y*⟪x-y,v x⟫_ℝ -
    ∑x∈A,∑y∈A,c x y*⟪x-y,v y⟫_ℝ:=by
  rw[←sum_sub_distrib]
  refine sum_congr rfl fun x _=>?_
  rw[←sum_sub_distrib]
  refine sum_congr rfl fun y _=>?_
  rw[ipSubR,mul_sub]
 rw[h3,h2,sub_neg_eq_add,sum_congr rfl h1,sum_add_distrib]
lemma suFES (A:Finset ℝ²) (D:ℝ) (μ:ℝ²×ℝ²→ℝ)
  (hμ:∀z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=D),0<μ z) (v:ℝ²→ℝ²):
  ∑z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=D),μ z*⟪z.1-z.2,v z.1-v z.2⟫_ℝ =
   ∑x∈A,⟪∑y∈A,syW D μ x y•(x-y),v x⟫_ℝ:=by
 have h1:∑z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=D),
    μ z*⟪z.1-z.2,v z.1-v z.2⟫_ℝ =
   ∑x∈A,∑y∈A,cuW D μ x y*⟪x-y,v x-v y⟫_ℝ:=by
  rw[Finset.sum_filter,sum_product]
  refine sum_congr rfl fun x hx=>sum_congr rfl fun y hy=>?_
  by_cases h:dist x y=D
  ·have hp8:=hμ (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩)
   rw[cuWOE h,abs_of_pos hp8]
   exact if_pos h
  ·rw [cuWON h,zero_mul]
   exact if_neg h
 rw[h1]
 exact suPI A (cuW D μ) v
noncomputable def row:(ℝ²×ℝ²) ⊕ (ℝ²×ℝ²)→(ℝ²→ℝ²) →ₗ[ℝ] ℝ:=
 Sum.elim (fun z=>edF z.1 z.2) (fun z=>-edF z.1 z.2)
lemma roI (z:ℝ²×ℝ²) (v:ℝ²→ℝ²):
  row (Sum.inl z) v=⟪z.1-z.2,v z.1-v z.2⟫_ℝ:=rfl
lemma roI2 (z:ℝ²×ℝ²) (v:ℝ²→ℝ²):
  row (Sum.inr z) v=-⟪z.1-z.2,v z.1-v z.2⟫_ℝ:=rfl
theorem hpS2 {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (hext:SecondOrderExtension A):HasPointwiseStress A:=by
 have hmU:∀z:ℝ²×ℝ²,z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=1) ↔
   z.1∈A∧z.2∈A∧dist z.1 z.2=1:=by
  intro z
  rw[mem_filter,mem_product,and_assoc]
 have hmT:∀z:ℝ²×ℝ²,
   z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=diam (A:Set ℝ²)) ↔
    z.1∈A∧z.2∈A∧dist z.1 z.2=diam (A:Set ℝ²):=by
  intro z
  rw[mem_filter,mem_product,and_assoc]
 obtain ⟨μ₀,hμ₀,hsum⟩:=stP
  (((A ×ˢ A).filter (fun z=>dist z.1 z.2=1)).disjSum
   ((A ×ˢ A).filter (fun z=>dist z.1 z.2=diam (A:Set ℝ²)))) row (by
   intro v hv
   have hf11:IsF A v:=isFOA hA hext
    (fun x hx y hy hxy =>
     hv (Sum.inl (x,y)) (Finset.inl_mem_disjSum.mpr ((hmU _).mpr ⟨hx,hy,hxy⟩)))
    (fun x hx y hy hxy=>by
     have h0:=hv (Sum.inr (x,y))
      (Finset.inr_mem_disjSum.mpr ((hmT _).mpr ⟨hx,hy,hxy⟩))
     rw[roI2] at h0
     exact neg_nonneg.mp h0)
   intro e he
   rcases Finset.mem_disjSum.mp he with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
   ·obtain ⟨h1,h2,h3⟩:=(hmU z).mp hz
    rw[roI]
    exact hf11.1 z.1 h1 z.2 h2 h3
   ·obtain ⟨h1,h2,h3⟩:=(hmT z).mp hz
    rw[roI2,hf11.2 z.1 h1 z.2 h2 h3,neg_zero])
 have hf12:∀v:ℝ²→ℝ²,
   ∑x∈A,⟪∑y∈A,syW 1 (fun z=>μ₀ (Sum.inl z)) x y•(x-y),v x⟫_ℝ =
    ∑x∈A,⟪∑y∈A,
     syW (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)) x y•(x-y),v x⟫_ℝ:=by
  intro v
  have h1:=hsum v
  rw[sum_disjSum] at h1
  have hU:∑z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=1),
     μ₀ (Sum.inl z)*row (Sum.inl z) v =
    ∑x∈A,⟪∑y∈A,syW 1 (fun z=>μ₀ (Sum.inl z)) x y•(x-y),v x⟫_ℝ:=
   suFES A 1 (fun z=>μ₀ (Sum.inl z))
    (fun z hz=>hμ₀ _ (Finset.inl_mem_disjSum.mpr hz)) v
  have hT:∑z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=diam (A:Set ℝ²)),
     μ₀ (Sum.inr z)*row (Sum.inr z) v =
    -∑x∈A,⟪∑y∈A,
     syW (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)) x y•(x-y),v x⟫_ℝ:=by
   rw[←suFES A (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z))
    (fun z hz=>hμ₀ _ (Finset.inr_mem_disjSum.mpr hz)) v,←sum_neg_distrib]
   refine sum_congr rfl fun z _=>?_
   rw[roI2,mul_neg]
  rw[hU,hT] at h1
  exact add_neg_eq_zero.mp h1
 have heq:∀x∈A,∑y∈A,syW 1 (fun z=>μ₀ (Sum.inl z)) x y•(x-y) =
   ∑y∈A,syW (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)) x y•(x-y):=by
  obtain ⟨F,hF⟩:∃F:ℝ²→ℝ²,∀x,F x =
    ∑y∈A,syW 1 (fun z=>μ₀ (Sum.inl z)) x y•(x-y) -
     ∑y∈A,syW (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)) x y•(x-y):=
   ⟨_,fun _=>rfl⟩
  have h0:∑x∈A,⟪F x,F x⟫_ℝ=0:=by
   have h1:∀x∈A,⟪F x,F x⟫_ℝ =
     ⟪∑y∈A,syW 1 (fun z=>μ₀ (Sum.inl z)) x y•(x-y),F x⟫_ℝ -
      ⟪∑y∈A,syW (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)) x y•(x-y),
       F x⟫_ℝ:=by
    intro x _
    rw[←ipSubL,←hF x]
   rw[sum_congr rfl h1,sum_sub_distrib,hf12 F,sub_self]
  intro x hx
  have h2:=(sum_eq_zero_iff_of_nonneg (fun x _=>real_inner_self_nonneg)).mp h0 x hx
  have h3:F x=0:=inner_self_eq_zero.mp h2
  rw[hF x] at h3
  exact sub_eq_zero.mp h3
 exact ⟨syW 1 (fun z=>μ₀ (Sum.inl z)),
  syW (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)),
  fun x y=>syWN _ _ x y,fun x y=>syWN _ _ x y,
  fun x y=>syWC _ _ x y,fun x y=>syWC _ _ x y,
  fun x y h=>syWON h,fun x y h=>syWON h,
  fun x hx y hy h=>syWP h
   (hμ₀ _ (Finset.inl_mem_disjSum.mpr ((hmU _).mpr ⟨hx,hy,h⟩))),
  fun x hx y hy h=>syWP h
   (hμ₀ _ (Finset.inr_mem_disjSum.mpr ((hmT _).mpr ⟨hx,hy,h⟩))),
  heq⟩
end E99.PointwiseStress
end
section
/-
# Erdős Problem 99: the skeleton of a contact-minimal minimizer has the hypotheses of Theorem E

Written by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

What this file does. It joins three results and states the outcome with no hypothesis on
stresses or on rigidity.
1. SkeletonEHyp.lean (E-27): the row count H8 for the skeleton of a contact-minimal minimizer
   `A` from the three named hypotheses `HasPointwiseStress A`, `StressSign A` and
   `SecondOrderExtension A`, and every other field of `Erdos99.EHyp (skeleton A)` except
   `density`.
2. SkeletonGlue.lean (E-27): `StressSign A` and `SecondOrderExtension A` for `3 ≤ n`, from
   N. Stewart's theorems `stress_sign` and `secondOrder_extension` (copied in
   SkeletonSecondOrderA.lean and SkeletonSecondOrderB.lean).
3. PointwiseStress.lean (experiment E-39): `HasPointwiseStress A` from
   `SecondOrderExtension A`.
-/
namespace E99.SkeletonMain
open Set Metric EuclideanGeometry
open scoped InnerProductSpace
open E99.ContactMinimal E99.Skeleton
theorem haP1 {n:ℕ} {A:Finset ℝ²}
  (hA:IsContactMinimal n A) (hn:3≤ n):HasPointwiseStress A:=
 E99.PointwiseStress.hpS2 hA (E99.SkeletonGlue.seOE hA hn)
theorem skeleton_rowCount {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (hn:3≤ n):
  2*(skeleton A).card ≤
   (Erdos99.unitEdges (skeleton A)).card+(Erdos99.diamPairs (skeleton A)).card+2:=
 E99.SkeletonGlue.skRCO2 hA hn
  (haP1 hA hn)
end E99.SkeletonMain
end
section
open Finset Filter Metric Relation
open E99.ContactMinimal E99.Skeleton
namespace E99.MatchingNormalization
private abbrev Plane:=EuclideanSpace ℝ (Fin 2)
structure CoC2 (A S:Finset Plane):Prop where
 separated:Erdos99.IsSeparated S
 triangleFree:¬Erdos99.HasUnitTriangle S
 matching:MatchingDiameter S
 connected:(Erdos99.contactGraph S).Connected
 sameDiameter:diam (S:Set Plane)=diam (A:Set Plane)
 rows:2*S.card≤(Erdos99.unitEdges S).card+(Erdos99.diamPairs S).card+2
theorem exists_core {n:ℕ} {A:Finset Plane} (hn:3≤ n)
  (hA:TrFM n A) (hm3:MatchingDiameter A):
  ∃S:Finset Plane,CoC2 A S:=by
 obtain ⟨P,hP⟩:=exICM ⟨A,hA,hm3⟩
 have hd9:diam (P:Set Plane)=diam (A:Set Plane):=
  le_antisymm (isMinOn_iff.mp hP.1.2.2.1 A ⟨hA.1,hA.2.1⟩)
   (isMinOn_iff.mp hA.2.2.1 P ⟨hP.1.1,hP.1.2.1⟩)
 let S:=skeleton P
 have hSp:diam (S:Set Plane)=diam (P:Set Plane):=diS hP
 have hmS1:MatchingDiameter S:=by
  rintro ⟨p,hp,q,hq,r,hr,hne,hpq,hpr⟩
  exact hP.2.1 ⟨p,skS P hp,q,skS P hq,r,
   skS P hr,hne,hpq.trans hSp,hpr.trans hSp⟩
 refine ⟨S,⟨skIS hP.1,skNUT hP.1,hmS1,
  skeleton_connected hP,hSp.trans hd9,E99.SkeletonMain.skeleton_rowCount hP hn⟩⟩
private theorem unitRows_eq (S:Finset Plane):(Erdos99.unitEdges S).card =
  (by
   classical
   exact (((S ×ˢ S).filter fun z=> z.1≠z.2∧dist z.1 z.2=1).image
    (fun z=>Sym2.mk z.1 z.2)).card:ℕ):=by
 classical
 have hs10:Erdos99.unitEdges S =
   (((S ×ˢ S).filter fun z=> z.1≠z.2∧dist z.1 z.2=1).image
    (fun z=>Sym2.mk z.1 z.2)):=by
  unfold Erdos99.unitEdges
  congr 1
  ext z
  simp only[mem_filter]
  exact and_congr_right fun _=>⟨fun hd=>⟨fun h=>by simp [h] at hd,hd⟩,And.right⟩
 exact congrArg Finset.card hs10
theorem normalization:OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1.H1:=by
 classical
 unfold OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1.H1
 filter_upwards [Filter.eventually_ge_atTop (3:ℕ)] with n hn
 intro A hc5 hsep hu4 htriangle hm3 hm8
 have hA:TrFM n A:=
  ⟨hc5,⟨hsep,hu4⟩,isMinOn_iff.mpr (fun B hB=>hm8 B hB.1 hB.2.1),htriangle⟩
 obtain ⟨S,hS⟩:=exists_core hn hA hm3
 have hc18:∀p∈S,∀q∈S,
   ReflTransGen (fun x y=> x∈S∧y∈S∧dist x y=1) p q:=by
  intro p hp q hq
  have hr3:=hS.connected.preconnected ⟨p,hp⟩ ⟨q,hq⟩
  rw[SimpleGraph.reachable_eq_reflTransGen] at hr3
  exact ReflTransGen.lift (Subtype.val:S→ Plane)
   (fun x y h=>⟨x.prop,y.prop,h⟩) _ _ hr3
 refine ⟨S,hS.separated,hS.triangleFree,hS.matching,hc18,hS.sameDiameter,?_⟩
 have hr9:=hS.rows
 rw[unitRows_eq] at hr9
 exact hr9
end E99.MatchingNormalization
end
theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1.H1 :=
  E99.MatchingNormalization.normalization
