import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1
/- Physical finite-prefix adaptation of OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6. Modified for SI units and finitely many species.
Credit: @my-other-github-account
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
-/
/- Modified: normalized bounded-field family and momentum continuation. -/
/- Modified: controlled normalized local existence, endpoint controls and closed-slab pasting. -/
section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5

namespace OAI

/-! The multispecies relativistic Vlasov–Maxwell system on three-dimensional Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVMS

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ × Phase → ℝ
abbrev Field := ℝ × Vec → Vec

def q (v : Vec) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v : Vec) : Vec := (q v)⁻¹ • v

def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i (1 : ℝ))
def cross (a b : Vec) : Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

def spatialPartial (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i : Fin 3, spatialPartial (fun y => F y i) x i

def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![spatialPartial (fun y => F y 2) x 1 - spatialPartial (fun y => F y 1) x 2,
    spatialPartial (fun y => F y 0) x 2 - spatialPartial (fun y => F y 2) x 0,
    spatialPartial (fun y => F y 1) x 0 - spatialPartial (fun y => F y 0) x 1]

structure Species (ι : Type) [Fintype ι] where
  kappa : ι → ℝ
  weight : ι → ℝ
  kappa_ne : ∀ a, kappa a ≠ 0
  weight_ne : ∀ a, weight a ≠ 0
  ratio_pos : ∀ a, 0 < weight a / kappa a

variable {ι : Type} [Fintype ι]

def rho (σ : Species ι) (g : ι → Phase → ℝ) (x : Vec) : ℝ :=
  ∑ a, σ.weight a * ∫ v : Vec, g a (x, v)
def current (σ : Species ι) (g : ι → Phase → ℝ) (x : Vec) : Vec :=
  ∑ a, σ.weight a • ∫ v : Vec, g a (x, v) • velocity v




structure Solution (ι : Type) where
  f : ι → Particle
  E : Field
  B : Field

def particleSlab (T : ℝ) : Set (ℝ × Phase) := {z | z.1 ∈ Icc 0 T}
def fieldSlab (T : ℝ) : Set (ℝ × Vec) := {z | z.1 ∈ Icc 0 T}







end RVMS
end

end OAI

end

section

namespace OAI

/-! The one-species relativistic Vlasov–Maxwell system on three-dimensional Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ × Phase → ℝ
abbrev Field := ℝ × Vec → Vec

def q (v : Vec) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v : Vec) : Vec := (q v)⁻¹ • v

def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i (1 : ℝ))
def dot (a b : Vec) : ℝ := ∑ i : Fin 3, a i * b i
def cross (a b : Vec) : Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

def spatialPartial (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)

def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![spatialPartial (fun y => F y 2) x 1 - spatialPartial (fun y => F y 1) x 2,
    spatialPartial (fun y => F y 0) x 2 - spatialPartial (fun y => F y 2) x 0,
    spatialPartial (fun y => F y 1) x 0 - spatialPartial (fun y => F y 0) x 1]

def rho (g : Phase → ℝ) (x : Vec) : ℝ := ∫ v : Vec, g (x, v)
def current (g : Phase → ℝ) (x : Vec) : Vec :=
  ∫ v : Vec, g (x, v) • velocity v




structure Solution where
  f : Particle
  E : Field
  B : Field








end RVM
end

end OAI

end

section

namespace OAI

/-! Elementary relativistic geometry needed by the retarded-force identity. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM

lemma q_pos (v : Vec) : 0 < q v := by
  exact Real.sqrt_pos.2 (by positivity)











lemma dot_eq_inner (a b : Vec) : dot a b = inner ℝ a b := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma dot_self (a : Vec) : dot a a = ‖a‖ ^ 2 := by
  rw [dot_eq_inner, real_inner_self_eq_norm_sq]




































open scoped Topology

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM
open scoped Topology









lemma contDiff_q {k : ℕ∞ω} : ContDiff ℝ k q := by
  exact ((contDiff_const : ContDiff ℝ k (fun _ : Vec => (1 : ℝ))).add
    (contDiff_id.norm_sq ℝ)).sqrt (fun v => by positivity)

lemma contDiff_velocity {k : ℕ∞ω} : ContDiff ℝ k velocity := by
  exact (contDiff_q.inv (fun v => ne_of_gt (q_pos v))).smul contDiff_id





lemma sum_basis (v : Vec) : ∑ i : Fin 3, v i • basis i = v := by
  ext j
  simp [basis, Pi.single_apply]

lemma clm_sum_basis (L : Vec →L[ℝ] ℝ) (v : Vec) :
    L v = ∑ i : Fin 3, v i * L (basis i) := by
  conv_lhs => rw [← sum_basis v]
  simp only [map_sum, map_smul, smul_eq_mul]








lemma cross_dot_square (a b : Vec) :
    dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b)^2 := by
  simp [dot, cross, Fin.sum_univ_succ]
  ring

lemma norm_cross_le (a b : Vec) : ‖cross a b‖ ≤ ‖a‖*‖b‖ := by
  have h := cross_dot_square a b
  simp only [dot_self] at h
  nlinarith [norm_nonneg (cross a b), norm_nonneg a, norm_nonneg b,
    mul_nonneg (norm_nonneg a) (norm_nonneg b), sq_nonneg (dot a b)]












end RVM
end

end OAI

end

section

namespace OAI

noncomputable section

open Filter MeasureTheory Metric ODE Set
open scoped ContDiff NNReal Pointwise RealInnerProductSpace Topology

namespace RVM



def lorentzPhase (E B : Vec → Vec) (z : Phase) : Phase :=
  (velocity z.2, E z.1 + cross (velocity z.2) (B z.1))



end RVM

open MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace RVM








end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

open Filter MeasureTheory Metric ODE Set
open scoped ContDiff NNReal Pointwise RealInnerProductSpace Topology

namespace RVM





end RVM

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace RVM
section TimeFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]




end TimeFlow

def lorentzField (E B : Field) (z : ℝ × Phase) : Phase :=
  lorentzPhase (fun x => E (z.1,x)) (fun x => B (z.1,x)) z.2




end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

open Filter MeasureTheory Metric ODE Set
open scoped ContDiff NNReal Pointwise RealInnerProductSpace Topology

section WithinFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]






omit [NormedSpace ℝ E] in



variable [FiniteDimensional ℝ E]







end WithinFlow


lemma cross_smul_right (a b : Vec) (c : ℝ) : cross a (c • b) = c • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring





open Filter MeasureTheory Metric ODE Set
open scoped ContDiff NNReal Pointwise RealInnerProductSpace Topology

section SlabUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end SlabUniqueness





open Filter MeasureTheory Metric ODE Set
open scoped ContDiff NNReal Pointwise RealInnerProductSpace Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]




omit [FiniteDimensional ℝ E] in




end

open Filter MeasureTheory Metric ODE Set
open scoped ContDiff NNReal Pointwise RealInnerProductSpace Topology


section HaarFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


end HaarFlow






open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology







end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

open Filter MeasureTheory Metric ODE Set
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology






















lemma fderiv_phase_split {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : Phase → H} {y v u K : Vec} (hg : DifferentiableAt ℝ g (y,v)) :
    fderiv ℝ (fun z => g (z,v)) y u+fderiv ℝ (fun w => g (y,w)) v K =
      fderiv ℝ g (y,v) (u,K) := by
  have hiy : HasFDerivAt (fun z : Vec => (z,v))
      ((ContinuousLinearMap.id ℝ Vec).prod (0 : Vec →L[ℝ] Vec)) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
  have hiv : HasFDerivAt (fun w : Vec => (y,w))
      ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec)) v :=
    (hasFDerivAt_const y v).prodMk (hasFDerivAt_id v)
  have hy := hg.hasFDerivAt.comp y hiy
  have hv := hg.hasFDerivAt.comp v hiv
  have hy' : fderiv ℝ (fun z => g (z,v)) y u=fderiv ℝ g (y,v) (u,0) := by
    convert congrArg (fun L : Vec →L[ℝ] H => L u) hy.fderiv using 1 <;> rfl
  have hv' : fderiv ℝ (fun w => g (y,w)) v K=fderiv ℝ g (y,v) (0,K) := by
    convert congrArg (fun L : Vec →L[ℝ] H => L K) hv.fderiv using 1 <;> rfl
  rw [hy',hv']
  rw [← map_add]
  congr 1
  ext <;> simp




































section
open Filter MeasureTheory Metric ODE Set
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology










































end

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology









end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open Filter MeasureTheory Metric ODE Set
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace RVM


def crossCLM (n : Vec) : Vec →L[ℝ] Vec :=
  LinearMap.mkContinuous
    { toFun := cross n
      map_add' := by intro a b; ext i; fin_cases i <;> simp [cross] <;> ring
      map_smul' := by intro a b; exact cross_smul_right n b a }
    ‖n‖ (fun v => norm_cross_le n v)











end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace RVM
universe u v

section SpatialDerivatives
variable {A E W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma contDiff_iteratedFDeriv_slice {F : A × E → W} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : A × E => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp hF
  | succ n ih =>
    let G : A × E → (E [×n]→L[ℝ] W) := fun p => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2
    change ContDiff ℝ ∞ G at ih
    have he (p : A × E) : fderiv ℝ (fun x => G (p.1,x)) p.2 =
        (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ A E) := by
      have hin : HasFDerivAt (fun x : E => (p.1,x)) (ContinuousLinearMap.inr ℝ A E) p.2 := by
        convert (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2) using 1 <;> rfl
      exact ((ih.differentiable (by simp) p).hasFDerivAt.comp p.2 hin).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    change ContDiff ℝ ∞ (fun p : A × E =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) W).symm (fderiv ℝ (fun x => G (p.1,x)) p.2))
    simp_rw [he]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) W).symm.contDiff.comp
      ((ih.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const)

end SpatialDerivatives

section CompactFamily
variable {α : Type v} {E : Type u} [TopologicalSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

def SmoothCompactFamily (F : α → E → W) : Prop :=
  (∀ a, ContDiff ℝ ∞ (F a)) ∧ ∀ n : ℕ,
    Continuous (fun p : E × α => iteratedFDeriv ℝ n (F p.2) p.1)

lemma SmoothCompactFamily.ofJoint {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : A × E → W} (hG : ContDiff ℝ ∞ G) {ι : α → A} (hι : Continuous ι) :
    SmoothCompactFamily (fun a x => G (ι a,x)) := by
  refine ⟨fun a => hG.comp (contDiff_const.prodMk contDiff_id),fun n => ?_⟩
  exact (contDiff_iteratedFDeriv_slice hG n).continuous.comp
    ((hι.comp continuous_snd).prodMk continuous_fst)

lemma SmoothCompactFamily.continuous {F : α → E → W} (hF : SmoothCompactFamily F) :
    Continuous (fun p : E × α => F p.2 p.1) := by
  have h := (continuousMultilinearCurryFin0 ℝ E W).continuous.comp (hF.2 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using h

lemma SmoothCompactFamily.derivFamily {F : α → E → W} (hF : SmoothCompactFamily F) :
    SmoothCompactFamily (fun a => fderiv ℝ (F a)) := by
  refine ⟨fun a => (hF.1 a).fderiv_right (m:=∞) (by simp),fun n => ?_⟩
  have he (p : E × α) : iteratedFDeriv ℝ n (fderiv ℝ (F p.2)) p.1 =
      continuousMultilinearCurryRightEquiv' ℝ n E W (iteratedFDeriv ℝ (n+1) (F p.2) p.1) := by
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  simp_rw [he]
  exact (continuousMultilinearCurryRightEquiv' ℝ n E W).continuous.comp (hF.2 (n+1))

variable [MeasurableSpace α] [BorelSpace α] [CompactSpace α] [SecondCountableTopology α]
  [ProperSpace E] [CompleteSpace W]

omit [CompleteSpace W] in
lemma hasFDerivAt_integral_smoothFamily (μ : Measure α) [IsFiniteMeasure μ]
    {F : α → E → W} (hF : SmoothCompactFamily F) (x : E) :
    HasFDerivAt (fun y => ∫ a, F a y ∂μ) (∫ a, fderiv ℝ (F a) x ∂μ) x := by
  have hD := hF.derivFamily.continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=closedBall x 1) (bound:=fun _ => C) (F':=fun y a => fderiv ℝ (F a) y)
    (closedBall_mem_nhds x (by norm_num))
  · exact Eventually.of_forall (fun y => (hF.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ (fun a y hy => hC _ ⟨(y,a),⟨hy,mem_univ a⟩,rfl⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun a y _ => ((hF.1 a).differentiable (by simp) y).hasFDerivAt)

lemma contDiff_integral_smoothFamily_nat (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F : α → E → W}, SmoothCompactFamily F → ContDiff ℝ n (fun x => ∫ a, F a x ∂μ) := by
  induction n with
  | zero =>
    intro W _ _ _ F hF
    apply contDiff_zero.mpr
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hF.continuous.continuousOn
    intro x a _ ha
    exact (ha (mem_univ a)).elim
  | succ n ih =>
    intro W _ _ _ F hF
    rw [show (↑(n+1) : ℕ∞ω) = ↑n+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_integral_smoothFamily μ hF x).differentiableAt,by simp,?_⟩
    have he : fderiv ℝ (fun x => ∫ a, F a x ∂μ) = (fun x => ∫ a, fderiv ℝ (F a) x ∂μ) := by
      funext x
      exact (hasFDerivAt_integral_smoothFamily μ hF x).fderiv
    rw [he]
    exact ih hF.derivFamily

lemma contDiff_integral_smoothFamily (μ : Measure α) [IsFiniteMeasure μ]
    {F : α → E → W} (hF : SmoothCompactFamily F) : ContDiff ℝ ∞ (fun x => ∫ a, F a x ∂μ) := by
  rw [contDiff_infty]
  exact fun n => contDiff_integral_smoothFamily_nat μ n hF


end CompactFamily

variable {E W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]




end RVM
end

end OAI

end

section

namespace OAI

noncomputable section

section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace RVM















def curlMap : (Vec →L[ℝ] Vec) →L[ℝ] Vec :=
  ({ toFun := fun A => WithLp.toLp 2 ![A (basis 1) 2-A (basis 2) 1,
        A (basis 2) 0-A (basis 0) 2,A (basis 0) 1-A (basis 1) 0]
     map_add' := by intro A B; ext i; fin_cases i <;> simp <;> ring
     map_smul' := by intro r A; ext i; fin_cases i <;> simp <;> ring } :
       (Vec →L[ℝ] Vec) →ₗ[ℝ] Vec).toContinuousLinearMap

lemma curl_eq_curlMap {g : Vec → Vec} (hg : Differentiable ℝ g) (x : Vec) :
    curl g x=curlMap (fderiv ℝ g x) := by
  have hi (i j : Fin 3) : spatialPartial (fun y => g y i) x j=(fderiv ℝ g x (basis j)) i := by
    have hh := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x (hg x).hasFDerivAt
    change HasFDerivAt (fun y => g y i) _ x at hh
    rw [spatialPartial,hh.fderiv]
    rfl
  ext i
  fin_cases i <;> simp [curl,curlMap,hi]




def assembleDerivative {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Dt : W) (Dx : U →L[ℝ] W) : (ℝ × U) →L[ℝ] W :=
  (ContinuousLinearMap.fst ℝ ℝ U).smulRight Dt+Dx.comp (ContinuousLinearMap.snd ℝ ℝ U)




end RVM
end

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace RVM



end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

section

def SpatiallySmoothSlab {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : ℝ) (F : ℝ × U → W) : Prop :=
  (∀ t∈Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => F (t,x))) ∧
    ∀ k : ℕ, ContinuousOn (fun p : ℝ × U => iteratedFDeriv ℝ k (fun x => F (p.1,x)) p.2)
      {p | p.1∈Icc (0:ℝ) T}



universe u

def SpatialJetRegular {U W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ∞) (J : Set ℝ) (F : ℝ × U → W) : Prop :=
  (∀ t∈J, ContDiff ℝ ∞ (fun x => F (t,x))) ∧
    ∀ j : ℕ, ContDiffOn ℝ n (fun p : ℝ × U => iteratedFDeriv ℝ j (fun x => F (p.1,x)) p.2) {p | p.1∈J}

variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}

lemma SpatiallySmoothSlab.spatialJetRegular {F : ℝ × U → W} {T : ℝ}
    (hF : SpatiallySmoothSlab T F) : SpatialJetRegular 0 (Icc 0 T) F :=
  ⟨hF.1,fun j => contDiffOn_zero.mpr (hF.2 j)⟩

lemma SpatialJetRegular.regular {F : ℝ × U → W} (hF : SpatialJetRegular n J F) :
    ContDiffOn ℝ n F {p | p.1∈J} := by
  have h := (continuousMultilinearCurryFin0 ℝ U W).contDiff.comp_contDiffOn (hF.2 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply,Prod.mk.eta] using h

lemma SpatialJetRegular.deriv {F : ℝ × U → W} (hF : SpatialJetRegular n J F) :
    SpatialJetRegular n J (fun p : ℝ × U => fderiv ℝ (fun x => F (p.1,x)) p.2) := by
  refine ⟨fun t ht => (hF.1 t ht).fderiv_right (m:=∞) (by simp),fun j => ?_⟩
  let A : (U [×(j+1)]→L[ℝ] W) →L[ℝ] (U [×j]→L[ℝ] U →L[ℝ] W) :=
    (continuousMultilinearCurryRightEquiv' ℝ j U W).toContinuousLinearEquiv.toContinuousLinearMap
  have he := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=U [×(j+1)]→L[ℝ] W)
    (F:=U [×j]→L[ℝ] U →L[ℝ] W) (n:=(n:ℕ∞ω)) A
  have h := he.comp_contDiffOn (hF.2 (j+1))
  simpa [A,iteratedFDeriv_succ_eq_comp_right,Function.comp_def] using h

lemma SpatialJetRegular.clm {F : ℝ × U → V} (hF : SpatialJetRegular n J F) (L : V →L[ℝ] W) :
    SpatialJetRegular n J (fun p => L (F p)) := by
  refine ⟨fun t ht => L.contDiff.comp (hF.1 t ht),fun j => ?_⟩
  let A := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => U) V W) L
  have h := A.contDiff.comp_contDiffOn (hF.2 j)
  apply h.congr
  intro p hp
  exact L.iteratedFDeriv_comp_left (hF.1 p.1 hp).contDiffAt (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))

lemma SpatialJetRegular.add {F G : ℝ × U → W} (hF : SpatialJetRegular n J F)
    (hG : SpatialJetRegular n J G) : SpatialJetRegular n J (fun p => F p+G p) := by
  refine ⟨fun t ht => (hF.1 t ht).add (hG.1 t ht),fun j => ?_⟩
  apply ((hF.2 j).add (hG.2 j)).congr
  intro p hp
  exact congrFun (iteratedFDeriv_add
    ((hF.1 p.1 hp).of_le (show (j:ℕ∞ω)≤∞ by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))) ((hG.1 p.1 hp).of_le (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤)))) p.2

lemma SpatialJetRegular.congr {F G : ℝ × U → W} (hF : SpatialJetRegular n J F)
    (he : ∀ p : ℝ × U, p.1∈J → G p=F p) : SpatialJetRegular n J G := by
  have hs (t : ℝ) (ht : t∈J) : (fun x => G (t,x))=(fun x => F (t,x)) := funext fun x => he (t,x) ht
  refine ⟨fun t ht => by rw [hs t ht]; exact hF.1 t ht,fun j => ?_⟩
  apply (hF.2 j).congr
  intro p hp
  rw [hs p.1 hp]

lemma spatialJetRegular_bilinear_jet (j : ℕ) :
    ∀ {V W Z : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (B : V →L[ℝ] W →L[ℝ] Z) {F : ℝ × U → V} {G : ℝ × U → W},
      SpatialJetRegular n J F → SpatialJetRegular n J G →
      ContDiffOn ℝ n (fun p : ℝ × U => iteratedFDeriv ℝ j (fun x => B (F (p.1,x)) (G (p.1,x))) p.2)
        {p | p.1∈J} := by
  induction j with
  | zero =>
    intro V W Z _ _ _ _ _ _ B F G hF hG
    have h := ((B.contDiff.comp_contDiffOn hF.regular).clm_apply hG.regular)
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,Prod.mk.eta] using
      (continuousMultilinearCurryFin0 ℝ U Z).symm.contDiff.comp_contDiffOn h
  | succ j ih =>
    intro V W Z _ _ _ _ _ _ B F G hF hG
    let DF := fun p : ℝ × U => fderiv ℝ (fun x => F (p.1,x)) p.2
    let DG := fun p : ℝ × U => fderiv ℝ (fun x => G (p.1,x)) p.2
    have h1 := ih (B.precompR U) hF hG.deriv
    have h2 := ih (B.precompL U) hF.deriv hG
    have h := (continuousMultilinearCurryRightEquiv' ℝ j U Z).symm.contDiff.comp_contDiffOn (h1.add h2)
    apply h.congr
    intro p hp
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    congr 1
    have he : fderiv ℝ (fun x => B (F (p.1,x)) (G (p.1,x))) =
        fun x => B.precompR U (F (p.1,x)) (DG (p.1,x)) + B.precompL U (DF (p.1,x)) (G (p.1,x)) := by
      funext x
      exact B.fderiv_of_bilinear ((hF.1 p.1 hp).differentiable (by simp) x)
        ((hG.1 p.1 hp).differentiable (by simp) x)
    rw [he]
    have hR : ContDiff ℝ ∞ (fun x => B.precompR U (F (p.1,x)) (DG (p.1,x))) :=
      by
        have hB : ContDiff ℝ ∞ (B.precompR U) := ContinuousLinearMap.contDiff _
        exact (hB.comp (hF.1 p.1 hp)).clm_apply (hG.deriv.1 p.1 hp)
    have hL : ContDiff ℝ ∞ (fun x => B.precompL U (DF (p.1,x)) (G (p.1,x))) :=
      by
        have hB : ContDiff ℝ ∞ (B.precompL U) := ContinuousLinearMap.contDiff _
        exact (hB.comp (hF.deriv.1 p.1 hp)).clm_apply (hG.1 p.1 hp)
    have hj : (j:ℕ∞ω)≤∞ := by exact_mod_cast (le_top : (j:ℕ∞)≤⊤)
    exact congrFun (iteratedFDeriv_add (hR.of_le hj) (hL.of_le hj)) p.2

lemma SpatialJetRegular.bilinear {F : ℝ × U → V} {G : ℝ × U → W}
    (hF : SpatialJetRegular n J F) (hG : SpatialJetRegular n J G) (B : V →L[ℝ] W →L[ℝ] Z) :
    SpatialJetRegular n J (fun p => B (F p) (G p)) := by
  exact ⟨fun t ht => (B.contDiff.comp (hF.1 t ht)).clm_apply (hG.1 t ht),
    fun j => spatialJetRegular_bilinear_jet j B hF hG⟩

end

section
universe u
variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ∞} {J : Set ℝ}

lemma spatialJetRegular_iterated (j : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × U → W},
      SpatialJetRegular n J F → SpatialJetRegular n J
        (fun p : ℝ × U => iteratedFDeriv ℝ j (fun x => F (p.1,x)) p.2) := by
  induction j with
  | zero =>
    intro W _ _ F hF
    let A : W →L[ℝ] (U [×0]→L[ℝ] W) :=
      (continuousMultilinearCurryFin0 ℝ U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    simpa [A,iteratedFDeriv_zero_eq_comp,Function.comp_def,Prod.mk.eta] using hF.clm A
  | succ j ih =>
    intro W _ _ F hF
    let A : (U [×j]→L[ℝ] U →L[ℝ] W) →L[ℝ] (U [×(j+1)]→L[ℝ] W) :=
      (continuousMultilinearCurryRightEquiv' ℝ j U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    simpa [A,iteratedFDeriv_succ_eq_comp_right,Function.comp_def,Prod.mk.eta] using (ih hF.deriv).clm A

lemma SpatialJetRegular.mono_order {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × U → W} {m : ℕ∞} (hF : SpatialJetRegular n J F) (h : m≤n) : SpatialJetRegular m J F :=
  ⟨hF.1,fun j => (hF.2 j).of_le (by exact_mod_cast h)⟩

end

universe u
variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}

lemma SpatialJetRegular.precomp {F : ℝ × V → W} (hF : SpatialJetRegular n J F) (L : U →L[ℝ] V) :
    SpatialJetRegular n J (fun p : ℝ × U => F (p.1,L p.2)) := by
  refine ⟨fun t ht => (hF.1 t ht).comp L.contDiff,fun j => ?_⟩
  let A : (V [×j]→L[ℝ] W) →L[ℝ] (U [×j]→L[ℝ] W) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => L)
  have h := A.contDiff.comp_contDiffOn ((hF.2 j).comp
    (contDiffOn_fst.prodMk (L.contDiff.comp_contDiffOn contDiffOn_snd)) (fun p hp => hp))
  apply h.congr
  intro p hp
  exact L.iteratedFDeriv_comp_right (hF.1 p.1 hp) p.2
    (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))

lemma spatialJetRegular_fixed {F : U → W} (hF : ContDiff ℝ ∞ F) :
    SpatialJetRegular n J (fun p : ℝ × U => F p.2) := by
  refine ⟨fun _ _ => hF,fun j => ?_⟩
  exact ((hF.iteratedFDeriv_right (m:=∞) (i:=j) (by exact_mod_cast (le_top : (⊤:ℕ∞)+(j:ℕ∞)≤⊤))).of_le
    (by exact_mod_cast (le_top : n≤⊤))).comp_contDiffOn contDiffOn_snd

lemma SpatialJetRegular.neg {F : ℝ × U → W} (hF : SpatialJetRegular n J F) :
    SpatialJetRegular n J (fun p => -F p) := by
  simpa using hF.clm (-(ContinuousLinearMap.id ℝ W))

lemma SpatialJetRegular.sub {F G : ℝ × U → W} (hF : SpatialJetRegular n J F)
    (hG : SpatialJetRegular n J G) : SpatialJetRegular n J (fun p => F p-G p) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

lemma SpatialJetRegular.prodMk {F : ℝ × U → V} {G : ℝ × U → W}
    (hF : SpatialJetRegular n J F) (hG : SpatialJetRegular n J G) :
    SpatialJetRegular n J (fun p => (F p,G p)) := by
  convert (hF.clm (ContinuousLinearMap.inl ℝ V W)).add
    (hG.clm (ContinuousLinearMap.inr ℝ V W)) using 1
  simp

lemma SpatialJetRegular.clm_comp_const {F : ℝ × U → (V →L[ℝ] W)}
    (hF : SpatialJetRegular n J F) (L : Z →L[ℝ] V) :
    SpatialJetRegular n J (fun p => (F p).comp L) := by
  exact hF.clm ((ContinuousLinearMap.compL ℝ Z V W).flip L)

lemma SpatialJetRegular.clm_apply {F : ℝ × U → (V →L[ℝ] W)} {G : ℝ × U → V}
    (hF : SpatialJetRegular n J F) (hG : SpatialJetRegular n J G) :
    SpatialJetRegular n J (fun p => F p (G p)) :=
  hF.bilinear hG (ContinuousLinearMap.id ℝ (V →L[ℝ] W))

end


open Filter MeasureTheory Metric Set
open scoped Topology

lemma hasFDerivWithinAt_integral_dominated
    {A H E : Type*} [MeasurableSpace A] {μ : Measure A}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : H → A → E} {F' : A → H →L[ℝ] E} {s : Set H} {x₀ : H} {b : A → ℝ}
    (hF : ∀ᶠ x in 𝓝[s] x₀, Integrable (F x) μ) (hF₀ : Integrable (F x₀) μ)
    (hF' : Integrable F' μ) (hb : Integrable b μ) (hbn : ∀ a, 0 ≤ b a)
    (hlip : ∀ᶠ x in 𝓝[s] x₀, ∀ᵐ a ∂μ, ‖F x a-F x₀ a‖ ≤ b a*‖x-x₀‖)
    (hd : ∀ᵐ a ∂μ, HasFDerivWithinAt (F · a) (F' a) s x₀) :
    HasFDerivWithinAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' a ∂μ) s x₀ := by
  have hn (x : H) : 0 ≤ ‖x-x₀‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have he : ∀ᶠ x in 𝓝[s] x₀,
      ‖x-x₀‖⁻¹ * ‖((∫ a, F x a ∂μ)-(∫ a, F x₀ a ∂μ))-(∫ a, F' a ∂μ) (x-x₀)‖ =
      ‖∫ a, ‖x-x₀‖⁻¹ • (F x a-F x₀ a-F' a (x-x₀)) ∂μ‖ := by
    filter_upwards [hF] with x hx
    rw [← norm_smul_of_nonneg (hn _), integral_smul, integral_sub,
      integral_sub, ← ContinuousLinearMap.integral_apply hF']
    exacts [hx, hF₀, hx.sub hF₀, hF'.apply_continuousLinearMap _]
  rw [hasFDerivWithinAt_iff_tendsto, tendsto_congr' he,
    ← tendsto_zero_iff_norm_tendsto_zero,
    ← show (∫ a : A, ‖x₀-x₀‖⁻¹ • (F x₀ a-F x₀ a-F' a (x₀-x₀)) ∂μ)=0 by simp]
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun a => b a+‖F' a‖)
  · filter_upwards [hF] with x hx
    exact ((hx.aestronglyMeasurable.sub hF₀.aestronglyMeasurable).sub
      (hF'.aestronglyMeasurable.apply_continuousLinearMap _)).const_smul _
  · filter_upwards [hlip] with x hx
    filter_upwards [hx] with a ha
    calc
      ‖‖x-x₀‖⁻¹ • (F x a-F x₀ a-F' a (x-x₀))‖
        ≤ ‖x-x₀‖⁻¹ * (‖F x a-F x₀ a‖+‖F' a (x-x₀)‖) := by
          rw [norm_smul_of_nonneg (hn _)]; gcongr; exact norm_sub_le _ _
      _ ≤ ‖x-x₀‖⁻¹ * (b a*‖x-x₀‖+‖F' a‖*‖x-x₀‖) := by
          gcongr; exact (F' a).le_opNorm _
      _ ≤ b a+‖F' a‖ := by
          rw [← add_mul, ← div_eq_inv_mul]
          have hab := hbn a
          apply div_le_of_le_mul₀ <;> first | rfl | positivity
  · exact hb.add hF'.norm
  · filter_upwards [hd] with a ha
    suffices Tendsto (fun x => ‖x-x₀‖⁻¹ • (F x a-F x₀ a-F' a (x-x₀)))
        (𝓝[s] x₀) (𝓝 0) by simpa
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun x => ‖x-x₀‖⁻¹ * ‖F x a-F x₀ a-F' a (x-x₀)‖) =
        (fun x => ‖‖x-x₀‖⁻¹ • (F x a-F x₀ a-F' a (x-x₀))‖) := by
      funext x; rw [norm_smul_of_nonneg (hn x)]
    rwa [hasFDerivWithinAt_iff_tendsto,heq] at ha


section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

section
universe u
section Differentiation
variable {H A W : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {S : Set H} {F : H → A → W} {D : H → A → H →L[ℝ] W}

lemma hasFDerivWithinAt_integral_compactFamily (hSc : IsClosed S) (hSv : Convex ℝ S)
    (hF : ContinuousOn F.uncurry (S ×ˢ univ)) (hD : ContinuousOn D.uncurry (S ×ˢ univ))
    (hd : ∀ x∈S, ∀ a, HasFDerivWithinAt (fun y => F y a) (D x a) S x)
    {x : H} (hx : x∈S) :
    HasFDerivWithinAt (fun y => ∫ a, F y a ∂μ) (∫ a, D x a ∂μ) S x := by
  have hc {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {G : H → A → Z} (hG : ContinuousOn G.uncurry (S ×ˢ univ)) {y : H} (hy : y∈S) :
      Continuous (G y) := by
    apply continuousOn_univ.mp
    exact hG.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun a _ => ⟨hy,mem_univ a⟩)
  have hi (y : H) (hy : y∈S) : Integrable (F y) μ :=
    (hc hF hy).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiD : Integrable (D x) μ :=
    (hc hD hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let K := S ∩ closedBall x 1
  have hK : IsCompact K := (isCompact_closedBall x 1).inter_left hSc
  obtain ⟨C,hC⟩ := ((hK.prod isCompact_univ).image_of_continuousOn
    (hD.mono (fun p hp => ⟨hp.1.1,hp.2⟩))).isBounded.exists_norm_le
  let B := max C 0
  have hB : 0≤B := le_max_right _ _
  have hb (y : H) (hy : y∈K) (a : A) : ‖D y a‖≤B :=
    (hC _ ⟨(y,a),⟨hy,mem_univ a⟩,rfl⟩).trans (le_max_left _ _)
  have hxl : x∈K := ⟨hx,mem_closedBall_self (by norm_num)⟩
  have hnear : ∀ᶠ y in 𝓝[S] x, y∈K :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (by norm_num)))
  apply hasFDerivWithinAt_integral_dominated
    (hF:=Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[S] x, y∈S) (fun y hy => hi y hy)) (hF₀:=hi x hx)
    (hF':=hiD) (b:=fun _ => B) (hb:=integrable_const _) (hbn:=fun _ => hB)
  · filter_upwards [hnear] with y hy
    exact ae_of_all _ fun a => Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z hz.1 a).mono inter_subset_left) (fun z hz => hb z hz a)
      (hSv.inter (convex_closedBall x 1)) hxl hy
  · exact ae_of_all _ (hd x hx)
end Differentiation

variable {H V A : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {v : A → V} (hv : Continuous v)
  {S : Set H} (hSc : IsClosed S) (hSv : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)

include hv hSc hSv hSu in

lemma contDiffOn_integral_compact_parameter_nat (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F : H × V → W}, ContDiffOn ℝ n F (S ×ˢ univ) →
      ContDiffOn ℝ n (fun x => ∫ a, F (x,v a) ∂μ) S := by
  induction n with
  | zero =>
    intro W _ _ _ F hF
    apply contDiffOn_zero.mpr
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ
    · exact hF.continuousOn.comp
        ((continuous_fst.prodMk (hv.comp continuous_snd)).continuousOn) (fun p hp => ⟨hp.1,mem_univ _⟩)
    · intro x a _ ha; exact (ha (mem_univ a)).elim
  | succ n ih =>
    intro W _ _ _ F hF
    have hu := hSu.prod (uniqueDiffOn_univ (𝕜:=ℝ) (E:=V))
    have hn : (↑(n+1) : ℕ∞ω)=(n:ℕ∞ω)+1 := by simp
    rw [hn] at hF ⊢
    let D := fderivWithin ℝ F (S ×ˢ univ)
    have hD : ContDiffOn ℝ n D (S ×ˢ univ) := hF.fderivWithin hu le_rfl
    let L : H →L[ℝ] H × V := ContinuousLinearMap.inl ℝ H V
    have hd (x : H) (hx : x∈S) : HasFDerivWithinAt
        (fun y => ∫ a, F (y,v a) ∂μ) (∫ a, (D (x,v a)).comp L ∂μ) S x := by
      refine hasFDerivWithinAt_integral_compactFamily (μ:=μ)
        (F:=fun y a => F (y,v a)) (D:=fun y a => (D (y,v a)).comp L) hSc hSv ?_ ?_ ?_ hx
      · exact hF.continuousOn.comp
          ((continuous_fst.prodMk (hv.comp continuous_snd)).continuousOn) (fun p hp => ⟨hp.1,mem_univ _⟩)
      · exact (hD.continuousOn.comp
          ((continuous_fst.prodMk (hv.comp continuous_snd)).continuousOn)
          (fun p hp => ⟨hp.1,mem_univ _⟩)).clm_comp continuousOn_const
      · intro y hy a
        have hi : HasFDerivWithinAt (fun z : H => (z,v a)) L S y := by
          convert ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (v a) y)).hasFDerivWithinAt (s:=S) using 1 <;> rfl
        have ho : HasFDerivWithinAt F (D (y,v a)) (S ×ˢ univ) (y,v a) :=
          (hF.differentiableOn (by simp) (y,v a) ⟨hy,mem_univ _⟩).hasFDerivWithinAt
        exact ho.comp y hi (show MapsTo (fun z : H => (z,v a)) S (S ×ˢ (univ : Set V)) from fun z hz => ⟨hz,mem_univ _⟩)
    rw [contDiffOn_succ_iff_fderivWithin hSu]
    refine ⟨fun x hx => (hd x hx).differentiableWithinAt,by simp,?_⟩
    have he (x : H) (hx : x∈S) : fderivWithin ℝ (fun y => ∫ a, F (y,v a) ∂μ) S x =
        ∫ a, (D (x,v a)).comp L ∂μ := (hd x hx).fderivWithin (hSu x hx)
    exact (ih (hD.clm_comp contDiffOn_const)).congr he

end

universe u
variable {U V A : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {v : A → V} (hv : Continuous v)
  {T : ℝ} (hT : 0<T) (n : ℕ)

omit [SecondCountableTopology A] in
include hv hT in
lemma contDiffOn_integral_spatialJet
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℝ × (U × V) → W} (hF : SpatialJetRegular n (Icc 0 T) F) :
    ContDiffOn ℝ n (fun p : ℝ × U => ∫ a, F (p.1,p.2,v a) ∂μ) {p | p.1∈Icc 0 T} := by
  have hs : {p : ℝ × U | p.1∈Icc 0 T}=Icc 0 T ×ˢ (univ : Set U) := by ext p; simp
  apply contDiffOn_integral_compact_parameter_nat (μ:=μ)
    (F:=fun p : (ℝ × U) × V => F (p.1.1,p.1.2,p.2)) hv
    (isClosed_Icc.preimage continuous_fst)
    (by simpa only [Set.preimage,hs] using (convex_Icc (𝕜:=ℝ) 0 T).prod (convex_univ (𝕜:=ℝ) (E:=U)))
    (by simpa only [Set.preimage,hs] using (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ (𝕜:=ℝ) (E:=U))) n
  exact hF.regular.comp
    (contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.prodMk contDiffOn_snd)) (fun p hp => hp.1)

omit [ProperSpace U] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] in
include hv in
lemma spatialJet_compactFamily
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℝ × (U × V) → W} (hF : SpatialJetRegular n (Icc 0 T) F)
    {t : ℝ} (ht : t∈Icc 0 T) :
    SmoothCompactFamily (fun a x => F (t,x,v a)) := by
  apply SmoothCompactFamily.ofJoint (G:=fun p : V × U => F (t,p.2,p.1))
  · exact (hF.1 t ht).comp (contDiff_snd.prodMk contDiff_fst)
  · exact hv

include hv in
lemma fderiv_integral_spatialJet
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℝ × (U × V) → W} (hF : SpatialJetRegular n (Icc 0 T) F)
    {t : ℝ} (ht : t∈Icc 0 T) (x : U) :
    fderiv ℝ (fun y => ∫ a, F (t,y,v a) ∂μ) x =
      ∫ a, (fderiv ℝ (fun z => F (t,z)) (x,v a)).comp (ContinuousLinearMap.inl ℝ U V) ∂μ := by
  rw [(hasFDerivAt_integral_smoothFamily μ (spatialJet_compactFamily hv n hF ht) x).fderiv]
  apply integral_congr_ae
  apply ae_of_all
  intro a
  have hi : HasFDerivAt (fun y : U => (y,v a)) (ContinuousLinearMap.inl ℝ U V) x := by
    convert ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (v a) x)) using 1 <;> rfl
  exact (((hF.1 t ht).differentiable (by simp) (x,v a)).hasFDerivAt.comp x hi).fderiv

include hv hT in
lemma spatialJetRegular_integral_jet (j : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F : ℝ × (U × V) → W}, SpatialJetRegular n (Icc 0 T) F →
      ContDiffOn ℝ n (fun p : ℝ × U =>
        iteratedFDeriv ℝ j (fun x => ∫ a, F (p.1,x,v a) ∂μ) p.2) {p | p.1∈Icc 0 T} := by
  induction j with
  | zero =>
    intro W _ _ _ F hF
    let C : W →L[ℝ] (U [×0]→L[ℝ] W) :=
      (continuousMultilinearCurryFin0 ℝ U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    simpa [C,iteratedFDeriv_zero_eq_comp,Function.comp_def] using
      C.contDiff.comp_contDiffOn (contDiffOn_integral_spatialJet hv hT n hF)
  | succ j ih =>
    intro W _ _ _ F hF
    let G := fun p : ℝ × (U × V) =>
      (fderiv ℝ (fun z => F (p.1,z)) p.2).comp (ContinuousLinearMap.inl ℝ U V)
    have hG : SpatialJetRegular n (Icc 0 T) G := hF.deriv.clm_comp_const _
    let C : (U [×j]→L[ℝ] U →L[ℝ] W) →L[ℝ] (U [×(j+1)]→L[ℝ] W) :=
      (continuousMultilinearCurryRightEquiv' ℝ j U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hh := C.contDiff.comp_contDiffOn (ih hG)
    apply hh.congr
    intro p hp
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    change _=C _
    have he : fderiv ℝ (fun x => ∫ a, F (p.1,x,v a) ∂μ) =
        (fun x => ∫ a, G (p.1,x,v a) ∂μ) := by
      funext x; exact fderiv_integral_spatialJet hv n hF hp x
    rw [he]
    rfl

include hv hT in
lemma SpatialJetRegular.integral_compact
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℝ × (U × V) → W} (hF : SpatialJetRegular n (Icc 0 T) F) :
    SpatialJetRegular n (Icc 0 T) (fun p : ℝ × U => ∫ a, F (p.1,p.2,v a) ∂μ) := by
  refine ⟨fun t ht => contDiff_integral_smoothFamily μ (spatialJet_compactFamily hv n hF ht),?_⟩
  exact fun j => spatialJetRegular_integral_jet hv hT n j hF

end

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

universe u
variable {U W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {J : Set ℝ} {F G : ℝ × U → W}

omit [ProperSpace U] [CompleteSpace W] in
lemma SpatialJetRegular.compactTimeFamily (hF : SpatialJetRegular 0 J F)
    {a b : ℝ} (hsub : Icc a b ⊆ J) :
    SmoothCompactFamily (fun t : Icc a b => fun x => F (t,x)) := by
  letI : MeasureSpace (Icc a b) := Measure.Subtype.measureSpace
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨fun t => hF.1 t (hsub t.property),fun j => ?_⟩
  exact (hF.2 j).continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
    (fun p => hsub p.2.property)

omit [CompleteSpace W] in
lemma SpatialJetRegular.hasFDerivAt_timeIntegral (hF : SpatialJetRegular 0 J F)
    {a b : ℝ} (hab : a≤b) (hsub : Icc a b ⊆ J) (x : U) :
    HasFDerivAt (fun y => ∫ r in a..b, F (r,y))
      (∫ r in a..b, fderiv ℝ (fun y => F (r,y)) x) x := by
  letI : MeasureSpace (Icc a b) := Measure.Subtype.measureSpace
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : IsFiniteMeasure (volume : Measure (Icc a b)) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  have hh := hasFDerivAt_integral_smoothFamily (volume : Measure (Icc a b))
    (hF.compactTimeFamily hsub) x
  have he (y : U) : (∫ r : Icc a b, F ((r:ℝ),y)) = ∫ r in a..b, F (r,y) := by
    rw [integral_subtype measurableSet_Icc (fun r => F (r,y)),integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]
  have he' : (∫ r : Icc a b, fderiv ℝ (fun y => F ((r:ℝ),y)) x) =
      ∫ r in a..b, fderiv ℝ (fun y => F (r,y)) x := by
    rw [integral_subtype measurableSet_Icc (fun r => fderiv ℝ (fun y => F (r,y)) x),
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]
  simpa only [he,he'] using hh



lemma space_time_derivative_slab {T : ℝ} (hT : 0<T)
    (hF : SpatialJetRegular 0 (Icc 0 T) F) (hG : SpatialJetRegular 0 (Icc 0 T) G)
    (htime : ∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt (fun r => F (r,x)) (G (t,x)) (Icc 0 T) t)
    {t : ℝ} (ht : t∈Icc 0 T) (x : U) :
    HasDerivWithinAt (fun r => fderiv ℝ (fun y => F (r,y)) x)
      (fderiv ℝ (fun y => G (t,y)) x) (Icc 0 T) t := by
  let DF := fun r => fderiv ℝ (fun y => F (r,y)) x
  let DG := fun r => fderiv ℝ (fun y => G (r,y)) x
  have hcG (y : U) : ContinuousOn (fun r => G (r,y)) (Icc 0 T) :=
    hG.regular.continuousOn.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun _ hr => hr)
  have hcF (y : U) : ContinuousOn (fun r => F (r,y)) (Icc 0 T) :=
    hF.regular.continuousOn.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun _ hr => hr)
  have hcDG : ContinuousOn DG (Icc 0 T) :=
    hG.deriv.regular.continuousOn.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun _ hr => hr)
  have he (r : ℝ) (hr : r∈Icc 0 T) : DF r = DF 0+∫ u in 0..r, DG u := by
    have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
    have hgi (y : U) : IntervalIntegrable (fun u => G (u,y)) volume 0 r :=
      ContinuousOn.intervalIntegrable_of_Icc hr.1 ((hcG y).mono hsub)
    have heq : (fun y => ∫ u in 0..r, G (u,y)) = (fun y => F (r,y)-F (0,y)) := by
      funext y
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 ((hcF y).mono hsub) _ (hgi y)
      intro u hu
      exact (htime u ⟨hu.1.le,hu.2.le.trans hr.2⟩ y).hasDerivAt
        (Icc_mem_nhds hu.1 (hu.2.trans_le hr.2))
    have hd := hG.hasFDerivAt_timeIntegral hr.1 hsub x
    rw [heq] at hd
    have hdf := (((hF.1 r hr).differentiable (by simp) x).hasFDerivAt.sub
      (((hF.1 0 ⟨le_rfl,hT.le⟩).differentiable (by simp) x).hasFDerivAt))
    have hh := hd.unique hdf
    change (∫ u in 0..r, DG u)=DF r-DF 0 at hh
    rw [hh]
    abel
  have hgi : IntervalIntegrable DG volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1 (hcDG.mono (Icc_subset_Icc_right ht.2))
  let : Fact (t∈Icc (0:ℝ) T) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s:=Icc 0 T) (t:=Icc 0 T) hgi
    (hcDG.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hcDG t ht)
  exact (hd.const_add (DF 0)).congr he (he t ht)

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open Asymptotics Filter MeasureTheory Metric Set
open scoped ContDiff Convex Topology

namespace RVM

lemma time_space_isLittleO_sub_sub_fderiv
    {α 𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {u : E} {v w : α → E} {l : Filter α} (hv : Tendsto v l (𝓝 u)) (hw : Tendsto w l (𝓝 u))
    (s : Set E := Set.univ) (seg : ∀ᶠ χ in l, [w χ -[ℝ] v χ] ⊆ s := by simp)
    {f : α → E → F} {f' : α → E → E →L[𝕜] F}
    (df' : ∀ᶠ p in l ×ˢ 𝓝[s] u, HasFDerivWithinAt (f p.1) (f' p.1 p.2) s p.2)
    {φ : E →L[𝕜] F} (cf' : Tendsto ↿f' (l ×ˢ 𝓝[s] u) (𝓝 φ)) :
    (fun χ => f χ (v χ) - f χ (w χ) - φ (v χ - w χ)) =o[l] (fun χ => v χ - w χ) := by
  rw [isLittleO_iff]
  intro ε hε
  replace df' : ∀ᶠ χ in l, ∀ z ∈ [w χ -[ℝ] v χ], HasFDerivWithinAt (f χ) (f' χ z) s z :=
    df'.segment_of_prod_nhdsWithin hw hv seg
  replace cf' : ∀ᶠ χ in l, ∀ z ∈ [w χ -[ℝ] v χ], ‖f' χ z - φ‖ < ε := by
    simp_rw [Metric.tendsto_nhds, dist_eq_norm_sub] at cf'
    exact (cf' ε hε).segment_of_prod_nhdsWithin hw hv seg
  filter_upwards [seg, df', cf'] with χ seg df' cf'
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (df' z hz).mono seg) (fun z hz => (cf' z hz).le)
    (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..)

lemma hasFDerivWithinAt_of_time_space {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : Set ℝ} {F : ℝ × U → W} {D : ℝ × U → (U →L[ℝ] W)} {t : ℝ} {x : U} {g : W}
    (ht : t∈J) (hD : ∀ r∈J, ∀ y, HasFDerivAt (fun z => F (r,z)) (D (r,y)) y)
    (hcD : ContinuousOn D {p | p.1∈J})
    (hT : HasDerivWithinAt (fun r => F (r,x)) g J t) :
    HasFDerivWithinAt F (assembleDerivative g (D (t,x))) {p | p.1∈J} (t,x) := by
  let S : Set (ℝ × U) := {p | p.1∈J}
  let l := 𝓝[S] (t,x)
  have hq : Tendsto (fun p : ℝ × U => p) l (𝓝 (t,x)) := nhdsWithin_le_nhds
  have hqt : Tendsto (fun p : ℝ × U => p.1) l (𝓝 t) := continuous_fst.continuousAt.tendsto.comp hq
  have hqx : Tendsto (fun p : ℝ × U => p.2) l (𝓝 x) := continuous_snd.continuousAt.tendsto.comp hq
  have hqtJ : Tendsto (fun p : ℝ × U => p.1) l (𝓝[J] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqt,by exact eventually_mem_nhdsWithin⟩
  have hp : Tendsto (fun q : (ℝ × U) × U => (q.1.1,q.2)) (l ×ˢ 𝓝 x) (𝓝[S] (t,x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(hqt.comp tendsto_fst).prodMk_nhds tendsto_snd,?_⟩
    exact (eventually_mem_nhdsWithin : ∀ᶠ p in l, p∈S).prod_mk (Eventually.of_forall fun _ => True.intro) |>.mono (fun q h => h.1)
  have heS : (fun q : ℝ × U => F (q.1,q.2)-F (q.1,x)-(D (t,x)) (q.2-x)) =o[l] (fun q => q.2-x) := by
    apply time_space_isLittleO_sub_sub_fderiv (f:=fun q : ℝ × U => fun y => F (q.1,y))
      (f':=fun q : ℝ × U => fun y => D (q.1,y)) hqx tendsto_const_nhds
    · exact ((eventually_mem_nhdsWithin : ∀ᶠ p in l, p∈S).prod_mk (Eventually.of_forall fun _ => True.intro)).mono
        (fun q h => (hD q.1.1 h.1 q.2).hasFDerivWithinAt)
    · exact (hcD (t,x) ht).tendsto.comp (by simpa only [nhdsWithin_univ] using hp)
  have hbS : (fun q : ℝ × U => q.2-x) =O[l] (fun q => q-(t,x)) := by
    apply isBigO_of_le l
    intro q
    exact norm_snd_le (q-(t,x))
  have heT := hT.hasFDerivWithinAt.isLittleO.comp_tendsto hqtJ
  have hbT : (fun q : ℝ × U => q.1-t) =O[l] (fun q => q-(t,x)) := by
    apply isBigO_of_le l
    intro q
    exact norm_fst_le (q-(t,x))
  rw [hasFDerivWithinAt_iff_isLittleO]
  convert (heS.trans_isBigO hbS).add (heT.trans_isBigO hbT) using 1
  ext q
  change F q-F (t,x)-((q.1-t) • g+(D (t,x)) (q.2-x)) =
    (F (q.1,q.2)-F (q.1,x)-(D (t,x)) (q.2-x)) +
      (F (q.1,x)-F (t,x)-(q.1-t) • g)
  abel

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace RVM
universe u
variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]

lemma iterated_spatial_time_derivative (j : ℕ) {T : ℝ} (hT : 0<T) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F G : ℝ × U → W}, SpatialJetRegular 0 (Icc 0 T) F → SpatialJetRegular 0 (Icc 0 T) G →
      (∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt (fun r => F (r,x)) (G (t,x)) (Icc 0 T) t) →
      ∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt
        (fun r => iteratedFDeriv ℝ j (fun y => F (r,y)) x)
        (iteratedFDeriv ℝ j (fun y => G (t,y)) x) (Icc 0 T) t := by
  induction j with
  | zero =>
    intro W _ _ _ F G hF hG htime t ht x
    let A : W →L[ℝ] (U [×0]→L[ℝ] W) :=
      (continuousMultilinearCurryFin0 ℝ U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    simpa [A,iteratedFDeriv_zero_eq_comp,Function.comp_def] using
      A.hasFDerivAt.comp_hasDerivWithinAt t (htime t ht x)
  | succ j ih =>
    intro W _ _ _ F G hF hG htime t ht x
    have hdtime := fun (t : ℝ) (ht : t ∈ Icc 0 T) (x : U) => space_time_derivative_slab hT hF hG htime ht x
    have hd := ih hF.deriv hG.deriv hdtime t ht x
    let A : (U [×j]→L[ℝ] U →L[ℝ] W) →L[ℝ] (U [×(j+1)]→L[ℝ] W) :=
      (continuousMultilinearCurryRightEquiv' ℝ j U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    convert! A.hasFDerivAt.comp_hasDerivWithinAt t hd using 1 <;>
      simp only [A,iteratedFDeriv_succ_eq_comp_right,Function.comp_def,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,ContinuousLinearEquiv.coe_coe]

omit [ProperSpace U] in
lemma contDiffOn_assembleDerivative {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω} {S : Set X}
    {G : X → W} {D : X → (U →L[ℝ] W)} (hG : ContDiffOn ℝ n G S) (hD : ContDiffOn ℝ n D S) :
    ContDiffOn ℝ n (fun p => assembleDerivative (G p) (D p)) S := by
  let A : W →L[ℝ] ((ℝ × U) →L[ℝ] W) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × U) W (ContinuousLinearMap.fst ℝ ℝ U)
  exact (A.contDiff.comp_contDiffOn hG).add (hD.clm_comp contDiffOn_const)

lemma spatialJetRegular_succ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F G : ℝ × U → W} {T : ℝ} (hT : 0<T) (n : ℕ)
    (hF : SpatialJetRegular n (Icc 0 T) F) (hG : SpatialJetRegular n (Icc 0 T) G)
    (htime : ∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt (fun r => F (r,x)) (G (t,x)) (Icc 0 T) t) :
    SpatialJetRegular (n+1) (Icc 0 T) F := by
  have hu : UniqueDiffOn ℝ {p : ℝ × U | p.1∈Icc 0 T} := by
    have he : {p : ℝ × U | p.1∈Icc 0 T}=Icc 0 T ×ˢ (univ : Set U) := by ext p; simp
    rw [he]
    exact (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨hF.1,fun j => ?_⟩
  let Fj := fun p : ℝ × U => iteratedFDeriv ℝ j (fun y => F (p.1,y)) p.2
  let Gj := fun p : ℝ × U => iteratedFDeriv ℝ j (fun y => G (p.1,y)) p.2
  let Dj := fun p : ℝ × U => fderiv ℝ (fun y => Fj (p.1,y)) p.2
  have hFj : SpatialJetRegular n (Icc 0 T) Fj := spatialJetRegular_iterated j hF
  have hGj : ContDiffOn ℝ n Gj {p | p.1∈Icc 0 T} := hG.2 j
  have hDj : ContDiffOn ℝ n Dj {p | p.1∈Icc 0 T} := hFj.deriv.regular
  have htimej := iterated_spatial_time_derivative j hT
    (hF.mono_order (by simp)) (hG.mono_order (by simp)) htime
  have hd (p : ℝ × U) (hp : p.1∈Icc 0 T) : HasFDerivWithinAt Fj
      (assembleDerivative (Gj p) (Dj p)) {p | p.1∈Icc 0 T} p := by
    apply hasFDerivWithinAt_of_time_space hp _ hDj.continuousOn (htimej p.1 hp p.2)
    intro r hr y
    exact ((hFj.1 r hr).differentiable (by simp) y).hasFDerivAt
  have he (p : ℝ × U) (hp : p.1∈Icc 0 T) :
      fderivWithin ℝ Fj {p | p.1∈Icc 0 T} p=assembleDerivative (Gj p) (Dj p) :=
    (hd p hp).fderivWithin (hu p hp)
  have hn : ((n+1:ℕ∞):ℕ∞ω)=(n:ℕ∞ω)+1 := by simp
  rw [hn,contDiffOn_succ_iff_fderivWithin hu]
  refine ⟨fun p hp => (hd p hp).differentiableWithinAt,by simp,?_⟩
  exact (contDiffOn_assembleDerivative hGj hDj).congr he

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace RVM

def crossBilinearCLM : Vec →L[ℝ] Vec →L[ℝ] Vec :=
  ({ toFun := crossCLM
     map_add' := by
       intro a b; ext c i; fin_cases i <;> simp [crossCLM,cross] <;> ring
     map_smul' := by
       intro r a; ext b i; fin_cases i <;> simp [crossCLM,cross] <;> ring } :
    Vec →ₗ[ℝ] Vec →L[ℝ] Vec).toContinuousLinearMap

lemma spatialJetRegular_lorentz {n : ℕ∞} {J : Set ℝ} {E B : Field}
    (hE : SpatialJetRegular n J E) (hB : SpatialJetRegular n J B) :
    SpatialJetRegular n J (lorentzField E B) := by
  have hv : SpatialJetRegular n J (fun p : ℝ × Phase => velocity p.2.2) :=
    spatialJetRegular_fixed (contDiff_velocity.comp contDiff_snd)
  have he := hE.precomp (ContinuousLinearMap.fst ℝ Vec Vec)
  have hb := hB.precomp (ContinuousLinearMap.fst ℝ Vec Vec)
  exact hv.prodMk (he.add (hv.bilinear hb crossBilinearCLM))




lemma compact_particle_velocity_bound {T : ℝ} {s : Solution}
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ t∈Icc 0 T, tsupport (fun z => s.f (t,z)) ⊆ K) :
    ∃ P : ℝ, 0<P ∧ ∀ t∈Icc 0 T, ∀ x v, P<‖v‖ → s.f (t,x,v)=0 := by
  obtain ⟨K,hK,hKf⟩ := hc
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro t ht x v hv
  by_contra hf
  have hb := hC (x,v) (hKf t ht (subset_tsupport _ hf))
  have hn : ‖v‖≤‖(x,v)‖ := by
    change ‖v‖ ≤ max ‖x‖ ‖v‖
    exact le_max_right _ _
  exact (not_lt_of_ge (hn.trans (hb.trans (le_max_left _ _)))) hv

lemma spatialJetRegular_current {T : ℝ} (hT : 0<T) (n : ℕ) {s : Solution}
    (hf : SpatialJetRegular n (Icc 0 T) s.f)
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ t∈Icc 0 T, tsupport (fun z => s.f (t,z)) ⊆ K) :
    SpatialJetRegular n (Icc 0 T) (fun p : ℝ × Vec => current (fun z => s.f (p.1,z)) p.2) := by
  obtain ⟨P,hP,hzero⟩ := compact_particle_velocity_bound hc
  let K := closedBall (0:Vec) P
  letI : MeasureSpace K := Measure.Subtype.measureSpace
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : IsFiniteMeasure (volume : Measure K) := ⟨by
    rw [Measure.Subtype.volume_univ isClosed_closedBall.measurableSet.nullMeasurableSet]
    exact (isCompact_closedBall (0:Vec) P).measure_lt_top⟩
  have hv : SpatialJetRegular n (Icc 0 T) (fun p : ℝ × Phase => velocity p.2.2) :=
    spatialJetRegular_fixed (contDiff_velocity.comp contDiff_snd)
  have hG := hf.bilinear hv (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Vec →L[ℝ] Vec)
  have hi := hG.integral_compact (μ:=(volume : Measure K)) continuous_subtype_val hT n
  apply hi.congr
  intro p hp
  change current (fun z => s.f (p.1,z)) p.2=∫ a : K, s.f (p.1,p.2,(a:Vec)) • velocity a
  rw [integral_subtype (show MeasurableSet K from isClosed_closedBall.measurableSet)
    (f:=fun v : Vec => s.f (p.1,p.2,v) • velocity v)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  have hv' : P<‖v‖ := by simpa only [K,mem_closedBall,dist_zero_right,not_le] using hv
  simp only [hzero p.1 hp p.2 v hv',zero_smul]


end RVM
end

end OAI

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open MeasureTheory Set
open scoped ContDiff
variable {ι : Type} [Fintype ι]

def SlabEquations (σ : Species ι) (s : Solution ι) (H : ℝ) : Prop := ∀ t ∈ Icc 0 H,
  (∀ a x v,
    derivWithin (fun t' => s.f a (t', x, v)) (Icc 0 H) t +
    (∑ i : Fin 3, velocity v i * spatialPartial (fun y => s.f a (t, y, v)) x i) +
    (∑ i : Fin 3, (σ.kappa a • (s.E (t, x) + cross (velocity v) (s.B (t, x)))) i *
      spatialPartial (fun v' => s.f a (t, x, v')) v i) = 0) ∧
  (∀ x, derivWithin (fun t' => s.E (t', x)) (Icc 0 H) t -
    curl (fun y => s.B (t, y)) x = -current σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, derivWithin (fun t' => s.B (t', x)) (Icc 0 H) t +
    curl (fun y => s.E (t, y)) x = 0) ∧
  (∀ x, divergence (fun y => s.E (t, y)) x = rho σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, divergence (fun y => s.B (t, y)) x = 0)





end
end OAI.RVMS

end

section

namespace OAI

noncomputable section

section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace RVM

lemma differentiableWithinAt_slab_time {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × U → W} {T t : ℝ}
    (hF : ContDiffOn ℝ 1 F {p | p.1∈Icc 0 T}) (ht : t∈Icc 0 T) (x : U) :
    DifferentiableWithinAt ℝ (fun r => F (r,x)) (Icc 0 T) t := by
  exact (hF.differentiableOn (by norm_num) (t,x) ht).comp t
    ((differentiableAt_id.prodMk (differentiableAt_const x)).differentiableWithinAt)
    (fun r hr => hr)







end RVM
end

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace RVM











end RVM

end

end OAI

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
variable {ι : Type} [Fintype ι] {σ : Species ι} 

/-- Particle right-hand side for species `b`: force `κ_b (E + v × B)`. -/
def msParticleRHS (σ : Species ι) (s : Solution ι) (b : ι) (p : ℝ × Phase) : ℝ :=
  -(fderiv ℝ (fun z => s.f b (p.1,z)) p.2)
    (RVM.lorentzField (fun q => σ.kappa b • s.E q) (fun q => σ.kappa b • s.B q) p)
def msElectricRHS (σ : Species ι) (s : Solution ι) (p : ℝ × Vec) : Vec :=
  RVM.curlMap (fderiv ℝ (fun x => s.B (p.1,x)) p.2) - current σ (fun a z => s.f a (p.1,z)) p.2
def msMagneticRHS (s : Solution ι) (p : ℝ × Vec) : Vec :=
  -RVM.curlMap (fderiv ℝ (fun x => s.E (p.1,x)) p.2)

lemma spatialJetRegular_smul {n : ℕ∞} {J : Set ℝ} {F : ℝ × Vec → Vec} (c : ℝ)
    (hF : RVM.SpatialJetRegular n J F) : RVM.SpatialJetRegular n J (fun p => c • F p) := by
  simpa using hF.clm (c • ContinuousLinearMap.id ℝ Vec)

lemma spatialJetRegular_finsum {n : ℕ∞} {J : Set ℝ} {F : ι → ℝ × Vec → Vec}
    (hF : ∀ b, RVM.SpatialJetRegular n J (F b)) : RVM.SpatialJetRegular n J (fun p => ∑ b, F b p) := by
  classical
  have h : ∀ S : Finset ι, RVM.SpatialJetRegular n J (fun p => ∑ b ∈ S, F b p) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using (RVM.spatialJetRegular_fixed (n:=n) (J:=J) (contDiff_const (c:=(0:Vec))) : RVM.SpatialJetRegular n J (fun _ : ℝ × Vec => (0:Vec)))
    | insert a S ha ih =>
      simpa only [Finset.sum_insert ha] using (hF a).add ih
  exact h Finset.univ

lemma msParticleRHS_regular {n : ℕ∞} {J : Set ℝ} {s : Solution ι} (b : ι)
    (hf : RVM.SpatialJetRegular n J (s.f b)) (hE : RVM.SpatialJetRegular n J s.E)
    (hB : RVM.SpatialJetRegular n J s.B) :
    RVM.SpatialJetRegular n J (msParticleRHS σ s b) :=
  (hf.deriv.clm_apply (RVM.spatialJetRegular_lorentz (spatialJetRegular_smul _ hE) (spatialJetRegular_smul _ hB))).neg

lemma msMagneticRHS_regular {n : ℕ∞} {J : Set ℝ} {s : Solution ι}
    (hE : RVM.SpatialJetRegular n J s.E) : RVM.SpatialJetRegular n J (msMagneticRHS s) :=
  (hE.deriv.clm RVM.curlMap).neg

lemma msElectricRHS_regular {T : ℝ} (hT : 0<T) (n : ℕ) {s : Solution ι}
    (hf : ∀ b, RVM.SpatialJetRegular n (Icc 0 T) (s.f b)) (hB : RVM.SpatialJetRegular n (Icc 0 T) s.B)
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ b, ∀ t∈Icc 0 T, tsupport (fun z => s.f b (t,z)) ⊆ K) :
    RVM.SpatialJetRegular n (Icc 0 T) (msElectricRHS σ s) := by
  obtain ⟨K,hK,hk⟩ := hc
  have hj (b : ι) := RVM.spatialJetRegular_current (s:=⟨s.f b,s.E,s.B⟩) hT n (hf b) ⟨K,hK,hk b⟩
  have hs := spatialJetRegular_finsum (fun b => spatialJetRegular_smul (σ.weight b) (hj b))
  exact (hB.deriv.clm RVM.curlMap).sub hs

theorem smooth_of_bounded_c1 {s : Solution ι} {T : ℝ} (hT : 0<T)
    (hfc : ∀ b, ContDiffOn ℝ 1 (s.f b) (particleSlab T)) (hEc : ContDiffOn ℝ 1 s.E (fieldSlab T))
    (hBc : ContDiffOn ℝ 1 s.B (fieldSlab T)) (heq : SlabEquations σ s T)
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ b, ∀ t∈Icc 0 T, tsupport (fun z => s.f b (t,z)) ⊆ K)
    (hf : ∀ b, RVM.SpatiallySmoothSlab T (s.f b)) (hE : RVM.SpatiallySmoothSlab T s.E)
    (hB : RVM.SpatiallySmoothSlab T s.B) :
    (∀ b, ContDiffOn ℝ ∞ (s.f b) (particleSlab T)) ∧ ContDiffOn ℝ ∞ s.E (fieldSlab T) ∧
      ContDiffOn ℝ ∞ s.B (fieldSlab T) := by
  have hft (b : ι) (t : ℝ) (ht : t∈Icc 0 T) (z : Phase) :
      HasDerivWithinAt (fun r => s.f b (r,z)) (msParticleRHS σ s b (t,z)) (Icc 0 T) t := by
    have he := (heq t ht).1 b z.1 z.2
    have hdiff := ((hf b).1 t ht).differentiable (by simp) z
    simp only [spatialPartial] at he
    simp only [show basis = RVM.basis from rfl] at he
    rw [← RVM.clm_sum_basis,← RVM.clm_sum_basis,add_assoc,RVM.fderiv_phase_split hdiff] at he
    have hderiv := (RVM.differentiableWithinAt_slab_time (hfc b) ht z).hasDerivWithinAt
    have hv : derivWithin (fun r => s.f b (r,z)) (Icc 0 T) t=msParticleRHS σ s b (t,z) := by
      unfold msParticleRHS
      simp only [RVM.lorentzField,RVM.lorentzPhase,RVM.cross_smul_right,← smul_add]
      exact eq_neg_of_add_eq_zero_left he
    rwa [hv] at hderiv
  have hEt (t : ℝ) (ht : t∈Icc 0 T) (x : Vec) :
      HasDerivWithinAt (fun r => s.E (r,x)) (msElectricRHS σ s (t,x)) (Icc 0 T) t := by
    have he := (heq t ht).2.1 x
    change _ - RVM.curl (fun y => s.B (t,y)) x = _ at he
    rw [RVM.curl_eq_curlMap ((hB.1 t ht).differentiable (by simp))] at he
    have hderiv := (RVM.differentiableWithinAt_slab_time hEc ht x).hasDerivWithinAt
    have hv : derivWithin (fun r => s.E (r,x)) (Icc 0 T) t=msElectricRHS σ s (t,x) := by
      unfold msElectricRHS
      rw [sub_eq_iff_eq_add] at he
      rw [he]; abel
    rwa [hv] at hderiv
  have hBt (t : ℝ) (ht : t∈Icc 0 T) (x : Vec) :
      HasDerivWithinAt (fun r => s.B (r,x)) (msMagneticRHS s (t,x)) (Icc 0 T) t := by
    have he := (heq t ht).2.2.1 x
    change _ + RVM.curl (fun y => s.E (t,y)) x = _ at he
    rw [RVM.curl_eq_curlMap ((hE.1 t ht).differentiable (by simp))] at he
    have hderiv := (RVM.differentiableWithinAt_slab_time hBc ht x).hasDerivWithinAt
    have hv : derivWithin (fun r => s.B (r,x)) (Icc 0 T) t=msMagneticRHS s (t,x) :=
      eq_neg_of_add_eq_zero_left he
    rwa [hv] at hderiv
  have hh (n : ℕ) : (∀ b, RVM.SpatialJetRegular n (Icc 0 T) (s.f b)) ∧
      RVM.SpatialJetRegular n (Icc 0 T) s.E ∧ RVM.SpatialJetRegular n (Icc 0 T) s.B := by
    induction n with
    | zero => exact ⟨fun b => (hf b).spatialJetRegular,hE.spatialJetRegular,hB.spatialJetRegular⟩
    | succ n ih =>
      exact ⟨fun b => RVM.spatialJetRegular_succ hT n (ih.1 b) (msParticleRHS_regular b (ih.1 b) ih.2.1 ih.2.2) (hft b),
        RVM.spatialJetRegular_succ hT n ih.2.1 (msElectricRHS_regular hT n ih.1 ih.2.2 hc) hEt,
        RVM.spatialJetRegular_succ hT n ih.2.2 (msMagneticRHS_regular ih.2.1) hBt⟩
  refine ⟨fun b => ?_,?_,?_⟩ <;> rw [contDiffOn_infty]
  · exact fun n => ((hh n).1 b).regular
  · exact fun n => (hh n).2.1.regular
  · exact fun n => (hh n).2.2.regular


end
end OAI.RVMS

end

namespace SlabSource
open MeasureTheory OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def moment (a : ι) := P.mass a * P.c
def kappa (a : ι) := P.charge a / (P.mass a * P.c^2)
def weight (a : ι) := P.charge a / P.ε₀
theorem ratio (a : ι) : weight P a / kappa P a = P.mass a * P.c^2 / P.ε₀ := by
  unfold weight kappa
  field_simp [P.charge_ne a,P.mass_pos a |>.ne',P.c_pos.ne',P.ε₀_pos.ne']
theorem ratio_pos (a : ι) : 0 < weight P a / kappa P a := by
  rw [ratio]; exact div_pos (mul_pos (P.mass_pos a) (sq_pos_of_pos P.c_pos)) P.ε₀_pos
def species : OAI.RVMS.Species ι := ⟨kappa P,weight P,fun a => div_ne_zero (P.charge_ne a) (mul_ne_zero (P.mass_pos a).ne' (pow_ne_zero _ P.c_pos.ne')),fun a => div_ne_zero (P.charge_ne a) P.ε₀_pos.ne', ratio_pos P⟩

end
end SlabSource
open MeasureTheory OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro ι _ P v T hT s I h
  obtain ⟨hf,hF,hK,heq,hjf,hjF⟩ := h
  let r : OAI.RVMS.Solution ι := ⟨s.f,s.E,s.B⟩
  exact OAI.RVMS.smooth_of_bounded_c1 (σ:=SlabSource.species P) (s:=r) hT hf (hF s.E (by simp)) (hF s.B (by simp)) heq hK hjf (hjF s.E (by simp)) (hjF s.B (by simp))
