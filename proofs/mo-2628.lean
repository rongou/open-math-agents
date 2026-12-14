import OMAStatements.S_mo_2628

/-!
# Moments of products of almost independent Gaussians

Solution of https://mathoverflow.net/questions/2628 in the jointly Gaussian setting.
The Gaussian Hölder inequality is obtained from the rank-one geometric Brascamp–Lieb
theorem by adding complementary rows to a covariance square root. The one-dimensional
estimate uses a Taylor bound at zero and the Gaussian moment recurrence.
-/

/-
The geometric Brascamp–Lieb development below is adapted from Yi Han's
https://github.com/hanyi162013-Yihan/geometric-brascamp-lieb at commit
9155169a5ba8f7db77c01c446430e50c0daceb7d. Source modules are identified in place.
The adaptations combine the modules and align proofs with this project's mathlib.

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
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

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

section

/-! Adapted for the Left to Solve mathlib pin from Yi Han's geometric-brascamp-lieb, Apache-2.0, commit 9155169a5ba8f7db77c01c446430e50c0daceb7d. -/
-- Source module: GeometricBrascampLieb.Geometry

/-!
# Geometric Brascamp–Lieb data and the quadratic defect

The linear algebra is stated for real Hilbert spaces with arbitrary target spaces.
It will serve both real scalar targets and realifications of complex scalar targets.
-/

noncomputable section

open scoped BigOperators InnerProduct

namespace GeometricBrascampLieb

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]

/-- The two geometric normalization identities, with nonnegative weights. -/
structure Datum (ι E : Type*) (F : ι → Type*) [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] where
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  map : ∀ i, E →L[ℝ] F i
  coisometry : ∀ i, (map i).comp (map i).adjoint = ContinuousLinearMap.id ℝ (F i)
  resolution : ∑ i, weight i • (map i).adjoint.comp (map i) = ContinuousLinearMap.id ℝ E

namespace Datum

variable (D : Datum ι E F)

def synthesis (v : ∀ i, F i) : E := ∑ i, D.weight i • (D.map i).adjoint (v i)

theorem resolution_apply (x : E) :
    ∑ i, D.weight i • (D.map i).adjoint (D.map i x) = x := by
  simpa using congrArg (fun A : E →L[ℝ] E => A x) D.resolution

theorem sum_weight_inner (x y : E) :
    ∑ i, D.weight i * inner ℝ (D.map i x) (D.map i y) = inner ℝ x y := by
  have h := congrArg (fun z : E => inner ℝ z y) (D.resolution_apply x)
  simpa only [sum_inner, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left] using h

theorem sum_weight_norm_sq (x : E) :
    ∑ i, D.weight i * ‖D.map i x‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using D.sum_weight_inner x x

theorem synthesis_inner (v : ∀ i, F i) (x : E) :
    inner ℝ (D.synthesis v) x = ∑ i, D.weight i * inner ℝ (v i) (D.map i x) := by
  simp only [synthesis, sum_inner, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- An exact sum-of-squares identity for the defect in the heat-flow calculation. -/
theorem defect_eq_sum_sq (v : ∀ i, F i) :
    (∑ i, D.weight i * ‖v i‖ ^ 2) - ‖D.synthesis v‖ ^ 2 =
      ∑ i, D.weight i * ‖v i - D.map i (D.synthesis v)‖ ^ 2 := by
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [D.sum_weight_norm_sq]
  have hcross : (∑ i, D.weight i * (2 * inner ℝ (v i) (D.map i (D.synthesis v)))) =
      2 * ‖D.synthesis v‖ ^ 2 := by
    calc
      _ = 2 * ∑ i, D.weight i * inner ℝ (v i) (D.map i (D.synthesis v)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← D.synthesis_inner, real_inner_self_eq_norm_sq]
  rw [hcross]
  ring

theorem defect_nonneg (v : ∀ i, F i) :
    0 ≤ (∑ i, D.weight i * ‖v i‖ ^ 2) - ‖D.synthesis v‖ ^ 2 := by
  rw [D.defect_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (D.weight_nonneg i) (sq_nonneg _)

theorem synthesis_norm_sq_le (v : ∀ i, F i) :
    ‖D.synthesis v‖ ^ 2 ≤ ∑ i, D.weight i * ‖v i‖ ^ 2 :=
  sub_nonneg.mp (D.defect_nonneg v)

theorem coisometry_apply (i : ι) (y : F i) :
    D.map i ((D.map i).adjoint y) = y := by
  simpa using congrArg (fun A : F i →L[ℝ] F i => A y) (D.coisometry i)

theorem adjoint_norm_sq (i : ι) (y : F i) : ‖(D.map i).adjoint y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left,
    D.coisometry_apply, real_inner_self_eq_norm_sq]

theorem map_surjective (i : ι) : Function.Surjective (D.map i) :=
  fun y => ⟨(D.map i).adjoint y, D.coisometry_apply i y⟩

end Datum
end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.FrameDatum

/-!
# Constructing geometric data from a quadratic frame identity

Applications often supply a weighted identity of squared norms. Polarization
converts this to the operator resolution required by `Datum`.
-/

noncomputable section
open scoped BigOperators InnerProduct

namespace GeometricBrascampLieb

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]

omit [CompleteSpace E] [∀ i, CompleteSpace (F i)] in
theorem sum_weight_inner_of_norm_sq
    (B : ∀ i, E →L[ℝ] F i) (c : ι → ℝ)
    (hframe : ∀ x, ∑ i, c i * ‖B i x‖ ^ 2 = ‖x‖ ^ 2) (x y : E) :
    ∑ i, c i * inner ℝ (B i x) (B i y) = inner ℝ x y := by
  have h := hframe (x + y)
  simp_rw [map_add, norm_add_sq_real, mul_add, Finset.sum_add_distrib] at h
  have hcross : (∑ i, c i * (2 * inner ℝ (B i x) (B i y))) =
      2 * ∑ i, c i * inner ℝ (B i x) (B i y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hframe x, hframe y, hcross] at h
  linarith

theorem resolution_of_norm_sq
    (B : ∀ i, E →L[ℝ] F i) (c : ι → ℝ)
    (hframe : ∀ x, ∑ i, c i * ‖B i x‖ ^ 2 = ‖x‖ ^ 2) :
    ∑ i, c i • (B i).adjoint.comp (B i) = ContinuousLinearMap.id ℝ E := by
  ext x
  apply ext_inner_right ℝ
  intro y
  simpa only [sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sum_inner,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left] using
    sum_weight_inner_of_norm_sq B c hframe x y

/-- A quadratic frame identity and the coisometry conditions supply geometric data. -/
def Datum.ofNormSq
    (B : ∀ i, E →L[ℝ] F i) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hco : ∀ i, (B i).comp (B i).adjoint = ContinuousLinearMap.id ℝ (F i))
    (hframe : ∀ x, ∑ i, c i * ‖B i x‖ ^ 2 = ‖x‖ ^ 2) : Datum ι E F where
  weight := c
  weight_nonneg := hc
  map := B
  coisometry := hco
  resolution := resolution_of_norm_sq B c hframe

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.ScalarTargets

/-!
# Scalar targets and restriction to real scalars

A norm-one real or complex functional is a coisometry. Restricting scalars
commutes with adjoints for any real inner product inducing the same norm;
this avoids replacing the existing real inner product or volume instance.
-/

noncomputable section
open scoped InnerProduct

namespace GeometricBrascampLieb

section Scalar
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem norm_scalar_source (A : 𝕜 →L[𝕜] E) : ‖A‖ = ‖A 1‖ := by
  apply le_antisymm
  · apply A.opNorm_le_bound (norm_nonneg _)
    intro z
    calc
      ‖A z‖ = ‖A (z • (1 : 𝕜))‖ := by rw [smul_eq_mul, mul_one]
      _ = ‖z‖ * ‖A 1‖ := by rw [map_smul, norm_smul]
      _ ≤ ‖A 1‖ * ‖z‖ := le_of_eq (mul_comm _ _)
  · simpa only [norm_one, mul_one] using A.le_opNorm (1 : 𝕜)

theorem scalar_coisometry_of_norm_one [CompleteSpace E]
    (B : E →L[𝕜] 𝕜) (hB : ‖B‖ = 1) :
    B.comp B.adjoint = ContinuousLinearMap.id 𝕜 𝕜 := by
  have hunit : ‖B.adjoint 1‖ = 1 := by
    rw [← norm_scalar_source, ContinuousLinearMap.adjoint.norm_map, hB]
  have hiso : ∀ z : 𝕜, ‖B.adjoint z‖ = ‖z‖ := by
    intro z
    calc
      ‖B.adjoint z‖ = ‖B.adjoint (z • (1 : 𝕜))‖ := by rw [smul_eq_mul, mul_one]
      _ = ‖z‖ := by rw [map_smul, norm_smul, hunit, mul_one]
  simpa only [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.one_def] using
    B.adjoint.norm_map_iff_adjoint_comp_self.mp hiso

end Scalar

section RestrictScalars
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [InnerProductSpace ℝ F]

variable [CompleteSpace E] [CompleteSpace F]
  [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]

end RestrictScalars
end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.GaussianBounds

/-!
# Polynomial Gaussian bounds

All natural moments of an isotropic Gaussian are integrable in a
finite-dimensional real inner product space, including dimension zero.
-/

noncomputable section
open MeasureTheory

namespace GeometricBrascampLieb

theorem even_pow_mul_gaussian_le (r : ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (r ^ 2) ^ n * Real.exp (-b * r ^ 2) ≤
      ((n.factorial : ℝ) / (b / 2) ^ n) * Real.exp (-(b / 2) * r ^ 2) := by
  have hc : 0 < b / 2 := half_pos hb
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hp := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp ((b / 2) * r ^ 2) (mul_nonneg hc.le (sq_nonneg r)) n)
  rw [mul_pow] at hp
  have hp' : (r ^ 2) ^ n ≤ ((n.factorial : ℝ) / (b / 2) ^ n) *
      Real.exp ((b / 2) * r ^ 2) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hc n)).mpr
    simpa only [mul_comm] using hp
  calc
    _ ≤ (((n.factorial : ℝ) / (b / 2) ^ n) * Real.exp ((b / 2) * r ^ 2)) *
        Real.exp (-b * r ^ 2) := mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => Real.exp (-b * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (b : ℂ)) (by simpa using hb) 0 0).re
  change Integrable (fun x : E => (Complex.exp (-(b : ℂ) * ‖x‖ ^ 2 + 0 * inner ℝ 0 x)).re) at h
  simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re] using h

theorem integrable_even_norm_pow_mul_gaussian (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => (‖x‖ ^ 2) ^ n * Real.exp (-b * ‖x‖ ^ 2)) := by
  apply ((integrable_gaussian (E := E) (half_pos hb)).const_mul
    ((n.factorial : ℝ) / (b / 2) ^ n)).mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact even_pow_mul_gaussian_le ‖x‖ n hb

/-- Every natural polynomial moment has a Gaussian integrable majorant. -/
theorem integrable_norm_pow_mul_gaussian (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => ‖x‖ ^ n * Real.exp (-b * ‖x‖ ^ 2)) := by
  apply ((integrable_gaussian (E := E) hb).add
    (integrable_even_norm_pow_mul_gaussian (E := E) n hb)).mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp : ‖x‖ ^ n ≤ 1 + (‖x‖ ^ 2) ^ n := by
      rw [← pow_mul, mul_comm 2 n, pow_mul]
      nlinarith [sq_nonneg (‖x‖ ^ n - 1)]
    simpa only [Pi.add_apply, add_mul, one_mul] using
      mul_le_mul_of_nonneg_right hp (Real.exp_pos (-b * ‖x‖ ^ 2)).le

theorem integrable_norm_sub_pow_mul_gaussian (z : E) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => ‖x - z‖ ^ n * Real.exp (-b * ‖x - z‖ ^ 2)) := by
  simpa only [sub_eq_add_neg] using
    (integrable_norm_pow_mul_gaussian (E := E) n hb).comp_add_right (-z)

theorem integrable_gaussian_shift (z : E) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => Real.exp (-b * ‖x - z‖ ^ 2)) := by
  simpa only [pow_zero, one_mul] using integrable_norm_sub_pow_mul_gaussian z 0 hb

/-- Useful for scalar, vector, and operator-valued derivatives of a Gaussian. -/
theorem integrable_of_polynomial_gaussian_bound
    {G : Type*} [NormedAddCommGroup G] {f : E → G}
    (hf : AEStronglyMeasurable f) (z : E) (n : ℕ) (C : ℝ) {b : ℝ} (hb : 0 < b)
    (hbound : ∀ x, ‖f x‖ ≤ C * (1 + ‖x - z‖ ^ n) * Real.exp (-b * ‖x - z‖ ^ 2)) :
    Integrable f := by
  have hi := ((integrable_gaussian_shift z hb).add
    (integrable_norm_sub_pow_mul_gaussian z n hb)).const_mul C
  apply hi.mono' hf
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Pi.add_apply, add_mul, mul_add, one_mul, mul_one, mul_assoc] using hbound x

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.GaussianCompactBounds

/-!
# Gaussian bounds uniform over compact sets of centers

These are the spatial tail estimates needed when the initial data have bounded
support. The bounds apply to every polynomial degree, so they cover derivatives
of all orders of the Gaussian kernel.
-/

noncomputable section
open MeasureTheory

namespace GeometricBrascampLieb

theorem pow_mul_gaussian_le (r : ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    r ^ n * Real.exp (-b * r ^ 2) ≤
      (1 + (n.factorial : ℝ) / (b / 2) ^ n) * Real.exp (-(b / 2) * r ^ 2) := by
  have hp : r ^ n ≤ 1 + (r ^ 2) ^ n := by
    rw [← pow_mul, mul_comm 2 n, pow_mul]
    nlinarith [sq_nonneg (r ^ n - 1)]
  have he : Real.exp (-b * r ^ 2) ≤ Real.exp (-(b / 2) * r ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg r]
  calc
    _ ≤ (1 + (r ^ 2) ^ n) * Real.exp (-b * r ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Real.exp (-b * r ^ 2) + (r ^ 2) ^ n * Real.exp (-b * r ^ 2) := by ring
    _ ≤ Real.exp (-(b / 2) * r ^ 2) +
        ((n.factorial : ℝ) / (b / 2) ^ n) * Real.exp (-(b / 2) * r ^ 2) :=
      add_le_add he (even_pow_mul_gaussian_le r n hb)
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E]

theorem half_norm_sq_sub_norm_sq_le (x z : E) :
    ‖x‖ ^ 2 / 2 - ‖z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  have hn : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - z) z
  have hs : ‖x‖ ^ 2 ≤ (‖x - z‖ + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x) hn 2
  nlinarith [sq_nonneg (‖x - z‖ - ‖z‖)]

theorem gaussian_shift_le_uniform (x z : E) {R b : ℝ} (hR : ‖z‖ ≤ R) (hb : 0 ≤ b) :
    Real.exp (-b * ‖x - z‖ ^ 2) ≤
      Real.exp (b * R ^ 2) * Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hz : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hR 2
  have h := mul_le_mul_of_nonneg_left (half_norm_sq_sub_norm_sq_le x z) hb
  nlinarith [mul_le_mul_of_nonneg_left hz hb]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.GaussianKernel

/-!
# Derivatives and global bounds for the Gaussian kernel

The first two spatial derivatives and the derivative in the inverse-width
parameter have polynomial Gaussian bounds. These justify differentiating
convolutions with arbitrary integrable initial data.
-/

noncomputable section

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianKernel (b : ℝ) (x : E) : ℝ := Real.exp (-b * ‖x‖ ^ 2)

def gaussianKernelGradient (b : ℝ) (x : E) : E := (-2 * b * gaussianKernel b x) • x

def gaussianKernelHessian (b : ℝ) (x : E) : E →L[ℝ] E :=
  (-2 * b * gaussianKernel b x) • ContinuousLinearMap.id ℝ E +
    (4 * b ^ 2 * gaussianKernel b x) • (innerSL ℝ x).smulRight x

theorem gaussianKernel_hasFDerivAt (b : ℝ) (x : E) :
    HasFDerivAt (gaussianKernel b) (innerSL ℝ (gaussianKernelGradient b x)) x := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_mul (-b)).exp
  apply h.congr_fderiv
  ext y
  simp only [gaussianKernelGradient, gaussianKernel, map_smul, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    innerSL_apply_apply, id_eq]
  ring

theorem gaussianKernelGradient_hasFDerivAt (b : ℝ) (x : E) :
    HasFDerivAt (gaussianKernelGradient b) (gaussianKernelHessian b x) x := by
  have h := ((gaussianKernel_hasFDerivAt b x).const_mul (-2 * b)).fun_smul
    (hasFDerivAt_id (𝕜 := ℝ) x)
  apply h.congr_fderiv
  ext y
  simp only [gaussianKernelHessian, gaussianKernelGradient, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_smul]
  congr 1
  congr 1
  ring

omit [InnerProductSpace ℝ E] in
theorem gaussianKernel_hasDerivAt (b : ℝ) (x : E) :
    HasDerivAt (fun a => gaussianKernel a x) (-‖x‖ ^ 2 * gaussianKernel b x) b := by
  have h : HasDerivAt (fun a : ℝ => -a * ‖x‖ ^ 2) (-‖x‖ ^ 2) b := by
    simpa only [Pi.neg_apply, id_eq, neg_mul, one_mul] using
      (hasDerivAt_id b).neg.mul_const (‖x‖ ^ 2)
  exact h.exp.congr_deriv (mul_comm _ _)

omit [InnerProductSpace ℝ E] in
theorem gaussianKernel_continuous (b : ℝ) : Continuous (gaussianKernel b : E → ℝ) := by
  unfold gaussianKernel
  fun_prop

theorem gaussianKernelGradient_continuous (b : ℝ) :
    Continuous (gaussianKernelGradient b : E → E) := by
  unfold gaussianKernelGradient
  exact (continuous_const.mul (gaussianKernel_continuous b)).smul continuous_id

theorem gaussianKernelHessian_continuous (b : ℝ) :
    Continuous (gaussianKernelHessian b : E → E →L[ℝ] E) := by
  have hr : Continuous (fun x : E => (innerSL ℝ x).smulRight x) :=
    ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
      (innerSL ℝ).continuous).clm_apply continuous_id
  exact ((continuous_const.mul (gaussianKernel_continuous b)).smul continuous_const).add
    ((continuous_const.mul (gaussianKernel_continuous b)).smul hr)

omit [InnerProductSpace ℝ E] in
theorem gaussianKernel_le_one {b : ℝ} (hb : 0 ≤ b) (x : E) : gaussianKernel b x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem norm_pow_mul_gaussianKernel_le (n : ℕ) {b : ℝ} (hb : 0 < b) (x : E) :
    ‖x‖ ^ n * gaussianKernel b x ≤ 1 + (n.factorial : ℝ) / (b / 2) ^ n := by
  exact (pow_mul_gaussian_le ‖x‖ n hb).trans (by
    simpa only [mul_one, gaussianKernel] using mul_le_mul_of_nonneg_left
      (gaussianKernel_le_one (half_pos hb).le x) (by positivity))

theorem gaussianKernelGradient_norm_le {b : ℝ} (hb : 0 < b) (x : E) :
    ‖gaussianKernelGradient b x‖ ≤ 2 * b * (1 + 1 / (b / 2)) := by
  have h := norm_pow_mul_gaussianKernel_le 1 hb x
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h
  calc
    _ = (2 * b) * (‖x‖ * gaussianKernel b x) := by
      simp only [gaussianKernelGradient, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hb, abs_of_pos (Real.exp_pos _), gaussianKernel]
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem gaussianKernelHessian_norm_le {b : ℝ} (hb : 0 < b) (x : E) :
    ‖gaussianKernelHessian b x‖ ≤
      2 * b + 4 * b ^ 2 * (1 + 2 / (b / 2) ^ 2) := by
  have h2 := norm_pow_mul_gaussianKernel_le 2 hb x
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul] at h2
  have hk : 0 ≤ gaussianKernel b x := (Real.exp_pos _).le
  calc
    _ ≤ ‖(-2 * b * gaussianKernel b x) • ContinuousLinearMap.id ℝ E‖ +
        ‖(4 * b ^ 2 * gaussianKernel b x) • (innerSL ℝ x).smulRight x‖ := norm_add_le _ _
    _ ≤ (2 * b * gaussianKernel b x) * 1 +
        (4 * b ^ 2 * gaussianKernel b x) * (‖x‖ * ‖x‖) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hb,
        abs_of_nonneg hk, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      norm_num only [abs_neg, abs_pow, abs_of_pos hb]
      gcongr
      exact ContinuousLinearMap.norm_id_le
    _ = 2 * b * gaussianKernel b x + 4 * b ^ 2 * (‖x‖ ^ 2 * gaussianKernel b x) := by ring
    _ ≤ _ := add_le_add (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (gaussianKernel_le_one hb.le x) (by positivity : 0 ≤ 2*b))
      (mul_le_mul_of_nonneg_left h2 (by positivity))

variable [FiniteDimensional ℝ E]

theorem trace_gaussianKernelHessian (b : ℝ) (x : E) :
    LinearMap.trace ℝ E (gaussianKernelHessian b x).toLinearMap =
      (-2 * b * (Module.finrank ℝ E : ℝ) + 4 * b ^ 2 * ‖x‖ ^ 2) * gaussianKernel b x := by
  simp only [gaussianKernelHessian, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul,
    ContinuousLinearMap.coe_id, LinearMap.trace_id, smul_eq_mul]
  rw [show ((innerSL ℝ x).smulRight x).toLinearMap =
    (innerSL ℝ x).toLinearMap.smulRight x from rfl]
  rw [LinearMap.trace_smulRight, ContinuousLinearMap.toLinearMap_innerSL_apply,
    innerₛₗ_apply_apply, real_inner_self_eq_norm_sq]
  ring

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.GaussianConvolution

/-!
# Gaussian regularization of integrable initial data

The convolution is continuous, integrable, strictly positive for nonnegative
data of positive mass, and has a uniform Gaussian tail for bounded support.
Normalization preserves the input mass. The heat equation is not asserted here.
-/

noncomputable section
open MeasureTheory Set
open scoped Convolution

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianConvolution (b : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ z, f z * Real.exp (-b * ‖x - z‖ ^ 2)

theorem gaussianConvolution_integrand_integrable {f : E → ℝ} (hf : Integrable f)
    {b : ℝ} (hb : 0 < b) (x : E) :
    Integrable (fun z => f z * Real.exp (-b * ‖x - z‖ ^ 2)) := by
  have he : Continuous (fun z => Real.exp (-b * ‖x - z‖ ^ 2)) := by fun_prop
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul he.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun z => by
    change ‖f z * Real.exp (-b * ‖x - z‖ ^ 2)‖ ≤ ‖f z‖
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    have hk : Real.exp (-b * ‖x - z‖ ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hk (norm_nonneg (f z))

theorem gaussianConvolution_continuous {f : E → ℝ} (hf : Integrable f) {b : ℝ} (hb : 0 < b) :
    Continuous (gaussianConvolution b f) := by
  have hbound : BddAbove (range fun x : E => ‖Real.exp (-b * ‖x‖ ^ 2)‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    change ‖Real.exp (-b * ‖x‖ ^ 2)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _)
  exact hbound.continuous_convolution_right_of_integrable
    (L := ContinuousLinearMap.mul ℝ ℝ) hf (by fun_prop)

theorem gaussianConvolution_pos {f : E → ℝ} (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z)
    (hmass : 0 < ∫ z, f z) {b : ℝ} (hb : 0 < b) (x : E) :
    0 < gaussianConvolution b f x := by
  have hs : Function.support (fun z => f z * Real.exp (-b * ‖x - z‖ ^ 2)) = Function.support f := by
    ext z
    simp only [Function.mem_support, mul_ne_zero_iff]
    exact ⟨And.left, fun hz => ⟨hz, (Real.exp_pos _).ne'⟩⟩
  rw [gaussianConvolution, integral_pos_iff_support_of_nonneg
    (fun z => mul_nonneg (hf0 z) (Real.exp_pos _).le)
    (gaussianConvolution_integrand_integrable hf hb x), hs]
  exact (integral_pos_iff_support_of_nonneg hf0 hf).mp hmass

/-- Nonnegative data supported in a ball have an explicit Gaussian tail. -/
theorem gaussianConvolution_le_of_support_bound {f : E → ℝ} (hf : Integrable f)
    (hf0 : ∀ z, 0 ≤ f z) {R : ℝ} (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R)
    {b : ℝ} (hb : 0 < b) (x : E) :
    gaussianConvolution b f x ≤
      (∫ z, f z) * (Real.exp (b * R ^ 2) * Real.exp (-(b / 2) * ‖x‖ ^ 2)) := by
  rw [← integral_mul_const]
  apply integral_mono (gaussianConvolution_integrand_integrable hf hb x) (hf.mul_const _)
  intro z
  by_cases hz : f z = 0
  · simp only [hz, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (gaussian_shift_le_uniform x z (hsupport z hz) hb.le) (hf0 z)

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.ConvolutionDifferentiation

/-!
# Differentiating convolution against a bounded kernel

A bounded continuous kernel with bounded continuous derivative can be
differentiated under convolution with an arbitrary integrable scalar function.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace GeometricBrascampLieb

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [NormedSpace ℝ E] [CompleteSpace G] in
theorem integrable_smul_bounded_kernel {f : E → ℝ} (hf : Integrable f μ)
    {g : E → G} (hg : Continuous g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (x : E) :
    Integrable (fun z => f z • g (x - z)) μ := by
  apply (hf.norm.mul_const C).mono'
    (hf.aestronglyMeasurable.smul (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    change ‖f z • g (x-z)‖ ≤ ‖f z‖ * C
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hC (x-z)) (norm_nonneg (f z))

omit [CompleteSpace G] in
theorem hasFDerivAt_convolution_of_bounded_kernel {f : E → ℝ} (hf : Integrable f μ)
    {g : E → G} {g' : E → E →L[ℝ] G}
    (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ y, HasFDerivAt g (g' y) y)
    {C C' : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (hC' : ∀ y, ‖g' y‖ ≤ C') (x : E) :
    HasFDerivAt (fun y => ∫ z, f z • g (y - z) ∂μ)
      (∫ z, f z • g' (x - z) ∂μ) x := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y z => f z • g' (y-z)) (s := univ) (bound := fun z => ‖f z‖ * C')
    (Filter.univ_mem)
  · exact Eventually.of_forall fun y =>
      (integrable_smul_bounded_kernel hf hg hC y).aestronglyMeasurable
  · exact integrable_smul_bounded_kernel hf hg hC x
  · exact (integrable_smul_bounded_kernel hf hg' hC' x).aestronglyMeasurable
  · exact Eventually.of_forall fun z y _ => by
      simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hC' (y-z)) (norm_nonneg (f z))
  · exact hf.norm.mul_const C'
  · exact Eventually.of_forall fun z y _ => by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_apply, id_eq] using
        ((hd (y-z)).comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const z)).fun_const_smul (f z)

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.GaussianConvolutionDerivatives

/-!
# Spatial derivatives of Gaussian convolution

These are actual derivatives for every integrable initial datum, with no
regularity or bounded-support assumption on that datum.
-/

noncomputable section
open MeasureTheory

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianConvolutionGradient (b : ℝ) (f : E → ℝ) (x : E) : E :=
  ∫ z, f z • gaussianKernelGradient b (x-z)

def gaussianConvolutionHessian (b : ℝ) (f : E → ℝ) (x : E) : E →L[ℝ] E :=
  ∫ z, f z • gaussianKernelHessian b (x-z)

theorem gaussianConvolutionGradient_integrand_integrable {f : E → ℝ} (hf : Integrable f)
    {b : ℝ} (hb : 0 < b) (x : E) :
    Integrable (fun z => f z • gaussianKernelGradient b (x-z)) :=
  integrable_smul_bounded_kernel hf (gaussianKernelGradient_continuous b)
    (gaussianKernelGradient_norm_le hb) x

theorem gaussianConvolutionHessian_integrand_integrable {f : E → ℝ} (hf : Integrable f)
    {b : ℝ} (hb : 0 < b) (x : E) :
    Integrable (fun z => f z • gaussianKernelHessian b (x-z)) :=
  integrable_smul_bounded_kernel hf (gaussianKernelHessian_continuous b)
    (gaussianKernelHessian_norm_le hb) x

theorem gaussianConvolution_hasFDerivAt {f : E → ℝ} (hf : Integrable f)
    {b : ℝ} (hb : 0 < b) (x : E) :
    HasFDerivAt (gaussianConvolution b f)
      (innerSL ℝ (gaussianConvolutionGradient b f x)) x := by
  have h := hasFDerivAt_convolution_of_bounded_kernel (C := 1)
    (C' := 2*b*(1+1/(b/2))) hf (gaussianKernel_continuous b)
    ((innerSL ℝ).continuous.comp (gaussianKernelGradient_continuous b))
    (gaussianKernel_hasFDerivAt b)
    (fun y => by simpa only [gaussianKernel, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      gaussianKernel_le_one hb.le y)
    (fun y => by simpa only [Function.comp_apply, innerSL_apply_norm] using
      gaussianKernelGradient_norm_le hb y) x
  have he : (∫ z, f z • innerSL ℝ (gaussianKernelGradient b (x-z))) =
      innerSL ℝ (gaussianConvolutionGradient b f x) := by
    simp_rw [← map_smul]
    exact (innerSL ℝ).integral_comp_comm (gaussianConvolutionGradient_integrand_integrable hf hb x)
  simp only [Function.comp_apply] at h
  rw [he] at h
  exact h

theorem gaussianConvolutionGradient_hasFDerivAt {f : E → ℝ} (hf : Integrable f)
    {b : ℝ} (hb : 0 < b) (x : E) :
    HasFDerivAt (gaussianConvolutionGradient b f) (gaussianConvolutionHessian b f x) x :=
  hasFDerivAt_convolution_of_bounded_kernel hf (gaussianKernelGradient_continuous b)
    (gaussianKernelHessian_continuous b) (gaussianKernelGradient_hasFDerivAt b)
    (gaussianKernelGradient_norm_le hb) (gaussianKernelHessian_norm_le hb) x

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.GaussianConvolutionWidth

/-!
# Differentiation in the Gaussian inverse-width parameter
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianConvolutionWidthDerivative (b : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ z, f z * (-‖x-z‖ ^ 2 * gaussianKernel b (x-z))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussianKernel_widthDerivative_norm_le {b a : ℝ} (hb : 0 < b) (hba : b ≤ a) (x : E) :
    ‖-‖x‖ ^ 2 * gaussianKernel a x‖ ≤ 1 + 2 / (b / 2) ^ 2 := by
  have he : gaussianKernel a x ≤ gaussianKernel b x := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hba (sq_nonneg ‖x‖)]
  have hp := norm_pow_mul_gaussianKernel_le 2 hb x
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul] at hp
  calc
    _ = ‖x‖ ^ 2 * gaussianKernel a x := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (sq_nonneg _), gaussianKernel, abs_of_pos (Real.exp_pos _)]
    _ ≤ ‖x‖ ^ 2 * gaussianKernel b x := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ ≤ _ := hp

theorem gaussianConvolutionWidthDerivative_integrand_integrable {f : E → ℝ} (hf : Integrable f)
    {b : ℝ} (hb : 0 < b) (x : E) :
    Integrable (fun z => f z * (-‖x-z‖ ^ 2 * gaussianKernel b (x-z))) := by
  exact integrable_smul_bounded_kernel hf (by unfold gaussianKernel; fun_prop)
    (gaussianKernel_widthDerivative_norm_le hb le_rfl) x

theorem gaussianConvolution_hasDerivAt_width {f : E → ℝ} (hf : Integrable f)
    {b : ℝ} (hb : 0 < b) (x : E) :
    HasDerivAt (fun a => gaussianConvolution a f x) (gaussianConvolutionWidthDerivative b f x) b := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a z => f z * gaussianKernel a (x-z))
    (F' := fun a z => f z * (-‖x-z‖ ^ 2 * gaussianKernel a (x-z)))
    (s := Ioi (b/2)) (bound := fun z => ‖f z‖ * (1 + 2 / ((b/2)/2) ^ 2))
    (Ioi_mem_nhds (by linarith : b/2 < b)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun a => hf.aestronglyMeasurable.mul
      ((gaussianKernel_continuous a).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact gaussianConvolution_integrand_integrable hf hb x
  · exact (gaussianConvolutionWidthDerivative_integrand_integrable hf hb x).aestronglyMeasurable
  · exact Eventually.of_forall fun z a ha => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (gaussianKernel_widthDerivative_norm_le (half_pos hb) ha.le (x-z)) (norm_nonneg _)
  · exact hf.norm.mul_const _
  · exact Eventually.of_forall fun z a _ => (gaussianKernel_hasDerivAt a (x-z)).const_mul (f z)

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.Trace

noncomputable section
open scoped BigOperators

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  (D : Datum ι E F)

/-- Coisometries preserve the trace of a lifted endomorphism. This is the
second-derivative identity used when composing a heat solution with a BL map. -/
theorem trace_lift (i : ι) (A : F i →L[ℝ] F i) :
    LinearMap.trace ℝ E ((D.map i).adjoint.comp (A.comp (D.map i))).toLinearMap =
      LinearMap.trace ℝ (F i) A.toLinearMap := by
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm']
  congr 1
  ext y
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, D.coisometry_apply]

theorem trace_adjoint_comp (i : ι) :
    LinearMap.trace ℝ E ((D.map i).adjoint.comp (D.map i)).toLinearMap =
      (Module.finrank ℝ (F i) : ℝ) := by
  simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.coe_id,
    LinearMap.trace_id] using D.trace_lift i (ContinuousLinearMap.id ℝ (F i))

/-- The scaling identity follows from the two geometric identities. -/
theorem dimension_identity :
    ∑ i, D.weight i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ) := by
  have h := congrArg (fun A : E →L[ℝ] E => LinearMap.trace ℝ E A.toLinearMap) D.resolution
  simpa only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
    map_sum, map_smul, smul_eq_mul, D.trace_adjoint_comp,
    ContinuousLinearMap.coe_id, LinearMap.trace_id] using h

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.LogHeat

/-!
# The differential identity behind geometric Brascamp–Lieb

`LogHeatFlow` records the logarithmic heat equation and its actual derivatives.
The results here are pointwise calculus results. They do not assert the
existence of such flows for arbitrary initial data, nor integrability.
-/

noncomputable section
open scoped BigOperators

namespace GeometricBrascampLieb

/-- A positive heat solution represented by its logarithm, gradient, and Hessian.
Only positive times are required. -/
structure LogHeatFlow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  logValue : ℝ → E → ℝ
  gradient : ℝ → E → E
  hessian : ℝ → E → E →L[ℝ] E
  space_deriv : ∀ t, 0 < t → ∀ x,
    HasFDerivAt (logValue t) (innerSL ℝ (gradient t x)) x
  gradient_deriv : ∀ t, 0 < t → ∀ x,
    HasFDerivAt (gradient t) (hessian t x) x
  time_deriv : ∀ t, 0 < t → ∀ x,
    HasDerivAt (fun s => logValue s x)
      (LinearMap.trace ℝ E (hessian t x).toLinearMap + ‖gradient t x‖ ^ 2) t

namespace Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  (D : Datum ι E F) (U : ∀ i, LogHeatFlow (F i))

def logProduct (t : ℝ) (x : E) : ℝ := ∑ i, D.weight i * (U i).logValue t (D.map i x)

def heatProduct (t : ℝ) (x : E) : ℝ := Real.exp (D.logProduct U t x)

def score (t : ℝ) (x : E) : E := D.synthesis fun i => (U i).gradient t (D.map i x)

def scoreDerivative (t : ℝ) (x : E) : E →L[ℝ] E :=
  ∑ i, D.weight i • (D.map i).adjoint.comp (((U i).hessian t (D.map i x)).comp (D.map i))

def timeRate (t : ℝ) (x : E) : ℝ :=
  ∑ i, D.weight i * (LinearMap.trace ℝ (F i) ((U i).hessian t (D.map i x)).toLinearMap +
    ‖(U i).gradient t (D.map i x)‖ ^ 2)

def flux (t : ℝ) (x : E) : E := D.heatProduct U t x • D.score U t x

def fluxDerivative (t : ℝ) (x : E) : E →L[ℝ] E :=
  (D.heatProduct U t x • innerSL ℝ (D.score U t x)).smulRight (D.score U t x) +
    D.heatProduct U t x • D.scoreDerivative U t x

omit [FiniteDimensional ℝ E] in
theorem heatProduct_pos (t : ℝ) (x : E) : 0 < D.heatProduct U t x := Real.exp_pos _

omit [FiniteDimensional ℝ E] in
theorem logProduct_hasDerivAt {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => D.logProduct U s x) (D.timeRate U t x) t := by
  exact HasDerivAt.fun_sum fun i _ => ((U i).time_deriv t ht (D.map i x)).const_mul _

omit [FiniteDimensional ℝ E] in
theorem heatProduct_hasDerivAt {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => D.heatProduct U s x)
      (D.heatProduct U t x * D.timeRate U t x) t :=
  (D.logProduct_hasDerivAt U ht x).exp

omit [FiniteDimensional ℝ E] in
theorem logProduct_hasFDerivAt {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (D.logProduct U t) (innerSL ℝ (D.score U t x)) x := by
  have h : HasFDerivAt (D.logProduct U t)
      (∑ i, D.weight i • (innerSL ℝ ((U i).gradient t (D.map i x))).comp (D.map i)) x :=
    HasFDerivAt.fun_sum fun i _ =>
      (((U i).space_deriv t ht (D.map i x)).comp x (D.map i).hasFDerivAt).const_mul (D.weight i)
  have he : (innerSL ℝ (D.score U t x)) =
      ∑ i, D.weight i • (innerSL ℝ ((U i).gradient t (D.map i x))).comp (D.map i) := by
    ext z
    simp only [score, innerSL_apply_apply, D.synthesis_inner, sum_apply,
      smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [he]
  exact h

omit [FiniteDimensional ℝ E] in
theorem heatProduct_hasFDerivAt {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (D.heatProduct U t)
      (D.heatProduct U t x • innerSL ℝ (D.score U t x)) x :=
  (D.logProduct_hasFDerivAt U ht x).exp

omit [FiniteDimensional ℝ E] in
theorem score_hasFDerivAt {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (D.score U t) (D.scoreDerivative U t x) x := by
  exact HasFDerivAt.fun_sum fun i _ =>
    (((D.map i).adjoint.hasFDerivAt.comp (D.map i x)
      ((U i).gradient_deriv t ht (D.map i x))).comp x (D.map i).hasFDerivAt).const_smul _

omit [FiniteDimensional ℝ E] in
theorem flux_hasFDerivAt {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (D.flux U t) (D.fluxDerivative U t x) x := by
  change HasFDerivAt (fun y => D.heatProduct U t y • D.score U t y) _ x
  simpa only [fluxDerivative, add_comm] using
    (D.heatProduct_hasFDerivAt U ht x).fun_smul (D.score_hasFDerivAt U ht x)

theorem trace_scoreDerivative (t : ℝ) (x : E) :
    LinearMap.trace ℝ E (D.scoreDerivative U t x).toLinearMap =
      ∑ i, D.weight i * LinearMap.trace ℝ (F i) ((U i).hessian t (D.map i x)).toLinearMap := by
  simp only [scoreDerivative, ContinuousLinearMap.toLinearMap_sum,
    ContinuousLinearMap.toLinearMap_smul, map_sum, map_smul, smul_eq_mul, D.trace_lift]

theorem trace_fluxDerivative (t : ℝ) (x : E) :
    LinearMap.trace ℝ E (D.fluxDerivative U t x).toLinearMap =
      D.heatProduct U t x * (‖D.score U t x‖ ^ 2 +
        ∑ i, D.weight i * LinearMap.trace ℝ (F i) ((U i).hessian t (D.map i x)).toLinearMap) := by
  simp only [fluxDerivative, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul]
  rw [show ((D.heatProduct U t x • innerSL ℝ (D.score U t x)).smulRight
      (D.score U t x)).toLinearMap =
    (D.heatProduct U t x • (innerSL ℝ (D.score U t x)).toLinearMap).smulRight
      (D.score U t x) from rfl]
  rw [LinearMap.trace_smulRight, LinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.toLinearMap_innerSL_apply, innerₛₗ_apply_apply,
    real_inner_self_eq_norm_sq, D.trace_scoreDerivative]
  ring

/-- The local heat-flow defect is exactly the nonnegative geometric quadratic defect. -/
theorem timeRate_sub_divergence (t : ℝ) (x : E) :
    D.heatProduct U t x * D.timeRate U t x -
      LinearMap.trace ℝ E (D.fluxDerivative U t x).toLinearMap =
    D.heatProduct U t x *
      ((∑ i, D.weight i * ‖(U i).gradient t (D.map i x)‖ ^ 2) - ‖D.score U t x‖ ^ 2) := by
  rw [D.trace_fluxDerivative]
  simp only [timeRate, mul_add, Finset.sum_add_distrib]
  ring

theorem divergence_le_time_derivative (t : ℝ) (x : E) :
    LinearMap.trace ℝ E (D.fluxDerivative U t x).toLinearMap ≤
      D.heatProduct U t x * D.timeRate U t x := by
  apply sub_nonneg.mp
  rw [D.timeRate_sub_divergence]
  exact mul_nonneg (D.heatProduct_pos U t x).le (D.defect_nonneg _)

end Datum
end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.PositiveHeat

/-!
# Taking the logarithm of a positive classical heat solution

The constructor requires the actual spatial derivatives and heat equation.
It derives the logarithmic equation by the chain and product rules.
-/

noncomputable section

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def logarithmicHessian (v : ℝ) (g : E) (H : E →L[ℝ] E) : E →L[ℝ] E :=
  v⁻¹ • H - (v⁻¹ ^ 2) • (innerSL ℝ g).smulRight g

theorem logarithmicHessian_trace (v : ℝ) (g : E) (H : E →L[ℝ] E) :
    LinearMap.trace ℝ E (logarithmicHessian v g H).toLinearMap + ‖v⁻¹ • g‖ ^ 2 =
      LinearMap.trace ℝ E H.toLinearMap / v := by
  simp only [logarithmicHessian, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul, map_sub, map_smul, smul_eq_mul]
  rw [show ((innerSL ℝ g).smulRight g).toLinearMap =
    (innerSL ℝ g).toLinearMap.smulRight g from rfl]
  rw [LinearMap.trace_smulRight, ContinuousLinearMap.toLinearMap_innerSL_apply,
    innerₛₗ_apply_apply, real_inner_self_eq_norm_sq]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_eq_mul_inv]
  ring

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_logarithmicGradient {u : E → ℝ} {g : E → E}
    {H : E →L[ℝ] E} {x : E} (hu : u x ≠ 0)
    (hd : HasFDerivAt u (innerSL ℝ (g x)) x) (hg : HasFDerivAt g H x) :
    HasFDerivAt (fun y => (u y)⁻¹ • g y) (logarithmicHessian (u x) (g x) H) x := by
  have hi := (hasDerivAt_inv hu).comp_hasFDerivAt x hd
  apply (hi.fun_smul hg).congr_fderiv
  ext y
  simp only [logarithmicHessian, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_smul, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  simp only [inv_pow, neg_mul]

/-- A positive solution of `∂t u = tr(D∇u)` gives a `LogHeatFlow`. -/
def logHeatFlowOfPositiveSolution
    (u : ℝ → E → ℝ) (g : ℝ → E → E) (H : ℝ → E → E →L[ℝ] E)
    (hpos : ∀ t, 0 < t → ∀ x, 0 < u t x)
    (hspace : ∀ t, 0 < t → ∀ x, HasFDerivAt (u t) (innerSL ℝ (g t x)) x)
    (hgrad : ∀ t, 0 < t → ∀ x, HasFDerivAt (g t) (H t x) x)
    (htime : ∀ t, 0 < t → ∀ x,
      HasDerivAt (fun s => u s x) (LinearMap.trace ℝ E (H t x).toLinearMap) t) :
    LogHeatFlow E where
  logValue := fun t x => Real.log (u t x)
  gradient := fun t x => (u t x)⁻¹ • g t x
  hessian := fun t x => logarithmicHessian (u t x) (g t x) (H t x)
  space_deriv := fun t ht x => by
    simpa only [map_smul] using (hspace t ht x).log (hpos t ht x).ne'
  gradient_deriv := fun t ht x =>
    hasFDerivAt_logarithmicGradient (hpos t ht x).ne' (hspace t ht x) (hgrad t ht x)
  time_deriv := fun t ht x => by
    rw [logarithmicHessian_trace]
    exact (htime t ht x).log (hpos t ht x).ne'

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.HeatConvolution

/-!
# The classical heat equation for arbitrary integrable initial data

The normalization is `(4πt)^(-dim/2)`. At positive times the convolution has
the stated spatial gradient and Hessian and satisfies `∂t u = Δu`.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem trace_integral_operator {A : E → E →L[ℝ] E} (hA : Integrable A) :
    LinearMap.trace ℝ E (∫ z, A z).toLinearMap =
      ∫ z, LinearMap.trace ℝ E (A z).toLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  have hi (i) : Integrable (fun z => inner ℝ (b i) (A z (b i))) :=
    (innerSL ℝ (b i)).integrable_comp (hA.apply_continuousLinearMap (b i))
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    _ = ∑ i, ∫ z, inner ℝ (b i) (A z (b i)) := by
      apply Finset.sum_congr rfl
      intro i _
      change inner ℝ (b i) ((∫ z, A z) (b i)) = _
      rw [ContinuousLinearMap.integral_apply hA]
      exact ((innerSL ℝ (b i)).integral_comp_comm (hA.apply_continuousLinearMap (b i))).symm
    _ = ∫ z, ∑ i, inner ℝ (b i) (A z (b i)) :=
      (integral_finsetSum _ (fun i _ => hi i)).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun z => by
      simpa only [ContinuousLinearMap.coe_coe] using (LinearMap.trace_eq_sum_inner (A z).toLinearMap b).symm)

theorem trace_gaussianConvolutionHessian {f : E → ℝ} (hf : Integrable f)
    {b : ℝ} (hb : 0 < b) (x : E) :
    LinearMap.trace ℝ E (gaussianConvolutionHessian b f x).toLinearMap =
      (-2 * b * (Module.finrank ℝ E : ℝ)) * gaussianConvolution b f x -
        4 * b ^ 2 * gaussianConvolutionWidthDerivative b f x := by
  rw [gaussianConvolutionHessian, trace_integral_operator
    (gaussianConvolutionHessian_integrand_integrable hf hb x)]
  simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    trace_gaussianKernelHessian]
  have he : (fun z => f z *
      ((-2*b*(Module.finrank ℝ E : ℝ) + 4*b^2*‖x-z‖^2) * gaussianKernel b (x-z))) =
      (fun z => (-2*b*(Module.finrank ℝ E : ℝ)) * (f z * gaussianKernel b (x-z)) -
        (4*b^2) * (f z * (-‖x-z‖^2 * gaussianKernel b (x-z)))) := by
    funext z
    ring
  have hki : Integrable (fun z => f z * gaussianKernel b (x-z)) :=
    gaussianConvolution_integrand_integrable hf hb x
  rw [he, integral_sub (hki.const_mul _)
    ((gaussianConvolutionWidthDerivative_integrand_integrable hf hb x).const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

def heatNormalization (t : ℝ) : ℝ :=
  Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi * t))

def heatConvolution (f : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  heatNormalization (E := E) t * gaussianConvolution (4*t)⁻¹ f x

def heatConvolutionGradient (f : E → ℝ) (t : ℝ) (x : E) : E :=
  heatNormalization (E := E) t • gaussianConvolutionGradient (4*t)⁻¹ f x

def heatConvolutionHessian (f : E → ℝ) (t : ℝ) (x : E) : E →L[ℝ] E :=
  heatNormalization (E := E) t • gaussianConvolutionHessian (4*t)⁻¹ f x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem heatNormalization_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatNormalization (E := E))
      (heatNormalization (E := E) t * (-((Module.finrank ℝ E : ℝ)/2) / t)) t := by
  have hp : 4 * Real.pi * t ≠ 0 := by positivity
  have h := ((((hasDerivAt_id t).const_mul (4*Real.pi)).log hp).const_mul
    (-((Module.finrank ℝ E : ℝ)/2))).exp
  apply h.congr_deriv
  simp only [heatNormalization, id_eq, mul_one]
  field_simp

theorem heatConvolution_continuous {f : E → ℝ} (hf : Integrable f)
    {t : ℝ} (ht : 0 < t) : Continuous (heatConvolution f t) :=
  continuous_const.mul (gaussianConvolution_continuous hf (by positivity : 0 < (4*t)⁻¹))

theorem heatConvolution_pos {f : E → ℝ} (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    (hmass : 0 < ∫ x, f x) {t : ℝ} (ht : 0 < t) (x : E) : 0 < heatConvolution f t x :=
  mul_pos (Real.exp_pos _) (gaussianConvolution_pos hf hf0 hmass (by positivity) x)

theorem heatConvolution_hasFDerivAt {f : E → ℝ} (hf : Integrable f)
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (heatConvolution f t) (innerSL ℝ (heatConvolutionGradient f t x)) x := by
  change HasFDerivAt (fun y => heatNormalization (E := E) t * gaussianConvolution (4*t)⁻¹ f y)
    (innerSL ℝ (heatNormalization (E := E) t • gaussianConvolutionGradient (4*t)⁻¹ f x)) x
  rw [map_smul]
  exact
    (gaussianConvolution_hasFDerivAt hf (by positivity : 0 < (4*t)⁻¹) x).const_mul
      (heatNormalization (E := E) t)

theorem heatConvolutionGradient_hasFDerivAt {f : E → ℝ} (hf : Integrable f)
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (heatConvolutionGradient f t) (heatConvolutionHessian f t x) x :=
  (gaussianConvolutionGradient_hasFDerivAt hf (by positivity : 0 < (4*t)⁻¹) x).fun_const_smul _

theorem heatConvolution_hasDerivAt {f : E → ℝ} (hf : Integrable f)
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => heatConvolution f s x)
      (LinearMap.trace ℝ E (heatConvolutionHessian f t x).toLinearMap) t := by
  have hb : 0 < (4*t)⁻¹ := by positivity
  have hi := ((hasDerivAt_id t).const_mul 4).inv (by positivity : 4*t ≠ 0)
  have hc := (gaussianConvolution_hasDerivAt_width hf hb x).comp t hi
  apply ((heatNormalization_hasDerivAt (E := E) ht).mul hc).congr_deriv
  simp only [heatConvolutionHessian, ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul, trace_gaussianConvolutionHessian hf hb x,
    Function.comp_apply, Pi.inv_apply, id_eq, mul_one]
  field_simp
  ring

/-- The logarithmic heat flow of a nonnegative integrable datum of positive mass. -/
def convolutionLogHeatFlow {f : E → ℝ} (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    (hmass : 0 < ∫ x, f x) : LogHeatFlow E :=
  logHeatFlowOfPositiveSolution (heatConvolution f) (heatConvolutionGradient f)
    (heatConvolutionHessian f)
    (fun _ ht => heatConvolution_pos hf hf0 hmass ht)
    (fun _ ht => heatConvolution_hasFDerivAt hf ht)
    (fun _ ht => heatConvolutionGradient_hasFDerivAt hf ht)
    (fun _ ht => heatConvolution_hasDerivAt hf ht)

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.ConvolutionBounds

/-!
# Logarithmic derivative bounds for bounded-support initial data

The derivative integrals are bounded by the convolution itself times a
polynomial. Dividing by the positive convolution therefore gives polynomial
growth bounds, without needing covariance identities.
-/

noncomputable section
open MeasureTheory

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gaussianKernelGradient_norm_eq {b : ℝ} (hb : 0 ≤ b) (x : E) :
    ‖gaussianKernelGradient b x‖ = 2*b*‖x‖*gaussianKernel b x := by
  simp only [gaussianKernelGradient, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hb, gaussianKernel, abs_of_pos (Real.exp_pos _)]
  norm_num
  ring

theorem gaussianKernelHessian_norm_le_kernel {b : ℝ} (hb : 0 ≤ b) (x : E) :
    ‖gaussianKernelHessian b x‖ ≤ (2*b + 4*b^2*‖x‖^2)*gaussianKernel b x := by
  have hk : 0 ≤ gaussianKernel b x := (Real.exp_pos _).le
  calc
    _ ≤ ‖(-2*b*gaussianKernel b x) • ContinuousLinearMap.id ℝ E‖ +
        ‖(4*b^2*gaussianKernel b x) • (innerSL ℝ x).smulRight x‖ := norm_add_le _ _
    _ ≤ (2*b*gaussianKernel b x)*1 + (4*b^2*gaussianKernel b x)*(‖x‖*‖x‖) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb,
        abs_of_nonneg hk, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      norm_num only [abs_neg, abs_pow, abs_of_nonneg hb]
      gcongr
      exact ContinuousLinearMap.norm_id_le
    _ = _ := by ring

theorem norm_inv_smul_le_of_norm_le_mul {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {u C : ℝ} {g : G} (hu : 0 < u) (hg : ‖g‖ ≤ C*u) :
    ‖u⁻¹ • g‖ ≤ C := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu)]
  calc
    _ ≤ u⁻¹*(C*u) := mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hu.le)
    _ = C := by field_simp

theorem logarithmicHessian_norm_le {u C K : ℝ} {g : E} {H : E →L[ℝ] E}
    (hu : 0 < u) (hg : ‖g‖ ≤ C*u) (hH : ‖H‖ ≤ K*u) :
    ‖logarithmicHessian u g H‖ ≤ K + C^2 := by
  have h1 := norm_inv_smul_le_of_norm_le_mul hu hg
  have h2 := norm_inv_smul_le_of_norm_le_mul hu hH
  calc
    _ ≤ ‖u⁻¹ • H‖ + ‖(u⁻¹^2) • (innerSL ℝ g).smulRight g‖ := norm_sub_le _ _
    _ = ‖u⁻¹ • H‖ + ‖u⁻¹ • g‖^2 := by
      simp only [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
        innerSL_apply_norm, abs_pow, mul_pow]
      ring
    _ ≤ K + C^2 := add_le_add h2 (pow_le_pow_left₀ (norm_nonneg _) h1 2)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussianConvolutionGradient_norm_le_of_support_bound {f : E → ℝ}
    (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) {R : ℝ}
    (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {b : ℝ} (hb : 0 < b) (x : E) :
    ‖gaussianConvolutionGradient b f x‖ ≤
      (2*b*(‖x‖+R))*gaussianConvolution b f x := by
  rw [gaussianConvolutionGradient, gaussianConvolution, ← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((gaussianConvolution_integrand_integrable hf hb x).const_mul _)
  exact Filter.Eventually.of_forall fun z => by
    by_cases hz : f z = 0
    · simp only [hz, zero_smul, norm_zero, zero_mul, mul_zero, le_refl]
    · have hd : ‖x-z‖ ≤ ‖x‖+R := (norm_sub_le x z).trans (add_le_add le_rfl (hsupport z hz))
      have hfz := hf0 z
      have hk : 0 ≤ gaussianKernel b (x-z) := (Real.exp_pos _).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 z), gaussianKernelGradient_norm_eq hb.le]
      calc
        _ ≤ f z * (2*b*(‖x‖+R)*gaussianKernel b (x-z)) := by
          gcongr
        _ = _ := by unfold gaussianKernel; ring

theorem gaussianConvolutionHessian_norm_le_of_support_bound {f : E → ℝ}
    (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) {R : ℝ}
    (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {b : ℝ} (hb : 0 < b) (x : E) :
    ‖gaussianConvolutionHessian b f x‖ ≤
      (2*b+4*b^2*(‖x‖+R)^2)*gaussianConvolution b f x := by
  rw [gaussianConvolutionHessian, gaussianConvolution, ← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((gaussianConvolution_integrand_integrable hf hb x).const_mul _)
  exact Filter.Eventually.of_forall fun z => by
    by_cases hz : f z = 0
    · simp only [hz, zero_smul, norm_zero, zero_mul, mul_zero, le_refl]
    · have hd : ‖x-z‖ ≤ ‖x‖+R := (norm_sub_le x z).trans (add_le_add le_rfl (hsupport z hz))
      have hfz := hf0 z
      have hk : 0 ≤ gaussianKernel b (x-z) := (Real.exp_pos _).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 z)]
      calc
        _ ≤ f z * ((2*b+4*b^2*‖x-z‖^2)*gaussianKernel b (x-z)) :=
          mul_le_mul_of_nonneg_left (gaussianKernelHessian_norm_le_kernel hb.le _) (hf0 z)
        _ ≤ f z * ((2*b+4*b^2*(‖x‖+R)^2)*gaussianKernel b (x-z)) := by
          gcongr
        _ = _ := by unfold gaussianKernel; ring

theorem heatConvolutionGradient_norm_le_of_support_bound {f : E → ℝ}
    (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) {R : ℝ}
    (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖heatConvolutionGradient f t x‖ ≤
      (2*(4*t)⁻¹*(‖x‖+R))*heatConvolution f t x := by
  rw [heatConvolutionGradient, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < heatNormalization (E := E) t from Real.exp_pos _)]
  calc
    _ ≤ heatNormalization (E := E) t *
        ((2*(4*t)⁻¹*(‖x‖+R))*gaussianConvolution (4*t)⁻¹ f x) :=
      mul_le_mul_of_nonneg_left (gaussianConvolutionGradient_norm_le_of_support_bound
        hf hf0 hsupport (by positivity) x) (Real.exp_pos _).le
    _ = _ := by unfold heatConvolution; ring

theorem heatConvolutionHessian_norm_le_of_support_bound {f : E → ℝ}
    (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) {R : ℝ}
    (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖heatConvolutionHessian f t x‖ ≤
      (2*(4*t)⁻¹+4*((4*t)⁻¹)^2*(‖x‖+R)^2)*heatConvolution f t x := by
  rw [heatConvolutionHessian, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < heatNormalization (E := E) t from Real.exp_pos _)]
  calc
    _ ≤ heatNormalization (E := E) t *
        ((2*(4*t)⁻¹+4*((4*t)⁻¹)^2*(‖x‖+R)^2)*gaussianConvolution (4*t)⁻¹ f x) :=
      mul_le_mul_of_nonneg_left (gaussianConvolutionHessian_norm_le_of_support_bound
        hf hf0 hsupport (by positivity) x) (Real.exp_pos _).le
    _ = _ := by unfold heatConvolution; ring

theorem convolutionLogHeatFlow_gradient_norm_le {f : E → ℝ}
    (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) (hmass : 0 < ∫ z, f z) {R : ℝ}
    (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖(convolutionLogHeatFlow hf hf0 hmass).gradient t x‖ ≤ 2*(4*t)⁻¹*(‖x‖+R) :=
  norm_inv_smul_le_of_norm_le_mul (heatConvolution_pos hf hf0 hmass ht x)
    (heatConvolutionGradient_norm_le_of_support_bound hf hf0 hsupport ht x)

theorem convolutionLogHeatFlow_hessian_norm_le {f : E → ℝ}
    (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) (hmass : 0 < ∫ z, f z) {R : ℝ}
    (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖(convolutionLogHeatFlow hf hf0 hmass).hessian t x‖ ≤
      2*(4*t)⁻¹ + 8*((4*t)⁻¹)^2*(‖x‖+R)^2 := by
  have h := logarithmicHessian_norm_le (heatConvolution_pos hf hf0 hmass ht x)
    (heatConvolutionGradient_norm_le_of_support_bound hf hf0 hsupport ht x)
    (heatConvolutionHessian_norm_le_of_support_bound hf hf0 hsupport ht x)
  calc
    _ ≤ (2*(4*t)⁻¹+4*((4*t)⁻¹)^2*(‖x‖+R)^2) + (2*(4*t)⁻¹*(‖x‖+R))^2 := h
    _ = _ := by ring

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.ConvolutionTails

/-! # Gaussian tails for the geometric product of heat convolutions -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def convolutionLogAmplitude (f : E → ℝ) (R t : ℝ) : ℝ :=
  -((Module.finrank ℝ E : ℝ)/2)*Real.log (4*Real.pi*t) + Real.log (∫ z, f z) + (4*t)⁻¹*R^2

theorem convolutionLogHeatFlow_logValue_le {f : E → ℝ}
    (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) (hmass : 0 < ∫ z, f z) {R : ℝ}
    (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (x : E) :
    (convolutionLogHeatFlow hf hf0 hmass).logValue t x ≤
      convolutionLogAmplitude f R t - ((4*t)⁻¹/2)*‖x‖^2 := by
  have hupper : heatConvolution f t x ≤
      Real.exp (convolutionLogAmplitude f R t - ((4*t)⁻¹/2)*‖x‖^2) := by
    calc
      _ ≤ heatNormalization (E := E) t * ((∫ z, f z)*
          (Real.exp ((4*t)⁻¹*R^2)*Real.exp (-((4*t)⁻¹/2)*‖x‖^2))) :=
        mul_le_mul_of_nonneg_left (gaussianConvolution_le_of_support_bound hf hf0 hsupport
          (by positivity : 0 < (4*t)⁻¹) x) (Real.exp_pos _).le
      _ = _ := by
        simp only [convolutionLogAmplitude, heatNormalization, sub_eq_add_neg, Real.exp_add,
          Real.exp_log hmass, neg_mul]
        ring
  have hlog := Real.log_le_log (heatConvolution_pos hf hf0 hmass ht x) hupper
  change Real.log (heatConvolution f t x) ≤ _
  simpa only [Real.log_exp] using hlog

end GeometricBrascampLieb

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
  (D : Datum ι E F) (U : ∀ i, LogHeatFlow (F i))

theorem heatProduct_le_of_logValue_le (t : ℝ) (a : ι → ℝ) (b : ℝ)
    (hlog : ∀ i y, (U i).logValue t y ≤ a i-b*‖y‖^2) (x : E) :
    D.heatProduct U t x ≤ Real.exp (∑ i, D.weight i*a i)*Real.exp (-b*‖x‖^2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ i, D.weight i*(a i-b*‖D.map i x‖^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlog i _) (D.weight_nonneg i)
    _ = (∑ i, D.weight i*a i) - b*(∑ i, D.weight i*‖D.map i x‖^2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [D.sum_weight_norm_sq]; ring

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.RescaledConvolution

/-!
# A fixed-width representation of the large-time heat profile

The parameter is the reciprocal spatial scale. At parameter zero the initial
datum contributes only its mass. Continuity follows from domination by `‖f‖`.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def rescaledConvolution (f : E → ℝ) (e : ℝ) (x : E) : ℝ :=
  ∫ z, f z*Real.exp (-(1/4 : ℝ)*‖x-e • z‖^2)

def rescaledHeat (f : E → ℝ) (e : ℝ) (x : E) : ℝ :=
  heatNormalization (E := E) 1*rescaledConvolution f e x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rescaledConvolution_integrand_norm_le (f : E → ℝ) (e : ℝ) (x z : E) :
    ‖f z*Real.exp (-(1/4 : ℝ)*‖x-e • z‖^2)‖ ≤ ‖f z‖ := by
  rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  have hk : Real.exp (-(1/4 : ℝ)*‖x-e • z‖^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x-e • z‖])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hk (norm_nonneg (f z))

theorem rescaledConvolution_integrand_integrable {f : E → ℝ} (hf : Integrable f)
    (e : ℝ) (x : E) : Integrable (fun z => f z*Real.exp (-(1/4 : ℝ)*‖x-e • z‖^2)) := by
  have hc : Continuous (fun z : E => Real.exp (-(1/4 : ℝ)*‖x-e • z‖^2)) := by fun_prop
  exact hf.norm.mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Eventually.of_forall (rescaledConvolution_integrand_norm_le f e x))

theorem rescaledConvolution_continuous {f : E → ℝ} (hf : Integrable f) :
    Continuous (fun p : ℝ × E => rescaledConvolution f p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply continuousAt_of_dominated (bound := fun z => ‖f z‖)
  · exact Eventually.of_forall fun q =>
      (rescaledConvolution_integrand_integrable hf q.1 q.2).aestronglyMeasurable
  · exact Eventually.of_forall fun q =>
      Eventually.of_forall (rescaledConvolution_integrand_norm_le f q.1 q.2)
  · exact hf.norm
  · exact Eventually.of_forall fun z => by fun_prop

theorem rescaledHeat_continuous {f : E → ℝ} (hf : Integrable f) :
    Continuous (fun p : ℝ × E => rescaledHeat f p.1 p.2) :=
  continuous_const.mul (rescaledConvolution_continuous hf)

theorem rescaledConvolution_pos {f : E → ℝ} (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z)
    (hmass : 0 < ∫ z, f z) (e : ℝ) (x : E) : 0 < rescaledConvolution f e x := by
  have hs : Function.support (fun z => f z*Real.exp (-(1/4 : ℝ)*‖x-e • z‖^2)) = Function.support f := by
    ext z
    simp only [Function.mem_support, mul_ne_zero_iff]
    exact ⟨And.left, fun hz => ⟨hz, (Real.exp_pos _).ne'⟩⟩
  rw [rescaledConvolution, integral_pos_iff_support_of_nonneg
    (fun z => mul_nonneg (hf0 z) (Real.exp_pos _).le)
    (rescaledConvolution_integrand_integrable hf e x), hs]
  exact (integral_pos_iff_support_of_nonneg hf0 hf).mp hmass

theorem rescaledHeat_pos {f : E → ℝ} (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z)
    (hmass : 0 < ∫ z, f z) (e : ℝ) (x : E) : 0 < rescaledHeat f e x :=
  mul_pos (Real.exp_pos _) (rescaledConvolution_pos hf hf0 hmass e x)

theorem rescaledHeat_zero (f : E → ℝ) (x : E) :
    rescaledHeat f 0 x = heatNormalization (E := E) 1*(∫ z, f z)*Real.exp (-(1/4 : ℝ)*‖x‖^2) := by
  simp only [rescaledHeat, rescaledConvolution, zero_smul, sub_zero, integral_mul_const]
  ring

theorem rescaledHeat_log_zero {f : E → ℝ} (hmass : 0 < ∫ z, f z) (x : E) :
    Real.log (rescaledHeat f 0 x) =
      -((Module.finrank ℝ E : ℝ)/2)*Real.log (4*Real.pi) + Real.log (∫ z, f z) - (1/4 : ℝ)*‖x‖^2 := by
  rw [rescaledHeat_zero, heatNormalization,
    Real.log_mul (mul_pos (Real.exp_pos _) hmass).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' hmass.ne']
  simp only [mul_one, Real.log_exp]
  ring

theorem rescaledHeat_log_le {f : E → ℝ} (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z)
    (hmass : 0 < ∫ z, f z) {R : ℝ} (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R)
    {e : ℝ} (he : |e| ≤ 1) (x : E) :
    Real.log (rescaledHeat f e x) ≤ convolutionLogAmplitude f R 1 - (1/8 : ℝ)*‖x‖^2 := by
  have hg : rescaledConvolution f e x ≤
      (∫ z, f z)*(Real.exp ((1/4 : ℝ)*R^2)*Real.exp (-(1/8 : ℝ)*‖x‖^2)) := by
    rw [rescaledConvolution, ← integral_mul_const]
    apply integral_mono (rescaledConvolution_integrand_integrable hf e x) (hf.mul_const _)
    intro z
    by_cases hz : f z = 0
    · simp only [hz, zero_mul, le_refl]
    · have hcentre : ‖e • z‖ ≤ R := by
        rw [norm_smul, Real.norm_eq_abs]
        calc
          |e| * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right he (norm_nonneg z)
          _ = ‖z‖ := one_mul _
          _ ≤ R := hsupport z hz
      have h := gaussian_shift_le_uniform x (e • z) hcentre (by norm_num : 0 ≤ (1/4 : ℝ))
      norm_num only [show (1/4 : ℝ)/2 = 1/8 by norm_num] at h
      exact mul_le_mul_of_nonneg_left h (hf0 z)
  have hu : rescaledHeat f e x ≤ Real.exp (convolutionLogAmplitude f R 1 - (1/8 : ℝ)*‖x‖^2) := by
    calc
      _ ≤ heatNormalization (E := E) 1*((∫ z, f z)*
          (Real.exp ((1/4 : ℝ)*R^2)*Real.exp (-(1/8 : ℝ)*‖x‖^2))) :=
        mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le
      _ = _ := by
        simp only [convolutionLogAmplitude, heatNormalization, mul_one,
          sub_eq_add_neg, Real.exp_add, Real.exp_log hmass, neg_mul]
        norm_num
        ring
  simpa only [Real.log_exp] using Real.log_le_log (rescaledHeat_pos hf hf0 hmass e x) hu

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.ConvolutionGrowth

/-! # A common continuous quadratic growth coefficient -/

noncomputable section

namespace GeometricBrascampLieb

def convolutionGrowthCoefficient (R t : ℝ) : ℝ :=
  2*(4*t)⁻¹ + 16*((4*t)⁻¹)^2*(1+R^2)

theorem convolutionGrowthCoefficient_nonneg (R : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ convolutionGrowthCoefficient R t := by unfold convolutionGrowthCoefficient; positivity

theorem shifted_sq_le (r R : ℝ) : (r+R)^2 ≤ 2*(1+R^2)*(1+r^2) := by
  nlinarith [sq_nonneg (r-R), mul_nonneg (sq_nonneg R) (sq_nonneg r)]

theorem linear_sq_le_convolutionGrowth (r R : ℝ) {t : ℝ} (ht : 0 < t) :
    (2*(4*t)⁻¹*(r+R))^2 ≤ convolutionGrowthCoefficient R t*(1+r^2) := by
  have hb : 0 ≤ (4*t)⁻¹ := by positivity
  have hs := mul_le_mul_of_nonneg_left (shifted_sq_le r R)
    (by positivity : 0 ≤ 4*((4*t)⁻¹)^2)
  have hp : 0 ≤ (2*(4*t)⁻¹+8*((4*t)⁻¹)^2*(1+R^2))*(1+r^2) := by positivity
  dsimp [convolutionGrowthCoefficient]
  nlinarith

theorem shifted_quadratic_le_convolutionGrowth (r R : ℝ) {t : ℝ} (ht : 0 < t) :
    2*(4*t)⁻¹+8*((4*t)⁻¹)^2*(r+R)^2 ≤ convolutionGrowthCoefficient R t*(1+r^2) := by
  have hb : 0 ≤ (4*t)⁻¹ := by positivity
  have hs := mul_le_mul_of_nonneg_left (shifted_sq_le r R)
    (by positivity : 0 ≤ 8*((4*t)⁻¹)^2)
  have hp : 0 ≤ (4*t)⁻¹*r^2 := mul_nonneg hb (sq_nonneg r)
  dsimp [convolutionGrowthCoefficient]
  nlinarith

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem convolutionLogHeatFlow_gradient_sq_le {f : E → ℝ}
    (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) (hmass : 0 < ∫ z, f z) {R : ℝ}
    (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖(convolutionLogHeatFlow hf hf0 hmass).gradient t x‖^2 ≤
      convolutionGrowthCoefficient R t*(1+‖x‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _)
    (convolutionLogHeatFlow_gradient_norm_le hf hf0 hmass hsupport ht x) 2).trans
    (linear_sq_le_convolutionGrowth ‖x‖ R ht)

theorem convolutionLogHeatFlow_hessian_le_growth {f : E → ℝ}
    (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) (hmass : 0 < ∫ z, f z) {R : ℝ}
    (hsupport : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖(convolutionLogHeatFlow hf hf0 hmass).hessian t x‖ ≤
      convolutionGrowthCoefficient R t*(1+‖x‖^2) :=
  (convolutionLogHeatFlow_hessian_norm_le hf hf0 hmass hsupport ht x).trans
    (shifted_quadratic_le_convolutionGrowth ‖x‖ R ht)

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.ConvolutionRegularity

/-! # Continuity of the Hessian of logarithmic Gaussian regularization -/

noncomputable section
open MeasureTheory Set

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussianConvolutionHessian_continuous {f : E → ℝ} (hf : Integrable f)
    {b : ℝ} (hb : 0 < b) : Continuous (gaussianConvolutionHessian b f) := by
  have hbound : BddAbove (range fun x : E => ‖gaussianKernelHessian b x‖) := by
    refine ⟨2*b+4*b^2*(1+2/(b/2)^2), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact gaussianKernelHessian_norm_le hb x
  exact hbound.continuous_convolution_right_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hf (gaussianKernelHessian_continuous b)

theorem convolutionLogHeatFlow_hessian_continuous {f : E → ℝ}
    (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) (hmass : 0 < ∫ z, f z)
    {t : ℝ} (ht : 0 < t) : Continuous ((convolutionLogHeatFlow hf hf0 hmass).hessian t) := by
  have hu : Continuous (fun x => (heatConvolution f t x)⁻¹) :=
    (heatConvolution_continuous hf ht).inv₀ (fun x => (heatConvolution_pos hf hf0 hmass ht x).ne')
  have hg : Continuous (heatConvolutionGradient f t) :=
    continuous_iff_continuousAt.mpr fun x => (heatConvolutionGradient_hasFDerivAt hf ht x).continuousAt
  have hH : Continuous (heatConvolutionHessian f t) := by
    change Continuous (fun x => heatNormalization (E := E) t • gaussianConvolutionHessian (4*t)⁻¹ f x)
    exact (continuous_const : Continuous (fun _ : E => heatNormalization (E := E) t)).smul
      (gaussianConvolutionHessian_continuous hf (by positivity : 0 < (4*t)⁻¹))
  have hr : Continuous (fun x => (innerSL ℝ (heatConvolutionGradient f t x)).smulRight
      (heatConvolutionGradient f t x)) :=
    ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp ((innerSL ℝ).continuous.comp hg)).clm_apply hg
  exact (hu.smul hH).sub ((hu.pow 2).smul hr)

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.GaussianFlow

/-!
# Explicit Gaussian logarithmic heat flows

This is an actual family of heat solutions, for arbitrary centers and
normalization constants, in every finite-dimensional real inner product space.
It checks the sign and diffusion normalization used by the abstract calculus.
-/

noncomputable section

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.GaussianGeometry

/-!
# Completing the square for geometric Gaussian products

The common heat scale is preserved by geometric BL data; arbitrary centers
contribute exactly the nonnegative quadratic defect.
-/

noncomputable section
open scoped BigOperators

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] (D : Datum ι E F)

variable [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.GaussianDomination

/-!
# Local uniform Gaussian domination

Continuous coefficients and a strictly positive Gaussian decay rate give one
integrable majorant on a neighborhood of every positive time.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace GeometricBrascampLieb

theorem abs_quadratic_mul_gaussian_le (A P R b r : ℝ) :
    |A * (P + R * r ^ 2) * Real.exp (-b * r ^ 2)| ≤
      (|A| * (|P| + |R|)) * (1 + r ^ 2) * Real.exp (-b * r ^ 2) := by
  have hp : |P + R * r ^ 2| ≤ (|P| + |R|) * (1 + r ^ 2) := by
    calc
      _ ≤ |P| + |R| * r ^ 2 := by
        have hr : |R * r ^ 2| = |R| * r ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        rw [← hr]
        exact abs_add_le P (R * r ^ 2)
      _ ≤ _ := by nlinarith [abs_nonneg P, abs_nonneg R, mul_nonneg (abs_nonneg P) (sq_nonneg r)]
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (|A| * ((|P| + |R|) * (1 + r ^ 2))) * Real.exp (-b * r ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (abs_nonneg A)) (Real.exp_pos _).le
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_quadratic_mul_gaussian (z : E) (A P R : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => A * (P + R * ‖x - z‖ ^ 2) * Real.exp (-b * ‖x - z‖ ^ 2)) := by
  apply integrable_of_polynomial_gaussian_bound (by fun_prop) z 2 (|A| * (|P| + |R|)) hb
  intro x
  exact abs_quadratic_mul_gaussian_le A P R b ‖x - z‖

/-- A local time-independent integrable bound for Gaussian quadratic expressions. -/
theorem exists_local_quadratic_gaussian_bound
    (z : E) {A b P R : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hb : 0 < b t)
    (hA : ContinuousAt A t) (hbcont : ContinuousAt b t)
    (hP : ContinuousAt P t) (hR : ContinuousAt R t) :
    ∃ V ∈ 𝓝 t, V ⊆ Ioi 0 ∧ ∃ g : E → ℝ, Integrable g ∧
      ∀ s ∈ V, ∀ x,
        ‖A s * (P s + R s * ‖x - z‖ ^ 2) * Real.exp (-b s * ‖x - z‖ ^ 2)‖ ≤ g x := by
  let M : ℝ → ℝ := fun s => |A s| * (|P s| + |R s|)
  let C := M t + 1
  have hM : ContinuousAt M t := hA.abs.mul (hP.abs.add hR.abs)
  have hC : 0 ≤ C := by dsimp [C, M]; positivity
  have hMC : ∀ᶠ s in 𝓝 t, M s < C :=
    hM.eventually_lt continuousAt_const (by dsimp [C]; linarith)
  have hbb : ∀ᶠ s in 𝓝 t, b t / 2 < b s :=
    continuousAt_const.eventually_lt hbcont (by linarith)
  let V := {s : ℝ | 0 < s ∧ M s < C ∧ b t / 2 < b s}
  have hV : V ∈ 𝓝 t := by
    filter_upwards [Ioi_mem_nhds ht, hMC, hbb] with s hs hms hbs
    exact ⟨hs, hms, hbs⟩
  let g : E → ℝ := fun x => C * (1 + ‖x - z‖ ^ 2) * Real.exp (-(b t / 2) * ‖x - z‖ ^ 2)
  refine ⟨V, hV, (fun _ hs => hs.1), g, ?_, ?_⟩
  · have hg := integrable_quadratic_mul_gaussian z C 1 1 (half_pos hb)
    simpa only [one_mul] using hg
  · intro s hs x
    have hr : 0 ≤ 1 + ‖x - z‖ ^ 2 := by positivity
    have he : Real.exp (-b s * ‖x - z‖ ^ 2) ≤ Real.exp (-(b t / 2) * ‖x - z‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg hs.2.2.le) (sq_nonneg _)
    calc
      _ ≤ M s * (1 + ‖x - z‖ ^ 2) * Real.exp (-b s * ‖x - z‖ ^ 2) :=
        abs_quadratic_mul_gaussian_le (A s) (P s) (R s) (b s) ‖x - z‖
      _ ≤ C * (1 + ‖x - z‖ ^ 2) * Real.exp (-b s * ‖x - z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2.1.le hr) (Real.exp_pos _).le
      _ ≤ g x := mul_le_mul_of_nonneg_left he (mul_nonneg hC hr)

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.Integration

/-!
# Integration tools for heat-flow monotonicity

Cancellation of spatial derivatives uses Fubini and the fundamental theorem
on the full real line. All integrability assumptions are explicit.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace GeometricBrascampLieb

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- A derivative in one spatial coordinate has zero integral when the
function and that derivative are integrable on the product space. -/
theorem integral_coordinate_derivative_eq_zero
    {f g : ℝ × X → ℝ}
    (hf : Integrable f (volume.prod μ)) (hg : Integrable g (volume.prod μ))
    (hderiv : ∀ y x, HasDerivAt (fun s => f (s, y)) (g (x, y)) x) :
    ∫ p, g p ∂(volume.prod μ) = 0 := by
  rw [integral_prod_symm g hg]
  have hz : ∀ᵐ y ∂μ, ∫ x, g (x, y) = 0 := by
    filter_upwards [hf.prod_left_ae, hg.prod_left_ae] with y hyf hyg
    exact integral_eq_zero_of_hasDerivAt_of_integrable (hderiv y) hyg hyf
  rw [integral_congr_ae hz, integral_zero]

/-- Transfer coordinate cancellation through a volume-preserving coordinate chart. -/
theorem integral_derivative_eq_zero_of_coordinates
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (e : Y ≃ᵐ ℝ × X) (he : MeasurePreserving e ν (volume.prod μ))
    {f g : Y → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hderiv : ∀ y x, HasDerivAt (fun s => f (e.symm (s, y))) (g (e.symm (x, y))) x) :
    ∫ p, g p ∂ν = 0 := by
  rw [← he.symm.integral_comp']
  apply integral_coordinate_derivative_eq_zero (f := fun p => f (e.symm p))
  · exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  · exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
  · exact hderiv

omit [SigmaFinite μ] in
/-- The elementary integration step in the heat-flow argument. It is enough
to dominate the actual time derivative locally and prove that its integral is
nonnegative. No assumption about monotonicity is used. -/
theorem monotoneOn_integral_of_local_derivative
    {u du : ℝ → X → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (hIo : IsOpen I)
    (hint : ∀ t ∈ I, Integrable (u t) μ)
    (hdu : ∀ t ∈ I, AEStronglyMeasurable (du t) μ)
    (hderiv : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => u s x) (du t x) t)
    (hdom : ∀ t ∈ I, ∃ V ∈ 𝓝 t, V ⊆ I ∧ ∃ b : X → ℝ,
      Integrable b μ ∧ ∀ s ∈ V, ∀ x, ‖du s x‖ ≤ b x)
    (hpos : ∀ t ∈ I, 0 ≤ ∫ x, du t x ∂μ) :
    MonotoneOn (fun t => ∫ x, u t x ∂μ) I := by
  have hd : ∀ t ∈ I, HasDerivAt (fun s => ∫ x, u s x ∂μ) (∫ x, du t x ∂μ) t := by
    intro t ht
    obtain ⟨V, hV, hVI, b, hb, hbound⟩ := hdom t ht
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV
      (Filter.Eventually.mono (hIo.mem_nhds ht) (fun s hs => (hint s hs).aestronglyMeasurable))
      (hint t ht) (hdu t ht) _ hb _).2
    · exact Filter.Eventually.of_forall fun x s hs => hbound s hs x
    · exact Filter.Eventually.of_forall fun x s hs => hderiv s (hVI hs) x
  apply monotoneOn_of_hasDerivWithinAt_nonneg hI
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).hasDerivWithinAt
  · exact fun t ht => hpos t (interior_subset ht)

end GeometricBrascampLieb

-- Source module: GeometricBrascampLieb.Divergence

/-!
# Cancellation of integrable divergences

The proof reduces each component to the real-line fundamental theorem through
volume-preserving orthonormal coordinates. No divergence theorem is assumed.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_partial_derivative_eq_zero [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin (n + 1) → ℝ)) {ν : Measure E}
    (he : MeasurePreserving e ν volume) (i : Fin (n + 1))
    {f : E → ℝ} {df : E → E →L[ℝ] ℝ}
    (hf : Integrable f ν)
    (hg : Integrable (fun x => df x (e.symm (Pi.single i 1))) ν)
    (hd : ∀ x, HasFDerivAt f (df x) x) :
    ∫ x, df x (e.symm (Pi.single i 1)) ∂ν = 0 := by
  let c := e.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  have hc : MeasurePreserving c ν (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).comp he
  apply integral_derivative_eq_zero_of_coordinates c hc hf hg
  intro y x
  have hi : HasDerivAt (fun s : ℝ => (i.insertNth s y : Fin (n + 1) → ℝ))
      (Pi.single i (1 : ℝ)) x := by
    have heq : Function.update (i.insertNth 0 y : Fin (n + 1) → ℝ) i =
        (fun s : ℝ => i.insertNth s y) :=
      funext fun s => Fin.update_insertNth (α := fun _ : Fin (n + 1) => ℝ) i 0 s y
    rw [← heq]
    exact hasDerivAt_update (i.insertNth 0 y) i x
  have hp := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hi
  exact (hd (c.symm (x, y))).comp_hasDerivAt x hp

section InnerProduct

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- All of the analytic conditions needed to cancel a divergence are explicit:
the vector field and its diagonal directional derivatives are integrable. -/
theorem integral_trace_derivative_eq_zero {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    {V : E → E} {dV : E → E →L[ℝ] E}
    (hV : Integrable V)
    (hdV : ∀ i, Integrable (fun x => inner ℝ (b i) (dV x (b i))))
    (hd : ∀ x, HasFDerivAt V (dV x) x) :
    ∫ x, LinearMap.trace ℝ E (dV x).toLinearMap = 0 := by
  classical
  simp_rw [LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe]
  rw [integral_finsetSum Finset.univ (fun i _ => hdV i)]
  cases n with
  | zero => simp
  | succ n =>
    apply Finset.sum_eq_zero
    intro i _
    let e : E ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      b.repr.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ _)
    have he : MeasurePreserving e volume volume :=
      (PiLp.volume_preserving_ofLp _).comp b.measurePreserving_repr
    have hb : e.symm (Pi.single i 1) = b i := b.repr_symm_single i
    have hi := integral_partial_derivative_eq_zero e he i
      (f := fun x => inner ℝ (b i) (V x))
      (df := fun x => (innerSL ℝ (b i)).comp (dV x))
    suffices hz : ∫ x, ((innerSL ℝ (b i)).comp (dV x)) (e.symm (Pi.single i 1)) = 0 by
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hb] using hz
    apply hi
    · exact (innerSL ℝ (b i)).integrable_comp hV
    · simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hb] using hdV i
    · intro x
      exact (innerSL ℝ (b i)).hasFDerivAt.comp x (hd x)

end InnerProduct
end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.Monotonicity

/-!
# Geometric heat-flow monotonicity

This module proves monotonicity from the logarithmic heat equation and explicit
integrability and domination conditions. These conditions still have to be
established for Gaussian regularizations of initial data.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  (D : Datum ι E F) (U : ∀ i, LogHeatFlow (F i))

/-- Analytic bounds for a heat flow. Neither monotonicity nor a BL inequality
is a field of this structure. -/
structure HeatIntegrability : Prop where
  product_integrable : ∀ t, 0 < t → Integrable (D.heatProduct U t)
  time_integrable : ∀ t, 0 < t →
    Integrable (fun x => D.heatProduct U t x * D.timeRate U t x)
  flux_integrable : ∀ t, 0 < t → Integrable (D.flux U t)
  fluxDerivative_integrable : ∀ t, 0 < t → Integrable (D.fluxDerivative U t)
  local_time_bound : ∀ t, 0 < t → ∃ V ∈ 𝓝 t, V ⊆ Ioi 0 ∧ ∃ b : E → ℝ,
    Integrable b ∧ ∀ s ∈ V, ∀ x, ‖D.heatProduct U s x * D.timeRate U s x‖ ≤ b x

variable (H : D.HeatIntegrability U)
include H

theorem integral_time_derivative_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ ∫ x, D.heatProduct U t x * D.timeRate U t x := by
  let b := stdOrthonormalBasis ℝ E
  have hi : ∀ i, Integrable (fun x => inner ℝ (b i) (D.fluxDerivative U t x (b i))) := by
    intro i
    exact (innerSL ℝ (b i)).integrable_comp
      ((H.fluxDerivative_integrable t ht).apply_continuousLinearMap (b i))
  have hz := integral_trace_derivative_eq_zero b (H.flux_integrable t ht) hi
    (D.flux_hasFDerivAt U ht)
  have htr : Integrable (fun x => LinearMap.trace ℝ E (D.fluxDerivative U t x).toLinearMap) := by
    simp_rw [LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe]
    exact integrable_finsetSum _ (fun i _ => hi i)
  have hle := integral_mono htr (H.time_integrable t ht)
    (D.divergence_le_time_derivative U t)
  rwa [hz] at hle

/-- The geometric BL heat functional is nondecreasing on positive times. -/
theorem heat_integral_monotoneOn :
    MonotoneOn (fun t => ∫ x, D.heatProduct U t x) (Ioi 0) := by
  apply monotoneOn_integral_of_local_derivative (convex_Ioi 0) isOpen_Ioi
    H.product_integrable
    (fun t ht => (H.time_integrable t ht).aestronglyMeasurable)
    (fun t ht => D.heatProduct_hasDerivAt U ht)
    H.local_time_bound
  exact fun t ht => D.integral_time_derivative_nonneg U H ht

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.GaussianIntegrability

/-!
# Verified analytic conditions for geometric Gaussian heat flows

All fields of `HeatIntegrability` are proved here for arbitrary centers and
normalizations at a common heat scale.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  (D : Datum ι E F)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_fluxDerivative_le (U : ∀ i, LogHeatFlow (F i)) (t : ℝ) (x : E) :
    ‖D.fluxDerivative U t x‖ ≤ D.heatProduct U t x *
      (‖D.score U t x‖ ^ 2 + ‖D.scoreDerivative U t x‖) := by
  have h := norm_add_le
    ((D.heatProduct U t x • innerSL ℝ (D.score U t x)).smulRight (D.score U t x))
    (D.heatProduct U t x • D.scoreDerivative U t x)
  simp only [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (D.heatProduct_pos U t x), innerSL_apply_norm] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.HeatRegularity

/-! # Continuous trace and spatial regularity of the heat functional -/

noncomputable section
open scoped BigOperators

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (stdOrthonormalBasis ℝ E i)).comp
    (ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E i))

theorem operatorTrace_apply (A : E →L[ℝ] E) :
    operatorTrace A = LinearMap.trace ℝ E A.toLinearMap := by
  simpa only [operatorTrace, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply, ContinuousLinearMap.coe_coe] using
    (LinearMap.trace_eq_sum_inner A.toLinearMap (stdOrthonormalBasis ℝ E)).symm

theorem norm_trace_le (A : E →L[ℝ] E) :
    ‖LinearMap.trace ℝ E A.toLinearMap‖ ≤ ‖operatorTrace (E := E)‖*‖A‖ := by
  rw [← operatorTrace_apply]
  exact ContinuousLinearMap.le_opNorm _ _

namespace Datum

variable {ι : Type*} {F : ι → Type*} [Fintype ι] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
  (D : Datum ι E F) (U : ∀ i, LogHeatFlow (F i))

omit [FiniteDimensional ℝ E] in
theorem heatProduct_continuous {t : ℝ} (ht : 0 < t) : Continuous (D.heatProduct U t) :=
  continuous_iff_continuousAt.mpr fun x => (D.heatProduct_hasFDerivAt U ht x).continuousAt

omit [FiniteDimensional ℝ E] in
theorem score_continuous {t : ℝ} (ht : 0 < t) : Continuous (D.score U t) :=
  continuous_iff_continuousAt.mpr fun x => (D.score_hasFDerivAt U ht x).continuousAt

omit [FiniteDimensional ℝ E] in
theorem scoreDerivative_continuous (t : ℝ) (hH : ∀ i, Continuous ((U i).hessian t)) :
    Continuous (D.scoreDerivative U t) := by
  change Continuous (fun x => ∑ i, D.weight i • (D.map i).adjoint.comp (((U i).hessian t (D.map i x)).comp (D.map i)))
  apply continuous_finsetSum
  intro i _
  exact (continuous_const : Continuous (fun _ : E => D.weight i)).smul ((((hH i).comp (D.map i).continuous).clm_comp_const
    (D.map i)).const_clm_comp (D.map i).adjoint)

omit [FiniteDimensional ℝ E] in
theorem timeRate_continuous {t : ℝ} (ht : 0 < t) (hH : ∀ i, Continuous ((U i).hessian t)) :
    Continuous (D.timeRate U t) := by
  change Continuous (fun x => ∑ i, D.weight i * (LinearMap.trace ℝ (F i) ((U i).hessian t (D.map i x)).toLinearMap + ‖(U i).gradient t (D.map i x)‖^2))
  apply continuous_finsetSum
  intro i _
  have hg : Continuous ((U i).gradient t) :=
    continuous_iff_continuousAt.mpr fun y => ((U i).gradient_deriv t ht y).continuousAt
  have htr := (operatorTrace (E := F i)).continuous.comp ((hH i).comp (D.map i).continuous)
  change Continuous (fun x => operatorTrace ((U i).hessian t (D.map i x))) at htr
  simp_rw [operatorTrace_apply] at htr
  exact continuous_const.mul (htr.add (((hg.comp (D.map i).continuous).norm).pow 2))

omit [FiniteDimensional ℝ E] in
theorem fluxDerivative_continuous {t : ℝ} (ht : 0 < t) (hH : ∀ i, Continuous ((U i).hessian t)) :
    Continuous (D.fluxDerivative U t) := by
  have hQ := D.heatProduct_continuous U ht
  have hS := D.score_continuous U ht
  have hT := ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
    (hQ.smul ((innerSL ℝ).continuous.comp hS))).clm_apply hS
  exact hT.add (hQ.smul (D.scoreDerivative_continuous U t hH))

end Datum
end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.GeometricGrowth

/-! # Geometric maps transport quadratic growth bounds -/

noncomputable section
open scoped BigOperators

namespace GeometricBrascampLieb.Datum

theorem norm_add_sq_le (a r : ℝ) : ‖a+r^2‖ ≤ ‖a‖+r^2 := by
  calc
    _ ≤ ‖a‖+‖r^2‖ := norm_add_le _ _
    _ = _ := by rw [Real.norm_eq_abs (r^2), abs_of_nonneg (sq_nonneg r)]

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] (D : Datum ι E F)

theorem norm_adjoint_apply (i : ι) (v : F i) : ‖(D.map i).adjoint v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (D.adjoint_norm_sq i v)

theorem norm_map_apply_le (i : ι) (x : E) : ‖D.map i x‖ ≤ ‖x‖ := by
  have h := real_inner_le_norm x ((D.map i).adjoint (D.map i x))
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, D.norm_adjoint_apply] at h
  by_cases hz : ‖D.map i x‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · have hp : 0 < ‖D.map i x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) hp

theorem norm_lift_le (i : ι) (H : F i →L[ℝ] F i) :
    ‖(D.map i).adjoint.comp (H.comp (D.map i))‖ ≤ ‖H‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H)
  intro x
  simp only [ContinuousLinearMap.comp_apply, D.norm_adjoint_apply]
  exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.norm_map_apply_le i x) (norm_nonneg H))

variable [∀ i, FiniteDimensional ℝ (F i)]

def growthCoefficient (a : ι → ℝ) : ℝ :=
  ∑ i, D.weight i * (1+‖operatorTrace (E := F i)‖) * a i

theorem growthCoefficient_nonneg {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ D.growthCoefficient a := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (D.weight_nonneg i) (by positivity)) (ha i)

theorem weighted_growth_le {a v : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (r : ℝ)
    (hv : ∀ i, v i ≤ a i*(1+r^2)) :
    ∑ i, D.weight i*v i ≤ D.growthCoefficient a*(1+r^2) := by
  rw [growthCoefficient, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ D.weight i * (a i*(1+r^2)) := mul_le_mul_of_nonneg_left (hv i) (D.weight_nonneg i)
    _ ≤ D.weight i * ((1+‖operatorTrace (E := F i)‖)*a i*(1+r^2)) := by
      apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg i)
      nlinarith [mul_nonneg (norm_nonneg (operatorTrace (E := F i)))
        (mul_nonneg (ha i) (show 0 ≤ 1+r^2 by positivity))]
    _ = _ := by ring

variable (U : ∀ i, LogHeatFlow (F i))

theorem score_sq_le_of_growth (t : ℝ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hg : ∀ i y, ‖(U i).gradient t y‖^2 ≤ a i*(1+‖y‖^2)) (x : E) :
    ‖D.score U t x‖^2 ≤ D.growthCoefficient a*(1+‖x‖^2) := by
  apply (D.synthesis_norm_sq_le _).trans (D.weighted_growth_le ha ‖x‖ _)
  intro i
  apply (hg i (D.map i x)).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (pow_le_pow_left₀ (norm_nonneg _) (D.norm_map_apply_le i x) 2)) (ha i)

theorem scoreDerivative_le_of_growth (t : ℝ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hH : ∀ i y, ‖(U i).hessian t y‖ ≤ a i*(1+‖y‖^2)) (x : E) :
    ‖D.scoreDerivative U t x‖ ≤ D.growthCoefficient a*(1+‖x‖^2) := by
  apply (norm_sum_le _ _).trans
  have hl : ∑ i, ‖D.weight i • (D.map i).adjoint.comp (((U i).hessian t (D.map i x)).comp (D.map i))‖ ≤
      ∑ i, D.weight i*‖(U i).hessian t (D.map i x)‖ := by
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (D.weight_nonneg i)]
    exact mul_le_mul_of_nonneg_left (D.norm_lift_le i _) (D.weight_nonneg i)
  apply hl.trans (D.weighted_growth_le ha ‖x‖ _)
  intro i
  apply (hH i (D.map i x)).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (pow_le_pow_left₀ (norm_nonneg _) (D.norm_map_apply_le i x) 2)) (ha i)

theorem timeRate_le_of_growth (t : ℝ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hg : ∀ i y, ‖(U i).gradient t y‖^2 ≤ a i*(1+‖y‖^2))
    (hH : ∀ i y, ‖(U i).hessian t y‖ ≤ a i*(1+‖y‖^2)) (x : E) :
    ‖D.timeRate U t x‖ ≤ D.growthCoefficient a*(1+‖x‖^2) := by
  apply (norm_sum_le _ _).trans
  rw [growthCoefficient, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, Real.norm_eq_abs (D.weight i), abs_of_nonneg (D.weight_nonneg i)]
  have hm : a i*(1+‖D.map i x‖^2) ≤ a i*(1+‖x‖^2) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (pow_le_pow_left₀ (norm_nonneg _) (D.norm_map_apply_le i x) 2)) (ha i)
  have hgrad := (hg i (D.map i x)).trans hm
  have hhess := (hH i (D.map i x)).trans hm
  calc
    _ ≤ D.weight i*(‖LinearMap.trace ℝ (F i) ((U i).hessian t (D.map i x)).toLinearMap‖ +
        ‖(U i).gradient t (D.map i x)‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg i)
      exact norm_add_sq_le _ _
    _ ≤ D.weight i*(‖operatorTrace (E := F i)‖*(a i*(1+‖x‖^2)) + a i*(1+‖x‖^2)) := by
      apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg i)
      exact add_le_add ((norm_trace_le _).trans (mul_le_mul_of_nonneg_left hhess
        (norm_nonneg (operatorTrace (E := F i))))) hgrad
    _ = _ := by ring

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.PolynomialHeatBounds

/-!
# From Gaussian tails and quadratic growth to heat integrability

This criterion turns pointwise analytic estimates into all five required
integrability and local domination conditions. No integral inequality or
monotonicity is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace GeometricBrascampLieb

theorem le_quadratic_of_sq_le {v K r : ℝ} (h : v^2 ≤ K*(1+r^2)) :
    v ≤ (1+K)*(1+r^2) := by
  have hv : v ≤ 1+v^2 := by nlinarith [sq_nonneg (v-1)]
  have hr : 1+K*(1+r^2) ≤ (1+K)*(1+r^2) := by nlinarith [sq_nonneg r]
  exact hv.trans ((add_le_add le_rfl h).trans hr)

theorem mul_le_polynomial_gaussian {q v A K b r : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hqa : q ≤ A*Real.exp (-b*r^2)) (hv : v ≤ K*(1+r^2)) :
    q*v ≤ (A*K)*(1+r^2)*Real.exp (-b*r^2) := by
  calc
    _ ≤ q*(K*(1+r^2)) := mul_le_mul_of_nonneg_left hv hq
    _ ≤ (A*Real.exp (-b*r^2))*(K*(1+r^2)) :=
      mul_le_mul_of_nonneg_right hqa (by positivity)
    _ = _ := by ring

namespace Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  (D : Datum ι E F) (U : ∀ i, LogHeatFlow (F i))

theorem heatIntegrability_of_gaussian_bounds (A b K : ℝ → ℝ)
    (hb : ∀ t, 0 < t → 0 < b t) (hK : ∀ t, 0 < t → 0 ≤ K t)
    (hAcont : ∀ t, 0 < t → ContinuousAt A t)
    (hbcont : ∀ t, 0 < t → ContinuousAt b t)
    (hKcont : ∀ t, 0 < t → ContinuousAt K t)
    (hH : ∀ t, 0 < t → ∀ i, Continuous ((U i).hessian t))
    (hQ : ∀ t, 0 < t → ∀ x, D.heatProduct U t x ≤ A t*Real.exp (-b t*‖x‖^2))
    (hS : ∀ t, 0 < t → ∀ x, ‖D.score U t x‖^2 ≤ K t*(1+‖x‖^2))
    (hDS : ∀ t, 0 < t → ∀ x, ‖D.scoreDerivative U t x‖ ≤ K t*(1+‖x‖^2))
    (hT : ∀ t, 0 < t → ∀ x, ‖D.timeRate U t x‖ ≤ K t*(1+‖x‖^2)) :
    D.HeatIntegrability U := by
  have htime (t : ℝ) (ht : 0 < t) (x : E) :
      ‖D.heatProduct U t x*D.timeRate U t x‖ ≤
        (A t*K t)*(1+‖x‖^2)*Real.exp (-b t*‖x‖^2) := by
    rw [norm_mul, Real.norm_eq_abs (D.heatProduct U t x), abs_of_pos (D.heatProduct_pos U t x)]
    exact mul_le_polynomial_gaussian (D.heatProduct_pos U t x).le (hK t ht) (hQ t ht x) (hT t ht x)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply ((integrable_gaussian (E := E) (hb t ht)).const_mul (A t)).mono'
      (D.heatProduct_continuous U ht).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (D.heatProduct_pos U t x)]
      exact hQ t ht x
  · intro t ht
    apply integrable_of_polynomial_gaussian_bound
      ((D.heatProduct_continuous U ht).mul (D.timeRate_continuous U ht (hH t ht))).aestronglyMeasurable
      0 2 (A t*K t) (hb t ht)
    simpa only [sub_zero, Pi.mul_apply] using htime t ht
  · intro t ht
    apply integrable_of_polynomial_gaussian_bound
      ((D.heatProduct_continuous U ht).smul (D.score_continuous U ht)).aestronglyMeasurable
      0 2 (A t*(1+K t)) (hb t ht)
    intro x
    change ‖D.heatProduct U t x • D.score U t x‖ ≤ _
    simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (D.heatProduct_pos U t x)]
    have hs := le_quadratic_of_sq_le (hS t ht x)
    have hk := hK t ht
    exact mul_le_polynomial_gaussian (D.heatProduct_pos U t x).le (by positivity) (hQ t ht x) hs
  · intro t ht
    apply integrable_of_polynomial_gaussian_bound
      (D.fluxDerivative_continuous U ht (hH t ht)).aestronglyMeasurable
      0 2 (A t*(2*K t)) (hb t ht)
    intro x
    simp only [sub_zero]
    apply (D.norm_fluxDerivative_le U t x).trans
    apply mul_le_polynomial_gaussian (D.heatProduct_pos U t x).le
      (mul_nonneg (by norm_num) (hK t ht)) (hQ t ht x)
    have hs := hS t ht x
    have hd := hDS t ht x
    linarith
  · intro t ht
    obtain ⟨V, hV, hVpos, g, hg, hbound⟩ := exists_local_quadratic_gaussian_bound
      (0 : E) ht (hb t ht) ((hAcont t ht).mul (hKcont t ht)) (hbcont t ht)
      (P := fun _ => 1) (R := fun _ => 1) continuousAt_const continuousAt_const
    refine ⟨V, hV, hVpos, g, hg, fun s hs x => ?_⟩
    apply (htime s (hVpos hs) x).trans
    have h := hbound s hs x
    simp only [sub_zero, one_mul, Pi.mul_apply] at h
    exact (le_abs_self _).trans h

end Datum
end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.ConvolutionIntegrability

/-!
# Heat-integral monotonicity for bounded-support initial data

All analytic conditions are verified for the actual Gaussian regularizations
of nonnegative integrable initial data with positive mass and bounded support.
The two time-endpoint limits and the full measurable BL inequality remain separate.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (D : Datum ι E F)

def convolutionAmplitude (f : ∀ i, F i → ℝ) (R : ι → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∑ i, D.weight i*convolutionLogAmplitude (f i) (R i) t)

def convolutionProductGrowth (R : ι → ℝ) (t : ℝ) : ℝ :=
  D.growthCoefficient (fun i => convolutionGrowthCoefficient (R i) t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem convolutionAmplitude_continuousAt (f : ∀ i, F i → ℝ) (R : ι → ℝ)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (D.convolutionAmplitude f R) t := by
  unfold convolutionAmplitude convolutionLogAmplitude
  fun_prop (disch := positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)] in
theorem convolutionProductGrowth_continuousAt (R : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (D.convolutionProductGrowth R) t := by
  unfold convolutionProductGrowth growthCoefficient convolutionGrowthCoefficient
  fun_prop (disch := positivity)

variable {f : ∀ i, F i → ℝ}
  (hf : ∀ i, Integrable (f i)) (hf0 : ∀ i z, 0 ≤ f i z) (hmass : ∀ i, 0 < ∫ z, f i z)
  {R : ι → ℝ} (hsupport : ∀ i z, f i z ≠ 0 → ‖z‖ ≤ R i)

include hsupport

/-- The five analytic conditions for general bounded-support positive-mass data. -/
theorem convolution_heatIntegrability :
    D.HeatIntegrability (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) := by
  let U := fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)
  have ha (t : ℝ) (ht : 0 < t) (i : ι) : 0 ≤ convolutionGrowthCoefficient (R i) t :=
    convolutionGrowthCoefficient_nonneg (R i) ht
  have hg (t : ℝ) (ht : 0 < t) (i : ι) (y : F i) :
      ‖(U i).gradient t y‖^2 ≤ convolutionGrowthCoefficient (R i) t*(1+‖y‖^2) :=
    convolutionLogHeatFlow_gradient_sq_le (hf i) (hf0 i) (hmass i) (hsupport i) ht y
  have hh (t : ℝ) (ht : 0 < t) (i : ι) (y : F i) :
      ‖(U i).hessian t y‖ ≤ convolutionGrowthCoefficient (R i) t*(1+‖y‖^2) :=
    convolutionLogHeatFlow_hessian_le_growth (hf i) (hf0 i) (hmass i) (hsupport i) ht y
  apply D.heatIntegrability_of_gaussian_bounds U (D.convolutionAmplitude f R)
    (fun t => (4*t)⁻¹/2) (D.convolutionProductGrowth R)
  · intro t ht
    positivity
  · exact fun t ht => D.growthCoefficient_nonneg (ha t ht)
  · exact fun _ ht => D.convolutionAmplitude_continuousAt f R ht
  · intro t ht
    fun_prop (disch := positivity)
  · exact fun _ ht => D.convolutionProductGrowth_continuousAt R ht
  · exact fun _ ht i => convolutionLogHeatFlow_hessian_continuous (hf i) (hf0 i) (hmass i) ht
  · intro t ht x
    exact D.heatProduct_le_of_logValue_le U t
      (fun i => convolutionLogAmplitude (f i) (R i) t) ((4*t)⁻¹/2)
      (fun i y => convolutionLogHeatFlow_logValue_le (hf i) (hf0 i) (hmass i) (hsupport i) ht y) x
  · exact fun t ht x => D.score_sq_le_of_growth U t (ha t ht) (hg t ht) x
  · exact fun t ht x => D.scoreDerivative_le_of_growth U t (ha t ht) (hh t ht) x
  · exact fun t ht x => D.timeRate_le_of_growth U t (ha t ht) (hg t ht) (hh t ht) x

/-- Monotonicity for actual regularizations, with no unproved analytic hypothesis. -/
theorem convolution_heat_integral_monotoneOn :
    MonotoneOn (fun t => ∫ x, D.heatProduct
      (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) t x) (Ioi 0) :=
  D.heat_integral_monotoneOn _ (D.convolution_heatIntegrability hf hf0 hmass hsupport)

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.RescaledProduct

/-! # The Gaussian endpoint of the rescaled geometric product -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_normalized_gaussian :
    (∫ x : E, heatNormalization (E := E) 1 * Real.exp (-(1/4 : ℝ)*‖x‖^2)) = 1 := by
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : 0 < (1/4 : ℝ))]
  rw [show Real.pi / (1/4 : ℝ) = 4*Real.pi by ring,
    Real.rpow_def_of_pos (by positivity : 0 < 4*Real.pi), heatNormalization]
  simp only [mul_one, ← Real.exp_add]
  rw [show -(↑(Module.finrank ℝ E) / 2) * Real.log (4*Real.pi) +
    Real.log (4*Real.pi) * (↑(Module.finrank ℝ E) / 2) = 0 by ring, Real.exp_zero]

end GeometricBrascampLieb

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (D : Datum ι E F)

def rescaledProduct (f : ∀ i, F i → ℝ) (e : ℝ) (x : E) : ℝ :=
  Real.exp (∑ i, D.weight i*Real.log (rescaledHeat (f i) e (D.map i x)))

omit [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)] in
theorem sum_weight_affine_quadratic (a : ι → ℝ) (k b : ℝ) (x : E) :
    (∑ i, D.weight i*(a i+k*(Module.finrank ℝ (F i) : ℝ)-b*‖D.map i x‖^2)) =
      (∑ i, D.weight i*a i)+k*(Module.finrank ℝ E : ℝ)-b*‖x‖^2 := by
  calc
    _ = (∑ i, D.weight i*a i)+k*(∑ i, D.weight i*(Module.finrank ℝ (F i) : ℝ))-
        b*(∑ i, D.weight i*‖D.map i x‖^2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [D.dimension_identity, D.sum_weight_norm_sq]

variable {f : ∀ i, F i → ℝ}
  (hf : ∀ i, Integrable (f i)) (hf0 : ∀ i z, 0 ≤ f i z) (hmass : ∀ i, 0 < ∫ z, f i z)

include hf hf0 hmass

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rescaledProduct_continuous :
    Continuous (fun p : ℝ × E => D.rescaledProduct f p.1 p.2) := by
  apply Real.continuous_exp.comp
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  have hu : Continuous (fun p : ℝ × E => rescaledHeat (f i) p.1 (D.map i p.2)) :=
    (rescaledHeat_continuous (hf i)).comp (continuous_fst.prodMk ((D.map i).continuous.comp continuous_snd))
  exact hu.log (fun p => (rescaledHeat_pos (hf i) (hf0 i) (hmass i) p.1 _).ne')

omit [MeasurableSpace E] [BorelSpace E] in
theorem rescaledProduct_le {R : ι → ℝ}
    (hsupport : ∀ i z, f i z ≠ 0 → ‖z‖ ≤ R i) {e : ℝ} (he : |e| ≤ 1) (x : E) :
    D.rescaledProduct f e x ≤ D.convolutionAmplitude f R 1*Real.exp (-(1/8 : ℝ)*‖x‖^2) := by
  rw [convolutionAmplitude, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ i, D.weight i*(convolutionLogAmplitude (f i) (R i) 1-(1/8 : ℝ)*‖D.map i x‖^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (rescaledHeat_log_le (hf i) (hf0 i) (hmass i) (hsupport i) he _) (D.weight_nonneg i)
    _ = _ := by
      simpa only [zero_mul, add_zero, sub_eq_add_neg, neg_mul] using
        D.sum_weight_affine_quadratic (fun i => convolutionLogAmplitude (f i) (R i) 1) 0 (1/8) x

theorem integral_rescaledProduct_continuousAt_zero {R : ι → ℝ}
    (hsupport : ∀ i z, f i z ≠ 0 → ‖z‖ ≤ R i) :
    ContinuousAt (fun e => ∫ x, D.rescaledProduct f e x) 0 := by
  have hc := D.rescaledProduct_continuous hf hf0 hmass
  have he : ∀ᶠ e : ℝ in 𝓝 0, |e| < 1 :=
    ContinuousAt.eventually_lt continuous_abs.continuousAt continuous_const.continuousAt (by norm_num)
  apply continuousAt_of_dominated
    (bound := fun x : E => D.convolutionAmplitude f R 1*Real.exp (-(1/8 : ℝ)*‖x‖^2))
  · exact Eventually.of_forall fun e =>
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [he] with e he
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (show 0 < D.rescaledProduct f e x from Real.exp_pos _)]
      exact D.rescaledProduct_le hf hf0 hmass hsupport he.le x
  · exact (integrable_gaussian (E := E) (by norm_num : 0 < (1/8 : ℝ))).const_mul _
  · exact Eventually.of_forall fun x => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt

omit hf hf0 [MeasurableSpace E] [BorelSpace E] in
theorem rescaledProduct_zero (x : E) :
    D.rescaledProduct f 0 x = Real.exp (∑ i, D.weight i*Real.log (∫ z, f i z))*
      (heatNormalization (E := E) 1*Real.exp (-(1/4 : ℝ)*‖x‖^2)) := by
  rw [rescaledProduct, heatNormalization, ← Real.exp_add, ← Real.exp_add]
  simp only [mul_one, rescaledHeat_log_zero (hmass _)]
  apply congrArg Real.exp
  calc
    _ = ∑ i, D.weight i*(Real.log (∫ z, f i z)+
        (-Real.log (4*Real.pi)/2)*(Module.finrank ℝ (F i) : ℝ)-(1/4 : ℝ)*‖D.map i x‖^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [D.sum_weight_affine_quadratic]; ring

omit hf hf0 in
theorem integral_rescaledProduct_zero :
    (∫ x, D.rescaledProduct f 0 x) = ∏ i, (∫ z, f i z)^D.weight i := by
  simp_rw [D.rescaledProduct_zero hmass]
  rw [integral_const_mul, integral_normalized_gaussian, mul_one, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (hmass i)]
  congr 1
  ring

/-- The rescaled heat-product integral converges to the product of initial masses. -/
theorem tendsto_integral_rescaledProduct_zero {R : ι → ℝ}
    (hsupport : ∀ i z, f i z ≠ 0 → ‖z‖ ≤ R i) :
    Tendsto (fun e => ∫ x, D.rescaledProduct f e x) (𝓝 0)
      (𝓝 (∏ i, (∫ z, f i z)^D.weight i)) := by
  have h := D.integral_rescaledProduct_continuousAt_zero hf hf0 hmass hsupport
  rw [ContinuousAt, D.integral_rescaledProduct_zero hmass] at h
  exact h

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.ConvolutionMonotonicity

/-! # The heat monotonicity theorem in the usual product notation -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (D : Datum ι E F) {f : ∀ i, F i → ℝ}
  (hf : ∀ i, Integrable (f i)) (hf0 : ∀ i z, 0 ≤ f i z) (hmass : ∀ i, 0 < ∫ z, f i z)

include hf hf0 hmass

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem heatProduct_convolution_eq_prod {t : ℝ} (ht : 0 < t) (x : E) :
    D.heatProduct (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) t x =
      ∏ i, (heatConvolution (f i) t (D.map i x)) ^ D.weight i := by
  rw [heatProduct, logProduct, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  change Real.exp (D.weight i*Real.log (heatConvolution (f i) t (D.map i x))) = _
  rw [Real.rpow_def_of_pos (heatConvolution_pos (hf i) (hf0 i) (hmass i) ht _)]
  congr 1
  ring

/-- The usual BL heat functional is nondecreasing for bounded-support data. -/
theorem integral_prod_heatConvolution_monotoneOn {R : ι → ℝ}
    (hsupport : ∀ i z, f i z ≠ 0 → ‖z‖ ≤ R i) :
    MonotoneOn (fun t => ∫ x, ∏ i, (heatConvolution (f i) t (D.map i x)) ^ D.weight i) (Ioi 0) := by
  intro t ht s hs hts
  have h := D.convolution_heat_integral_monotoneOn hf hf0 hmass hsupport ht hs hts
  have he (r : ℝ) (hr : 0 < r) :
      (fun x => D.heatProduct (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) r x) =
        (fun x => ∏ i, (heatConvolution (f i) r (D.map i x)) ^ D.weight i) :=
    funext (D.heatProduct_convolution_eq_prod hf hf0 hmass hr)
  change (∫ x, D.heatProduct (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) t x) ≤
    (∫ x, D.heatProduct (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) s x) at h
  rw [he t ht, he s hs] at h
  exact h

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.HeatScaling

/-! # Dilation of the heat flow and cancellation of the geometric Jacobian -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussian_exponent_scale {a : ℝ} (ha : 0 < a) (x z : E) :
    -(4*a^2)⁻¹*‖a • x-z‖^2 = -(1/4 : ℝ)*‖x-a⁻¹ • z‖^2 := by
  have he : a • x-z = a • (x-a⁻¹ • z) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp

theorem gaussianConvolution_scale (f : E → ℝ) {a : ℝ} (ha : 0 < a) (x : E) :
    gaussianConvolution (4*a^2)⁻¹ f (a • x) = rescaledConvolution f a⁻¹ x := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change f z*Real.exp (-(4*a^2)⁻¹*‖a • x-z‖^2) = _
    rw [gaussian_exponent_scale ha]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem heatNormalization_scale {a : ℝ} (ha : 0 < a) :
    heatNormalization (E := E) (a^2) =
      Real.exp (-(Module.finrank ℝ E : ℝ)*Real.log a)*heatNormalization (E := E) 1 := by
  rw [heatNormalization, heatNormalization, mul_one,
    Real.log_mul (by positivity : 4*Real.pi ≠ 0) (pow_ne_zero 2 ha.ne'), Real.log_pow,
    ← Real.exp_add]
  congr 1
  ring

theorem heatConvolution_scale (f : E → ℝ) {a : ℝ} (ha : 0 < a) (x : E) :
    heatConvolution f (a^2) (a • x) =
      Real.exp (-(Module.finrank ℝ E : ℝ)*Real.log a)*rescaledHeat f a⁻¹ x := by
  rw [heatConvolution, gaussianConvolution_scale f ha, heatNormalization_scale ha, rescaledHeat, mul_assoc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exp_neg_nat_mul_log {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.exp (-(n : ℝ)*Real.log a) = (a^n)⁻¹ := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log ha]

end GeometricBrascampLieb

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (D : Datum ι E F) {f : ∀ i, F i → ℝ}
  (hf : ∀ i, Integrable (f i)) (hf0 : ∀ i z, 0 ≤ f i z) (hmass : ∀ i, 0 < ∫ z, f i z)

include hf hf0 hmass

omit [MeasurableSpace E] [BorelSpace E] in
theorem heatProduct_convolution_scale {a : ℝ} (ha : 0 < a) (x : E) :
    D.heatProduct (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) (a^2) (a • x) =
      (a^Module.finrank ℝ E)⁻¹*D.rescaledProduct f a⁻¹ x := by
  rw [← exp_neg_nat_mul_log ha, rescaledProduct, ← Real.exp_add]
  apply congrArg Real.exp
  change (∑ i, D.weight i*Real.log (heatConvolution (f i) (a^2) (D.map i (a • x)))) = _
  simp only [map_smul, heatConvolution_scale _ ha,
    Real.log_mul (Real.exp_pos _).ne' (rescaledHeat_pos (hf _) (hf0 _) (hmass _) a⁻¹ _).ne',
    Real.log_exp]
  calc
    _ = -(Real.log a)*(∑ i, D.weight i*(Module.finrank ℝ (F i) : ℝ))+
        ∑ i, D.weight i*Real.log (rescaledHeat (f i) a⁻¹ (D.map i x)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [D.dimension_identity]; ring

/-- The geometric dimension identity exactly cancels the change-of-variables factor. -/
theorem integral_heatProduct_eq_rescaled {a : ℝ} (ha : 0 < a) :
    (∫ x, D.heatProduct (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) (a^2) x) =
      ∫ x, D.rescaledProduct f a⁻¹ x := by
  let Q := D.heatProduct (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) (a^2)
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure E) Q a (hR := ha.le)
  have hp : (∫ x, Q (a • x)) = (a^Module.finrank ℝ E)⁻¹*(∫ x, D.rescaledProduct f a⁻¹ x) := by
    change (∫ x, D.heatProduct (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) (a^2) (a • x)) = _
    simp_rw [D.heatProduct_convolution_scale hf hf0 hmass ha]
    rw [integral_const_mul]
  rw [hp, smul_eq_mul] at hs
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ha.ne')) hs).symm

theorem integral_prod_heatConvolution_eq_rescaled {a : ℝ} (ha : 0 < a) :
    (∫ x, ∏ i, (heatConvolution (f i) (a^2) (D.map i x))^D.weight i) =
      ∫ x, D.rescaledProduct f a⁻¹ x := by
  have h := D.integral_heatProduct_eq_rescaled hf hf0 hmass ha
  simp_rw [D.heatProduct_convolution_eq_prod hf hf0 hmass (sq_pos_of_pos ha)] at h
  exact h

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.SmallTimeEndpoint

/-! # Recovery of bounded continuous initial data at small heat times -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussianConvolution_swap (f : E → ℝ) (b : ℝ) (x : E) :
    gaussianConvolution b f x = ∫ z, f (x-z)*Real.exp (-b*‖z‖^2) := by
  change (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun z : E => Real.exp (-b*‖z‖^2))) x = _
  exact convolution_mul_swap

/-- A fixed Gaussian kernel, with the small spatial scale moved into the input. -/
theorem heatConvolution_sq_eq_integral (f : E → ℝ) {a : ℝ} (ha : 0 < a) (x : E) :
    heatConvolution f (a^2) x =
      ∫ z, (heatNormalization (E := E) 1*Real.exp (-(1/4 : ℝ)*‖z‖^2))*f (x-a • z) := by
  let G := fun z : E => f (x-z)*Real.exp (-(4*a^2)⁻¹*‖z‖^2)
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure E) G a (hR := ha.le)
  rw [smul_eq_mul] at hs
  rw [heatConvolution, gaussianConvolution_swap, heatNormalization_scale ha, exp_neg_nat_mul_log ha]
  calc
    _ = heatNormalization (E := E) 1*(∫ z, G (a • z)) := by rw [hs]; ring
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        have he := gaussian_exponent_scale ha z (0 : E)
        simp only [sub_zero, smul_zero] at he
        change heatNormalization (E := E) 1*(f (x-a • z)*Real.exp (-(4*a^2)⁻¹*‖a • z‖^2)) = _
        rw [he]
        ring

theorem initialAverage_continuousAt_zero {f : E → ℝ} (hf : Continuous f)
    {C : ℝ} (hbound : ∀ y, ‖f y‖ ≤ C) (x : E) :
    ContinuousAt (fun a : ℝ =>
      ∫ z, (heatNormalization (E := E) 1*Real.exp (-(1/4 : ℝ)*‖z‖^2))*f (x-a • z)) 0 := by
  let k := fun z : E => heatNormalization (E := E) 1*Real.exp (-(1/4 : ℝ)*‖z‖^2)
  have hk : ∀ z, 0 < k z := fun z => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hkc : Continuous k := by dsimp [k]; fun_prop
  apply continuousAt_of_dominated (bound := fun z => C*k z)
  · exact Eventually.of_forall fun a => (hkc.mul (hf.comp (by fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall fun a => Eventually.of_forall fun z => by
      change ‖k z*f (x-a • z)‖ ≤ C*k z
      rw [norm_mul, Real.norm_eq_abs (k z), abs_of_pos (hk z)]
      exact (mul_le_mul_of_nonneg_left (hbound _) (hk z).le).trans_eq (mul_comm _ _)
  · exact ((integrable_gaussian (E := E) (by norm_num : 0 < (1/4 : ℝ))).const_mul _).const_mul C
  · exact Eventually.of_forall fun z => by
      change ContinuousAt (fun a : ℝ => k z*f (x-a • z)) 0
      exact continuous_const.continuousAt.mul (hf.continuousAt.comp (by fun_prop))

/-- Small-time convergence, first in the square-root time parameter. -/
theorem heatConvolution_tendsto_sq_zero {f : E → ℝ} (hf : Continuous f)
    {C : ℝ} (hbound : ∀ y, ‖f y‖ ≤ C) (x : E) :
    Tendsto (fun a : ℝ => heatConvolution f (a^2) x) (𝓝[>] 0) (𝓝 (f x)) := by
  have h := (initialAverage_continuousAt_zero hf hbound x).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [zero_smul, sub_zero, integral_mul_const, integral_normalized_gaussian, one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  exact (heatConvolution_sq_eq_integral f ha x).symm

/-- Positive-time heat regularization tends to the bounded continuous input. -/
theorem heatConvolution_tendsto_zero {f : E → ℝ} (hf : Continuous f)
    {C : ℝ} (hbound : ∀ y, ‖f y‖ ≤ C) (x : E) :
    Tendsto (fun t => heatConvolution f t x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Real.sqrt_pos.mpr ht
  have h := (heatConvolution_tendsto_sq_zero hf hbound x).comp hsqrt
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change heatConvolution f ((Real.sqrt t)^2) x = _
  rw [Real.sq_sqrt ht.le]

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.LargeTimeEndpoint

/-!
# The large-time endpoint and the BL bound at every positive heat time

For nonnegative integrable inputs with positive mass and bounded support, the
heat-product integral converges to the product of masses. Together with the
proved monotonicity this gives the sharp bound for every positive-time
regularization. Passing to the original measurable inputs remains separate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (D : Datum ι E F) {f : ∀ i, F i → ℝ}
  (hf : ∀ i, Integrable (f i)) (hf0 : ∀ i z, 0 ≤ f i z) (hmass : ∀ i, 0 < ∫ z, f i z)
  {R : ι → ℝ} (hsupport : ∀ i z, f i z ≠ 0 → ‖z‖ ≤ R i)

include hf hf0 hmass hsupport

theorem integral_prod_heatConvolution_tendsto_sq_atTop :
    Tendsto (fun a : ℝ => ∫ x, ∏ i, (heatConvolution (f i) (a^2) (D.map i x))^D.weight i)
      atTop (𝓝 (∏ i, (∫ z, f i z)^D.weight i)) := by
  have h := (D.tendsto_integral_rescaledProduct_zero hf hf0 hmass hsupport).comp
    (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (D.integral_prod_heatConvolution_eq_rescaled hf hf0 hmass ha).symm

/-- The actual large-time endpoint, in the original heat parameter. -/
theorem integral_prod_heatConvolution_tendsto_atTop :
    Tendsto (fun t => ∫ x, ∏ i, (heatConvolution (f i) t (D.map i x))^D.weight i)
      atTop (𝓝 (∏ i, (∫ z, f i z)^D.weight i)) := by
  have h := (D.integral_prod_heatConvolution_tendsto_sq_atTop hf hf0 hmass hsupport).comp
    Real.tendsto_sqrt_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change (∫ x, ∏ i, (heatConvolution (f i) ((Real.sqrt t)^2) (D.map i x))^D.weight i) = _
  rw [Real.sq_sqrt ht]

/-- The sharp geometric BL bound for every positive heat regularization. -/
theorem integral_prod_heatConvolution_le {t : ℝ} (ht : 0 < t) :
    (∫ x, ∏ i, (heatConvolution (f i) t (D.map i x))^D.weight i) ≤
      ∏ i, (∫ z, f i z)^D.weight i := by
  apply ge_of_tendsto (D.integral_prod_heatConvolution_tendsto_atTop hf hf0 hmass hsupport)
  filter_upwards [eventually_ge_atTop t] with s hs
  exact D.integral_prod_heatConvolution_monotoneOn hf hf0 hmass hsupport ht (ht.trans_le hs) hs

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.CompactSupportInequality

/-!
# Geometric BL for continuous compactly supported inputs of positive mass

Fatou's lemma transfers the positive-time heat bound to the original inputs.
The general measurable-input theorem, including zero and infinite masses,
is not asserted here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace GeometricBrascampLieb

/-- A uniform integral bound passes to a pointwise limit of nonnegative functions. -/
theorem lintegral_ofReal_le_of_pointwise_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ} {C : ℝ}
    (hu : ∀ n, Integrable (u n) μ) (hu0 : ∀ n x, 0 ≤ u n x)
    (hbound : ∀ n, ∫ x, u n x ∂μ ≤ C)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
  have hl (x : α) : liminf (fun n => ENNReal.ofReal (u n x)) atTop = ENNReal.ofReal (f x) :=
    ((ENNReal.continuous_ofReal.tendsto _).comp (hlim x)).liminf_eq
  calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x)) atTop ∂μ := by simp_rw [hl]
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) atTop :=
      lintegral_liminf_le' (fun n => (hu n).aemeasurable.ennreal_ofReal)
    _ ≤ ENNReal.ofReal C := by
      have hb : ∀ n, (∫⁻ x, ENNReal.ofReal (u n x) ∂μ) ≤ ENNReal.ofReal C := by
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hu n) (Eventually.of_forall (hu0 n))]
        exact ENNReal.ofReal_le_ofReal (hbound n)
      simpa only [liminf_const] using liminf_le_liminf (f := atTop) (Eventually.of_forall hb)

end GeometricBrascampLieb

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (D : Datum ι E F) {f : ∀ i, F i → ℝ}

/-- The nonnegative integral bound for continuous bounded-support data. -/
theorem lintegral_ofReal_prod_le_of_bounded_support
    (hf : ∀ i, Integrable (f i)) (hfc : ∀ i, Continuous (f i))
    (hf0 : ∀ i y, 0 ≤ f i y) (hmass : ∀ i, 0 < ∫ y, f i y)
    {C R : ι → ℝ} (hbound : ∀ i y, ‖f i y‖ ≤ C i)
    (hsupport : ∀ i y, f i y ≠ 0 → ‖y‖ ≤ R i) :
    (∫⁻ x, ENNReal.ofReal (∏ i, (f i (D.map i x))^D.weight i)) ≤
      ENNReal.ofReal (∏ i, (∫ y, f i y)^D.weight i) := by
  let τ := fun n : ℕ => 1/((n : ℝ)+1)
  have ht (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have hτ : Tendsto τ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ht⟩
  let u := fun n x => ∏ i, (heatConvolution (f i) (τ n) (D.map i x))^D.weight i
  have hi (n : ℕ) : Integrable (u n) := by
    have h := (D.convolution_heatIntegrability hf hf0 hmass hsupport).product_integrable (τ n) (ht n)
    change Integrable (fun x => D.heatProduct
      (fun i => convolutionLogHeatFlow (hf i) (hf0 i) (hmass i)) (τ n) x) at h
    simpa only [D.heatProduct_convolution_eq_prod hf hf0 hmass (ht n)] using h
  have hnonneg (n : ℕ) (x : E) : 0 ≤ u n x :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg
      (heatConvolution_pos (hf i) (hf0 i) (hmass i) (ht n) _).le _
  apply lintegral_ofReal_le_of_pointwise_tendsto hi hnonneg
    (fun n => D.integral_prod_heatConvolution_le hf hf0 hmass hsupport (ht n))
  intro x
  apply tendsto_finsetProd
  intro i _
  exact ((heatConvolution_tendsto_zero (hfc i) (hbound i) (D.map i x)).comp hτ).rpow_const
    (Or.inr (D.weight_nonneg i))

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.CompactPerturbation

/-! # Compactly supported perturbations with positive mass -/

noncomputable section
open MeasureTheory

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A nonnegative continuous tent on the unit ball, also valid in dimension zero. -/
def unitTent (x : E) : ℝ := max 0 (1-‖x‖)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unitTent_continuous : Continuous (unitTent (E := E)) := by unfold unitTent; fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unitTent_nonneg (x : E) : 0 ≤ unitTent x := le_max_left _ _

omit [MeasurableSpace E] [BorelSpace E] in
theorem unitTent_hasCompactSupport : HasCompactSupport (unitTent (E := E)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (max_eq_left (by linarith : 1-‖x‖ ≤ 0))

theorem unitTent_integrable : Integrable (unitTent (E := E)) :=
  unitTent_continuous.integrable_of_hasCompactSupport unitTent_hasCompactSupport

theorem unitTent_integral_pos : 0 < ∫ x : E, unitTent x :=
  integral_pos_of_integrable_nonneg_nonzero unitTent_continuous unitTent_integrable
    unitTent_nonneg (x := (0 : E)) (by simp [unitTent])

def compactPerturbation (f : E → ℝ) (e : ℝ) (x : E) : ℝ := f x+e*unitTent x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compactPerturbation_continuous {f : E → ℝ} (hf : Continuous f) (e : ℝ) :
    Continuous (compactPerturbation f e) := hf.add (continuous_const.mul unitTent_continuous)

omit [MeasurableSpace E] [BorelSpace E] in
theorem compactPerturbation_hasCompactSupport {f : E → ℝ} (hf : HasCompactSupport f) (e : ℝ) :
    HasCompactSupport (compactPerturbation f e) := hf.add unitTent_hasCompactSupport.mul_left

theorem integral_compactPerturbation {f : E → ℝ} (hf : Integrable f) (e : ℝ) :
    (∫ x, compactPerturbation f e x) = (∫ x, f x)+e*(∫ x : E, unitTent x) := by
  change (∫ x, f x+e*unitTent x) = _
  rw [integral_add hf (unitTent_integrable.const_mul e), integral_const_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem le_compactPerturbation (f : E → ℝ) {e : ℝ} (he : 0 ≤ e) (x : E) :
    f x ≤ compactPerturbation f e x := le_add_of_nonneg_right (mul_nonneg he (unitTent_nonneg x))

theorem integral_compactPerturbation_pos {f : E → ℝ} (hf : Integrable f)
    (hf0 : ∀ x, 0 ≤ f x) {e : ℝ} (he : 0 < e) :
    0 < ∫ x, compactPerturbation f e x := by
  rw [integral_compactPerturbation hf]
  exact add_pos_of_nonneg_of_pos (integral_nonneg hf0) (mul_pos he unitTent_integral_pos)

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.ContinuousCompact

/-!
# Geometric BL for all nonnegative continuous compactly supported inputs

A positive compact perturbation removes the positive-mass hypothesis. This
also handles zero-weight inputs of zero mass without changing the datum.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (D : Datum ι E F) {f : ∀ i, F i → ℝ}

theorem lintegral_ofReal_prod_le_compact_of_pos
    (hfc : ∀ i, Continuous (f i)) (hcompact : ∀ i, HasCompactSupport (f i))
    (hf0 : ∀ i y, 0 ≤ f i y) (hmass : ∀ i, 0 < ∫ y, f i y) :
    (∫⁻ x, ENNReal.ofReal (∏ i, (f i (D.map i x))^D.weight i)) ≤
      ENNReal.ofReal (∏ i, (∫ y, f i y)^D.weight i) := by
  have hf (i : ι) : Integrable (f i) := (hfc i).integrable_of_hasCompactSupport (hcompact i)
  choose C hC using fun i => (hcompact i).exists_bound_of_continuous (hfc i)
  have hs (i : ι) : ∃ R : ℝ, ∀ y, f i y ≠ 0 → ‖y‖ ≤ R := by
    obtain ⟨R, hR⟩ := (hcompact i).isBounded.exists_norm_le
    exact ⟨R, fun y hy => hR y (subset_tsupport (f i) hy)⟩
  choose R hR using hs
  exact D.lintegral_ofReal_prod_le_of_bounded_support hf hfc hf0 hmass hC hR

/-- The nonnegative integral bound with no positive-mass hypothesis. -/
theorem lintegral_ofReal_prod_le_continuous_compact
    (hfc : ∀ i, Continuous (f i)) (hcompact : ∀ i, HasCompactSupport (f i))
    (hf0 : ∀ i y, 0 ≤ f i y) :
    (∫⁻ x, ENNReal.ofReal (∏ i, (f i (D.map i x))^D.weight i)) ≤
      ENNReal.ofReal (∏ i, (∫ y, f i y)^D.weight i) := by
  have hf (i : ι) : Integrable (f i) := (hfc i).integrable_of_hasCompactSupport (hcompact i)
  have hc : Continuous (fun e : ℝ => ENNReal.ofReal
      (∏ i, ((∫ y, f i y)+e*(∫ y : F i, unitTent y))^D.weight i)) := by
    apply ENNReal.continuous_ofReal.comp
    apply continuous_finsetProd
    intro i _
    exact (continuous_const.add (continuous_id.mul continuous_const)).rpow_const
      (fun _ => Or.inr (D.weight_nonneg i))
  have hlim := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [zero_mul, add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  let g := fun i => compactPerturbation (f i) e
  have hg0 (i : ι) (y : F i) : 0 ≤ g i y := (hf0 i y).trans (le_compactPerturbation _ he.le y)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (∏ i, (g i (D.map i x))^D.weight i) := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hf0 i _) _)
        (fun i _ => Real.rpow_le_rpow (hf0 i _) (le_compactPerturbation _ he.le _) (D.weight_nonneg i))
    _ ≤ ENNReal.ofReal (∏ i, (∫ y, g i y)^D.weight i) :=
      D.lintegral_ofReal_prod_le_compact_of_pos
        (fun i => compactPerturbation_continuous (hfc i) e)
        (fun i => compactPerturbation_hasCompactSupport (hcompact i) e) hg0
        (fun i => integral_compactPerturbation_pos (hf i) (hf0 i) he)
    _ = _ := by simp only [g, integral_compactPerturbation (hf _)]

/-- The original product is integrable, including zero-mass and zero-weight cases. -/
theorem integrable_prod_continuous_compact
    (hfc : ∀ i, Continuous (f i)) (hcompact : ∀ i, HasCompactSupport (f i))
    (hf0 : ∀ i y, 0 ≤ f i y) :
    Integrable (fun x => ∏ i, (f i (D.map i x))^D.weight i) := by
  have hc : Continuous (fun x => ∏ i, (f i (D.map i x))^D.weight i) :=
    continuous_finsetProd _ fun i _ =>
      ((hfc i).comp (D.map i).continuous).rpow_const (fun _ => Or.inr (D.weight_nonneg i))
  have h0 (x : E) : 0 ≤ ∏ i, (f i (D.map i x))^D.weight i :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hf0 i _) _
  apply (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
    (Eventually.of_forall h0)).mp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (D.lintegral_ofReal_prod_le_continuous_compact hfc hcompact hf0)

/-- Geometric BL for every nonnegative continuous compactly supported real input. -/
theorem integral_prod_le_continuous_compact
    (hfc : ∀ i, Continuous (f i)) (hcompact : ∀ i, HasCompactSupport (f i))
    (hf0 : ∀ i y, 0 ≤ f i y) :
    (∫ x, ∏ i, (f i (D.map i x))^D.weight i) ≤ ∏ i, (∫ y, f i y)^D.weight i := by
  have hi := D.integrable_prod_continuous_compact hfc hcompact hf0
  have h0 (x : E) : 0 ≤ ∏ i, (f i (D.map i x))^D.weight i :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hf0 i _) _
  have hb0 : 0 ≤ ∏ i, (∫ y, f i y)^D.weight i :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (integral_nonneg (hf0 i)) _
  have h := D.lintegral_ofReal_prod_le_continuous_compact hfc hcompact hf0
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hb0).mp h

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.L1Approximation

/-! # Nonnegative continuous compact approximations with almost-everywhere convergence -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_nonneg_compact_approx {f : E → ℝ} (hf : Integrable f)
    (hf0 : ∀ x, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      Integrable g ∧ (∫ x, ‖f x-g x‖) ≤ ε := by
  obtain ⟨g, hgc, herr, hgcont, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le hε
  refine ⟨fun x => |g x|, hgcont.abs, hgc.abs, fun x => abs_nonneg _, hgi.norm, ?_⟩
  have hpoint (x : E) : ‖f x-|g x|‖ ≤ ‖f x-g x‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 x)] using abs_norm_sub_norm_le (f x) (g x)
  exact (integral_mono (hf.sub hgi.norm).norm (hf.sub hgi).norm hpoint).trans herr

/-- Nonnegative `L¹` data admit compact continuous approximations converging a.e. and in mass. -/
theorem exists_nonneg_compact_approximation {f : E → ℝ} (hf : Integrable f)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∃ g : ℕ → E → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n x, 0 ≤ g n x) ∧
      (∀ᵐ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (∫ x, f x)) := by
  have he (n : ℕ) : 0 < 1/((n : ℝ)+1) := by positivity
  choose g hgc hgcompact hg0 hgi herror using fun n => exists_nonneg_compact_approx hf hf0 (he n)
  have hb (n : ℕ) : (∫ x, ‖g n x-f x‖) ≤ 1/((n : ℝ)+1) := by
    simpa only [norm_sub_rev] using herror n
  have hL : Tendsto (fun n => ∫ x, ‖g n x-f x‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg (fun x => norm_nonneg _)) hb
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hLp : Tendsto (fun n => eLpNorm (g n-f) 1) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hL
    simp only [ENNReal.ofReal_zero] at h
    convert h using 1
    ext n
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hgi n).sub hf)]
    rfl
  have hmass : Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (∫ x, f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) hL
    rw [← integral_sub (hgi n) hf]
    exact norm_integral_le_integral_norm _
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun n => (hgi n).aestronglyMeasurable) hf.aestronglyMeasurable hLp).exists_seq_tendsto_ae
  exact ⟨fun n => g (s n), fun n => hgc _, fun n => hgcompact _, fun n => hg0 _, hae,
    hmass.comp hs.tendsto_atTop⟩

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.NullSetPullback

/-! # Pulling back null sets under the geometric maps -/

noncomputable section
open MeasureTheory

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (D : Datum ι E F)

/-- A geometric map pulls back every null set to a null set, even with nontrivial kernel. -/
theorem map_quasiMeasurePreserving (i : ι) :
    Measure.QuasiMeasurePreserving (D.map i) (volume : Measure E) (volume : Measure (F i)) := by
  refine ⟨(D.map i).continuous.measurable, ?_⟩
  obtain ⟨c, _, hc⟩ := (D.map i).toLinearMap.exists_map_addHaar_eq_smul_addHaar
    (volume : Measure E) (volume : Measure (F i)) (D.map_surjective i)
  change Measure.map (D.map i).toLinearMap volume ≪ volume
  rw [hc]
  exact Measure.smul_absolutelyContinuous

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.IntegrableInequality

/-!
# Geometric BL for arbitrary nonnegative integrable real inputs

Compact continuous approximations converge almost everywhere and in mass.
Null-set pullback and Fatou's lemma transfer their inequalities to the input.
No continuity, support bound, or positive-mass assumption remains.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace GeometricBrascampLieb

theorem lintegral_ofReal_le_of_ae_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ} {C : ℕ → ℝ} {c : ℝ}
    (hu : ∀ n, Integrable (u n) μ) (hu0 : ∀ n x, 0 ≤ u n x)
    (hbound : ∀ n, ∫ x, u n x ∂μ ≤ C n)
    (hC : Tendsto C atTop (𝓝 c))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal c := by
  have hl : ∀ᵐ x ∂μ, liminf (fun n => ENNReal.ofReal (u n x)) atTop = ENNReal.ofReal (f x) :=
    hlim.mono fun x hx => ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq
  calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x)) atTop ∂μ :=
      lintegral_congr_ae (hl.mono fun x hx => hx.symm)
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) atTop :=
      lintegral_liminf_le' (fun n => (hu n).aemeasurable.ennreal_ofReal)
    _ ≤ liminf (fun n => ENNReal.ofReal (C n)) atTop := by
      exact liminf_le_liminf (Eventually.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hu n) (Eventually.of_forall (hu0 n))]
        exact ENNReal.ofReal_le_ofReal (hbound n))
    _ = _ := ((ENNReal.continuous_ofReal.tendsto _).comp hC).liminf_eq

end GeometricBrascampLieb

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (D : Datum ι E F) {f : ∀ i, F i → ℝ}

/-- The finite nonnegative integral bound for arbitrary nonnegative `L¹` inputs. -/
theorem lintegral_ofReal_prod_le_integrable
    (hf : ∀ i, Integrable (f i)) (hf0 : ∀ i y, 0 ≤ f i y) :
    (∫⁻ x, ENNReal.ofReal (∏ i, (f i (D.map i x))^D.weight i)) ≤
      ENNReal.ofReal (∏ i, (∫ y, f i y)^D.weight i) := by
  choose g hgc hgcompact hg0 hgae hgmass using
    fun i => exists_nonneg_compact_approximation (hf i) (hf0 i)
  have hi (n : ℕ) : Integrable (fun x => ∏ i, (g i n (D.map i x))^D.weight i) :=
    D.integrable_prod_continuous_compact (fun i => hgc i n) (fun i => hgcompact i n) (fun i => hg0 i n)
  have hnonneg (n : ℕ) (x : E) : 0 ≤ ∏ i, (g i n (D.map i x))^D.weight i :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hg0 i n _) _
  have hmass : Tendsto (fun n => ∏ i, (∫ y, g i n y)^D.weight i) atTop
      (𝓝 (∏ i, (∫ y, f i y)^D.weight i)) :=
    tendsto_finsetProd _ fun i _ => (hgmass i).rpow_const (Or.inr (D.weight_nonneg i))
  apply lintegral_ofReal_le_of_ae_tendsto hi hnonneg
    (fun n => D.integral_prod_le_continuous_compact
      (fun i => hgc i n) (fun i => hgcompact i n) (fun i => hg0 i n)) hmass
  have hp (i : ι) : ∀ᵐ x : E, Tendsto (fun n => g i n (D.map i x)) atTop (𝓝 (f i (D.map i x))) :=
    (D.map_quasiMeasurePreserving i).ae (hgae i)
  filter_upwards [ae_all_iff.mpr hp] with x hx
  exact tendsto_finsetProd _ fun i _ => (hx i).rpow_const (Or.inr (D.weight_nonneg i))

/-- The extended nonnegative integral version for arbitrary nonnegative `L¹` real inputs. -/
theorem lintegral_prod_le_integrable (hf : ∀ i, Integrable (f i))
    (hf0 : ∀ i y, 0 ≤ f i y) :
    (∫⁻ x, ∏ i, (ENNReal.ofReal (f i (D.map i x)))^D.weight i) ≤
      ∏ i, (∫⁻ y, ENNReal.ofReal (f i y))^D.weight i := by
  have hp (x : E) : ENNReal.ofReal (∏ i, (f i (D.map i x))^D.weight i) =
      ∏ i, (ENNReal.ofReal (f i (D.map i x)))^D.weight i := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hf0 i _) _)]
    exact Finset.prod_congr rfl fun i _ =>
      (ENNReal.ofReal_rpow_of_nonneg (hf0 i _) (D.weight_nonneg i)).symm
  have hm : ENNReal.ofReal (∏ i, (∫ y, f i y)^D.weight i) =
      ∏ i, (∫⁻ y, ENNReal.ofReal (f i y))^D.weight i := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (integral_nonneg (hf0 i)) _)]
    apply Finset.prod_congr rfl
    intro i _
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (hf0 i)) (D.weight_nonneg i),
      ofReal_integral_eq_lintegral_ofReal (hf i) (Eventually.of_forall (hf0 i))]
  simpa only [hp, hm] using D.lintegral_ofReal_prod_le_integrable hf hf0

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.Statement

/-!
# The geometric Brascamp–Lieb statement

`IntegralInequality` names the statement. Its proof is supplied by
`Datum.integralInequality` in `MeasurableInequality.lean`.
The extended nonnegative integral formulation includes infinite integrals and
zero weights without imposing additional integrability assumptions.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.MonotoneProducts

/-! # Finite products and real powers commute with increasing suprema -/

noncomputable section
open Filter
open scoped ENNReal Topology BigOperators

namespace GeometricBrascampLieb

theorem iSup_ennreal_rpow_of_monotone (u : ℕ → ℝ≥0∞) (hu : Monotone u)
    {c : ℝ} (hc : 0 ≤ c) :
    (⨆ n, (u n)^c) = (⨆ n, u n)^c :=
  iSup_eq_of_tendsto (fun _ _ h => ENNReal.rpow_le_rpow (hu h) hc)
    ((tendsto_atTop_iSup hu).ennrpow_const c)

/-- Increasing finite products commute with supremum even when zero and infinity coexist. -/
theorem prod_iSup_ennreal_of_monotone {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → ℝ≥0∞) (hu : ∀ i, Monotone (u i)) :
    (∏ i ∈ s, ⨆ n, u i n) = ⨆ n, ∏ i ∈ s, u i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, ih, ENNReal.iSup_mul, ENNReal.mul_iSup]
    apply le_antisymm
    · apply iSup_le
      intro m
      apply iSup_le
      intro n
      apply le_iSup_of_le (max m n)
      exact mul_le_mul' (hu a (le_max_right m n))
        (Finset.prod_le_prod' fun i _ => hu i (le_max_left m n))
    · apply iSup_le
      intro n
      exact le_iSup_of_le n (le_iSup_of_le n le_rfl)

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.MeasurableTruncation

/-! # Integrable truncations of arbitrary extended nonnegative measurable inputs -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace GeometricBrascampLieb

variable {E : Type*} [NormedAddCommGroup E]

/-- Cut off in space and in value at the same natural-number scale. -/
def boundedTruncation (f : E → ℝ≥0∞) (n : ℕ) : E → ℝ≥0∞ :=
  (Metric.closedBall 0 (n : ℝ)).indicator (fun x => min (f x) (n : ℝ≥0∞))

theorem boundedTruncation_le (f : E → ℝ≥0∞) (n : ℕ) (x : E) : boundedTruncation f n x ≤ f x := by
  classical
  by_cases hx : x ∈ Metric.closedBall 0 (n : ℝ)
  · simpa only [boundedTruncation, indicator_of_mem hx] using min_le_left (f x) (n : ℝ≥0∞)
  · simp only [boundedTruncation, indicator_of_notMem hx, zero_le]

theorem boundedTruncation_le_nat (f : E → ℝ≥0∞) (n : ℕ) (x : E) :
    boundedTruncation f n x ≤ (n : ℝ≥0∞) := by
  classical
  by_cases hx : x ∈ Metric.closedBall 0 (n : ℝ)
  · simpa only [boundedTruncation, indicator_of_mem hx] using min_le_right (f x) (n : ℝ≥0∞)
  · simp only [boundedTruncation, indicator_of_notMem hx, zero_le]

theorem boundedTruncation_ne_top (f : E → ℝ≥0∞) (n : ℕ) (x : E) :
    boundedTruncation f n x ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (boundedTruncation_le_nat f n x)

theorem boundedTruncation_monotone (f : E → ℝ≥0∞) (x : E) :
    Monotone (fun n => boundedTruncation f n x) := by
  classical
  intro m n hmn
  by_cases hx : x ∈ Metric.closedBall 0 (m : ℝ)
  · have hyn : x ∈ Metric.closedBall 0 (n : ℝ) :=
      (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)) hx
    simp only [boundedTruncation, indicator_of_mem hx, indicator_of_mem hyn]
    exact min_le_min_left _ (by exact_mod_cast hmn)
  · simp only [boundedTruncation, indicator_of_notMem hx, zero_le]

theorem boundedTruncation_tendsto (f : E → ℝ≥0∞) (x : E) :
    Tendsto (fun n => boundedTruncation f n x) atTop (𝓝 (f x)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ≥0∞)) atTop (𝓝 ⊤) := by
    simpa only [ENNReal.iSup_natCast] using tendsto_atTop_iSup
      (show Monotone (fun n : ℕ => (n : ℝ≥0∞)) from fun m n h => by
        change (m : ℝ≥0∞) ≤ (n : ℝ≥0∞)
        exact_mod_cast h)
  have hmin : Tendsto (fun n : ℕ => min (f x) (n : ℝ≥0∞)) atTop (𝓝 (f x)) := by
    have hc : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
    simpa only [min_eq_left (show f x ≤ (⊤ : ℝ≥0∞) from le_top)] using hc.min hn
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  apply hmin.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx : x ∈ Metric.closedBall 0 (n : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hN.trans (by exact_mod_cast hn)
  simp only [boundedTruncation, indicator_of_mem hx]

theorem iSup_boundedTruncation (f : E → ℝ≥0∞) (x : E) :
    (⨆ n, boundedTruncation f n x) = f x :=
  iSup_eq_of_tendsto (boundedTruncation_monotone f x) (boundedTruncation_tendsto f x)

variable [MeasurableSpace E] [BorelSpace E]

theorem boundedTruncation_measurable {f : E → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (boundedTruncation f n) :=
  (hf.min measurable_const).indicator Metric.isClosed_closedBall.measurableSet

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Each truncation is a finite-valued integrable input to the real `L¹` theorem. -/
theorem boundedTruncation_toReal_integrable {f : E → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Integrable (fun x => (boundedTruncation f n x).toReal) := by
  have hb : (∫⁻ x, boundedTruncation f n x) ≤
      (n : ℝ≥0∞)*volume (Metric.closedBall (0 : E) (n : ℝ)) := by
    calc
      _ ≤ ∫⁻ x, (Metric.closedBall (0 : E) (n : ℝ)).indicator (fun _ => (n : ℝ≥0∞)) x := by
        apply lintegral_mono
        intro x
        classical
        by_cases hx : x ∈ Metric.closedBall 0 (n : ℝ)
        · simpa only [indicator_of_mem hx] using boundedTruncation_le_nat f n x
        · simp only [boundedTruncation, indicator_of_notMem hx, le_refl]
      _ ≤ _ := lintegral_indicator_const_le _ _
  apply integrable_toReal_of_lintegral_ne_top (boundedTruncation_measurable hf n).aemeasurable
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) (isCompact_closedBall (0 : E) (n : ℝ)).measure_ne_top) hb

end GeometricBrascampLieb

end

-- Source module: GeometricBrascampLieb.MeasurableInequality

/-!
# The geometric Brascamp–Lieb inequality with sharp constant one

This proves the original extended nonnegative integral statement for arbitrary
measurable inputs, including infinite integrals, zero masses and zero weights.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

namespace GeometricBrascampLieb.Datum

variable {ι E : Type*} {F : ι → Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (F i)]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (D : Datum ι E F)

/-- Geometric Brascamp–Lieb for arbitrary extended nonnegative measurable functions. -/
theorem lintegral_prod_le (f : ∀ i, F i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, (f i (D.map i x))^D.weight i) ≤
      ∏ i, (∫⁻ y, f i y)^D.weight i := by
  let u := fun n x => ∏ i, (boundedTruncation (f i) n (D.map i x))^D.weight i
  have hmono (i : ι) (x : E) :
      Monotone (fun n => (boundedTruncation (f i) n (D.map i x))^D.weight i) :=
    fun _ _ h => ENNReal.rpow_le_rpow (boundedTruncation_monotone (f i) _ h) (D.weight_nonneg i)
  have hpoint (x : E) : (∏ i, (f i (D.map i x))^D.weight i) = ⨆ n, u n x := by
    have he (i : ι) : (⨆ n, (boundedTruncation (f i) n (D.map i x))^D.weight i) =
        (f i (D.map i x))^D.weight i := by
      rw [iSup_ennreal_rpow_of_monotone _ (boundedTruncation_monotone (f i) _) (D.weight_nonneg i),
        iSup_boundedTruncation]
    have h := prod_iSup_ennreal_of_monotone Finset.univ
      (fun i n => (boundedTruncation (f i) n (D.map i x))^D.weight i) (fun i => hmono i x)
    simpa only [he] using h
  have hmeas (n : ℕ) : Measurable (u n) := by
    apply Finset.measurable_fun_prod
    intro i _
    exact (ENNReal.continuous_rpow_const (y := D.weight i)).measurable.comp
      ((boundedTruncation_measurable (hf i) n).comp (D.map i).continuous.measurable)
  have hbound (n : ℕ) : (∫⁻ x, u n x) ≤ ∏ i, (∫⁻ y, f i y)^D.weight i := by
    have h := D.lintegral_prod_le_integrable
      (fun i => boundedTruncation_toReal_integrable (hf i) n)
      (fun i y => ENNReal.toReal_nonneg)
    simp_rw [ENNReal.ofReal_toReal (boundedTruncation_ne_top _ _ _)] at h
    apply h.trans
    exact Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow
      (lintegral_mono (boundedTruncation_le (f i) n)) (D.weight_nonneg i)
  calc
    _ = ∫⁻ x, ⨆ n, u n x := lintegral_congr (fun x => hpoint x)
    _ = ⨆ n, ∫⁻ x, u n x := lintegral_iSup hmeas
      (fun m n h x => Finset.prod_le_prod' fun i _ => hmono i x h)
    _ ≤ _ := iSup_le hbound

end GeometricBrascampLieb.Datum

end

-- Source module: GeometricBrascampLieb.RankOneInequality

/-!
# Real and complex scalar-target Brascamp–Lieb

These interfaces use the norm-one and quadratic-frame hypotheses supplied by
projection-density applications. In the complex case the underlying real
inner product and its canonical volume are retained. The complex exponents
remain `c i`, since the real target dimension is two.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

namespace GeometricBrascampLieb

section Real
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Real scalar targets, stated using a quadratic frame identity. -/
theorem real_lintegral_prod_le_of_norm_sq
    (B : ι → (E →L[ℝ] ℝ)) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hB : ∀ i, ‖B i‖ = 1)
    (hframe : ∀ x, ∑ i, c i * ‖B i x‖ ^ 2 = ‖x‖ ^ 2)
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, (f i (B i x)) ^ c i) ≤ ∏ i, (∫⁻ y, f i y) ^ c i :=
  (Datum.ofNormSq B c hc (fun i => scalar_coisometry_of_norm_one (B i) (hB i))
    hframe).lintegral_prod_le f hf

end Real

section Complex
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Complex
end GeometricBrascampLieb

end

end

section

open scoped BigOperators
open Matrix Finset Real MeasureTheory ProbabilityTheory

namespace MO2628

noncomputable def rowConstant (c : ℝ) : ℝ := 1 + 2 / (exp c - 1)

private lemma sum_kernel (c : ℝ) (hc : 0 < c) :
    HasSum (fun z : ℤ => exp (-c) ^ z.natAbs) (rowConstant c) := by
  have he : 1 < exp c := by simpa using (exp_lt_exp.mpr hc)
  have hr : exp (-c) < 1 := by simpa using (exp_lt_exp.mpr (neg_lt_zero.mpr hc))
  have h := hasSum_geometric_of_lt_one (exp_pos (-c)).le hr
  have hn : HasSum (fun k : ℕ => exp (-c) ^ (-(↑k + 1) : ℤ).natAbs)
      ((1 - exp (-c))⁻¹ * exp (-c)) := by
    change HasSum (fun k : ℕ => exp (-c) ^ (k + 1)) _
    simpa only [pow_succ] using h.mul_right (exp (-c))
  have hp : HasSum (fun k : ℕ => exp (-c) ^ (k : ℤ).natAbs) (1 - exp (-c))⁻¹ := by simpa using h
  convert hp.of_nat_of_neg_add_one (f := fun z : ℤ => exp (-c) ^ z.natAbs) hn using 1
  unfold rowConstant
  rw [Real.exp_neg]
  field_simp [ne_of_gt (exp_pos c), sub_ne_zero.mpr he.ne', (by positivity : 0 < exp c)]
  ring

theorem abs_row_sum_le {n : ℕ} {c : ℝ} (hc : 0 < c) (S : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, |S i j| ≤ exp (-c * ((i : ℝ) - (j : ℝ)) ^ 2)) (i : Fin n) :
    ∑ j, |S i j| ≤ rowConstant c := by
  let shift (j : Fin n) : ℤ := (i.val : ℤ) - (j.val : ℤ)
  let kernel (z : ℤ) := exp (-c) ^ z.natAbs
  have hinj : Function.Injective shift := by
    intro j k he
    apply Fin.ext
    dsimp [shift] at he
    omega
  have point (j : Fin n) : |S i j| ≤ kernel (shift j) := by
    apply (h i j).trans
    change _ ≤ exp (-c) ^ (shift j).natAbs
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    have hsq : ((shift j).natAbs : ℝ) ≤ ((shift j).natAbs : ℝ) ^ 2 := by
      exact_mod_cast (show (shift j).natAbs ≤ (shift j).natAbs ^ 2 by
        simpa [pow_two] using Nat.le_mul_self (shift j).natAbs)
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs] at hsq
    have he : ((shift j : ℤ) : ℝ) = (i : ℝ) - (j : ℝ) := by simp [shift]
    rw [Nat.cast_natAbs, Int.cast_abs, he]
    rw [he] at hsq
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hsq)]
  calc ∑ j, |S i j| ≤ ∑ j, kernel (shift j) := sum_le_sum fun j _ => point j
       _ = ∑ z ∈ univ.image shift, kernel z := (sum_image hinj.injOn).symm
       _ ≤ ∑' z, kernel z := (sum_kernel c hc).summable.sum_le_tsum _ fun z _ => by
         dsimp [kernel]; positivity
       _ = _ := (sum_kernel c hc).tsum_eq

theorem covariance_domination {n : ℕ} {c : ℝ} (hc : 0 < c) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (h : ∀ i j, |S i j| ≤ exp (-c * ((i : ℝ) - (j : ℝ)) ^ 2)) :
    (rowConstant c • (1 : Matrix (Fin n) (Fin n) ℝ) - S).PosSemidef := by
  classical
  have hrow := abs_row_sum_le hc S h
  have hs (i j : Fin n) : S j i = S i j := by simpa using hS.isHermitian.apply i j
  apply PosSemidef.of_dotProduct_mulVec_nonneg (by
    apply IsHermitian.sub _ hS.isHermitian
    simp [IsHermitian])
  intro v
  have point (i j : Fin n) :
      2 * (v i * (S i j * v j)) ≤ |S i j| * (v i)^2 + |S j i| * (v j)^2 := by
    rw [hs i j]
    have ha := le_abs_self (v i * (S i j * v j))
    rw [abs_mul, abs_mul] at ha
    have hh : 2 * (|v i| * |v j|) ≤ v i ^ 2 + v j ^ 2 := by
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    linarith only [ha, mul_le_mul_of_nonneg_left hh (abs_nonneg (S i j))]
  have total := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) fun j _ => point i j)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at total
  have column : (∑ i, ∑ j, |S j i| * v j ^ 2) = ∑ i, (∑ j, |S i j|) * v i ^ 2 := by
    rw [sum_comm]; simp only [sum_mul]
  have bound := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg (v i)))
  simp only [← mul_sum] at bound
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mulVec]
  rw [column] at total
  have e : ∑ i, v i * (rowConstant c * v i) = rowConstant c * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]; exact sum_congr rfl fun i _ => by ring
  linarith

end MO2628

end

section

open scoped BigOperators RealInnerProductSpace MatrixOrder ENNReal
open Matrix Real PiLp ProbabilityTheory MeasureTheory WithLp Finset

namespace MO2628
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def rootMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Space n →L[ℝ] Space n := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A)
noncomputable def component {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Space n →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (rootMap A)

private lemma component_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (i : Fin n) : ‖component A i‖ ^ 2 = A i i := by
  have hv := variance_eval_multivariateGaussian (μ := (0 : Space n)) hA i
  rw [multivariateGaussian, variance_map (by fun_prop) (by fun_prop)] at hv
  rw [← variance_dual_stdGaussian]
  simpa only [Function.comp_def, zero_add, component, rootMap, ContinuousLinearMap.comp_apply, EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.coe_comp] using hv

private lemma rootMap_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (x : Space n) : ‖rootMap A x‖ ^ 2 = inner ℝ x (toEuclideanCLM (𝕜 := ℝ) A x) := by
  have hself : (rootMap A).adjoint = rootMap A :=
    ((CFC.sqrt_nonneg A).isSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℝ))).adjoint_eq
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, hself]
  change _ = _
  simp only [rootMap, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← map_mul, CFC.sqrt_mul_sqrt_self _ hA.nonneg]

lemma frame_norm {n : ℕ} {q : ℝ} (hq : 1 < q) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (hT : (q • 1 - S).PosSemidef) (diag : ∀ i, S i i = 1) :
    let T := q • 1 - S
    let B : Fin n ⊕ Fin n → Space n →L[ℝ] ℝ :=
      Sum.elim (component S) (fun i => (sqrt (q-1))⁻¹ • component T i)
    let w : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 1/q) (fun _ => (q-1)/q)
    (∀ i, ‖B i‖ = 1) ∧ (∀ x, ∑ i, w i * ‖B i x‖^2 = ‖x‖^2) := by
  dsimp only
  have hq0 : 0 < q := by linarith
  have hroot := Real.sq_sqrt (by linarith : 0 ≤ q-1)
  have hpos := Real.sqrt_pos.2 (by linarith : 0 < q-1)
  set T : Matrix (Fin n) (Fin n) ℝ := q • 1 - S
  constructor
  · intro i
    cases i with
    | inl i =>
      have h := component_norm_sq S hS i
      rw [diag i] at h
      change ‖component S i‖ = 1
      nlinarith [norm_nonneg (component S i)]
    | inr i =>
      change ‖(sqrt (q-1))⁻¹ • component T i‖ = 1
      have h := component_norm_sq T hT i
      have hdiag : T i i = q-1 := by simp [T, diag]
      rw [hdiag] at h
      have he : ‖component T i‖ = sqrt (q-1) := by nlinarith [norm_nonneg (component T i)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), he, inv_mul_cancel₀ hpos.ne']
  · intro x
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, _root_.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, mul_pow]
    have hterm (i : Fin n) :
        ((q-1)/q) * ((sqrt (q-1))⁻¹ ^ 2 * (component T i x)^2) =
        (1/q) * (component T i x)^2 := by
      rw [inv_pow, hroot]; field_simp [sub_ne_zero.mpr hq.ne', hq0.ne']
    simp_rw [hterm]
    simp only [← Finset.mul_sum, component, ContinuousLinearMap.comp_apply]
    change (1/q) * (∑ i, (rootMap S x i)^2) + (1/q) * (∑ i, (rootMap T x i)^2) = _
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
      rootMap_norm_sq S hS, rootMap_norm_sq T hT, ← mul_add, ← inner_add_right,
      ← _root_.add_apply, ← map_add]
    have hST : S + T = q • 1 := by dsimp [T]; abel
    rw [hST]
    simp [real_inner_smul_right, real_inner_self_eq_norm_sq, hq0.ne', ← mul_assoc]
end MO2628

end

section

open scoped BigOperators ENNReal
open Real Matrix PiLp ProbabilityTheory MeasureTheory WithLp Finset

namespace MO2628
private noncomputable abbrev phi := gaussianPDF 0 1
private noncomputable abbrev phiReal := gaussianPDFReal 0 1

private lemma gaussian_pi_density (n : ℕ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun x => ∏ i, phi (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ∏ i, phi (x i) ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict _) = _
  rw [Measure.restrict_pi_pi]
  let μ : Fin n → Measure ℝ := fun i => volume.restrict (s i)
  have hi : ∀ i, Integrable phiReal (μ i) := fun _ => (integrable_gaussianPDFReal 0 1).restrict
  have hprod := Integrable.fintype_prod (f := fun _ : Fin n => phiReal) hi
  have hnn (x : Fin n → ℝ) : 0 ≤ ∏ i, phiReal (x i) :=
    prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _
  have ofprod (x : Fin n → ℝ) : ENNReal.ofReal (∏ i, phiReal (x i)) = ∏ i, phi (x i) :=
    ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  simp_rw [← ofprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod (ae_of_all _ hnn),
    integral_fintype_prod_eq_prod (fun _ : Fin n => phiReal), ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _))]
  exact prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

lemma gaussian_density (n : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) =
      volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) => ∏ i, phi (x i)) := by
  rw [← map_pi_eq_stdGaussian, gaussian_pi_density]
  let e := (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
  let ρ (x : EuclideanSpace ℝ (Fin n)) := ∏ i, phi (x i)
  have he := (PiLp.volume_preserving_toLp (Fin n))
  have hm : Measurable ρ := by
    exact Finset.measurable_prod _ (fun i _ => (measurable_gaussianPDF 0 1).comp (by fun_prop))
  change ((volume.withDensity (ρ ∘ e)).map e) = volume.withDensity ρ
  ext s hs
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs, ← he.map_eq (μb := volume)]
  rw [Measure.restrict_map he.measurable hs, lintegral_map hm he.measurable]
  rfl

private noncomputable def logNormalizer := log (sqrt (2*Real.pi))⁻¹
private lemma density_exp (y : ℝ) : phi y = ENNReal.ofReal (Real.exp (logNormalizer - y^2/2)) := by
  unfold phi gaussianPDF gaussianPDFReal logNormalizer
  rw [Real.exp_sub, Real.exp_log (by positivity)]
  simp [Real.exp_neg, div_eq_mul_inv]

lemma frame_density {ι : Type*} [Fintype ι] {n : ℕ}
    (B : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = (n : ℝ))
    (hframe : ∀ x, ∑ i, w i * ‖B i x‖^2 = ‖x‖^2) (x : EuclideanSpace ℝ (Fin n)) :
    ∏ i, (phi (B i x)) ^ (w i) = ∏ j, phi (x j) := by
  have hsq := hframe x
  simp only [Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq] at hsq
  have he (i : ι) : (phi (B i x)) ^ (w i) =
      ENNReal.ofReal (Real.exp ((logNormalizer - (B i x)^2/2)*w i)) := by
    rw [density_exp, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (hw i), ← Real.exp_mul]
  simp_rw [he]
  simp_rw [density_exp]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le),
      ← Real.exp_sum, ← Real.exp_sum]
  congr 2
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
  have hh : (∑ i, (B i x)^2 / 2 * w i) = (∑ i, w i * (B i x)^2) / 2 := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [hh, hsq]; ring
end MO2628

end

section

open scoped BigOperators ENNReal
open Matrix PiLp ProbabilityTheory MeasureTheory WithLp Finset

namespace MO2628
lemma gaussian_frame_inequality {ι : Type*} [Fintype ι] {n : ℕ}
    (B : ι → Space n →L[ℝ] ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hB : ∀ i, ‖B i‖ = 1) (hsum : ∑ i, w i = (n : ℝ))
    (hf : ∀ x, ∑ i, w i * ‖B i x‖^2 = ‖x‖^2)
    (g : ι → ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    (∫⁻ x, ∏ i, g i (B i x) ^ w i ∂(stdGaussian (Space n))) ≤
      ∏ i, (∫⁻ y, g i y ∂(gaussianReal 0 1)) ^ w i := by
  let φ := gaussianPDF 0 1
  have hm := measurable_gaussianPDF 0 1
  have hg' : Measurable (fun x : Space n => ∏ i, g i (B i x) ^ w i) :=
    measurable_prod _ fun i _ => ((hg i).comp (B i).continuous.measurable).pow_const _
  have h := GeometricBrascampLieb.real_lintegral_prod_le_of_norm_sq B w hw hB hf
    (fun i y => φ y * g i y) (fun i => hm.mul (hg i))
  have p (x : Space n) : (∏ i, (φ (B i x) * g i (B i x)) ^ w i) =
      (∏ j, φ (x j)) * (∏ i, g i (B i x) ^ w i) := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (hw _), prod_mul_distrib]
    rw [frame_density B w hw hsum hf x]
  simp_rw [p] at h
  have hφ : Measurable (fun x : Space n => ∏ j, φ (x j)) :=
    Finset.measurable_prod _ (fun j _ => hm.comp (by fun_prop))
  rw [gaussian_density, lintegral_withDensity_eq_lintegral_mul _ hφ hg']
  simpa only [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ hm (hg _), Pi.mul_apply, φ] using h

lemma gaussian_holder {n : ℕ} {q : ℝ} (hq : 1 < q) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (hT : (q • 1 - S).PosSemidef) (diag : ∀ i, S i i = 1)
    (f : Fin n → ℝ → ℝ≥0∞) (hm : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂(multivariateGaussian (0 : Space n) S)) ≤
      ∏ i, (∫⁻ y, (f i y)^q ∂(gaussianReal 0 1))^(1/q) := by
  let T := q • 1 - S
  let B : Fin n ⊕ Fin n → Space n →L[ℝ] ℝ :=
    Sum.elim (component S) (fun i => (Real.sqrt (q-1))⁻¹ • component T i)
  let w : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 1/q) (fun _ => (q-1)/q)
  let g : Fin n ⊕ Fin n → ℝ → ℝ≥0∞ := Sum.elim (fun i y => f i y ^ q) (fun _ _ => 1)
  have hq0 : 0 < q := by linarith
  have hw : ∀ i, 0 ≤ w i := by intro i; cases i <;> simp [w, hq0.le, sub_nonneg.mpr hq.le, div_nonneg]
  have sumw : ∑ i, w i = (n : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp [w, nsmul_eq_mul]
    field_simp
    ring
  have hg : ∀ i, Measurable (g i) := by
    intro i; cases i with
    | inl j => exact (hm j).pow_const _
    | inr j => exact measurable_const
  obtain ⟨hB,hF⟩ := frame_norm hq S hS hT diag
  have h := gaussian_frame_inequality B w hw hB sumw hF g hg
  have hprod (x : Space n) :
      (∏ i, (g i (B i x))^w i) = ∏ i, f i ((rootMap S x) i) := by
    rw [Fintype.prod_sum_type]
    simp [g, B, w, component, ← ENNReal.rpow_mul, hq0.ne']
  simp_rw [hprod] at h
  have hmprod : Measurable (fun x : Space n => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ (fun i _ => (hm i).comp (by fun_prop))
  rw [multivariateGaussian, lintegral_map hmprod (by fun_prop)]
  rw [Fintype.prod_sum_type] at h
  simpa [g,w,rootMap] using h

end MO2628

end

section

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace MO2628
noncomputable abbrev normal := gaussianReal 0 1
noncomputable def moment (s : ℝ) : ℝ := ∫ x, |x| ^ s ∂normal
noncomputable abbrev logAbs (x : ℝ) := log |x|
private noncomputable abbrev scale := (sqrt (2 * Real.pi))⁻¹

lemma moment_eval {s : ℝ} (hs : -1 < s) :
    moment s = scale * ((1 / 2 : ℝ) ^ (-(s+1)/2)) * Gamma ((s+1)/2) := by
  unfold moment normal
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun x => gaussianPDF_lt_top)]
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
  let f (x : ℝ) := x ^ s * exp (-(1/2 : ℝ) * x ^ (2 : ℝ))
  have he (x : ℝ) : gaussianPDFReal 0 1 x * |x| ^ s = scale * f |x| := by
    simp only [f, scale, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, rpow_two, sq_abs]
    ring_nf
  simp_rw [he]
  rw [integral_const_mul, integral_comp_abs (f := f)]
  unfold f
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num : 0 < (2:ℝ)) hs (by norm_num : 0 < (1/2:ℝ))]
  ring

lemma moment_pos {s : ℝ} (hs : -1 < s) : 0 < moment s := by
  rw [moment_eval hs]
  exact mul_pos (mul_pos (by unfold scale; positivity) (rpow_pos_of_pos (by norm_num) _))
    (Gamma_pos_of_pos (by linarith))

lemma moment_step {s : ℝ} (hs : 0 ≤ s) : moment (s+2) = (s+1)*moment s := by
  rw [moment_eval (by linarith : -1 < s+2), moment_eval (by linarith : -1 < s)]
  rw [show (s+2+1)/2 = (s+1)/2+1 by ring, Gamma_add_one (by linarith)]
  rw [show -(s+2+1)/2 = -(s+1)/2 + (-1) by ring, rpow_add (by norm_num), rpow_neg_one]
  ring

private lemma mgf_eq_moment (s : ℝ) : mgf logAbs normal s = moment s := by
  apply integral_congr_ae
  let : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  filter_upwards [normal.ae_ne 0] with x hx
  change exp (s * log |x|) = |x| ^ s
  rw [rpow_def_of_pos (abs_pos.mpr hx), mul_comm]

private lemma interior_moments {s : ℝ} (hs : -1 < s) :
    s ∈ interior (integrableExpSet logAbs normal) := by
  apply interior_mono (s := Ioi (-1 : ℝ)) _ (by simpa using hs)
  intro t ht
  change Integrable _ _
  by_contra hi
  have hz : mgf logAbs normal t = 0 := integral_undef hi
  exact (moment_pos ht).ne' ((mgf_eq_moment t).symm.trans hz)

lemma scalar_exists :
    ∃ K : ℝ, ∀ s : ℝ, 0 ≤ s → moment s ≤ exp (OMA.S_mo_2628.bconst*s + K*s^2) := by
  let F := cgf logAbs normal
  let b := OMA.S_mo_2628.bconst
  have hF (x : ℝ) : F x = log (moment x) := by simp [F, cgf, mgf_eq_moment]
  have hd : deriv F 0 = b := by
    simpa [F, b, OMA.S_mo_2628.bconst] using (deriv_cgf_zero (interior_moments (by norm_num : (-1:ℝ)<0)))
  have hcont : ContDiffOn ℝ 2 F (Icc 0 2) := by
    exact (analyticOn_cgf.mono (fun x hx => interior_moments (by linarith [hx.1]))).contDiffOn
      (uniqueDiffOn_Icc (by norm_num))
  obtain ⟨D, hD⟩ := exists_taylor_mean_remainder_bound (n := 1) (by norm_num : (0:ℝ) ≤ 2) hcont
  have hzero : F 0 = 0 := by simp [F]
  have hdw : derivWithin F (Icc 0 2) 0 = b := by
    rw [← hd]
    exact (analyticAt_cgf (interior_moments (by norm_num : (-1:ℝ)<0))).differentiableAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num) 0 (by simp))
  have hsmall (x : ℝ) (hx : x ∈ Icc 0 2) : F x ≤ b*x + D*x^2 := by
    have hh := hD x hx
    simp [taylorWithinEval_succ, hzero, hdw, iteratedDerivWithin_one] at hh
    linarith [le_abs_self (F x - x*b)]
  let K := max D (max 1 |b|)
  have hkD : D ≤ K := le_max_left _ _
  have hk1 : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hkb : |b| ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hstep (x : ℝ) (hx : 0 ≤ x) : F (x+2) = F x + log (x+1) := by
    rw [hF, hF, moment_step hx, log_mul (by linarith) (moment_pos (by linarith)).ne', add_comm]
  have hn (k : ℕ) : ∀ x : ℝ, 0 ≤ x → x ≤ 2*k → F x ≤ b*x + K*x^2 := by
    induction k with
    | zero =>
      intro x hx hl
      have : x = 0 := by simpa using le_antisymm (by simpa using hl) hx
      simp [this,hzero]
    | succ k ih =>
      intro x hx hl
      by_cases hx2 : x ≤ 2
      · exact (hsmall x ⟨hx,hx2⟩).trans (by gcongr)
      · set y := x-2
        have hy : 0 ≤ y := by dsimp [y]; linarith
        have hyk : y ≤ 2*k := by dsimp [y]; push_cast at hl; linarith
        have hyx : x = y+2 := by dsimp [y];ring
        rw [hyx, hstep y hy]
        have hi := ih y hy hyk
        have hl' := log_le_sub_one_of_pos (show 0<y+1 by linarith)
        nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hy, neg_abs_le b]
  refine ⟨K, fun s hs => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_ge s
  have hfinal := hn k s hs (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [hF] at hfinal
  exact (log_le_iff_le_exp (moment_pos (by linarith))).mp hfinal
end MO2628

end

section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Real Finset MO2628

theorem OMA.solution : type_of% @OMA.S_mo_2628.main := by
  intro c hc
  obtain ⟨K,hK⟩ := scalar_exists
  let q := rowConstant c
  have hq : 1 < q := by
    change 1 < 1 + 2 / (exp c - 1)
    have he : 1 < exp c := by simpa using exp_lt_exp.mpr hc
    linarith [div_pos (by norm_num : 0 < (2:ℝ)) (sub_pos.mpr he)]
  have hq0 : 0 < q := by linarith
  refine ⟨K*q, ?_⟩
  intro n S hS diag decay t ht
  let b := OMA.S_mo_2628.bconst
  let f (i : Fin n) (y : ℝ) := ENNReal.ofReal (|y| ^ t i)
  have hm : ∀ i, Measurable (f i) := by intro i; dsimp [f]; fun_prop
  have hh := gaussian_holder hq S hS (covariance_domination hc S hS decay) diag f hm
  have marg (i : Fin n) : (∫⁻ y, (f i y)^q ∂normal) ^ (1/q) ≤
      ENNReal.ofReal (exp (b*t i + (K*q)*(t i)^2)) := by
    have hs := mul_pos hq0 (ht i)
    have he (y : ℝ) : (f i y)^q = ENNReal.ofReal (|y|^(q*t i)) := by
      dsimp [f]
      rw [ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (abs_nonneg _) _) hq0.le,
        ← Real.rpow_mul (abs_nonneg _), mul_comm (t i)]
    have hi : Integrable (fun y : ℝ => |y|^(q*t i)) normal := by
      by_contra hni
      exact (moment_pos (by linarith : -1 < q*t i)).ne' (integral_undef hni)
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun y => rpow_nonneg (abs_nonneg _) _))]
    change ENNReal.ofReal (moment (q*t i)) ^ (1/q) ≤ _
    have hb := ENNReal.ofReal_le_ofReal (hK (q*t i) hs.le)
    calc
      _ ≤ _ := ENNReal.rpow_le_rpow hb (by positivity : 0 ≤ 1/q)
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le (by positivity), ← exp_mul]
        congr 2
        dsimp [b]
        field_simp
        <;> ring
  have H := hh.trans (Finset.prod_le_prod' (fun i _ => marg i))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le), ← exp_sum,
    sum_add_distrib, ← mul_sum, ← mul_sum] at H
  have hmreal : Measurable (fun x : Space n => ∏ i, |x i| ^ t i) :=
    Finset.measurable_prod _ (fun i _ => by fun_prop)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => Finset.prod_nonneg
    (fun i _ => rpow_nonneg (abs_nonneg _) _)) hmreal.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => rpow_nonneg (abs_nonneg _) _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal (exp_pos _).le)

end
