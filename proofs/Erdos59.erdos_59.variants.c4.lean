import FormalConjectures.ErdosProblems.«59»
import Mathlib

/-! A proof of the four-cycle enumeration bound in Erdős Problem 59.

The finite matching bound and the sharp count follow Tianchi Yang,
The number of C₄-free graphs (arXiv:2610.39595). The compression by links follows
Campos and Samotij (arXiv:2408.06617). The dense cover uses balanced
supersaturation in the manner of Morris and Saxton (arXiv:1309.2927).

The prime-interval proof adapts Lean code from PrimeNumberTheoremAnd.
Copyright the PrimeNumberTheoremAnd contributors. Licensed under Apache-2.0.
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
This adaptation uses the source as ported in plby/lean-proofs at
8822f7ddef30fadbd92e1c6ab4ed897af356af5e. It trims the code to the weak prime
number theorem, uses explicit proofs where the source relied on tactic
attributes or elaborator options, and adds the relative prime-interval bound.
-/

/-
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
-/

section

section

namespace Function

variable {α : Type*} [Zero α]

end Function

end

section

open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']


theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics

end

section

open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end

section

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

theorem ext_fun {f g : CS n E} (h : ∀ x, f x = g x) : f = g := by
  obtain ⟨F, _, _⟩ := f
  obtain ⟨G, _, _⟩ := g
  have he : F = G := funext h
  subst G
  rfl

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  apply ext_fun
  intro x
  exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  apply ext_fun
  intro v
  by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • f.deriv (R⁻¹ • x)) x := by
  simpa [deriv_scale'] using hasDerivAt (f.scale R) x

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih =>
      have hderiv : ⇑(SchwartzMap.derivCLM ℝ ℂ f) = _root_.deriv (f : ℝ → ℂ) := by
        funext x
        exact SchwartzMap.derivCLM_apply (𝕜 := ℝ) (F := ℂ) f x
      simpa [iteratedDeriv_succ', hderiv] using
        ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

set_option maxHeartbeats 800000 in
-- The dominated-convergence proof below needs more heartbeats in Lean 4.32.
theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    simpa [h, h', CS.deriv_scale'] using
      (CS.hasDerivAt_scale (g : CS 2 ℝ) R v).const_sub 1
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1]
        convert (l5.add l7).deriv using 1
        · congr 1
        · ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by
        change _root_.deriv g.toFun =ᶠ[𝓝 0] 0
        refine g.zero.deriv.trans ?_
        simp
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by
        change _root_.deriv g'.toFun =ᶠ[𝓝 0] 0
        refine evg'.deriv.trans ?_
        simp
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · rw [Filter.ZeroAtFilter]
        simpa [h] using ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end

section

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp z.norm_coe

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by
      simp only [Circle.norm_coe, one_add_one_eq_two]
      exact le_rfl)⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  simp [fourier_real_eq, ← integral_const_mul, Real.fourierChar, Circle.exp,
    ← smul_mul_assoc, mul_smul_comm]

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end

section

open ArithmeticFunction hiding log
open Nat hiding log
open Finset Topology
open BigOperators Filter Real Asymptotics
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev

noncomputable abbrev nth_prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

noncomputable abbrev nth_prime' (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

noncomputable abbrev Psi (x : ℝ) : ℝ := ψ x

noncomputable def M (x : ℝ) : ℝ :=
  ∑ n ∈ Iic ⌊x⌋₊, (μ n : ℝ)

noncomputable abbrev nth_prime_gap (n : ℕ) : ℕ :=
  nth_prime (n + 1) - nth_prime n

def prime_gap_record (p g : ℕ) : Prop :=
  ∃ n, nth_prime n = p ∧ nth_prime_gap n = g ∧
    ∀ k, nth_prime k < p → nth_prime_gap k < g

noncomputable def first_gap (g : ℕ) : ℕ :=
  by
    classical
    exact
      if h : ∃ n, nth_prime_gap n = g then
        nth_prime (Nat.find h)
      else 0

def first_gap_record (g P : ℕ) : Prop :=
  first_gap g = P ∧
    ∀ g' ∈ Finset.Ico 1 g,
      Even g' ∨ g' = 1 → first_gap g' ∈ Set.Ico 1 P

def HasPrimeInInterval (x h : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p ≤ x + h

def HasPrimeInInterval.log_thm (X₀ : ℝ) (k : ℝ) :=
  ∀ x ≥ X₀, HasPrimeInInterval x (x / (log x) ^ k)

noncomputable def pi (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊

noncomputable def pi_star (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 1 ⌊x⌋₊, (Λ n : ℝ) / n

noncomputable def li (x : ℝ) : ℝ :=
  lim ((𝓝[>] (0 : ℝ)).map (fun ε ↦
    ∫ t in Set.diff (Set.Ioc 0 x) (Set.Ioo (1 - ε) (1 + ε)),
      1 / log t))

noncomputable def Li (x : ℝ) : ℝ := ∫ t in 2..x, 1 / log t

noncomputable def Eψ (x : ℝ) : ℝ := |ψ x - x| / x

noncomputable def admissible_bound (A B C R : ℝ) (x : ℝ) :=
  A * (log x / R) ^ B * exp (-C * (log x / R) ^ ((1 : ℝ) / (2 : ℝ)))

def Eψ.classicalBound (A B C R x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eψ x ≤ admissible_bound A B C R x

def Eψ.bound (ε x₀ : ℝ) : Prop := ∀ x ≥ x₀, Eψ x ≤ ε

def Eψ.numericalBound (x₀ : ℝ) (ε : ℝ → ℝ) : Prop :=
  Eψ.bound (ε x₀) x₀

noncomputable def Eπ (x : ℝ) : ℝ :=
  |pi x - Li x| / (x / log x)

noncomputable def Eπ_star (x : ℝ) : ℝ :=
  |pi_star x - Li x| / (x / log x)

noncomputable def Eθ (x : ℝ) : ℝ := |θ x - x| / x

def Eθ.classicalBound (A B C R x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eθ x ≤ admissible_bound A B C R x

def Eθ.numericalBound (x₀ : ℝ) (ε : ℝ → ℝ) : Prop :=
  ∀ x ≥ x₀, Eθ x ≤ ε x₀

def Eπ.classicalBound (A B C R x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ x ≤ admissible_bound A B C R x

def Eπ.bound (ε x₀ : ℝ) : Prop := ∀ x ≥ x₀, Eπ x ≤ ε

def Eπ.numericalBound (x₀ : ℝ) (ε : ℝ → ℝ) : Prop :=
  Eπ.bound (ε x₀) x₀

def Eπ.vinogradovBound (A B C x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ x ≤
    A * (log x) ^ B * exp (-C * (log x) ^ (3 / 5) / (log (log x)) ^ (1 / 5))

def Eπ_star.classicalBound (A B C R x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ_star x ≤ admissible_bound A B C R x

def Eπ_star.bound (ε x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ_star x ≤ ε

def Eπ_star.numericalBound (x₀ : ℝ) (ε : ℝ → ℝ) : Prop :=
  Eπ_star.bound (ε x₀) x₀

def Eπ_star.vinogradovBound (A B C x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ_star x ≤
    A * (log x) ^ B * exp (-C * (log x) ^ (3 / 5) / (log (log x)) ^ (1 / 5))

lemma admissible_bound.mono
    (A B C R : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R) :
    AntitoneOn (admissible_bound A B C R)
      (Set.Ici (exp (R * (2 * B / C) ^ 2))) := by
  intro a ha b _ hab
  simp only [admissible_bound, mul_assoc]
  have hua : (2 * B / C) ^ 2 ≤ log a / R := by
    rw [le_div_iff₀ hR, mul_comm ((2 * B / C) ^ 2), ← log_exp (R * (2 * B / C) ^ 2)]
    exact log_le_log (exp_pos _) (Set.mem_Ici.mp ha)
  have huab : log a / R ≤ log b / R :=
    div_le_div_of_nonneg_right
      (log_le_log ((exp_pos _).trans_le (Set.mem_Ici.mp ha)) hab) hR.le
  have hua₀ : 0 < log a / R :=
    lt_of_lt_of_le (by positivity) hua
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [rpow_def_of_pos (hua₀.trans_le huab), rpow_def_of_pos hua₀,
    ← exp_add, ← exp_add, exp_le_exp]
  let sa := (log a / R) ^ ((1 : ℝ) / 2)
  let sb := (log b / R) ^ ((1 : ℝ) / 2)
  rw [show log (log b / R) = 2 * log sb from by
      grind [log_rpow (hua₀.trans_le huab) ((1 : ℝ) / 2)],
    show log (log a / R) = 2 * log sa from by
      grind [log_rpow hua₀ ((1 : ℝ) / 2)]]
  have hsab : sa ≤ sb :=
    rpow_le_rpow (le_trans (by positivity) hua) huab (by positivity)
  have : 2 * B / C ≤ sa := by
    rw [show (2 * B / C : ℝ) = ((2 * B / C) ^ 2) ^ ((1 : ℝ) / 2) from by
      rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]
      norm_num [rpow_one]]
    exact rpow_le_rpow (by positivity) hua (by positivity)
  suffices h : AntitoneOn (fun t ↦ 2 * B * log t - C * t) (Set.Ici (2 * B / C)) by
    grind [h (Set.mem_Ici.mpr this) (Set.mem_Ici.mpr (this.trans hsab)) hsab]
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact ((continuousOn_const.mul (continuousOn_log.mono fun t ht ↦
        ne_of_gt ((div_pos (by positivity) hC).trans_le ht))).sub
      (continuousOn_const.mul continuousOn_id))
  · intro t ht
    rw [interior_Ici] at ht
    exact (((hasDerivAt_log ((div_pos (by positivity) hC).trans ht).ne').const_mul _).sub
      ((hasDerivAt_id t).const_mul C)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have hdt : HasDerivAt (fun t ↦ 2 * B * log t - C * t) (2 * B * t⁻¹ - C * 1) t :=
      ((hasDerivAt_log ((div_pos (by positivity) hC).trans ht).ne').const_mul _).sub
        ((hasDerivAt_id t).const_mul C)
    rw [hdt.deriv, mul_one, sub_nonpos, ← div_eq_mul_inv,
      div_le_iff₀ ((div_pos (by positivity) hC).trans ht)]
    linarith [(div_lt_iff₀ hC).mp ht, mul_comm C t]

end

section

open MeasureTheory Set Real
open scoped ContDiff

lemma zz0t {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]


end

section

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

@[simp] lemma W21.ofCS2_toFun (ψ : CS 2 ℂ) : (W21.ofCS2 ψ).toFun = ψ.toFun := rfl

@[simp] lemma W21.ofCS2_apply (ψ : CS 2 ℂ) (x : ℝ) : (W21.ofCS2 ψ : W21) x = ψ x := rfl

@[simp] lemma W21.sub_toFun (f g : W21) : (f - g).toFun = f.toFun - g.toFun := rfl


noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

-- TODO - add to mathlib

lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp



lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    change Measurable (fun z : ℝ × ℝ ↦
      ((rexp (-z.1 * (σ' - 1))) : ℂ) *
        (((fourierChar (-(z.2 * (z.1 / (2 * π))))) : ℂ) * ψ z.2))
    have hcoe : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
    have hchar : Measurable (fun z : ℝ × ℝ ↦ ((fourierChar (-(z.2 * (z.1 / (2 * π))))) : ℂ)) :=
      (hcoe.comp Real.continuous_fourierChar).measurable.comp (by fun_prop)
    have hreal : Measurable (fun z : ℝ × ℝ ↦ ((rexp (-z.1 * (σ' - 1))) : ℂ)) := by fun_prop
    exact hreal.mul (hchar.mul (hcont.comp measurable_snd))
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t

  conv_lhs =>
    enter [2]
    ext u
    rw [Circle.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  conv =>
    lhs
    enter [2]
    ext a
    rw [Real.fourierChar_apply]
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I + -↑u * (↑σ' - 1) = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  have hexp (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u :=
    (add_comm _ _).trans (this u)
  simp_rw [hexp]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx


lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma zz0u (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    exact ((zz0u ψ).comp (continuous_id.div_const c)).aestronglyMeasurable
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)





lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simp only [LSeries.term, h, ↓reduceIte]
      exact continuous_const.div₀
        (continuous_const.cpow (by fun_prop) (fun x => by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- TODO nnabla is redundant -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  change cumsum (a * b) (n + 1) =
    cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * (fun i => b (i + 1) - b i)) n
  simpa using summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one, eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := by omega
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift, cumsum] using Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma zz0c {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply zz0c _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  · ext x
    simp only [Function.comp_apply]
    congr
    field_simp
    simp
  · rfl

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| zz0c _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (zz0c a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by
        simpa [Function.comp_def] using
          (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr e1.le),
      abs_of_nonneg (inv_nonneg.mpr e2.le)]
    exact inv_anti₀ e1 e3

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    change nabla d =O[atTop] (fun n => (Real.log n) ^ 2)
    simpa [d] using (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma zz0w (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a, div_eq_mul_inv] using IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (zz0w hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := zz0u ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)




lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · funext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm





lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := zz0t h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩



noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

noncomputable def pp' (a x : ℝ) : ℝ := a ^ 2 * (2 * (x + 1))

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    have hpow := l4.pow 2
    have hpow' : HasDerivAt ((fun t : ℝ => a * log t) ^ 2)
        (2 * a ^ 2 * t⁻¹ * log t) t := hpow.congr_deriv (by ring)
    exact hpow'.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Pi.pow_apply])
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    have hprod := (hasDerivAt_id' t).mul l2
    have hprod' : HasDerivAt (((fun x : ℝ => x) * fun t => 1 + (a * Real.log t) ^ 2))
        (pp a (log t)) t := by
      apply hprod.congr_deriv
      rw [show t * (2 * a ^ 2 * t⁻¹ * log t) = 2 * a ^ 2 * log t by
        rw [show t * (2 * a ^ 2 * t⁻¹ * log t) = (t * t⁻¹) * (2 * a ^ 2 * log t) by ring]
        rw [mul_inv_cancel₀ ht, one_mul]]
      simp only [pp]
      ring
    have hprod'' : HasDerivAt (fun t : ℝ => t * (1 + (a * Real.log t) ^ 2))
        (pp a (log t)) t :=
      hprod'.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Pi.mul_apply])
    exact hprod''.congr_deriv (by
      simp only [pp]
      ring)
  change HasDerivAt (fun t : ℝ => (t * (1 + (a * log t) ^ 2))⁻¹) (hh' a t) t
  apply (l1.inv e1).congr_deriv
  simp only [hh', pp, hh]
  field_simp [inv_eq_one_div, e1, ht]
  ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · have : 0 < 1 / (2 * π) := by positivity
    linarith
  · rw [div_lt_iff₀ (by positivity : 0 < 2 * π)]
    have hπ : (2 : ℝ) ≤ π := two_le_pi
    nlinarith

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa [cumsum] using hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    have hcomm :
        (∑ i ∈ Finset.range (n - 1), (g i - g (i + 1)) * (C * (↑i + 1))) =
          ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) := by
      simp [smul_eq_mul, mul_comm, mul_left_comm]
    rw [hcomm]
    refine le_of_eq ?_
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 =>
      convert cancel_aux' hf hg hf' hg' (n + 2) using 1
      · simp [cumsum, Finset.sum_range_succ, add_comm, add_left_comm]
      · simp [cumsum_succ, Nat.cast_add, Nat.cast_ofNat, add_assoc, add_comm]
        ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by
      simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  rw [← intervalIntegral.integral_add_adjacent_intervals]
  · exact _root_.add_le_add l1 l3
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have hder :
        HasDerivAt (fun t => log (t / c)) ((x / c)⁻¹ * (1 / c)) x :=
      @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _
        (l3 (x / c) (by positivity)) (l4 x)
    have heq : c / x * c⁻¹ = x⁻¹ := by
      field_simp [hc.ne', hx.ne']
    simpa [heq] using hder
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    have hder := (l1 x hx).const_mul (a * c / b)
    have heq :
        (a * c / b) * ((1 + (b * log (x / c)) ^ 2)⁻¹ * (b * x⁻¹)) = g' x := by
      simp only [g']
      field_simp [inv_eq_one_div, hb.ne', hc.ne', hx.ne']
    simpa [g, heq] using hder
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  refine (cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n).trans ?_
  apply mul_le_mul_of_nonneg_left ?_ l3
  simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  have hsum_ico :
      (∑ x_1 ∈ Finset.Ico 1 n,
          if x_1 = 0 then 1 else x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x)) =
        ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have : i ≠ 0 := by omega
    simp [this]
  rw [hsum_ico]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa [one_div, mul_inv_rev] using (this.mono_set Ioi_subset_Ici_self).integrable

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  calc
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖
        = ‖f i / i‖ * ‖𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ := by
          rw [norm_mul]
    _ ≤ ‖f i / i‖ * (W21.norm ψ * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
            (norm_nonneg (f i / i))
    _ = W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
          simp only [Complex.norm_div, RCLike.norm_natCast]
          ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using zz0w hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using zz0w hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  calc
    (∑' (i : ℕ), ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖)
        ≤ ∑' (i : ℕ),
            W21.norm ψ * (‖f i‖ / ↑i * (1 + (1 / (2 * π) * Real.log (↑i / x)) ^ 2)⁻¹) :=
          Summable.tsum_mono l1 (by simpa [smul_eq_mul] using l5.const_smul (W21.norm ψ)) l6
    _ = W21.norm ψ *
          ∑' (i : ℕ), ‖f i‖ / ↑i * (1 + (1 / (2 * π) * Real.log (↑i / x)) ^ 2)⁻¹ := by
          simpa [smul_eq_mul] using Summable.tsum_const_smul (W21.norm ψ) l5

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · exact (((zz0u ψ).comp (continuous_id.div_const (2 * π))).norm).aestronglyMeasurable
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring


lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    change ‖S x (ψ - W21.ofCS2 (Ψ R)).toFun‖ < ε / 2
    have : 0 < 1 + M := by positivity
    have hbound :
        ‖S x (ψ - W21.ofCS2 (Ψ R)).toFun‖ ≤
          W21.norm (ψ - W21.ofCS2 (Ψ R)).toFun * M := by
      simpa [S, S1, S2, M] using @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply hbound.trans_lt
    have hnorm :
        W21.norm (ψ - W21.ofCS2 (Ψ R)).toFun = W21.norm (ψ.toFun - (Ψ R).toFun) := by
      simp [W21.ofCS2]
    rw [hnorm]
    have hMle : M ≤ 1 + M := by linarith
    apply (mul_le_mul_of_nonneg_left hMle W21.norm_nonneg).trans_lt
    calc
      W21.norm (ψ.toFun - (Ψ R).toFun) * (1 + M)
          < (ε / 2 / (1 + M)) * (1 + M) := mul_lt_mul_of_pos_right hRψ this
      _ = ε / 2 := by field_simp [this.ne']

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'





-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f




noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]



lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    have hprod : HasCompactSupport
        (((fun x : ℝ => cexp (2 * ↑π * ↑x)) * fun x => Ψ (rexp (2 * π * x)))) :=
      (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
    rw [hasCompactSupport_iff_eventuallyEq] at hprod ⊢
    exact hprod.mono fun x hx => by
      simpa [h, Pi.mul_apply] using hx
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma zz0s {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := zz0t l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := zz0t l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @zz0s A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume (Function.support ψ ∩ Ioi 0) := by
      calc
        (1 : ENNReal) = volume (Ico (1 : ℝ) 2) := by
          simp [Real.volume_Ico]
          norm_num
        _ ≤ volume (Function.support ψ ∩ Ioi 0) := volume.mono r4
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this


lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := zz0s hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := zz0s hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith



lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`



/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    rw [Finset.range_eq_Ico] ; symm ; rw [Finset.range_eq_Ico]
    exact Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
      (Nat.ceil_le.mpr (mul_le_of_le_one_left N.cast_nonneg hε))
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [Real.dist_eq, ← S_sub_S h2.2] using l2.trans_lt h1

set_option maxHeartbeats 1000000 in
-- The Wiener-Ikehara argument below combines several long asymptotic estimates,
-- and the final proof search exceeds Lean's default heartbeat limit.
theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  have h_event : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (S f ε) atTop (𝓝 (A * (1 - ε))) := by
    have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    intro ε hε
    have hdisc := WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
    exact hdisc.congr' (Eventually.of_forall fun N => by simp [S])
  have hlim : Tendsto (fun ε : ℝ => A * (1 - ε)) (𝓝[>] 0) (𝓝 A) := by
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hε.const_sub 1).const_mul A
  have hmain : Tendsto (S f 0) atTop (𝓝 A) :=
    (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto h_event hlim
  exact hmain.congr' (Eventually.of_forall fun N => by simp [S, cumsum])

theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith


-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)

theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_ofPred_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end

section

open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact sub_isLittleO huv hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · change Tendsto (fun x : ℝ => (∑ n ∈ Icc 0 ⌊x⌋₊, Λ n) / (⌊x⌋₊ : ℝ))
          atTop (nhds 1)
        simpa [Function.comp_def, Finset.Iic_eq_Icc] using
          Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_ofPred_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

/-- `√x · log x = o(x)` as `x → ∞`. -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2
      · rfl
      · rfl
      · rw [← sqrt_eq_rpow, div_sqrt, sqrt_eq_rpow]
  exact this

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · convert isLittleO_sqrt_mul_log.const_mul_left 2 using 1
    · rfl
    · rfl
    · ext x
      ring
    · ext x
      rfl

end

open Filter Asymptotics
open scoped Topology Chebyshev

theorem erdos59_prime_between {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) < (1 + ε) * x := by
  let b : ℝ := 1 + ε / 2
  have hb : 1 < b := by dsimp [b]; linarith
  have hb' : 0 < b := by linarith
  have hθ : Tendsto (fun x ↦ θ x / x) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp chebyshev_asymptotic
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hx.ne'
  have hbx : Tendsto (fun x : ℝ ↦ b * x) atTop atTop := tendsto_id.const_mul_atTop hb'
  have hsmall : (1 + b) / (2 * b) < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hlarge : 1 < (1 + b) / 2 := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), hθ.eventually (eventually_lt_nhds hlarge),
    (hθ.comp hbx).eventually (eventually_gt_nhds hsmall)] with x hx hlo hhi
  change (1 + b) / (2 * b) < θ (b * x) / (b * x) at hhi
  have hθlt : θ x < θ (b * x) := by
    have hbelow := (div_lt_iff₀ hx).mp hlo
    have habove := (lt_div_iff₀ (mul_pos hb' hx)).mp hhi
    have he : (1 + b) / (2 * b) * (b * x) = (1 + b) / 2 * x := by
      field_simp
    rw [he] at habove
    exact hbelow.trans habove
  by_contra! hn
  have he : Nat.primesLE ⌊b * x⌋₊ = Nat.primesLE ⌊x⌋₊ := by
    ext q
    simp only [Nat.mem_primesLE]
    rw [Nat.le_floor_iff (mul_pos hb' hx).le, Nat.le_floor_iff hx.le]
    constructor
    · rintro ⟨hqx, hq⟩
      have hq' : (q : ℝ) < (1 + ε) * x := hqx.trans_lt
        (mul_lt_mul_of_pos_right (by dsimp [b]; linarith) hx)
      exact ⟨le_of_not_gt (fun hl ↦ hq'.not_ge (hn q hq hl)), hq⟩
    · rintro ⟨hqx, hq⟩
      exact ⟨hqx.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hb.le) hx.le]), hq⟩
  apply hθlt.ne
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, he]

end

section

open Filter Finset SimpleGraph

namespace Erdos59C4

/-- The normalization in the sharp counting and extremal estimates. -/
noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt n

theorem zz0f (n : ℕ) : 0 ≤ scale n := by
  unfold scale
  positivity

/-- Combine a sharp counting bound and the matching extremal lower bound. -/
theorem target_of_bounds
    (count : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Erdos59.numFree (cycleGraph 4) n : ℝ) ≤ 2 ^ ((1 / 2 + δ) * scale n))
    (extremal : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (1 / 2 - δ) * scale n ≤ (extremalNumber n (cycleGraph 4) : ℝ)) :
    type_of% @Erdos59.erdos_59.variants.c4 := by
  intro ε hε
  let δ : ℝ := ε / (2 * (2 + ε))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hidentity : 1 / 2 + δ = (1 + ε) * (1 / 2 - δ) := by
    dsimp [δ]
    field_simp
    ring
  filter_upwards [count δ hδ, extremal δ hδ] with n hn he
  refine hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [hidentity, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

variable {V W : Type*}

/-- A four-cycle supplies two distinct common neighbors of its opposite vertices. -/
theorem zz0a (G : SimpleGraph V)
    (h : ∀ ⦃a b x y : V⦄, a ≠ b → G.Adj a x → G.Adj b x →
      G.Adj a y → G.Adj b y → x = y) :
    (cycleGraph 4).Free G := by
  intro ⟨f⟩
  have h02 : f (0 : Fin 4) ≠ f (2 : Fin 4) := f.injective.ne (by decide)
  have h13 : f (1 : Fin 4) ≠ f (3 : Fin 4) := f.injective.ne (by decide)
  exact h13 (h h02
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 1))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)))

/-- Two distinct common neighbors of distinct vertices give a copy of the four-cycle. -/
theorem zz02 {G : SimpleGraph V} (h : (cycleGraph 4).Free G)
    {a b x y : V} (hab : a ≠ b) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  by_contra hxy
  let f : Fin 4 → V := ![a, x, b, y]
  have hax' := hax.ne
  have hbx' := hbx.ne
  have hay' := hay.ne
  have hby' := hby.ne
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f]
  apply h
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  have hpattern : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
      (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨
      (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 2) := by decide
  intro i j hij
  rcases hpattern i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hax
  · exact hbx
  · exact hay
  · exact hby
  · exact hax.symm
  · exact hbx.symm
  · exact hay.symm
  · exact hby.symm

/-- The affine polarity graph over a field, with loops omitted. -/
def affineGraph (F : Type*) [Field F] : SimpleGraph (F × F) where
  Adj v w := v ≠ w ∧ v.2 + w.2 = v.1 * w.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [add_comm, mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem affine_unique_common_neighbor {F : Type*} [Field F] {a b x y : F × F}
    (hab : a ≠ b) (hax : (affineGraph F).Adj a x) (hbx : (affineGraph F).Adj b x)
    (hay : (affineGraph F).Adj a y) (hby : (affineGraph F).Adj b y) : x = y := by
  have hax' := hax.2
  have hbx' := hbx.2
  have hay' := hay.2
  have hby' := hby.2
  have hfirst : a.1 ≠ b.1 := by
    intro he
    apply hab
    apply Prod.ext he
    rw [he] at hax'
    exact add_right_cancel (hax'.trans hbx'.symm)
  have hprod : (a.1 - b.1) * (x.1 - y.1) = 0 := by
    linear_combination -hax' + hbx' + hay' - hby'
  have hxy : x.1 = y.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hfirst))
  apply Prod.ext hxy
  rw [hxy] at hax'
  exact add_left_cancel (hax'.trans hay'.symm)

open scoped Classical in
theorem affine_degree_lower (F : Type*) [Field F] [Fintype F] (v : F × F) :
    Fintype.card F - 1 ≤ (affineGraph F).degree v := by
  have hcard : (univ.erase v.1).card = Fintype.card F - 1 := by simp
  rw [← card_neighborFinset_eq_degree, ← hcard]
  refine Finset.card_le_card_of_injOn (fun t : F ↦ (t, v.1 * t - v.2)) ?_ ?_
  · intro t ht
    have ht' : t ≠ v.1 := Finset.ne_of_mem_erase ht
    exact (mem_neighborFinset _ _ _).mpr <|
      ⟨fun h ↦ ht' (congrArg Prod.fst h).symm, by ring⟩
  · intro x _ y _ hxy
    exact congrArg Prod.fst hxy

/-- Adding isolated vertices preserves the common-neighbor condition. -/
theorem c4_free_map {G : SimpleGraph V} (h : (cycleGraph 4).Free G) (e : V ↪ W) :
    (cycleGraph 4).Free (G.map e) := by
  apply zz0a
  intro a b x y hab hax hbx hay hby
  obtain ⟨a', x', hax', rfl, rfl⟩ := (SimpleGraph.map_adj e G a x).mp hax
  obtain ⟨b', x'', hbx', rfl, hxx⟩ := (SimpleGraph.map_adj e G b (e x')).mp hbx
  have hxx' := e.injective hxx
  subst x''
  obtain ⟨a'', y', hay', haa, rfl⟩ := (SimpleGraph.map_adj e G (e a') y).mp hay
  have haa' := e.injective haa
  subst a''
  rw [SimpleGraph.map_adj_apply] at hby
  exact congrArg e (zz02 h (fun he ↦ hab (congrArg e he))
    hax' hbx' hay' hby)

open scoped Classical in
theorem extremal_lower_of_field (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hn : Fintype.card F ^ 2 ≤ n) :
    Fintype.card F ^ 2 * (Fintype.card F - 1) ≤ 2 * extremalNumber n (cycleGraph 4) := by
  let G := affineGraph F
  have hcard : Fintype.card (F × F) = Fintype.card F ^ 2 := by
    rw [Fintype.card_prod, pow_two]
  let e : (F × F) ↪ Fin n := (Function.Embedding.nonempty_of_card_le (by simpa [hcard] using hn)).some
  have hfree : (cycleGraph 4).Free (G.map e) :=
    c4_free_map (zz0a G (fun _ _ _ _ ↦
      affine_unique_common_neighbor)) e
  have he := card_edgeFinset_le_extremalNumber hfree
  rw [card_edgeFinset_map e G, Fintype.card_fin] at he
  calc
    _ = ∑ _v : F × F, (Fintype.card F - 1) := by simp [hcard]
    _ ≤ ∑ v, G.degree v := Finset.sum_le_sum (fun v _ ↦ affine_degree_lower F v)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left 2 he

theorem extremal_lower_of_prime {q n : ℕ} (hq : q.Prime) (hn : q ^ 2 ≤ n) :
    q ^ 2 * (q - 1) ≤ 2 * extremalNumber n (cycleGraph 4) := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  simpa [hcard] using extremal_lower_of_field (ZMod q) (by simpa [hcard] using hn)

/-- Graphs counted inside a spanning host graph. -/
def freeIn (G : SimpleGraph V) : Set (SimpleGraph V) :=
  {I | I ≤ G ∧ (cycleGraph 4).Free I}

theorem numFree_le_sum_of_cover {n : ℕ} (C : Finset (SimpleGraph (Fin n)))
    (cover : ∀ I : SimpleGraph (Fin n), (cycleGraph 4).Free I → ∃ G ∈ C, I ≤ G) :
    Erdos59.numFree (cycleGraph 4) n ≤ ∑ G ∈ C, (freeIn G).ncard := by
  unfold Erdos59.numFree
  refine (Set.ncard_le_ncard (t := ⋃ G ∈ C, freeIn G) ?_).trans
    (C.set_ncard_biUnion_le freeIn)
  intro I hI
  obtain ⟨G, hG, hIG⟩ := cover I hI
  exact Set.mem_iUnion₂.mpr ⟨G, hG, hIG, hI⟩

open scoped Classical in
theorem count_of_sparse_cover
    (containers : ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ C : Finset (SimpleGraph (Fin n)), (C.card : ℝ) ≤ 2 ^ (η * scale n) ∧
        (∀ G ∈ C, (G.edgeFinset.card : ℝ) ≤ c * scale n) ∧
        ∀ I : SimpleGraph (Fin n), (cycleGraph 4).Free I → ∃ G ∈ C, I ≤ G)
    (sparse : ∀ c : ℝ, 0 < c → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), (G.edgeFinset.card : ℝ) ≤ c * scale n →
        ((freeIn G).ncard : ℝ) ≤ 2 ^ ((1 / 2 + η) * scale n)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Erdos59.numFree (cycleGraph 4) n : ℝ) ≤ 2 ^ ((1 / 2 + δ) * scale n) := by
  intro δ hδ
  obtain ⟨c, hc, hC⟩ := containers (δ / 2) (by positivity)
  filter_upwards [hC, sparse c hc (δ / 2) (by positivity)] with n hCn hSn
  obtain ⟨C, hcard, hsize, hcover⟩ := hCn
  calc
    _ ≤ ∑ G ∈ C, ((freeIn G).ncard : ℝ) := by
      exact_mod_cast numFree_le_sum_of_cover C hcover
    _ ≤ ∑ _G ∈ C, (2 : ℝ) ^ ((1 / 2 + δ / 2) * scale n) :=
      Finset.sum_le_sum (fun G hG ↦ hSn G (hsize G hG))
    _ = (C.card : ℝ) * 2 ^ ((1 / 2 + δ / 2) * scale n) := by simp
    _ ≤ 2 ^ (δ / 2 * scale n) * 2 ^ ((1 / 2 + δ / 2) * scale n) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

/-- A sufficiently close prime below the square root supplies the sharp lower estimate. -/
theorem extremal_of_primes_near_sqrt
    (primes : ∀ α : ℝ, 0 < α → ∀ᶠ n : ℕ in atTop,
      ∃ q : ℕ, q.Prime ∧ q ^ 2 ≤ n ∧ (1 - α) * Real.sqrt n ≤ (q : ℝ)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (1 / 2 - δ) * scale n ≤ (extremalNumber n (cycleGraph 4) : ℝ) := by
  intro δ hδ
  let α := min (δ / 2) (1 / 4)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαδ : α ≤ δ / 2 := min_le_left _ _
  have hα₄ : α ≤ 1 / 4 := min_le_right _ _
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [primes α hα, tendsto_atTop.1 hsqrt (1 / α)] with n hq hlarge
  obtain ⟨q, hqprime, hqn, hq⟩ := hq
  have h1 : 1 ≤ α * Real.sqrt n := by
    rw [mul_comm]
    exact (div_le_iff₀ hα).1 hlarge
  have hq1 : (1 - 2 * α) * Real.sqrt n ≤ (q : ℝ) - 1 := by
    linarith
  have hp : (1 - 2 * δ) ≤ (1 - α) ^ 2 * (1 - 2 * α) := by
    nlinarith [mul_nonneg (sq_nonneg α) (show 0 ≤ 5 - 2 * α by linarith)]
  have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  have hex : (q : ℝ) ^ 2 * ((q : ℝ) - 1) ≤ 2 * (extremalNumber n (cycleGraph 4) : ℝ) := by
    have h := extremal_lower_of_prime hqprime hqn
    have hqpos : 1 ≤ q := hqprime.one_lt.le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hqpos,
      Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr h
  have hcompare : (1 - 2 * δ) * scale n ≤ 2 * (extremalNumber n (cycleGraph 4) : ℝ) :=
    calc
      _ ≤ ((1 - α) ^ 2 * (1 - 2 * α)) * scale n :=
        mul_le_mul_of_nonneg_right hp (zz0f n)
      _ = ((1 - α) * Real.sqrt n) ^ 2 * ((1 - 2 * α) * Real.sqrt n) := by
        unfold scale
        rw [mul_pow, hsq]
        ring
      _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 1) := by
        have hnonneg : 0 ≤ (1 - α) * Real.sqrt n :=
          mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        have hn₁ : 0 ≤ (1 - 2 * α) * Real.sqrt n :=
          mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        exact mul_le_mul (pow_le_pow_left₀ hnonneg hq 2) hq1 hn₁ (by positivity)
      _ ≤ _ := hex
  linarith

/-- The usual prime number theorem interval estimate supplies the extremal lower bound. -/
theorem primes_near_sqrt_of_prime_interval
    (prime_interval : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) < (1 + ε) * x)
    (α : ℝ) (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ,
      q.Prime ∧ q ^ 2 ≤ n ∧ (1 - α) * Real.sqrt n ≤ (q : ℝ) := by
  let γ : ℝ := min α (1 / 2)
  have hγ : 0 < γ := lt_min hα (by norm_num)
  have hγα : γ ≤ α := min_le_left _ _
  have hγ₂ : γ ≤ 1 / 2 := min_le_right _ _
  have hγc : 0 < 1 - γ := by linarith
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ (1 - γ) * Real.sqrt n) atTop atTop :=
    Tendsto.const_mul_atTop hγc hsqrt
  filter_upwards [ht.eventually (prime_interval γ hγ)] with n hn
  obtain ⟨q, hq, hlo, hhi⟩ := hn
  have hhi' : (q : ℝ) ≤ Real.sqrt n := by
    refine hhi.le.trans ?_
    have hnonneg := mul_nonneg (sq_nonneg γ) (Real.sqrt_nonneg (n : ℝ))
    nlinarith
  have hqn : q ^ 2 ≤ n := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ q) hhi' 2
    rw [Real.sq_sqrt (by positivity)] at h
    exact_mod_cast h
  exact ⟨q, hq, hqn, (mul_le_mul_of_nonneg_right (by linarith : 1 - α ≤ 1 - γ)
    (Real.sqrt_nonneg _)).trans hlo.le⟩

theorem sharp_extremal_lower_of_prime_interval
    (prime_interval : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) < (1 + ε) * x)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 - δ) * scale n ≤
      (extremalNumber n (cycleGraph 4) : ℝ) :=
  extremal_of_primes_near_sqrt (primes_near_sqrt_of_prime_interval prime_interval) δ hδ

end Erdos59C4

/- The weighted common-neighbor argument from Section 4.2 of Yang, arXiv:2610.39595. -/

open Finset SimpleGraph

namespace Erdos59C4

variable {V : Type*}

/-- A family of disjoint blocks at each vertex. The active blocks lie in its neighborhood,
and vertices in distinct active blocks are nonadjacent in the graph of diagonals. -/
structure NeighborBlocks (G D : SimpleGraph V) where
  part : V → V → Finset V
  adjacent : ∀ {a x}, x ∈ part a x → G.Adj a x
  eq_of_mem : ∀ {a x y}, y ∈ part a x → part a y = part a x
  same_of_adj : ∀ {a x y}, x ∈ part a x → y ∈ part a y →
    D.Adj x y → y ∈ part a x

namespace NeighborBlocks

open scoped Classical

variable {G D : SimpleGraph V} (P : NeighborBlocks G D)

/-- A block of size k contributes 1 / √k at each of its vertices. -/
noncomputable def weight (a x : V) : ℝ :=
  if x ∈ P.part a x then (Real.sqrt (P.part a x).card)⁻¹ else 0

theorem weight_nonneg (a x : V) : 0 ≤ P.weight a x := by
  unfold weight
  split <;> positivity

theorem weight_le_one (a x : V) : P.weight a x ≤ 1 := by
  unfold weight
  split
  · apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]
    exact_mod_cast Finset.card_pos.mpr ⟨x, ‹x ∈ P.part a x›⟩
  · norm_num

theorem weight_of_mem {a x y : V} (hy : y ∈ P.part a x) :
    P.weight a y = (Real.sqrt (P.part a x).card)⁻¹ := by
  have he := P.eq_of_mem hy
  have hy' : y ∈ P.part a y := he ▸ hy
  rw [weight, if_pos hy', he]

variable [Fintype V]

/-- Possible choices of distinct common neighbors that are nonadjacent in D. -/
noncomputable def lightPairs (G D : SimpleGraph V) (a b : V) : Finset (V × V) :=
  univ.filter fun (x, y) ↦ x ≠ y ∧ ¬D.Adj x y ∧
    G.Adj a x ∧ G.Adj b x ∧ G.Adj a y ∧ G.Adj b y

/-- The contribution of a pair of vertices with a light diagonal in the weighted sum. -/
theorem sum_weight_mul_le_one_add_lightPairs (a b : V) :
    ∑ x, P.weight a x * P.weight b x ≤ 1 + ((lightPairs G D a b).card : ℝ) := by
  let W : Finset V := univ.filter fun x ↦ x ∈ P.part a x ∧ x ∈ P.part b x
  have memW (x : V) : x ∈ W ↔ x ∈ P.part a x ∧ x ∈ P.part b x := by simp [W]
  have hsupport : ∑ x ∈ W, P.weight a x * P.weight b x =
      ∑ x, P.weight a x * P.weight b x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    by_cases ha : x ∈ P.part a x
    · have hb : x ∉ P.part b x := fun hb ↦ hx ((memW x).2 ⟨ha, hb⟩)
      simp [weight, hb]
    · simp [weight, ha]
  rw [← hsupport]
  by_cases hW : W.Nonempty
  · obtain ⟨z, hz⟩ := hW
    let S := P.part a z ∩ P.part b z
    have hSW : S ⊆ W := by
      intro x hx
      obtain ⟨hax, hbx⟩ := mem_inter.mp hx
      exact (memW x).2 ⟨P.eq_of_mem hax ▸ hax, P.eq_of_mem hbx ▸ hbx⟩
    have hzS : z ∈ S := mem_inter.mpr ((memW z).mp hz)
    have hnorm : ∑ x ∈ S, P.weight a x * P.weight b x ≤ 1 := by
      have hval : ∑ x ∈ S, P.weight a x * P.weight b x =
          (S.card : ℝ) * ((Real.sqrt (P.part a z).card)⁻¹ *
            (Real.sqrt (P.part b z).card)⁻¹) := by
        calc
          _ = ∑ _x ∈ S, (Real.sqrt (P.part a z).card)⁻¹ *
              (Real.sqrt (P.part b z).card)⁻¹ := by
            apply sum_congr rfl
            intro x hx
            rw [P.weight_of_mem (mem_inter.mp hx).1, P.weight_of_mem (mem_inter.mp hx).2]
          _ = _ := by simp
      rw [hval]
      have ha : 0 < Real.sqrt (P.part a z).card :=
        Real.sqrt_pos.2 (by exact_mod_cast card_pos.mpr ⟨z, (mem_inter.mp hzS).1⟩)
      have hb : 0 < Real.sqrt (P.part b z).card :=
        Real.sqrt_pos.2 (by exact_mod_cast card_pos.mpr ⟨z, (mem_inter.mp hzS).2⟩)
      have hla : Real.sqrt S.card ≤ Real.sqrt (P.part a z).card :=
        Real.sqrt_le_sqrt (by exact_mod_cast card_le_card inter_subset_left)
      have hlb : Real.sqrt S.card ≤ Real.sqrt (P.part b z).card :=
        Real.sqrt_le_sqrt (by exact_mod_cast card_le_card inter_subset_right)
      have hmul : (S.card : ℝ) ≤ Real.sqrt (P.part a z).card * Real.sqrt (P.part b z).card :=
        calc
          _ = Real.sqrt S.card * Real.sqrt S.card := (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ _ := mul_le_mul hla hlb (Real.sqrt_nonneg _) ha.le
      calc
        _ ≤ (Real.sqrt (P.part a z).card * Real.sqrt (P.part b z).card) *
              ((Real.sqrt (P.part a z).card)⁻¹ * (Real.sqrt (P.part b z).card)⁻¹) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = 1 := by field_simp
    have hcard : (W \ S).card ≤ (lightPairs G D a b).card := by
      refine card_le_card_of_injOn (fun x ↦ (z, x)) ?_ ?_
      · intro x hx
        have hx' := mem_sdiff.mp hx
        have hxW := (memW x).mp hx'.1
        have hzW := (memW z).mp hz
        have hne : z ≠ x := fun h ↦ hx'.2 (h ▸ hzS)
        have hD : ¬D.Adj z x := fun h ↦ hx'.2 (mem_inter.2
          ⟨P.same_of_adj hzW.1 hxW.1 h, P.same_of_adj hzW.2 hxW.2 h⟩)
        exact mem_filter.mpr ⟨mem_univ _, hne, hD, P.adjacent hzW.1, P.adjacent hzW.2,
          P.adjacent hxW.1, P.adjacent hxW.2⟩
      · intro x _ y _ hxy
        exact congrArg Prod.snd hxy
    have hout : ∑ x ∈ W \ S, P.weight a x * P.weight b x ≤
        ((lightPairs G D a b).card : ℝ) := by
      calc
        _ ≤ ∑ _x ∈ W \ S, (1 : ℝ) := sum_le_sum fun x _ ↦
          mul_le_one₀ (P.weight_le_one a x) (P.weight_nonneg b x) (P.weight_le_one b x)
        _ = ((W \ S).card : ℝ) := by simp
        _ ≤ _ := by exact_mod_cast hcard
    have hsplit := sum_sdiff hSW (f := fun x ↦ P.weight a x * P.weight b x)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hW, sum_empty]
    positivity

variable [DecidableRel G.Adj]

theorem sum_weight_le_degree (a : V) : ∑ x, P.weight a x ≤ (G.degree a : ℝ) := by
  rw [← card_neighborFinset_eq_degree]
  calc
    _ ≤ ∑ x, if x ∈ G.neighborFinset a then (1 : ℝ) else 0 := by
      refine sum_le_sum fun x _ ↦ ?_
      split
      · exact P.weight_le_one a x
      · have hx : x ∉ P.part a x := fun h ↦
          ‹x ∉ G.neighborFinset a› ((mem_neighborFinset G a x).2 (P.adjacent h))
        simp [weight, hx]
    _ = _ := by
      rw [← sum_filter]
      simp [neighborFinset_eq_filter]

theorem sum_sq_weight_le_degree (a : V) :
    ∑ x, P.weight a x ^ 2 ≤ (G.degree a : ℝ) := by
  refine (sum_le_sum (fun x _ ↦ ?_)).trans (P.sum_weight_le_degree a)
  nlinarith [mul_nonneg (P.weight_nonneg a x) (sub_nonneg.mpr (P.weight_le_one a x))]

variable [DecidableRel D.Adj]

/-- Ordered four-cycles whose two diagonals are nonedges of D. -/
noncomputable def orderedLightCycles (G D : SimpleGraph V) : ℕ :=
  ∑ a, ∑ b, if a ≠ b ∧ ¬D.Adj a b then (lightPairs G D a b).card else 0

/-- Weighted common-neighbor bound. Each light four-cycle contributes eight ordered tuples. -/
theorem squared_sum_weights_le (r : ℕ) (hD : ∀ a, D.degree a ≤ r) :
    (∑ a, ∑ x, P.weight a x) ^ 2 ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 2 +
        2 * ((r : ℝ) + 1) * (G.edgeFinset.card : ℝ) + orderedLightCycles G D) := by
  have hsquares : (∑ a, ∑ x, P.weight a x) ^ 2 ≤
      (Fintype.card V : ℝ) * (∑ a, ∑ b, ∑ x, P.weight a x * P.weight b x) := by
    rw [Finset.sum_comm]
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V))
      (f := fun x ↦ ∑ a, P.weight a x)
    rw [card_univ] at h
    refine h.trans_eq ?_
    congr 1
    simp_rw [pow_two, sum_mul, mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun a _ ↦ Finset.sum_comm
  refine hsquares.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hpoint (a b : V) : (∑ x, P.weight a x * P.weight b x) ≤
      (if a = b then (G.degree a : ℝ) else 0) +
      (if D.Adj a b then (G.degree a : ℝ) else 0) +
      (1 + (if a ≠ b ∧ ¬D.Adj a b then ((lightPairs G D a b).card : ℝ) else 0)) := by
    by_cases he : a = b
    · subst b
      simpa [← pow_two, D.irrefl] using (P.sum_sq_weight_le_degree a).trans
        (le_add_of_nonneg_right (b := (1 : ℝ)) zero_le_one)
    · by_cases hd : D.Adj a b
      · have hprod : ∑ x, P.weight a x * P.weight b x ≤ (G.degree a : ℝ) := by
          refine (sum_le_sum (fun x _ ↦ ?_)).trans (P.sum_weight_le_degree a)
          exact mul_le_of_le_one_right (P.weight_nonneg a x) (P.weight_le_one b x)
        simpa [he, hd] using hprod.trans (le_add_of_nonneg_right (b := (1 : ℝ)) zero_le_one)
      · simpa [he, hd] using P.sum_weight_mul_le_one_add_lightPairs a b
  refine (sum_le_sum (fun a _ ↦ sum_le_sum (fun b _ ↦ hpoint a b))).trans ?_
  simp_rw [sum_add_distrib]
  have hdiag (a : V) : (∑ b, if a = b then (G.degree a : ℝ) else 0) = G.degree a := by
    simp
  have hheavy (a : V) : (∑ b, if D.Adj a b then (G.degree a : ℝ) else 0) ≤
      (r : ℝ) * (G.degree a : ℝ) := by
    simp_rw [← mem_neighborFinset D]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      card_neighborFinset_eq_degree]
    gcongr
    exact_mod_cast hD a
  have hdegs : (∑ a, (G.degree a : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hlight : (∑ a, ∑ b, if a ≠ b ∧ ¬D.Adj a b then ((lightPairs G D a b).card : ℝ)
      else 0) = (orderedLightCycles G D : ℝ) := by
    unfold orderedLightCycles
    push_cast
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    by_cases h : a ≠ b ∧ ¬D.Adj a b <;> simp [h]
  rw [hlight]
  simp only [hdiag, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun a _ ↦ hheavy a)
  rw [← mul_sum, hdegs] at hsum
  rw [hdegs]
  linarith

end NeighborBlocks

end Erdos59C4

/- Arithmetic for the matching recurrence in Section 5 of Yang, arXiv:2610.39595. -/

open Real

namespace Erdos59C4.Matching

noncomputable def gap (d : ℝ) : ℝ := √d - √(d - 1)

theorem gap_pos {d : ℝ} (hd : 1 ≤ d) : 0 < gap d := by
  unfold gap
  exact sub_pos.mpr (sqrt_lt_sqrt (by linarith) (by linarith))

theorem gap_mul_sum {d : ℝ} (hd : 1 ≤ d) : gap d * (√d + √(d - 1)) = 1 := by
  unfold gap
  nlinarith [sq_sqrt (show 0 ≤ d by linarith), sq_sqrt (show 0 ≤ d - 1 by linarith)]

theorem gap_antitone {d s : ℝ} (hs : 1 ≤ s) (hsd : s ≤ d) : gap d ≤ gap s := by
  have hd := hs.trans hsd
  have hsum : √s + √(s - 1) ≤ √d + √(d - 1) :=
    add_le_add (sqrt_le_sqrt hsd) (sqrt_le_sqrt (sub_le_sub_right hsd _))
  have hh : 0 < √s + √(s - 1) := by
    have : 0 < √s := sqrt_pos.2 (by linarith)
    positivity
  refine le_of_mul_le_mul_right ?_ hh
  calc
    gap d * (√s + √(s - 1)) ≤ gap d * (√d + √(d - 1)) :=
      mul_le_mul_of_nonneg_left hsum (gap_pos hd).le
    _ = 1 := gap_mul_sum hd
    _ = _ := (gap_mul_sum hs).symm

noncomputable def alpha (d s : ℝ) : ℝ := (gap d + gap s) / 2

noncomputable def beta (d s : ℝ) : ℝ :=
  (√d + √s + (d - 1) * gap s + (s - 1) * gap d) / 2

noncomputable def logRatio (a b : ℝ) : ℝ :=
  -b * log 2 - log (1 - exp (-a * log 2))

theorem alpha_pos {d s : ℝ} (hd : 1 ≤ d) (hs : 1 ≤ s) : 0 < alpha d s := by
  unfold alpha
  linarith [gap_pos hd, gap_pos hs]

theorem ratio_le_zero_iff {a b : ℝ} (ha : 0 < a) :
    logRatio a b ≤ 0 ↔ (2 : ℝ) ^ (-a) + (2 : ℝ) ^ (-b) ≤ 1 := by
  have hln : 0 < log 2 := log_pos one_lt_two
  have ha' : 0 < 1 - exp (-a * log 2) := by
    have h : exp (-a * log 2) < exp 0 := exp_lt_exp.mpr (by nlinarith)
    simpa using sub_pos.mpr (by simpa using h : exp (-a * log 2) < 1)
  unfold logRatio
  rw [sub_nonpos, ← exp_le_exp, exp_log ha']
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [mul_comm (log 2) (-a), mul_comm (log 2) (-b)]
  constructor <;> intro h <;> linarith

theorem hasDerivAt_gap {x : ℝ} (hx : 1 < x) :
    HasDerivAt gap ((1 / (2 * √x)) - (1 / (2 * √(x - 1)))) x := by
  have hd := Real.hasDerivAt_sqrt (show x ≠ 0 by linarith)
  have hs : HasDerivAt (fun y : ℝ ↦ √(y - 1)) (1 / (2 * √(x - 1))) x := by
    exact ((hasDerivAt_id x).sub_const 1).sqrt (show x - 1 ≠ 0 by linarith)
  exact hd.sub hs

noncomputable def gapDerivative (d : ℝ) : ℝ := 1 / (2 * √d) - 1 / (2 * √(d - 1))

theorem gapDerivative_formula {d : ℝ} (hd : 1 < d) :
    gapDerivative d = -gap d / (2 * √d * √(d - 1)) := by
  have hx : 0 < √d := sqrt_pos.2 (by linarith)
  have hy : 0 < √(d - 1) := sqrt_pos.2 (by linarith)
  unfold gapDerivative gap
  field_simp
  ring

theorem hasDerivAt_logRatio {a b : ℝ → ℝ} {a' b' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) (ha0 : 0 < a x) :
    HasDerivAt (fun z ↦ logRatio (a z) (b z))
      (-(b' * log 2) -
        (a' * log 2 * exp (-(a x) * log 2)) / (1 - exp (-(a x) * log 2))) x := by
  have hln : 0 < log 2 := log_pos one_lt_two
  have hpos : 0 < 1 - exp (-(a x) * log 2) := by
    have h := exp_lt_exp.mpr (show -(a x) * log 2 < 0 by nlinarith)
    simpa only [exp_zero, sub_pos] using h
  have hn := (ha.neg.mul_const (log 2)).exp
  have hp := hn.const_sub 1
  have hf := (hb.neg.mul_const (log 2)).sub (hp.log hpos.ne')
  convert! hf using 1
  simp only [Pi.neg_apply]
  ring

theorem derivative_negative {d s a' b' : ℝ} (hd : 2 ≤ d) (hs : 1 ≤ s) (hsd : s ≤ d)
    (ha' : a' = gapDerivative d / 2) (hb' : 3 * gap d / 4 ≤ b') :
    -(b' * log 2) -
        (a' * log 2 * exp (-alpha d s * log 2)) / (1 - exp (-alpha d s * log 2)) < 0 := by
  let η := gap d
  let k := log 2
  let A := alpha d s
  let z := exp (-A * k)
  have hd₁ : 1 ≤ d := by linarith
  have hd₁' : 1 < d := by linarith
  have hη : 0 < η := gap_pos hd₁
  have hA : η ≤ A := by
    unfold A alpha η
    linarith [gap_antitone hs hsd]
  have hk : 2 / 3 < k := by
    dsimp [k]
    linarith [Real.log_two_gt_d9]
  have hx : 1 ≤ √d := (one_le_sqrt).mpr (by linarith)
  have hy : 1 ≤ √(d - 1) := (one_le_sqrt).mpr (by linarith)
  have haeq : -a' * (4 * √d * √(d - 1)) = η := by
    rw [ha', gapDerivative_formula hd₁']
    (field_simp; ring)
  have haxy : -a' ≤ η ^ 2 / 2 := by
    have hηxy : 1 / (√d * √(d - 1)) = η * (1 / √d + 1 / √(d - 1)) := by
      field_simp
      nlinarith [gap_mul_sum hd₁]
    have hηxy' : 1 / (√d * √(d - 1)) ≤ 2 * η := by
      rw [hηxy]
      have h₁ : 1 / √d ≤ 1 := by simpa only [one_div] using inv_le_one_of_one_le₀ hx
      have h₂ : 1 / √(d - 1) ≤ 1 := by simpa only [one_div] using inv_le_one_of_one_le₀ hy
      nlinarith
    have hp : 0 < √d * √(d - 1) := by positivity
    have hmul : 1 ≤ 2 * η * (√d * √(d - 1)) := (div_le_iff₀ hp).1 hηxy'
    have := mul_le_mul_of_nonneg_left hmul hη.le
    have hab : (-a') * (4 * (√d * √(d - 1))) ≤ (η ^ 2 / 2) *
        (4 * (√d * √(d - 1))) := by nlinarith
    exact le_of_mul_le_mul_right hab (by positivity)
  have hz0 : 0 < z := exp_pos _
  have he : exp (A * k) * z = 1 := by
    dsimp [z]
    rw [← exp_add]
    convert exp_zero using 1
    ring
  have hpos : 0 < A * k := by nlinarith
  have hz : 0 < 1 - z := by
    simpa [z] using exp_lt_exp.mpr (by nlinarith : -A * k < 0)
  have hden : (A * k) * z ≤ 1 - z := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (A * k)) hz0.le
    linarith
  have hbpositive : 0 ≤ b' := by dsimp [η] at hη; nlinarith
  have hstrict : η ^ 2 / 2 < b' * (A * k) := by
    have hlarge : η ^ 2 / 2 < (3 * η / 4) * (η * k) := by
      have h := mul_pos (sq_pos_of_pos hη) (show 0 < 3 * k / 4 - 1 / 2 by linarith)
      nlinarith
    have hterm : η * k ≤ A * k := mul_le_mul_of_nonneg_right hA (by linarith)
    have hmul : (3 * η / 4) * (η * k) ≤ b' * (A * k) :=
      mul_le_mul hb' hterm (by positivity) hbpositive
    exact hlarge.trans_le hmul
  have hterm : (-a') * z < b' * (1 - z) := by
    calc
      _ ≤ (η ^ 2 / 2) * z := mul_le_mul_of_nonneg_right haxy hz0.le
      _ < (b' * (A * k)) * z := mul_lt_mul_of_pos_right hstrict hz0
      _ = b' * ((A * k) * z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden hbpositive
  have hterm' := mul_lt_mul_of_pos_right hterm (show 0 < k by linarith)
  have hresult : -(b' * k) - (a' * k * z) / (1 - z) < 0 := by
    rw [sub_neg, lt_div_iff₀ hz]
    nlinarith
  exact hresult

theorem hasDerivAt_beta_left {d s : ℝ} (hd : 1 < d) :
    HasDerivAt (fun x ↦ beta x s)
      ((1 / (2 * √d) + gap s + (s - 1) * gapDerivative d) / 2) d := by
  have h := ((Real.hasDerivAt_sqrt (show d ≠ 0 by linarith)).add_const (√s)).add
    (((hasDerivAt_id d).sub_const 1).mul_const (gap s))
  have hg := (hasDerivAt_gap hd).const_mul (s - 1)
  simpa only [beta, gapDerivative, Pi.add_apply, one_mul, id_eq] using! (h.add hg).div_const 2

theorem beta_left_derivative_lower {d s : ℝ} (hd : 1 < d) (hs : 1 ≤ s) (hsd : s ≤ d) :
    3 * gap d / 4 ≤ (1 / (2 * √d) + gap s + (s - 1) * gapDerivative d) / 2 := by
  rw [gapDerivative_formula hd]
  have hpos : 0 < 2 * √d * √(d - 1) := by
    have hx : 0 < √d := sqrt_pos.2 (by linarith)
    have hy : 0 < √(d - 1) := sqrt_pos.2 (by linarith)
    positivity
  have hterm : (s - 1) * (-gap d / (2 * √d * √(d - 1))) ≥
      (d - 1) * (-gap d / (2 * √d * √(d - 1))) :=
    mul_le_mul_of_nonpos_right (sub_le_sub_right hsd _) (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (gap_pos hd.le).le) hpos.le)
  have hidentity : 1 / (2 * √d) + (d - 1) * (-gap d / (2 * √d * √(d - 1))) = gap d / 2 := by
    have hx : 0 < √d := sqrt_pos.2 (by linarith)
    have hy : 0 < √(d - 1) := sqrt_pos.2 (by linarith)
    field_simp
    have h := congrArg (fun x : ℝ ↦ x * √(d - 1)) (gap_mul_sum hd.le)
    nlinarith [mul_self_sqrt (show 0 ≤ d - 1 by linarith)]
  linarith [gap_antitone hs hsd]

theorem logRatio_left_decreases {s : ℝ} (hs : 1 ≤ s) :
    StrictAntiOn (fun d ↦ logRatio (alpha d s) (beta d s)) (Set.Ici (max 2 s)) := by
  have hderiv {d : ℝ} (hd : d ∈ Set.Ici (max 2 s)) : ∃ w < 0,
      HasDerivAt (fun d ↦ logRatio (alpha d s) (beta d s)) w d := by
    have hd₂ : 2 ≤ d := (le_max_left _ _).trans hd
    have hsd : s ≤ d := (le_max_right _ _).trans hd
    have hd₁ : 1 < d := by linarith
    have ha : HasDerivAt (fun d ↦ alpha d s) (gapDerivative d / 2) d :=
      ((hasDerivAt_gap hd₁).add_const (gap s)).div_const 2
    have hb := hasDerivAt_beta_left (s := s) hd₁
    exact ⟨_, derivative_negative hd₂ hs hsd rfl (beta_left_derivative_lower hd₁ hs hsd),
      hasDerivAt_logRatio ha hb (alpha_pos hd₁.le hs)⟩
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun d hd ↦ ?_) (fun d hd ↦ ?_)
  · obtain ⟨_, _, h⟩ := hderiv hd
    exact h.continuousAt.continuousWithinAt
  · obtain ⟨_, hw, h⟩ := hderiv (interior_subset hd)
    rwa [h.deriv]

theorem logRatio_diagonal_decreases :
    StrictAntiOn (fun d ↦ logRatio (alpha d d) (beta d d)) (Set.Ici 2) := by
  have hderiv {d : ℝ} (hd₂ : 2 ≤ d) : ∃ w < 0,
      HasDerivAt (fun d ↦ logRatio (alpha d d) (beta d d)) w d := by
    have hd₁ : 1 < d := by linarith
    let b' := (1 / (2 * √d) + gap d + (d - 1) * gapDerivative d) / 2
    have ha : HasDerivAt (fun d ↦ alpha d d) (2 * (gapDerivative d / 2)) d := by
      have he : (fun d ↦ alpha d d) = gap := by ext d; unfold alpha; ring
      rw [he, show (2 : ℝ) * (gapDerivative d / 2) = gapDerivative d by ring]
      exact hasDerivAt_gap hd₁
    have hb : HasDerivAt (fun d ↦ beta d d) (2 * b') d := by
      have h₁ := (hasDerivAt_id d).sub_const 1
      have h₂ := Real.hasDerivAt_sqrt (show d ≠ 0 by linarith)
      have h₃ := h₂.add (h₁.mul (hasDerivAt_gap hd₁))
      have he : (fun d ↦ beta d d) = fun d ↦ √d + (d - 1) * gap d := by
        ext d
        unfold beta
        ring
      rw [he]
      convert! h₃ using 1
      simp only [b', gapDerivative, id_eq]
      ring
    have h := hasDerivAt_logRatio ha hb (alpha_pos hd₁.le hd₁.le)
    refine ⟨_, ?_, h⟩
    have hneg := derivative_negative hd₂ hd₁.le le_rfl rfl
      (beta_left_derivative_lower hd₁ hd₁.le le_rfl)
    calc
      _ = 2 * (-(b' * log 2) -
          (gapDerivative d / 2 * log 2 * exp (-alpha d d * log 2)) /
            (1 - exp (-alpha d d * log 2))) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (by norm_num) hneg
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun d hd ↦ ?_) (fun d hd ↦ ?_)
  · obtain ⟨_, _, h⟩ := hderiv hd
    exact h.continuousAt.continuousWithinAt
  · obtain ⟨_, hw, h⟩ := hderiv (interior_subset hd)
    rwa [h.deriv]

/-- A rational certificate for an exponential bound. -/
theorem zz09 {a c : ℝ} {u v : ℕ} (hv : 0 < v)
    (ha : (u : ℝ) / v ≤ a) (hc : 0 ≤ c) (hp : (2 : ℝ)⁻¹ ^ u ≤ c ^ v) :
    (2 : ℝ) ^ (-a) ≤ c := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ha)).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) hc hv.ne').mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hvc : (v : ℝ) ≠ 0 := by positivity
  rw [show -((u : ℝ) / v) * (v : ℝ) = -(u : ℝ) by field_simp,
    Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
  exact hp

theorem zz0g : (1414 / 1000 : ℝ) ≤ √2 := by
  rw [le_sqrt (by norm_num) (by norm_num)]
  norm_num

theorem sqrt_two_upper : √2 ≤ (14143 / 10000 : ℝ) := by
  rw [sqrt_le_iff]
  norm_num

theorem sqrt_three_lower : (1732 / 1000 : ℝ) ≤ √3 := by
  rw [le_sqrt (by norm_num) (by norm_num)]
  norm_num

theorem sqrt_three_upper : √3 ≤ (1733 / 1000 : ℝ) := by
  rw [sqrt_le_iff]
  norm_num

theorem base_21 : (2 : ℝ) ^ (-alpha 2 1) + (2 : ℝ) ^ (-beta 2 1) ≤ 1 := by
  have ha : (2 : ℝ) / 3 ≤ alpha 2 1 := by
    unfold alpha gap
    norm_num
    linarith [zz0g]
  have hb : (5 : ℝ) / 3 ≤ beta 2 1 := by
    unfold beta gap
    norm_num
    linarith [zz0g]
  have ha' : (2 : ℝ) ^ (-alpha 2 1) ≤ 2 / 3 :=
    zz09 (u := 2) (v := 3) (by decide) (by simpa using ha) (by norm_num) (by norm_num)
  have hb' : (2 : ℝ) ^ (-beta 2 1) ≤ 1 / 3 :=
    zz09 (u := 5) (v := 3) (by decide) (by simpa using hb) (by norm_num) (by norm_num)
  linarith

theorem base_42 : (2 : ℝ) ^ (-alpha 4 2) + (2 : ℝ) ^ (-beta 4 2) ≤ 1 := by
  have hs4 : √(4 : ℝ) = 2 := by norm_num
  have ha : (1 : ℝ) / 3 ≤ alpha 4 2 := by
    unfold alpha gap
    norm_num [hs4]
    linarith [zz0g, sqrt_three_upper]
  have hb : (12 : ℝ) / 5 ≤ beta 4 2 := by
    unfold beta gap
    norm_num [hs4]
    linarith [zz0g, sqrt_three_upper]
  have ha' : (2 : ℝ) ^ (-alpha 4 2) ≤ 4 / 5 :=
    zz09 (u := 1) (v := 3) (by decide) (by simpa using ha) (by norm_num) (by norm_num)
  have hb' : (2 : ℝ) ^ (-beta 4 2) ≤ 1 / 5 :=
    zz09 (u := 12) (v := 5) (by decide) (by simpa using hb) (by norm_num) (by norm_num)
  linarith

theorem base_33 : (2 : ℝ) ^ (-alpha 3 3) + (2 : ℝ) ^ (-beta 3 3) ≤ 1 := by
  have ha : (19 : ℝ) / 60 ≤ alpha 3 3 := by
    unfold alpha gap
    norm_num
    linarith [sqrt_three_lower, sqrt_two_upper]
  have hb : (71 : ℝ) / 30 ≤ beta 3 3 := by
    unfold beta gap
    norm_num
    linarith [sqrt_three_lower, sqrt_two_upper]
  have ha' : (2 : ℝ) ^ (-alpha 3 3) ≤ 201 / 250 :=
    zz09 (u := 19) (v := 60) (by decide) (by simpa using ha) (by norm_num) (by norm_num)
  have hb' : (2 : ℝ) ^ (-beta 3 3) ≤ 49 / 250 :=
    zz09 (u := 71) (v := 30) (by decide) (by simpa using hb) (by norm_num) (by norm_num)
  linarith

theorem branch_bound {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d)
    (h₂₂ : ¬ (d = 2 ∧ s = 2)) (h₃₂ : ¬ (d = 3 ∧ s = 2)) :
    (2 : ℝ) ^ (-alpha d s) + (2 : ℝ) ^ (-beta d s) ≤ 1 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hs.trans hsd
  have hsd' : (s : ℝ) ≤ d := by exact_mod_cast hsd
  by_cases hd₁ : d = 1
  · have hs₁ : s = 1 := by omega
    simp [hd₁, hs₁, alpha, beta, gap, Real.rpow_neg_one]
    norm_num
  apply (ratio_le_zero_iff (alpha_pos hd' hs')).mp
  have hl := (logRatio_left_decreases hs').antitoneOn
  by_cases hs₁ : s = 1
  · subst s
    have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have h := hl (a := (2 : ℝ)) (b := (d : ℝ)) (by norm_num)
      (by simpa only [Nat.cast_one, max_eq_left (by norm_num : (1 : ℝ) ≤ 2), Set.mem_Ici] using hd₂)
      hd₂
    simp only [Nat.cast_one] at h ⊢
    exact h.trans ((ratio_le_zero_iff (alpha_pos (by norm_num) (by norm_num))).2 base_21)
  by_cases hs₂ : s = 2
  · subst s
    have hd₄ : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
    have h := hl (a := (4 : ℝ)) (b := (d : ℝ)) (by norm_num)
      (by simp only [Nat.cast_ofNat, max_self, Set.mem_Ici]; linarith) hd₄
    exact h.trans ((ratio_le_zero_iff (alpha_pos (by norm_num) (by norm_num))).2 base_42)
  have hs₃ : (3 : ℝ) ≤ s := by exact_mod_cast (show 3 ≤ s by omega)
  have hs₂' : (2 : ℝ) ≤ s := by linarith
  have h := hl (a := (s : ℝ)) (b := (d : ℝ))
    (by simpa only [max_eq_right hs₂', Set.mem_Ici] using le_rfl)
    (by simpa only [max_eq_right hs₂', Set.mem_Ici] using hsd') hsd'
  have h' := logRatio_diagonal_decreases.antitoneOn
    (a := (3 : ℝ)) (b := (s : ℝ)) (by norm_num) hs₂' hs₃
  exact h.trans (h'.trans ((ratio_le_zero_iff (alpha_pos (by norm_num) (by norm_num))).2 base_33))

end Erdos59C4.Matching

/- The edge deletion recurrence for the number of matchings. -/

open SimpleGraph Finset

namespace Erdos59C4.Matching

variable {V : Type*}

/-- A spanning graph is a matching if each vertex has at most one neighbor. -/
def IsMatching (M : SimpleGraph V) : Prop :=
  ∀ ⦃u v w⦄, M.Adj u v → M.Adj u w → v = w

theorem isMatching_mono {M N : SimpleGraph V} (hle : M ≤ N) (hN : IsMatching N) :
    IsMatching M := by
  intro _ _ _ huv huw
  exact hN (hle huv) (hle huw)

/-- The set of matchings in a host graph, represented as spanning subgraphs. -/
def inGraph (G : SimpleGraph V) : Set (SimpleGraph V) :=
  {M | M ≤ G ∧ IsMatching M}

def deleteEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G.deleteEdges {s(u, v)}

def deleteEndpoints (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  (G.deleteIncidenceSet u).deleteIncidenceSet v

theorem deleteEdge_adj {G : SimpleGraph V} {u v a b : V} :
    (deleteEdge G u v).Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(u, v) := by
  rw [deleteEdge, deleteEdges_adj, Set.mem_singleton_iff]

theorem deleteEndpoints_adj {G : SimpleGraph V} {u v a b : V} :
    (deleteEndpoints G u v).Adj a b ↔ G.Adj a b ∧ a ≠ u ∧ b ≠ u ∧ a ≠ v ∧ b ≠ v := by
  simp only [deleteEndpoints, deleteIncidenceSet_adj]
  tauto

theorem mem_inGraph_deleteEdge {G M : SimpleGraph V} {u v : V} :
    M ∈ inGraph (deleteEdge G u v) ↔ M ∈ inGraph G ∧ ¬M.Adj u v := by
  constructor
  · rintro ⟨hle, hm⟩
    exact ⟨⟨fun _ _ h ↦ (deleteEdge_adj.mp (hle h)).1, hm⟩,
      fun h ↦ (deleteEdge_adj.mp (hle h)).2 rfl⟩
  · rintro ⟨⟨hle, hm⟩, huv⟩
    refine ⟨fun a b hab ↦ deleteEdge_adj.mpr ⟨hle hab, ?_⟩, hm⟩
    intro he
    apply huv
    rw [← mem_edgeSet, ← he, mem_edgeSet]
    exact hab

theorem deleteEdge_mem_inGraph_deleteEndpoints {G M : SimpleGraph V} {u v : V}
    (hM : M ∈ inGraph G) (huv : M.Adj u v) :
    deleteEdge M u v ∈ inGraph (deleteEndpoints G u v) := by
  obtain ⟨hle, hm⟩ := hM
  refine ⟨fun a b h ↦ ?_, isMatching_mono (SimpleGraph.deleteEdges_le _) hm⟩
  obtain ⟨hab, hne⟩ := deleteEdge_adj.mp h
  have hau : a ≠ u := by
    intro ha
    have hb : b = v := hm (ha ▸ hab) huv
    exact hne (by rw [ha, hb])
  have hav : a ≠ v := by
    intro ha
    have hb : b = u := hm (ha ▸ hab) huv.symm
    exact hne (by rw [ha, hb, Sym2.eq_swap])
  have hbu : b ≠ u := by
    intro hb
    have ha : a = v := hm (hb ▸ hab.symm) huv
    exact hne (by rw [ha, hb, Sym2.eq_swap])
  have hbv : b ≠ v := by
    intro hb
    have ha : a = u := hm (hb ▸ hab.symm) huv.symm
    exact hne (by rw [ha, hb])
  exact deleteEndpoints_adj.mpr ⟨hle hab, hau, hbu, hav, hbv⟩

theorem addEdge_of_deleteEndpoints {G M : SimpleGraph V} {u v : V}
    (hM : M ∈ inGraph (deleteEndpoints G u v)) (huv : G.Adj u v) :
    M ⊔ fromEdgeSet {s(u, v)} ∈ inGraph G := by
  obtain ⟨hle, hm⟩ := hM
  constructor
  · refine sup_le (fun _ _ h ↦ (deleteEndpoints_adj.mp (hle h)).1) ?_
    intro a b hab
    have he : s(a, b) = s(u, v) := hab.1
    rw [← mem_edgeSet, he, mem_edgeSet]
    exact huv
  · intro a b c hab hac
    have h₁ (x y : V) (h : M.Adj x y) : x ≠ u ∧ y ≠ u ∧ x ≠ v ∧ y ≠ v :=
      (deleteEndpoints_adj.mp (hle h)).2
    have h₂ (x y : V) : (fromEdgeSet {s(u, v)}).Adj x y →
        (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      intro h
      have he : s(x, y) = s(u, v) := h.1
      exact Sym2.eq_iff.mp he
    rcases (sup_adj _ _ _ _).mp hab with h | h <;> rcases (sup_adj _ _ _ _).mp hac with h' | h'
    · exact hm h h'
    · rcases h₂ _ _ h' with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ((h₁ _ _ h).1 rfl).elim
      · exact ((h₁ _ _ h).2.2.1 rfl).elim
    · rcases h₂ _ _ h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ((h₁ _ _ h').1 rfl).elim
      · exact ((h₁ _ _ h').2.2.1 rfl).elim
    · rcases h₂ _ _ h with ⟨h_a, h_b⟩ | ⟨h_a, h_b⟩ <;>
        rcases h₂ _ _ h' with ⟨h_a', h_c⟩ | ⟨h_a', h_c⟩
      · exact h_b.trans h_c.symm
      · exact (huv.ne (h_a.symm.trans h_a')).elim
      · exact (huv.ne (h_a'.symm.trans h_a)).elim
      · exact h_b.trans h_c.symm

/-- Matchings containing uv are in bijection with matchings after isolating u and v. -/
theorem ncard_matchings_containing_edge {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    {M ∈ inGraph G | M.Adj u v}.ncard = (inGraph (deleteEndpoints G u v)).ncard := by
  classical
  refine Set.ncard_congr (fun M _ ↦ deleteEdge M u v) (fun M hM ↦
    deleteEdge_mem_inGraph_deleteEndpoints hM.1 hM.2) ?_ ?_
  · intro M N hM hN hMN
    apply SimpleGraph.edgeSet_injective
    ext e
    have hd := congrArg SimpleGraph.edgeSet hMN
    simp only [deleteEdge, edgeSet_deleteEdges] at hd
    by_cases he : e = s(u, v)
    · subst e
      exact ⟨fun _ ↦ hN.2, fun _ ↦ hM.2⟩
    · have h := Set.ext_iff.mp hd e
      simpa only [Set.mem_sdiff, Set.mem_singleton_iff, he, not_false_eq_true, and_true] using h
  · intro M hM
    let N := M ⊔ fromEdgeSet {s(u, v)}
    have hN : N ∈ inGraph G := addEdge_of_deleteEndpoints hM huv
    have hNu : N.Adj u v :=
      (sup_adj _ _ _ _).mpr (Or.inr ⟨by simp, huv.ne⟩)
    refine ⟨N, ⟨hN, hNu⟩, ?_⟩
    ext a b
    rw [deleteEdge_adj, sup_adj]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact h
      · exact (hne h.1).elim
    · intro hab
      refine ⟨Or.inl hab, ?_⟩
      intro he
      rw [← mem_edgeSet, he, mem_edgeSet] at hab
      exact (deleteEndpoints_adj.mp (hM.1 hab)).2.1 rfl

variable [Finite V]

theorem zz01 {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (inGraph G).ncard = (inGraph (deleteEdge G u v)).ncard +
      (inGraph (deleteEndpoints G u v)).ncard := by
  classical
  rw [← ncard_matchings_containing_edge huv]
  have hsplit : inGraph G =
      inGraph (deleteEdge G u v) ∪ {M ∈ inGraph G | M.Adj u v} := by
    ext M
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_inGraph_deleteEdge]
    tauto
  have hdisj : Disjoint (inGraph (deleteEdge G u v)) {M ∈ inGraph G | M.Adj u v} := by
    exact Set.disjoint_left.2 fun _ ha hb ↦ (mem_inGraph_deleteEdge.mp ha).2 hb.2
  conv_lhs => rw [hsplit]
  exact Set.ncard_union_eq hdisj

end Erdos59C4.Matching

namespace Erdos59C4.Matching

open SimpleGraph Finset Real
open scoped Classical

variable {V : Type*}

/-- Degree expressed without a decidability instance. -/
noncomputable def ndegree (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

theorem zz07 (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    ndegree G v = G.degree v := by
  rw [ndegree, ← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree]

variable [Fintype V]

theorem ndegree_mono {G H : SimpleGraph V} (hle : G ≤ H) (v : V) :
    ndegree G v ≤ ndegree H v :=
  Set.ncard_le_ncard (fun _ h ↦ hle h)

theorem ndegree_pos {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    1 ≤ ndegree G v := by
  rw [zz07]
  exact huv.degree_pos_right

/-- One half the sum of the square roots of the vertex degrees. -/
noncomputable def potential (G : SimpleGraph V) : ℝ :=
  (∑ v, √(ndegree G v : ℝ)) / 2

theorem degree_after_vertex_deletion (G : SimpleGraph V) (u x : V) :
    (G.deleteIncidenceSet u).degree x =
      if x = u then 0 else if G.Adj x u then G.degree x - 1 else G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hx : x = u
  · subst x
    have h : (G.deleteIncidenceSet u).neighborFinset u = ∅ := by
      ext v
      simp [deleteIncidenceSet_adj]
    simp [h]
  · have h : (G.deleteIncidenceSet u).neighborFinset x = (G.neighborFinset x).erase u := by
      ext v
      simp [deleteIncidenceSet_adj, hx, and_comm]
    rw [h, if_neg hx]
    by_cases ha : G.Adj x u
    · rw [if_pos ha, card_erase_of_mem ((mem_neighborFinset G x u).mpr ha),
        card_neighborFinset_eq_degree]
    · rw [if_neg ha, erase_eq_of_notMem (fun he ↦ ha ((mem_neighborFinset G x u).mp he)),
        card_neighborFinset_eq_degree]

theorem degree_after_edge_deletion (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) (x : V) :
    (deleteEdge G u v).degree x =
      if x = u ∨ x = v then G.degree x - 1 else G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hxu : x = u
  · subst x
    have hs : (deleteEdge G u v).neighborFinset u = (G.neighborFinset u).erase v := by
      ext w
      simp [deleteEdge_adj, huv.ne, and_comm]
    rw [if_pos (Or.inl rfl), hs, card_erase_of_mem ((mem_neighborFinset G u v).mpr huv),
      card_neighborFinset_eq_degree]
  · by_cases hxv : x = v
    · subst x
      have hs : (deleteEdge G u v).neighborFinset v = (G.neighborFinset v).erase u := by
        ext w
        simp [deleteEdge_adj, huv.ne.symm, and_comm]
      rw [if_pos (Or.inr rfl), hs, card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm),
        card_neighborFinset_eq_degree]
    · have hs : (deleteEdge G u v).neighborFinset x = G.neighborFinset x := by
        ext w
        simp [deleteEdge_adj, hxu, hxv]
      rw [if_neg (not_or_intro hxu hxv), hs, card_neighborFinset_eq_degree]

theorem zz04 (G : SimpleGraph V) (u x : V) :
    ndegree (G.deleteIncidenceSet u) x =
      if x = u then 0 else if G.Adj x u then ndegree G x - 1 else ndegree G x := by
  simp only [zz07]
  exact degree_after_vertex_deletion G u x

theorem ndegree_deleteEdge (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) (x : V) :
    ndegree (deleteEdge G u v) x =
      if x = u ∨ x = v then ndegree G x - 1 else ndegree G x := by
  simp only [zz07]
  exact degree_after_edge_deletion G huv x

theorem zz0d (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    potential G - potential (deleteEdge G u v) = alpha (ndegree G u) (ndegree G v) := by
  unfold potential alpha
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  have h (x : V) : √(ndegree G x : ℝ) - √(ndegree (deleteEdge G u v) x : ℝ) =
      (if x = u then gap (ndegree G u) else 0) + (if x = v then gap (ndegree G v) else 0) := by
    rw [ndegree_deleteEdge G huv x]
    by_cases hxu : x = u
    · subst x
      simp [huv.ne, gap, Nat.cast_sub (ndegree_pos huv.symm)]
    · by_cases hxv : x = v
      · subst x
        simp [huv.ne.symm, gap, Nat.cast_sub (ndegree_pos huv)]
      · simp [hxu, hxv]
  simp_rw [h, sum_add_distrib]
  simp

theorem potential_diff_deleteVertex (G : SimpleGraph V) (u : V) :
    potential G - potential (G.deleteIncidenceSet u) =
      (√(ndegree G u : ℝ) + ∑ x ∈ G.neighborFinset u, gap (ndegree G x)) / 2 := by
  unfold potential
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  have h (x : V) : √(ndegree G x : ℝ) - √(ndegree (G.deleteIncidenceSet u) x : ℝ) =
      (if x = u then √(ndegree G u : ℝ) else 0) +
        (if G.Adj u x then gap (ndegree G x) else 0) := by
    rw [zz04]
    by_cases hx : x = u
    · subst x
      simp
    · by_cases ha : G.Adj u x
      · simp [hx, ha, ha.symm, gap, Nat.cast_sub (ndegree_pos ha)]
      · have ha' : ¬G.Adj x u := fun h ↦ ha h.symm
        simp [hx, ha, ha']
  simp_rw [h, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [← sum_filter]
  simp only [neighborFinset_eq_filter]

theorem zz0v (G : SimpleGraph V) (u : V) (d : ℕ)
    (hmax : ∀ x, G.Adj u x → ndegree G x ≤ d) :
    (√(ndegree G u : ℝ) + (ndegree G u : ℝ) * gap d) / 2 ≤
      potential G - potential (G.deleteIncidenceSet u) := by
  rw [potential_diff_deleteVertex]
  gcongr
  calc
    _ = ∑ _x ∈ G.neighborFinset u, gap d := by
      simp [card_neighborFinset_eq_degree, zz07]
    _ ≤ _ := by
      refine sum_le_sum fun x hx ↦ ?_
      have h := (mem_neighborFinset G u x).mp hx
      exact gap_antitone (by exact_mod_cast ndegree_pos h) (by exact_mod_cast hmax x h)

theorem zz06 (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (K L : ℕ) (hK : ∀ x, G.Adj u x → x ≠ v → ndegree G x ≤ K)
    (hL : ∀ x, G.Adj v x → x ≠ u → ndegree G x ≤ L) :
    (√(ndegree G u : ℝ) + √(ndegree G v : ℝ) + ((ndegree G u : ℝ) - 1) * gap K +
      ((ndegree G v : ℝ) - 1) * gap L) / 2 ≤ potential G - potential (deleteEndpoints G u v) := by
  let d := ndegree G u
  let s := ndegree G v
  have hd : 1 ≤ d := ndegree_pos huv.symm
  have hs : 1 ≤ s := ndegree_pos huv
  let H := G.deleteIncidenceSet u
  have hH : ndegree H v = s - 1 := by
    rw [zz04, if_neg huv.ne.symm, if_pos huv.symm]
  have hv : v ∈ G.neighborFinset u := (mem_neighborFinset _ _ _).mpr huv
  have hsum : ((d : ℝ) - 1) * gap K ≤ ∑ x ∈ (G.neighborFinset u).erase v, gap (ndegree G x) := by
    have hcard : (G.neighborFinset u).card = d := by
      change (G.neighborFinset u).card = ndegree G u
      rw [zz07, card_neighborFinset_eq_degree]
    calc
      _ = ∑ _x ∈ (G.neighborFinset u).erase v, gap K := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem hv, hcard, Nat.cast_sub hd, Nat.cast_one]
      _ ≤ _ := by
        refine sum_le_sum fun x hx ↦ ?_
        obtain ⟨hxv, hx⟩ := mem_erase.mp hx
        have hax := (mem_neighborFinset G u x).mp hx
        exact gap_antitone (by exact_mod_cast ndegree_pos hax) (by exact_mod_cast hK x hax hxv)
  have hfirst := potential_diff_deleteVertex G u
  rw [← sum_erase_add _ _ hv] at hfirst
  have hsecond := zz0v H v L (fun x hx ↦ by
    have hh := deleteIncidenceSet_adj.mp hx
    exact (ndegree_mono (SimpleGraph.deleteIncidenceSet_le G u) x).trans (hL x hh.1 hh.2.2))
  rw [hH] at hsecond
  simp only [Nat.cast_sub hs, Nat.cast_one] at hsecond
  change (√(d : ℝ) + √(s : ℝ) + ((d : ℝ) - 1) * gap K + ((s : ℝ) - 1) * gap L) / 2 ≤
    potential G - potential (H.deleteIncidenceSet v)
  have hgap : gap s + √((s : ℝ) - 1) = √(s : ℝ) := by unfold gap; ring
  change potential G - potential H = _ at hfirst
  linarith

theorem potential_diff_deleteEndpoints_lower (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (hmax : ∀ x, ndegree G x ≤ ndegree G u)
    (hnear : ∀ x, G.Adj u x → ndegree G x ≤ ndegree G v) :
    beta (ndegree G u) (ndegree G v) ≤ potential G - potential (deleteEndpoints G u v) :=
  zz06 G huv (ndegree G v) (ndegree G u)
    (fun x hx _ ↦ hnear x hx) (fun x _ _ ↦ hmax x)

end Erdos59C4.Matching

namespace Erdos59C4.Matching

open SimpleGraph Finset Real
open scoped Classical

variable {V : Type*} [Fintype V]

theorem edge_count_lt_of_le_missing {G H : SimpleGraph V} (hle : H ≤ G)
    {u v : V} (huv : G.Adj u v) (hH : ¬ H.Adj u v) :
    H.edgeSet.ncard < G.edgeSet.ncard := by
  refine Set.ncard_lt_ncard ?_
  refine lt_of_le_of_ne (SimpleGraph.edgeSet_subset_edgeSet.mpr hle) ?_
  intro he
  apply hH
  rwa [← mem_edgeSet, he, mem_edgeSet]

theorem count_delete_edge_lt {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (deleteEdge G u v).edgeSet.ncard < G.edgeSet.ncard :=
  edge_count_lt_of_le_missing (SimpleGraph.deleteEdges_le _) huv
    (fun h ↦ (deleteEdge_adj.mp h).2 rfl)

theorem count_delete_vertex_lt {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (G.deleteIncidenceSet u).edgeSet.ncard < G.edgeSet.ncard :=
  edge_count_lt_of_le_missing (SimpleGraph.deleteIncidenceSet_le _ _) huv
    (fun h ↦ (deleteIncidenceSet_adj.mp h).2.1 rfl)

theorem zz0e {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (deleteEndpoints G u v).edgeSet.ncard < G.edgeSet.ncard :=
  lt_of_le_of_lt (Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.mpr
      (SimpleGraph.deleteIncidenceSet_le _ _))) (count_delete_vertex_lt huv)

theorem zz00 {G : SimpleGraph V} {v u w : V}
    (hdeg : ndegree G v = 2) (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w) :
    ∀ {x : V}, G.Adj v x → x = u ∨ x = w := by
  have hsub : ({u, w} : Set V) ⊆ G.neighborSet v := by
    intro x hx
    rcases hx with hx | hx
    · simpa [hx] using hvu
    · have h : x = w := hx
      simpa [h] using hvw
  have hcard : ({u, w} : Set V).ncard = 2 := Set.ncard_pair huw
  have h := Set.eq_of_subset_of_ncard_le hsub (by rw [← ndegree, hdeg, hcard])
  intro x hx
  have hx' : x ∈ ({u, w} : Set V) := h.symm ▸ hx
  simpa using hx'

omit [Fintype V] in
theorem zz0k {G : SimpleGraph V} {v u : V} (hdeg : ndegree G v = 2)
    (_hvu : G.Adj v u) : ∃ w, u ≠ w ∧ G.Adj v w := by
  obtain ⟨w, hw, hwu⟩ := (G.neighborSet v).exists_ne_of_one_lt_ncard (by
    rw [← ndegree, hdeg]
    decide) u
  exact ⟨w, hwu.symm, hw⟩

/-- The three branches when one vertex has precisely two neighbors. -/
theorem zz08 {G : SimpleGraph V} {v u w : V}
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w)
    (hN : ∀ {x : V}, G.Adj v x → x = u ∨ x = w) :
    (inGraph G).ncard = (inGraph (G.deleteIncidenceSet v)).ncard +
      (inGraph (deleteEndpoints G v u)).ncard + (inGraph (deleteEndpoints G v w)).ncard := by
  let H := deleteEdge G v u
  have hvw' : H.Adj v w := deleteEdge_adj.mpr ⟨hvw, fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, he⟩ | ⟨he, _⟩
    · exact huw he.symm
    · exact hvu.ne he⟩
  have h₁ : deleteEdge H v w = G.deleteIncidenceSet v := by
    ext a b
    simp only [H, deleteEdge_adj, deleteIncidenceSet_adj]
    constructor
    · rintro ⟨⟨h, h₁⟩, h₂⟩
      refine ⟨h, ?_, ?_⟩
      · intro ha
        subst a
        rcases hN h with hb | hb
        · exact h₁ (by rw [hb])
        · exact h₂ (by rw [hb])
      · intro hb
        subst b
        rcases hN h.symm with ha | ha
        · exact h₁ (by rw [ha, Sym2.eq_swap])
        · exact h₂ (by rw [ha, Sym2.eq_swap])
    · rintro ⟨h, ha, hb⟩
      exact ⟨⟨h, fun h ↦ (Sym2.eq_iff.mp h).elim (fun h ↦ ha h.1)
        (fun h ↦ hb h.2)⟩, fun h ↦ (Sym2.eq_iff.mp h).elim (fun h ↦ ha h.1)
        (fun h ↦ hb h.2)⟩
  have h₂ : deleteEndpoints H v w = deleteEndpoints G v w := by
    ext a b
    simp only [H, deleteEndpoints_adj, deleteEdge_adj]
    constructor
    · rintro ⟨⟨h, _⟩, ha, hb, hc, hd⟩
      exact ⟨h, ha, hb, hc, hd⟩
    · rintro ⟨h, ha, hb, hc, hd⟩
      exact ⟨⟨h, fun h ↦ (Sym2.eq_iff.mp h).elim (fun h ↦ ha h.1)
        (fun h ↦ hb h.2)⟩, ha, hb, hc, hd⟩
  rw [zz01 hvu, zz01 hvw', h₁, h₂]
  omega

theorem branch_bound_leaf : (2 : ℝ) ^ (-(√2 / 2)) + (2 : ℝ) ^ (-√2) ≤ 1 := by
  have h₁ : (2 : ℝ) ^ (-(√2 / 2)) ≤ 31 / 50 :=
    zz09 (u := 7) (v := 10) (by decide) (by norm_num; linarith [zz0g])
      (by norm_num) (by norm_num)
  have h₂ : (2 : ℝ) ^ (-√2) ≤ 19 / 50 :=
    zz09 (u := 7) (v := 5) (by decide) (by norm_num; linarith [zz0g])
      (by norm_num) (by norm_num)
  linarith

theorem branch_bound_32_with_low_neighbors :
    (2 : ℝ) ^ (-alpha 3 2) + (2 : ℝ) ^ (-((√3 + 4 * √2 - 3) / 2)) ≤ 1 := by
  have ha : (9 : ℝ) / 25 ≤ alpha 3 2 := by
    unfold alpha gap
    norm_num
    linarith [sqrt_three_lower]
  have hb : (219 : ℝ) / 100 ≤ (√3 + 4 * √2 - 3) / 2 := by
    linarith [sqrt_three_lower, zz0g]
  have h₁ : (2 : ℝ) ^ (-alpha 3 2) ≤ 39 / 50 :=
    zz09 (u := 9) (v := 25) (by decide) (by simpa using ha) (by norm_num) (by norm_num)
  have h₂ : (2 : ℝ) ^ (-((√3 + 4 * √2 - 3) / 2)) ≤ 11 / 50 :=
    zz09 (u := 219) (v := 100) (by decide) (by simpa using hb) (by norm_num) (by norm_num)
  linarith

theorem unit_drop_degree_two : 1 ≤ (√2 + 2 * gap 3) / 2 := by
  unfold gap
  norm_num
  linarith [sqrt_three_lower, sqrt_two_upper]

theorem zz0m {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (IH : ∀ F : SimpleGraph V, F.edgeSet.ncard < G.edgeSet.ncard →
      ((inGraph F).ncard : ℝ) ≤ 2 ^ potential F)
    {a b : ℝ}
    (ha : a ≤ potential G - potential (deleteEdge G u v))
    (hb : b ≤ potential G - potential (deleteEndpoints G u v))
    (hsum : (2 : ℝ) ^ (-a) + (2 : ℝ) ^ (-b) ≤ 1) :
    ((inGraph G).ncard : ℝ) ≤ 2 ^ potential G := by
  rw [zz01 huv, Nat.cast_add]
  calc
    _ ≤ (2 : ℝ) ^ potential (deleteEdge G u v) + (2 : ℝ) ^ potential (deleteEndpoints G u v) :=
      add_le_add (IH _ (count_delete_edge_lt huv)) (IH _ (zz0e huv))
    _ ≤ (2 : ℝ) ^ (potential G + -a) + (2 : ℝ) ^ (potential G + -b) :=
      add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    _ = (2 : ℝ) ^ potential G * ((2 : ℝ) ^ (-a) + (2 : ℝ) ^ (-b)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hsum

theorem zz05 (G : SimpleGraph V) (u : V)
    (hd : ndegree G u = 2) (hmax : ∀ x, ndegree G x ≤ 3) :
    1 ≤ potential G - potential (G.deleteIncidenceSet u) := by
  have he := zz0v G u 3 (fun x _ ↦ hmax x)
  rw [hd] at he
  exact unit_drop_degree_two.trans he

theorem matching_bound_32_high_neighbor {G : SimpleGraph V} {u v w : V}
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w) (hu : ndegree G u = 3)
    (hv : ndegree G v = 2) (hw : ndegree G w = 3) (hmax : ∀ x, ndegree G x ≤ 3)
    (IH : ∀ F : SimpleGraph V, F.edgeSet.ncard < G.edgeSet.ncard →
      ((inGraph F).ncard : ℝ) ≤ 2 ^ potential F) :
    ((inGraph G).ncard : ℝ) ≤ 2 ^ potential G := by
  let H := G.deleteIncidenceSet v
  have hH : ∀ x, ndegree H x ≤ 3 :=
    fun x ↦ (ndegree_mono (SimpleGraph.deleteIncidenceSet_le G v) x).trans (hmax x)
  have hdiffv : 1 ≤ potential G - potential H :=
    zz05 G v hv hmax
  have hdu : ndegree H u = 2 := by
    rw [zz04, if_neg hvu.ne.symm, if_pos hvu.symm, hu]
  have hdw : ndegree H w = 2 := by
    rw [zz04, if_neg hvw.ne.symm, if_pos hvw.symm, hw]
  have hdiffu := zz05 H u hdu hH
  have hdiffw := zz05 H w hdw hH
  have bound (F : SimpleGraph V) (hF : F.edgeSet.ncard < G.edgeSet.ncard)
      (k : ℝ) (hk : potential F ≤ potential G - k) :
      ((inGraph F).ncard : ℝ) ≤ 2 ^ potential G * (2 : ℝ) ^ (-k) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact (IH F hF).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simpa only [← sub_eq_add_neg] using hk))
  rw [zz08 hvu hvw huw (zz00 hv hvu hvw huw)]
  push_cast
  have hbv := bound H (count_delete_vertex_lt hvu) 1 (by linarith)
  have hbu := bound (deleteEndpoints G v u) (zz0e hvu) 2 (by
    change potential (H.deleteIncidenceSet u) ≤ potential G - 2
    linarith)
  have hbw := bound (deleteEndpoints G v w) (zz0e hvw) 2 (by
    change potential (H.deleteIncidenceSet w) ≤ potential G - 2
    linarith)
  refine (add_le_add (add_le_add hbv hbu) hbw).trans_eq ?_
  norm_num [Real.rpow_neg_one, Real.rpow_neg_ofNat]
  ring

theorem matching_bound_of_cycles (G : SimpleGraph V)
    (cycles : ∀ F : SimpleGraph V, F.IsCycles → ((inGraph F).ncard : ℝ) ≤ 2 ^ potential F) :
    ((inGraph G).ncard : ℝ) ≤ 2 ^ potential G := by
  classical
  let P (G : SimpleGraph V) : Prop := ((inGraph G).ncard : ℝ) ≤ 2 ^ potential G
  change P G
  refine (measure (fun H : SimpleGraph V ↦ H.edgeSet.ncard)).wf.induction G ?_
  intro G IH
  change ((inGraph G).ncard : ℝ) ≤ 2 ^ potential G
  have IH' (F : SimpleGraph V) (hF : F.edgeSet.ncard < G.edgeSet.ncard) :
      ((inGraph F).ncard : ℝ) ≤ 2 ^ potential F := IH F hF
  by_cases hbot : G = ⊥
  · subst G
    have he : inGraph (⊥ : SimpleGraph V) = {⊥} := by
      ext M
      constructor
      · intro h
        exact Set.mem_singleton_iff.mpr (le_bot_iff.mp h.1)
      · intro h
        obtain rfl := Set.mem_singleton_iff.mp h
        refine ⟨le_rfl, ?_⟩
        intro a b c h _
        exact h.elim
    simp [he, potential, ndegree]
  obtain ⟨e, he⟩ := SimpleGraph.edgeSet_nonempty.mpr hbot
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hadj : G.Adj x y := by rwa [← mem_edgeSet]
    have hV : (univ : Finset V).Nonempty := ⟨x, mem_univ x⟩
    obtain ⟨u, _, hU'⟩ := Finset.exists_max_image univ (ndegree G) hV
    have hU (x : V) : ndegree G x ≤ ndegree G u := hU' x (mem_univ x)
    have hu : 0 < ndegree G u := (ndegree_pos hadj.symm).trans (hU x)
    have huN : (G.neighborFinset u).Nonempty := by
      apply Finset.card_pos.mp
      rwa [card_neighborFinset_eq_degree, ← zz07]
    obtain ⟨v, hv, hV'⟩ := Finset.exists_max_image (G.neighborFinset u) (ndegree G) huN
    have huv := (mem_neighborFinset _ _ _).mp hv
    have hV (w : V) (hw : G.Adj u w) : ndegree G w ≤ ndegree G v :=
      hV' w ((mem_neighborFinset _ _ _).mpr hw)
    let d := ndegree G u
    let s := ndegree G v
    have hs : 1 ≤ s := ndegree_pos huv
    have hsd : s ≤ d := hU v
    by_cases h₂ : d = 2 ∧ s = 2
    · have hle (z : V) : ndegree G z ≤ 2 := (hU z).trans h₂.1.le
      by_cases hone : ∃ x : V, ndegree G x = 1
      · obtain ⟨a, ha⟩ := hone
        obtain ⟨b, hab⟩ : ∃ b, G.Adj a b := by
          refine (G.degree_pos_iff_exists_adj a).mp ?_
          rw [← zz07, ha]
          decide
        have hb := ndegree_pos hab
        have hcoarse := zz06 G hab 2 2
          (fun x _ _ ↦ hle x) (fun x _ _ ↦ hle x)
        by_cases hb₁ : ndegree G b = 1
        · rw [ha, hb₁] at hcoarse
          apply zz0m hab IH' (a := 1) (b := 1)
          · rw [zz0d G hab, ha, hb₁]
            norm_num [alpha, gap]
          · norm_num at hcoarse
            exact hcoarse
          · norm_num [Real.rpow_neg_one]
        · have hb₂ : ndegree G b = 2 := by have := hle b; omega
          rw [ha, hb₂] at hcoarse
          apply zz0m hab IH' (a := √2 / 2) (b := √2)
          · rw [zz0d G hab, ha, hb₂]
            unfold alpha gap
            norm_num
          · unfold gap at hcoarse
            norm_num at hcoarse
            linarith
          · exact branch_bound_leaf
      · apply cycles G
        intro z hz
        obtain ⟨a, ha⟩ := hz
        have hpos := ndegree_pos (show G.Adj z a from ha).symm
        have hne : ndegree G z ≠ 1 := fun h ↦ hone ⟨z, h⟩
        have hle := hle z
        change ndegree G z = 2
        omega
    · by_cases h₃ : d = 3 ∧ s = 2
      · obtain ⟨w, huw, hvw⟩ := zz0k h₃.2 huv.symm
        have hmax (z : V) : ndegree G z ≤ 3 := (hU z).trans h₃.1.le
        by_cases hw₃ : ndegree G w = 3
        · exact matching_bound_32_high_neighbor huv.symm hvw huw h₃.1 h₃.2 hw₃ hmax IH'
        · have hw₂ : ndegree G w ≤ 2 := by have := hmax w; omega
          have hnear (z : V) (hz : G.Adj v z) (hzu : z ≠ u) : ndegree G z ≤ 2 := by
            have he := zz00 h₃.2 huv.symm hvw huw hz
            exact (he.resolve_left hzu) ▸ hw₂
          have hcoarse := zz06 G huv 2 2
            (fun z hz _ ↦ (hV z hz).trans h₃.2.le) hnear
          change (√(d : ℝ) + √(s : ℝ) + ((d : ℝ) - 1) * gap 2 + ((s : ℝ) - 1) * gap 2) / 2 ≤
            potential G - potential (deleteEndpoints G u v) at hcoarse
          rw [h₃.1, h₃.2] at hcoarse
          apply zz0m huv IH' (a := alpha 3 2) (b := (√3 + 4 * √2 - 3) / 2)
          · rw [zz0d G huv]
            change alpha 3 2 ≤ alpha d s
            rw [h₃.1, h₃.2]
            norm_num
          · unfold gap at hcoarse
            norm_num at hcoarse
            linarith
          · exact branch_bound_32_with_low_neighbors
      · apply zz0m huv IH'
        · exact (zz0d G huv).ge
        · exact potential_diff_deleteEndpoints_lower G huv hU hV
        · exact branch_bound hs hsd h₂ h₃

end Erdos59C4.Matching

namespace Erdos59C4.Matching

open SimpleGraph Finset Real
open scoped Classical

variable {V : Type*}

theorem zz03 {G : SimpleGraph V} (hG : G.IsCycles) {x y : V}
    (hxy : G.Adj x y) : ndegree G x = 2 := hG ⟨y, hxy⟩

variable [Fintype V]

theorem matchings_leaf {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (honly : ∀ x, G.Adj u x → x = v) :
    (inGraph G).ncard = (inGraph (G.deleteIncidenceSet u)).ncard +
      (inGraph (deleteEndpoints G u v)).ncard := by
  have he : deleteEdge G u v = G.deleteIncidenceSet u := by
    ext x y
    simp only [deleteEdge_adj, deleteIncidenceSet_adj]
    constructor
    · rintro ⟨h, hne⟩
      refine ⟨h, ?_, ?_⟩
      · intro hx
        subst x
        exact hne (by rw [honly y h])
      · intro hy
        subst y
        exact hne (by rw [honly x h.symm, Sym2.eq_swap])
    · rintro ⟨h, hx, hy⟩
      exact ⟨h, fun he ↦ (Sym2.eq_iff.mp he).elim (fun he ↦ hx he.1) (fun he ↦ hy he.2)⟩
  rw [zz01 huv, he]

theorem zz0y (G : SimpleGraph V) (u v x : V) (hne : u ≠ v) :
    ndegree (deleteEndpoints G u v) x =
      if x = u ∨ x = v then 0 else ndegree G x -
        (if G.Adj x u then 1 else 0) - (if G.Adj x v then 1 else 0) := by
  by_cases hx : x = u
  · subst x
    simp [deleteEndpoints, zz04]
  by_cases hy : x = v
  · subst x
    simp [deleteEndpoints, zz04]
  simp [deleteEndpoints, zz04, deleteIncidenceSet_adj, hx, hy, hne.symm]
  by_cases hu : G.Adj x u <;> by_cases hv : G.Adj x v <;> simp [hu, hv]

theorem ndegree_sup_edge {G : SimpleGraph V} {u v : V} (hne : u ≠ v) (huv : ¬G.Adj u v)
    (x : V) :
    ndegree (G ⊔ edge u v) x = if x = u ∨ x = v then ndegree G x + 1 else ndegree G x := by
  have he (a b : V) : (G ⊔ edge u v).Adj a b ↔
      G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    simp only [sup_adj, edge_adj]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.1
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
  by_cases hx : x = u
  · subst x
    have hs : (G ⊔ edge u v).neighborSet u = insert v (G.neighborSet u) := by
      ext y
      rw [mem_neighborSet, he, Set.mem_insert_iff, mem_neighborSet]
      simp [hne, or_comm]
    unfold ndegree
    rw [hs, if_pos (Or.inl rfl), Set.ncard_insert_of_notMem (by exact huv)]
  by_cases hy : x = v
  · subst x
    have hs : (G ⊔ edge u v).neighborSet v = insert u (G.neighborSet v) := by
      ext y
      rw [mem_neighborSet, he, Set.mem_insert_iff, mem_neighborSet]
      simp [hne.symm, or_comm]
    unfold ndegree
    rw [hs, if_pos (Or.inr rfl), Set.ncard_insert_of_notMem (by exact fun h ↦ huv h.symm)]
  have hs : (G ⊔ edge u v).neighborSet x = G.neighborSet x := by
    ext y
    rw [mem_neighborSet, he, mem_neighborSet]
    simp [hx, hy]
  simp [ndegree, hs, hx, hy]

theorem zz0h {G H : SimpleGraph V} (S : Finset V)
    (hdeg : ∀ x, ndegree H x = if x ∈ S then 0 else ndegree G x)
    (hS : ∀ x ∈ S, ndegree G x = 2) :
    potential G - potential H = ((S.card : ℝ) * √2) / 2 := by
  unfold potential
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  have h (x : V) : √(ndegree G x : ℝ) - √(ndegree H x : ℝ) =
      if x ∈ S then √2 else 0 := by
    rw [hdeg]
    by_cases hx : x ∈ S
    · simp [hx, hS x hx]
    · simp [hx]
  simp_rw [h]
  rw [← sum_filter]
  simp

theorem zz0l {G H : SimpleGraph V} (S : Finset V)
    (hdeg : ∀ x, ndegree H x = if x ∈ S then 0 else ndegree G x)
    (hS : ∀ x ∈ S, ndegree G x = 2) :
    H.edgeSet.ncard + S.card = G.edgeSet.ncard := by
  have h (x : V) : ndegree G x = ndegree H x + if x ∈ S then 2 else 0 := by
    rw [hdeg]
    by_cases hx : x ∈ S
    · simp [hx, hS x hx]
    · simp [hx]
  have hs := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ ↦ h x)
  rw [sum_add_distrib, ← sum_filter] at hs
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at hs
  simp_rw [zz07] at hs
  rw [G.sum_degrees_eq_twice_card_edges, H.sum_degrees_eq_twice_card_edges] at hs
  have hcard (K : SimpleGraph V) : K.edgeSet.ncard = K.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']
    rfl
  rw [hcard H, hcard G]
  change 2 * G.edgeFinset.card = 2 * H.edgeFinset.card + S.card * 2 at hs
  omega

theorem zz0n {G H : SimpleGraph V} (S : Finset V) (hG : G.IsCycles)
    (hdeg : ∀ x, ndegree H x = if x ∈ S then 0 else ndegree G x) : H.IsCycles := by
  intro x hx
  have hpos : 0 < ndegree H x := (Set.ncard_pos (Set.toFinite _)).mpr hx
  change ndegree H x = 2
  have hn : x ∉ S := by
    intro he
    simp [hdeg, he] at hpos
  rw [hdeg, if_neg hn]
  have hpos' : 0 < ndegree G x := by simpa [hdeg, hn] using hpos
  exact hG ((Set.ncard_pos (Set.toFinite _)).mp hpos')

theorem zz0x {G : SimpleGraph V} {u v a b : V}
    (huv : G.Adj u v) (hua : G.Adj u a) (hvb : G.Adj v b)
    (hva : v ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    (hNu : ∀ {x}, G.Adj u x → x = v ∨ x = a)
    (hNv : ∀ {x}, G.Adj v x → x = u ∨ x = b) :
    (inGraph G).ncard = 2 * (inGraph (deleteEndpoints G v u)).ncard +
      (inGraph ((deleteEndpoints G v u).deleteIncidenceSet a)).ncard +
      (inGraph ((deleteEndpoints G v u).deleteIncidenceSet b)).ncard +
      (inGraph (deleteEndpoints (deleteEndpoints G v u) b a)).ncard := by
  let H := deleteEndpoints G v u
  let K := G.deleteIncidenceSet v
  let L := deleteEndpoints G v b
  have hK : K.Adj u a := deleteIncidenceSet_adj.mpr ⟨hua, huv.ne, hva.symm⟩
  have hL : L.Adj u a := deleteEndpoints_adj.mpr ⟨hua, huv.ne, hva.symm, hub, hab⟩
  have hN_K (x : V) (hx : K.Adj u x) : x = a :=
    (hNu (deleteIncidenceSet_adj.mp hx).1).resolve_left (deleteIncidenceSet_adj.mp hx).2.2
  have hN_L (x : V) (hx : L.Adj u x) : x = a :=
    (hNu (deleteEndpoints_adj.mp hx).1).resolve_left (deleteEndpoints_adj.mp hx).2.2.1
  have hL₁ : L.deleteIncidenceSet u = H.deleteIncidenceSet b := by
    ext x y
    simp only [L, H, deleteIncidenceSet_adj, deleteEndpoints_adj]
    tauto
  have hL₂ : deleteEndpoints L u a = deleteEndpoints H b a := by
    ext x y
    simp only [L, H, deleteEndpoints_adj]
    tauto
  have h₁ := zz08 huv.symm hvb hub (@hNv)
  change (inGraph G).ncard = (inGraph K).ncard + (inGraph H).ncard + (inGraph L).ncard at h₁
  rw [h₁, matchings_leaf hK hN_K, matchings_leaf hL hN_L, hL₁, hL₂]
  simp only [H, K, deleteEndpoints]
  omega

theorem cycle_contractions_matchings {G : SimpleGraph V} {u v a b : V}
    (huv : G.Adj u v) (hua : G.Adj u a) (hvb : G.Adj v b)
    (hva : v ≠ a) (hub : u ≠ b) (hab : a ≠ b) (hnab : ¬G.Adj a b)
    (hNu : ∀ {x}, G.Adj u x → x = v ∨ x = a)
    (hNv : ∀ {x}, G.Adj v x → x = u ∨ x = b) :
    (inGraph G).ncard =
      (inGraph ((G.deleteIncidenceSet u) ⊔ edge a v)).ncard +
      (inGraph ((deleteEndpoints G v u) ⊔ edge a b)).ncard := by
  let H := deleteEndpoints G v u
  let F := (G.deleteIncidenceSet u) ⊔ edge a v
  let K := H ⊔ edge a b
  have hFadj (x : V) : F.Adj v x ↔ x = a ∨ x = b := by
    unfold F
    simp only [sup_adj, deleteIncidenceSet_adj, edge_adj]
    constructor
    · rintro (⟨h, _, hx⟩ | ⟨h, _⟩)
      · exact Or.inr ((hNv h).resolve_left hx)
      · exact Or.inl (h.resolve_left (fun h ↦ hva h.1)).2
    · rintro (rfl | rfl)
      · exact Or.inr (by simp [hva])
      · exact Or.inl ⟨hvb, huv.ne.symm, hub.symm⟩
  have hFd : F.deleteIncidenceSet v = H := by
    ext x y
    simp only [F, H, sup_adj, edge_adj, deleteIncidenceSet_adj, deleteEndpoints_adj]
    tauto
  have hFa : deleteEndpoints F v a = H.deleteIncidenceSet a := by
    unfold deleteEndpoints
    rw [hFd]
  have hFb : deleteEndpoints F v b = H.deleteIncidenceSet b := by
    unfold deleteEndpoints
    rw [hFd]
  have hF := zz08 ((hFadj a).2 (Or.inl rfl))
    ((hFadj b).2 (Or.inr rfl)) hab (fun h ↦ (hFadj _).1 h)
  rw [hFd, hFa, hFb] at hF
  have hKadj : K.Adj a b := (sup_adj _ _ _ _).2 (Or.inr ((edge_adj _ _ _ _).2
    ⟨Or.inl ⟨rfl, rfl⟩, hab⟩))
  have hK₁ : deleteEdge K a b = H := by
    ext x y
    simp only [K, deleteEdge_adj, sup_adj, edge_adj]
    constructor
    · rintro ⟨h | ⟨he, _⟩, hne⟩
      · exact h
      · exact (hne (Sym2.eq_iff.mpr he)).elim
    · intro h
      refine ⟨Or.inl h, ?_⟩
      intro he
      exact hnab (by rw [← mem_edgeSet, ← he, mem_edgeSet]; exact (deleteEndpoints_adj.mp h).1)
  have hK₂ : deleteEndpoints K a b = deleteEndpoints H b a := by
    ext x y
    simp only [K, deleteEndpoints_adj, sup_adj, edge_adj]
    tauto
  have hK := zz01 hKadj
  rw [hK₁, hK₂] at hK
  rw [zz0x huv hua hvb hva hub hab (@hNu) (@hNv)]
  change _ = (inGraph F).ncard + (inGraph K).ncard
  rw [hF, hK]
  simp only [H]
  omega

theorem delete_vertex_eq_of_ndegree_zero {G : SimpleGraph V} {x : V}
    (hx : ndegree G x = 0) : G.deleteIncidenceSet x = G := by
  ext a b
  rw [deleteIncidenceSet_adj]
  constructor
  · exact fun h ↦ h.1
  · intro hab
    refine ⟨hab, ?_, ?_⟩
    · rintro rfl
      have h := ndegree_pos hab.symm
      omega
    · rintro rfl
      have h := ndegree_pos hab
      omega

theorem cycle_bound_triangle {G : SimpleGraph V} (hG : G.IsCycles) {u v a : V}
    (huv : G.Adj u v) (hua : G.Adj u a) (hva : G.Adj v a) :
    ∃ H : SimpleGraph V, H.IsCycles ∧ H.edgeSet.ncard < G.edgeSet.ncard ∧
      (inGraph G).ncard = 4 * (inGraph H).ncard ∧
      potential G - potential H = (3 : ℝ) * √2 / 2 := by
  let H := deleteEndpoints G v u
  let K := G.deleteIncidenceSet v
  have hU := zz03 hG huv
  have hV := zz03 hG huv.symm
  have hA := zz03 hG hua.symm
  have hNu := @zz00 _ _ G u v a hU huv hua hva.ne
  have hNv := @zz00 _ _ G v u a hV huv.symm hva hua.ne
  have hNa := @zz00 _ _ G a u v hA hua.symm hva.symm huv.ne
  have hdiff : deleteEndpoints G v a = H := by
    ext x y
    simp only [H, deleteEndpoints_adj]
    constructor
    · rintro ⟨h, hxv, hyv, hxa, hya⟩
      refine ⟨h, hxv, hyv, ?_, ?_⟩
      · intro hx
        subst x
        exact (hNu h).elim hyv hya
      · intro hy
        subst y
        exact (hNu h.symm).elim hxv hxa
    · rintro ⟨h, hxv, hyv, hxu, hyu⟩
      refine ⟨h, hxv, hyv, ?_, ?_⟩
      · intro hx
        subst x
        exact (hNa h).elim hyu hyv
      · intro hy
        subst y
        exact (hNa h.symm).elim hxu hxv
  have hd (x : V) : ndegree H x = if x ∈ ({u, v, a} : Finset V) then 0 else ndegree G x := by
    rw [zz0y G v u x huv.ne.symm]
    by_cases hxu : x = u
    · simp [hxu]
    by_cases hxv : x = v
    · simp [hxv]
    by_cases hxa : x = a
    · subst x
      simp [hua.ne.symm, hva.ne.symm, hua.symm, hva.symm, hA]
    have h₁ : ¬G.Adj x u := fun h ↦ (hNu h.symm).elim hxv hxa
    have h₂ : ¬G.Adj x v := fun h ↦ (hNv h.symm).elim hxu hxa
    simp [hxu, hxv, hxa, h₁, h₂]
  have hS : ∀ x ∈ ({u, v, a} : Finset V), ndegree G x = 2 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx <;> rw [hx] <;> assumption
  have hdrop := zz0h ({u, v, a} : Finset V) hd hS
  simp [card_insert_of_notMem, huv.ne, hua.ne, hva.ne] at hdrop
  refine ⟨H, zz0n _ hG hd, zz0e huv.symm, ?_, hdrop⟩
  have hk : K.Adj u a := deleteIncidenceSet_adj.mpr ⟨hua, huv.ne, hva.ne.symm⟩
  have hKonly (x : V) (hx : K.Adj u x) : x = a :=
    (hNu (deleteIncidenceSet_adj.mp hx).1).resolve_left (deleteIncidenceSet_adj.mp hx).2.2
  have hd0 : ndegree H a = 0 := by simp [hd]
  have heq : deleteEndpoints K u a = H := delete_vertex_eq_of_ndegree_zero hd0
  have hK := matchings_leaf hk hKonly
  change _ = (inGraph H).ncard + _ at hK
  rw [heq] at hK
  have hGcount := zz08 huv.symm hva hua.ne (@hNv)
  change _ = (inGraph K).ncard + (inGraph H).ncard + _ at hGcount
  rw [hdiff, hK] at hGcount
  omega

theorem zz0p {G : SimpleGraph V} {u v a b : V}
    (huv : G.Adj u v) (hab : a ≠ b) (hua : G.Adj u a) (hvb : G.Adj v b)
    (hNu : ∀ {x}, G.Adj u x → x = v ∨ x = a)
    (hNv : ∀ {x}, G.Adj v x → x = u ∨ x = b)
    (x : V) :
    ndegree (deleteEndpoints G v u) x =
      if x = u ∨ x = v then 0 else
        if x = a ∨ x = b then ndegree G x - 1 else ndegree G x := by
  rw [zz0y G v u x huv.ne.symm]
  by_cases hxu : x = u
  · simp [hxu]
  by_cases hxv : x = v
  · simp [hxv]
  have ha : G.Adj x u ↔ x = a :=
    ⟨fun h ↦ (hNu h.symm).resolve_left hxv, fun h ↦ h.symm ▸ hua.symm⟩
  have hb : G.Adj x v ↔ x = b :=
    ⟨fun h ↦ (hNv h.symm).resolve_left hxu, fun h ↦ h.symm ▸ hvb.symm⟩
  simp only [hxu, hxv, false_or, if_false]
  rw [ha, hb]
  by_cases hxa : x = a
  · simp [hxa, hab]
  by_cases hxb : x = b
  · simp [hxb, hab.symm]
  simp [hxa, hxb]

theorem cycle_bound_square {G : SimpleGraph V} (hG : G.IsCycles) {u v a b : V}
    (huv : G.Adj u v) (hua : G.Adj u a) (hvb : G.Adj v b) (hab : G.Adj a b)
    (hva : v ≠ a) (hub : u ≠ b)
    (hNu : ∀ {x}, G.Adj u x → x = v ∨ x = a)
    (hNv : ∀ {x}, G.Adj v x → x = u ∨ x = b) :
    ∃ R : SimpleGraph V, R.IsCycles ∧ R.edgeSet.ncard < G.edgeSet.ncard ∧
      (inGraph G).ncard = 7 * (inGraph R).ncard ∧
      potential G - potential R = (4 : ℝ) * √2 / 2 := by
  let H := deleteEndpoints G v u
  let R := deleteEndpoints H b a
  have hAb : H.Adj a b :=
    deleteEndpoints_adj.mpr ⟨hab, hva.symm, hvb.ne.symm, hua.ne.symm, hub.symm⟩
  have hNa := @zz00 _ _ G a u b (zz03 hG hab)
    hua.symm hab hub
  have hNb := @zz00 _ _ G b v a (zz03 hG hab.symm)
    hvb.symm hab.symm hva
  have hHA (x : V) (hx : H.Adj a x) : x = b :=
    (hNa (deleteEndpoints_adj.mp hx).1).resolve_left (deleteEndpoints_adj.mp hx).2.2.2.2
  have hHB (x : V) (hx : H.Adj b x) : x = a :=
    (hNb (deleteEndpoints_adj.mp hx).1).resolve_left (deleteEndpoints_adj.mp hx).2.2.1
  have hH x := zz0p huv hab.ne hua hvb (@hNu) (@hNv) x
  have hRA : R = H.deleteIncidenceSet a := by
    ext x y
    simp only [R, deleteEndpoints_adj, deleteIncidenceSet_adj]
    constructor
    · rintro ⟨h, _, _, hxa, hya⟩
      exact ⟨h, hxa, hya⟩
    · rintro ⟨h, hxa, hya⟩
      refine ⟨h, ?_, ?_, hxa, hya⟩
      · intro hx
        subst x
        exact hya (hHB y h)
      · intro hy
        subst y
        exact hxa (hHB x h.symm)
  have hRB : R = H.deleteIncidenceSet b := by
    ext x y
    simp only [R, deleteEndpoints_adj, deleteIncidenceSet_adj]
    constructor
    · rintro ⟨h, hxb, hyb, _, _⟩
      exact ⟨h, hxb, hyb⟩
    · rintro ⟨h, hxb, hyb⟩
      refine ⟨h, hxb, hyb, ?_, ?_⟩
      · intro hx
        subst x
        exact hyb (hHA y h)
      · intro hy
        subst y
        exact hxb (hHA x h.symm)
  have hdeg (x : V) : ndegree R x = if x ∈ ({u, v, a, b} : Finset V) then 0 else ndegree G x := by
    rw [zz0y H b a x hab.ne.symm]
    by_cases hxa : x = a
    · simp [hxa]
    by_cases hxb : x = b
    · simp [hxb]
    have hnA : ¬H.Adj x a := fun h ↦ hxb (hHA x h.symm)
    have hnB : ¬H.Adj x b := fun h ↦ hxa (hHB x h.symm)
    change _ = _
    rw [show ndegree H x = _ from hH x]
    simp [hxa, hxb, hnA, hnB]
  have hS : ∀ x ∈ ({u, v, a, b} : Finset V), ndegree G x = 2 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx | hx
    · rw [hx]; exact zz03 hG huv
    · rw [hx]; exact zz03 hG huv.symm
    · rw [hx]; exact zz03 hG hua.symm
    · rw [hx]; exact zz03 hG hvb.symm
  have hds := zz0l ({u, v, a, b} : Finset V) hdeg hS
  have hdrop := zz0h ({u, v, a, b} : Finset V) hdeg hS
  have huS : u ∉ ({v, a, b} : Finset V) := by simp [huv.ne, hua.ne, hub]
  have hvS : v ∉ ({a, b} : Finset V) := by simp [hva, hvb.ne]
  have habS : a ∉ ({b} : Finset V) := by simp [hab.ne]
  rw [card_insert_of_notMem huS, card_insert_of_notMem hvS, card_insert_of_notMem habS,
    card_singleton] at hds hdrop
  refine ⟨R, zz0n _ hG hdeg, by omega, ?_, by simpa using hdrop⟩
  have hc := zz0x huv hua hvb hva hub hab.ne (@hNu) (@hNv)
  change (inGraph G).ncard = 2 * (inGraph H).ncard + (inGraph (H.deleteIncidenceSet a)).ncard +
    (inGraph (H.deleteIncidenceSet b)).ncard + (inGraph R).ncard at hc
  rw [← hRA, ← hRB] at hc
  have hHcount := matchings_leaf hAb.symm hHB
  change (inGraph H).ncard = (inGraph (H.deleteIncidenceSet b)).ncard + (inGraph R).ncard at hHcount
  rw [← hRB] at hHcount
  omega

theorem cycle_contractions_degree {G : SimpleGraph V} {u v a b : V}
    (huv : G.Adj u v) (hua : G.Adj u a) (hvb : G.Adj v b)
    (hva : v ≠ a) (hub : u ≠ b) (hab : a ≠ b) (hnab : ¬G.Adj a b)
    (hNu : ∀ {x}, G.Adj u x → x = v ∨ x = a)
    (hNv : ∀ {x}, G.Adj v x → x = u ∨ x = b) :
    (∀ x, ndegree ((G.deleteIncidenceSet u) ⊔ edge a v) x = if x ∈ ({u} : Finset V) then 0 else ndegree G x) ∧
    (∀ x, ndegree ((deleteEndpoints G v u) ⊔ edge a b) x = if x ∈ ({u, v} : Finset V) then 0 else ndegree G x) := by
  have hnav : ¬(G.deleteIncidenceSet u).Adj a v := by
    intro h
    rcases hNv (deleteIncidenceSet_adj.mp h).1.symm with h | h
    · exact hua.ne h.symm
    · exact hab h
  have hhab : ¬(deleteEndpoints G v u).Adj a b := fun h ↦ hnab (deleteEndpoints_adj.mp h).1
  constructor
  · intro x
    rw [ndegree_sup_edge hva.symm hnav, zz04]
    by_cases hxu : x = u
    · simp [hxu, hua.ne, huv.ne]
    have hiff : G.Adj x u ↔ x = a ∨ x = v := by
      constructor
      · intro h; exact (hNu h.symm).symm
      · rintro (rfl | rfl)
        · exact hua.symm
        · exact huv.symm
    simp only [hiff, hxu, if_false, mem_singleton]
    split
    · rename_i h
      have hn := ndegree_pos (hiff.mpr h).symm
      omega
    · rfl
  · intro x
    rw [ndegree_sup_edge hab hhab, zz0p huv hab hua hvb (@hNu) (@hNv)]
    simp only [mem_insert, mem_singleton]
    by_cases hxu : x = u
    · simp [hxu, hua.ne, hub]
    by_cases hxv : x = v
    · simp [hxv, hva, hvb.ne]
    simp only [hxu, hxv, false_or, if_false]
    by_cases hxa : x = a
    · subst x
      simp only [true_or, if_true]
      have hn := ndegree_pos hua
      omega
    by_cases hxb : x = b
    · subst x
      simp only [or_true, if_true]
      have hn := ndegree_pos hvb
      omega
    simp [hxa, hxb]

theorem matching_bound_cycles (G : SimpleGraph V) (hG : G.IsCycles) :
    ((inGraph G).ncard : ℝ) ≤ 2 ^ potential G := by
  let P (G : SimpleGraph V) : Prop := G.IsCycles → ((inGraph G).ncard : ℝ) ≤ 2 ^ potential G
  revert hG
  change P G
  refine (measure (fun H : SimpleGraph V ↦ H.edgeSet.ncard)).wf.induction G ?_
  intro G IH hG
  have IH' (F : SimpleGraph V) (hF : F.edgeSet.ncard < G.edgeSet.ncard) (hFC : F.IsCycles) :
      ((inGraph F).ncard : ℝ) ≤ 2 ^ potential F := IH F hF hFC
  by_cases hbot : G = ⊥
  · subst G
    have he : inGraph (⊥ : SimpleGraph V) = {⊥} := by
      ext M
      constructor
      · intro h
        exact Set.mem_singleton_iff.mpr (le_bot_iff.mp h.1)
      · intro h
        obtain rfl := Set.mem_singleton_iff.mp h
        refine ⟨le_rfl, ?_⟩
        intro a b c h _
        exact h.elim
    simp [he, potential, ndegree]
  obtain ⟨e, he⟩ := SimpleGraph.edgeSet_nonempty.mpr hbot
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : G.Adj u v := by rwa [← mem_edgeSet]
    have hU := zz03 hG huv
    have hV := zz03 hG huv.symm
    obtain ⟨a, hva, hua⟩ := zz0k hU huv
    obtain ⟨b, hub, hvb⟩ := zz0k hV huv.symm
    have hNu := @zz00 _ _ G u v a hU huv hua hva
    have hNv := @zz00 _ _ G v u b hV huv.symm hvb hub
    have hrec (F : SimpleGraph V) (hc : F.IsCycles) (hs : F.edgeSet.ncard < G.edgeSet.ncard)
        (m : ℕ) (hm : (inGraph G).ncard = m * (inGraph F).ncard)
        (hp : (m : ℝ) ≤ (2 : ℝ) ^ (potential G - potential F)) :
        ((inGraph G).ncard : ℝ) ≤ 2 ^ potential G := by
      rw [hm, Nat.cast_mul]
      calc
        _ ≤ (2 : ℝ) ^ (potential G - potential F) * (2 : ℝ) ^ potential F :=
          mul_le_mul hp (IH' F hs hc) (by positivity) (by positivity)
        _ = _ := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
    by_cases hab : a = b
    · subst b
      obtain ⟨F, hc, hs, hm, hp⟩ := cycle_bound_triangle hG huv hua hvb
      refine hrec F hc hs 4 hm ?_
      rw [hp]
      have h : (2 : ℝ) ≤ 3 * √2 / 2 := by linarith [zz0g]
      simpa only [Nat.cast_ofNat, Real.rpow_two, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
        using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
    by_cases hadj : G.Adj a b
    · obtain ⟨F, hc, hs, hm, hp⟩ := cycle_bound_square hG huv hua hvb hadj hva hub
        (@hNu) (@hNv)
      refine hrec F hc hs 7 hm ?_
      rw [hp]
      have h : (7 : ℝ) ≤ (2 : ℝ) ^ (45 / 16 : ℝ) := by
        apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 7) (by positivity) (by decide : 16 ≠ 0)).mp
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num [Real.rpow_natCast, show (45 / 16 : ℝ) * ↑(16 : ℕ) = ↑(45 : ℕ) by norm_num]
      exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [zz0g]))
    let F := (G.deleteIncidenceSet u) ⊔ edge a v
    let H := (deleteEndpoints G v u) ⊔ edge a b
    have hc := cycle_contractions_matchings huv hua hvb hva hub hab hadj
      (@hNu) (@hNv)
    change (inGraph G).ncard = (inGraph F).ncard + (inGraph H).ncard at hc
    obtain ⟨hf, hh⟩ := cycle_contractions_degree huv hua hvb hva hub hab hadj
      (@hNu) (@hNv)
    have hSF : ∀ x ∈ ({u} : Finset V), ndegree G x = 2 := by aesop
    have hSH : ∀ x ∈ ({u, v} : Finset V), ndegree G x = 2 := by aesop
    have hfsize := zz0l ({u} : Finset V) hf hSF
    have hhsize := zz0l ({u, v} : Finset V) hh hSH
    have hfpot := zz0h ({u} : Finset V) hf hSF
    have hhpot := zz0h ({u, v} : Finset V) hh hSH
    change F.edgeSet.ncard + ({u} : Finset V).card = G.edgeSet.ncard at hfsize
    change H.edgeSet.ncard + ({u, v} : Finset V).card = G.edgeSet.ncard at hhsize
    change potential G - potential F = (({u} : Finset V).card : ℝ) * √2 / 2 at hfpot
    change potential G - potential H = (({u, v} : Finset V).card : ℝ) * √2 / 2 at hhpot
    simp only [card_singleton, card_pair huv.ne] at hfsize hhsize
    simp only [card_singleton, card_pair huv.ne, Nat.cast_one, Nat.cast_ofNat] at hfpot hhpot
    have hb₁ := IH' F (by omega) (zz0n _ hG hf)
    have hb₂ := IH' H (by omega) (zz0n _ hG hh)
    rw [hc, Nat.cast_add]
    calc
      _ ≤ (2 : ℝ) ^ potential F + (2 : ℝ) ^ potential H := add_le_add hb₁ hb₂
      _ = (2 : ℝ) ^ potential G * ((2 : ℝ) ^ (-(√2 / 2)) + (2 : ℝ) ^ (-√2)) := by
        have hfp : potential F = potential G + -(√2 / 2) := by linarith
        have hhp : potential H = potential G + -√2 := by linarith
        rw [hfp, hhp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_add]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) branch_bound_leaf

/-- Yang's degree bound for the number of matchings. -/
theorem matching_bound (G : SimpleGraph V) :
    ((inGraph G).ncard : ℝ) ≤ (2 : ℝ) ^ potential G :=
  matching_bound_of_cycles G matching_bound_cycles

end Erdos59C4.Matching

namespace Erdos59C4

open SimpleGraph Finset

variable {V B : Type*}

/-- Split a vertex into copies indexed by labels of its neighbors. -/
def splitGraph (G : SimpleGraph V) (label : V → V → B) : SimpleGraph (V × B) where
  Adj a b := G.Adj a.1 b.1 ∧ a.2 = label a.1 b.1 ∧ b.2 = label b.1 a.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

theorem splitGraph_mono {I J : SimpleGraph V} (h : I ≤ J) (label : V → V → B) :
    splitGraph I label ≤ splitGraph J label := by
  intro a b hab
  exact ⟨h hab.1, hab.2⟩

theorem splitGraph_injective (label : V → V → B) :
    Function.Injective (fun I : SimpleGraph V ↦ splitGraph I label) := by
  intro I J h
  change splitGraph I label = splitGraph J label at h
  ext a b
  have he (K : SimpleGraph V) : K.Adj a b ↔
      (splitGraph K label).Adj (a, label a b) (b, label b a) :=
    ⟨fun h ↦ ⟨h, rfl, rfl⟩, fun h ↦ h.1⟩
  rw [he I, he J, h]

open scoped Classical

noncomputable def commonNeighborRecord (I Q : SimpleGraph V) (d : Q.Dart) : Option V :=
  if h : ∃ x : V, I.Adj d.fst x ∧ I.Adj d.snd x then some h.choose else none

theorem commonNeighborRecord_spec {I Q : SimpleGraph V} {d : Q.Dart} {x : V}
    (hx : commonNeighborRecord I Q d = some x) : I.Adj d.fst x ∧ I.Adj d.snd x := by
  unfold commonNeighborRecord at hx
  split at hx
  · rename_i h
    rw [← Option.some.inj hx]
    exact h.choose_spec
  · contradiction

theorem commonNeighborRecord_eq_some {I Q : SimpleGraph V} (hI : (cycleGraph 4).Free I)
    {d : Q.Dart} {x : V} (ha : I.Adj d.fst x) (hb : I.Adj d.snd x) :
    commonNeighborRecord I Q d = some x := by
  have hx : ∃ y : V, I.Adj d.fst y ∧ I.Adj d.snd y := ⟨x, ha, hb⟩
  rw [commonNeighborRecord, dif_pos hx]
  congr 1
  exact zz02 hI d.fst_ne_snd hx.choose_spec.1 hx.choose_spec.2 ha hb

/-- The edges removed by a record. Recording both orientations avoids any ordering on vertices. -/
def recordedEdges {Q : SimpleGraph V} (record : Q.Dart → Option V) : SimpleGraph V :=
  fromEdgeSet {e | ∃ (d : Q.Dart) (x : V), record d = some x ∧ s(d.fst, x) = e}

theorem recordedEdges_le (I Q : SimpleGraph V) :
    recordedEdges (commonNeighborRecord I Q) ≤ I := by
  intro a b hab
  obtain ⟨d, x, hx, he⟩ := hab.1
  rw [← mem_edgeSet, ← he, mem_edgeSet]
  exact (commonNeighborRecord_spec hx).1

/-- What remains after removing the recorded edges splits into a matching. -/
theorem split_trimmed_isMatching {G I Q : SimpleGraph V} (label : V → V → B)
    (hle : I ≤ G) (hI : (cycleGraph 4).Free I)
    (clique : ∀ {a b c : V}, G.Adj a b → G.Adj a c →
      label a b = label a c → b ≠ c → Q.Adj b c) :
    Matching.IsMatching (splitGraph (I \ recordedEdges (commonNeighborRecord I Q)) label) := by
  intro a b c hab hac
  have hlab : a.2 = label a.1 b.1 := hab.2.1
  have hlac : a.2 = label a.1 c.1 := hac.2.1
  have hb : b.2 = label b.1 a.1 := hab.2.2
  have hc : c.2 = label c.1 a.1 := hac.2.2
  obtain ⟨hab, hab'⟩ := (sdiff_adj _ _ _ _).mp hab.1
  have hac := ((sdiff_adj _ _ _ _).mp hac.1).1
  have he : b.1 = c.1 := by
    by_contra hne
    let d : Q.Dart := ⟨(b.1, c.1), clique (hle hab) (hle hac) (hlab.symm.trans hlac) hne⟩
    have hrec : commonNeighborRecord I Q d = some a.1 :=
      commonNeighborRecord_eq_some hI hab.symm hac.symm
    exact hab' ⟨⟨d, a.1, hrec, Sym2.eq_swap⟩, hab.ne⟩
  exact Prod.ext he (by rw [hb, hc, he])

theorem recover_from_record {I J Q : SimpleGraph V} (label : V → V → B)
    (hr : commonNeighborRecord I Q = commonNeighborRecord J Q)
    (hm : splitGraph (I \ recordedEdges (commonNeighborRecord I Q)) label =
      splitGraph (J \ recordedEdges (commonNeighborRecord J Q)) label) : I = J := by
  have hsubI := recordedEdges_le I Q
  have hsubJ := recordedEdges_le J Q
  have h := splitGraph_injective label hm
  rw [hr] at h hsubI
  exact calc
    I = I \ recordedEdges (commonNeighborRecord J Q) ⊔
        recordedEdges (commonNeighborRecord J Q) := (sdiff_sup_cancel hsubI).symm
    _ = J \ recordedEdges (commonNeighborRecord J Q) ⊔
        recordedEdges (commonNeighborRecord J Q) := by rw [h]
    _ = J := sdiff_sup_cancel hsubJ

variable [Fintype V] [Fintype B]

/-- Bound the number of free graphs by the number of records times the number of matchings. -/
theorem ncard_freeIn_le_records_mul_matchings (G Q : SimpleGraph V) [DecidableRel Q.Adj]
    (label : V → V → B)
    (clique : ∀ {a b c : V}, G.Adj a b → G.Adj a c →
      label a b = label a c → b ≠ c → Q.Adj b c) :
    (freeIn G).ncard ≤ (Fintype.card V + 1) ^ Fintype.card Q.Dart *
      (Matching.inGraph (splitGraph G label)).ncard := by
  classical
  let encode (I : freeIn G) : (Q.Dart → Option V) × Matching.inGraph (splitGraph G label) :=
    ⟨commonNeighborRecord I.1 Q, ⟨splitGraph (I.1 \ recordedEdges
      (commonNeighborRecord I.1 Q)) label, splitGraph_mono (sdiff_le.trans I.2.1) label,
      split_trimmed_isMatching label I.2.1 I.2.2 (@clique)⟩⟩
  have hinj : Function.Injective encode := by
    intro I J he
    apply Subtype.ext
    exact recover_from_record label (congrArg Prod.fst he)
      (congrArg (fun x ↦ x.2.val) he)
  have h := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Set.fintypeCard_eq_ncard]
    using h

theorem degree_splitGraph_eq (G : SimpleGraph V) (label : V → V → B) (a : V) (L : B)
    [DecidableRel G.Adj] [DecidableEq B]
    [DecidableRel (splitGraph G label).Adj] :
    (splitGraph G label).degree (a, L) =
      ((G.neighborFinset a).filter (fun b ↦ L = label a b)).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let f : V → V × B := fun b ↦ (b, label b a)
  have hmap : ((G.neighborFinset a).filter (fun b ↦ L = label a b)).image f =
      (splitGraph G label).neighborFinset (a, L) := by
    ext x
    simp only [mem_image, mem_filter, mem_neighborFinset, f]
    constructor
    · rintro ⟨b, ⟨hb, hl⟩, rfl⟩
      exact ⟨hb, hl, rfl⟩
    · rintro ⟨hb, hl, hx⟩
      exact ⟨x.1, ⟨hb, hl⟩, Prod.ext rfl hx.symm⟩
  rw [← hmap, card_image_of_injective]
  exact fun x y hx ↦ congrArg Prod.fst hx

end Erdos59C4

namespace Erdos59C4

open Finset SimpleGraph
open scoped Classical

variable {V B : Type*} [Fintype V]

/-- The neighbors of a carrying label L. -/
noncomputable def labelGroup (G : SimpleGraph V) (label : V → V → B) (a : V) (L : B) :
    Finset V := univ.filter fun x ↦ G.Adj a x ∧ label a x = L

@[simp] theorem mem_labelGroup {G : SimpleGraph V} {label : V → V → B}
    {a x : V} {L : B} :
    x ∈ labelGroup G label a L ↔ G.Adj a x ∧ label a x = L := by
  simp [labelGroup]

/-- The blocks of size strictly less than t. -/
noncomputable def smallBlocks (G D : SimpleGraph V) (label : V → V → B) (t : ℕ)
    (separate : ∀ {a b c : V}, G.Adj a b → G.Adj a c →
      (labelGroup G label a (label a b)).card < t →
      (labelGroup G label a (label a c)).card < t →
      D.Adj b c → label a b = label a c) : NeighborBlocks G D where
  part a x :=
    let S := labelGroup G label a (label a x)
    if S.card < t then S else ∅
  adjacent := by
    intro a x hx
    dsimp only at hx
    split at hx
    · exact (mem_labelGroup.mp hx).1
    · simp at hx
  eq_of_mem := by
    intro a x y hy
    dsimp only at hy ⊢
    split at hy
    · have he := (mem_labelGroup.mp hy).2
      simp only [he]
    · simp at hy
  same_of_adj := by
    intro a x y hx hy hD
    dsimp only at hx hy ⊢
    split at hx
    · rename_i hxs
      split at hy
      · rename_i hys
        have hax := (mem_labelGroup.mp hx).1
        have hay := (mem_labelGroup.mp hy).1
        have he := separate hax hay hxs hys hD
        rw [if_pos hxs]
        exact mem_labelGroup.mpr ⟨hay, he.symm⟩
      · simp at hy
    · simp at hx

theorem sum_weight_over_group (G D : SimpleGraph V) (label : V → V → B) (t : ℕ)
    (separate : ∀ {a b c : V}, G.Adj a b → G.Adj a c →
      (labelGroup G label a (label a b)).card < t →
      (labelGroup G label a (label a c)).card < t →
      D.Adj b c → label a b = label a c) (a : V) (L : B) :
    ∑ x ∈ labelGroup G label a L, (smallBlocks G D label t (@separate)).weight a x =
      if (labelGroup G label a L).card < t then Real.sqrt (labelGroup G label a L).card else 0 := by
  let S := labelGroup G label a L
  let P := smallBlocks G D label t (@separate)
  change ∑ x ∈ S, P.weight a x = if S.card < t then Real.sqrt S.card else 0
  by_cases ht : S.card < t
  · rw [if_pos ht]
    have hsum : ∑ x ∈ S, P.weight a x = (S.card : ℝ) * (Real.sqrt S.card)⁻¹ := by
      calc
        _ = ∑ _x ∈ S, (Real.sqrt S.card)⁻¹ := by
          refine sum_congr rfl fun x hx ↦ ?_
          have he := (mem_labelGroup.mp hx).2
          have hpart : P.part a x = S := by
            dsimp [P, smallBlocks, S] at ht ⊢
            rw [he, if_pos ht]
          rw [NeighborBlocks.weight, hpart, if_pos hx]
        _ = _ := by simp
    rw [hsum]
    calc
      _ = (Real.sqrt S.card * Real.sqrt S.card) * (Real.sqrt S.card)⁻¹ := by
        rw [Real.mul_self_sqrt (show 0 ≤ (S.card : ℝ) by positivity)]
      _ = _ := by
        by_cases hzero : Real.sqrt (S.card : ℝ) = 0
        · simp [hzero]
        · field_simp
  · rw [if_neg ht]
    refine sum_eq_zero fun x hx ↦ ?_
    have he := (mem_labelGroup.mp hx).2
    have hpart : P.part a x = ∅ := by
      dsimp [P, smallBlocks, S] at ht ⊢
      rw [he, if_neg ht]
    simp [NeighborBlocks.weight, hpart]

variable [Fintype B] [DecidableEq B]

theorem sum_sqrt_split_degrees_le (G D : SimpleGraph V) [DecidableRel G.Adj]
    (label : V → V → B) [DecidableRel (splitGraph G label).Adj] {t : ℕ} (ht : 0 < t)
    (separate : ∀ {a b c : V}, G.Adj a b → G.Adj a c →
      (labelGroup G label a (label a b)).card < t →
      (labelGroup G label a (label a c)).card < t →
      D.Adj b c → label a b = label a c) :
    ∑ p : V × B, Real.sqrt ((splitGraph G label).degree p) ≤
      (∑ a, ∑ x, (smallBlocks G D label t (@separate)).weight a x) +
        (2 * (G.edgeFinset.card : ℝ)) / Real.sqrt t := by
  let P := smallBlocks G D label t (@separate)
  have hsmall (a : V) : ∑ L, (if (labelGroup G label a L).card < t then
        Real.sqrt (labelGroup G label a L).card else 0) = ∑ x, P.weight a x := by
    simp_rw [← sum_weight_over_group G D label t (@separate)]
    have hfiber (L : B) : labelGroup G label a L = (G.neighborFinset a).filter
        (fun x ↦ label a x = L) := by
      ext x
      simp
    simp_rw [hfiber]
    rw [sum_fiberwise]
    refine sum_subset (subset_univ _) fun x _ hx ↦ ?_
    have hpart : x ∉ P.part a x := fun h ↦ hx ((mem_neighborFinset G a x).mpr (P.adjacent h))
    change P.weight a x = 0
    simp [NeighborBlocks.weight, hpart]
  have hcard (a : V) : ∑ L, (labelGroup G label a L).card = G.degree a := by
    have hfiber (L : B) : labelGroup G label a L = (G.neighborFinset a).filter
        (fun x ↦ label a x = L) := by
      ext x
      simp
    simp_rw [hfiber]
    rw [← card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _), card_neighborFinset_eq_degree]
  rw [Fintype.sum_prod_type]
  have hbound (a : V) :
      ∑ L, Real.sqrt ((splitGraph G label).degree (a, L)) ≤
        (∑ x, P.weight a x) + (G.degree a : ℝ) / Real.sqrt t := by
    have hdegree (L : B) :
        (splitGraph G label).degree (a, L) = (labelGroup G label a L).card := by
      rw [degree_splitGraph_eq G label a L]
      congr 1
      ext x
      simp [eq_comm]
    rw [← hsmall a, ← hcard a]
    push_cast
    rw [sum_div, ← sum_add_distrib]
    refine sum_le_sum fun L _ ↦ ?_
    rw [hdegree]
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i hl
      rw [zero_add]
      have hpos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ht)
      apply (le_div_iff₀ hpos).mpr
      have hroot : Real.sqrt (t : ℝ) ≤ Real.sqrt (labelGroup G label a L).card :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_not_gt hl)
      refine (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)).trans_eq ?_
      exact Real.mul_self_sqrt (by positivity)
  refine (sum_le_sum fun a _ ↦ hbound a).trans_eq ?_
  rw [sum_add_distrib, ← sum_div]
  have hds : (∑ a, (G.degree a : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hds]

/-- The finite bound inside one container, given the matching bound and an appropriate partition. -/
theorem count_inside_container (G D Q : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj]
    [DecidableRel Q.Adj] (label : V → V → B) [DecidableRel (splitGraph G label).Adj]
    {t : ℕ} (ht : 0 < t) (r : ℕ) (hD : ∀ a, D.degree a ≤ r)
    (clique : ∀ {a b c : V}, G.Adj a b → G.Adj a c →
      label a b = label a c → b ≠ c → Q.Adj b c)
    (separate : ∀ {a b c : V}, G.Adj a b → G.Adj a c →
      (labelGroup G label a (label a b)).card < t →
      (labelGroup G label a (label a c)).card < t →
      D.Adj b c → label a b = label a c)
    (matchingBound : ((Matching.inGraph (splitGraph G label)).ncard : ℝ) ≤
      (2 : ℝ) ^ ((∑ p : V × B, Real.sqrt ((splitGraph G label).degree p)) / 2)) :
    ((freeIn G).ncard : ℝ) ≤ ((Fintype.card V : ℝ) + 1) ^ Fintype.card Q.Dart *
      (2 : ℝ) ^ ((Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 2 +
        2 * ((r : ℝ) + 1) * (G.edgeFinset.card : ℝ) + NeighborBlocks.orderedLightCycles G D)) +
        2 * (G.edgeFinset.card : ℝ) / Real.sqrt t) / 2) := by
  let P := smallBlocks G D label t (@separate)
  have hsum := P.squared_sum_weights_le r hD
  have hs := sum_sqrt_split_degrees_le G D label ht (@separate)
  have hroot := Real.le_sqrt_of_sq_le hsum
  have ht' := add_le_add hroot (le_rfl (a := 2 * (G.edgeFinset.card : ℝ) / Real.sqrt t))
  have hpsi := hs.trans ht'
  have hexponent := div_le_div_of_nonneg_right hpsi (show (0 : ℝ) ≤ 2 by norm_num)
  have hcount : ((freeIn G).ncard : ℝ) ≤ ((Fintype.card V : ℝ) + 1) ^ Fintype.card Q.Dart *
      ((Matching.inGraph (splitGraph G label)).ncard : ℝ) := by
    exact_mod_cast ncard_freeIn_le_records_mul_matchings G Q label (@clique)
  refine hcount.trans (mul_le_mul_of_nonneg_left (matchingBound.trans ?_) (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

end Erdos59C4

namespace Erdos59C4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

/-- Reachability in the graph restricted to a finite vertex set. -/
def ReachesIn (D : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  ∃ p : D.Walk a b, ∀ x ∈ p.support, x ∈ S

theorem ReachesIn.refl {D : SimpleGraph V} {S : Finset V} {x : V} (hx : x ∈ S) :
    ReachesIn D S x x := ⟨.nil, by simpa using hx⟩

theorem ReachesIn.symm {D : SimpleGraph V} {S : Finset V} {x y : V}
    (h : ReachesIn D S x y) : ReachesIn D S y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun a ha ↦ hp a (by simpa [Walk.support_reverse] using ha)⟩

theorem ReachesIn.trans {D : SimpleGraph V} {S : Finset V} {x y z : V}
    (h : ReachesIn D S x y) (h' : ReachesIn D S y z) : ReachesIn D S x z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  refine ⟨p.append q, fun a ha ↦ ?_⟩
  rcases (p.mem_support_append_iff q).mp ha with ha | ha
  · exact hp a ha
  · exact hq a ha

theorem ReachesIn.mono {D : SimpleGraph V} {S T : Finset V} {x y : V}
    (h : ReachesIn D S x y) (hST : S ⊆ T) : ReachesIn D T x y := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun a ha ↦ hST (hp a ha)⟩

theorem reachesIn_of_adj {D : SimpleGraph V} {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : D.Adj x y) : ReachesIn D S x y := by
  refine ⟨hxy.toWalk, ?_⟩
  intro a ha
  simpa using (show a = x ∨ a = y → a ∈ S by
    rintro (rfl | rfl) <;> assumption) ((by simpa using ha) : a = x ∨ a = y)

/-- The connectedness condition on a block includes the empty block. -/
def ConnectedBlock (D : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃a b⦄, a ∈ S → b ∈ S → ReachesIn D S a b

theorem ConnectedBlock.insert_adj {D : SimpleGraph V} {S : Finset V} {x y : V}
    (hS : ConnectedBlock D S) (hx : x ∈ S) (hxy : D.Adj x y) : ConnectedBlock D (insert y S) := by
  have hmono : S ⊆ insert y S := subset_insert _ _
  have hy : y ∈ insert y S := mem_insert_self _ _
  have hlink : ReachesIn D (insert y S) x y := reachesIn_of_adj (hmono hx) hy hxy
  intro a b ha hb
  rcases mem_insert.mp ha with ha | ha <;> rcases mem_insert.mp hb with hb | hb
  · subst a
    subst b
    exact ReachesIn.refl hy
  · subst a
    exact hlink.symm.trans ((hS hx hb).mono hmono)
  · subst b
    exact ((hS ha hx).mono hmono).trans hlink
  · exact (hS ha hb).mono hmono

theorem exists_crossing_of_walk {D : SimpleGraph V} (S : Finset V) {x y : V}
    (p : D.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, D.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => contradiction
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ S
    · obtain ⟨u, hu, v, hv, huv, huq, hvq⟩ := ih hb hy
      exact ⟨u, hu, v, hv, huv, by simp [huq], by simp [hvq]⟩
    · exact ⟨a, hx, b, hb, hab, by simp, by simp⟩

theorem ConnectedBlock.exists_subset_card {D : SimpleGraph V} {S : Finset V}
    (hS : ConnectedBlock D S) {t : ℕ} (ht : t ≤ S.card) :
    ∃ T ⊆ S, T.card = t ∧ ConnectedBlock D T := by
  induction t with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp [ConnectedBlock]⟩
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst t
      obtain ⟨a, ha⟩ := card_pos.mp ht
      refine ⟨{a}, singleton_subset_iff.2 ha, card_singleton a, ?_⟩
      intro u v hu hv
      simp only [mem_singleton] at hu hv
      subst u
      subst v
      exact ReachesIn.refl (mem_singleton_self a)
    · obtain ⟨T, hTS, hTcard, hT⟩ := ih (by omega)
      have hlt : T.card < S.card := by omega
      have hpos : 0 < T.card := by omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      obtain ⟨y, hy, hyT⟩ : ∃ y ∈ S, y ∉ T := by
        by_contra hn
        apply (not_le_of_gt hlt)
        exact card_le_card (fun y hy ↦ by
          by_contra hyT
          exact hn ⟨y, hy, hyT⟩)
      obtain ⟨p, hp⟩ := hS (hTS hx) hy
      obtain ⟨a, ha, b, hb, hab, _, hbp⟩ := exists_crossing_of_walk T p hx hyT
      exact ⟨insert b T, insert_subset_iff.mpr ⟨hp b hbp, hTS⟩,
        by rw [card_insert_of_notMem hb, hTcard], hT.insert_adj ha hab⟩

noncomputable def reachableBlock (D : SimpleGraph V) (R : Finset V) (x : V) : Finset V :=
  R.filter (ReachesIn D R x)

theorem reachableBlock_eq {D : SimpleGraph V} {R : Finset V} {x y : V}
    (h : ReachesIn D R x y) : reachableBlock D R x = reachableBlock D R y := by
  ext a
  simp only [reachableBlock, mem_filter]
  exact and_congr_right (fun _ ↦ ⟨h.symm.trans, h.trans⟩)

theorem connectedBlock_reachableBlock (D : SimpleGraph V) (R : Finset V) (x : V) :
    ConnectedBlock D (reachableBlock D R x) := by
  intro a b ha hb
  rw [reachableBlock, mem_filter] at ha hb
  obtain ⟨p, hp⟩ := ha.2.symm.trans hb.2
  refine ⟨p, fun y hy ↦ mem_filter.mpr ⟨hp y hy, ?_⟩⟩
  exact ha.2.trans ⟨p.takeUntil y hy, fun z hz ↦ hp z (p.support_takeUntil_subset_support hy hz)⟩

/-- Repeatedly remove connected t-sets, then use the connected components of the remainder. -/
theorem exists_connectedBlock_partition (D : SimpleGraph V) (R : Finset V) {t : ℕ} (ht : 0 < t) :
    ∃ block : V → Finset V,
      (∀ x ∈ R, x ∈ block x ∧ block x ⊆ R ∧ (block x).card ≤ t ∧
        ConnectedBlock D (block x)) ∧
      (∀ x ∈ R, ∀ y ∈ block x, block y = block x) ∧
      ∀ x ∈ R, ∀ y ∈ R, (block x).card < t → (block y).card < t →
        D.Adj x y → block x = block y := by
  induction R using Finset.strongInductionOn
  rename_i R ih
  by_cases hlarge : ∃ T ⊆ R, T.card = t ∧ ConnectedBlock D T
  · obtain ⟨T, hTR, hTcard, hT⟩ := hlarge
    obtain ⟨x, hx⟩ := card_pos.mp (hTcard.symm ▸ ht)
    have hproper : R \ T ⊂ R := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
      intro he
      exact (mem_sdiff.mp (he.symm ▸ hTR hx : x ∈ R \ T)).2 hx
    obtain ⟨B, hB, hBeq, hBsep⟩ := ih (R \ T) hproper
    let part (a : V) := if a ∈ T then T else B a
    refine ⟨part, ?_, ?_, ?_⟩
    · intro a ha
      by_cases haT : a ∈ T
      · simpa only [part, if_pos haT] using ⟨haT, hTR, hTcard.le, hT⟩
      · obtain ⟨hmem, hsub, hcard, hconn⟩ := hB a (mem_sdiff.mpr ⟨ha, haT⟩)
        simpa only [part, if_neg haT] using ⟨hmem, hsub.trans sdiff_subset, hcard, hconn⟩
    · intro a ha b hb
      by_cases haT : a ∈ T
      · have hbT : b ∈ T := by simpa [part, haT] using hb
        simp [part, haT, hbT]
      · have ha' := mem_sdiff.mpr ⟨ha, haT⟩
        have hb' : b ∈ B a := by simpa [part, haT] using hb
        have hbT : b ∉ T := (mem_sdiff.mp ((hB a ha').2.1 hb')).2
        simp [part, haT, hbT, hBeq a ha' b hb']
    · intro a ha b hb hsa hsb hab
      have haT : a ∉ T := by intro h; simp [part, h, hTcard] at hsa
      have hbT : b ∉ T := by intro h; simp [part, h, hTcard] at hsb
      simp only [part, if_neg haT, if_neg hbT] at hsa hsb ⊢
      exact hBsep a (mem_sdiff.mpr ⟨ha, haT⟩) b (mem_sdiff.mpr ⟨hb, hbT⟩) hsa hsb hab
  · refine ⟨reachableBlock D R, ?_, ?_, ?_⟩
    · intro a ha
      have hsub : reachableBlock D R a ⊆ R := filter_subset _ _
      have hconn := connectedBlock_reachableBlock D R a
      have hsmall : (reachableBlock D R a).card < t := by
        by_contra hn
        obtain ⟨S, hS, hc, hco⟩ := hconn.exists_subset_card (not_lt.mp hn)
        exact hlarge ⟨S, hS.trans hsub, hc, hco⟩
      exact ⟨mem_filter.2 ⟨ha, ReachesIn.refl ha⟩, hsub, hsmall.le, hconn⟩
    · intro a ha b hb
      exact (reachableBlock_eq (mem_filter.mp hb).2).symm
    · intro a ha b hb _ _ hab
      exact reachableBlock_eq (reachesIn_of_adj ha hb hab)

/-- Two distinct vertices are adjacent if they are joined by a walk of length ≤ k. -/
def pathPower (D : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ p : D.Walk a b, p.length ≤ k
  symm := ⟨fun _ _ ⟨hne, p, hp⟩ ↦ ⟨hne.symm, p.reverse, by simpa using hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem ConnectedBlock.adj_pathPower {D : SimpleGraph V} {S : Finset V} {a b : V}
    (hS : ConnectedBlock D S) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) {k : ℕ}
    (hcard : S.card ≤ k) : (pathPower D k).Adj a b := by
  obtain ⟨p, hp⟩ := hS ha hb
  let q : D.Walk a b := p.toPath
  have hqs : q.support.toFinset ⊆ S := by
    intro x hx
    exact hp x (p.support_toPath_subset_support (List.mem_toFinset.mp hx))
  have hpath : q.IsPath := p.toPath.property
  have hc := card_le_card hqs
  rw [List.toFinset_card_of_nodup hpath.support_nodup, q.length_support] at hc
  exact ⟨hne, q, by omega⟩

variable [Fintype V]

noncomputable def walkBall (D : SimpleGraph V) : ℕ → V → Finset V
  | 0, a => {a}
  | k + 1, a => insert a ((D.neighborFinset a).biUnion (walkBall D k))

theorem walk_mem_ball {D : SimpleGraph V} {a b : V} (p : D.Walk a b) {k : ℕ}
    (hk : p.length ≤ k) : b ∈ walkBall D k a := by
  induction p generalizing k with
  | nil => cases k <;> simp [walkBall]
  | @cons a x b h q ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      refine mem_insert_of_mem (mem_biUnion.mpr ⟨x, (mem_neighborFinset _ _ _).mpr h, ih ?_⟩)
      exact Nat.le_of_succ_le_succ hk

theorem walkBall_card_le (D : SimpleGraph V) (r : ℕ) (hD : ∀ a, D.degree a ≤ r)
    (k : ℕ) (a : V) : (walkBall D k a).card ≤ (r + 1) ^ k := by
  induction k generalizing a with
  | zero => simp [walkBall]
  | succ k ih =>
    let T := (D.neighborFinset a).biUnion (walkBall D k)
    change (insert a T).card ≤ (r + 1) ^ (k + 1)
    have hT : T.card ≤ r * (r + 1) ^ k :=
      (card_biUnion_le_card_mul _ _ _ (fun a _ ↦ ih a)).trans
        (Nat.mul_le_mul_right _ (by simpa using hD a))
    have hp : 1 ≤ (r + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ T.card + 1 := card_insert_le _ _
      _ ≤ r * (r + 1) ^ k + (r + 1) ^ k := Nat.add_le_add hT hp
      _ = _ := by rw [pow_succ']; ring

theorem pathPower_dart_card_le (D : SimpleGraph V) (r : ℕ) (hD : ∀ a, D.degree a ≤ r)
    (k : ℕ) : Fintype.card (pathPower D k).Dart ≤ Fintype.card V * (r + 1) ^ k := by
  rw [dart_card_eq_sum_degrees]
  have h (a : V) : (pathPower D k).degree a ≤ (r + 1) ^ k := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := walkBall D k a) ?_).trans (walkBall_card_le D r hD k a)
    intro x hx
    obtain ⟨_, p, hp⟩ := (mem_neighborFinset _ _ _).mp hx
    exact walk_mem_ball p hp
  calc
    _ ≤ ∑ _a : V, (r + 1) ^ k := sum_le_sum (fun a _ ↦ h a)
    _ = _ := by simp

end Erdos59C4

namespace Erdos59C4

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Label each vertex's neighbors by its blocks in the diagonal graph. -/
theorem exists_labels_for_container (G D : SimpleGraph V) {t : ℕ} (ht : 0 < t) :
    ∃ label : V → V → Finset V,
      (∀ {a b c : V}, G.Adj a b → G.Adj a c → label a b = label a c →
        b ≠ c → (pathPower D t).Adj b c) ∧
      ∀ {a b c : V}, G.Adj a b → G.Adj a c →
        (labelGroup G label a (label a b)).card < t →
        (labelGroup G label a (label a c)).card < t →
        D.Adj b c → label a b = label a c := by
  choose label hlabel using fun a : V ↦ exists_connectedBlock_partition D (G.neighborFinset a) ht
  have hN {a b : V} (h : G.Adj a b) : b ∈ G.neighborFinset a :=
    (mem_neighborFinset _ _ _).mpr h
  have hG {a b : V} (hb : b ∈ G.neighborFinset a) : G.Adj a b :=
    (mem_neighborFinset _ _ _).mp hb
  have hgroup (a b : V) (hab : G.Adj a b) :
      labelGroup G label a (label a b) = label a b := by
    ext x
    rw [mem_labelGroup]
    constructor
    · rintro ⟨hax, he⟩
      rw [← he]
      exact ((hlabel a).1 x (hN hax)).1
    · intro hx
      exact ⟨hG (((hlabel a).1 b (hN hab)).2.1 hx),
        (hlabel a).2.1 b (hN hab) x hx⟩
  refine ⟨label, ?_, ?_⟩
  · intro a b c hab hac he hne
    obtain ⟨hb, _, hc, hconn⟩ := (hlabel a).1 b (hN hab)
    have hcmem : c ∈ label a b := he.symm ▸ ((hlabel a).1 c (hN hac)).1
    exact hconn.adj_pathPower hb hcmem hne hc
  · intro a b c hab hac hb hc hbc
    rw [hgroup a b hab] at hb
    rw [hgroup a c hac] at hc
    exact (hlabel a).2.2 b (hN hab) c (hN hac) hb hc hbc

/-- The finite counting bound for a host and its diagonal graph. -/
theorem prepared_container_count (G D : SimpleGraph V) {t : ℕ} (ht : 0 < t) (r : ℕ)
    (hD : ∀ a, D.degree a ≤ r)
    (matchingBound : ∀ F : SimpleGraph (V × Finset V), ((Matching.inGraph F).ncard : ℝ) ≤
      (2 : ℝ) ^ ((∑ p : V × Finset V, Real.sqrt (F.degree p)) / 2)) :
    ((freeIn G).ncard : ℝ) ≤ ((Fintype.card V : ℝ) + 1) ^ (Fintype.card V * (r + 1) ^ t) *
      (2 : ℝ) ^ ((Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 2 +
        2 * ((r : ℝ) + 1) * (G.edgeFinset.card : ℝ) + NeighborBlocks.orderedLightCycles G D)) +
        2 * (G.edgeFinset.card : ℝ) / Real.sqrt t) / 2) := by
  obtain ⟨label, hclique, hseparate⟩ := exists_labels_for_container G D ht
  let Q := pathPower D t
  have hcount := count_inside_container G D Q label ht r hD (@hclique) (@hseparate)
    (matchingBound (splitGraph G label))
  have hQ : Fintype.card Q.Dart ≤ Fintype.card V * (r + 1) ^ t :=
    pathPower_dart_card_le D r hD t
  refine hcount.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]) hQ

end Erdos59C4

namespace Erdos59C4

open Filter SimpleGraph Real Asymptotics
open scoped Classical

theorem eventually_record_cost (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ (n * B) ≤ (2 : ℝ) ^ (δ * scale n) := by
  let a : ℝ := δ * log 2 / (2 * ((B : ℝ) + 1))
  have hlog : 0 < log 2 := Real.log_pos one_lt_two
  have ha : 0 < a := by dsimp [a]; positivity
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hgrowth := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound ha
  filter_upwards [hshift.eventually hgrowth, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hn₁' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hroot : √((n : ℝ) + 1) ≤ 2 * √(n : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_sqrt (show 0 ≤ (n : ℝ) by positivity)]⟩
  have hnlog : log ((n : ℝ) + 1) ≤ a * √((n : ℝ) + 1) := by
    change ‖log ((n : ℝ) + 1)‖ ≤ a * ‖((n : ℝ) + 1) ^ (1 / 2 : ℝ)‖ at hn
    simp only [← sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    exact (le_abs_self _).trans hn
  have hac : 2 * a * (B : ℝ) ≤ δ * log 2 := by
    have hprod : 0 ≤ δ * log 2 := by positivity
    dsimp [a]
    have hden : 0 < (B : ℝ) + 1 := by positivity
    field_simp
    linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ) + 1),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
  push_cast
  calc
    _ ≤ (a * (2 * √(n : ℝ))) * ((n : ℝ) * (B : ℝ)) :=
      mul_le_mul_of_nonneg_right (hnlog.trans (mul_le_mul_of_nonneg_left hroot ha.le)) (by positivity)
    _ = (2 * a * (B : ℝ)) * scale n := by unfold scale; ring
    _ ≤ (δ * log 2) * scale n := mul_le_mul_of_nonneg_right hac (zz0f n)
    _ = _ := by ring

theorem eventually_prepared_count {c δ : ℝ} (hδ : 0 < δ) {t : ℕ} (ht : 0 < t)
    (htlarge : c / Real.sqrt t ≤ δ / 4) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G D : SimpleGraph (Fin n), (G.edgeFinset.card : ℝ) ≤ c * scale n →
      (∀ a, D.degree a ≤ r) → (NeighborBlocks.orderedLightCycles G D : ℝ) ≤ δ / 2 * (n : ℝ) ^ 2 →
      ((freeIn G).ncard : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 + δ) * scale n) := by
  let η := δ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have heta := tendsto_atTop.1 (Tendsto.const_mul_atTop hη hsqrt) (2 * ((r : ℝ) + 1) * c)
  filter_upwards [eventually_record_cost ((r + 1) ^ t) hη, heta] with n hrecord hbig G D hG hD hcycles
  have hmatch (F : SimpleGraph (Fin n × Finset (Fin n))) :
      ((Matching.inGraph F).ncard : ℝ) ≤
        (2 : ℝ) ^ ((∑ p : Fin n × Finset (Fin n), √(F.degree p : ℝ)) / 2) := by
    simpa only [Matching.potential, Matching.zz07] using Matching.matching_bound F
  have hf := prepared_container_count G D ht r hD hmatch
  simp only [Fintype.card_fin] at hf
  have hs : √(n : ℝ) ^ 2 = n := sq_sqrt (by positivity)
  have hm : 2 * ((r : ℝ) + 1) * (G.edgeFinset.card : ℝ) ≤ η * (n : ℝ) ^ 2 := by
    calc
      _ ≤ (2 * ((r : ℝ) + 1)) * (c * scale n) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = (2 * ((r : ℝ) + 1) * c) * scale n := by ring
      _ ≤ (η * √(n : ℝ)) * scale n := mul_le_mul_of_nonneg_right hbig (zz0f n)
      _ = _ := by unfold scale; linear_combination η * (n : ℝ) * hs
  have hnorm : √((n : ℝ) * ((n : ℝ) ^ 2 +
        2 * ((r : ℝ) + 1) * (G.edgeFinset.card : ℝ) + NeighborBlocks.orderedLightCycles G D)) ≤
      (1 + η) * scale n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by exact mul_nonneg (by linarith) (zz0f n), ?_⟩
    calc
      _ ≤ (n : ℝ) * ((1 + 2 * η) * (n : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change (NeighborBlocks.orderedLightCycles G D : ℝ) ≤ η * (n : ℝ) ^ 2 at hcycles
        nlinarith only [hm, hcycles]
      _ = (1 + 2 * η) * (n : ℝ) ^ 3 := by ring
      _ ≤ (1 + η) ^ 2 * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg η]) (by positivity)
      _ = _ := by
        unfold scale
        rw [mul_pow, mul_pow, hs]
        ring
  have hper : 2 * (G.edgeFinset.card : ℝ) / √(t : ℝ) ≤ (δ / 2) * scale n := by
    calc
      _ ≤ 2 * (c * scale n) / √(t : ℝ) := by gcongr
      _ = 2 * (c / √(t : ℝ)) * scale n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [htlarge]) (zz0f n)
  refine hf.trans ?_
  calc
    _ ≤ (2 : ℝ) ^ (η * scale n) * (2 : ℝ) ^ ((1 / 2 + δ / 2) * scale n) := by
      apply mul_le_mul hrecord _ (by positivity) (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc
        _ ≤ ((1 + η) * scale n + (δ / 2) * scale n) / 2 :=
          div_le_div_of_nonneg_right (add_le_add hnorm hper) (by norm_num)
        _ = _ := by dsimp [η]; ring
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [η]
      ring

end Erdos59C4

end

section

open Finset

namespace Erdos59C4.Containers

abbrev Family (V : Type*) := Finset (Finset V)

variable {V : Type*} [DecidableEq V]

def valid (U : Finset V) (r : ℕ) (H : Family V) : Prop :=
  (∀ E ∈ H, E ⊆ U ∧ E.Nonempty ∧ E.card ≤ r) ∧
  ∀ E ∈ H, ∀ F ∈ H, E ⊆ F → E = F

def independent (H : Family V) (I : Finset V) : Prop := ∀ E ∈ H, ¬E ⊆ I

def covers (H K : Family V) : Prop := ∀ E ∈ K, ∃ F ∈ H, F ⊆ E

theorem covers_trans {H K L : Family V} (h : covers H K) (h' : covers K L) : covers H L := by
  intro E hE
  obtain ⟨F, hF, hFE⟩ := h' E hE
  obtain ⟨D, hD, hDF⟩ := h F hF
  exact ⟨D, hD, hDF.trans hFE⟩

def ofRank (H : Family V) (s : ℕ) : Family V := H.filter (fun E ↦ E.card = s)

def belowRank (H : Family V) (r : ℕ) : Family V := H.filter (fun E ↦ E.card < r)

def atLeastTwo (H : Family V) : Family V := H.filter (fun E ↦ 2 ≤ E.card)

def above (H : Family V) (L : Finset V) : Family V := H.filter (fun E ↦ L ⊆ E)

def rankedAbove (H : Family V) (s : ℕ) (L : Finset V) : Family V := above (ofRank H s) L

def restriction (H : Family V) (U : Finset V) : Family V := H.filter (fun E ↦ E ⊆ U)

def weight (p : ℝ) (H : Family V) : ℝ := ∑ E ∈ H, p ^ E.card

def link (H : Family V) (s : ℕ) (L : Finset V) : Family V :=
  (rankedAbove H s L).image (fun E ↦ E \ L)

def linkWeight (p : ℝ) (H : Family V) (s : ℕ) (L : Finset V) : ℝ :=
  ((rankedAbove H s L).card : ℝ) * p ^ (s - L.card)

noncomputable def threshold (r : ℕ) : ℝ := 1 / (4 * (r : ℝ))

def availableVertices (U : Finset V) (H : Family V) : Finset V :=
  U.filter (fun v ↦ {v} ∉ H)

def coverClosure (U : Finset V) (H : Family V) : Family V :=
  U.powerset.filter (fun E ↦ ∃ F ∈ H, F ⊆ E)

def survives (F : Family V) (E : Finset V) : Prop := ∀ S ∈ F, ¬S ⊆ E

noncomputable def replace (H F : Family V) : Family V := by
  classical
  exact H.filter (survives F) ∪ F

theorem mem_ofRank {H : Family V} {s : ℕ} {E : Finset V} :
    E ∈ ofRank H s ↔ E ∈ H ∧ E.card = s := by simp [ofRank]

theorem mem_belowRank {H : Family V} {s : ℕ} {E : Finset V} :
    E ∈ belowRank H s ↔ E ∈ H ∧ E.card < s := by simp [belowRank]

theorem mem_above {H : Family V} {E L : Finset V} :
    E ∈ above H L ↔ E ∈ H ∧ L ⊆ E := by simp [above]

theorem mem_rankedAbove {H : Family V} {s : ℕ} {E L : Finset V} :
    E ∈ rankedAbove H s L ↔ E ∈ H ∧ E.card = s ∧ L ⊆ E := by
  simp [rankedAbove, mem_above, mem_ofRank, and_assoc]

theorem mem_atLeastTwo {H : Family V} {E : Finset V} :
    E ∈ atLeastTwo H ↔ E ∈ H ∧ 2 ≤ E.card := by simp [atLeastTwo]

theorem mem_link {H : Family V} {s : ℕ} {L F : Finset V} :
    F ∈ link H s L ↔ ∃ E ∈ H, E.card = s ∧ L ⊆ E ∧ E \ L = F := by
  simp [link, mem_rankedAbove, and_assoc]

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (H : Family V) : 0 ≤ weight p H :=
  Finset.sum_nonneg (fun _ _ ↦ pow_nonneg hp _)

theorem weight_mono {p : ℝ} (hp : 0 ≤ p) {H K : Family V} (h : H ⊆ K) :
    weight p H ≤ weight p K :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ pow_nonneg hp _)

theorem weight_union_le {p : ℝ} (hp : 0 ≤ p) (H K : Family V) :
    weight p (H ∪ K) ≤ weight p H + weight p K := by
  rw [weight, weight, weight, ← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ pow_nonneg hp _))

theorem weight_uniform {p : ℝ} {H : Family V} {s : ℕ} (h : ∀ E ∈ H, E.card = s) :
    weight p H = (H.card : ℝ) * p ^ s := by
  unfold weight
  rw [Finset.sum_congr rfl (fun E hE ↦ by rw [h E hE])]
  simp

theorem diff_injOn (L : Finset V) {H : Family V} (h : ∀ E ∈ H, L ⊆ E) :
    Set.InjOn (fun E : Finset V ↦ E \ L) (H : Set (Finset V)) := by
  intro E hE F hF he
  change E \ L = F \ L at he
  rw [← Finset.sdiff_union_of_subset (h E hE), ← Finset.sdiff_union_of_subset (h F hF), he]

theorem link_uniform {H : Family V} {s : ℕ} {L E : Finset V} (h : E ∈ link H s L) :
    E.card = s - L.card := by
  obtain ⟨F, _, hF, hL, rfl⟩ := mem_link.mp h
  rw [Finset.card_sdiff_of_subset hL, hF]

theorem link_disjoint_base {H : Family V} {s : ℕ} {L E : Finset V} (h : E ∈ link H s L) :
    Disjoint E L := by
  obtain ⟨F, _, _, _, rfl⟩ := mem_link.mp h
  exact Finset.sdiff_disjoint

theorem card_link {H : Family V} {s : ℕ} {L : Finset V} :
    (link H s L).card = (rankedAbove H s L).card := by
  exact Finset.card_image_of_injOn (diff_injOn L (fun _ h ↦ (mem_rankedAbove.mp h).2.2))

theorem weight_link {p : ℝ} {H : Family V} {s : ℕ} {L : Finset V} :
    weight p (link H s L) = linkWeight p H s L := by
  rw [weight_uniform (fun _ h ↦ link_uniform h), card_link]
  rfl

theorem linkWeight_mono {p : ℝ} (hp : 0 ≤ p) {H K : Family V} (h : H ⊆ K)
    (s : ℕ) (L : Finset V) : linkWeight p H s L ≤ linkWeight p K s L := by
  unfold linkWeight
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)
  exact_mod_cast Finset.card_le_card (fun E hE ↦
    mem_rankedAbove.mpr ⟨h (mem_rankedAbove.mp hE).1, (mem_rankedAbove.mp hE).2⟩)

theorem rankedAbove_union (H K : Family V) (s : ℕ) (L : Finset V) :
    rankedAbove (H ∪ K) s L = rankedAbove H s L ∪ rankedAbove K s L := by
  ext E
  simp only [mem_rankedAbove, Finset.mem_union]
  tauto

theorem linkWeight_union_le {p : ℝ} (hp : 0 ≤ p) (H K : Family V) (s : ℕ) (L : Finset V) :
    linkWeight p (H ∪ K) s L ≤ linkWeight p H s L + linkWeight p K s L := by
  unfold linkWeight
  rw [rankedAbove_union, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)
  exact_mod_cast Finset.card_union_le (s := rankedAbove H s L) (t := rankedAbove K s L)

theorem zz0q {p : ℝ} {H : Family V} {s : ℕ} {L : Finset V}
    (h : ¬ (rankedAbove H s L).Nonempty) : linkWeight p H s L = 0 := by
  rw [linkWeight, Finset.not_nonempty_iff_eq_empty.mp h]
  simp

theorem zz0i {p : ℝ} {H : Family V} {s u : ℕ} {L : Finset V}
    (hu : ∀ E ∈ H, E.card = u) (hne : u ≠ s) : linkWeight p H s L = 0 := by
  apply zz0q
  rintro ⟨E, hE⟩
  obtain ⟨hEH, hEs, _⟩ := mem_rankedAbove.mp hE
  exact hne ((hu E hEH).symm.trans hEs)

theorem nested_linkWeight {p : ℝ} {H : Family V} {s : ℕ} {L X : Finset V}
    (hdis : Disjoint L X) :
    linkWeight p (link H s L) (s - L.card) X = linkWeight p H s (L ∪ X) := by
  classical
  have h :
      rankedAbove (link H s L) (s - L.card) X =
        (rankedAbove H s (L ∪ X)).image (fun E ↦ E \ L) := by
    ext E
    constructor
    · intro hE
      obtain ⟨hE, _, hx⟩ := mem_rankedAbove.mp hE
      obtain ⟨F, hFH, hFs, hLF, rfl⟩ := mem_link.mp hE
      exact Finset.mem_image.mpr ⟨F,
        mem_rankedAbove.mpr ⟨hFH, hFs, Finset.union_subset hLF (hx.trans Finset.sdiff_subset)⟩, rfl⟩
    · intro hE
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨hFH, hFs, hLF⟩ := mem_rankedAbove.mp hF
      have hL : L ⊆ F := Finset.subset_union_left.trans hLF
      refine mem_rankedAbove.mpr ⟨mem_link.mpr ⟨F, hFH, hFs, hL, rfl⟩, ?_, ?_⟩
      · rw [Finset.card_sdiff_of_subset hL, hFs]
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨hLF (Finset.mem_union_right _ hx),
          fun hLx ↦ Finset.disjoint_left.mp hdis hLx hx⟩
  rw [linkWeight, linkWeight, h, Finset.card_image_of_injOn]
  · rw [Finset.card_union_of_disjoint hdis, Nat.sub_sub]
  · exact diff_injOn L (fun _ h ↦ Finset.subset_union_left.trans (mem_rankedAbove.mp h).2.2)

theorem nested_linkWeight_eq_zero_of_not_disjoint {p : ℝ} {H : Family V} {s u : ℕ}
    {L X : Finset V} (h : ¬Disjoint L X) :
    linkWeight p (link H s L) u X = 0 := by
  apply zz0q
  rintro ⟨E, hE⟩
  obtain ⟨hE, _, hXE⟩ := mem_rankedAbove.mp hE
  exact h (((link_disjoint_base hE).mono_left hXE).symm)

theorem mem_replace {H F : Family V} {E : Finset V} :
    E ∈ replace H F ↔ (E ∈ H ∧ survives F E) ∨ E ∈ F := by
  classical
  simp [replace]

theorem replace_subset_union (H F : Family V) : replace H F ⊆ H ∪ F := by
  intro E hE
  exact Finset.mem_union.mpr ((mem_replace.mp hE).imp And.left id)

theorem replace_covers (H F : Family V) : covers (replace H F) H := by
  classical
  intro E hE
  by_cases h : ∃ B ∈ F, B ⊆ E
  · obtain ⟨B, hB, hBE⟩ := h
    exact ⟨B, mem_replace.mpr (Or.inr hB), hBE⟩
  · exact ⟨E, mem_replace.mpr (Or.inl ⟨hE, fun B hB hBE ↦ h ⟨B, hB, hBE⟩⟩), le_rfl⟩

theorem replace_independent {H F : Family V} {I : Finset V}
    (hH : independent H I) (hF : independent F I) : independent (replace H F) I := by
  intro E hE
  rcases mem_replace.mp hE with ⟨hE, _⟩ | hE
  · exact hH E hE
  · exact hF E hE

theorem replace_valid {H F : Family V} {U : Finset V} {r s : ℕ}
    (hH : valid U r H) (hs : 0 < s) (hsr : s ≤ r)
    (hF : ∀ E ∈ F, E.card = s ∧ ∃ B ∈ H, E ⊂ B) :
    valid U r (replace H F) := by
  have hBound : ∀ E ∈ F, E ⊆ U ∧ E.Nonempty ∧ E.card ≤ r := by
    intro E hE
    obtain ⟨hEc, B, hBH, hEB⟩ := hF E hE
    exact ⟨hEB.le.trans (hH.1 B hBH).1, Finset.card_pos.mp (hEc ▸ hs), hEc ▸ hsr⟩
  constructor
  · intro E hE
    rcases mem_replace.mp hE with ⟨hE, _⟩ | hE
    · exact hH.1 E hE
    · exact hBound E hE
  · intro E hE B hB hEB
    rcases mem_replace.mp hE with ⟨hEH, hsurvE⟩ | hEF <;>
      rcases mem_replace.mp hB with ⟨hBH, hsurvB⟩ | hBF
    · exact hH.2 E hEH B hBH hEB
    · obtain ⟨_, C, hC, hBC⟩ := hF B hBF
      have he := hH.2 E hEH C hC (hEB.trans hBC.le)
      exact (hBC.not_ge (he ▸ hEB)).elim
    · exact (hsurvB E hEF hEB).elim
    · apply Finset.eq_of_subset_of_card_le hEB
      rw [(hF B hBF).1, (hF E hEF).1]

theorem new_edges_not_covered {H F : Family V} {U : Finset V} {r : ℕ}
    (hH : valid U r H) (hF : ∀ E ∈ F, ∃ B ∈ H, E ⊂ B)
    {E : Finset V} (hE : E ∈ F) : ∀ B ∈ H, ¬B ⊆ E := by
  intro B hB hBE
  obtain ⟨A, hA, hEA⟩ := hF E hE
  have he := hH.2 B hB A hA (hBE.trans hEA.le)
  exact hEA.not_ge (he ▸ hBE)

theorem coverClosure_lt_replace {H F : Family V} {U : Finset V} {r : ℕ}
    (hH : valid U r H) (hF : ∀ E ∈ F, ∃ B ∈ H, E ⊂ B) (hn : F.Nonempty) :
    (coverClosure U H).card < (coverClosure U (replace H F)).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro E hE
    obtain ⟨hEU, B, hBH, hBE⟩ := Finset.mem_filter.mp hE
    obtain ⟨A, hA, hAB⟩ := replace_covers H F B hBH
    exact Finset.mem_filter.mpr ⟨hEU, A, hA, hAB.trans hBE⟩
  · intro he
    obtain ⟨E, hE⟩ := hn
    obtain ⟨B, hB, hEB⟩ := hF E hE
    have hEU := hEB.le.trans (hH.1 B hB).1
    have hC : E ∈ coverClosure U (replace H F) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEU, E, mem_replace.mpr (Or.inr hE), le_rfl⟩
    obtain ⟨_, A, hA, hAE⟩ := Finset.mem_filter.mp (he.symm ▸ hC)
    exact new_edges_not_covered hH hF hE A hA hAE

theorem weight_biUnion_le {ι : Type*} {p : ℝ} (hp : 0 ≤ p) (A : Finset ι)
    (B : ι → Family V) : weight p (A.biUnion B) ≤ ∑ i ∈ A, weight p (B i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [weight]
  | insert i A hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact (weight_union_le hp _ _).trans (add_le_add_right ih _)

theorem weight_rankedAbove {p : ℝ} {H : Family V} {s : ℕ} {L : Finset V}
    (h : L.card ≤ s) :
    weight p (rankedAbove H s L) = p ^ L.card * linkWeight p H s L := by
  rw [weight_uniform (fun _ hE ↦ (mem_rankedAbove.mp hE).2.1), linkWeight, mul_left_comm,
    ← pow_add, Nat.add_sub_of_le h]

theorem available_of_nonsingleton {U : Finset V} {r : ℕ} {H : Family V} {E : Finset V}
    (hH : valid U r H) (hE : E ∈ atLeastTwo H) : E ⊆ availableVertices U H := by
  intro v hv
  obtain ⟨hEH, hcard⟩ := mem_atLeastTwo.mp hE
  refine Finset.mem_filter.mpr ⟨(hH.1 E hEH).1 hv, ?_⟩
  intro hs
  have he := hH.2 {v} hs E hEH (Finset.singleton_subset_iff.mpr hv)
  rw [← he, Finset.card_singleton] at hcard
  omega

def terminal (p : ℝ) (U : Finset V) (H : Family V) : Prop :=
  weight p (atLeastTwo H) ≤ p * ((availableVertices U H).card : ℝ)

def linkBound (p : ℝ) (r : ℕ) (H : Family V) : Prop :=
  ∀ s < r, ∀ L : Finset V, L.Nonempty → L.card < s →
    linkWeight p H s L ≤ 2 * threshold r

def isCandidate (p : ℝ) (r : ℕ) (H : Family V) (s : ℕ) (L : Finset V) : Prop :=
  L.Nonempty ∧ L.card < s ∧ threshold r ≤ linkWeight p H s L

structure Choice (p : ℝ) (r : ℕ) (H : Family V) where
  rank : ℕ
  base : Finset V
  rank_le : rank ≤ r
  candidate : isCandidate p r H rank base
  smaller : ∀ u < rank, ∀ X : Finset V, ¬isCandidate p r H u X
  larger : ∀ X : Finset V, base.card < X.card → ¬isCandidate p r H rank X

theorem zz0r {r : ℕ} (hr : 0 < r) : 0 < threshold r :=
  one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hr))

theorem real_mul_threshold {r : ℕ} (hr : 0 < r) : (r : ℝ) * threshold r = 1 / 4 := by
  have hn : (r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hr)
  unfold threshold
  field_simp

theorem candidate_has_edge {p : ℝ} {r s : ℕ} {H : Family V} {L : Finset V}
    (hr : 0 < r) (h : isCandidate p r H s L) : (rankedAbove H s L).Nonempty := by
  by_contra hn
  exact (not_le_of_gt (zz0r hr)) (zz0q hn ▸ h.2.2)

theorem exists_candidate {p : ℝ} {U : Finset V} {r : ℕ} {H : Family V}
    (hp : 0 ≤ p) (hr : 0 < r) (hH : valid U r H) (h : ¬terminal p U H) :
    ∃ s ≤ r, ∃ L : Finset V, isCandidate p r H s L := by
  classical
  by_contra! hn
  have hcover : atLeastTwo H ⊆ (availableVertices U H).biUnion (fun v ↦
      (Finset.Icc 2 r).biUnion (fun s ↦ rankedAbove H s {v})) := by
    intro E hE
    obtain ⟨hEH, hc⟩ := mem_atLeastTwo.mp hE
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    exact Finset.mem_biUnion.mpr ⟨v, available_of_nonsingleton hH hE hv,
      Finset.mem_biUnion.mpr ⟨E.card, Finset.mem_Icc.mpr ⟨hc, (hH.1 E hEH).2.2⟩,
        mem_rankedAbove.mpr ⟨hEH, rfl, Finset.singleton_subset_iff.mpr hv⟩⟩⟩
  have hc : ((Finset.Icc 2 r).card : ℝ) ≤ r := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : r + 1 - 2 ≤ r)
  have hper (v : V) : ∑ s ∈ Finset.Icc 2 r, weight p (rankedAbove H s {v}) ≤ p := by
    calc
      _ ≤ ∑ _s ∈ Finset.Icc 2 r, p * threshold r := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨hs₂, hsr⟩ := Finset.mem_Icc.mp hs
        rw [weight_rankedAbove (by simpa using (by omega : 1 ≤ s)), Finset.card_singleton, pow_one]
        refine mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ?_)) hp
        intro hbad
        exact hn s hsr {v} ⟨Finset.singleton_nonempty _, by simpa using (by omega : 1 < s), hbad⟩
      _ = ((Finset.Icc 2 r).card : ℝ) * (p * threshold r) := by simp
      _ ≤ (r : ℝ) * (p * threshold r) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hp (zz0r hr).le)
      _ ≤ p := by
        rw [mul_left_comm, real_mul_threshold hr]
        linarith
  apply h
  calc
    _ ≤ weight p _ := weight_mono hp hcover
    _ ≤ ∑ v ∈ availableVertices U H, weight p ((Finset.Icc 2 r).biUnion
      (fun s ↦ rankedAbove H s {v})) := weight_biUnion_le hp _ _
    _ ≤ ∑ _v ∈ availableVertices U H, p := Finset.sum_le_sum (fun v _ ↦
      (weight_biUnion_le hp _ _).trans (hper v))
    _ = _ := by simp [mul_comm]

noncomputable def choose {p : ℝ} {U : Finset V} {r : ℕ} {H : Family V}
    (hp : 0 ≤ p) (hr : 0 < r) (hH : valid U r H) (h : ¬terminal p U H) :
    Choice p r H := by
  classical
  let Q : ℕ → Prop := fun s ↦ ∃ L : Finset V, isCandidate p r H s L
  have hex := exists_candidate hp hr hH h
  let s := Classical.choose hex
  have hsr := (Classical.choose_spec hex).1
  have hs := (Classical.choose_spec hex).2
  have hQ : ∃ s, Q s := ⟨s, hs⟩
  let rank := Nat.find hQ
  have candidate_in_ground (X : Finset V) (hX : isCandidate p r H rank X) : X ⊆ U := by
    obtain ⟨E, hE⟩ := candidate_has_edge hr hX
    have he := mem_rankedAbove.mp hE
    exact he.2.2.trans (hH.1 E he.1).1
  let A := U.powerset.filter (isCandidate p r H rank)
  have hA : A.Nonempty := by
    obtain ⟨X, hX⟩ := Nat.find_spec hQ
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (candidate_in_ground X hX), hX⟩⟩
  let L := Classical.choose (Finset.exists_max_image A Finset.card hA)
  have hL := Classical.choose_spec (Finset.exists_max_image A Finset.card hA)
  refine ⟨rank, L, (Nat.find_min' hQ (m := s) hs).trans hsr, (Finset.mem_filter.mp hL.1).2, ?_, ?_⟩
  · intro u hu X hX
    exact Nat.find_min hQ hu ⟨X, hX⟩
  · intro X hX hCand
    exact (not_le_of_gt hX) (hL.2 X (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (candidate_in_ground X hCand), hCand⟩))

noncomputable def Choice.added {p : ℝ} {r : ℕ} {H : Family V}
    (ch : Choice p r H) (I : Finset V) : Family V :=
  if ch.base ⊆ I then link H ch.rank ch.base else {ch.base}

theorem Choice.added_spec {p : ℝ} {r : ℕ} {H : Family V} (hr : 0 < r)
    (ch : Choice p r H) (I : Finset V) (hI : independent H I) :
    ∃ u, 0 < u ∧ u < ch.rank ∧ (ch.added I).Nonempty ∧ independent (ch.added I) I ∧
      ∀ E ∈ ch.added I, E.card = u ∧ ∃ B ∈ H, E ⊂ B := by
  classical
  obtain ⟨hn, hsmall, _⟩ := ch.candidate
  have hbase := Finset.card_pos.mpr hn
  have hex := candidate_has_edge hr ch.candidate
  unfold Choice.added
  split
  · rename_i hL
    refine ⟨ch.rank - ch.base.card, by omega, by omega, hex.image _, ?_, ?_⟩
    · intro E hE hEI
      obtain ⟨B, hB, _, hLB, he⟩ := mem_link.mp hE
      apply hI B hB
      rw [← Finset.sdiff_union_of_subset hLB, he]
      exact Finset.union_subset hEI hL
    · intro E hE
      refine ⟨link_uniform hE, ?_⟩
      obtain ⟨B, hB, hBc, _, rfl⟩ := mem_link.mp hE
      refine ⟨B, hB, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩⟩
      intro he
      have hc := link_uniform hE
      rw [he, hBc] at hc
      omega
  · rename_i hL
    refine ⟨ch.base.card, hbase, hsmall, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro E hE
      simpa only [Finset.mem_singleton.mp hE] using hL
    · intro E hE
      obtain rfl := Finset.mem_singleton.mp hE
      obtain ⟨B, hB⟩ := hex
      obtain ⟨hBH, hBc, hLB⟩ := mem_rankedAbove.mp hB
      refine ⟨rfl, B, hBH, Finset.ssubset_iff_subset_ne.mpr ⟨hLB, ?_⟩⟩
      intro he
      rw [he, hBc] at hsmall
      exact Nat.lt_irrefl _ hsmall

theorem Choice.added_choice_bound {p : ℝ} {r : ℕ} {H : Family V}
    (hp : 0 ≤ p) (hp' : p ≤ threshold r) (hr : 0 < r) (ch : Choice p r H) (I : Finset V)
    {s : ℕ} {X : Finset V} (hX : X.Nonempty) (hc : X.card < s) :
    linkWeight p (ch.added I) s X ≤ threshold r := by
  classical
  unfold Choice.added
  split
  · by_cases hs : s = ch.rank - ch.base.card
    · subst s
      by_cases hd : Disjoint ch.base X
      · rw [nested_linkWeight hd]
        apply le_of_lt
        apply lt_of_not_ge
        intro hbad
        have hx := Finset.card_pos.mpr hX
        have hlarge : ch.base.card < (ch.base ∪ X).card := by
          rw [Finset.card_union_of_disjoint hd]
          omega
        have hsmall : (ch.base ∪ X).card < ch.rank := by
          rw [Finset.card_union_of_disjoint hd]
          omega
        exact ch.larger _ hlarge ⟨ch.candidate.1.mono Finset.subset_union_left, hsmall, hbad⟩
      · rw [nested_linkWeight_eq_zero_of_not_disjoint hd]
        exact (zz0r hr).le
    · rw [zz0i (fun _ h ↦ link_uniform h) (Ne.symm hs)]
      exact (zz0r hr).le
  · have hLe : ((rankedAbove {ch.base} s X).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (rankedAbove {ch.base} s X).card ≤ 1 from
        (Finset.card_le_card (fun E hE ↦ (mem_rankedAbove.mp hE).1)).trans_eq (Finset.card_singleton _))
    have h1 : p ≤ 1 := by
      have hrc : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hpr := zz0r hr
      nlinarith [real_mul_threshold hr, mul_nonneg (sub_nonneg.mpr hrc) hpr.le]
    unfold linkWeight
    have hsub : 1 ≤ s - X.card := by omega
    calc
      _ ≤ 1 * p ^ (s - X.card) := mul_le_mul_of_nonneg_right hLe (pow_nonneg hp _)
      _ ≤ p := by simpa using pow_le_pow_of_le_one hp h1 hsub
      _ ≤ _ := hp'

theorem Choice.replace_linkBound {p : ℝ} {r : ℕ} {H : Family V}
    (hp : 0 ≤ p) (hp' : p ≤ threshold r) (hr : 0 < r) (ch : Choice p r H) (I : Finset V)
    (hI : independent H I) (h : linkBound p r H) :
    linkBound p r (replace H (ch.added I)) := by
  obtain ⟨u, _, hu, _, _, hUniform⟩ := ch.added_spec hr I hI
  intro s hs X hX hXs
  refine (linkWeight_mono hp (replace_subset_union _ _) _ _).trans
    ((linkWeight_union_le hp _ _ _ _).trans ?_)
  by_cases hsu : s = u
  · have hOld : linkWeight p H s X ≤ threshold r := by
      refine le_of_lt (lt_of_not_ge fun hbad ↦ ?_)
      exact ch.smaller s (hsu ▸ hu) X ⟨hX, hXs, hbad⟩
    linarith [ch.added_choice_bound hp hp' hr I hX hXs]
  · rw [zz0i (fun E hE ↦ (hUniform E hE).1) (Ne.symm hsu), add_zero]
    exact h s hs X hX hXs

theorem above_belowRank_bound {p : ℝ} {r : ℕ} {H : Family V} {E : Finset V}
    (hp : 0 ≤ p) (hr : 0 < r) (hH : linkBound p r H) (hE : E.Nonempty)
    (hProper : ∀ B ∈ H, E ⊆ B → E.card < B.card) :
    weight p (above (belowRank H r) E) ≤ p ^ E.card / 2 := by
  classical
  let R := (Finset.range r).filter (fun s ↦ E.card < s)
  have hCover : above (belowRank H r) E ⊆ R.biUnion (fun s ↦ rankedAbove H s E) := by
    intro B hB
    obtain ⟨hB, hEB⟩ := mem_above.mp hB
    obtain ⟨hBH, hBr⟩ := mem_belowRank.mp hB
    exact Finset.mem_biUnion.mpr ⟨B.card, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hBr, hProper B hBH hEB⟩, mem_rankedAbove.mpr ⟨hBH, rfl, hEB⟩⟩
  have hcard : (R.card : ℝ) ≤ r := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range r)
  have hper (s : ℕ) (hs : s ∈ R) :
      weight p (rankedAbove H s E) ≤ p ^ E.card * (2 * threshold r) := by
    obtain ⟨hsr, hXs⟩ := Finset.mem_filter.mp hs
    rw [weight_rankedAbove (le_of_lt hXs)]
    exact mul_le_mul_of_nonneg_left (hH s (Finset.mem_range.mp hsr) E hE hXs) (pow_nonneg hp _)
  calc
    _ ≤ weight p (R.biUnion (fun s ↦ rankedAbove H s E)) := weight_mono hp hCover
    _ ≤ ∑ s ∈ R, weight p (rankedAbove H s E) := weight_biUnion_le hp _ _
    _ ≤ ∑ _s ∈ R, p ^ E.card * (2 * threshold r) := Finset.sum_le_sum hper
    _ = (R.card : ℝ) * (p ^ E.card * (2 * threshold r)) := by simp
    _ ≤ (r : ℝ) * (p ^ E.card * (2 * threshold r)) :=
      mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (pow_nonneg hp _) (mul_nonneg (by norm_num) (zz0r hr).le))
    _ = _ := by linear_combination p ^ E.card * 2 * real_mul_threshold hr

theorem replace_weight_gain {p : ℝ} {U : Finset V} {r u : ℕ} {H F : Family V}
    (hp : 0 ≤ p) (hH : valid U r H) (hBound : linkBound p r H)
    (hu : 0 < u) (hur : u < r)
    (hF : ∀ E ∈ F, E.card = u ∧ ∃ B ∈ H, E ⊂ B) :
    weight p (belowRank H r) + weight p F / 2 ≤ weight p (belowRank (replace H F) r) := by
  classical
  let remain := (belowRank H r).filter (survives F)
  let removed := (belowRank H r).filter (fun E ↦ ¬survives F E)
  have hNew (E : Finset V) (hE : E ∈ F) := new_edges_not_covered hH (fun B hB ↦ (hF B hB).2) hE
  have hOld : weight p remain + weight p removed = weight p (belowRank H r) := by
    exact Finset.sum_filter_add_sum_filter_not (belowRank H r) (survives F) _
  have heq : belowRank (replace H F) r = remain ∪ F := by
    ext E
    simp only [mem_belowRank, mem_replace, Finset.mem_union, remain, Finset.mem_filter]
    by_cases hEF : E ∈ F
    · have he : E.card < r := ((hF E hEF).1).trans_lt hur
      simp [hEF, he]
    · simp only [hEF, or_false]
      tauto
  have hdis : Disjoint remain F := Finset.disjoint_left.mpr (fun E hE hEF ↦
    (Finset.mem_filter.mp hE).2 E hEF le_rfl)
  have hCover : removed ⊆ F.biUnion (fun E ↦ above (belowRank H r) E) := by
    intro B hB
    obtain ⟨hB, hn⟩ := Finset.mem_filter.mp hB
    simp only [survives, not_forall, not_not] at hn
    obtain ⟨E, hE, hEB⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨E, hE, mem_above.mpr ⟨hB, hEB⟩⟩
  have hRemoved : weight p removed ≤ weight p F / 2 := by
    calc
      _ ≤ weight p (F.biUnion (fun E ↦ above (belowRank H r) E)) := weight_mono hp hCover
      _ ≤ ∑ E ∈ F, weight p (above (belowRank H r) E) := weight_biUnion_le hp _ _
      _ ≤ ∑ E ∈ F, p ^ E.card / 2 := by
        apply Finset.sum_le_sum
        intro E hE
        refine above_belowRank_bound hp (by omega) hBound (Finset.card_pos.mp ((hF E hE).1 ▸ hu))
          (fun B hB hEB ↦ ?_)
        refine lt_of_not_ge (fun hle ↦ hNew E hE B hB ?_)
        exact (Finset.eq_of_subset_of_card_le hEB hle).ge
      _ = _ := by rw [weight, Finset.sum_div]
  have hUnion : weight p (remain ∪ F) = weight p remain + weight p F := Finset.sum_union hdis
  rw [heq, hUnion]
  linarith

noncomputable def run {p : ℝ} {r : ℕ} (hp : 0 ≤ p) (hr : 0 < r)
    (U : Finset V) : ℕ → Family V → Finset V → Family V
  | 0, H, _ => H
  | fuel + 1, H, I => by
    classical
    exact if hT : terminal p U H then H
      else if hH : valid U r H then
        run hp hr U fuel (replace H ((choose hp hr hH hT).added I)) I
      else H

theorem run_terminal {p : ℝ} {r : ℕ} (hp : 0 ≤ p) (hr : 0 < r)
    {U : Finset V} {H : Family V} (I : Finset V) (fuel : ℕ) (hT : terminal p U H) :
    run hp hr U fuel H I = H := by
  cases fuel <;> simp [run, hT]

theorem run_step {p : ℝ} {r : ℕ} (hp : 0 ≤ p) (hr : 0 < r)
    {U : Finset V} {H : Family V} (I : Finset V) (fuel : ℕ) (hH : valid U r H)
    (hT : ¬terminal p U H) :
    run hp hr U (fuel + 1) H I = run hp hr U fuel (replace H ((choose hp hr hH hT).added I)) I := by
  simp [run, hH, hT]

structure RunSpec {p : ℝ} {r : ℕ} (hp : 0 ≤ p) (hr : 0 < r) (U : Finset V)
    (fuel : ℕ) (H : Family V) (I S : Finset V) : Prop where
  recorded : S ⊆ I
  valid_final : valid U r (run hp hr U fuel H I)
  terminal_final : terminal p U (run hp hr U fuel H I)
  independent_final : independent (run hp hr U fuel H I) I
  covers_initial : covers (run hp hr U fuel H I) H
  budget : weight p (belowRank H r) + (threshold r / (2 * (r : ℝ))) * (S.card : ℝ) ≤
    weight p (belowRank (run hp hr U fuel H I) r)
  replay : ∀ J, S ⊆ J → J ⊆ I → run hp hr U fuel H J = run hp hr U fuel H I

theorem exists_runSpec {p : ℝ} {r : ℕ} (hp : 0 ≤ p) (hp' : p ≤ threshold r) (hr : 0 < r)
    (U : Finset V) (fuel : ℕ) (H : Family V) (I : Finset V)
    (hFuel : U.powerset.card ≤ (coverClosure U H).card + fuel)
    (hH : valid U r H) (hBound : linkBound p r H) (hI : independent H I) :
    ∃ S : Finset V, RunSpec hp hr U fuel H I S := by
  induction fuel generalizing H with
  | zero =>
      have hT : terminal p U H := by
        by_contra hNT
        let ch := choose hp hr hH hNT
        obtain ⟨u, _, _, hn, _, hf⟩ := ch.added_spec hr I hI
        have hlt := coverClosure_lt_replace hH (fun E hE ↦ (hf E hE).2) hn
        have hUpper : (coverClosure U (replace H (ch.added I))).card ≤ U.powerset.card :=
          Finset.card_filter_le _ _
        omega
      exact ⟨∅, ⟨Finset.empty_subset I, hH, hT, hI, (fun E hE ↦ ⟨E, hE, le_rfl⟩),
        by simp [run], fun _ _ _ ↦ rfl⟩⟩
  | succ fuel ih =>
      by_cases hT : terminal p U H
      · refine ⟨∅, ⟨Finset.empty_subset I, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · simpa only [run_terminal hp hr I _ hT] using hH
        · simpa only [run_terminal hp hr I _ hT] using hT
        · simpa only [run_terminal hp hr I _ hT] using hI
        · rw [run_terminal hp hr I _ hT]
          exact fun E hE ↦ ⟨E, hE, le_rfl⟩
        · simp [run_terminal hp hr I _ hT]
        · intro J _ _
          rw [run_terminal hp hr J _ hT, run_terminal hp hr I _ hT]
      · classical
        let ch := choose hp hr hH hT
        let F := ch.added I
        let K := replace H F
        obtain ⟨u, hu, hur, hn, hInd, hEdges⟩ := ch.added_spec hr I hI
        have hlt : (coverClosure U H).card < (coverClosure U K).card :=
          coverClosure_lt_replace hH (fun E hE ↦ (hEdges E hE).2) hn
        have hu' : u < r := hur.trans_le ch.rank_le
        obtain ⟨S, hS⟩ := ih K (by omega)
          (replace_valid hH hu hu'.le hEdges) (ch.replace_linkBound hp hp' hr I hI hBound)
          (replace_independent hI hInd)
        have hrw : run hp hr U (fuel + 1) H I = run hp hr U fuel K I :=
          run_step hp hr I fuel hH hT
        let B := if ch.base ⊆ I then ch.base else ∅
        have hBI : B ⊆ I := by dsimp [B]; split <;> simp_all
        have hGain := replace_weight_gain hp hH hBound hu hu' hEdges
        let a := threshold r / (2 * (r : ℝ))
        have ha : 0 ≤ a := div_nonneg (zz0r hr).le (by positivity)
        have hGain' : a * (B.card : ℝ) ≤ weight p F / 2 := by
          dsimp only [B]
          split
          · rename_i hbase
            have hc : (ch.base.card : ℝ) ≤ (r : ℝ) :=
              Nat.cast_le.mpr (ch.candidate.2.1.le.trans ch.rank_le)
            have hF : weight p F = linkWeight p H ch.rank ch.base := by
              simp [F, Choice.added, hbase, weight_link]
            rw [hF]
            have hScale : a * (r : ℝ) = threshold r / 2 := by
              have hr0 : (r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hr)
              dsimp [a]
              field_simp
            exact ((mul_le_mul_of_nonneg_left hc ha).trans_eq hScale).trans
              (div_le_div_of_nonneg_right ch.candidate.2.2 (by norm_num))
          · simpa using div_nonneg (weight_nonneg hp F) (by norm_num : (0 : ℝ) ≤ 2)
        refine ⟨B ∪ S, ⟨Finset.union_subset hBI hS.recorded, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [hrw]; exact hS.valid_final
        · rw [hrw]; exact hS.terminal_final
        · rw [hrw]; exact hS.independent_final
        · rw [hrw]; exact covers_trans hS.covers_initial (replace_covers H F)
        · rw [hrw]
          have hCard : ((B ∪ S).card : ℝ) ≤ (B.card : ℝ) + (S.card : ℝ) := by
            exact_mod_cast Finset.card_union_le (s := B) (t := S)
          have hsBudget := hS.budget
          change weight p (belowRank K r) + a * (S.card : ℝ) ≤ _ at hsBudget
          have hc := mul_le_mul_of_nonneg_left hCard ha
          rw [mul_add] at hc
          change weight p (belowRank H r) + a * ((B ∪ S).card : ℝ) ≤ _
          change _ ≤ weight p (belowRank K r) at hGain
          linarith
        · intro J hJ hJI
          have hBJ : B ⊆ J := Finset.subset_union_left.trans hJ
          have hSJ : S ⊆ J := Finset.subset_union_right.trans hJ
          have heq : ch.added J = F := by
            by_cases hL : ch.base ⊆ I
            · have he : ch.base ⊆ J := by simpa [B, hL] using hBJ
              simp [F, Choice.added, hL, he]
            · have he : ¬ch.base ⊆ J := fun hsub ↦ hL (hsub.trans hJI)
              simp [F, Choice.added, hL, he]
          rw [run_step hp hr J fuel hH hT]
          change run hp hr U fuel (replace H (ch.added J)) J = _
          rw [heq, hrw]
          exact hS.replay J hSJ hJI

theorem terminal_weight_le {p : ℝ} {r : ℕ} {U : Finset V} {H : Family V}
    (hp : 0 ≤ p) (hH : valid U r H) (hT : terminal p U H) :
    weight p H ≤ p * (U.card : ℝ) := by
  classical
  let A := U.filter (fun v ↦ {v} ∈ H)
  have hparts : H = ofRank H 1 ∪ atLeastTwo H := by
    ext E
    simp only [Finset.mem_union, mem_ofRank, mem_atLeastTwo]
    constructor
    · intro hE
      have hc := Finset.card_pos.mpr (hH.1 E hE).2.1
      by_cases h : E.card = 1
      · exact Or.inl ⟨hE, h⟩
      · exact Or.inr ⟨hE, by omega⟩
    · exact fun h ↦ h.elim And.left And.left
  have hsingle : ofRank H 1 = A.image (fun x ↦ {x}) := by
    ext E
    constructor
    · intro hE
      obtain ⟨hEH, he⟩ := mem_ofRank.mp hE
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp he
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
        ⟨(hH.1 {v} hEH).1 (Finset.mem_singleton_self v), hEH⟩, rfl⟩
    · intro hE
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hE
      exact mem_ofRank.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.card_singleton v⟩
  have hcard : (ofRank H 1).card = A.card := by
    rw [hsingle, Finset.card_image_of_injective]
    exact Finset.singleton_injective
  have hcardU : A.card + (availableVertices U H).card = U.card :=
    Finset.card_filter_add_card_filter_not _
  calc
    _ ≤ weight p (ofRank H 1) + weight p (atLeastTwo H) := by
      conv_lhs => rw [hparts]
      exact weight_union_le hp _ _
    _ ≤ (A.card : ℝ) * p + p * ((availableVertices U H).card : ℝ) := by
      rw [weight_uniform (fun _ hE ↦ (mem_ofRank.mp hE).2), hcard, pow_one]
      exact add_le_add_right hT _
    _ = _ := by
      have hc : (A.card : ℝ) + ((availableVertices U H).card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hcardU
      linear_combination p * hc

theorem terminal_restriction_card {p D : ℝ} {r : ℕ} {U : Finset V} {H K : Family V}
    (hp : 0 < p) (hD : 0 ≤ D) (hValid : valid U r K) (hT : terminal p U K) (hC : covers K H)
    (hCodes : ∀ L ⊆ U, 2 ≤ L.card → L.card ≤ r →
      ((above H L).card : ℝ) ≤ D * p ^ (L.card - 1)) :
    ((restriction H (availableVertices U K)).card : ℝ) ≤ D * (U.card : ℝ) := by
  classical
  let C := availableVertices U K
  have hCov : restriction H C ⊆ (atLeastTwo K).biUnion (above H) := by
    intro E hE
    obtain ⟨hEH, hEC⟩ := Finset.mem_filter.mp hE
    obtain ⟨L, hL, hLE⟩ := hC E hEH
    have hcard : 2 ≤ L.card := by
      have hn := Finset.card_pos.mpr (hValid.1 L hL).2.1
      by_contra! h
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : L.card = 1)
      exact (Finset.mem_filter.mp (hEC (hLE (Finset.mem_singleton_self v)))).2 hL
    exact Finset.mem_biUnion.mpr ⟨L, mem_atLeastTwo.mpr ⟨hL, hcard⟩,
      mem_above.mpr ⟨hEH, hLE⟩⟩
  have hCt : (C.card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  calc
    _ ≤ (((atLeastTwo K).biUnion (above H)).card : ℝ) := by exact_mod_cast Finset.card_le_card hCov
    _ ≤ ∑ L ∈ atLeastTwo K, ((above H L).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s := atLeastTwo K) (t := above H)
    _ ≤ ∑ L ∈ atLeastTwo K, (D / p) * p ^ L.card := by
      apply Finset.sum_le_sum
      intro L hL
      obtain ⟨hLK, hcard⟩ := mem_atLeastTwo.mp hL
      obtain ⟨hLU, _, hLr⟩ := hValid.1 L hLK
      refine (hCodes L hLU hcard hLr).trans_eq ?_
      conv_rhs => rw [show L.card = (L.card - 1) + 1 by omega, pow_succ]
      field_simp
    _ = (D / p) * weight p (atLeastTwo K) := by rw [weight, Finset.mul_sum]
    _ ≤ (D / p) * (p * (C.card : ℝ)) := mul_le_mul_of_nonneg_left hT (div_nonneg hD hp.le)
    _ = D * (C.card : ℝ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hCt hD

noncomputable def fingerprints (p : ℝ) (r : ℕ) (U : Finset V) : Family V := by
  classical
  exact U.powerset.filter (fun S ↦ (S.card : ℝ) ≤ 8 * (r : ℝ) ^ 2 * p * (U.card : ℝ))

theorem cover {p D : ℝ} {r : ℕ} {U : Finset V} {H : Family V}
    (hp : 0 < p) (hp' : p ≤ threshold r) (hr : 0 < r) (hD : 0 ≤ D)
    (hU : ∀ E ∈ H, E ⊆ U ∧ E.card = r)
    (hCodes : ∀ L ⊆ U, 2 ≤ L.card → L.card ≤ r →
      ((above H L).card : ℝ) ≤ D * p ^ (L.card - 1)) :
    ∃ K : Family V, K.card ≤ (fingerprints p r U).card ∧
      (∀ C ∈ K, C ⊆ U ∧ ((restriction H C).card : ℝ) ≤ D * (U.card : ℝ)) ∧
      ∀ I ⊆ U, independent H I → ∃ C ∈ K, I ⊆ C := by
  classical
  let fuel := U.powerset.card
  let f (S : Finset V) := availableVertices U (run hp.le hr U fuel H S)
  let K := ((fingerprints p r U).image f).filter (fun C ↦ ((restriction H C).card : ℝ) ≤ D * (U.card : ℝ))
  have hValid : valid U r H := by
    refine ⟨fun E hE ↦ ⟨(hU E hE).1, Finset.card_pos.mp ((hU E hE).2 ▸ hr), (hU E hE).2.le⟩, ?_⟩
    intro E hE B hB hEB
    exact Finset.eq_of_subset_of_card_le hEB ((hU B hB).2.trans (hU E hE).2.symm).le
  have hBound : linkBound p r H := by
    intro s hs L _ _
    rw [zz0i (fun E hE ↦ (hU E hE).2) (ne_of_gt hs)]
    exact mul_nonneg (by norm_num) (zz0r hr).le
  refine ⟨K, (Finset.card_filter_le _ _).trans Finset.card_image_le, ?_, ?_⟩
  · intro C hC
    obtain ⟨hC, hbound⟩ := Finset.mem_filter.mp hC
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨Finset.filter_subset _ _, hbound⟩
  · intro I hIU hI
    obtain ⟨S, hS⟩ := exists_runSpec hp.le hp' hr U fuel H I
      (Nat.le_add_left _ _) hValid hBound hI
    let B := run hp.le hr U fuel H I
    have hF : S ∈ fingerprints p r U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hS.recorded.trans hIU), ?_⟩
      have hbud := hS.budget
      have hweight : weight p (belowRank B r) ≤ p * (U.card : ℝ) :=
        (weight_mono hp.le (Finset.filter_subset _ _)).trans
          (terminal_weight_le hp.le hS.valid_final hS.terminal_final)
      have hle : (threshold r / (2 * (r : ℝ))) * (S.card : ℝ) ≤ p * (U.card : ℝ) := by
        linarith only [hbud, hweight, weight_nonneg hp.le (belowRank H r)]
      have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
      have hcoef : threshold r / (2 * (r : ℝ)) = (8 * (r : ℝ) ^ 2)⁻¹ := by
        unfold threshold
        field_simp
        <;> ring
      rw [hcoef, ← div_eq_inv_mul] at hle
      have hh := (div_le_iff₀ (by positivity : 0 < 8 * (r : ℝ) ^ 2)).mp hle
      simpa only [mul_comm (p * (U.card : ℝ)), mul_assoc] using hh
    have hreplay : f S = availableVertices U B := congrArg (availableVertices U) (hS.replay S le_rfl hS.recorded)
    have hC : f S ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨S, hF, rfl⟩, by
      rw [hreplay]
      exact terminal_restriction_card hp hD hS.valid_final hS.terminal_final hS.covers_initial hCodes⟩
    refine ⟨f S, hC, ?_⟩
    rw [hreplay]
    intro v hv
    exact Finset.mem_filter.mpr ⟨hIU hv, fun hh ↦ hS.independent_final {v} hh (Finset.singleton_subset_iff.mpr hv)⟩

theorem sum_powerset_weight (x : ℝ) (U : Finset V) :
    (∑ S ∈ U.powerset, x ^ S.card) = (1 + x) ^ U.card := by
  simpa [Finset.prod_const, add_comm] using
    (Finset.prod_add (s := U) (f := fun _ ↦ x) (g := fun _ ↦ (1 : ℝ))).symm

theorem fingerprints_bound {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (r : ℕ) (U : Finset V) :
    ((fingerprints p r U).card : ℝ) ≤
      Real.exp ((1 + 64 * (r : ℝ) ^ 2) * ((U.card : ℝ) * p ^ (7 / 8 : ℝ))) := by
  classical
  let B := 8 * (r : ℝ) ^ 2 * p * (U.card : ℝ)
  have hsum : ((fingerprints p r U).card : ℝ) * p ^ B ≤ (1 + p) ^ U.card := by
    calc
      _ = ∑ _S ∈ fingerprints p r U, p ^ B := by simp
      _ ≤ ∑ S ∈ fingerprints p r U, p ^ S.card := by
        apply Finset.sum_le_sum
        intro S hS
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hp hp' (Finset.mem_filter.mp hS).2
      _ ≤ ∑ S ∈ U.powerset, p ^ S.card := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ ↦ pow_nonneg hp.le _)
      _ = _ := sum_powerset_weight p U
  have hlog1 : Real.log (1 + p) ≤ p := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + p)
  have hlogp : p * (-Real.log p) ≤ 8 * p ^ (7 / 8 : ℝ) := by
    have h := Real.log_le_rpow_div (show 0 ≤ p⁻¹ from inv_nonneg.mpr hp.le)
      (by norm_num : (0 : ℝ) < 1 / 8)
    rw [Real.log_inv, Real.inv_rpow hp.le] at h
    calc
      _ ≤ p * ((p ^ (1 / 8 : ℝ))⁻¹ / (1 / 8)) := mul_le_mul_of_nonneg_left h hp.le
      _ = 8 * p ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_neg hp.le]
        calc
          _ = (p ^ (1 : ℝ) * p ^ (-(1 / 8) : ℝ)) / (1 / 8) := by rw [Real.rpow_one, mul_div_assoc]
          _ = _ := by rw [← Real.rpow_add hp]; norm_num <;> ring
  refine ((le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr hsum).trans ?_
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < 1 + p),
    Real.rpow_def_of_pos hp, ← Real.exp_sub, Real.exp_le_exp]
  have hp78 : p ≤ p ^ (7 / 8 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one p]
    exact Real.rpow_le_rpow_of_exponent_ge hp hp' (by norm_num)
  calc
    _ = Real.log (1 + p) * (U.card : ℝ) +
        8 * (r : ℝ) ^ 2 * (U.card : ℝ) * (p * (-Real.log p)) := by dsimp [B]; ring
    _ ≤ p * (U.card : ℝ) +
        8 * (r : ℝ) ^ 2 * (U.card : ℝ) * (8 * p ^ (7 / 8 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_right hlog1 (by positivity)) (mul_le_mul_of_nonneg_left hlogp (by positivity))
    _ ≤ p ^ (7 / 8 : ℝ) * (U.card : ℝ) +
        8 * (r : ℝ) ^ 2 * (U.card : ℝ) * (8 * p ^ (7 / 8 : ℝ)) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hp78 (Nat.cast_nonneg U.card)) _
    _ = _ := by ring

end Erdos59C4.Containers

end

section

open Finset SimpleGraph
open scoped Classical

namespace Erdos59C4

variable {V : Type*} [DecidableEq V]

abbrev Quad (V : Type*) := (V × V) × (V × V)

namespace Quad

def edges (q : Quad V) : Finset (Sym2 V) :=
  {s(q.1.1, q.2.1), s(q.1.2, q.2.1), s(q.1.1, q.2.2), s(q.1.2, q.2.2)}

def vertices (q : Quad V) : Finset V := {q.1.1, q.1.2, q.2.1, q.2.2}

structure InGraph (q : Quad V) (G : SimpleGraph V) : Prop where
  fst_ne : q.1.1 ≠ q.1.2
  snd_ne : q.2.1 ≠ q.2.2
  adj₁₁ : G.Adj q.1.1 q.2.1
  adj₂₁ : G.Adj q.1.2 q.2.1
  adj₁₂ : G.Adj q.1.1 q.2.2
  adj₂₂ : G.Adj q.1.2 q.2.2

def Light (q : Quad V) (D : SimpleGraph V) : Prop := ¬D.Adj q.1.1 q.1.2 ∧ ¬D.Adj q.2.1 q.2.2

theorem edges_card {q : Quad V} {G : SimpleGraph V} (hq : q.InGraph G) : q.edges.card = 4 := by
  rcases q with ⟨⟨a,b⟩,⟨x,y⟩⟩
  obtain ⟨hab, hxy, hax, hbx, hay, hby⟩ := hq
  dsimp at hab hxy hax hbx hay hby
  simp [edges, Finset.card_insert_of_notMem, Sym2.eq_iff, hab, hxy, Ne.symm hxy,
    hax.ne, hax.ne.symm, hbx.ne, hbx.ne.symm, hay.ne, hay.ne.symm, hby.ne, hby.ne.symm]

theorem vertices_card_le (q : Quad V) : q.vertices.card ≤ 4 := by
  unfold vertices
  have h₁ := Finset.card_insert_le q.1.1 ({q.1.2, q.2.1, q.2.2} : Finset V)
  have h₂ := Finset.card_insert_le q.1.2 ({q.2.1, q.2.2} : Finset V)
  have h₃ := Finset.card_insert_le q.2.1 ({q.2.2} : Finset V)
  rw [Finset.card_singleton] at h₃
  omega

theorem mem_vertices_iff {q : Quad V} {v : V} :
    v ∈ q.vertices ↔ ∃ e ∈ q.edges, v ∈ e := by
  simp only [vertices, edges, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, Sym2.mem_iff.mpr (Or.inl rfl)⟩
    · exact ⟨_, Or.inr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
    · exact ⟨_, Or.inl rfl, Sym2.mem_iff.mpr (Or.inr rfl)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), Sym2.mem_iff.mpr (Or.inr rfl)⟩
  · rintro ⟨e, he, hev⟩
    rcases he with rfl | rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hev <;> tauto

theorem vertices_of_edges_eq {q z : Quad V} (h : q.edges = z.edges) : q.vertices = z.vertices := by
  ext v
  simp [mem_vertices_iff, h]

variable [Fintype V]

theorem InGraph.edges_subset {q : Quad V} {G : SimpleGraph V} (h : q.InGraph G) :
    q.edges ⊆ G.edgeFinset := by
  intro e he
  simp only [edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa using h.adj₁₁
  · simpa using h.adj₂₁
  · simpa using h.adj₁₂
  · simpa using h.adj₂₂

theorem zz0o {q : Quad V} {G G' : SimpleGraph V} (h : q.InGraph G)
    (hsub : q.edges ⊆ G'.edgeFinset) : q.InGraph G' where
  fst_ne := h.fst_ne
  snd_ne := h.snd_ne
  adj₁₁ := by simpa using hsub (by simp [edges] : s(q.1.1, q.2.1) ∈ q.edges)
  adj₂₁ := by simpa using hsub (by simp [edges] : s(q.1.2, q.2.1) ∈ q.edges)
  adj₁₂ := by simpa using hsub (by simp [edges] : s(q.1.1, q.2.2) ∈ q.edges)
  adj₂₂ := by simpa using hsub (by simp [edges] : s(q.1.2, q.2.2) ∈ q.edges)

theorem card_incident {q : Quad V} {G : SimpleGraph V} (hq : q.InGraph G) {v : V}
    (hv : v ∈ q.vertices) : (q.edges.filter (fun e ↦ v ∈ e)).card = 2 := by
  rcases q with ⟨⟨a,b⟩,⟨x,y⟩⟩
  obtain ⟨hab, hxy, hax, hbx, hay, hby⟩ := hq
  dsimp at hab hxy hax hbx hay hby
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton, Prod.fst, Prod.snd] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    simp [edges, Finset.filter_insert, Finset.filter_singleton, Finset.card_insert_of_notMem, Sym2.mem_iff, Sym2.eq_iff,
      hab, Ne.symm hab, hxy, Ne.symm hxy, hax.ne, hax.ne.symm, hbx.ne, hbx.ne.symm, hay.ne, hay.ne.symm,
      hby.ne, hby.ne.symm]

theorem vertices_subset_endpoints {q : Quad V} {G : SimpleGraph V} (hq : q.InGraph G)
    {L : Finset (Sym2 V)} (hL : L ⊆ q.edges) (hLcard : 3 ≤ L.card) :
    q.vertices ⊆ L.biUnion Sym2.toFinset := by
  intro v hv
  by_contra hn
  have hsub : q.edges.filter (fun e ↦ v ∈ e) ⊆ q.edges \ L := by
    intro e he
    obtain ⟨he, hve⟩ := Finset.mem_filter.mp he
    exact Finset.mem_sdiff.mpr ⟨he, fun h ↦ hn (Finset.mem_biUnion.mpr ⟨e, h, Sym2.mem_toFinset.mpr hve⟩)⟩
  have hle := Finset.card_le_card hsub
  rw [card_incident hq hv, Finset.card_sdiff_of_subset hL, edges_card hq] at hle
  omega

def swapLeft (q : Quad V) : Quad V := ((q.1.2, q.1.1), q.2)

def swapRight (q : Quad V) : Quad V := (q.1, (q.2.2, q.2.1))

def swapSides (q : Quad V) : Quad V := (q.2, q.1)

@[simp] theorem swapLeft_edges (q : Quad V) : q.swapLeft.edges = q.edges := by
  ext e
  simp only [edges, swapLeft, Prod.fst, Prod.snd, Finset.mem_insert, Finset.mem_singleton]
  tauto

@[simp] theorem swapRight_edges (q : Quad V) : q.swapRight.edges = q.edges := by
  ext e
  simp only [edges, swapRight, Prod.fst, Prod.snd, Finset.mem_insert, Finset.mem_singleton]
  tauto

@[simp] theorem swapSides_edges (q : Quad V) : q.swapSides.edges = q.edges := by
  ext e
  simp only [edges, swapSides, Prod.fst, Prod.snd, Finset.mem_insert, Finset.mem_singleton]
  rw [Sym2.eq_swap (a := q.2.1), Sym2.eq_swap (a := q.2.2),
    Sym2.eq_swap (a := q.2.1), Sym2.eq_swap (a := q.2.2)]
  tauto

theorem InGraph.swapLeft {q : Quad V} {G : SimpleGraph V} (hq : q.InGraph G) : q.swapLeft.InGraph G :=
  ⟨hq.fst_ne.symm, hq.snd_ne, hq.adj₂₁, hq.adj₁₁, hq.adj₂₂, hq.adj₁₂⟩

theorem InGraph.swapRight {q : Quad V} {G : SimpleGraph V} (hq : q.InGraph G) : q.swapRight.InGraph G :=
  ⟨hq.fst_ne, hq.snd_ne.symm, hq.adj₁₂, hq.adj₂₂, hq.adj₁₁, hq.adj₂₁⟩

theorem InGraph.swapSides {q : Quad V} {G : SimpleGraph V} (hq : q.InGraph G) : q.swapSides.InGraph G :=
  ⟨hq.snd_ne, hq.fst_ne, hq.adj₁₁.symm, hq.adj₁₂.symm, hq.adj₂₁.symm, hq.adj₂₂.symm⟩

theorem Light.swapLeft {q : Quad V} {D : SimpleGraph V} (hq : q.Light D) : q.swapLeft.Light D :=
  ⟨fun h ↦ hq.1 h.symm, hq.2⟩

theorem Light.swapRight {q : Quad V} {D : SimpleGraph V} (hq : q.Light D) : q.swapRight.Light D :=
  ⟨hq.1, fun h ↦ hq.2 h.symm⟩

theorem Light.swapSides {q : Quad V} {D : SimpleGraph V} (hq : q.Light D) : q.swapSides.Light D :=
  ⟨hq.2, hq.1⟩

theorem orient {q : Quad V} {G D : SimpleGraph V} (hq : q.InGraph G) (hlight : q.Light D)
    {a x : V} (he : s(a,x) ∈ q.edges) :
    ∃ b y : V, let z : Quad V := ((a,b),(x,y)); z.InGraph G ∧ z.Light D ∧ z.edges = q.edges := by
  have align (z : Quad V) (hg : z.InGraph G) (hl : z.Light D) (hz : z.edges = q.edges)
      (ha : s(a,x) = s(z.1.1,z.2.1)) :
      ∃ b y : V, let t : Quad V := ((a,b),(x,y)); t.InGraph G ∧ t.Light D ∧ t.edges = q.edges := by
    rcases z with ⟨⟨i,j⟩,⟨k,l⟩⟩
    rcases Sym2.eq_iff.mp ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨j, l, hg, hl, hz⟩
    · exact ⟨l, j, hg.swapSides, hl.swapSides, (swapSides_edges _).trans hz⟩
  simp only [edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with he | he | he | he
  · exact align q hq hlight rfl he
  · exact align q.swapLeft hq.swapLeft hlight.swapLeft (swapLeft_edges _) he
  · exact align q.swapRight hq.swapRight hlight.swapRight (swapRight_edges _) he
  · exact align q.swapLeft.swapRight hq.swapLeft.swapRight hlight.swapLeft.swapRight (by simp) he

theorem force_second_left {G : SimpleGraph V} {a b c x y : V}
    (h : InGraph ((a,c),(x,y)) G) (hab : a ≠ b) (hbx : b ≠ x)
    (he : s(b,x) ∈ edges ((a,c),(x,y))) : c = b := by
  have h₁ := h.adj₁₁.ne
  have h₂ := h.adj₂₁.ne
  have h₃ := h.snd_ne
  dsimp at h₁ h₂ h₃
  simp only [edges, Prod.fst, Prod.snd, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at he
  grind

theorem opposite_edge {a b x y u v : V}
    (haxu : a ≠ u) (haxv : a ≠ v) (hxu : x ≠ u) (hxv : x ≠ v)
    (he : s(u,v) ∈ edges ((a,b),(x,y))) : s(u,v) = s(b,y) := by
  simp only [edges, Prod.fst, Prod.snd, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at he
  rw [Sym2.eq_iff]
  grind

def onVertices (S : Finset V) : Finset (Quad V) := (S.product S).product (S.product S)

theorem mem_onVertices {q : Quad V} {S : Finset V} : q ∈ onVertices S ↔ q.vertices ⊆ S := by
  simp [onVertices, vertices, Finset.insert_subset_iff, and_assoc]

theorem card_onVertices (S : Finset V) : (onVertices S).card = S.card ^ 4 := by
  simp [onVertices, Finset.card_product]
  ring

theorem card_le_image_edges (Q : Finset (Quad V)) : Q.card ≤ 256 * (Q.image edges).card := by
  have h (E : Finset (Sym2 V)) (hE : E ∈ Q.image edges) :
      (Q.filter (fun q ↦ q.edges = E)).card ≤ 256 := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hE
    have hs : Q.filter (fun z ↦ z.edges = q.edges) ⊆ onVertices q.vertices := by
      intro z hz
      exact mem_onVertices.mpr (vertices_of_edges_eq (Finset.mem_filter.mp hz).2).le
    refine (Finset.card_le_card hs).trans ?_
    rw [card_onVertices]
    calc
      _ ≤ 4 ^ (4 : ℕ) := Nat.pow_le_pow_left (vertices_card_le q) _
      _ = _ := by decide
  calc
    _ = ∑ E ∈ Q.image edges, (Q.filter (fun q ↦ q.edges = E)).card :=
      Finset.card_eq_sum_card_image edges Q
    _ ≤ ∑ _E ∈ Q.image edges, 256 := Finset.sum_le_sum h
    _ = _ := by simp [mul_comm]

end Quad

variable [Fintype V]

noncomputable def orderedCycles (G D : SimpleGraph V) : Finset (Quad V) := by
  classical
  exact Finset.univ.filter (fun q ↦ q.InGraph G ∧ q.Light D)

noncomputable def cycleFamily (G D : SimpleGraph V) : Containers.Family (Sym2 V) :=
  (orderedCycles G D).image Quad.edges

theorem mem_orderedCycles {G D : SimpleGraph V} {q : Quad V} :
    q ∈ orderedCycles G D ↔ q.InGraph G ∧ q.Light D := by
  classical
  simp [orderedCycles]

theorem mem_cycleFamily {G D : SimpleGraph V} {E : Finset (Sym2 V)} :
    E ∈ cycleFamily G D ↔ ∃ q : Quad V, q.InGraph G ∧ q.Light D ∧ q.edges = E := by
  simp [cycleFamily, Finset.mem_image, mem_orderedCycles, and_assoc]

theorem cycleFamily_uniform {G D : SimpleGraph V} {E : Finset (Sym2 V)}
    (h : E ∈ cycleFamily G D) : E ⊆ G.edgeFinset ∧ E.card = 4 := by
  obtain ⟨q,hq,_,rfl⟩ := mem_cycleFamily.mp h
  exact ⟨hq.edges_subset, Quad.edges_card hq⟩

theorem independent_cycleFamily {G D I : SimpleGraph V} (hI : (cycleGraph 4).Free I) :
    Containers.independent (cycleFamily G D) I.edgeFinset := by
  intro E hE hEI
  obtain ⟨q,hq,_,rfl⟩ := mem_cycleFamily.mp hE
  have h := Quad.zz0o hq hEI
  exact h.snd_ne (zz02 hI h.fst_ne h.adj₁₁ h.adj₂₁ h.adj₁₂ h.adj₂₂)

theorem ordered_cycle_count {G D : SimpleGraph V} :
    (orderedCycles G D).card ≤ 256 * (cycleFamily G D).card := Quad.card_le_image_edges _

theorem cycleFamily_codegree_large {G D : SimpleGraph V} {H : Containers.Family (Sym2 V)}
    (hH : H ⊆ cycleFamily G D) {L : Finset (Sym2 V)} (hL : 3 ≤ L.card) (hL' : L.card ≤ 4) :
    (Containers.above H L).card ≤ 4096 := by
  let S := L.biUnion Sym2.toFinset
  have hSc : S.card ≤ 8 := by
    have h := Finset.card_biUnion_le_card_mul L Sym2.toFinset 2
      (fun e _ ↦ by rw [Sym2.card_toFinset]; split <;> decide)
    dsimp [S]
    omega
  have hsub : Containers.above H L ⊆ (Quad.onVertices S).image Quad.edges := by
    intro E hE
    obtain ⟨hEH, hLE⟩ := Containers.mem_above.mp hE
    obtain ⟨q, hq, _, rfl⟩ := mem_cycleFamily.mp (hH hEH)
    exact Finset.mem_image.mpr ⟨q, Quad.mem_onVertices.mpr (Quad.vertices_subset_endpoints hq hLE hL), rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Quad.card_onVertices]
  exact (Nat.pow_le_pow_left hSc 4).trans_eq (by decide)

theorem cycleFamily_codegree_adjacent {G D : SimpleGraph V} {H : Containers.Family (Sym2 V)}
    (hH : H ⊆ cycleFamily G D) {a b x : V} (hab : a ≠ b) (hbx : b ≠ x)
    (hr : ¬D.Adj a b → ((G.commonNeighbors a b).toFinset.card : ℝ) ≤ r) :
    ((Containers.above H {s(a,x), s(b,x)}).card : ℝ) ≤ max 0 r := by
  classical
  let S := (G.commonNeighbors a b).toFinset
  by_cases hd : D.Adj a b
  · have he : Containers.above H {s(a,x), s(b,x)} = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro E hE
      obtain ⟨hEH,hLE⟩ := Containers.mem_above.mp hE
      obtain ⟨q,hq,hl,rfl⟩ := mem_cycleFamily.mp (hH hEH)
      obtain ⟨c,y,hc,hlc,he⟩ := Quad.orient hq hl (hLE (x := s(a,x)) (by simp))
      have h := Quad.force_second_left hc hab hbx (he ▸ hLE (x := s(b,x)) (by simp))
      exact hlc.1 (h.symm ▸ hd)
    simp [he]
  · have hsub : Containers.above H {s(a,x), s(b,x)} ⊆
        S.image (fun y ↦ Quad.edges ((a,b),(x,y))) := by
      intro E hE
      obtain ⟨hEH,hLE⟩ := Containers.mem_above.mp hE
      obtain ⟨q,hq,hl,rfl⟩ := mem_cycleFamily.mp (hH hEH)
      obtain ⟨c,y,hc,hlc,he⟩ := Quad.orient hq hl (hLE (x := s(a,x)) (by simp))
      have h := Quad.force_second_left hc hab hbx (he ▸ hLE (x := s(b,x)) (by simp))
      subst c
      exact Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr ⟨hc.adj₁₂,hc.adj₂₂⟩, he⟩
    have hl : ((Containers.above H {s(a,x), s(b,x)}).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    exact hl.trans ((hr hd).trans (le_max_right _ _))

theorem zz0j {G D : SimpleGraph V} {H : Containers.Family (Sym2 V)}
    (hH : H ⊆ cycleFamily G D) {a x u v : V} (hau : a ≠ u) (hav : a ≠ v)
    (hxu : x ≠ u) (hxv : x ≠ v) :
    (Containers.above H {s(a,x), s(u,v)}).card ≤ 2 := by
  let E₁ := Quad.edges ((a,u),(x,v))
  let E₂ := Quad.edges ((a,v),(x,u))
  have hsub : Containers.above H {s(a,x), s(u,v)} ⊆ {E₁,E₂} := by
    intro E he
    obtain ⟨hEH,hE⟩ := Containers.mem_above.mp he
    obtain ⟨q,hq,hl,rfl⟩ := mem_cycleFamily.mp (hH hEH)
    obtain ⟨b,y,_,_,he⟩ := Quad.orient hq hl (hE (x := s(a,x)) (by simp))
    have ho := Quad.opposite_edge hau hav hxu hxv (he ▸ hE (x := s(u,v)) (by simp))
    rcases Sym2.eq_iff.mp ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Finset.mem_insert.mpr (Or.inl he.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he.symm))
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans_eq (by simp))

theorem cycleFamily_codegree_two {G D : SimpleGraph V} {H : Containers.Family (Sym2 V)}
    (hH : H ⊆ cycleFamily G D) {L : Finset (Sym2 V)} (hL : L ⊆ G.edgeFinset)
    (hcard : L.card = 2) {r : ℝ}
    (hr : ∀ a b, a ≠ b → ¬D.Adj a b → ((G.commonNeighbors a b).toFinset.card : ℝ) ≤ r) :
    ((Containers.above H L).card : ℝ) ≤ max 2 r := by
  classical
  obtain ⟨e,f,hef,rfl⟩ := Finset.card_eq_two.mp hcard
  induction e using Sym2.ind with
  | _ a x =>
    induction f using Sym2.ind with
    | _ b y =>
      have hax : a ≠ x := (show G.Adj a x from by simpa using hL (x := s(a,x)) (by simp)).ne
      have hby : b ≠ y := (show G.Adj b y from by simpa using hL (x := s(b,y)) (by simp)).ne
      have adj (i j k : V) (hij : i ≠ j) (hj : j ≠ k) :
          ((Containers.above H {s(i,k),s(j,k)}).card : ℝ) ≤ max 2 r :=
        (cycleFamily_codegree_adjacent hH hij hj (hr i j hij)).trans
          (max_le_max (by norm_num) le_rfl)
      by_cases h₁ : a = b
      · subst b
        have hxy : x ≠ y := by
          rintro rfl
          exact hef rfl
        simpa only [Sym2.eq_swap (a := x) (b := a), Sym2.eq_swap (a := y) (b := a)] using
          adj x y a hxy hby.symm
      by_cases h₂ : a = y
      · subst y
        have hxb : x ≠ b := by
          rintro rfl
          exact hef Sym2.eq_swap
        simpa only [Sym2.eq_swap (a := x) (b := a)] using adj x b a hxb hby
      by_cases h₃ : x = b
      · subst b
        have hay : a ≠ y := fun h ↦ h₂ h
        simpa only [Sym2.eq_swap (a := y) (b := x)] using adj a y x hay hby.symm
      by_cases h₄ : x = y
      · subst y
        exact adj a b x h₁ hby
      have h : ((Containers.above H {s(a,x),s(b,y)}).card : ℝ) ≤ 2 := by
        exact_mod_cast zz0j hH h₁ h₂ h₃ h₄
      exact h.trans (le_max_left _ _)

theorem InGraph_iff {q : Quad V} {G : SimpleGraph V} :
    q.InGraph G ↔ q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      G.Adj q.1.1 q.2.1 ∧ G.Adj q.1.2 q.2.1 ∧ G.Adj q.1.1 q.2.2 ∧ G.Adj q.1.2 q.2.2 := by
  constructor
  · exact fun h ↦ ⟨h.fst_ne,h.snd_ne,h.adj₁₁,h.adj₂₁,h.adj₁₂,h.adj₂₂⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem orderedCycles_card_eq (G D : SimpleGraph V) :
    (orderedCycles G D).card = NeighborBlocks.orderedLightCycles G D := by
  classical
  simp only [orderedCycles, Finset.card_filter, NeighborBlocks.orderedLightCycles,
    Finset.univ_product_univ.symm, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a ≠ b ∧ ¬D.Adj a b
  · rw [if_pos h]
    simp only [NeighborBlocks.lightPairs, Finset.card_filter,
      Finset.univ_product_univ.symm, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    apply propext
    simp only [InGraph_iff, Quad.Light]
    tauto
  · rw [if_neg h]
    have hno (x y : V) : ¬ (Quad.InGraph ((a,b),(x,y)) G ∧ Quad.Light ((a,b),(x,y)) D) :=
      fun hh ↦ h ⟨hh.1.fst_ne, hh.2.1⟩
    simp [hno]

noncomputable def graphOfEdges (E : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))

theorem graphOfEdges_le {G : SimpleGraph V} {E : Finset (Sym2 V)} (h : E ⊆ G.edgeFinset) :
    graphOfEdges E ≤ G := by
  rw [graphOfEdges, SimpleGraph.fromEdgeSet_le]
  exact fun e he ↦ SimpleGraph.mem_edgeFinset.mp (h he.1)

theorem zz0b {G : SimpleGraph V} {E : Finset (Sym2 V)} (h : E ⊆ G.edgeFinset) :
    (graphOfEdges E).edgeFinset = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, graphOfEdges, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨And.left, fun he ↦ ⟨he, SimpleGraph.not_isDiag_of_mem_edgeSet G (SimpleGraph.mem_edgeFinset.mp (h he))⟩⟩

theorem cycleFamily_graphOfEdges {G D : SimpleGraph V} {E : Finset (Sym2 V)}
    (h : E ⊆ G.edgeFinset) :
    cycleFamily (graphOfEdges E) D = Containers.restriction (cycleFamily G D) E := by
  ext F
  rw [Containers.restriction, Finset.mem_filter, mem_cycleFamily, mem_cycleFamily]
  constructor
  · rintro ⟨q,hq,hD,rfl⟩
    have hsub := hq.edges_subset
    rw [zz0b h] at hsub
    exact ⟨⟨q, Quad.zz0o hq (hsub.trans h), hD,rfl⟩, hsub⟩
  · rintro ⟨⟨q,hq,hD,rfl⟩, hqE⟩
    exact ⟨q, Quad.zz0o hq ((zz0b h).symm ▸ hqE), hD,rfl⟩

theorem graphOfEdges_covers {G I : SimpleGraph V} {E : Finset (Sym2 V)} (h : E ⊆ G.edgeFinset)
    (hI : I.edgeFinset ⊆ E) : I ≤ graphOfEdges E := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet]
  intro e he
  exact SimpleGraph.mem_edgeFinset.mp ((zz0b h).symm ▸ hI (SimpleGraph.mem_edgeFinset.mpr he))

end Erdos59C4

end

section

open Finset SimpleGraph
open scoped Classical

namespace Erdos59C4.Balanced

open Containers

variable {X : Type*} [DecidableEq X]

theorem sum_singleton_degrees (H : Family X) (U : Finset X)
    (hH : ∀ E ∈ H, E ⊆ U ∧ E.card = 4) :
    ∑ e ∈ U, ((above H {e}).card : ℝ) = 4 * (H.card : ℝ) := by
  classical
  simp only [above, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.singleton_subset_iff]
  rw [Finset.sum_comm]
  have hper (E : Finset X) (he : E ∈ H) : (∑ e ∈ U, if e ∈ E then (1 : ℝ) else 0) = 4 := by
    have hh : U.filter (fun e ↦ e ∈ E) = E := Finset.filter_mem_eq_inter.trans
      (Finset.inter_eq_right.mpr (hH E he).1)
    rw [← Finset.sum_filter, Finset.sum_const, hh, (hH E he).2]
    norm_num
  rw [Finset.sum_congr rfl hper]
  simp [mul_comm]

noncomputable def badPartners (H : Family X) (e : X) (B : ℝ) (U : Finset X) : Finset X := by
  classical
  exact (U.erase e).filter (fun f ↦ B - 1 ≤ ((above H {e,f}).card : ℝ))

theorem card_badPartners_mul (H : Family X) (e : X) (B : ℝ) (U : Finset X)
    (hH : ∀ E ∈ H, E.card = 4) :
    ((badPartners H e B U).card : ℝ) * (B - 1) ≤ 3 * ((above H {e}).card : ℝ) := by
  classical
  let A := badPartners H e B U
  have hper (E : Finset X) (hE : E ∈ H) :
      (∑ f ∈ A, if e ∈ E ∧ f ∈ E then (1 : ℝ) else 0) ≤ if e ∈ E then 3 else 0 := by
    by_cases he : e ∈ E
    · simp only [he, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      have hs : A.filter (fun f ↦ f ∈ E) ⊆ E.erase e := by
        intro f hf
        obtain ⟨hf, hfE⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_filter.mp hf).1, hfE⟩
      have hh := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem he, hH E hE] at hh
      exact_mod_cast hh
    · simp [he]
  calc
    _ = ∑ _f ∈ A, (B - 1) := by simp only [A, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ f ∈ A, ((above H {e,f}).card : ℝ) :=
      Finset.sum_le_sum (fun f hf ↦ (Finset.mem_filter.mp hf).2)
    _ = ∑ E ∈ H, ∑ f ∈ A, if e ∈ E ∧ f ∈ E then (1 : ℝ) else 0 := by
      simp only [above, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
      rw [Finset.sum_comm]
    _ ≤ ∑ E ∈ H, if e ∈ E then 3 else 0 := Finset.sum_le_sum hper
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const]
      simp [above, Finset.singleton_subset_iff, mul_comm]

theorem sum_quadratic_lower {Y : Type*} (S : Finset Y) (d : Y → ℝ) {L B : ℝ}
    (hL : 0 ≤ L) (hB : B ≤ L / 2) (hsum : (S.card : ℝ) * L ≤ ∑ a ∈ S, d a) :
    (S.card : ℝ) * L ^ 2 / 2 ≤ ∑ a ∈ S, d a * (d a - B) := by
  have hcoeff : 0 ≤ 2 * L - B := by linarith
  calc
    _ ≤ (2 * L - B) * ((S.card : ℝ) * L) - (S.card : ℝ) * L ^ 2 := by
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (mul_nonneg hL (sub_nonneg.mpr hB))
      nlinarith only [h]
    _ ≤ (2 * L - B) * (∑ a ∈ S, d a) - (S.card : ℝ) * L ^ 2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hsum hcoeff) _
    _ = ∑ a ∈ S, ((2 * L - B) * d a - L ^ 2) := by simp [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun a _ ↦ by nlinarith only [sq_nonneg (d a - L)])

theorem card_filter_lower {S : Finset X} (P : X → Prop) [DecidablePred P] {a : ℝ}
    (hbad : ((S.filter (fun x ↦ ¬P x)).card : ℝ) ≤ a) :
    (S.card : ℝ) - a ≤ ((S.filter P).card : ℝ) := by
  have h : ((S.filter P).card : ℝ) + ((S.filter (fun x ↦ ¬P x)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) P
  linarith only [h, hbad]

variable {V : Type*} [Fintype V] [DecidableEq V]

def pairAvailable (H : Family (Sym2 V)) (B : ℝ) (a x y : V) : Prop :=
  ((above H {s(a,x), s(a,y)}).card : ℝ) < B - 1

def pathAvailable (G : SimpleGraph V) (H : Family (Sym2 V)) (B : ℝ) (a x y : V) : Prop :=
  x ≠ y ∧ G.Adj a x ∧ G.Adj a y ∧ pairAvailable H B a x y

noncomputable def centers (G : SimpleGraph V) (H : Family (Sym2 V)) (B : ℝ) (x y : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun a ↦ pathAvailable G H B a x y)

theorem mem_centers {G : SimpleGraph V} {H : Family (Sym2 V)} {B : ℝ} {a x y : V} :
    a ∈ centers G H B x y ↔ pathAvailable G H B a x y := by
  classical
  simp [centers]

theorem bad_vertex_count (G : SimpleGraph V) (H : Family (Sym2 V)) (B : ℝ)
    {S : Finset V} {a x : V} (hS : ∀ y ∈ S, G.Adj a y ∧ x ≠ y) :
    ((S.filter (fun y ↦ ¬pairAvailable H B a x y)).card : ℝ) ≤
      ((badPartners H s(a,x) B G.edgeFinset).card : ℝ) := by
  classical
  have h : (S.filter (fun y ↦ ¬pairAvailable H B a x y)).card ≤
      (badPartners H s(a,x) B G.edgeFinset).card := by
    apply Finset.card_le_card_of_injOn (fun y ↦ s(a,y))
    · intro y hy
      obtain ⟨hy, hbad⟩ := Finset.mem_filter.mp hy
      obtain ⟨hGy, hxy⟩ := hS y hy
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_erase.mpr ⟨?_, by simpa using hGy⟩, le_of_not_gt hbad⟩
      intro he
      exact hxy ((Sym2.eq_iff.mp he).elim (fun e ↦ e.2.symm)
        (fun e ↦ e.1.symm.trans e.2.symm))
    · intro y _ z _ h
      rcases Sym2.eq_iff.mp h with ⟨_,hyz⟩ | ⟨hy,hz⟩
      · exact hyz
      · exact hz.trans hy
  exact_mod_cast h

theorem card_path_extensions (G : SimpleGraph V) (H : Family (Sym2 V)) (B q : ℝ)
    (hbad : ∀ e ∈ G.edgeFinset, ((badPartners H e B G.edgeFinset).card : ℝ) ≤ q)
    {a x : V} (hx : G.Adj a x) :
    (G.degree a : ℝ) - (q + 1) ≤
      ((Finset.univ.filter (fun y ↦ pathAvailable G H B a x y)).card : ℝ) := by
  classical
  let A := (G.neighborFinset a).erase x
  have hlocal := bad_vertex_count G H B (S := A) (a := a) (x := x)
    (fun y hy ↦ ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hy),
      (Finset.ne_of_mem_erase hy).symm⟩)
  have he : Finset.univ.filter (fun y ↦ pathAvailable G H B a x y) =
      A.filter (fun y ↦ pairAvailable H B a x y) := by
    ext y
    simp [A, pathAvailable, hx, ne_comm, and_assoc]
  have hx' : x ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset _ _ _).mpr hx
  have hcar : (A.card : ℝ) + 1 = (G.degree a : ℝ) := by
    exact_mod_cast (Finset.card_erase_add_one hx').trans (SimpleGraph.card_neighborFinset_eq_degree _ _)
  have h := card_filter_lower (S := A) (pairAvailable H B a x)
    (hlocal.trans (hbad s(a,x) (by simpa using hx)))
  rw [he]
  linarith only [h, hcar]

theorem path_count_swap (G : SimpleGraph V) (H : Family (Sym2 V)) (B : ℝ) :
    (∑ xy : V × V, ((centers G H B xy.1 xy.2).card : ℝ)) =
      ∑ a : V, ∑ x ∈ G.neighborFinset a,
        ((Finset.univ.filter (fun y ↦ pathAvailable G H B a x y)).card : ℝ) := by
  classical
  let f (a x y : V) : ℝ := if pathAvailable G H B a x y then 1 else 0
  have hp (a : V) : (∑ x ∈ G.neighborFinset a, ∑ y, f a x y) = ∑ x : V, ∑ y, f a x y := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    simp [f, pathAvailable, hx]
  have hRight : (∑ a : V, ∑ x ∈ G.neighborFinset a,
        ((Finset.univ.filter (fun y ↦ pathAvailable G H B a x y)).card : ℝ)) =
      ∑ a : V, ∑ x : V, ∑ y : V, f a x y := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_congr rfl (fun a _ ↦ hp a)
  rw [hRight]
  calc
    _ = ∑ x : V, ∑ y : V, ∑ a : V, f a x y := by
      simp only [centers, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = ∑ x : V, ∑ a : V, ∑ y : V, f a x y :=
      Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = _ := Finset.sum_comm

noncomputable def goodQuads (G : SimpleGraph V) (H : Family (Sym2 V)) (B : ℝ) : Finset (Quad V) := by
  classical
  exact Finset.univ.filter (fun q ↦ pathAvailable G H B q.1.1 q.2.1 q.2.2 ∧
    pathAvailable G H B q.1.2 q.2.1 q.2.2 ∧ pathAvailable G H B q.2.1 q.1.1 q.1.2 ∧
    pathAvailable G H B q.2.2 q.1.1 q.1.2)

theorem mem_goodQuads {G : SimpleGraph V} {H : Family (Sym2 V)} {B : ℝ} {q : Quad V} :
    q ∈ goodQuads G H B ↔ pathAvailable G H B q.1.1 q.2.1 q.2.2 ∧
      pathAvailable G H B q.1.2 q.2.1 q.2.2 ∧ pathAvailable G H B q.2.1 q.1.1 q.1.2 ∧
      pathAvailable G H B q.2.2 q.1.1 q.1.2 := by
  classical
  simp [goodQuads]

theorem inGraph_of_goodQuad {G : SimpleGraph V} {H : Family (Sym2 V)} {B : ℝ} {q : Quad V}
    (hq : q ∈ goodQuads G H B) : q.InGraph G := by
  obtain ⟨ha,hb,hx,hy⟩ := mem_goodQuads.mp hq
  exact ⟨hx.1, ha.1, ha.2.1, hb.2.1, ha.2.2.1, hb.2.2.1⟩

theorem card_quad_extensions (G : SimpleGraph V) (H : Family (Sym2 V)) (B q : ℝ)
    (hbad : ∀ e ∈ G.edgeFinset, ((badPartners H e B G.edgeFinset).card : ℝ) ≤ q)
    {x y a : V} (ha : a ∈ centers G H B x y) :
    ((centers G H B x y).card : ℝ) - (2 * q + 1) ≤
      ((Finset.univ.filter (fun b ↦ ((a,b),(x,y)) ∈ goodQuads G H B)).card : ℝ) := by
  classical
  let A := (centers G H B x y).erase a
  obtain ⟨hxy, hax, hay, hp⟩ := mem_centers.mp ha
  have hadj (b : V) (hb : b ∈ A) := mem_centers.mp (Finset.mem_of_mem_erase hb)
  have hne (b : V) (hb : b ∈ A) : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  have hx := bad_vertex_count G H B (a := x) (x := a) (S := A)
    (fun b hb ↦ ⟨(hadj b hb).2.1.symm, hne b hb⟩)
  have hy := bad_vertex_count G H B (a := y) (x := a) (S := A)
    (fun b hb ↦ ⟨(hadj b hb).2.2.1.symm, hne b hb⟩)
  have hxb := hx.trans (hbad s(x,a) (by simpa using hax.symm))
  have hyb := hy.trans (hbad s(y,a) (by simpa using hay.symm))
  have htot : ((A.filter (fun b ↦ ¬(pairAvailable H B x a b ∧ pairAvailable H B y a b))).card : ℝ) ≤ 2 * q := by
    simp only [not_and_or, Finset.filter_or]
    have hc : (((A.filter (fun b ↦ ¬pairAvailable H B x a b)) ∪
        (A.filter (fun b ↦ ¬pairAvailable H B y a b))).card : ℝ) ≤
          ((A.filter (fun b ↦ ¬pairAvailable H B x a b)).card : ℝ) +
          ((A.filter (fun b ↦ ¬pairAvailable H B y a b)).card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _)
    linarith only [hc,hxb,hyb]
  have hsub : (A.filter (fun b ↦ pairAvailable H B x a b ∧ pairAvailable H B y a b)) ⊆
      Finset.univ.filter (fun b ↦ ((a,b),(x,y)) ∈ goodQuads G H B) := by
    intro b hb
    obtain ⟨hb, hx, hy⟩ := Finset.mem_filter.mp hb
    have hg := hadj b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_goodQuads.mpr
      ⟨⟨hxy,hax,hay,hp⟩, hg, ⟨hne b hb,hax.symm,hg.2.1.symm,hx⟩,
        ⟨hne b hb,hay.symm,hg.2.2.1.symm,hy⟩⟩⟩
  have hcar : (A.card : ℝ) + 1 = ((centers G H B x y).card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one ha
  have hlow := card_filter_lower (S := A) _ htot
  have hnat : ((A.filter (fun b ↦ pairAvailable H B x a b ∧ pairAvailable H B y a b)).card : ℝ) ≤
      ((Finset.univ.filter (fun b ↦ ((a,b),(x,y)) ∈ goodQuads G H B)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith only [hlow,hnat,hcar]

theorem quad_count_swap (G : SimpleGraph V) (H : Family (Sym2 V)) (B : ℝ) :
    ((goodQuads G H B).card : ℝ) =
      ∑ xy : V × V, ∑ a ∈ centers G H B xy.1 xy.2,
        ((Finset.univ.filter (fun b ↦ ((a,b),xy) ∈ goodQuads G H B)).card : ℝ) := by
  classical
  have hconv (xy : V × V) :
      (∑ a : V, ∑ b : V, if ((a,b),xy) ∈ goodQuads G H B then (1 : ℝ) else 0) =
        ∑ a ∈ centers G H B xy.1 xy.2,
          ((Finset.univ.filter (fun b ↦ ((a,b),xy) ∈ goodQuads G H B)).card : ℝ) := by
    symm
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    have hn (b : V) : ((a,b),xy) ∉ goodQuads G H B :=
      fun hq ↦ ha (mem_centers.mpr (mem_goodQuads.mp hq).1)
    simp [hn]
  have h : (Finset.univ.filter (fun q ↦ q ∈ goodQuads G H B)) = goodQuads G H B := by
    ext q
    simp
  calc
    _ = ∑ q : Quad V, if q ∈ goodQuads G H B then (1 : ℝ) else 0 := by
      rw [← h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    _ = ∑ xy : V × V, ∑ a : V, ∑ b : V, if ((a,b),xy) ∈ goodQuads G H B then (1 : ℝ) else 0 := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro xy _
      rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = _ := Finset.sum_congr rfl (fun xy _ ↦ hconv xy)

theorem goodQuads_card_lower (G : SimpleGraph V) (H : Family (Sym2 V)) (B q k : ℝ)
    (hk : 0 ≤ k) (hbad : ∀ e ∈ G.edgeFinset, ((badPartners H e B G.edgeFinset).card : ℝ) ≤ q)
    (hq₁ : q + 1 ≤ k * Real.sqrt (Fintype.card V) / 2) (hq₂ : 2 * q + 1 ≤ k ^ 2 / 4)
    (hm : k * scale (Fintype.card V) ≤ 2 * (G.edgeFinset.card : ℝ)) :
    k ^ 4 * (Fintype.card V : ℝ) ^ 2 / 8 ≤ ((goodQuads G H B).card : ℝ) := by
  let n : ℝ := Fintype.card V
  have hnn : 0 ≤ n := by dsimp [n]; positivity
  let d (v : V) : ℝ := G.degree v
  let L := k * Real.sqrt n
  have hL : 0 ≤ L := mul_nonneg hk (Real.sqrt_nonneg _)
  have hd : (∑ v : V, d v) = 2 * (G.edgeFinset.card : ℝ) := by
    dsimp [d]
    exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hvol : ((Finset.univ : Finset V).card : ℝ) * L ≤ ∑ v, d v := by
    rw [Finset.card_univ, hd]
    convert hm using 1
    unfold L n scale
    ring
  have hpaths : n ^ 2 * (k ^ 2 / 2) ≤
      ∑ xy : V × V, ((centers G H B xy.1 xy.2).card : ℝ) := by
    let M := q + 1
    have hq : M ≤ L / 2 := hq₁
    rw [path_count_swap]
    calc
      _ = ((Finset.univ : Finset V).card : ℝ) * L ^ 2 / 2 := by
        rw [Finset.card_univ]
        change n ^ 2 * (k ^ 2 / 2) = n * (k * Real.sqrt n) ^ 2 / 2
        rw [mul_pow, Real.sq_sqrt hnn]
        ring
      _ ≤ ∑ a : V, d a * (d a - M) := sum_quadratic_lower _ _ hL hq hvol
      _ = ∑ a : V, ∑ _x ∈ G.neighborFinset a, (d a - M) := by
        simp only [d, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro x hx
        exact card_path_extensions G H B q hbad ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)
  let D (xy : V × V) : ℝ := (centers G H B xy.1 xy.2).card
  let T := k ^ 2 / 2
  have hTv : ((Finset.univ : Finset (V × V)).card : ℝ) * T ≤ ∑ xy, D xy := by
    rw [Finset.card_univ, Fintype.card_prod]
    push_cast
    simpa [D,T,n,pow_two] using hpaths
  rw [quad_count_swap]
  calc
    _ = ((Finset.univ : Finset (V × V)).card : ℝ) * T ^ 2 / 2 := by
      rw [Finset.card_univ, Fintype.card_prod]
      push_cast
      dsimp [T]
      ring
    _ ≤ ∑ xy : V × V, D xy * (D xy - (2 * q + 1)) :=
      sum_quadratic_lower _ _ (by dsimp [T]; positivity) (by dsimp [T]; linarith) hTv
    _ = ∑ xy : V × V, ∑ _a ∈ centers G H B xy.1 xy.2, (D xy - (2 * q + 1)) := by
      simp only [D, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro xy _
      apply Finset.sum_le_sum
      intro a ha
      exact card_quad_extensions G H B q hbad ha

structure FamilyBound (G : SimpleGraph V) (B₁ B₂ : ℝ) (H : Family (Sym2 V)) : Prop where
  sub : H ⊆ cycleFamily G ⊥
  edge : ∀ e ∈ G.edgeFinset, ((above H {e}).card : ℝ) ≤ B₁
  pair : ∀ L ⊆ G.edgeFinset, L.card = 2 → ((above H L).card : ℝ) ≤ B₂

set_option maxHeartbeats 1500000 in
theorem goodQuad_pair_bound {G K : SimpleGraph V} {H : Family (Sym2 V)} {B : ℝ}
    (hH : H ⊆ cycleFamily G ⊥) (hB : (3 : ℝ) < B) {Q : Quad V}
    (hQ : Q ∈ goodQuads K H B) {L : Finset (Sym2 V)} (hL : L ⊆ Q.edges) (hc : L.card = 2) :
    ((above H L).card : ℝ) < B - 1 := by
  rcases Q with ⟨⟨a,b⟩,⟨x,y⟩⟩
  obtain ⟨ha,hb,hx,hy⟩ := mem_goodQuads.mp hQ
  have hg := inGraph_of_goodQuad hQ
  have hax : a ≠ x := hg.adj₁₁.ne
  have hay : a ≠ y := hg.adj₁₂.ne
  have hbx : b ≠ x := hg.adj₂₁.ne
  have hby : b ≠ y := hg.adj₂₂.ne
  have hab : a ≠ b := hg.fst_ne
  have hxy : x ≠ y := hg.snd_ne
  have h₁ : ((above H {s(a,x),s(b,x)}).card : ℝ) < B - 1 := by
    simpa only [pairAvailable, Prod.fst, Prod.snd,
      Sym2.eq_swap (a := x) (b := a), Sym2.eq_swap (a := x) (b := b)] using hx.2.2.2
  have h₂ : ((above H {s(a,x),s(a,y)}).card : ℝ) < B - 1 := ha.2.2.2
  have h₃ : ((above H {s(b,x),s(b,y)}).card : ℝ) < B - 1 := hb.2.2.2
  have h₄ : ((above H {s(a,y),s(b,y)}).card : ℝ) < B - 1 := by
    simpa only [pairAvailable, Prod.fst, Prod.snd,
      Sym2.eq_swap (a := y) (b := a), Sym2.eq_swap (a := y) (b := b)] using hy.2.2.2
  have h₅ : ((above H {s(a,x),s(b,y)}).card : ℝ) < B - 1 := by
    have h : ((above H {s(a,x),s(b,y)}).card : ℝ) ≤ 2 := by
      exact_mod_cast zz0j hH hab hay hbx.symm hxy
    linarith only [h,hB]
  have h₆ : ((above H {s(b,x),s(a,y)}).card : ℝ) < B - 1 := by
    have h : ((above H {s(b,x),s(a,y)}).card : ℝ) ≤ 2 := by
      exact_mod_cast zz0j hH hab.symm hby hax.symm hxy
    linarith only [h,hB]
  obtain ⟨e,f,hef,rfl⟩ := Finset.card_eq_two.mp hc
  have he := hL (x := e) (by simp)
  have hf := hL (x := f) (by simp)
  simp only [Quad.edges, Prod.fst, Prod.snd, Finset.mem_insert, Finset.mem_singleton] at he hf
  rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
    first
    | exact (hef rfl).elim
    | assumption
    | rw [Finset.pair_comm]; assumption

theorem insert_degree_le {E L : Finset X} {H : Family X} {B : ℝ}
    (h₀ : ((above H L).card : ℝ) ≤ B)
    (h₁ : L ⊆ E → ((above H L).card : ℝ) < B - 1) :
    ((above (insert E H) L).card : ℝ) ≤ B := by
  classical
  unfold above
  rw [Finset.filter_insert]
  split
  · rename_i h
    have hc : (((insert E (above H L)).card : ℕ) : ℝ) ≤ ((above H L).card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le _ _
    have hp := h₁ h
    exact hc.trans (by linarith only [hp])
  · exact h₀

/-- A C₄ family of the size and codegrees needed for repeated edge compression. -/
theorem exists_family (G : SimpleGraph V) {k : ℝ}
    (hk : 16 ≤ k) (hkn : k ≤ Real.sqrt (Fintype.card V))
    (hm : (G.edgeFinset.card : ℝ) = k * scale (Fintype.card V)) :
    ∃ H : Family (Sym2 V),
      FamilyBound G (k ^ 3 * Real.sqrt (Fintype.card V) / 256)
        (k * Real.sqrt (Fintype.card V)) H ∧
      k ^ 4 * (Fintype.card V : ℝ) ^ 2 / 1048576 ≤ (H.card : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  let u := Real.sqrt n
  let B₁ := k ^ 3 * u / 256
  let B₂ := k * u
  have hk0 : 0 ≤ k := by linarith
  have hu : 16 ≤ u := hk.trans hkn
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hn : u ^ 2 = n := Real.sq_sqrt (by dsimp [n]; positivity)
  have hn0 : 0 < n := by nlinarith only [hn, hu, sq_nonneg (u - 16)]
  have hB₁ : 2 ≤ B₁ := by
    dsimp [B₁]
    have h := mul_le_mul (show (16 : ℝ) ^ 3 ≤ k ^ 3 by gcongr)
      hu (by norm_num : (0 : ℝ) ≤ 16) (pow_nonneg hk0 _)
    norm_num at h
    linarith only [h]
  have hB₂ : 4 ≤ B₂ := by
    dsimp [B₂]
    have h := mul_le_mul hk hu (by norm_num : (0 : ℝ) ≤ 16) hk0
    norm_num at h
    linarith only [h]
  let A := (cycleFamily G ⊥).powerset.filter (FamilyBound G B₁ B₂)
  have hA : A.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact ⟨Finset.empty_subset _, fun _ _ ↦ by simp [above]; linarith only [hB₁],
      fun _ _ _ ↦ by simp [above]; linarith only [hB₂]⟩
  obtain ⟨H,hH,hMax⟩ := Finset.exists_max_image A Finset.card hA
  have hBal := (Finset.mem_filter.mp hH).2
  refine ⟨H,hBal,?_⟩
  by_contra! hSmall
  let U := G.edgeFinset
  let R := U.filter (fun e ↦ B₁ - 1 ≤ ((above H {e}).card : ℝ))
  let E := U.filter (fun e ↦ ((above H {e}).card : ℝ) < B₁ - 1)
  have hEU : E ⊆ U := Finset.filter_subset _ _
  let K := graphOfEdges E
  have hKU : K ≤ G := graphOfEdges_le hEU
  have hKE : K.edgeFinset = E := zz0b hEU
  have hUnif (a : Finset (Sym2 V)) (ha : a ∈ H) := cycleFamily_uniform (hBal.sub ha)
  have hR₁ : ((R.card : ℝ) * (B₁ - 1)) ≤ 4 * (H.card : ℝ) := calc
    _ = ∑ _e ∈ R, (B₁ - 1) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ R, ((above H {e}).card : ℝ) :=
      Finset.sum_le_sum (fun e he ↦ (Finset.mem_filter.mp he).2)
    _ ≤ ∑ e ∈ U, ((above H {e}).card : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
    _ = _ := sum_singleton_degrees H U hUnif
  have hm' : (U.card : ℝ) = k * (n * u) := hm
  have hR₂ : (R.card : ℝ) ≤ (U.card : ℝ) / 2 := by
    have hh : (R.card : ℝ) * (B₁ / 2) ≤ (R.card : ℝ) * (B₁ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hB₁]) (Nat.cast_nonneg _)
    refine le_of_mul_le_mul_right ?_ (show 0 < B₁ / 2 by linarith only [hB₁])
    change (R.card : ℝ) * (B₁ / 2) ≤ ((U.card : ℝ) / 2) * (B₁ / 2)
    refine (hh.trans hR₁).trans ?_
    have he : ((U.card : ℝ) / 2) * (B₁ / 2) = k ^ 4 * n ^ 2 / 1024 := by
      rw [hm']
      dsimp [B₁]
      rw [show k * (n * u) / 2 * (k ^ 3 * u / 256 / 2) = k ^ 4 * n * u ^ 2 / 1024 by ring, hn]
      ring
    rw [he]
    have hnon : 0 ≤ k ^ 4 * n ^ 2 := by positivity
    linarith only [hSmall,hnon]
  have hRE : (R.card : ℝ) + (E.card : ℝ) = (U.card : ℝ) := by
    have heq : E = U.filter (fun e ↦ ¬(B₁ - 1 ≤ ((above H {e}).card : ℝ))) := by
      ext e
      simp only [E, Finset.mem_filter, not_le]
    rw [heq]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) (fun e ↦ B₁ - 1 ≤ ((above H {e}).card : ℝ))
  have hKm : k * scale (Fintype.card V) ≤ 2 * (K.edgeFinset.card : ℝ) := by
    rw [hKE, ← hm]
    linarith only [hR₂,hRE]
  have hbads : ∀ e ∈ K.edgeFinset,
      ((badPartners H e B₂ K.edgeFinset).card : ℝ) ≤ k ^ 2 / 16 := by
    intro e he
    have hKh := hBal.edge e (SimpleGraph.edgeFinset_mono hKU he)
    have hcnt := card_badPartners_mul H e B₂ K.edgeFinset (fun C hC ↦ (hUnif C hC).2)
    have hmul := mul_le_mul_of_nonneg_left (show B₂ / 2 ≤ B₂ - 1 by linarith only [hB₂])
      (Nat.cast_nonneg (α := ℝ) (badPartners H e B₂ K.edgeFinset).card)
    refine le_of_mul_le_mul_right ?_ (show 0 < B₂ / 2 by linarith only [hB₂])
    change ((badPartners H e B₂ K.edgeFinset).card : ℝ) * (B₂ / 2) ≤
      (k ^ 2 / 16) * (B₂ / 2)
    refine (hmul.trans hcnt).trans ?_
    have hpos : 0 ≤ k ^ 3 * u := by positivity
    dsimp [B₂]
    dsimp [B₁] at hKh
    nlinarith only [hKh,hpos]
  have hq : (16 : ℝ) ≤ k ^ 2 := by nlinarith only [hk,sq_nonneg (k - 16)]
  have hq₁ : k ^ 2 / 16 + 1 ≤ k * u / 2 := by
    have hkku := mul_le_mul_of_nonneg_left (show k ≤ u from hkn) hk0
    nlinarith only [hq,hkku]
  have hq₂ : 2 * (k ^ 2 / 16) + 1 ≤ k ^ 2 / 4 := by linarith only [hq]
  let Q := goodQuads K H B₂
  have hQ := goodQuads_card_lower K H B₂ (k ^ 2 / 16) k hk0 hbads hq₁ hq₂ hKm
  have hExist : ∃ q ∈ Q, q.edges ∉ H := by
    by_contra! h
    have hSub : Q.image Quad.edges ⊆ H := by
      intro E he
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
      exact h q hq
    have hCard : (Q.card : ℝ) ≤ 256 * (H.card : ℝ) := by
      exact_mod_cast (Quad.card_le_image_edges Q).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hSub))
    have hpos : 0 < k ^ 4 * n ^ 2 := by positivity
    change k ^ 4 * n ^ 2 / 8 ≤ (Q.card : ℝ) at hQ
    change (H.card : ℝ) < k ^ 4 * n ^ 2 / 1048576 at hSmall
    linarith only [hQ,hCard,hSmall,hpos]
  obtain ⟨q,hq,hqH⟩ := hExist
  have hqK := inGraph_of_goodQuad hq
  have hqG := Quad.zz0o hqK (hqK.edges_subset.trans (SimpleGraph.edgeFinset_mono hKU))
  have hqC : q.edges ∈ cycleFamily G ⊥ := mem_cycleFamily.mpr ⟨q, hqG, by simp [Quad.Light],rfl⟩
  have hsub : insert q.edges H ⊆ cycleFamily G ⊥ :=
    Finset.insert_subset_iff.mpr ⟨hqC,hBal.sub⟩
  have hbal' : FamilyBound G B₁ B₂ (insert q.edges H) := by
    refine ⟨hsub, ?_, ?_⟩
    · intro e he
      apply insert_degree_le (hBal.edge e he)
      intro hne
      have hel := hqK.edges_subset (Finset.singleton_subset_iff.mp hne)
      rw [hKE] at hel
      exact (Finset.mem_filter.mp hel).2
    · intro L hL hc
      exact insert_degree_le (hBal.pair L hL hc)
        (fun hs ↦ goodQuad_pair_bound hBal.sub (by linarith only [hB₂]) hq hs hc)
  have hle := hMax _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hbal'⟩)
  rw [Finset.card_insert_of_notMem hqH] at hle
  omega

end Erdos59C4.Balanced

end

section

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos59C4.DenseCover

open Containers

noncomputable def cost : ℝ := 1025 * (2097152 : ℝ) ^ (7 / 8 : ℝ)

theorem cost_pos : 0 < cost := by unfold cost; positivity

theorem density_le_sqrt {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {k : ℝ} (hm : (G.edgeFinset.card : ℝ) = k * scale n) : k ≤ Real.sqrt n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : 0 < scale n := by unfold scale; positivity
  have hE : (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast G.card_edgeFinset_le_card_choose_two.trans (by simpa using Nat.choose_le_pow n 2)
  have hT : (n : ℝ) ^ 2 = Real.sqrt n * scale n := by
    unfold scale
    linear_combination -(n : ℝ) * Real.sq_sqrt hn'.le
  exact le_of_mul_le_mul_right (hm ▸ hT ▸ hE) ht

theorem card_removed_le {V : Type*} [DecidableEq V] {U C : Finset V} {H : Family V}
    (hU : ∀ E ∈ H, E ⊆ U) {B : ℝ}
    (hB : ∀ e ∈ U, ((above H {e}).card : ℝ) ≤ B) :
    (H.card : ℝ) - ((restriction H C).card : ℝ) ≤ (U \ C).card * B := by
  classical
  let R := H.filter (fun E ↦ ¬E ⊆ C)
  have hsum : ((restriction H C).card : ℝ) + (R.card : ℝ) = (H.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := H) (fun E ↦ E ⊆ C)
  have hsub : R ⊆ (U \ C).biUnion (fun e ↦ above H {e}) := by
    intro E hE
    obtain ⟨hEH,hEC⟩ := Finset.mem_filter.mp hE
    change ¬(∀ ⦃e : V⦄, e ∈ E → e ∈ C) at hEC
    push Not at hEC
    obtain ⟨e,he,h⟩ := hEC
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨hU E hEH he,h⟩,
      mem_above.mpr ⟨hEH,Finset.singleton_subset_iff.mpr he⟩⟩
  calc
    _ = (R.card : ℝ) := by linarith only [hsum]
    _ ≤ (((U \ C).biUnion (fun e ↦ above H {e})).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ e ∈ U \ C, ((above H {e}).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ U \ C, B := Finset.sum_le_sum (fun e he ↦ hB e (Finset.mem_sdiff.mp he).1)
    _ = _ := by simp

theorem one_step {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) {k : ℝ}
    (hk : 33554432 ≤ k) (hm : (G.edgeFinset.card : ℝ) = k * scale n) :
    ∃ C : Finset (SimpleGraph (Fin n)),
      (C.card : ℝ) ≤ Real.exp (cost * scale n * k ^ (-(1 / 6) : ℝ)) ∧
      (∀ K ∈ C, K ≤ G ∧ (K.edgeFinset.card : ℝ) ≤ (8191 / 8192 : ℝ) * (G.edgeFinset.card : ℝ)) ∧
      ∀ I ≤ G, (cycleGraph 4).Free I → ∃ K ∈ C, I ≤ K := by
  let U := G.edgeFinset
  let u := Real.sqrt (n : ℝ)
  let p := 2097152 * k ^ (-(4 / 3) : ℝ)
  let D := k ^ 3 * u / 2097152
  have hk' : 0 < k := by linarith
  have h₁ : 1 ≤ k := by linarith
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu : 0 < u := Real.sqrt_pos.2 hn'
  have hkn : k ≤ u := density_le_sqrt hn G hm
  have hp : 0 < p := by dsimp [p]; positivity
  have hp' : p ≤ threshold 4 := by
    calc
      _ ≤ 2097152 * k ^ (-1 : ℝ) := by
        dsimp [p]
        gcongr
        norm_num
      _ = 2097152 / k := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ _ := by
        unfold threshold
        norm_num
        apply (div_le_iff₀ hk').2
        linarith only [hk]
  have hp₁ : p ≤ 1 := hp'.trans (by norm_num [threshold])
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨H,hH,hM⟩ := Balanced.exists_family G (by linarith only [hk]) (by simpa using hkn)
    (by simpa using hm)
  have hUnif (E : Finset (Sym2 (Fin n))) (hE : E ∈ H) : E ⊆ U ∧ E.card = 4 :=
    cycleFamily_uniform (hH.sub hE)
  have hDp : k * u ≤ D * p := by
    have heq : D * p = k ^ (5 / 3 : ℝ) * u := by
      dsimp [D,p]
      calc
        _ = (k ^ 3 * k ^ (-(4 / 3) : ℝ)) * u := by ring
        _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hk']
          norm_num
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ hu.le
    conv_lhs => rw [← Real.rpow_one k]
    apply Real.rpow_le_rpow_of_exponent_le h₁
    norm_num
  have hDp₃ : (4096 : ℝ) ≤ D * p ^ 3 := by
    have hexp : (k ^ (-(4 / 3) : ℝ)) ^ (3 : ℕ) = k ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk'.le]
      norm_num
    have heq : D * p ^ 3 = (2097152 : ℝ) ^ 2 * (u / k) := by
      dsimp [D,p]
      rw [mul_pow, hexp]
      calc
        _ = (2097152 : ℝ) ^ 2 * (k ^ 3 * k ^ (-4 : ℝ)) * u := by ring
        _ = _ := by
          rw [← Real.rpow_natCast k 3, ← Real.rpow_add hk']
          norm_num [Real.rpow_neg_one]
          ring
    rw [heq]
    have huv : 1 ≤ u / k := (one_le_div hk').2 hkn
    norm_num
    linarith only [huv]
  have hCode (L : Finset (Sym2 (Fin n))) (hLU : L ⊆ U) (h₂ : 2 ≤ L.card) (h₄ : L.card ≤ 4) :
      ((above H L).card : ℝ) ≤ D * p ^ (L.card - 1) := by
    by_cases hL : L.card = 2
    · rw [hL]
      norm_num
      exact (hH.pair L hLU hL).trans (by simpa only [Fintype.card_fin] using hDp)
    · have h₃ : 3 ≤ L.card := by omega
      have hc : ((above H L).card : ℝ) ≤ 4096 := by
        exact_mod_cast cycleFamily_codegree_large hH.sub h₃ h₄
      exact hc.trans (hDp₃.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hp.le hp₁ (by omega)) hD.le))
  obtain ⟨A,hA,hR,hCover⟩ := Containers.cover hp hp' (by decide : 0 < (4 : ℕ)) hD.le hUnif hCode
  refine ⟨A.image graphOfEdges, ?_, ?_, ?_⟩
  · have hcard : ((A.image graphOfEdges).card : ℝ) ≤ ((fingerprints p 4 U).card : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans hA
    refine hcard.trans ((fingerprints_bound hp hp₁ 4 U).trans_eq ?_)
    congr 1
    have hexp : p ^ (7 / 8 : ℝ) = (2097152 : ℝ) ^ (7 / 8 : ℝ) * k ^ (-(7 / 6) : ℝ) := by
      dsimp [p]
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hk'.le _), ← Real.rpow_mul hk'.le]
      norm_num
    rw [hexp]
    change (U.card : ℝ) = _ at hm
    rw [hm]
    unfold cost
    have he : k * k ^ (-(7 / 6) : ℝ) = k ^ (-(1 / 6) : ℝ) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one k]
      rw [← Real.rpow_add hk']
      norm_num
    linear_combination (1025 * (2097152 : ℝ) ^ (7 / 8 : ℝ) * scale n) * he
  · intro K hK
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨hCU,hRestr⟩ := hR C hC
    refine ⟨graphOfEdges_le hCU, ?_⟩
    rw [zz0b hCU]
    have hB : ∀ e ∈ U, ((above H {e}).card : ℝ) ≤ k ^ 3 * u / 256 := by
      simpa only [Fintype.card_fin] using hH.edge
    have hrem := card_removed_le (fun a ha ↦ (hUnif a ha).1) hB (C := C)
    let B := k ^ 3 * u / 256
    change (H.card : ℝ) - ((restriction H C).card : ℝ) ≤ ((U \ C).card : ℝ) * B at hrem
    have hB' : 0 < B := by dsimp [B]; positivity
    have hR : ((U.card : ℝ) / 8192) ≤ ((U \ C).card : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hB'
      have he : (U.card : ℝ) / 8192 * B + D * (U.card : ℝ) =
          k ^ 4 * (n : ℝ) ^ 2 / 1048576 := by
        change (U.card : ℝ) = k * scale n at hm
        rw [hm]
        dsimp [B,D,scale]
        rw [show k * ((n : ℝ) * u) / 8192 * (k ^ 3 * u / 256) +
            k ^ 3 * u / 2097152 * (k * ((n : ℝ) * u)) =
              k ^ 4 * (n : ℝ) * u ^ 2 / 1048576 by ring, Real.sq_sqrt hn'.le]
        ring
      simp only [Fintype.card_fin] at hM
      linarith only [he,hM,hRestr,hrem]
    have hsd : ((U \ C).card : ℝ) + (C.card : ℝ) = (U.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hCU
    change (C.card : ℝ) ≤ (8191 / 8192 : ℝ) * (U.card : ℝ)
    linarith only [hsd,hR]
  · intro I hIG hI
    have hsub := SimpleGraph.edgeFinset_mono hIG
    obtain ⟨C,hC,hIC⟩ := hCover I.edgeFinset hsub
      (fun E hE ↦ independent_cycleFamily hI E (hH.sub hE))
    exact ⟨graphOfEdges C,Finset.mem_image_of_mem _ hC,graphOfEdges_covers (hR C hC).1 hIC⟩

noncomputable def inversePower (k : ℝ) : ℝ := k ^ (-(1 / 6) : ℝ)

theorem inversePower_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    inversePower y ≤ inversePower x :=
  Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)

noncomputable def decayGain : ℝ := inversePower (8191 / 8192) - 1

theorem decayGain_pos : 0 < decayGain := by
  unfold decayGain
  apply sub_pos.mpr
  simpa [inversePower] using (Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 8191 / 8192)
    (by norm_num : (8191 / 8192 : ℝ) < 1) (by norm_num : (-(1 / 6) : ℝ) < 0))

noncomputable def budgetFactor : ℝ := cost + cost / decayGain

theorem cost_le_budgetFactor : cost ≤ budgetFactor :=
  le_add_of_nonneg_right (div_nonneg cost_pos.le decayGain_pos.le)

theorem cost_le_budgetFactor_mul : cost ≤ budgetFactor * decayGain := by
  unfold budgetFactor
  rw [add_mul, div_mul_cancel₀ _ decayGain_pos.ne']
  exact le_add_of_nonneg_left (mul_nonneg cost_pos.le decayGain_pos.le)

noncomputable def budget (n : ℕ) (L k : ℝ) : ℝ :=
  if k ≤ L then 0 else budgetFactor * scale n * (2 * inversePower L - inversePower k)

theorem step_cost_add_budget_le {n : ℕ} {L k j : ℝ} (hL : 0 < L) (hk : L < k)
    (hj : j ≤ (8191 / 8192 : ℝ) * k) :
    cost * scale n * inversePower k + budget n L j ≤ budget n L k := by
  have hA : 0 ≤ budgetFactor := cost_pos.le.trans cost_le_budgetFactor
  have hk' : 0 < k := hL.trans hk
  have hnk := zz0f n
  have hp := Real.rpow_nonneg hk'.le (-(1 / 6))
  change 0 ≤ inversePower k at hp
  simp only [budget, if_neg hk.not_ge]
  by_cases h : j ≤ L
  · rw [if_pos h, add_zero]
    have hPow := inversePower_antitone hL hk.le
    calc
      _ ≤ budgetFactor * scale n * inversePower k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost_le_budgetFactor hnk) hp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hPow]) (mul_nonneg hA hnk)
  · have hjp : 0 < j := hL.trans (lt_of_not_ge h)
    have hPow : (1 + decayGain) * inversePower k ≤ inversePower j := by
      unfold decayGain
      have heq : (1 : ℝ) + (inversePower (8191 / 8192) - 1) = inversePower (8191 / 8192) := by ring
      rw [heq, ← show inversePower ((8191 / 8192 : ℝ) * k) =
          inversePower (8191 / 8192) * inversePower k from Real.mul_rpow (by norm_num) hk'.le]
      exact inversePower_antitone hjp hj
    rw [if_neg h]
    have hmul := mul_le_mul_of_nonneg_left hPow (mul_nonneg hA hnk)
    have hC := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cost_le_budgetFactor_mul hnk) hp
    linarith only [hmul,hC]

theorem budget_le {n : ℕ} {L k : ℝ} (hL : 0 < L) :
    budget n L k ≤ 2 * budgetFactor * scale n * inversePower L := by
  have hA := cost_pos.le.trans cost_le_budgetFactor
  have hL' : 0 ≤ inversePower L := Real.rpow_nonneg hL.le _
  unfold budget
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) (zz0f n)) hL'
  · rename_i h
    have hk' : 0 < k := hL.trans (lt_of_not_ge h)
    have hp : 0 ≤ inversePower k := Real.rpow_nonneg hk'.le _
    have ht := mul_nonneg hA (zz0f n)
    have hm := mul_nonneg ht hp
    linarith only [hm]

noncomputable def density {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  (G.edgeFinset.card : ℝ) / scale n

set_option maxHeartbeats 700000 in
theorem cover_inside {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 33554432 ≤ L)
    (G : SimpleGraph (Fin n)) :
    ∃ C : Finset (SimpleGraph (Fin n)),
      (C.card : ℝ) ≤ Real.exp (budget n L (density G)) ∧
      (∀ K ∈ C, K ≤ G ∧ (K.edgeFinset.card : ℝ) ≤ L * scale n) ∧
      ∀ I ≤ G, (cycleGraph 4).Free I → ∃ K ∈ C, I ≤ K := by
  have ht : 0 < scale n := by unfold scale; have : 0 < (n : ℝ) := Nat.cast_pos.mpr hn; positivity
  have hL' : 0 < L := by linarith only [hL]
  induction heq : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    let k := density G
    have hm : (G.edgeFinset.card : ℝ) = k * scale n := by
      dsimp [k,density]
      rw [div_mul_cancel₀ _ ht.ne']
    by_cases hlow : k ≤ L
    · refine ⟨{G}, ?_, ?_, fun I hIG _ ↦ ⟨G,by simp,hIG⟩⟩
      · change (({G} : Finset (SimpleGraph (Fin n))).card : ℝ) ≤ Real.exp (budget n L k)
        simp [budget, hlow]
      · intro K hK
        obtain rfl := Finset.mem_singleton.mp hK
        exact ⟨le_rfl, by rw [hm]; exact mul_le_mul_of_nonneg_right hlow ht.le⟩
    · have hk : L < k := lt_of_not_ge hlow
      have hk' : 0 < k := hL'.trans hk
      obtain ⟨A,hAc,hAs,hA⟩ := one_step hn G (hL.trans hk.le) hm
      have hchildren (K : SimpleGraph (Fin n)) (hK : K ∈ A) :
          ∃ C : Finset (SimpleGraph (Fin n)),
            (C.card : ℝ) ≤ Real.exp (budget n L (density K)) ∧
            (∀ J ∈ C, J ≤ K ∧ (J.edgeFinset.card : ℝ) ≤ L * scale n) ∧
            ∀ I ≤ K, (cycleGraph 4).Free I → ∃ J ∈ C, I ≤ J := by
        have hC : (K.edgeFinset.card : ℝ) < (G.edgeFinset.card : ℝ) := by
          refine (hAs K hK).2.trans_lt ?_
          exact mul_lt_of_lt_one_left (by rw [hm]; positivity) (by norm_num)
        have hlt : K.edgeFinset.card < m := by rw [← heq]; exact_mod_cast hC
        exact ih K.edgeFinset.card hlt K rfl
      let F (K : SimpleGraph (Fin n)) : Finset (SimpleGraph (Fin n)) :=
        if hK : K ∈ A then Classical.choose (hchildren K hK) else ∅
      have hF (K : SimpleGraph (Fin n)) (hK : K ∈ A) :
          ((F K).card : ℝ) ≤ Real.exp (budget n L (density K)) ∧
          (∀ J ∈ F K, J ≤ K ∧ (J.edgeFinset.card : ℝ) ≤ L * scale n) ∧
          ∀ I ≤ K, (cycleGraph 4).Free I → ∃ J ∈ F K, I ≤ J := by
        simpa only [F,dif_pos hK] using Classical.choose_spec (hchildren K hK)
      let R := budget n L k - cost * scale n * inversePower k
      have hF' (K : SimpleGraph (Fin n)) (hK : K ∈ A) :
          ((F K).card : ℝ) ≤ Real.exp R := by
        refine (hF K hK).1.trans (Real.exp_le_exp.mpr ?_)
        have hD : density K ≤ (8191 / 8192 : ℝ) * k := by
          unfold density
          apply (div_le_iff₀ ht).mpr
          calc
            _ ≤ (8191 / 8192 : ℝ) * (G.edgeFinset.card : ℝ) := (hAs K hK).2
            _ = _ := by rw [hm]; ring
        have hstep := step_cost_add_budget_le (n := n) hL' hk hD
        dsimp [R]
        linarith only [hstep]
      refine ⟨A.biUnion F, ?_, ?_, ?_⟩
      · calc
          _ ≤ ∑ K ∈ A, ((F K).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _K ∈ A, Real.exp R := Finset.sum_le_sum hF'
          _ = (A.card : ℝ) * Real.exp R := by simp
          _ ≤ Real.exp (cost * scale n * inversePower k) * Real.exp R :=
            mul_le_mul_of_nonneg_right hAc (Real.exp_nonneg _)
          _ = _ := by
            rw [← Real.exp_add]
            congr 1
            dsimp [R]
            ring
      · intro J hJ
        obtain ⟨K,hK,hJ⟩ := Finset.mem_biUnion.mp hJ
        obtain ⟨hJK,hJc⟩ := (hF K hK).2.1 J hJ
        exact ⟨hJK.trans (hAs K hK).1,hJc⟩
      · intro I hIG hI
        obtain ⟨K,hK,hIK⟩ := hA I hIG hI
        obtain ⟨J,hJ,hIJ⟩ := (hF K hK).2.2 I hIK hI
        exact ⟨J,Finset.mem_biUnion.mpr ⟨K,hK,hJ⟩,hIJ⟩

theorem global {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ∃ C : Finset (SimpleGraph (Fin n)),
      (C.card : ℝ) ≤ (2 : ℝ) ^ (η * scale n) ∧
      (∀ G ∈ C, (G.edgeFinset.card : ℝ) ≤ L * scale n) ∧
      ∀ I : SimpleGraph (Fin n), (cycleGraph 4).Free I → ∃ G ∈ C, I ≤ G := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlim : Tendsto (fun L ↦ 2 * budgetFactor * inversePower L) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    simpa only [inversePower, mul_zero] using h.const_mul (2 * budgetFactor)
  obtain ⟨L,hL,hSmall⟩ := ((eventually_ge_atTop (33554432 : ℝ)).and
    (hlim.eventually (eventually_lt_nhds (mul_pos hη hlog)))).exists
  have hLp : 0 < L := by linarith only [hL]
  refine ⟨L,hLp,?_⟩
  intro n
  by_cases hn : 0 < n
  · obtain ⟨C,hC,hsize,hcover⟩ := cover_inside hn hL (⊤ : SimpleGraph (Fin n))
    refine ⟨C,hC.trans ?_,fun G hG ↦ (hsize G hG).2,fun I hI ↦ hcover I le_top hI⟩
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    have hB := budget_le (n := n) (k := density (⊤ : SimpleGraph (Fin n))) hLp
    calc
      _ ≤ 2 * budgetFactor * scale n * inversePower L := hB
      _ = (2 * budgetFactor * inversePower L) * scale n := by ring
      _ ≤ (η * Real.log 2) * scale n := mul_le_mul_of_nonneg_right hSmall.le (zz0f n)
      _ = _ := by ring
  · have hzero : n = 0 := by omega
    subst n
    refine ⟨{⊤},by simp [scale],?_,fun I _ ↦ ⟨⊤,by simp,le_top⟩⟩
    intro G hG
    rw [Finset.mem_singleton.mp hG]
    have ht : (⊤ : SimpleGraph (Fin 0)) = ⊥ := Subsingleton.elim _ _
    simp [ht,scale]

end Erdos59C4.DenseCover

end

section

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos59C4.SparseCleaning

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem free_subgraph {G I : SimpleGraph V} (h : (cycleGraph 4).Free G) (hle : I ≤ G) :
    (cycleGraph 4).Free I :=
  fun hi ↦ h (hi.trans (SimpleGraph.IsContained.of_le hle))

theorem ncard_freeIn_le_pow (G : SimpleGraph V) :
    (freeIn G).ncard ≤ 2 ^ G.edgeFinset.card := by
  have h : (freeIn G).ncard ≤ (↑G.edgeFinset.powerset : Set (Finset (Sym2 V))).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun I : SimpleGraph V ↦ I.edgeFinset)
    · intro I hI
      exact Finset.mem_powerset.mpr (SimpleGraph.edgeFinset_mono hI.1)
    · intro I _ J _ he
      exact SimpleGraph.edgeFinset_inj.mp he
  simpa only [Set.ncard_coe_finset, Finset.card_powerset] using h

theorem ncard_freeIn_sup_le (G K : SimpleGraph V) :
    (freeIn (G ⊔ K)).ncard ≤ (freeIn G).ncard * (freeIn K).ncard := by
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn (fun I : SimpleGraph V ↦ (I ⊓ G, I ⊓ K))
  · intro I hI
    exact ⟨⟨inf_le_right, free_subgraph hI.2 inf_le_left⟩,
      ⟨inf_le_right, free_subgraph hI.2 inf_le_left⟩⟩
  · intro I hI J hJ he
    have hi : (I ⊓ G) ⊔ (I ⊓ K) = I := by rw [← inf_sup_left, inf_eq_left.mpr hI.1]
    have hj : (J ⊓ G) ⊔ (J ⊓ K) = J := by rw [← inf_sup_left, inf_eq_left.mpr hJ.1]
    exact hi.symm.trans ((congrArg (fun p : SimpleGraph V × SimpleGraph V ↦ p.1 ⊔ p.2) he).trans hj)

theorem ncard_freeIn_split (G : SimpleGraph V) {K : SimpleGraph V} (hK : K ≤ G) :
    ((freeIn G).ncard : ℝ) ≤ ((freeIn K).ncard : ℝ) * ((freeIn (G \ K)).ncard : ℝ) := by
  have heq : K ⊔ (G \ K) = G := by
    rw [sup_comm, sdiff_sup_self, sup_eq_left.mpr hK]
  exact_mod_cast heq ▸ ncard_freeIn_sup_le K (G \ K)

def supportedIn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃a b⦄, G.Adj a b → a ∈ S ∧ b ∈ S

def meets (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃a b⦄, G.Adj a b → a ∈ S ∨ b ∈ S

theorem ncard_freeIn_supported {G : SimpleGraph V} {S : Finset V} (hS : supportedIn G S) :
    (freeIn G).ncard ≤ Erdos59.numFree (cycleGraph 4) S.card := by
  let e : Fin S.card ↪ V := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hR (a : V) (ha : a ∈ S) : ∃ i, e i = a := by
    exact ⟨S.equivFin ⟨a,ha⟩, by simp [e, Function.Embedding.trans_apply]⟩
  unfold Erdos59.numFree
  apply Set.ncard_le_ncard_of_injOn (fun I : SimpleGraph V ↦ I.comap e)
  · intro I hI
    apply zz0a
    intro a b x y hab ha hb ha' hb'
    exact e.injective (zz02 hI.2
      (fun hh ↦ hab (e.injective hh)) ha hb ha' hb')
  · intro I hI J hJ he
    have one {I' J' : SimpleGraph V} (hi : I' ≤ G) (he' : I'.comap e = J'.comap e) : I' ≤ J' := by
      intro a b hab
      obtain ⟨ha,hb⟩ := hS (hi hab)
      obtain ⟨i,rfl⟩ := hR a ha
      obtain ⟨j,rfl⟩ := hR b hb
      change (I'.comap e).Adj i j at hab
      rw [he'] at hab
      exact hab
    exact le_antisymm (one hI.1 he) (one hJ.1 he.symm)

def incident (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ S ∨ b ∈ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

theorem incident_le (G : SimpleGraph V) (S : Finset V) : incident G S ≤ G :=
  fun _ _ h ↦ h.1

def between (G : SimpleGraph V) (S T : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ S ∧ b ∈ T ∨ a ∈ T ∧ b ∈ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim
    (fun hh ↦ Or.inr ⟨hh.2,hh.1⟩) (fun hh ↦ Or.inl ⟨hh.2,hh.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

theorem between_le (G : SimpleGraph V) (S T : Finset V) : between G S T ≤ G :=
  fun _ _ h ↦ h.1

theorem between_meets (G : SimpleGraph V) (S T : Finset V) : meets (between G S T) S :=
  fun _ _ h ↦ h.2.elim (fun hh ↦ Or.inl hh.1) (fun hh ↦ Or.inr hh.2)

theorem between_supported (G : SimpleGraph V) (S T : Finset V) :
    supportedIn (between G S T) (S ∪ T) := by
  intro a b h
  rcases h.2 with h | h
  · exact ⟨Finset.mem_union_left _ h.1,Finset.mem_union_right _ h.2⟩
  · exact ⟨Finset.mem_union_right _ h.1,Finset.mem_union_left _ h.2⟩

def Coarse (C : ℝ) : Prop :=
  ∀ n : ℕ, (Erdos59.numFree (cycleGraph 4) n : ℝ) ≤ (2 : ℝ) ^ (C * scale n)

theorem charge_supported {C : ℝ} (hC : 0 ≤ C) (hcoarse : Coarse C) (G : SimpleGraph V)
    {S : Finset V} (hS : supportedIn G S) {s : ℕ} (hcard : S.card ≤ 2 * s) :
    ((freeIn G).ncard : ℝ) ≤ (2 : ℝ) ^ (3 * C * (s : ℝ) * Real.sqrt s) := by
  have hs : (S.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hcard
  have hroot : Real.sqrt (S.card : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt s := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
    nlinarith only [hs, Nat.cast_nonneg (α := ℝ) s]
  have hp := mul_le_mul hs hroot (Real.sqrt_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))
  refine (show ((freeIn G).ncard : ℝ) ≤ (Erdos59.numFree (cycleGraph 4) S.card : ℝ) by
    exact_mod_cast ncard_freeIn_supported hS).trans ((hcoarse S.card).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold scale
  exact (mul_le_mul_of_nonneg_left hp hC).trans_eq (by ring)

set_option maxHeartbeats 500000 in
theorem vertex_cover_cost {C : ℝ} (hC : 0 ≤ C) (hcoarse : Coarse C)
    (G : SimpleGraph V) (S U : Finset V) (hSU : Disjoint S U)
    (hSup : supportedIn G (S ∪ U)) (hMeet : meets G S) :
    ((freeIn G).ncard : ℝ) ≤ (2 : ℝ) ^ (3 * C * ((U.card : ℝ) + S.card) * Real.sqrt S.card) := by
  by_cases hs : S.Nonempty
  · let s := S.card
    have hs' : 0 < s := Finset.card_pos.mpr hs
    induction heq : U.card using Nat.strong_induction_on generalizing U G with
    | _ j ih =>
      by_cases hj : U.card ≤ s
      · have hle : (S ∪ U).card ≤ 2 * s := by
          have hc := Finset.card_union_le S U
          omega
        refine (charge_supported hC hcoarse G hSup hle).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        rw [← heq]
        have hd : (s : ℝ) ≤ (U.card : ℝ) + S.card := by
          dsimp [s]
          linarith only [Nat.cast_nonneg (α := ℝ) U.card]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (Real.sqrt_nonneg _)
      · have hgt : s < U.card := lt_of_not_ge hj
        obtain ⟨T,hTU,hTs⟩ := Finset.exists_subset_card_eq (s := U) hgt.le
        let K := incident G T
        let J := G \ K
        have hTsup : supportedIn K (S ∪ T) := by
          intro a b hab
          obtain ⟨hG,hT⟩ := hab
          have hSa := hMeet hG
          have hsT : Disjoint S T := hSU.mono_right hTU
          have hNo (v : V) (hv : v ∈ T) : v ∉ S := fun h ↦ Finset.disjoint_left.mp hsT h hv
          grind [Finset.mem_union]
        have hK := charge_supported hC hcoarse K hTsup
          (show (S ∪ T).card ≤ 2 * s by have h := Finset.card_union_le S T; omega)
        have hJsup : supportedIn J (S ∪ (U \ T)) := by
          intro a b hab
          obtain ⟨hG,hnot⟩ := hab
          obtain ⟨ha,hb⟩ := hSup hG
          have hno : a ∉ T ∧ b ∉ T := ⟨fun h ↦ hnot ⟨hG,Or.inl h⟩,fun h ↦ hnot ⟨hG,Or.inr h⟩⟩
          simpa only [Finset.mem_union, Finset.mem_sdiff] using
            (show (a ∈ S ∨ a ∈ U ∧ a ∉ T) ∧ (b ∈ S ∨ b ∈ U ∧ b ∉ T) by
              simp only [Finset.mem_union] at ha hb
              tauto)
        have hun : (U \ T).card + s = U.card := by
          rw [← hTs, Finset.card_sdiff_add_card_eq_card hTU]
        have hlt : (U \ T).card < j := by omega
        have hJ := ih _ hlt J (U \ T) (hSU.mono_right Finset.sdiff_subset)
          hJsup (fun _ _ h ↦ hMeet h.1) rfl
        have hsum : ((U \ T).card : ℝ) + (s : ℝ) = (U.card : ℝ) := by exact_mod_cast hun
        calc
          _ ≤ ((freeIn K).ncard : ℝ) * ((freeIn J).ncard : ℝ) := ncard_freeIn_split G (incident_le _ _)
          _ ≤ (2 : ℝ) ^ (3 * C * (s : ℝ) * Real.sqrt s) *
              (2 : ℝ) ^ (3 * C * (((U \ T).card : ℝ) + (S.card : ℝ)) * Real.sqrt S.card) :=
            mul_le_mul hK hJ (Nat.cast_nonneg _) (by positivity)
          _ = _ := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
            rw [← heq]
            dsimp [s] at hsum ⊢
            linear_combination (3 * C * Real.sqrt (s : ℝ)) * hsum
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hG : G = ⊥ := by
      apply le_bot_iff.mp
      intro a b hab
      have h := hMeet hab
      simp [he] at h
    rw [hG,he]
    simpa using (show ((freeIn (⊥ : SimpleGraph V)).ncard : ℝ) ≤ 1 by
      exact_mod_cast (ncard_freeIn_le_pow (⊥ : SimpleGraph V)).trans_eq (by simp))

theorem incident_cost {C : ℝ} (hC : 0 ≤ C) (hcoarse : Coarse C)
    (G : SimpleGraph V) (S : Finset V) :
    ((freeIn (incident G S)).ncard : ℝ) ≤
      (2 : ℝ) ^ (3 * C * (Fintype.card V : ℝ) * Real.sqrt S.card) := by
  let U := Finset.univ \ S
  have hdis : Disjoint S U := Finset.disjoint_left.mpr (fun v hv hU ↦ (Finset.mem_sdiff.mp hU).2 hv)
  have hsup : S ∪ U = Finset.univ := by simp [U,Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have h := vertex_cover_cost hC hcoarse (incident G S) S U hdis
    (fun a b _ ↦ by simp [hsup]) (fun _ _ hab ↦ hab.2)
  have he : (U.card : ℝ) + (S.card : ℝ) = (Fintype.card V : ℝ) := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at hh
    exact_mod_cast hh
  rwa [he] at h

theorem between_cost {C : ℝ} (hC : 0 ≤ C) (hcoarse : Coarse C)
    (G : SimpleGraph V) (S T : Finset V) :
    ((freeIn (between G S T)).ncard : ℝ) ≤
      (2 : ℝ) ^ (3 * C * ((S.card : ℝ) + T.card) * Real.sqrt S.card) := by
  let U := T \ S
  have hdis : Disjoint S U := Finset.disjoint_left.mpr (fun v hv hU ↦ (Finset.mem_sdiff.mp hU).2 hv)
  have he : S ∪ U = S ∪ T := by
    ext v
    simp [U, Finset.mem_union]
  have h := vertex_cover_cost hC hcoarse (between G S T) S U hdis
    (he.symm ▸ between_supported G S T) (between_meets G S T)
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hc : (U.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hst : (U.card : ℝ) + S.card ≤ (S.card : ℝ) + T.card := by linarith only [hc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by positivity)) (Real.sqrt_nonneg _)

theorem degree_cast_mono {G K : SimpleGraph V} (h : K ≤ G) (a : V) :
    (K.degree a : ℝ) ≤ (G.degree a : ℝ) :=
  Nat.cast_le.mpr (SimpleGraph.degree_le_of_le h)

theorem prune_high_degree {n : ℕ} (hn : 0 < n) {C c η : ℝ}
    (hC : 0 ≤ C) (hcoarse : Coarse C) (hc : 0 ≤ c) {t : ℕ} (ht : 0 < t)
    (hη : 3 * C * (Real.sqrt (2 * c) / Real.sqrt t) ≤ η)
    (G : SimpleGraph (Fin n)) (hG : (G.edgeFinset.card : ℝ) ≤ c * scale n) :
    ∃ K ≤ G, (∀ a, (K.degree a : ℝ) ≤ (t : ℝ) * Real.sqrt n) ∧
      ((freeIn G).ncard : ℝ) ≤ (2 : ℝ) ^ (η * scale n) * ((freeIn K).ncard : ℝ) := by
  let S := (Finset.univ : Finset (Fin n)).filter (fun a ↦ (t : ℝ) * Real.sqrt n < (G.degree a : ℝ))
  let J := incident G S
  let K := G \ J
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbound : (S.card : ℝ) ≤ (2 * c / (t : ℝ)) * (n : ℝ) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (t : ℝ) * Real.sqrt n by positivity)
    calc
      _ = ∑ _a ∈ S, (t : ℝ) * Real.sqrt n := by simp [Finset.sum_const]
      _ ≤ ∑ a ∈ S, (G.degree a : ℝ) := Finset.sum_le_sum (fun _ ha ↦ (Finset.mem_filter.mp ha).2.le)
      _ ≤ ∑ a : Fin n, (G.degree a : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
      _ ≤ 2 * (c * scale n) := mul_le_mul_of_nonneg_left hG (by norm_num)
      _ = _ := by unfold scale; field_simp
  have hroot : Real.sqrt (S.card : ℝ) ≤ (Real.sqrt (2 * c) / Real.sqrt t) * Real.sqrt n := by
    refine (Real.sqrt_le_sqrt hbound).trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * c / (t : ℝ)), Real.sqrt_div (by positivity : 0 ≤ 2 * c)]
  have hCost := incident_cost hC hcoarse G S
  simp only [Fintype.card_fin] at hCost
  have hJ : ((freeIn J).ncard : ℝ) ≤ (2 : ℝ) ^ (η * scale n) := by
    refine hCost.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    calc
      _ ≤ 3 * C * (n : ℝ) * ((Real.sqrt (2 * c) / Real.sqrt t) * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = (3 * C * (Real.sqrt (2 * c) / Real.sqrt t)) * scale n := by unfold scale; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hη (zz0f n)
  refine ⟨K,sdiff_le,?_,(ncard_freeIn_split G (incident_le _ _)).trans
    (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg _))⟩
  intro a
  by_cases ha : a ∈ S
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    simp [K,J,SimpleGraph.sdiff_adj,incident,ha]
    positivity
  · have hD : (G.degree a : ℝ) ≤ (t : ℝ) * Real.sqrt n := by
      simpa [S,not_lt] using ha
    exact (degree_cast_mono (show K ≤ G from sdiff_le) a).trans hD

noncomputable def codegree (G : SimpleGraph V) (a b : V) : ℕ :=
  (G.commonNeighbors a b).toFinset.card

theorem codegree_comm (G : SimpleGraph V) (a b : V) : codegree G a b = codegree G b a := by
  have he : (G.commonNeighbors a b).toFinset = (G.commonNeighbors b a).toFinset := by
    ext v
    rw [Set.mem_toFinset, Set.mem_toFinset]
    simp [SimpleGraph.commonNeighbors, and_comm]
  simp only [codegree, he]

noncomputable def heavyDiagonal (G : SimpleGraph V) (d : ℝ) : SimpleGraph V where
  Adj a b := a ≠ b ∧ d ≤ (codegree G a b : ℝ)
  symm := ⟨fun a b h ↦ ⟨h.1.symm, codegree_comm G a b ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem heavy_complement {G : SimpleGraph V} {d : ℝ} {a b : V} (hab : a ≠ b)
    (h : ¬(heavyDiagonal G d).Adj a b) : (codegree G a b : ℝ) ≤ d :=
  le_of_lt (lt_of_not_ge (fun hc ↦ h ⟨hab,hc⟩))

noncomputable def heavyCost (C θ : ℝ) (t r : ℕ) : ℝ :=
  12 * C * (t : ℝ) / (θ * Real.sqrt r)

theorem heavy_step {n : ℕ} (hn : 0 < n) {C θ : ℝ} (hC : 0 ≤ C) (hcoarse : Coarse C)
    (hθ : 0 < θ) {t r : ℕ} (hr : 0 < r)
    (hrn : (r : ℝ) ≤ (t : ℝ) * Real.sqrt n) (G : SimpleGraph (Fin n))
    (hdeg : ∀ a, (G.degree a : ℝ) ≤ (t : ℝ) * Real.sqrt n) (a : Fin n)
    (ha : r < (heavyDiagonal G (θ * Real.sqrt n)).degree a) :
    ∃ J ≤ G, 0 < J.edgeFinset.card ∧
      ((freeIn J).ncard : ℝ) ≤ (2 : ℝ) ^ (heavyCost C θ t r * (J.edgeFinset.card : ℝ)) := by
  let D := heavyDiagonal G (θ * Real.sqrt n)
  have hsub : r ≤ (D.neighborFinset a).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact ha.le
  obtain ⟨S,hS,hS'⟩ := Finset.exists_subset_card_eq hsub
  let T := G.neighborFinset a
  let J := between G S T
  have hd : (r : ℝ) * (θ * Real.sqrt n) ≤ 2 * (J.edgeFinset.card : ℝ) := by
    calc
      _ = ∑ _b ∈ S, θ * Real.sqrt n := by simp [Finset.sum_const,hS']
      _ ≤ ∑ b ∈ S, (codegree G a b : ℝ) := Finset.sum_le_sum (fun b hb ↦
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (hS hb)).2)
      _ ≤ ∑ b ∈ S, (J.degree b : ℝ) := by
        apply Finset.sum_le_sum
        intro b hb
        apply Nat.cast_le.mpr
        rw [codegree, ← SimpleGraph.card_neighborFinset_eq_degree]
        apply Finset.card_le_card
        intro x hx
        have hx'' : x ∈ G.commonNeighbors a b := Set.mem_toFinset.mp hx
        have hx' : G.Adj a x ∧ G.Adj b x := hx''
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ⟨hx'.2,Or.inl ⟨hb,(SimpleGraph.mem_neighborFinset _ _ _).mpr hx'.1⟩⟩
      _ ≤ ∑ b : Fin n, (J.degree b : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ = _ := by exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges J
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hJ : 0 < (J.edgeFinset.card : ℝ) :=
    (mul_pos hr' (mul_pos hθ (Real.sqrt_pos.2 hn'))).trans_le hd |> fun h ↦ by linarith only [h]
  refine ⟨J,between_le _ _ _,Nat.cast_pos.mp hJ,?_⟩
  refine (between_cost hC hcoarse G S T).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hT : (T.card : ℝ) ≤ (t : ℝ) * Real.sqrt n := by
    simpa [T] using hdeg a
  rw [hS']
  have hsum : (r : ℝ) + (T.card : ℝ) ≤ 2 * ((t : ℝ) * Real.sqrt n) := by
    linarith only [hT,hrn]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) (Real.sqrt_nonneg _)).trans ?_
  have hcost_nonneg : 0 ≤ heavyCost C θ t r := by unfold heavyCost; positivity
  have hx := mul_le_mul_of_nonneg_left hd (show 0 ≤ heavyCost C θ t r / 2 by positivity)
  have he : heavyCost C θ t r / 2 * ((r : ℝ) * (θ * Real.sqrt n)) =
      3 * C * (2 * ((t : ℝ) * Real.sqrt n)) * Real.sqrt r := by
    have hr0 := (Real.sqrt_pos.2 hr').ne'
    unfold heavyCost
    field_simp
    rw [← Real.sq_sqrt hr'.le, Real.sqrt_sq (Real.sqrt_nonneg (r : ℝ))]
    ring
  rw [he] at hx
  linarith only [hx]

set_option maxHeartbeats 500000 in
theorem prune_heavy {n : ℕ} (hn : 0 < n) {C θ : ℝ} (hC : 0 ≤ C) (hcoarse : Coarse C)
    (hθ : 0 < θ) {t r : ℕ} (hr : 0 < r) (hrn : (r : ℝ) ≤ (t : ℝ) * Real.sqrt n)
    (G : SimpleGraph (Fin n)) (hdeg : ∀ a, (G.degree a : ℝ) ≤ (t : ℝ) * Real.sqrt n) :
    ∃ K ≤ G, (∀ a, (heavyDiagonal K (θ * Real.sqrt n)).degree a ≤ r) ∧
      ((freeIn G).ncard : ℝ) ≤ (2 : ℝ) ^ (heavyCost C θ t r *
        ((G.edgeFinset.card : ℝ) - (K.edgeFinset.card : ℝ))) * ((freeIn K).ncard : ℝ) := by
  let edges (F : SimpleGraph (Fin n)) := F.edgeFinset
  let measure (F : SimpleGraph (Fin n)) := (edges F).card
  induction heq : measure G using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    by_cases h : ∀ a : Fin n, (heavyDiagonal G (θ * Real.sqrt n)).degree a ≤ r
    · refine ⟨G,le_rfl,h,?_⟩
      change ((freeIn G).ncard : ℝ) ≤ (2 : ℝ) ^ (heavyCost C θ t r * ((measure G : ℝ) - measure G)) * ((freeIn G).ncard : ℝ)
      rw [sub_self, mul_zero, Real.rpow_zero, one_mul]
    · push Not at h
      obtain ⟨a,ha⟩ := h
      obtain ⟨J,hJG,hJ,hcost⟩ := heavy_step hn hC hcoarse hθ hr hrn G hdeg a ha
      let G' := G \ J
      have hle : G' ≤ G := sdiff_le
      have hdiff : edges G' = edges G \ J.edgeFinset := by
        ext e
        have hf (K : SimpleGraph (Fin n)) : e ∈ edges K ↔ e ∈ K.edgeSet := SimpleGraph.mem_edgeFinset
        rw [Finset.mem_sdiff, hf G', hf G, SimpleGraph.mem_edgeFinset]
        change e ∈ (G \ J).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ J.edgeSet
        simp only [SimpleGraph.edgeSet_sdiff, Set.mem_sdiff]
      have hcard : measure G' + J.edgeFinset.card = measure G := by
        change (edges G').card + J.edgeFinset.card = (edges G).card
        rw [hdiff]
        exact Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hJG)
      have hlt : measure G' < m := by omega
      obtain ⟨K,hK,hKdeg,hKcost⟩ := ih (measure G') hlt G'
        (fun a ↦ (degree_cast_mono hle a).trans (hdeg a)) rfl
      refine ⟨K,hK.trans hle,hKdeg,?_⟩
      let b := heavyCost C θ t r
      calc
        _ ≤ ((freeIn J).ncard : ℝ) * ((freeIn G').ncard : ℝ) := ncard_freeIn_split G hJG
        _ ≤ (2 : ℝ) ^ (b * (J.edgeFinset.card : ℝ)) *
            ((2 : ℝ) ^ (b * ((measure G' : ℝ) - (K.edgeFinset.card : ℝ))) * ((freeIn K).ncard : ℝ)) :=
          mul_le_mul hcost hKcost (Nat.cast_nonneg _) (by positivity)
        _ = _ := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2
          have hh : (measure G' : ℝ) + (J.edgeFinset.card : ℝ) = (measure G : ℝ) := by
            exact_mod_cast hcard
          change b * (J.edgeFinset.card : ℝ) + b * ((measure G' : ℝ) - (K.edgeFinset.card : ℝ)) =
            b * ((measure G : ℝ) - (K.edgeFinset.card : ℝ))
          linear_combination b * hh

end Erdos59C4.SparseCleaning

end

section

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos59C4.LightCover

open Containers SparseCleaning

theorem exists_small_p {c η : ℝ} (hη : 0 < η) :
    ∃ p : ℝ, 0 < p ∧ p ≤ threshold 4 ∧
      1025 * c * p ^ (7 / 8 : ℝ) ≤ η * Real.log 2 := by
  have hδ : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have hl : Tendsto (fun p : ℝ ↦ 1025 * c * p ^ (7 / 8 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0 : ℝ) (7 / 8) (.inr (by norm_num))).tendsto.const_mul (1025 * c)
    simpa only [Real.zero_rpow (by norm_num : (7 / 8 : ℝ) ≠ 0), mul_zero] using h
  have he : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < p ∧ p ≤ threshold 4 ∧
      1025 * c * p ^ (7 / 8 : ℝ) ≤ η * Real.log 2 := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_lt_nhds (zz0r (by decide : 0 < (4 : ℕ)))).filter_mono nhdsWithin_le_nhds,
      (hl.eventually (eventually_lt_nhds hδ)).filter_mono nhdsWithin_le_nhds] with p hp h1 h2
    exact ⟨hp,h1.le,h2.le⟩
  exact he.exists

set_option maxHeartbeats 650000 in
theorem eventually_cover {c η κ : ℝ} (hc : 0 < c) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (G.edgeFinset.card : ℝ) ≤ c * scale n →
      ∃ A : Finset (SimpleGraph (Fin n)),
        (A.card : ℝ) ≤ (2 : ℝ) ^ (η * scale n) ∧
        (∀ K ∈ A, K ≤ G ∧ (NeighborBlocks.orderedLightCycles K
          (heavyDiagonal G (θ * Real.sqrt n)) : ℝ) ≤ κ * (n : ℝ) ^ 2) ∧
        ∀ I ≤ G, (cycleGraph 4).Free I → ∃ K ∈ A, I ≤ K := by
  obtain ⟨p,hp,hp',hpCost⟩ := exists_small_p (c := c) hη
  have hp₁ : p ≤ 1 := hp'.trans (by norm_num [threshold])
  let d := κ / (256 * c)
  let θ := d * p
  have hd : 0 < d := by dsimp [d]; positivity
  have hθ : 0 < θ := mul_pos hd hp
  refine ⟨θ,hθ,?_⟩
  have ht : Tendsto (fun n : ℕ ↦ (d * p ^ 3) * Real.sqrt (n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  filter_upwards [tendsto_atTop.1 ht (4096 : ℝ)] with n hlarge G hG
  let U := G.edgeFinset
  let D := heavyDiagonal G (θ * Real.sqrt n)
  let M := d * Real.sqrt n
  let H := cycleFamily G D
  have hM : 0 ≤ M := mul_nonneg hd.le (Real.sqrt_nonneg _)
  have hpower (j : ℕ) (hj : j ≤ 3) :
      (4096 : ℝ) ≤ M * p ^ j := by
    calc
      _ ≤ (d * p ^ 3) * Real.sqrt n := hlarge
      _ = M * p ^ 3 := by dsimp [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hp₁ hj) hM
  have hCode (L : Finset (Sym2 (Fin n))) (hLU : L ⊆ U) (h₂ : 2 ≤ L.card) (h₄ : L.card ≤ 4) :
      ((above H L).card : ℝ) ≤ M * p ^ (L.card - 1) := by
    by_cases hl : L.card = 2
    · rw [hl]
      norm_num
      have hdeg : ((above H L).card : ℝ) ≤ max 2 (θ * Real.sqrt n) :=
        cycleFamily_codegree_two Finset.Subset.rfl hLU hl
          (fun _ _ hab h ↦ heavy_complement hab h)
      refine hdeg.trans (max_le ?_ ?_)
      · exact (by norm_num : (2 : ℝ) ≤ 4096).trans (by simpa using hpower 1 (by decide))
      · dsimp [θ,M]
        ring_nf
        exact le_rfl
    · exact (show ((above H L).card : ℝ) ≤ 4096 by
        exact_mod_cast cycleFamily_codegree_large (show H ⊆ cycleFamily G D from Finset.Subset.rfl)
          (by omega : 3 ≤ L.card) h₄).trans (hpower _ (by omega))
  obtain ⟨A,hA,hR,hC⟩ := Containers.cover hp hp' (by decide : 0 < (4 : ℕ)) hM
    (fun E hE ↦ cycleFamily_uniform (show E ∈ cycleFamily G D from hE)) hCode
  refine ⟨A.image graphOfEdges, ?_, ?_, ?_⟩
  · have ha : ((A.image graphOfEdges).card : ℝ) ≤ ((fingerprints p 4 U).card : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans hA
    refine ha.trans ((fingerprints_bound hp hp₁ 4 U).trans ?_)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    norm_num
    calc
      _ ≤ 1025 * ((c * scale n) * p ^ (7 / 8 : ℝ)) := by
        gcongr
      _ = (1025 * c * p ^ (7 / 8 : ℝ)) * scale n := by ring
      _ ≤ (η * Real.log 2) * scale n := mul_le_mul_of_nonneg_right hpCost (zz0f n)
      _ = _ := by ring
  · intro K hK
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨hXU,hRX⟩ := hR X hX
    refine ⟨graphOfEdges_le hXU, ?_⟩
    have hmul : (M * (U.card : ℝ)) * 256 ≤ κ * (n : ℝ) ^ 2 := by
      calc
        _ ≤ (M * (c * scale n)) * 256 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hG hM) (by norm_num)
        _ = κ * (n : ℝ) * (Real.sqrt (n : ℝ)) ^ 2 := by
          dsimp [M,d,scale]
          field_simp
          <;> ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring
    have hc' : ((orderedCycles (graphOfEdges X) D).card : ℝ) ≤
        256 * ((cycleFamily (graphOfEdges X) D).card : ℝ) := by exact_mod_cast ordered_cycle_count
    rw [orderedCycles_card_eq, cycleFamily_graphOfEdges hXU] at hc'
    exact hc'.trans ((mul_le_mul_of_nonneg_left hRX (by norm_num)).trans (by simpa [mul_comm] using hmul))
  · intro I hIG hI
    obtain ⟨X,hX,hIX⟩ := hC I.edgeFinset (SimpleGraph.edgeFinset_mono hIG) (independent_cycleFamily hI)
    exact ⟨graphOfEdges X,Finset.mem_image_of_mem _ hX,graphOfEdges_covers (hR X hX).1 hIX⟩

end Erdos59C4.LightCover

end

section

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos59C4

open SparseCleaning

theorem coarse_bound : ∃ C : ℝ, 0 < C ∧ Coarse C := by
  obtain ⟨L,hL,hCover⟩ := DenseCover.global (show (0 : ℝ) < 1 by norm_num)
  refine ⟨1 + L,by positivity,?_⟩
  intro n
  obtain ⟨A,hA,hSize,hWhole⟩ := hCover n
  calc
    _ ≤ ∑ G ∈ A, ((freeIn G).ncard : ℝ) := by exact_mod_cast numFree_le_sum_of_cover A hWhole
    _ ≤ ∑ _G ∈ A, (2 : ℝ) ^ (L * scale n) := by
      apply Finset.sum_le_sum
      intro G hG
      have h : ((freeIn G).ncard : ℝ) ≤ (2 : ℝ) ^ G.edgeFinset.card := by
        exact_mod_cast ncard_freeIn_le_pow G
      rw [← Real.rpow_natCast] at h
      exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hSize G hG))
    _ = (A.card : ℝ) * (2 : ℝ) ^ (L * scale n) := by simp
    _ ≤ (2 : ℝ) ^ (1 * scale n) * (2 : ℝ) ^ (L * scale n) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

theorem freeIn_le_sum_of_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset (SimpleGraph V))
    (h : ∀ I ≤ G, (cycleGraph 4).Free I → ∃ K ∈ A, I ≤ K) :
    (freeIn G).ncard ≤ ∑ K ∈ A, (freeIn K).ncard := by
  refine (Set.ncard_le_ncard (t := ⋃ K ∈ A, freeIn K) ?_).trans (A.set_ncard_biUnion_le freeIn)
  intro I hI
  obtain ⟨K,hK,hIK⟩ := h I hI.1 hI.2
  exact Set.mem_iUnion₂.mpr ⟨K,hK,hIK,hI.2⟩

theorem choose_large_t {C c ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, 0 < t ∧ c / Real.sqrt t ≤ ε / 4 ∧
      3 * C * (Real.sqrt (2 * c) / Real.sqrt t) ≤ ε := by
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨t, ht, hb₁,hb₂⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_atTop.1 hs (c / (ε / 4))).and (tendsto_atTop.1 hs (3 * C * Real.sqrt (2 * c) / ε)))).exists
  have ht' : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  refine ⟨t,ht,(div_le_iff₀ ht').mpr ?_,?_⟩
  · exact mul_comm (ε / 4) _ ▸ (div_le_iff₀ (show 0 < ε / 4 by positivity)).mp hb₁
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ ht').mpr
    exact mul_comm ε _ ▸ (div_le_iff₀ hε).mp hb₂

theorem choose_large_r {C c θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (t : ℕ) :
    ∃ r : ℕ, 0 < r ∧ heavyCost C θ t r * c ≤ ε := by
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨r,hr,hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (tendsto_atTop.1 hs (12 * C * (t : ℝ) * c / (ε * θ)))).exists
  have hr' : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  refine ⟨r,hr,?_⟩
  rw [heavyCost, div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos hθ hr')).mpr
  have h := (div_le_iff₀ (mul_pos hε hθ)).mp hb
  simpa [mul_assoc,mul_comm,mul_left_comm] using h

set_option maxHeartbeats 800000 in
theorem sharp_sparse_count (c : ℝ) (hc : 0 < c) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (G.edgeFinset.card : ℝ) ≤ c * scale n →
      ((freeIn G).ncard : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 + δ) * scale n) := by
  let ε := δ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C,hC,hCoarse⟩ := coarse_bound
  obtain ⟨t,ht,htlarge,hcut⟩ := choose_large_t (C := C) (c := c) hε
  obtain ⟨θ,hθ,hLight⟩ := LightCover.eventually_cover hc hε (show 0 < ε / 2 by positivity)
  obtain ⟨r,hr,hrlarge⟩ := choose_large_r (C := C) (c := c) hθ hε t
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hs : Tendsto (fun n : ℕ ↦ (t : ℝ) * Real.sqrt (n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ht'
  filter_upwards [eventually_gt_atTop (0 : ℕ), tendsto_atTop.1 hs (r : ℝ), hLight,
    eventually_prepared_count hε ht htlarge r] with n hn hrn hlight hprepared G hG
  obtain ⟨K,hKG,hKdeg,hKcount⟩ :=
    prune_high_degree hn hC.le hCoarse hc.le ht hcut G hG
  obtain ⟨F,hFK,hD,hFcount⟩ := prune_heavy hn hC.le hCoarse hθ hr hrn K hKdeg
  have hK : (K.edgeFinset.card : ℝ) ≤ c * scale n :=
    (Nat.cast_le.mpr (Finset.card_le_card (SimpleGraph.edgeFinset_mono hKG))).trans hG
  have hF : (F.edgeFinset.card : ℝ) ≤ c * scale n :=
    (Nat.cast_le.mpr (Finset.card_le_card (SimpleGraph.edgeFinset_mono hFK))).trans hK
  have hCharge : (2 : ℝ) ^ (heavyCost C θ t r * ((K.edgeFinset.card : ℝ) - (F.edgeFinset.card : ℝ))) ≤
        (2 : ℝ) ^ (ε * scale n) := by
    have hnoneg : 0 ≤ heavyCost C θ t r := by unfold heavyCost; positivity
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    calc
      _ ≤ heavyCost C θ t r * (c * scale n) := mul_le_mul_of_nonneg_left
        ((sub_le_self _ (Nat.cast_nonneg _)).trans hK) hnoneg
      _ = (heavyCost C θ t r * c) * scale n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrlarge (zz0f n)
  obtain ⟨A,hA,hAlmost,hCover⟩ := hlight F hF
  have hAcount : ((freeIn F).ncard : ℝ) ≤ (2 : ℝ) ^ (ε * scale n) *
      (2 : ℝ) ^ ((1 / 2 + ε) * scale n) := by
    calc
      _ ≤ ∑ J ∈ A, ((freeIn J).ncard : ℝ) := by exact_mod_cast freeIn_le_sum_of_cover F A hCover
      _ ≤ ∑ _J ∈ A, (2 : ℝ) ^ ((1 / 2 + ε) * scale n) := by
        apply Finset.sum_le_sum
        intro J hJ
        obtain ⟨hJF,hCycles⟩ := hAlmost J hJ
        exact hprepared J (heavyDiagonal F (θ * Real.sqrt n))
          ((Nat.cast_le.mpr (Finset.card_le_card (SimpleGraph.edgeFinset_mono hJF))).trans hF) hD hCycles
      _ = (A.card : ℝ) * (2 : ℝ) ^ ((1 / 2 + ε) * scale n) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)
  let B := (2 : ℝ) ^ (ε * scale n)
  let Q := (2 : ℝ) ^ ((1 / 2 + ε) * scale n)
  calc
    _ ≤ B * ((freeIn K).ncard : ℝ) := hKcount
    _ ≤ B * (B * ((freeIn F).ncard : ℝ)) := mul_le_mul_of_nonneg_left
      (hFcount.trans (mul_le_mul_of_nonneg_right hCharge (Nat.cast_nonneg _))) (by dsimp [B]; positivity)
    _ ≤ B * (B * (B * Q)) := by
      have hB : 0 ≤ B := by dsimp [B]; positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAcount hB) hB
    _ = _ := by
      dsimp [B,Q]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [ε]
      ring

end Erdos59C4

end

theorem OMA.solution : type_of% @Erdos59.erdos_59.variants.c4 := by
  apply Erdos59C4.target_of_bounds
  · apply Erdos59C4.count_of_sparse_cover
    · intro η hη
      obtain ⟨L, hL, hcover⟩ := Erdos59C4.DenseCover.global hη
      exact ⟨L, hL, Filter.Eventually.of_forall hcover⟩
    · exact Erdos59C4.sharp_sparse_count
  · exact Erdos59C4.sharp_extremal_lower_of_prime_interval (fun _ h ↦ erdos59_prime_between h)
