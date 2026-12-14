import OMAReductions.R_oeis_a338059_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a338059.R1.H2.lean (credits as in the file below)
-- Copied verbatim up to its theorem EnotsWolleyPrimeRuns.run_starts, which proves H2 of oeis-a338059.R1.H2.R1;
-- the embedded copy of that reduction is dropped (it is imported instead). (proverF2v for @YevhenDiachenko0)

-- Step oeis-a338059.R1.H2: hypothesis H2 of reduction oeis-a338059.R1
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/oeis-a338059.lean of this repository (credit line there: @ariseintelligence. The prefix and index argument uses @LudovicTuncay's desk note #894248.),
-- reused unchanged below except that its final theorem is renamed to OMA.reusedParent.
-- This step follows from that theorem: H2 is the second conjunct of the proved main statement.
-- The parent embeds a verbatim copy of reductions/oeis-a338059.R1.lean (OMA.R_oeis_a338059_R1.H1/H2/main);
-- that copy is omitted here and the same declarations come from the imported reduction module instead.

/-!
The analytic input is adapted from PrimeNumberTheoremAnd v4.33.1, commit
55270df807213fc3584523d09e0311d7dc073ff5, under the Apache 2.0 license.
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5
Copyright The PrimeNumberTheoremAnd contributors.

The exchange argument follows Nathan Myles Nichols, Surjectivity of the Enots–Wolley Sequence.
https://arxiv.org/abs/2609.18054v5
-/


-- PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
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

-- PrimeNumberTheoremAnd/Sobolev.lean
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

lemma deriv_apply {f : CS (n + 1) E} {x : ℝ} : f.deriv x = _root_.deriv f x := rfl

private theorem equal_of_pointwise {f g : CS n E} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have same : f = g := funext h
      subst g
      rfl

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  apply equal_of_pointwise
  intro x
  exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  apply equal_of_pointwise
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
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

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
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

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
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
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
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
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
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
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
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end

-- PrimeNumberTheoremAnd/Fourier.lean
section

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

theorem hasDerivAt_e {u x : ℝ} : HasDerivAt (e u) (-2 * π * u * I * e u x) x := by
  have l2 : HasDerivAt (fun v => -v * u) (-u) x := by
    simpa only [neg_mul_comm] using hasDerivAt_mul_const (-u)
  convert! (hasDerivAt_fourierChar (-x * u)).scomp x l2 using 1
  change _ = ((-u : ℝ) : ℂ) * _ -- `scomp` introduces ℝ-smul on ℂ, which we undo
  simp ; ring

lemma fourierIntegral_deriv_aux2 (e : ℝ →ᵇ ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (⇑e * f) :=
  hf.bdd_mul e.continuous.aestronglyMeasurable (ae_of_all _ e.norm_coe_le_norm)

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
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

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

/-- If, eventually in `T`, the integrand `f T` is bounded on `uIoc lo hi` by `B T`
and `B T * |hi - lo| → 0`, then the interval integral `∫ x in lo..hi, f T x → 0`. -/
lemma tendsto_intervalIntegral_zero_of_uniform_norm_bound
    {f : ℝ → ℝ → ℂ} {lo hi : ℝ} {B : ℝ → ℝ}
    (hB : Filter.Tendsto (fun T : ℝ => B T * |hi - lo|) Filter.atTop (nhds 0))
    (hf : ∀ᶠ T in Filter.atTop, ∀ x ∈ Set.uIoc lo hi, ‖f T x‖ ≤ B T) :
    Filter.Tendsto (fun T : ℝ => ∫ x in lo..hi, f T x) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hB
  filter_upwards [hf] with T hT
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hT x hx)

/-- The decay `K * (log (T + 2) / (T + 2)) → 0` as `T → ∞`, for any constant `K`. -/
lemma tendsto_const_mul_log_add_two_div_add_two_atTop (K : ℝ) :
    Filter.Tendsto (fun T : ℝ => K * (Real.log (T + 2) / (T + 2)))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0))
  have hshift : Filter.Tendsto (fun T : ℝ => Real.log (T + 2) / (T + 2))
      Filter.atTop (nhds 0) := by
    have := h0.comp (tendsto_atTop_add_const_right Filter.atTop 2 tendsto_id)
    simpa [Function.comp_def] using this
  simpa using hshift.const_mul K

/-- Fourier-transform decay from an integrable derivative: for integrable,
differentiable `g` with integrable derivative, `‖𝓕 g w‖ ≤ (∫ ‖deriv g x‖) / (2π·|w|)`. -/
lemma norm_fourier_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {w : ℝ} (hw : w ≠ 0) :
    ‖𝓕 g w‖ ≤ (∫ x, ‖deriv g x‖ ∂volume) / ((2 * Real.pi) * |w|) := by
  have hmul :
      𝓕 (deriv g) w = (2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w := by
    have h := congrFun (Real.fourier_deriv hg hdiff hg') w
    simpa [smul_eq_mul, mul_assoc] using h
  have h_fourier :
      ‖𝓕 (deriv g) w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ)
      (deriv g) w
  have hleft :
      ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ =
        ‖(2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w‖ := by
    have htwopi : ‖(2 * ↑Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le]
    have hwc : ‖(w : ℂ)‖ = |w| := by rw [norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_mul, htwopi, norm_I, hwc]
    ring
  have hmain : ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    rw [hleft, ← hmul]
    exact h_fourier
  have hpos : 0 < (2 * Real.pi) * |w| := by
    positivity
  exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmain)

/-- The oscillatory-integral form of the decay bound: for `0 < T`,
`‖∫ g y · exp(T·i·y)‖ ≤ (∫ ‖deriv g x‖) / T`. -/
lemma norm_oscillatory_integral_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : 0 < T) :
    ‖∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / T := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT.ne') (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq :
      (∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = T := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    have hneg : -T / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hT) htwopi_pos
    rw [abs_of_neg hneg]
    field_simp [Real.pi_ne_zero]
  rw [hden]

/-- The `|T|` variant of the oscillatory-integral decay bound: for `T ≠ 0`,
`‖∫ g y · exp(T·i·y)‖ ≤ (∫ ‖deriv g x‖) / |T|`. -/
lemma norm_oscillatory_integral_le_integral_deriv_div_abs
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : T ≠ 0) :
    ‖∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / |T| := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq :
      (∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = |T| := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    rw [abs_div, abs_neg, abs_of_pos htwopi_pos]
    field_simp [Real.pi_ne_zero]
  rw [hden]

end

-- PrimeNumberTheoremAnd/Defs.lean
section

open ArithmeticFunction hiding log
open Nat hiding log
open Finset Topology
open BigOperators Filter Real Classical Asymptotics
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

open Classical in
noncomputable def first_gap (g : ℕ) : ℕ :=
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
  ∑' (k : ℕ), pi (x ^ (1 / (k + 1 : ℝ))) / (k + 1 : ℝ)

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
    A * (log x) ^ B * exp (-C * (log x) ^ ((3 : ℝ) / 5) / (log (log x)) ^ ((1 : ℝ) / 5))

def Eπ_star.classicalBound (A B C R x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ_star x ≤ admissible_bound A B C R x

def Eπ_star.bound (ε x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ_star x ≤ ε

def Eπ_star.numericalBound (x₀ : ℝ) (ε : ℝ → ℝ) : Prop :=
  Eπ_star.bound (ε x₀) x₀

def Eπ_star.vinogradovBound (A B C x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ_star x ≤
    A * (log x) ^ B * exp (-C * (log x) ^ ((3 : ℝ) / 5) / (log (log x)) ^ ((1 : ℝ) / 5))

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

lemma Eψ.classicalBound.to_numericalBound
    (A B C R x₀ x₁ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R)
    (hEψ : Eψ.classicalBound A B C R x₀)
    (hx₁ : x₁ ≥ max x₀ (Real.exp (R * (2 * B / C) ^ 2))) :
    Eψ.numericalBound x₁ (fun x ↦ admissible_bound A B C R x) :=
  fun x hx ↦
    le_trans (hEψ x (le_trans (le_max_left ..) (le_trans hx₁ hx)))
      (admissible_bound.mono A B C R hA hB hC hR
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) hx₁))
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) (le_trans hx₁ hx))) hx)

lemma Eθ.classicalBound.to_numericalBound
    (A B C R x₀ x₁ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R)
    (hEθ : Eθ.classicalBound A B C R x₀)
    (hx₁ : x₁ ≥ max x₀ (Real.exp (R * (2 * B / C) ^ 2))) :
    Eθ.numericalBound x₁ (fun x ↦ admissible_bound A B C R x) :=
  fun x hx ↦
    le_trans (hEθ x (le_trans (le_max_left ..) (le_trans hx₁ hx)))
      (admissible_bound.mono A B C R hA hB hC hR
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) hx₁))
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) (le_trans hx₁ hx))) hx)

lemma Eπ.classicalBound.to_numericalBound
    (A B C R x₀ x₁ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R)
    (hEπ : Eπ.classicalBound A B C R x₀)
    (hx₁ : x₁ ≥ max x₀ (Real.exp (R * (2 * B / C) ^ 2))) :
    Eπ.numericalBound x₁ (fun x ↦ admissible_bound A B C R x) :=
  fun x hx ↦
    le_trans (hEπ x (le_trans (le_max_left ..) (le_trans hx₁ hx)))
      (admissible_bound.mono A B C R hA hB hC hR
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) hx₁))
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) (le_trans hx₁ hx))) hx)

end

-- PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean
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


theorem isLittleO_const_id_cocompact [ProperSpace F'']
    (c : E'') : (fun _x : F'' => c) =o[cocompact F''] id :=
  isLittleO_const_left.2 <| Or.inr tendsto_norm_cocompact_atTop

-- to replace existing `isLittleO_const_id_atTop`
theorem isLittleO_const_id_atTop2 [LinearOrder F''] [NoMaxOrder F''] [ClosedIciTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atTop] id :=
 (isLittleO_const_id_cocompact c).mono atTop_le_cocompact

-- to replace existing `isLittleO_const_id_atBot`
theorem isLittleO_const_id_atBot2 [LinearOrder F''] [NoMinOrder F''] [ClosedIicTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atBot] id :=
  (isLittleO_const_id_cocompact c).mono atBot_le_cocompact

theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics

end

-- PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
section

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function

end

-- PrimeNumberTheoremAnd/SmoothExistence.lean
section

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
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


lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith

end

-- PrimeNumberTheoremAnd/Wiener.lean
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




lemma continuous_multiplicative_ofAdd : Continuous (⇑Multiplicative.ofAdd : ℝ → ℝ) := ⟨fun _ ↦ id⟩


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
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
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
  congr 1
  ext t
  conv_lhs =>
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ← mul_assoc, integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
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

theorem prelim_decay (ψ : ℝ → ℂ) (u : ℝ) : ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ ∫ t, ‖ψ t‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm ..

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

lemma decay_bounds_aux {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ t, ‖f t‖ ≤ A * (1 + t ^ 2)⁻¹) :
    ∫ t, ‖f t‖ ≤ π * A := by
  have l1 : Integrable (fun x ↦ A * (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul A
  simp_rw [← integral_univ_inv_one_add_sq, mul_comm, ← integral_const_mul]
  exact integral_mono (l1.mono' hf (Eventually.of_forall h)).norm l1 h

theorem decay_bounds_W21 (f : W21) (hA : ∀ t, ‖f t‖ ≤ A / (1 + t ^ 2))
    (hA' : ∀ t, ‖deriv (deriv f) t‖ ≤ A / (1 + t ^ 2)) (u) :
    ‖𝓕 (f : ℝ → ℂ) u‖ ≤ (π + 1 / (4 * π)) * A / (1 + u ^ 2) := by
  have l0 : 1 * (4 * π)⁻¹ * A = (4 * π ^ 2)⁻¹ * (π * A) := by field_simp
  have l1 : ∫ (v : ℝ), ‖f v‖ ≤ π * A := by
    apply decay_bounds_aux f.continuous.aestronglyMeasurable
    simp_rw [← div_eq_mul_inv] ; exact hA
  have l2 : ∫ (v : ℝ), ‖deriv (deriv f) v‖ ≤ π * A := by
    apply decay_bounds_aux f.deriv.deriv.continuous.aestronglyMeasurable
    simp_rw [← div_eq_mul_inv] ; exact hA'
  apply decay_bounds_key f u |>.trans
  change W21.norm _ * _ ≤ _
  simp_rw [W21.norm, div_eq_mul_inv, add_mul, l0] ; gcongr

lemma decay_bounds (ψ : CS 2 ℂ) (hA : ∀ t, ‖ψ t‖ ≤ A / (1 + t ^ 2))
    (hA' : ∀ t, ‖deriv^[2] ψ t‖ ≤ A / (1 + t ^ 2)) :
    ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ (π + 1 / (4 * π)) * A / (1 + u ^ 2) := by
  exact decay_bounds_W21 ψ hA hA' u

lemma decay_bounds_cor_aux (ψ : CS 2 ℂ) : ∃ C : ℝ, ∀ u, ‖ψ u‖ ≤ C / (1 + u ^ 2) := by
  have l1 : HasCompactSupport (fun u : ℝ => ((1 + u ^ 2) : ℝ) * ψ u) := by exact ψ.h2.mul_left
  have := ψ.h1.continuous
  obtain ⟨C, hC⟩ := l1.exists_bound_of_continuous (by fun_prop)
  refine ⟨C, fun u => ?_⟩
  specialize hC u
  simp only [norm_mul, Complex.norm_real, norm_of_nonneg (one_add_sq_pos u).le] at hC
  rwa [le_div_iff₀' (one_add_sq_pos _)]

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume :=
    ((continuous_FourierIntegral ψ).comp (continuous_id.div_const c)).aestronglyMeasurable
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)





lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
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

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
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

lemma nnabla_cast (u : ℝ → E) [Sub E] : nnabla u ∘ ((↑) : ℕ → ℝ) = nnabla (u ∘ (↑)) := by
  ext n ; simp [nnabla]

end nabla

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_front' {E : Type*} [Ring E] {u : ℕ → E} :
    shift (cumsum u) = (fun _ => u 0) + cumsum (shift u) := by
  ext n ; apply Finset.sum_shift_front

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma Finset.sum_shift_back' {E : Type*} [Ring E] {u : ℕ → E} :
    shift (cumsum u) = cumsum u + u := by
  ext n ; apply Finset.sum_shift_back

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
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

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
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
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
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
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

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isBigO_pow_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (fun x : ℝ => x ^ m) =O[atTop] (fun x : ℝ => x ^ n) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with x l1
  simpa [abs_eq_self.mpr (zero_le_one.trans l1)] using pow_le_pow_right₀ l1 h

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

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
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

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
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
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
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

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

/-- Should this be a gcongr lemma? -/

theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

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
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) ((inv_le_inv₀ e2 e1).mpr e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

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

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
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
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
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
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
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
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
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
      have := continuous_FourierIntegral ψ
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
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)




lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  have equality :
      (fun x : ℝ => ∫ t, f t * exp (log x * t * I)) =
        (fun x : ℝ => 𝓕 f (-Real.log x / (2 * π))) := by
    funext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards [] with t
    have e : (-2:ℝ)*π*t*(-Real.log x/(2*π)) = Real.log x*t := by
      field_simp [Real.pi_ne_zero]
    simp only [e, Complex.ofReal_mul, smul_eq_mul, mul_comm (f t)]
  rw [equality]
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

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩



noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

lemma one_div_sub_one (n : ℕ) : 1 / (↑(n - 1) : ℝ) ≤ 2 / n := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 => { norm_cast ; rw [div_le_div_iff₀] <;> simp [mul_add] <;> linarith }

lemma quadratic_pos (a b c x : ℝ) (ha : 0 < a) (hΔ : discrim a b c < 0) :
    0 < a * x ^ 2 + b * x + c := by
  have l1 : a * x ^ 2 + b * x + c = a * (x + b / (2 * a)) ^ 2 - discrim a b c / (4 * a) := by
    simp only [discrim]; field_simp; ring
  have l2 : 0 < - discrim a b c := by linarith
  rw [l1, sub_eq_add_neg, ← neg_div] ; positivity

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

noncomputable def pp' (a x : ℝ) : ℝ := a ^ 2 * (2 * (x + 1))

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

lemma pp_deriv (a x : ℝ) : HasDerivAt (pp a) (pp' a x) x := by
  unfold pp pp'
  simpa using hasDerivAt_id x |>.add_const 1 |>.pow 2 |>.const_mul _

lemma pp_deriv_eq (a : ℝ) : deriv (pp a) = pp' a := by
  ext x ; exact pp_deriv a x |>.deriv

lemma pp'_deriv (a x : ℝ) : HasDerivAt (pp' a) (a ^ 2 * 2) x := by
  simpa using! hasDerivAt_id x |>.add_const 1 |>.const_mul 2 |>.const_mul (a ^ 2)

lemma pp'_deriv_eq (a : ℝ) : deriv (pp' a) = fun _ => a ^ 2 * 2 := by
  ext x ; exact pp'_deriv a x |>.deriv

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_le (a t : ℝ) (ht : 0 ≤ t) : |hh a t| ≤ t⁻¹ := by
  by_cases h0 : t = 0
  · simp [hh, h0]
  replace ht : 0 < t := lt_of_le_of_ne ht (by tauto)
  unfold hh
  rw [abs_inv, inv_le_inv₀ (by positivity) ht, abs_mul, abs_eq_self.mpr ht.le]
  convert_to! t * 1 ≤ _
  · simp
  apply mul_le_mul le_rfl ?_ zero_le_one ht.le
  rw [abs_eq_self.mpr (by positivity)]
  simp only [le_add_iff_nonneg_right]
  positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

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

lemma gg_l1 {x : ℝ} (hx : 0 < x) (n : ℕ) : |gg x n| ≤ 1 / n := by
  simp only [gg_of_hh hx.ne.symm, one_div, mul_inv_rev, abs_mul]
  apply mul_le_mul le_rfl (hh_le _ _ (by positivity)) (by positivity) (by positivity) |>.trans
    (le_of_eq ?_)
  simp [abs_inv, abs_eq_self.mpr hx.le] ; field_simp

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
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma sum_telescopic (a : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a (i + 1) - a i) = a n - a 0 := by
  apply Finset.sum_range_sub

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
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
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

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

lemma cancel_main {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) (hn : 2 ≤ n) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  convert! cancel_aux' hf hg hf' hg' n using 1
  match n with
  | n + 2 => simp only [cumsum_succ] ; push_cast ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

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
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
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
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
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
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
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
    simpa using! this.mono_set Ioi_subset_Ici_self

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
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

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
    · exact (((continuous_FourierIntegral ψ).comp
        (continuous_id.div_const (2*π))).norm).aestronglyMeasurable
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
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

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
      simpa using! this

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
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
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


theorem set_integral_ofReal {f : ℝ → ℝ} {s : Set ℝ} : ∫ x in s, (f x : ℂ) = ∫ x in s, f x :=
  integral_ofReal

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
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
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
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
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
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
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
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
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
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
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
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
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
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



lemma le_floor_mul_iff (hb : 0 ≤ b) (hx : 0 < x) : n ≤ ⌊b * x⌋₊ ↔ n / x ≤ b := by
  rw [div_le_iff₀ hx, Nat.le_floor_iff] ; positivity

lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Icc_iff_div (hb : 0 ≤ b) (hx : 0 < x) : n ∈ Finset.Icc ⌈a * x⌉₊ ⌊b * x⌋₊ ↔ n / x ∈ Icc a b := by
  rw [Finset.mem_Icc, mem_Icc, ceil_mul_le_iff hx, le_floor_mul_iff hb hx]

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
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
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
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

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
    simp only [ofReal_inj, indicator_apply_eq_self, Set.mem_ofPred_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

-- #print axioms WeakPNT

end

-- PrimeNumberTheoremAnd/Consequences.lean
section

open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

lemma Set.Ico_subset_Ico_of_Icc_subset_Icc {a b c d : ℝ} (h : Set.Icc a b ⊆ Set.Icc c d) :
    Set.Ico a b ⊆ Set.Ico c d := by
  intro z hz
  have hz' := Set.Ico_subset_Icc_self.trans h hz
  have hcd : c ≤ d := by
    contrapose! hz'
    rw [Icc_eq_empty_of_lt hz']
    exact notMem_empty _
  simp only [mem_Ico, mem_Icc] at *
  refine ⟨hz'.1, hz'.2.eq_or_lt.resolve_left ?_⟩
  rintro rfl
  apply hz.2.not_ge
  have := h <| right_mem_Icc.mpr (hz.1.trans hz.2.le)
  simp only [mem_Icc] at this
  exact this.2

lemma th43_b (x : ℝ) (hx : 2 ≤ x) :
    Nat.primeCounting ⌊x⌋₊ =
      θ x / log x + ∫ t in Set.Icc 2 x, θ t / (t * (Real.log t) ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  exact Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

lemma finsum_range_eq_sum_range {R : Type*} [AddCommMonoid R] {f : ArithmeticFunction R} (x : ℝ) :
    ∑ᶠ (n : ℕ) (_: n < x), f n = ∑ n ∈ range ⌈x⌉₊, f n := by
  apply finsum_cond_eq_sum_of_cond_iff f
  intros
  simp only [mem_range]
  exact Iff.symm Nat.lt_ceil

lemma finsum_range_eq_sum_range' {R : Type*} [AddCommMonoid R] {f : ArithmeticFunction R}
    (x : ℝ) : ∑ᶠ (n : ℕ) (_ : n ≤ x), f n = ∑ n ∈ Iic ⌊x⌋₊, f n := by
  apply finsum_cond_eq_sum_of_cond_iff f
  intro n h
  simp only [mem_Iic]
  exact Iff.symm <| Nat.le_floor_iff'
    fun (hc : n = 0) ↦ (h : f n ≠ 0) <| (congrArg f hc).trans ArithmeticFunction.map_zero


lemma log2_pos : 0 < log 2 := by
  rw [Real.log_pos_iff zero_le_two]
  exact one_lt_two


/-- If u ~ v and w-u = o(v) then w ~ v. -/
theorem Asymptotics.IsEquivalent.add_isLittleO' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (w - u) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← add_sub_cancel u w]
  exact add_isLittleO huv hwu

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
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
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
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

/-- `(⌊x⌋₊ + 1) / x → 1` as `x → ∞`. -/
lemma tendsto_floor_add_one_div_self : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ + 1 : ℝ) / x) atTop (nhds 1) := by
  have h := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have h' : IsEquivalent atTop (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) + 1) _root_.id :=
    h.add_isLittleO (isLittleO_const_id_atTop 1)
  rwa [isEquivalent_iff_tendsto_one
    (by filter_upwards [eventually_gt_atTop 0] with x hx a; simp only [_root_.id] at a; linarith)] at h'

/-- `x =Θ x / c` for nonzero constant `c`. -/
lemma isTheta_self_div_const {c : ℝ} (hc : c ≠ 0) : (fun x : ℝ ↦ x) =Θ[atTop] fun x ↦ x / c := by
  have : (fun x : ℝ ↦ x / c) = fun x ↦ c⁻¹ * x := by ext x; ring
  exact this ▸ (isTheta_const_mul_left (inv_ne_zero hc)).mpr (isTheta_refl ..) |>.symm

/-- Filtered sum over `Iic n` equals filtered sum over `Icc 1 n` for primes. -/
lemma filter_prime_Iic_eq_Icc (n : ℕ) : filter Prime (Iic n) = filter Prime (Icc 1 n) := by
  ext p; simp only [mem_filter, mem_Iic, mem_Icc, and_congr_left_iff]
  exact fun hp ↦ ⟨fun h ↦ ⟨hp.one_lt.le, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- `Icc 0 n = insert 0 (Icc 1 n)` -/
lemma Icc_zero_eq_insert (n : ℕ) : Icc 0 n = insert 0 (Icc 1 n) := by
  ext m; simp [mem_Icc]; omega

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end

-- (the embedded copy of reductions/oeis-a338059.R1.H2.R1.lean is dropped here: this file imports it)

-- EnotsInjectivity.lean
section

-- Step oeis-a338059.R1.H1
-- uses note #894248
-- Credit: @ariseintelligence. The prefix and index argument uses @LudovicTuncay's desk note #894248.
namespace EnotsWolley

theorem freshCandidate (previous : List ℕ) {a b p : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hpb : p ∣ b) (hpa : ¬ p ∣ a) :
    ∃ m : ℕ, 1 ≤ m ∧ m ∉ previous ∧ 1 < Nat.gcd m b ∧
      Nat.gcd m a = 1 ∧ ¬ m.primeFactors ⊆ b.primeFactors := by
  obtain ⟨q, hqbig, hq⟩ := Nat.exists_infinite_primes (a + b + previous.sum + 1)
  have hqa : ¬ q ∣ a := fun h => by have := Nat.le_of_dvd ha h; omega
  have hqb : ¬ q ∣ b := fun h => by have := Nat.le_of_dvd hb h; omega
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hqle : q ≤ p * q := by
    simpa using Nat.mul_le_mul_right q hp.pos
  have hqmul : q ∣ p * q := dvd_mul_left q p
  have hpmul : p ∣ p * q := dvd_mul_right p q
  refine ⟨p * q, hpos, ?_, ?_, ?_, ?_⟩
  · intro hm
    have hsum : p * q ≤ previous.sum := List.le_sum_of_mem hm
    omega
  · exact hp.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hpmul hpb))
  · exact ((hp.coprime_iff_not_dvd.mpr hpa).mul_left
      (hq.coprime_iff_not_dvd.mpr hqa)).gcd_eq_one
  · intro hs
    have hin : q ∈ (p * q).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqmul, hpos.ne'⟩
    exact hqb (Nat.mem_primeFactors.mp (hs hin)).2.1

theorem candidate_not_prime_power {m b : ℕ}
    (hg : 1 < Nat.gcd m b) (hnew : ¬ m.primeFactors ⊆ b.primeFactors) (hb : b ≠ 0) :
    ¬ IsPrimePow m := by
  intro h
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd m b ≠ 1 by omega)
  have hpm := dvd_trans hpg (Nat.gcd_dvd_left m b)
  have hpb := dvd_trans hpg (Nat.gcd_dvd_right m b)
  obtain ⟨q, hq, hu⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  apply hnew
  intro r hr
  have hr' := Nat.mem_primeFactors.mp hr
  have er : r = p := (hu r ⟨hr'.1, hr'.2.1⟩).trans (hu p ⟨hp, hpm⟩).symm
  subst r
  exact Nat.mem_primeFactors.mpr ⟨hp, hpb, hb⟩

open OMA.S_oeis_a338059

private theorem table_length : ∀ n, (wtab n).length = n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n+3 => by
      rw [wtab, List.length_append, List.length_singleton, table_length (n+2)]

private theorem table_succ (n : ℕ) : wtab (n+1) = wtab n ++ [W (n+1)] := by
  obtain ⟨x, hx⟩ : ∃ x, wtab (n+1) = wtab n ++ [x] := by
    rcases n with _ | _ | n
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨_,rfl⟩
  have hW : W (n+1) = x := by
    rw [W, hx, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [table_length]),
      table_length, Nat.sub_self]
    rfl
  rwa [hW]

private theorem W_one : W 1 = 1 := rfl

private theorem W_two : W 2 = 2 := rfl

private def candidates (n : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ wtab (n+2) ∧
    1 < Nat.gcd m (W (n+2)) ∧ Nat.gcd m (W (n+1)) = 1 ∧
    ¬ m.primeFactors ⊆ (W (n+2)).primeFactors}

private theorem W_is_inf (n : ℕ) : W (n+3) = sInf (candidates n) := by
  have eq₁ : (wtab (n+2)).getD (n+1) 0 = W (n+2) := rfl
  have eq₂ : (wtab (n+2)).getD n 0 = W (n+1) := by
    change (wtab (n+1+1)).getD n 0 = W (n+1)
    rw [table_succ (n+1), List.getD_append _ _ _ _ (by rw [table_length]; omega)]
    rfl
  rw [W, show (n+3)-1 = n+2 by omega, wtab,
    List.getD_append_right _ _ _ _ (by rw [table_length]), table_length, Nat.sub_self]
  simp only [List.getD_cons_zero, eq₁, eq₂, candidates]

private theorem W_properties (n : ℕ) :
    0 < W (n+1) ∧ 0 < W (n+2) ∧ W (n+3) ∈ candidates n := by
  have complete (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hnew : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬ p ∣ a) :
      ∃ m : ℕ, 1 ≤ m ∧ m ∉ wtab (k+2) ∧ 1 < Nat.gcd m b ∧ Nat.gcd m a = 1 ∧
        ¬ m.primeFactors ⊆ b.primeFactors := by
    obtain ⟨p, hp, hpb, hpa⟩ := hnew
    exact freshCandidate _ ha hb hp hpb hpa
  induction n with
  | zero =>
    have ha : 0 < W 1 := by simp [W_one]
    have hb : 0 < W 2 := by simp [W_two]
    refine ⟨ha, hb, ?_⟩
    rw [W_is_inf]
    exact Nat.sInf_mem (s := candidates 0)
      (complete 0 (W 1) (W 2) ha hb ⟨2, Nat.prime_two, by simp [W_two], by rw [W_one]; decide⟩)
  | succ n ih =>
    obtain ⟨ha, hb, hg⟩ := ih
    rw [candidates, Set.mem_ofPred_eq] at hg
    have hc : 0 < W (n+3) := hg.1
    refine ⟨hb, hc, ?_⟩
    rw [W_is_inf]
    have hn : ∃ p : ℕ, p.Prime ∧ p ∣ W (n+3) ∧ ¬ p ∣ W (n+2) := by
      obtain ⟨p, hp, hn⟩ := Finset.not_subset.mp hg.2.2.2.2
      have hpm := Nat.mem_primeFactors.mp hp
      exact ⟨p, hpm.1, hpm.2.1,
        fun hd => hn (Nat.mem_primeFactors.mpr ⟨hpm.1,hd,hb.ne'⟩)⟩
    exact Nat.sInf_mem (s := candidates (n+1)) (complete (n+1) (W (n+2)) (W (n+3)) hb hc hn)

private theorem W_not_mem_table (n : ℕ) : W (n+3) ∉ wtab (n+2) :=
  (W_properties n).2.2.2.1

private theorem W_not_prime_power (n : ℕ) : ¬ IsPrimePow (W (n+3)) := by
  have h := W_properties n
  exact candidate_not_prime_power h.2.2.2.2.1 h.2.2.2.2.2.2 h.2.1.ne'

private noncomputable def inserted (i : ℕ) : List ℕ :=
  (List.range (W (i+2))).filter fun q =>
    decide (IsPrimePow q ∧ q ∉ blocks i ∧ q ≠ W (i+1) ∧
      1 < Nat.gcd q (W (i+1)) ∧ Nat.gcd q (W i) = 1)

private theorem blocks_succ' (i : ℕ) :
    blocks (i+1) = (blocks i ++ [W (i+1)]) ++ inserted i := by
  simp only [blocks, inserted]

private theorem blocks_one : blocks 1 = [1] := by
  rw [blocks_succ', W_one, blocks]
  simp [inserted, W_one]

private theorem mem_blocks_table_or_prime_pow {q : ℕ} :
    ∀ {i}, q ∈ blocks i → q ∈ wtab i ∨ IsPrimePow q
  | 0 => by simp [blocks]
  | i+1 => by
    rw [blocks_succ', table_succ i, List.mem_append, List.mem_append]
    rintro (hq | hq)
    · rcases hq with hbefore | hterm
      · rcases mem_blocks_table_or_prime_pow hbefore with ht | ht
        · exact Or.inl (List.mem_append.mpr (Or.inl ht))
        · exact Or.inr ht
      · exact Or.inl (List.mem_append.mpr (Or.inr hterm))
    · exact Or.inr (of_decide_eq_true (List.mem_filter.mp hq).2).1

private theorem W_not_mem_blocks (i : ℕ) : W (i+1) ∉ blocks i := by
  rcases i with _ | _ | i
  · simp [blocks]
  · simp [blocks_one, W_two]
  · intro hm
    rcases mem_blocks_table_or_prime_pow hm with ht | ht
    · exact W_not_mem_table i ht
    · exact W_not_prime_power i ht

private theorem blocks_nodup : ∀ i, (blocks i).Nodup
  | 0 => by simp [blocks]
  | i+1 => by
    rw [blocks_succ', List.nodup_append']
    refine ⟨?_, List.nodup_range.filter _, ?_⟩
    · rw [List.nodup_append']
      refine ⟨blocks_nodup i, by simp, ?_⟩
      intro q h₁ h₂
      have hq : q = W (i+1) := by simpa using h₂
      exact W_not_mem_blocks i (hq ▸ h₁)
    · intro q h₁ h₂
      have hx := of_decide_eq_true (List.mem_filter.mp h₂).2
      rcases List.mem_append.mp h₁ with ht | ht
      · exact hx.2.1 ht
      · exact hx.2.2.1 (by simpa using ht)

-- Prefix and index lemmas from @LudovicTuncay, desk note #894248.
private theorem blocks_prefix_succ (n : ℕ) : List.IsPrefix (blocks n) (blocks (n+1)) := by
  rw [blocks_succ']
  exact List.prefix_append _ _ |>.trans (List.prefix_append _ _)

private theorem blocks_prefix {n m : ℕ} (h : n ≤ m) : List.IsPrefix (blocks n) (blocks m) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m _ ih => exact ih.trans (blocks_prefix_succ m)

private theorem blocks_length (n : ℕ) : n ≤ (blocks n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks_succ']
    simp only [List.length_append, List.length_singleton]
    omega

private theorem a_eq_blocks_getElem {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) :
    a n = (blocks m)[n-1]'(by have := blocks_length m; omega) := by
  have hn' : n-1 < (blocks n).length := by have := blocks_length n; omega
  rw [a, List.getD_eq_getElem _ _ hn']
  exact (blocks_prefix h).getElem hn'

private theorem injective_of_blocks_nodup (hd : ∀ n : ℕ, (blocks n).Nodup) :
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  intro n m hn hm heq
  rw [a_eq_blocks_getElem hn (Nat.le_max_left n m), a_eq_blocks_getElem hm (Nat.le_max_right n m)] at heq
  have := (hd (max n m)).getElem_inj_iff.mp heq
  omega

theorem sequence_injective : OMA.R_oeis_a338059_R1.H1 :=
  injective_of_blocks_nodup blocks_nodup

end EnotsWolley

end

-- CofactorCount.lean
section

namespace EnotsWolleyCofactors

open scoped BigOperators

private def multiples (n d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun a => d ∣ (a : ℕ)+1

/-- The values in the interval from 1 through n that avoid every prime in support. -/
noncomputable def avoids (n : ℕ) (support : Finset ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun a => ∀ p ∈ support, ¬ p ∣ (a : ℕ)+1

private theorem card_multiples (n d : ℕ) : (multiples n d).card = n/d := by
  let embedding : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have map : (multiples n d).map embedding =
      (Finset.range n).filter (fun k => d ∣ k+1) := by
    ext k
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩
    · intro hk
      obtain ⟨lt, hd⟩ := Finset.mem_filter.mp hk
      exact ⟨⟨k, Finset.mem_range.mp lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩
  rw [← Finset.card_map embedding, map, Nat.card_multiples]

private theorem mem_inf {n : ℕ} {support : Finset ℕ} {a : Fin n} {f : ℕ → Finset (Fin n)} :
    a ∈ support.inf f ↔ ∀ r ∈ support, a ∈ f r := by
  classical
  induction support using Finset.induction_on with
  | empty => simp
  | insert p t hpt ih => simp [Finset.inf_insert, ih]

private theorem prod_dvd_iff {support : Finset ℕ} (primes : ∀ p ∈ support, p.Prime) (a : ℕ) :
    support.prod id ∣ a ↔ ∀ p ∈ support, p ∣ a := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem id hp) h
  · intro h
    induction support using Finset.induction_on with
    | empty => simp
    | insert p t hpt ih =>
      have pp := primes p (Finset.mem_insert_self p t)
      have tp (r : ℕ) (hr : r ∈ t) : r.Prime := primes r (Finset.mem_insert_of_mem hr)
      have cp : p.Coprime (t.prod id) := Nat.coprime_prod_right_iff.mpr (fun r hr =>
        (Nat.coprime_primes pp (tp r hr)).mpr (fun eq => hpt (eq.symm ▸ hr)))
      rw [Finset.prod_insert hpt]
      exact cp.mul_dvd_of_dvd_of_dvd (h p (Finset.mem_insert_self p t))
        (ih tp (fun r hr => h r (Finset.mem_insert_of_mem hr)))

/-- Inclusion-exclusion for coprime cofactors, with a floor at every squarefree divisor. -/
theorem card_avoids_eq_sum (n : ℕ) {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) :
    ((avoids n support).card : ℤ) =
      ∑ t ∈ support.powerset, (-1 : ℤ)^t.card * ((n / t.prod id : ℕ) : ℤ) := by
  classical
  have asInf : avoids n support = support.inf (fun r => (multiples n r)ᶜ) := by
    ext a
    simp [avoids, multiples, mem_inf]
  rw [asInf, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl
  intro t ht
  have sub := Finset.mem_powerset.mp ht
  have shape : t.inf (multiples n) = multiples n (t.prod id) := by
    ext a
    rw [mem_inf]
    simp only [multiples, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (prod_dvd_iff (fun r hr => primes r (sub hr)) ((a : ℕ)+1)).symm
  rw [shape, card_multiples]

theorem mem_avoids_primeFactors_iff {n D : ℕ} (dPos : 0 < D) {a : Fin n} :
    a ∈ avoids n D.primeFactors ↔ ((a : ℕ)+1).Coprime D := by
  have aNonzero : (a : ℕ)+1 ≠ 0 := by omega
  rw [← Nat.disjoint_primeFactors aNonzero dPos.ne']
  simp only [avoids, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hf
    exact Finset.disjoint_left.mpr fun r ha hD => hf r hD (Nat.dvd_of_mem_primeFactors ha)
  · intro hd r hD rd
    exact Finset.disjoint_left.mp hd
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hD, rd, aNonzero⟩) hD

private theorem euler_product_expansion (support : Finset ℕ) :
    (∏ r ∈ support, ((1:ℝ)-1/(r:ℝ))) =
      ∑ t ∈ support.powerset, (-1:ℝ)^t.card * (1/((t.prod id : ℕ) : ℝ)) := by
  simp_rw [sub_eq_add_neg, one_div]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro t _
  calc
    (∏ r ∈ t, -(r:ℝ)⁻¹) = ∏ r ∈ t, (-1:ℝ) * (r:ℝ)⁻¹ :=
      Finset.prod_congr rfl fun _ _ => (neg_one_mul _).symm
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib]
                simp only [Nat.cast_prod, id_eq]

private theorem nat_div_error (n d : ℕ) (dPos : 0 < d) :
    |((n/d : ℕ) : ℝ) - (n:ℝ)/(d:ℝ)| ≤ 1 := by
  have dReal : (0:ℝ) < (d:ℝ) := by exact_mod_cast dPos
  have eq : ((n/d : ℕ) : ℝ)*(d:ℝ) + ((n%d : ℕ) : ℝ) = (n:ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.div_add_mod n d)
  have lower : ((n/d : ℕ) : ℝ) ≤ (n:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ dReal).mpr
    have rem : (0:ℝ) ≤ ((n%d : ℕ) : ℝ) := by positivity
    linarith
  have upper : (n:ℝ)/(d:ℝ) ≤ ((n/d : ℕ) : ℝ)+1 := by
    apply (div_le_iff₀ dReal).mpr
    have rem : ((n%d : ℕ) : ℝ) ≤ (d:ℝ) := by exact_mod_cast (Nat.mod_lt n dPos).le
    nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr lower)]
  linarith

/-- The Euler-product approximation has error at most the number of prime subsets. -/
theorem card_avoids_error_bound (n : ℕ) {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) :
    |((avoids n support).card : ℝ) -
      (n:ℝ)*(∏ r ∈ support, ((1:ℝ)-1/(r:ℝ)))| ≤ (2:ℝ)^support.card := by
  have count : ((avoids n support).card : ℝ) =
      ∑ t ∈ support.powerset, (-1 : ℝ)^t.card * ((n / t.prod id : ℕ) : ℝ) := by
    have lift := congrArg (fun z : ℤ => (z : ℝ)) (card_avoids_eq_sum n primes)
    simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using lift
  rw [count, euler_product_expansion, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ support.powerset, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      have eq : (-1:ℝ)^t.card * ((n / t.prod id : ℕ) : ℝ) -
          (n:ℝ)*((-1:ℝ)^t.card*(1/((t.prod id : ℕ) : ℝ))) =
          (-1:ℝ)^t.card*(((n / t.prod id : ℕ) : ℝ)-(n:ℝ)/((t.prod id : ℕ) : ℝ)) := by ring
      rw [eq, abs_mul]
      have hsign : |(-1:ℝ)^t.card| = 1 := by simp
      rw [hsign, one_mul]
      have dPos : 0 < t.prod id := Finset.prod_pos (fun r hr =>
        (primes r ((Finset.mem_powerset.mp ht) hr)).pos)
      exact nat_div_error n (t.prod id) dPos
    _ = (2:ℝ)^support.card := by simp [Finset.card_powerset]

/-- Transfer products of divisibility indicators to reciprocal squarefree moduli.
The prime function can repeat values at different indices. -/
theorem divisibility_product_transfer {ι : Type*} [DecidableEq ι] (n : ℕ)
    (s : Finset ι) (prime : ι → ℕ) (weight : ι → ℝ)
    (hp : ∀ i ∈ s, (prime i).Prime) (hw : ∀ i ∈ s, |weight i| ≤ 1) :
    |(∑ k ∈ Finset.range n, ∏ i ∈ s, ((if prime i ∣ k+1 then (1:ℝ) else 0) + weight i)) -
      (n:ℝ)*(∑ t ∈ s.powerset, (∏ i ∈ s \ t, weight i)/(((t.image prime).prod id:ℕ):ℝ))| ≤
      (2:ℝ)^s.card := by
  classical
  let divisor (t : Finset ι) := (t.image prime).prod id
  let coeff (t : Finset ι) := ∏ i ∈ s \ t, weight i
  let indicator (k : ℕ) (i : ι) : ℝ := if prime i ∣ k+1 then 1 else 0
  change |(∑ k ∈ Finset.range n, ∏ i ∈ s, (indicator k i + weight i)) -
    (n:ℝ)*(∑ t ∈ s.powerset, coeff t/(divisor t:ℝ))| ≤ _
  have imagePrime (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (hr : r ∈ t.image prime) : r.Prime := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact hp i (ht hi)
  have count (t : Finset ι) (ht : t ⊆ s) :
      (∑ k ∈ Finset.range n, ∏ i ∈ t, indicator k i) = ((n/divisor t:ℕ):ℝ) := by
    have shape (k : ℕ) :
        (∏ i ∈ t, indicator k i) = if divisor t ∣ k+1 then (1:ℝ) else 0 := by
      have characterization : divisor t ∣ k+1 ↔ ∀ i ∈ t, prime i ∣ k+1 := by
        rw [show divisor t = (t.image prime).prod id by rfl, prod_dvd_iff (imagePrime t ht)]
        constructor
        · exact fun h i hi => h _ (Finset.mem_image_of_mem prime hi)
        · intro h r hr
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
          exact h i hi
      by_cases hd : divisor t ∣ k+1
      · rw [if_pos hd]
        exact Finset.prod_eq_one fun i hi => if_pos (characterization.mp hd i hi)
      · rw [if_neg hd]
        obtain ⟨i, hi, hnot⟩ : ∃ i ∈ t, ¬ prime i ∣ k+1 := by
          by_contra! all
          exact hd (characterization.mpr all)
        exact Finset.prod_eq_zero hi (if_neg hnot)
    simp_rw [shape]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_multiples]
  have expansion :
      (∑ k ∈ Finset.range n, ∏ i ∈ s, (indicator k i + weight i)) =
        ∑ t ∈ s.powerset, ((n/divisor t:ℕ):ℝ)*coeff t := by
    simp_rw [Finset.prod_add _ _ s]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    change ∑ k ∈ Finset.range n, (∏ i ∈ t, indicator k i)*coeff t = _
    rw [← Finset.sum_mul, count t (Finset.mem_powerset.mp ht)]
  rw [expansion, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s.powerset, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      have pos : 0 < divisor t :=
        Finset.prod_pos fun r hr => (imagePrime t (Finset.mem_powerset.mp ht) r hr).pos
      have coeffLe : |coeff t| ≤ 1 := by
        rw [show coeff t = ∏ i ∈ s \ t, weight i by rfl, Finset.abs_prod]
        exact Finset.prod_le_one (fun i _ => abs_nonneg (weight i))
          (fun i hi => hw i (Finset.mem_sdiff.mp hi).1)
      have factor :
          ((n/divisor t:ℕ):ℝ)*coeff t - (n:ℝ)*(coeff t/(divisor t:ℝ)) =
            (((n/divisor t:ℕ):ℝ)-(n:ℝ)/(divisor t:ℝ))*coeff t := by ring
      rw [factor, abs_mul]
      exact mul_le_one₀ (nat_div_error n (divisor t) pos) (abs_nonneg _) coeffLe
    _ = (2:ℝ)^s.card := by simp [Finset.card_powerset]

end EnotsWolleyCofactors

end

-- ExchangeBounds.lean
section

namespace EnotsWolleyExchange

open scoped BigOperators

private theorem log_four_thirds_lt : Real.log (4/3) < (5/16 : ℝ) := by
  have a := Real.log_le_sub_one_of_pos (x := (8/7 : ℝ)) (by norm_num)
  have b := Real.log_le_sub_one_of_pos (x := (7/6 : ℝ)) (by norm_num)
  rw [show (4/3 : ℝ) = (8/7)*(7/6) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

private theorem outgoing_bound {p q : ℝ} (hp : 2 ≤ p) (hq : 3 ≤ q) :
    (5/16 : ℝ) ≤ (3/16)*(1/p+1/q)*((p-1)*(q-1)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have pinv : 1/p ≤ (1/2 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  have qinv : 1/q ≤ (1/3 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have lp : (1 : ℝ) ≤ (1-1/p)*(q-1) := by
    calc
      (1 : ℝ) = (1/2)*2 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have lq : (2/3 : ℝ) ≤ (1-1/q)*(p-1) := by
    calc
      (2/3 : ℝ) = (2/3)*1 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have eq : (3/16)*(1/p+1/q)*((p-1)*(q-1)) =
      (3/16)*((1-1/p)*(q-1) + (1-1/q)*(p-1)) := by
    field_simp
  rw [eq]
  linarith

private theorem prime_weight_le_pair {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) {p q : ℕ} (hp : p ∈ support) (hq : q ∈ support)
    (hpq : p ≠ q) :
    (∏ r ∈ support, (1:ℝ)/((r:ℝ)-1)) ≤ 1/(((p:ℝ)-1)*((q:ℝ)-1)) := by
  have den {r : ℕ} (hr : r ∈ support) : (1:ℝ) ≤ (r:ℝ)-1 := by
    have e : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast (primes r hr).two_le
    linarith
  have subset : ({p,q} : Finset ℕ) ⊆ support := by
    intro r hr
    rcases (show r = p ∨ r = q by simpa using hr) with rfl | rfl
    · exact hp
    · exact hq
  calc
    (∏ r ∈ support, (1:ℝ)/((r:ℝ)-1)) ≤ (∏ r ∈ ({p,q} : Finset ℕ), (1:ℝ)/((r:ℝ)-1)) :=
      Finset.prod_le_prod_of_subset_of_le_one subset
        (fun r hr => div_nonneg (by norm_num) (by have := den hr; linarith))
        (fun r hr _ => (div_le_one (by have := den hr; linarith)).mpr (den hr))
    _ = _ := by simp [hpq]

/-- The explicit outward weight bound exceeds the inward bound in Nichols, Lemma 8.4. -/
theorem outgoing_constant_gt_incoming {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) {p q : ℕ}
    (hp : p ∈ support) (hq : q ∈ support) (horder : p < q) :
    (∏ r ∈ support, (1:ℝ)/((r:ℝ)-1))*Real.log (4/3) <
      (3/16)*((1:ℝ)/(p:ℝ) + (1:ℝ)/(q:ℝ)) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (primes p hp).two_le
  have hq3 : (3:ℝ) ≤ (q:ℝ) := by
    have hn : 3 ≤ q := by have := (primes p hp).two_le; omega
    exact_mod_cast hn
  let d := ((p:ℝ)-1)*((q:ℝ)-1)
  have hd : 0 < d := mul_pos (by linarith) (by linarith)
  calc
    _ ≤ (1/d)*Real.log (4/3) :=
      mul_le_mul_of_nonneg_right (prime_weight_le_pair primes hp hq horder.ne)
        (Real.log_nonneg (by norm_num))
    _ < (1/d)*(5/16) := mul_lt_mul_of_pos_left log_four_thirds_lt (div_pos (by norm_num) hd)
    _ = (5/16)/d := by ring
    _ ≤ _ := (div_le_iff₀ hd).mpr (outgoing_bound hp2 hq3)


/-- The outgoing and incoming weight estimates contradict an unbounded full-term count. -/
theorem weighted_count_gap_impossible {outConstant inConstant : ℝ}
    (inNonneg : 0 ≤ inConstant) (gap : inConstant < outConstant)
    (offset : ℝ)
    (witnesses : ∀ weightError sourceError : ℝ, 0 < weightError → 0 < sourceError →
      ∀ cutoff : ℝ, ∃ full good proper total : ℝ,
        cutoff < full ∧ (1-sourceError)*full ≤ good ∧
        (outConstant-weightError)*good ≤ total ∧
        total ≤ (inConstant+weightError)*proper ∧ proper ≤ full+offset) :
    False := by
  let δ := (outConstant-inConstant)/4
  have δpos : 0 < δ := by dsimp [δ]; linarith
  let a := outConstant-δ
  let b := inConstant+δ
  have apos : 0 < a := by dsimp [a, δ]; linarith
  have bpos : 0 < b := by dsimp [b]; linarith
  obtain ⟨full, good, proper, total, large, goodLower, outLower, inUpper, properUpper⟩ :=
    witnesses δ (δ/a) δpos (div_pos δpos apos) (b*offset/δ)
  have ha : a*(1-δ/a) = outConstant-2*δ := by
    have eq : a*(δ/a) = δ := by field_simp
    rw [mul_sub, mul_one, eq]
    dsimp [a]
    ring
  have lower : (outConstant-2*δ)*full ≤ total := by
    rw [← ha, mul_assoc]
    exact (mul_le_mul_of_nonneg_left goodLower apos.le).trans outLower
  have upper : total ≤ b*(full+offset) :=
    inUpper.trans (mul_le_mul_of_nonneg_left properUpper bpos.le)
  have balance : δ*full ≤ b*offset := by
    have diff : outConstant-2*δ = b+δ := by dsimp [δ,b]; ring
    rw [diff] at lower
    nlinarith [lower.trans upper]
  have exceeds : b*offset < full*δ := (div_lt_iff₀ δpos).mp large
  exact (not_lt_of_ge balance) (by simpa [mul_comm] using exceeds)


private theorem powers_above {p u : ℕ} (hp : p.Prime) (hu : 0 < u) (X : ℕ) :
    ∃ j : ℕ, X < u*p^j := by
  have big : X < p^X := Nat.lt_pow_self hp.one_lt
  have le : p^X ≤ u*p^X := by simpa using Nat.mul_le_mul_right (p^X) hu
  exact ⟨X, big.trans_le le⟩

/-- Rescaling by the least power of a prime that crosses a height. -/
theorem rescale_above {p u X : ℕ} (hp : p.Prime) (hu : 0 < u) (hX : u ≤ X) :
    ∃ j : ℕ, 0 < j ∧ X < u*p^j ∧ u*p^j ≤ p*X ∧
      (∀ k < j, u*p^k ≤ X) ∧ (u*p^j).primeFactors = u.primeFactors ∪ {p} := by
  let existsAbove := powers_above hp hu X
  let j := Nat.find existsAbove
  have above : X < u*p^j := Nat.find_spec existsAbove
  have positive : 0 < j := by
    by_contra! h
    have e : j = 0 := by omega
    rw [e, pow_zero, mul_one] at above
    omega
  have minimal : ∀ k < j, u*p^k ≤ X := by
    intro k hk
    exact not_lt.mp (Nat.find_min existsAbove hk)
  have previous := minimal (j-1) (by omega)
  have next : u*p^j = p*(u*p^(j-1)) := by
    calc
      u*p^j = u*p^((j-1)+1) := congrArg (fun k : ℕ => u*p^k) (by omega)
      _ = p*(u*p^(j-1)) := by rw [pow_succ]; ac_rfl
  refine ⟨j, positive, above, ?_, minimal, ?_⟩
  · rw [next]
    exact Nat.mul_le_mul_left p previous
  · rw [Nat.primeFactors_mul hu.ne' (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow positive.ne' hp]

/-- Rescaling by the greatest power of a prime that remains strictly below a height. -/
theorem rescale_below {p u X : ℕ} (hp : p.Prime) (hu : 0 < u) (hX : u*p < X) :
    ∃ j : ℕ, 0 < j ∧ u*p^j < X ∧ X ≤ p*(u*p^j) ∧
      (∀ k, j < k → X ≤ u*p^k) ∧ (u*p^j).primeFactors = u.primeFactors ∪ {p} := by
  have existsAtLeast : ∃ k : ℕ, X ≤ u*p^k := by
    obtain ⟨k, h⟩ := powers_above hp hu X
    exact ⟨k, h.le⟩
  let k := Nat.find existsAtLeast
  have atLeast : X ≤ u*p^k := Nat.find_spec existsAtLeast
  have kTwo : 2 ≤ k := by
    by_contra! h
    have kSmall : k = 0 ∨ k = 1 := by omega
    rcases kSmall with eq | eq
    · rw [eq, pow_zero, mul_one] at atLeast
      have hUp : u ≤ u*p := by simpa using Nat.mul_le_mul_left u hp.pos
      omega
    · rw [eq, pow_one] at atLeast
      omega
  let j := k-1
  have jPos : 0 < j := by dsimp [j]; omega
  have jk : j+1 = k := by dsimp [j]; omega
  have below : u*p^j < X := by
    have h := Nat.find_min existsAtLeast (show j < k by omega)
    exact not_le.mp h
  have next : u*p^k = p*(u*p^j) := by rw [← jk, pow_succ]; ac_rfl
  refine ⟨j, jPos, below, by simpa only [next] using atLeast, ?_, ?_⟩
  · intro m hm
    exact atLeast.trans (Nat.mul_le_mul_left u (pow_le_pow_right' hp.one_lt.le (by omega)))
  · rw [Nat.primeFactors_mul hu.ne' (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow jPos.ne' hp]


private theorem log_le_twice_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have bound := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at bound
  linarith

/-- An elementary polynomial upper bound on the height of a given prime count. -/
theorem prime_count_polynomial_bound (n : ℕ) :
    n ≤ 16*((Nat.primesLE n).card + 2)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  let x : ℝ := n
  let count : ℝ := (Nat.primesLE n).card
  have xOne : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (show 1 ≤ n by omega)
  have xPos : 0 < x := by linarith
  have countNonneg : 0 ≤ count := by dsimp [count]; positivity
  have logTwo : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := (1/2 : ℝ)) (by norm_num)
    rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have low : x*Real.log 2 - Real.log (x+1) ≤ Chebyshev.psi x := by
    simpa only [x] using Chebyshev.psi_ge n
  have high : Chebyshev.psi x ≤ count*Real.log x := by
    simpa only [x, count, Nat.primesLE_card_eq_primeCounting] using
      Chebyshev.psi_le_primeCounting_mul_log n
  have logX := mul_le_mul_of_nonneg_left (log_le_twice_sqrt xPos) countNonneg
  have fourSqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have sqrtAdd : Real.sqrt (x+1) ≤ 2*Real.sqrt x := by
    calc
      Real.sqrt (x+1) ≤ Real.sqrt (4*x) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)), fourSqrt]
  have logAdd : Real.log (x+1) ≤ 4*Real.sqrt x := by
    have h := log_le_twice_sqrt (show 0 < x+1 by linarith)
    linarith
  have half : x*(1/2) ≤ x*Real.log 2 := mul_le_mul_of_nonneg_left logTwo xPos.le
  have simple : x ≤ (4*(count+2))*Real.sqrt x := by
    nlinarith [low, high, logX, logAdd, half]
  have sqrtPos := Real.sqrt_pos.2 xPos
  have square := Real.sq_sqrt xPos.le
  have cosq : Real.sqrt x * Real.sqrt x ≤ (4*(count+2))*Real.sqrt x := by
    simpa only [← pow_two, square] using simple
  have sqrtBound : Real.sqrt x ≤ 4*(count+2) := by
    by_contra! wrong
    exact (not_lt_of_ge cosq) (mul_lt_mul_of_pos_right wrong sqrtPos)
  have realBound : x ≤ 16*(count+2)^2 := by
    calc
      x = (Real.sqrt x)^2 := square.symm
      _ ≤ (4*(count+2))^2 := pow_le_pow_left₀ sqrtPos.le sqrtBound 2
      _ = 16*(count+2)^2 := by ring
  dsimp [x, count] at realBound
  exact_mod_cast realBound

end EnotsWolleyExchange

end

-- PrimeReciprocalBound.lean
section

namespace EnotsWolleyCofactors

open scoped BigOperators

private theorem div_le_floor_add_one (n p : ℕ) (hp : 0 < p) :
    (n:ℝ)/(p:ℝ) ≤ ((n/p : ℕ):ℝ)+1 := by
  have pPos : 0 < (p:ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ pPos).mpr
  have eq : ((n/p : ℕ):ℝ)*(p:ℝ) + ((n%p : ℕ):ℝ) = (n:ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.div_add_mod n p)
  have rem : ((n%p : ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast (Nat.mod_lt n hp).le
  nlinarith

private theorem floor_weighted_log_sum_le (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, ((n/p : ℕ):ℝ)*Real.log (p:ℝ)) ≤ (n:ℝ)*Real.log (n:ℝ) := by
  classical
  calc
    (∑ p ∈ Nat.primesLE n, ((n/p : ℕ):ℝ)*Real.log (p:ℝ)) =
        ∑ p ∈ Nat.primesLE n, ∑ k ∈ Finset.range n,
          if p ∣ k+1 then Real.log (p:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
    _ = ∑ k ∈ Finset.range n, ∑ p ∈ Nat.primesLE n,
        if p ∣ k+1 then Real.log (p:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range n, Real.log ((k+1:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      let primes := (Nat.primesLE n).filter (fun p => p ∣ k+1)
      have subset : primes ⊆ (k+1).primeFactors := by
        intro p hp
        obtain ⟨hp, div⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp, div, by omega⟩
      have divides : (primes.prod id : ℕ) ∣ k+1 :=
        (Finset.prod_dvd_prod_of_subset primes (k+1).primeFactors id subset).trans
          (Nat.prod_primeFactors_dvd (k+1))
      have prodPos : 0 < primes.prod id :=
        Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (subset hp)).pos
      have le : ((primes.prod id : ℕ):ℝ) ≤ ((k+1:ℕ):ℝ) := by
        exact_mod_cast (Nat.le_of_dvd (by omega) divides)
      have formula : (∑ p ∈ primes, Real.log (p:ℝ)) = Real.log ((primes.prod id : ℕ):ℝ) := by
        have ne (p : ℕ) (hp : p ∈ primes) : (p:ℝ) ≠ 0 := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (subset hp)).ne_zero
        simpa only [Nat.cast_prod, id_eq] using (Real.log_prod ne).symm
      rw [← Finset.sum_filter]
      change (∑ p ∈ primes, Real.log (p:ℝ)) ≤ _
      rw [formula]
      exact Real.log_le_log (by exact_mod_cast prodPos) le
    _ ≤ ∑ _ ∈ Finset.range n, Real.log (n:ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Real.log_le_log (by positivity)
      exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The log-weighted reciprocal prime sum is at most log n plus the Chebyshev constant. -/
theorem sum_prime_log_div_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ Nat.primesLE n, Real.log (p:ℝ)/(p:ℝ)) ≤ Real.log (n:ℝ)+Real.log 4 := by
  have nPos : 0 < (n:ℝ) := by exact_mod_cast hn
  have weighted : (n:ℝ)*(∑ p ∈ Nat.primesLE n, Real.log (p:ℝ)/(p:ℝ)) ≤
      (n:ℝ)*(Real.log (n:ℝ)+Real.log 4) := by
    calc
      _ = ∑ p ∈ Nat.primesLE n, ((n:ℝ)/(p:ℝ))*Real.log (p:ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ ∑ p ∈ Nat.primesLE n, (((n/p : ℕ):ℝ)+1)*Real.log (p:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have prime := Nat.prime_of_mem_primesLE hp
        have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast prime.one_lt.le
        exact mul_le_mul_of_nonneg_right (div_le_floor_add_one n p prime.pos) (Real.log_nonneg hp1)
      _ = (∑ p ∈ Nat.primesLE n, ((n/p : ℕ):ℝ)*Real.log (p:ℝ)) + Chebyshev.theta (n:ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ (n:ℝ)*Real.log (n:ℝ)+Real.log 4*(n:ℝ) :=
        add_le_add (floor_weighted_log_sum_le n) (Chebyshev.theta_le_log4_mul_x nPos.le)
      _ = _ := by ring
  by_contra! wrong
  exact (not_lt_of_ge weighted) (mul_lt_mul_of_pos_left wrong nPos)

private noncomputable def weightedPrimeSum (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, Real.log (p:ℝ)/(p:ℝ)

private noncomputable def primeReciprocalSum (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)

private noncomputable def summationByPartsDifference (n : ℕ) : ℝ :=
  primeReciprocalSum n - weightedPrimeSum n / Real.log (n:ℝ)

private theorem sum_primesLE_next (f : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ Nat.primesLE (n+1), f p) =
      (∑ p ∈ Nat.primesLE n, f p) + if (n+1).Prime then f (n+1) else 0 := by
  have outside : n+1 ∉ Nat.primesLE n := fun h => by have := Nat.le_of_mem_primesLE h; omega
  by_cases hp : (n+1).Prime
  · rw [Nat.primesLE_succ, if_pos hp, if_pos hp, Finset.sum_insert outside, add_comm]
  · rw [Nat.primesLE_succ, if_neg hp, if_neg hp, add_zero]

private theorem summation_step {n : ℕ} (hn : 2 ≤ n) :
    summationByPartsDifference (n+1) ≤ summationByPartsDifference n +
      (Real.log (Real.log ((n+1:ℕ):ℝ)) - Real.log (Real.log (n:ℝ))) +
      Real.log 4 * (1/Real.log (n:ℝ) - 1/Real.log ((n+1:ℕ):ℝ)) := by
  let a := Real.log (n:ℝ)
  let b := Real.log ((n+1:ℕ):ℝ)
  have nPos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have succPos : 0 < ((n+1:ℕ):ℝ) := by positivity
  have aPos : 0 < a := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have bPos : 0 < b := Real.log_pos (by exact_mod_cast (show 1 < n+1 by omega))
  have ab : a ≤ b := Real.log_le_log nPos (by exact_mod_cast Nat.le_succ n)
  have diff : summationByPartsDifference (n+1) =
      summationByPartsDifference n + weightedPrimeSum n*(1/a-1/b) := by
    unfold summationByPartsDifference weightedPrimeSum primeReciprocalSum
    simp only [sum_primesLE_next]
    have aNe : Real.log (n:ℝ) ≠ 0 := aPos.ne'
    have bNe : Real.log ((n+1:ℕ):ℝ) ≠ 0 := bPos.ne'
    by_cases hp : (n+1).Prime
    · simp only [if_pos hp]
      dsimp [a,b]
      field_simp [aNe, bNe, succPos.ne']
      ring
    · simp only [if_neg hp, add_zero]
      dsimp [a,b]
      ring
  have coef : 0 ≤ 1/a-1/b :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) aPos ab)
  have formalBound : weightedPrimeSum n ≤ a+Real.log 4 :=
    sum_prime_log_div_le (show 0 < n by omega)
  have compared := mul_le_mul_of_nonneg_right formalBound coef
  have logarithm : 1-a/b ≤ Real.log b-Real.log a := by
    have h := Real.log_le_sub_one_of_pos (div_pos aPos bPos)
    rw [Real.log_div aPos.ne' bPos.ne'] at h
    linarith
  have linearized : a*(1/a-1/b) = 1-a/b := by field_simp [aPos.ne', bPos.ne']
  have bound : weightedPrimeSum n*(1/a-1/b) ≤
      (Real.log b-Real.log a)+Real.log 4*(1/a-1/b) := by
    calc
      _ ≤ (a+Real.log 4)*(1/a-1/b) := compared
      _ = (1-a/b)+Real.log 4*(1/a-1/b) := by rw [add_mul, linearized]
      _ ≤ _ := add_le_add logarithm le_rfl
  change summationByPartsDifference (n+1) ≤ summationByPartsDifference n +
    (Real.log b-Real.log a)+Real.log 4*(1/a-1/b)
  rw [diff]
  linarith

private theorem summation_by_parts_bound {n : ℕ} (hn : 2 ≤ n) :
    summationByPartsDifference n ≤ Real.log (Real.log (n:ℝ)) - Real.log (Real.log 2) +
      Real.log 4 * (1/Real.log 2 - 1/Real.log (n:ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have two : Nat.primesLE 2 = {2} := by decide
    unfold summationByPartsDifference primeReciprocalSum weightedPrimeSum
    rw [two]
    simp only [Finset.sum_singleton, Nat.cast_ofNat, sub_self, mul_zero, add_zero]
    have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp [logPos.ne']
    ring_nf
    norm_num
  | succ n hn ih =>
    have step := summation_step hn
    linarith [ih, step]

/-- An elementary Mertens upper bound for the reciprocal prime sum. -/
theorem sum_prime_reciprocal_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)) ≤
      Real.log (Real.log (n:ℝ)) + (1 - Real.log (Real.log 2) + Real.log 4 / Real.log 2) := by
  have logPos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have weighted : weightedPrimeSum n ≤ Real.log (n:ℝ)+Real.log 4 :=
    sum_prime_log_div_le (show 0 < n by omega)
  have normalized := div_le_div_of_nonneg_right weighted logPos.le
  rw [add_div, div_self logPos.ne'] at normalized
  have step := summation_by_parts_bound hn
  unfold summationByPartsDifference primeReciprocalSum at step
  have h2 : Real.log 4 * (1/Real.log 2 - 1/Real.log (n:ℝ)) =
      Real.log 4/Real.log 2 - Real.log 4/Real.log (n:ℝ) := by ring
  rw [h2] at step
  linarith


private theorem sum_prime_reciprocal_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)^2) ≤ 1-1/(n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Nat.primesLE 1 = ∅ := by decide
    rw [h]
    norm_num
  | succ n hn ih =>
    have nPos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have sPos : 0 < ((n+1:ℕ):ℝ) := by positivity
    have le : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
    have delta : (1:ℝ)/(((n+1:ℕ):ℝ)^2) ≤ 1/(n:ℝ)-1/((n+1:ℕ):ℝ) := by
      calc
        _ ≤ 1/((n:ℝ)*((n+1:ℕ):ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos nPos sPos)
            (by rw [pow_two]; exact mul_le_mul_of_nonneg_right le sPos.le)
        _ = _ := by field_simp [nPos.ne', sPos.ne']; push_cast; ring
    have addBound :
        (if (n+1).Prime then (1:ℝ)/(((n+1:ℕ):ℝ)^2) else 0) ≤
          (1:ℝ)/(((n+1:ℕ):ℝ)^2) := by
      by_cases hp : (n+1).Prime
      · simp [hp]
      · rw [if_neg hp]
        positivity
    rw [sum_primesLE_next]
    linarith

/-- A finite Euler product bounds reciprocal powers of integers supported on its primes. -/
theorem sum_supported_reciprocal_powers_le (X : ℕ) {support values : Finset ℕ} {α : ℝ}
    (negative : α < 0)
    (prime : ∀ p ∈ support, p.Prime)
    (valid : ∀ c ∈ values, 0 < c ∧ c ≤ X ∧ c.primeFactors ⊆ support) :
    (∑ c ∈ values, (c:ℝ)^α) ≤
      ∏ p : ↥support, (1-((p:ℕ):ℝ)^α)⁻¹ := by
  classical
  let exponents (c : ℕ) (p : ↥support) := c.factorization p
  let q (p : ↥support) : ℝ := ((p:ℕ):ℝ)^α
  change (∑ c ∈ values, (c:ℝ)^α) ≤ ∏ p : ↥support, (1-q p)⁻¹
  have product (c : ℕ) (hc : c ∈ values) :
      (∏ p : ↥support, (p:ℕ)^exponents c p) = c := by
    change (∏ p : ↥support, (p:ℕ)^c.factorization p) = c
    rw [← Finset.prod_subtype support (fun _ => Iff.rfl) (fun p => p^c.factorization p)]
    have same :
        (∏ p ∈ c.primeFactors, p^c.factorization p) =
          ∏ p ∈ support, p^c.factorization p := by
      apply Finset.prod_subset (valid c hc).2.2
      intro p _ outside
      have zero : c.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using outside)
      simp [zero]
    exact same.symm.trans (Nat.prod_primeFactors_pow_factorization (valid c hc).1.ne').symm
  have unique : Set.InjOn exponents (↑values : Set ℕ) := by
    intro c hc d hd eq
    rw [← product c hc, ← product d hd, eq]
  have contained : values.image exponents ⊆
      Fintype.piFinset (fun _ : ↥support => Finset.range (X+1)) := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    apply Fintype.mem_piFinset.mpr
    intro p
    apply Finset.mem_range.mpr
    exact (Nat.factorization_lt p (valid c hc).1.ne').trans_le
      (Nat.le_succ_of_le (valid c hc).2.1)
  have factors (c : ℕ) (hc : c ∈ values) :
      (∏ p : ↥support, (q p)^exponents c p) = (c:ℝ)^α := by
    have term (p : ↥support) :
        (q p)^exponents c p = (((p:ℕ)^exponents c p:ℕ):ℝ)^α := by
      rw [Nat.cast_pow]
      have nonneg : 0 ≤ ((p:ℕ):ℝ) := by positivity
      change (((p:ℕ):ℝ)^α)^exponents c p = _
      calc
        _ = ((p:ℕ):ℝ)^(α*(exponents c p:ℝ)) := by
          rw [Real.rpow_mul nonneg, Real.rpow_natCast]
        _ = ((p:ℕ):ℝ)^((exponents c p:ℝ)*α) := by rw [mul_comm]
        _ = _ := by rw [Real.rpow_mul nonneg, Real.rpow_natCast]
    simp_rw [term]
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity), ← Nat.cast_prod, product c hc]
  calc
    _ = ∑ a ∈ values.image exponents, ∏ p : ↥support, (q p)^a p := by
      rw [Finset.sum_image unique]
      exact Finset.sum_congr rfl fun c hc => (factors c hc).symm
    _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : ↥support => Finset.range (X+1)),
        ∏ p : ↥support, (q p)^a p :=
      Finset.sum_le_sum_of_subset_of_nonneg contained (fun _ _ _ => by positivity)
    _ = ∏ p : ↥support, ∑ i ∈ Finset.range (X+1), (q p)^i := by
      rw [← Finset.prod_univ_sum]
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
      intro p _
      have greater : 1 < ((p:ℕ):ℝ) := by exact_mod_cast (prime p p.property).one_lt
      have qLt : q p < 1 := Real.rpow_lt_one_of_one_lt_of_neg greater negative
      rw [← one_div]
      apply (le_div_iff₀ (sub_pos.mpr qLt)).mpr
      rw [geom_sum_mul_neg]
      have nonneg : 0 ≤ (q p)^(X+1) := by positivity
      linarith

private theorem neg_log_density_factor_le {p : ℕ} (hp : p.Prime) :
    - Real.log (1-(1:ℝ)/(p:ℝ)) ≤ 1/(p:ℝ)+2/(p:ℝ)^2 := by
  let x := (1:ℝ)/(p:ℝ)
  have pTwo : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have xLe : x ≤ (1:ℝ)/2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) pTwo
  have xPos : 0 < 1-x := by linarith
  have invBound : (1-x)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ xPos).mpr (by linarith)
  have estimate := Real.log_le_sub_one_of_pos (inv_pos.mpr xPos)
  rw [Real.log_inv] at estimate
  have equal : (1-x)⁻¹-1 = x+x^2*(1-x)⁻¹ := by
    field_simp [xPos.ne']
    ring
  have rem : x^2*(1-x)⁻¹ ≤ x^2*2 := mul_le_mul_of_nonneg_left invBound (sq_nonneg _)
  rw [equal] at estimate
  have b : -Real.log (1-x) ≤ x+2*x^2 := by linarith
  simpa only [x, div_pow, one_pow, mul_one_div] using b

private theorem prime_density_factor_pos {p : ℕ} (hp : p.Prime) : 0 < (1:ℝ)-1/(p:ℝ) := by
  have pOne : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))

private theorem neg_log_prime_density_le {n : ℕ} (hn : 1 ≤ n) :
    -Real.log (∏ p ∈ Nat.primesLE n, ((1:ℝ)-1/(p:ℝ))) ≤
      (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ))+2 := by
  have prime (p : ℕ) (hp : p ∈ Nat.primesLE n) : p.Prime := Nat.prime_of_mem_primesLE hp
  rw [Real.log_prod (fun p hp => (prime_density_factor_pos (prime p hp)).ne'), ← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE n, ((1:ℝ)/(p:ℝ)+2/(p:ℝ)^2) :=
      Finset.sum_le_sum fun p hp => neg_log_density_factor_le (prime p hp)
    _ = (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)) +
        2*(∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ)^2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ _ := by
      have squares := sum_prime_reciprocal_sq_le hn
      have invNonneg : 0 ≤ (1:ℝ)/(n:ℝ) := by positivity
      linarith

/-- The small-prime Euler product is bounded below by a positive multiple of the inverse log. -/
theorem small_prime_density_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C/Real.log (n:ℝ) ≤ ∏ p ∈ Nat.primesLE n, ((1:ℝ)-1/(p:ℝ)) := by
  let B := 1 - Real.log (Real.log 2) + Real.log 4 / Real.log 2
  refine ⟨Real.exp (-(B+2)), Real.exp_pos _, ?_⟩
  intro n hn
  let product := ∏ p ∈ Nat.primesLE n, ((1:ℝ)-1/(p:ℝ))
  have productPos : 0 < product := Finset.prod_pos fun _ hp =>
    prime_density_factor_pos (Nat.prime_of_mem_primesLE hp)
  have estimate : -Real.log product ≤ Real.log (Real.log (n:ℝ)) + B+2 :=
    (neg_log_prime_density_le (by omega)).trans
      (add_le_add (sum_prime_reciprocal_le hn) le_rfl)
  have finalLog : -(B+2)-Real.log (Real.log (n:ℝ)) ≤ Real.log product := by linarith
  have logPos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have final := Real.exp_le_exp.mpr finalLog
  rwa [Real.exp_sub, Real.exp_log logPos, Real.exp_log productPos] at final

/-- The harmonic sum supplies the lower bound for the reciprocal sum over primes. -/
theorem sum_prime_reciprocal_ge {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log (n:ℝ))-2 ≤ ∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ) := by
  let support := Nat.primesLE n
  let product := ∏ p ∈ support, ((1:ℝ)-1/(p:ℝ))
  have valid (c : ℕ) (hc : c ∈ Finset.Icc 1 n) :
      0 < c ∧ c ≤ n ∧ c.primeFactors ⊆ support := by
    obtain ⟨pos, le⟩ := Finset.mem_Icc.mp hc
    refine ⟨pos, le, ?_⟩
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd pos (Nat.dvd_of_mem_primeFactors hp)).trans le, Nat.prime_of_mem_primeFactors hp⟩
  have euler : (∑ c ∈ Finset.Icc 1 n, (1:ℝ)/(c:ℝ)) ≤ product⁻¹ := by
    have bound := sum_supported_reciprocal_powers_le n (α := -1) (by norm_num)
      (fun _ => Nat.prime_of_mem_primesLE) valid
    have expInv (x : ℕ) : (x:ℝ)^(-1:ℝ) = 1/(x:ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div]
    simp_rw [expInv] at bound
    rw [Finset.prod_inv_distrib] at bound
    have productEq : product = (∏ p : ↥support, ((1:ℝ)-1/((p:ℕ):ℝ))) :=
      Finset.prod_subtype support (fun _ => Iff.rfl) (fun p => (1:ℝ)-1/(p:ℝ))
    rw [productEq]
    exact bound
  have nOne : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have lower : Real.log (n:ℝ) ≤ ∑ c ∈ Finset.Icc 1 n, (1:ℝ)/(c:ℝ) := by
    calc
      _ ≤ Real.log ((n+1:ℕ):ℝ) := Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
      _ ≤ (harmonic n:ℝ) := log_add_one_le_harmonic n
      _ = _ := by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  have lg : Real.log (Real.log (n:ℝ)) ≤ Real.log product⁻¹ :=
    Real.log_le_log (Real.log_pos nOne) (lower.trans euler)
  rw [Real.log_inv] at lg
  have estimate : -Real.log product ≤ (∑ p ∈ Nat.primesLE n, (1:ℝ)/(p:ℝ))+2 :=
    neg_log_prime_density_le (by omega)
  linarith

/-- The reciprocal sum over a prime interval differs from its log-log difference by a uniform constant. -/
theorem prime_interval_reciprocal_error_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y z : ℕ, 2 ≤ y → y ≤ z →
      |(∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1:ℝ)/(p:ℝ)) -
        (Real.log (Real.log (z:ℝ))-Real.log (Real.log (y:ℝ)))| ≤ C := by
  let B := 1 - Real.log (Real.log 2) + Real.log 4 / Real.log 2
  refine ⟨|B|+2, by positivity, ?_⟩
  intro y z yTwo yz
  have zTwo : 2 ≤ z := yTwo.trans yz
  have included : Nat.primesLE y ⊆ Nat.primesLE z := by
    intro p hp
    obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans yz, prime⟩
  have interval : (Finset.Ioc y z).filter Nat.Prime = Nat.primesLE z \ Nat.primesLE y := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hy, hz⟩, pp⟩
      exact ⟨⟨hz, pp⟩, fun h => (not_le_of_gt hy) h.1⟩
    · rintro ⟨⟨hz, pp⟩, h⟩
      exact ⟨⟨lt_of_not_ge (fun hy => h ⟨hy, pp⟩), hz⟩, pp⟩
  have split :
      (∑ p ∈ Nat.primesLE z, (1:ℝ)/(p:ℝ)) =
        (∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1:ℝ)/(p:ℝ)) +
          ∑ p ∈ Nat.primesLE y, (1:ℝ)/(p:ℝ) := by
    rw [interval, Finset.sum_sdiff included]
  have yLower := sum_prime_reciprocal_ge yTwo
  have zLower := sum_prime_reciprocal_ge zTwo
  have yUpper : (∑ p ∈ Nat.primesLE y, (1:ℝ)/(p:ℝ)) ≤ Real.log (Real.log (y:ℝ))+B :=
    sum_prime_reciprocal_le yTwo
  have zUpper : (∑ p ∈ Nat.primesLE z, (1:ℝ)/(p:ℝ)) ≤ Real.log (Real.log (z:ℝ))+B :=
    sum_prime_reciprocal_le zTwo
  exact abs_le.mpr ⟨by linarith [le_abs_self B], by linarith [le_abs_self B]⟩

end EnotsWolleyCofactors

end

-- ModulusDensity.lean
section

namespace EnotsWolleyCofactors

open scoped BigOperators

/-- For every positive exponent, the number of subsets of prime factors is bounded by that power
of the modulus up to a constant. -/
theorem prime_divisor_subsets_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (2:ℝ)^n.primeFactors.card ≤ C*(n:ℝ)^ε := by
  let M := ⌈(2:ℝ)^ε⁻¹⌉₊
  refine ⟨(2:ℝ)^(M+1), by positivity, ?_⟩
  intro n hn
  let small := n.primeFactors.filter fun p => p ≤ M
  let large := n.primeFactors.filter fun p => ¬ p ≤ M
  have count : small.card+large.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := n.primeFactors) (fun p => p ≤ M)
  have smallBound : small.card ≤ M+1 := by
    have sub : small ⊆ Finset.range (M+1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
    simpa using Finset.card_le_card sub
  have smallPow : (2:ℝ)^small.card ≤ (2:ℝ)^(M+1) :=
    pow_le_pow_right₀ (by norm_num) smallBound
  have largePow : (2:ℝ)^large.card ≤ ∏ p ∈ large, (p:ℝ)^ε := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      norm_num
    · intro p hp
      have above : M ≤ p := (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2).le
      have realAbove : (2:ℝ)^ε⁻¹ ≤ (p:ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast above)
      have lower := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) realAbove hε.le
      rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hε.ne', Real.rpow_one] at lower
  have hprod : (large.prod id : ℕ) ∣ n :=
    (Finset.prod_dvd_prod_of_subset large n.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  have productBound : ((large.prod id : ℕ) : ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (Nat.le_of_dvd hn hprod)
  have prodCast : (∏ p ∈ large, (p:ℝ)^ε) = ((large.prod id : ℕ) : ℝ)^ε := by
    rw [Real.finsetProd_rpow]
    · simp only [Nat.cast_prod, id_eq]
    · intro p hp
      positivity
  have largeBound := largePow.trans (prodCast ▸
    Real.rpow_le_rpow (by positivity) productBound hε.le)
  rw [← count, pow_add]
  exact mul_le_mul smallPow largeBound (by positivity) (by positivity)


/-- Logarithmic bound for the number of excluded primes of a positive modulus. -/
theorem prime_divisor_card_mul_log_two {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card:ℝ)*Real.log 2 ≤ Real.log (n:ℝ) := by
  have natBound : 2^n.primeFactors.card ≤ n := by
    calc
      2^n.primeFactors.card = ∏ p ∈ n.primeFactors, (2:ℕ) := by rw [Finset.prod_const]
      _ ≤ n.primeFactors.prod id := Finset.prod_le_prod' fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have realBound : (2:ℝ)^n.primeFactors.card ≤ (n:ℝ) := by exact_mod_cast natBound
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) realBound

/-- A polynomial modulus contributes a subpower inclusion-exclusion error, uniformly in the modulus. -/
theorem polynomial_modulus_subsets_le_rpow {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (D : ℕ), 1 ≤ X → 0 < D → (D:ℝ) ≤ A*X^k →
      (2:ℝ)^D.primeFactors.card ≤ C*X^δ := by
  let ε := δ/((k:ℝ)+1)
  have kpos : 0 < (k:ℝ)+1 := by positivity
  have epos : 0 < ε := div_pos hδ kpos
  have exponent : (k:ℝ)*ε ≤ δ := by
    have he : ((k:ℝ)+1)*ε = δ := by unfold ε; field_simp
    nlinarith
  obtain ⟨B, hB, hbound⟩ := prime_divisor_subsets_le_rpow epos
  refine ⟨B*A^ε, mul_pos hB (Real.rpow_pos_of_pos hA _), ?_⟩
  intro X D hX hD size
  have xNonneg : 0 ≤ X := (by norm_num : (0:ℝ) ≤ 1).trans hX
  calc
    (2:ℝ)^D.primeFactors.card ≤ B*(D:ℝ)^ε := hbound D hD
    _ ≤ B*(A*X^k)^ε :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) size epos.le) hB.le
    _ = (B*A^ε)*X^((k:ℝ)*ε) := by
      rw [Real.mul_rpow hA.le (by positivity), Real.rpow_mul xNonneg, Real.rpow_natCast]
      ring
    _ ≤ (B*A^ε)*X^δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX exponent) (by positivity)


private theorem one_sub_sum_le_product {s : Finset ℕ} {f : ℕ → ℝ}
    (nonnegative : ∀ r ∈ s, 0 ≤ f r) (bounded : ∀ r ∈ s, f r ≤ 1) :
    1 - ∑ r ∈ s, f r ≤ ∏ r ∈ s, (1-f r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have aMem := Finset.mem_insert_self a s
    have hnon : ∀ r ∈ s, 0 ≤ f r := fun r hr => nonnegative r (Finset.mem_insert_of_mem hr)
    have hle : ∀ r ∈ s, f r ≤ 1 := fun r hr => bounded r (Finset.mem_insert_of_mem hr)
    have sumPos : 0 ≤ ∑ r ∈ s, f r := Finset.sum_nonneg hnon
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have first :
        1-(f a+∑ r ∈ s, f r) ≤ (1-f a)*(1-∑ r ∈ s, f r) := by
      nlinarith [mul_nonneg (nonnegative a aMem) sumPos]
    exact first.trans (mul_le_mul_of_nonneg_left (ih hnon hle) (sub_nonneg.mpr (bounded a aMem)))

private theorem prime_density_factor_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ (1:ℝ)-1/(p:ℝ) := by
  have pPos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have pOne : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  exact sub_nonneg.mpr ((div_le_iff₀ pPos).mpr (by simpa using pOne))

/-- Under a logarithmic size bound, primes beyond the cutoff reduce the density by at most half. -/
theorem modulus_density_ge_half_cutoff {D Y : ℕ} (dPos : 0 < D) (yGe : 2 ≤ Y)
    (height : 2*Real.log (D:ℝ) ≤ (Y:ℝ)*Real.log (Y:ℝ)) :
    (∏ p ∈ Nat.primesLE Y, ((1:ℝ)-1/(p:ℝ)))/2 ≤
      ∏ p ∈ D.primeFactors, ((1:ℝ)-1/(p:ℝ)) := by
  let small := D.primeFactors.filter (fun p => p ≤ Y)
  let large := D.primeFactors.filter (fun p => ¬ p ≤ Y)
  have smallSubset : small ⊆ Nat.primesLE Y := by
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Finset.mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩
  have smallBound :
      (∏ p ∈ Nat.primesLE Y, ((1:ℝ)-1/(p:ℝ))) ≤
        ∏ p ∈ small, ((1:ℝ)-1/(p:ℝ)) := by
    apply Finset.prod_le_prod_of_subset_of_le_one smallSubset
    · intro p hp
      exact prime_density_factor_nonneg (Nat.prime_of_mem_primesLE hp)
    · intro p hp _
      have nonnegative : 0 ≤ (1:ℝ)/(p:ℝ) := by positivity
      linarith
  have bigPrime (p : ℕ) (hp : p ∈ large) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have beyond (p : ℕ) (hp : p ∈ large) : (Y:ℝ) ≤ (p:ℝ) := by
    exact_mod_cast (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2).le
  have realY : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have logY : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have prodPos : 0 < large.prod id := Finset.prod_pos fun p hp => (bigPrime p hp).pos
  have div : (large.prod id : ℕ) ∣ D :=
    (Finset.prod_dvd_prod_of_subset large D.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd D)
  have prodLe : ((large.prod id : ℕ):ℝ) ≤ (D:ℝ) := by
    exact_mod_cast Nat.le_of_dvd dPos div
  have logShape :
      Real.log ((large.prod id : ℕ):ℝ) = ∑ p ∈ large, Real.log (p:ℝ) := by
    have hne (p : ℕ) (hp : p ∈ large) : (p:ℝ) ≠ 0 := by
      exact_mod_cast (bigPrime p hp).ne_zero
    simpa only [Nat.cast_prod, id_eq] using (Real.log_prod hne)
  have logCount : (large.card:ℝ)*Real.log (Y:ℝ) ≤ Real.log (D:ℝ) := by
    calc
      _ = ∑ _ ∈ large, Real.log (Y:ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ large, Real.log (p:ℝ) :=
        Finset.sum_le_sum fun p hp => Real.log_le_log realY (beyond p hp)
      _ = Real.log ((large.prod id : ℕ):ℝ) := logShape.symm
      _ ≤ _ := Real.log_le_log (by exact_mod_cast prodPos) prodLe
  have scaled : (large.card:ℝ)*Real.log (Y:ℝ) ≤ ((Y:ℝ)/2)*Real.log (Y:ℝ) := by
    nlinarith [logCount, height]
  have half : (large.card:ℝ) ≤ (Y:ℝ)/2 := by
    by_contra! wrong
    exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_right wrong logY)
  have tailsum : (∑ p ∈ large, (1:ℝ)/(p:ℝ)) ≤ (1:ℝ)/2 := by
    calc
      _ ≤ ∑ _ ∈ large, (1:ℝ)/(Y:ℝ) :=
        Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_left (by norm_num) realY (beyond p hp)
      _ = (large.card:ℝ)/(Y:ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := (div_le_iff₀ realY).mpr (by linarith)
  have tailProduct : (1/2:ℝ) ≤ ∏ p ∈ large, ((1:ℝ)-1/(p:ℝ)) := by
    have h := one_sub_sum_le_product (s := large) (f := fun p => (1:ℝ)/(p:ℝ))
      (fun _ _ => by positivity)
      (fun p hp => sub_nonneg.mp (prime_density_factor_nonneg (bigPrime p hp)))
    linarith
  have allPos : 0 ≤ ∏ p ∈ Nat.primesLE Y, ((1:ℝ)-1/(p:ℝ)) :=
    Finset.prod_nonneg fun p hp => prime_density_factor_nonneg (Nat.prime_of_mem_primesLE hp)
  have smallNonneg : 0 ≤ ∏ p ∈ small, ((1:ℝ)-1/(p:ℝ)) := allPos.trans smallBound
  calc
    _ = (∏ p ∈ Nat.primesLE Y, ((1:ℝ)-1/(p:ℝ)))*(1/2) := by ring
    _ ≤ (∏ p ∈ small, ((1:ℝ)-1/(p:ℝ))) * ∏ p ∈ large, ((1:ℝ)-1/(p:ℝ)) :=
      mul_le_mul smallBound tailProduct (by norm_num) smallNonneg
    _ = _ := Finset.prod_filter_mul_prod_filter_not _ _ _


/-- The coprime density of a polynomially bounded modulus is at least a constant over log log X. -/
theorem polynomial_modulus_density_lower {A : ℝ} (hA : 0 < A) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (D : ℕ), 1 ≤ X →
      2 ≤ Real.log X → 2*(max 0 (Real.log A)+(k:ℝ)) ≤ Real.log (Real.log X) →
      0 < D → (D:ℝ) ≤ A*X^k →
      C / Real.log (Real.log X) ≤ ∏ p ∈ D.primeFactors, ((1:ℝ)-1/(p:ℝ)) := by
  obtain ⟨B, hB, smallBound⟩ := small_prime_density_lower
  refine ⟨B/4, by positivity, ?_⟩
  intro X D xOne xLarge xHuge dPos size
  let L := Real.log X
  let Y := ⌈L⌉₊
  let M := max 0 (Real.log A)+(k:ℝ)
  have xPos : 0 < X := (by norm_num : (0:ℝ)<1).trans_le xOne
  have lPos : 0 < L := by dsimp [L]; linarith
  have yLower : L ≤ (Y:ℝ) := Nat.le_ceil _
  have yTwo : 2 ≤ Y := by exact_mod_cast (xLarge.trans yLower)
  have yPos : 0 < (Y:ℝ) := lPos.trans_le yLower
  have logLPos : 0 < Real.log L := Real.log_pos (by dsimp [L]; linarith)
  have logYlower : Real.log L ≤ Real.log (Y:ℝ) := Real.log_le_log lPos yLower
  have logYpos : 0 < Real.log (Y:ℝ) := logLPos.trans_le logYlower
  have yUpper : (Y:ℝ) ≤ 2*L := by
    have h := Nat.ceil_lt_add_one lPos.le
    change (Y:ℝ) < L+1 at h
    change 2 ≤ L at xLarge
    linarith
  have logYupper : Real.log (Y:ℝ) ≤ 2*Real.log L := by
    have h := Real.log_le_log yPos yUpper
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) lPos.ne'] at h
    have lower := Real.log_le_log (by norm_num : (0:ℝ)<2) xLarge
    change Real.log 2 ≤ Real.log L at lower
    linarith
  have logD : Real.log (D:ℝ) ≤ Real.log A+(k:ℝ)*L := by
    have tmp := Real.log_le_log (by exact_mod_cast dPos : (0:ℝ)<(D:ℝ)) size
    rwa [Real.log_mul hA.ne' (pow_ne_zero _ xPos.ne'), Real.log_pow] at tmp
  have lowerM : Real.log A ≤ (max 0 (Real.log A))*L := by
    have cPos : 0 ≤ max 0 (Real.log A) := le_max_left _ _
    have cLe : Real.log A ≤ max 0 (Real.log A) := le_max_right _ _
    change 2 ≤ L at xLarge
    nlinarith [mul_nonneg cPos (show 0 ≤ L-1 by linarith)]
  have logDM : Real.log (D:ℝ) ≤ M*L := by dsimp [M]; nlinarith [logD, lowerM]
  have cutoff : 2*Real.log (D:ℝ) ≤ (Y:ℝ)*Real.log (Y:ℝ) := by
    calc
      _ ≤ (2*M)*L := by linarith [logDM]
      _ ≤ Real.log L*L := mul_le_mul_of_nonneg_right xHuge lPos.le
      _ ≤ Real.log (Y:ℝ)*(Y:ℝ) := mul_le_mul logYlower yLower lPos.le logYpos.le
      _ = _ := mul_comm _ _
  change (B/4)/Real.log L ≤ ∏ p ∈ D.primeFactors, ((1:ℝ)-1/(p:ℝ))
  calc
    _ = (B/(2*Real.log L))/2 := by ring
    _ ≤ (B/Real.log (Y:ℝ))/2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hB.le logYpos logYupper) (by norm_num)
    _ ≤ (∏ p ∈ Nat.primesLE Y, ((1:ℝ)-1/(p:ℝ)))/2 :=
      div_le_div_of_nonneg_right (smallBound Y yTwo) (by norm_num)
    _ ≤ _ := modulus_density_ge_half_cutoff dPos yTwo cutoff

open Filter

/-- The finite cofactor estimate yields a lower bound of order H divided by log log H. -/
theorem cofactor_estimate_yields_population {A : ℝ} (hA : 0 < A) (k : ℕ) {p : ℕ}
    (hp : 0 < p) (anchor : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ (D F : ℕ),
      0 < D → (D:ℝ) ≤ A*(H:ℝ)^k →
      (((H-1)/p:ℕ):ℝ) *
          (∏ r ∈ D.primeFactors, ((1:ℝ)-1/(r:ℝ))) ≤
        (F:ℝ)+(anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card →
      C*(H:ℝ)/Real.log (Real.log (H:ℝ)) ≤ (F:ℝ) := by
  obtain ⟨D₀, hD₀, density⟩ := polynomial_modulus_density_lower hA k
  obtain ⟨B, hB, subsets⟩ := polynomial_modulus_subsets_le_rpow
    (show 0 < (1/2:ℝ) by norm_num) hA k
  have pPos : 0 < (p:ℝ) := by exact_mod_cast hp
  let K := D₀/(2*(p:ℝ))
  let E := (anchor:ℝ)+1+B
  have Kpos : 0 < K := div_pos hD₀ (by positivity)
  have Epos : 0 < E := by dsimp [E]; positivity
  refine ⟨K/2, by positivity, ?_⟩
  have tNat : Tendsto (fun h : ℕ => (h:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun h : ℕ => Real.log (h:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tNat
  have tDouble : Tendsto (fun h : ℕ => Real.log (Real.log (h:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tLog
  have tFourth : Tendsto (fun h : ℕ => (h:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)).comp tNat
  filter_upwards [eventually_ge_atTop (2*(p+1)),
    tendsto_atTop.1 tLog (2:ℝ),
    tendsto_atTop.1 tDouble (2*(max 0 (Real.log A)+(k:ℝ))),
    tendsto_atTop.1 tFourth (8*E/K)] with H big logBig loglogBig fourthBig
  intro D F dPos size finite
  let x : ℝ := H
  let ll := Real.log (Real.log x)
  let ρ := ∏ r ∈ D.primeFactors, ((1:ℝ)-1/(r:ℝ))
  have xOne : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ H by omega)
  have xPos : 0 < x := (by norm_num : (0:ℝ)<1).trans_le xOne
  have llPos : 0 < ll := Real.log_pos (by change 1 < Real.log (H:ℝ); linarith)
  have dLower : D₀/ll ≤ ρ := density x D xOne logBig loglogBig dPos size
  have eq : (((H-1)/p:ℕ):ℝ)*(p:ℝ)+(((H-1)%p:ℕ):ℝ) = x-1 := by
    have h : (((H-1)/p:ℕ):ℝ)*(p:ℝ)+(((H-1)%p:ℕ):ℝ) = ((H-1:ℕ):ℝ) := by
      exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.div_add_mod (H-1) p)
    rwa [Nat.cast_sub (show 1 ≤ H by omega), Nat.cast_one] at h
  have rem : (((H-1)%p:ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast (Nat.mod_lt (H-1) hp).le
  have bigReal : 2*((p:ℝ)+1) ≤ x := by dsimp [x]; exact_mod_cast big
  have qLower : x/(2*(p:ℝ)) ≤ (((H-1)/p:ℕ):ℝ) :=
    (div_le_iff₀ (by positivity : 0 < 2*(p:ℝ))).mpr (by nlinarith [eq, rem, bigReal])
  have lower : K*x/ll ≤ (((H-1)/p:ℕ):ℝ)*ρ := by
    calc
      _ = (x/(2*(p:ℝ)))*(D₀/ll) := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul qLower dLower (by positivity) (by positivity)
  have lp : ll ≤ 4*x^(1/4:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos xPos (1/4:ℝ))
    rw [Real.log_rpow xPos] at h
    have upper := Real.log_le_sub_one_of_pos (show 0 < Real.log x by
      change 0 < Real.log (H:ℝ); linarith)
    dsimp [ll]
    linarith
  have halfPow : 1 ≤ x^(1/2:ℝ) := Real.one_le_rpow xOne (by norm_num)
  have countUpper : (2:ℝ)^D.primeFactors.card ≤ B*x^(1/2:ℝ) :=
    subsets x D xOne dPos size
  have posOffset : 0 ≤ (anchor:ℝ)+1 := by positivity
  have errorBound : (anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card ≤ E*x^(1/2:ℝ) :=
    calc
      _ ≤ ((anchor:ℝ)+1)*x^(1/2:ℝ)+B*x^(1/2:ℝ) :=
        add_le_add (by simpa using mul_le_mul_of_nonneg_left halfPow posOffset) countUpper
      _ = _ := by dsimp [E]; ring
  have factorLe : 4*E ≤ (K/2)*x^(1/4:ℝ) := by
    change 8*E/K ≤ x^(1/4:ℝ) at fourthBig
    have scaled := (div_le_iff₀ Kpos).mp fourthBig
    nlinarith
  have errorScaled : ((anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card)*ll ≤ (K/2)*x := by
    calc
      _ ≤ (E*x^(1/2:ℝ))*(4*x^(1/4:ℝ)) := mul_le_mul errorBound lp llPos.le (by positivity)
      _ = (4*E)*x^(3/4:ℝ) := by
        have eqPow : x^(1/2:ℝ)*x^(1/4:ℝ) = x^(3/4:ℝ) := by rw [← Real.rpow_add xPos]; norm_num
        calc
          _ = (4*E)*(x^(1/2:ℝ)*x^(1/4:ℝ)) := by ring
          _ = _ := by rw [eqPow]
      _ ≤ ((K/2)*x^(1/4:ℝ))*x^(3/4:ℝ) :=
        mul_le_mul_of_nonneg_right factorLe (Real.rpow_nonneg xPos.le _)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add xPos]; norm_num
  have errorCut := (le_div_iff₀ llPos).mpr errorScaled
  change (((H-1)/p:ℕ):ℝ)*ρ ≤ (F:ℝ)+(anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card at finite
  change (K/2)*x/ll ≤ (F:ℝ)
  have diff : K*x/ll-(K/2)*x/ll = (K/2)*x/ll := by ring
  linarith [lower.trans finite, errorCut, diff]

end EnotsWolleyCofactors

end

-- PrimeExchange.lean
section

namespace EnotsWolleyExchange

/-- The prime divisors above the chosen threshold. -/
def largeFactors (Y n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => Y < p)

private theorem insert_large_factor {Y r : ℕ} {small rest : Finset ℕ}
    (smallBound : ∀ p ∈ small, p ≤ Y) (hLarge : Y < r) :
    ((small ∪ rest ∪ {r}).filter fun p => Y < p) = insert r (rest.filter fun p => Y < p) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨(hp | hp), hY⟩
    · rcases hp with hp | hp
      · exact (not_lt_of_ge (smallBound p hp) hY).elim
      · exact Or.inr ⟨hp, hY⟩
    · exact Or.inl hp
  · rintro (rfl | ⟨hp, hY⟩)
    · exact ⟨Or.inr rfl, hLarge⟩
    · exact ⟨Or.inl (Or.inr hp), hY⟩

theorem two_target_primes_bound {support : Finset ℕ} {c t s : ℕ}
    (cPos : 0 < c) (cSupport : c.primeFactors = support)
    (tPrime : t.Prime) (sPrime : s.Prime) (ht : t ∈ support) (hs : s ∈ support) (hne : t ≠ s) :
    2*t ≤ c := by
  have tc : t ∣ c := Nat.dvd_of_mem_primeFactors (cSupport ▸ ht)
  have sc : s ∣ c := Nat.dvd_of_mem_primeFactors (cSupport ▸ hs)
  have both := ((Nat.coprime_primes tPrime sPrime).mpr hne).mul_dvd_of_dvd_of_dvd tc sc
  calc
    2*t ≤ s*t := Nat.mul_le_mul_right t sPrime.two_le
    _ = t*s := Nat.mul_comm _ _
    _ ≤ c := Nat.le_of_dvd cPos both

/-- An exchange preserves the number of large prime divisors and leaves one target prime. -/
theorem exchange_preserves_large_count {support : Finset ℕ} {Y c d r t s ell : ℕ}
    (cPos : 0 < c) (dPos : 0 < d) (cSupport : c.primeFactors = support)
    (small : ∀ p ∈ support, p ≤ Y) (freePart : Disjoint support d.primeFactors)
    (rPrime : r.Prime) (tPrime : t.Prime) (sPrime : s.Prime) (ellPrime : ell.Prime)
    (ht : t ∈ support) (hs : s ∈ support) (hne : t ≠ s)
    (rLarge : Y < r) (rAbsent : ¬ r ∣ d) (ellAbsent : ¬ ell ∣ d)
    (low : 3*(c*r) < 4*(t*ell)) (high : t*ell < c*r) :
    r < ell ∧ 3*(c*d*r) < 4*(t*d*ell) ∧ t*d*ell < c*d*r ∧
      (t*d*ell).primeFactors ∩ support = {t} ∧
      (largeFactors Y (t*d*ell)).card = (largeFactors Y (c*d*r)).card := by
  have ct := two_target_primes_bound cPos cSupport tPrime sPrime ht hs hne
  have increased : r < ell := by
    by_contra! h
    have left := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right r ct)
    have right := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left t h)
    exact (not_le_of_gt low) (right.trans (by
      calc
        4*(t*r) ≤ 6*(t*r) := Nat.mul_le_mul_right _ (by decide)
        _ = 3*(2*t*r) := by ring
        _ ≤ 3*(c*r) := left))
  have ellLarge := rLarge.trans increased
  have fFactors : (c*d*r).primeFactors = support ∪ d.primeFactors ∪ {r} := by
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero cPos.ne' dPos.ne') rPrime.ne_zero,
      Nat.primeFactors_mul cPos.ne' dPos.ne', cSupport, rPrime.primeFactors]
  have wFactors : (t*d*ell).primeFactors = {t} ∪ d.primeFactors ∪ {ell} := by
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero tPrime.ne_zero dPos.ne') ellPrime.ne_zero,
      Nat.primeFactors_mul tPrime.ne_zero dPos.ne', tPrime.primeFactors, ellPrime.primeFactors]
  have lowW : 3*(c*d*r) < 4*(t*d*ell) := by
    calc
      3*(c*d*r) = (3*(c*r))*d := by ring
      _ < (4*(t*ell))*d := Nat.mul_lt_mul_of_pos_right low dPos
      _ = 4*(t*d*ell) := by ring
  have highW : t*d*ell < c*d*r := by
    calc
      t*d*ell = (t*ell)*d := by ring
      _ < (c*r)*d := Nat.mul_lt_mul_of_pos_right high dPos
      _ = c*d*r := by ring
  refine ⟨increased, lowW, highW, ?_, ?_⟩
  · rw [wFactors]
    ext a
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨((h | h) | h), hm⟩
      · exact h
      · exact (Finset.disjoint_left.mp freePart hm h).elim
      · subst a
        exact (not_lt_of_ge (small ell hm) ellLarge).elim
    · rintro rfl
      exact ⟨Or.inl (Or.inl rfl), ht⟩
  · have tSmall : ∀ a ∈ ({t} : Finset ℕ), a ≤ Y := by
      intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact small t ht
    have rFresh : r ∉ d.primeFactors.filter (fun p => Y < p) :=
      fun hm => rAbsent (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
    have ellFresh : ell ∉ d.primeFactors.filter (fun p => Y < p) :=
      fun hm => ellAbsent (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
    unfold largeFactors
    rw [wFactors, fFactors, insert_large_factor tSmall ellLarge, insert_large_factor small rLarge,
      Finset.card_insert_of_notMem ellFresh, Finset.card_insert_of_notMem rFresh]

/-- A destination and the inserted, target-part, and removed data determine the source. -/
theorem incoming_exchange_unique {support : Finset ℕ} {w c r ell t₁ t₂ d₁ d₂ f₁ f₂ : ℕ}
    (tPos : 0 < t₁) (ellPos : 0 < ell)
    (target₁ : w.primeFactors ∩ support = {t₁}) (target₂ : w.primeFactors ∩ support = {t₂})
    (value₁ : w = t₁*d₁*ell) (value₂ : w = t₂*d₂*ell)
    (source₁ : f₁ = c*d₁*r) (source₂ : f₂ = c*d₂*r) :
    t₁ = t₂ ∧ d₁ = d₂ ∧ f₁ = f₂ := by
  have target : t₁ = t₂ := by
    have h : t₁ ∈ ({t₂} : Finset ℕ) := by rw [← target₂, target₁]; simp
    exact Finset.mem_singleton.mp h
  subst t₂
  have coeff : t₁*d₁ = t₁*d₂ := Nat.eq_of_mul_eq_mul_right ellPos (value₁.symm.trans value₂)
  have same : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left tPos coeff
  exact ⟨rfl, same, by rw [source₁, source₂, same]⟩


open scoped BigOperators

/-- The entire part of a value supported on the target primes. -/
def targetPart (support : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ support, p^n.factorization p

private theorem primeFactors_of_selected_powers {n : ℕ} (hn : n ≠ 0)
    {support : Finset ℕ} (hsub : support ⊆ n.primeFactors) :
    (∏ p ∈ support, p^n.factorization p).primeFactors = support := by
  induction support using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hmem : p ∈ n.primeFactors := hsub (Finset.mem_insert_self p s)
    have hp := Nat.prime_of_mem_primeFactors hmem
    have ex := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)
    have sub : s ⊆ n.primeFactors := fun r hr => hsub (Finset.mem_insert_of_mem hr)
    have spos : 0 < ∏ r ∈ s, r^n.factorization r :=
      Finset.prod_pos fun r hr => pow_pos (Nat.prime_of_mem_primeFactors (sub hr)).pos _
    rw [Finset.prod_insert hps, Nat.primeFactors_mul (pow_pos hp.pos _).ne' spos.ne',
      Nat.primeFactors_prime_pow ex.ne' hp, ih sub]
    ext r
    simp

/-- Split a full value into its target part and an outside part. -/
theorem target_part_factorization {n : ℕ} {support : Finset ℕ}
    (hn : 0 < n) (full : support ⊆ n.primeFactors) :
    0 < targetPart support n ∧ (targetPart support n).primeFactors = support ∧
      ∃ d : ℕ, 0 < d ∧ n = targetPart support n*d ∧ Disjoint support d.primeFactors := by
  let d := ∏ p ∈ n.primeFactors \ support, p^n.factorization p
  have tPos : 0 < targetPart support n :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (full hp)).pos _
  have dPos : 0 < d := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  have dFactors : d.primeFactors = n.primeFactors \ support :=
    primeFactors_of_selected_powers hn.ne' (fun _ hp => (Finset.mem_sdiff.mp hp).1)
  refine ⟨tPos, primeFactors_of_selected_powers hn.ne' full, d, dPos, ?_, ?_⟩
  · unfold targetPart d
    rw [mul_comm, Finset.prod_sdiff full]
    exact Nat.prod_primeFactors_pow_factorization hn.ne'
  · rw [dFactors]
    exact Finset.disjoint_left.mpr fun p hT hF => (Finset.mem_sdiff.mp hF).2 hT

/-- Removing an eligible large prime keeps the protected outside prime in the residual factor. -/
theorem remove_outside_prime {support : Finset ℕ} {n r h : ℕ}
    (hn : 0 < n) (full : support ⊆ n.primeFactors)
    (rPrime : r.Prime) (hPrime : h.Prime)
    (rOutside : r ∉ support) (hOutside : h ∉ support) (different : h ≠ r)
    (rDiv : r ∣ n) (hDiv : h ∣ n) (noSquare : ¬ r^2 ∣ n) :
    ∃ d : ℕ, 0 < d ∧ n = targetPart support n*d*r ∧
      Disjoint support d.primeFactors ∧ (¬ r ∣ d) ∧ h ∣ d := by
  obtain ⟨cPos, tc, e, ePos, eq, disj⟩ := target_part_factorization hn full
  let c := targetPart support n
  have notR : ¬ r ∣ c := fun hd =>
    rOutside (tc ▸ Nat.mem_primeFactors.mpr ⟨rPrime, hd, cPos.ne'⟩)
  have notH : ¬ h ∣ c := fun hd =>
    hOutside (tc ▸ Nat.mem_primeFactors.mpr ⟨hPrime, hd, cPos.ne'⟩)
  have rd : r ∣ e := (rPrime.dvd_mul.mp (eq ▸ rDiv)).resolve_left notR
  have hd : h ∣ e := (hPrime.dvd_mul.mp (eq ▸ hDiv)).resolve_left notH
  obtain ⟨d, decomp⟩ := rd
  have dPos : 0 < d := by
    by_contra! nonpos
    have hz : d = 0 := by omega
    exact ePos.ne' (by simp [decomp, hz])
  have eq' : n = c*d*r := by
    calc
      n = c*e := eq
      _ = c*d*r := by rw [decomp]; ring
  have hnotR : ¬ h ∣ r := fun h =>
    different ((rPrime.eq_one_or_self_of_dvd _ h).resolve_left hPrime.ne_one)
  have hd' : h ∣ d := (hPrime.dvd_mul.mp (decomp ▸ hd)).resolve_left hnotR
  refine ⟨d, dPos, eq', ?_, ?_, hd'⟩
  · apply Finset.disjoint_left.mpr
    intro p pT pd
    have dp := dvd_trans (Nat.dvd_of_mem_primeFactors pd) (decomp ▸ dvd_mul_left d r)
    exact Finset.disjoint_left.mp disj pT
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pd, dp, ePos.ne'⟩)
  · intro rd'
    obtain ⟨k, hk⟩ := rd'
    exact noSquare ⟨c*k, by rw [eq', hk]; ring⟩


/-- Keeping at most one large prime fixed leaves at least three quarters of the choices. -/
theorem eligible_removed_count {n Y h : ℕ} (enough : 4 ≤ (largeFactors Y n).card) :
    3*(largeFactors Y n).card ≤ 4*((largeFactors Y n).erase h).card := by
  have lower := Finset.pred_card_le_card_erase (s := largeFactors Y n) (a := h)
  omega

/-- The possible removed primes lie in the interval recovered from the destination. -/
theorem incoming_removed_interval {c r t ell : ℕ} (hc : 0 < c)
    (low : 3*(c*r) < 4*(t*ell)) (high : t*ell < c*r) :
    ((t:ℝ)*(ell:ℝ))/(c:ℝ) < (r:ℝ) ∧
      (r:ℝ) < (4*(t:ℝ)*(ell:ℝ))/(3*(c:ℝ)) := by
  have cPos : 0 < (c:ℝ) := by exact_mod_cast hc
  have lo : 3*((c:ℝ)*(r:ℝ)) < 4*((t:ℝ)*(ell:ℝ)) := by exact_mod_cast low
  have hi : (t:ℝ)*(ell:ℝ) < (c:ℝ)*(r:ℝ) := by exact_mod_cast high
  constructor
  · apply (div_lt_iff₀ cPos).mpr
    simpa only [mul_comm (r:ℝ) (c:ℝ)] using hi
  · apply (lt_div_iff₀ (by positivity : 0 < 3*(c:ℝ))).mpr
    linarith [lo, show (r:ℝ)*(3*(c:ℝ)) = 3*((c:ℝ)*(r:ℝ)) by ring,
      show (4:ℝ)*(t:ℝ)*(ell:ℝ) = 4*((t:ℝ)*(ell:ℝ)) by ring]
end EnotsWolleyExchange

end

-- BernoulliFourthMoment.lean
section

namespace EnotsWolleyBernoulli

open scoped BigOperators

/-- The weighted average over the subsets selected by independent Bernoulli variables. -/
noncomputable def average (support : Finset ℕ) (rate : ℕ → ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ t ∈ support.powerset, ((∏ p ∈ t, rate p)*(∏ p ∈ support \ t, (1-rate p)))*f t

private theorem average_congr (s : Finset ℕ) (rate : ℕ → ℝ) {f g : Finset ℕ → ℝ}
    (eq : ∀ t ⊆ s, f t = g t) : average s rate f = average s rate g := by
  unfold average
  exact Finset.sum_congr rfl fun t ht => by rw [eq t (Finset.mem_powerset.mp ht)]

private theorem average_add (s : Finset ℕ) (rate : ℕ → ℝ) (f g : Finset ℕ → ℝ) :
    average s rate (fun t => f t+g t) = average s rate f + average s rate g := by
  simp only [average, mul_add, Finset.sum_add_distrib]

private theorem average_smul (s : Finset ℕ) (rate : ℕ → ℝ) (a : ℝ) (f : Finset ℕ → ℝ) :
    average s rate (fun t => a*f t) = a*average s rate f := by
  rw [average, average, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

private theorem average_insert {s : Finset ℕ} {r : ℕ} (hr : r ∉ s)
    (rate : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    average (insert r s) rate f =
      (1-rate r)*average s rate f + rate r*average s rate (fun t => f (insert r t)) := by
  have absent (t : Finset ℕ) (ht : t ∈ s.powerset) : r ∉ t :=
    Finset.notMem_of_mem_powerset_of_notMem ht hr
  have disj : Disjoint s.powerset (s.powerset.image (insert r)) := by
    apply Finset.disjoint_left.mpr
    intro t ht himage
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp himage
    exact absent _ ht (Finset.mem_insert_self r u)
  have unique : Set.InjOn (insert r) (↑s.powerset : Set (Finset ℕ)) := by
    intro t ht u hu same
    have erased := congrArg (fun v : Finset ℕ => v.erase r) same
    simpa [Finset.erase_insert, absent t ht, absent u hu] using erased
  rw [average, Finset.powerset_insert, Finset.sum_union disj, Finset.sum_image unique]
  simp only [average, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have outside : r ∉ s \ t := fun h => hr (Finset.mem_sdiff.mp h).1
    rw [Finset.insert_sdiff_of_notMem s (absent t ht), Finset.prod_insert outside]
    ring
  · apply Finset.sum_congr rfl
    intro t ht
    have comp : insert r s \ insert r t = s \ t := by
      rw [Finset.insert_sdiff_insert]
      ext x
      by_cases eq : x = r
      · subst x
        simp [hr]
      · simp [Finset.mem_sdiff, eq]
    rw [comp, Finset.prod_insert (absent t ht)]
    ring

private theorem average_empty (rate : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    average ∅ rate f = f ∅ := by simp [average]

private theorem average_one (s : Finset ℕ) (rate : ℕ → ℝ) :
    average s rate (fun _ => 1) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact average_empty _ _
  | insert r s hr ih =>
    rw [average_insert hr, ih]
    ring

private theorem average_const (s : Finset ℕ) (rate : ℕ → ℝ) (a : ℝ) :
    average s rate (fun _ => a) = a := by
  have scale := average_smul s rate a (fun _ => 1)
  simpa [average_one] using scale

/-- The number of selected elements minus its mean. -/
noncomputable def centered (s : Finset ℕ) (rate : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  (t.card:ℝ) - ∑ p ∈ s, rate p

private theorem average_centered_insert {s : Finset ℕ} {r : ℕ} (hr : r ∉ s)
    (rate : ℕ → ℝ) (g : ℝ → ℝ) :
    average (insert r s) rate (fun t => g (centered (insert r s) rate t)) =
      average s rate (fun t =>
        (1-rate r)*g (centered s rate t-rate r) +
        rate r*g (centered s rate t+(1-rate r))) := by
  rw [average_insert hr, average_add, average_smul, average_smul]
  congr 1
  · congr 1
    apply average_congr
    intro t _
    congr 1
    unfold centered
    rw [Finset.sum_insert hr]
    ring
  · congr 1
    apply average_congr
    intro t ht
    congr 1
    have hrt : r ∉ t := fun hm => hr (ht hm)
    unfold centered
    rw [Finset.sum_insert hr, Finset.card_insert_of_notMem hrt, Nat.cast_add, Nat.cast_one]
    ring

/-- Centering removes the linear and cubic terms in the fourth-moment recurrence. -/
theorem centered_moment_bounds (s : Finset ℕ) (rate : ℕ → ℝ)
    (bounds : ∀ r ∈ s, 0 ≤ rate r ∧ rate r ≤ 1) :
    average s rate (centered s rate) = 0 ∧
    average s rate (fun t => (centered s rate t)^2) ≤ ∑ r ∈ s, rate r ∧
    average s rate (fun t => (centered s rate t)^4) ≤
      (∑ r ∈ s, rate r) + 3*(∑ r ∈ s, rate r)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [average_empty, centered]
  | insert r s hr ih =>
    obtain ⟨meanZero, secondBound, fourthBound⟩ :=
      ih (fun p hp => bounds p (Finset.mem_insert_of_mem hp))
    let μ := ∑ p ∈ s, rate p
    let m := rate r
    let σ := m*(1-m)
    let z := centered s rate
    have μNonneg : 0 ≤ μ := Finset.sum_nonneg fun p hp =>
      (bounds p (Finset.mem_insert_of_mem hp)).1
    have ⟨mNonneg, mLe⟩ := bounds r (Finset.mem_insert_self r s)
    have σNonneg : 0 ≤ σ := mul_nonneg mNonneg (sub_nonneg.mpr mLe)
    have σLe : σ ≤ m := by
      unfold σ
      nlinarith [sq_nonneg m]
    have mean : ∑ p ∈ insert r s, rate p = μ+m := by
      rw [Finset.sum_insert hr]
      exact add_comm _ _
    have first : average (insert r s) rate (centered (insert r s) rate) = 0 := by
      change average (insert r s) rate (fun t => id (centered (insert r s) rate t)) = _
      rw [average_centered_insert hr rate id]
      refine (average_congr s rate (g := z) ?_).trans meanZero
      intro t _
      dsimp [z, id]
      ring
    have second : average (insert r s) rate (fun t => (centered (insert r s) rate t)^2) =
        average s rate (fun t => (z t)^2) + σ := by
      rw [average_centered_insert hr rate (fun x => x^2)]
      calc
        _ = average s rate (fun t => (z t)^2+σ) := by
          apply average_congr
          intro t _
          dsimp [z, σ, m]
          ring
        _ = _ := by rw [average_add, average_const]
    have fourth : average (insert r s) rate (fun t => (centered (insert r s) rate t)^4) =
        average s rate (fun t => (z t)^4) + 6*σ*average s rate (fun t => (z t)^2) +
          σ*((1-m)^3+m^3) := by
      rw [average_centered_insert hr rate (fun x => x^4)]
      calc
        _ = average s rate (fun t => ((z t)^4 + (6*σ)*(z t)^2) +
              (4*σ*(1-2*m))*z t + σ*((1-m)^3+m^3)) := by
          apply average_congr
          intro t _
          dsimp [z, σ, m]
          ring
        _ = _ := by
          simp only [average_add, average_smul, average_const, z, meanZero, mul_zero, add_zero]
    have fourthSingle : σ*((1-m)^3+m^3) ≤ m := by
      have cube : (1-m)^3+m^3 ≤ 1 := by
        have eq : (1-m)^3+m^3 = 1-3*σ := by unfold σ; ring
        linarith
      exact (mul_le_mul_of_nonneg_left cube σNonneg).trans (by rw [mul_one]; exact σLe)
    have pair : 6*σ*average s rate (fun t => (z t)^2) ≤ 6*m*μ := by
      calc
        _ ≤ (6*σ)*μ := mul_le_mul_of_nonneg_left secondBound (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left σLe (by norm_num)) μNonneg
    refine ⟨first, ?_, ?_⟩
    · rw [second, mean]
      exact add_le_add secondBound σLe
    · rw [fourth, mean]
      calc
        _ ≤ (μ+3*μ^2)+6*m*μ+m := add_le_add (add_le_add fourthBound pair) fourthSingle
        _ ≤ μ+m+3*(μ+m)^2 := by nlinarith [sq_nonneg m]

private theorem average_subset {s required : Finset ℕ} (sub : required ⊆ s) (rate : ℕ → ℝ) :
    average s rate (fun t => if required ⊆ t then 1 else 0) = ∏ p ∈ required, rate p := by
  classical
  induction s using Finset.induction_on generalizing required with
  | empty =>
    have eq := Finset.subset_empty.mp sub
    simp [eq, average_empty]
  | insert r s hr ih =>
    rw [average_insert hr]
    by_cases rm : r ∈ required
    · let remaining := required.erase r
      have smaller : remaining ⊆ s := by
        intro p hp
        obtain ⟨different, member⟩ := Finset.mem_erase.mp hp
        exact (Finset.mem_insert.mp (sub member)).resolve_left different
      have zero : average s rate (fun t => if required ⊆ t then 1 else 0) = 0 := by
        refine (average_congr s rate (g := fun _ => 0) ?_).trans (average_const s rate 0)
        exact fun t ht => if_neg (fun h => hr (ht (h rm)))
      have step : average s rate (fun t => if required ⊆ insert r t then 1 else 0) =
          ∏ p ∈ remaining, rate p := by
        refine (average_congr s rate (g := fun t => if remaining ⊆ t then 1 else 0) ?_).trans
          (ih smaller)
        intro t _
        have equivalence : required ⊆ insert r t ↔ remaining ⊆ t := by
          constructor
          · intro h p hp
            obtain ⟨different, member⟩ := Finset.mem_erase.mp hp
            exact (Finset.mem_insert.mp (h member)).resolve_left different
          · intro h p hp
            by_cases eq : p = r
            · exact Finset.mem_insert.mpr (Or.inl eq)
            · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨eq, hp⟩))
        simp only [equivalence]
      rw [zero, step, mul_zero, zero_add, ← Finset.prod_insert (Finset.notMem_erase r required)]
      exact Finset.prod_congr (Finset.insert_erase rm) (fun _ _ => rfl)
    · have smaller : required ⊆ s := by
        intro p hp
        exact (Finset.mem_insert.mp (sub hp)).resolve_left (fun eq => rm (eq ▸ hp))
      have unchanged : average s rate (fun t => if required ⊆ insert r t then 1 else 0) =
          average s rate (fun t => if required ⊆ t then 1 else 0) := by
        apply average_congr
        intro t _
        have equivalence : required ⊆ insert r t ↔ required ⊆ t := by
          constructor
          · intro h p hp
            exact (Finset.mem_insert.mp (h hp)).resolve_left (fun eq => rm (eq ▸ hp))
          · exact fun h p hp => Finset.mem_insert_of_mem (h hp)
        simp only [equivalence]
      rw [unchanged, ih smaller]
      ring

private theorem average_prime_indicator_product {ι : Type*} {s : Finset ℕ} (t : Finset ι)
    (prime : ι → ℕ) (sub : t.image prime ⊆ s) :
    average s (fun r => 1/(r:ℝ))
      (fun selected => ∏ i ∈ t, (if prime i ∈ selected then (1:ℝ) else 0)) =
    1/(((t.image prime).prod id:ℕ):ℝ) := by
  calc
    _ = average s (fun r => 1/(r:ℝ))
          (fun selected => if t.image prime ⊆ selected then 1 else 0) := by
      apply average_congr
      intro selected _
      by_cases covered : t.image prime ⊆ selected
      · rw [if_pos covered]
        exact Finset.prod_eq_one fun i hi => if_pos (covered (Finset.mem_image_of_mem prime hi))
      · rw [if_neg covered]
        obtain ⟨i, hi, outside⟩ : ∃ i ∈ t, prime i ∉ selected := by
          by_contra! all
          exact covered (by
            intro p hp
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
            exact all i hi)
        exact Finset.prod_eq_zero hi (if_neg outside)
    _ = ∏ r ∈ t.image prime, 1/(r:ℝ) := average_subset sub _
    _ = _ := by simp only [one_div, Finset.prod_inv_distrib, Nat.cast_prod, id_eq]

private theorem average_sum {ι : Type*} (s : Finset ℕ) (rate : ℕ → ℝ) (v : Finset ι)
    (g : ι → Finset ℕ → ℝ) :
    average s rate (fun t => ∑ i ∈ v, g i t) = ∑ i ∈ v, average s rate (g i) := by
  simp only [average, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem average_shifted_prime_product {ι : Type*} [DecidableEq ι]
    {s : Finset ℕ} (v : Finset ι) (prime : ι → ℕ) (weight : ι → ℝ)
    (sub : ∀ i ∈ v, prime i ∈ s) :
    average s (fun r => 1/(r:ℝ))
      (fun selected => ∏ i ∈ v, ((if prime i ∈ selected then (1:ℝ) else 0) + weight i)) =
        ∑ t ∈ v.powerset, (∏ i ∈ v \ t, weight i)/(((t.image prime).prod id:ℕ):ℝ) := by
  simp_rw [Finset.prod_add _ _ v]
  rw [average_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have img : t.image prime ⊆ s := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact sub i (Finset.mem_powerset.mp ht hi)
  let coeff : ℝ := ∏ i ∈ v \ t, weight i
  change average s (fun r => 1/(r:ℝ))
    (fun selected => (∏ i ∈ t, (if prime i ∈ selected then (1:ℝ) else 0))*coeff) = _
  conv_lhs => arg 3; intro selected; rw [mul_comm]
  rw [average_smul, average_prime_indicator_product t prime img]
  ring

/-- Finite fourth-moment bound for the number of prime divisors in a specified set. -/
theorem divisibility_fourth_moment_bound (X : ℕ) (s : Finset ℕ)
    (primes : ∀ p ∈ s, p.Prime) :
    (∑ k ∈ Finset.range X,
      ((∑ p ∈ s, (if p ∣ k+1 then (1:ℝ) else 0))-(∑ p ∈ s, 1/(p:ℝ)))^4) ≤
      (X:ℝ)*((∑ p ∈ s, 1/(p:ℝ)) + 3*(∑ p ∈ s, 1/(p:ℝ))^2) + 16*(s.card:ℝ)^4 := by
  classical
  let rate (p : ℕ) : ℝ := 1/(p:ℝ)
  let μ := ∑ p ∈ s, rate p
  let tuples := Fintype.piFinset (fun _ : Fin 4 => s)
  let actual (a : Fin 4 → ℕ) (k : ℕ) : ℝ :=
    ∏ i : Fin 4, ((if a i ∣ k+1 then (1:ℝ) else 0)-rate (a i))
  let model (a : Fin 4 → ℕ) (t : Finset ℕ) : ℝ :=
    ∏ i : Fin 4, ((if a i ∈ t then (1:ℝ) else 0)-rate (a i))
  change (∑ k ∈ Finset.range X, ((∑ p ∈ s, (if p ∣ k+1 then (1:ℝ) else 0))-μ)^4) ≤
    (X:ℝ)*(μ+3*μ^2)+16*(s.card:ℝ)^4
  have rates (p : ℕ) (hp : p ∈ s) : 0 ≤ rate p ∧ rate p ≤ 1 := by
    have large : 1 < (p:ℝ) := by exact_mod_cast (primes p hp).one_lt
    unfold rate
    exact ⟨by positivity, (div_le_one (by linarith)).mpr large.le⟩
  have transfer (a : Fin 4 → ℕ) (ha : a ∈ tuples) :
      (∑ k ∈ Finset.range X, actual a k) ≤ (X:ℝ)*average s rate (model a)+16 := by
    have member (i : Fin 4) : a i ∈ s := Fintype.mem_piFinset.mp ha i
    have magnitude (i : Fin 4) : |-rate (a i)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (rates _ (member i)).1]
      exact (rates _ (member i)).2
    have raw := EnotsWolleyCofactors.divisibility_product_transfer X
      (Finset.univ : Finset (Fin 4)) a (fun i => -rate (a i))
      (fun i _ => primes _ (member i)) (fun i _ => magnitude i)
    have expectation := average_shifted_prime_product (Finset.univ : Finset (Fin 4)) a
      (fun i => -rate (a i)) (fun i _ => member i)
    have sixteen : (2:ℝ)^(Finset.univ : Finset (Fin 4)).card = 16 := by norm_num
    rw [← expectation, sixteen] at raw
    have error : (∑ k ∈ Finset.range X, actual a k) - (X:ℝ)*average s rate (model a) ≤ 16 := by
      simpa only [actual, model, rate, sub_eq_add_neg] using (abs_le.mp raw).2
    linarith
  have expansion (k : ℕ) :
      ((∑ p ∈ s, (if p ∣ k+1 then (1:ℝ) else 0))-μ)^4 = ∑ a ∈ tuples, actual a k := by
    unfold μ
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_pow' s (fun p => (if p ∣ k+1 then (1:ℝ) else 0)-rate p) 4
  have expectationExpansion :
      average s rate (fun t => (centered s rate t)^4) = ∑ a ∈ tuples, average s rate (model a) := by
    calc
      _ = average s rate (fun t => ∑ a ∈ tuples, model a t) := by
        apply average_congr
        intro t ht
        have filter : s.filter (fun p => p ∈ t) = t := by
          ext p
          exact ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => Finset.mem_filter.mpr ⟨ht hp, hp⟩⟩
        have count : (∑ p ∈ s, (if p ∈ t then (1:ℝ) else 0)) = (t.card:ℝ) := by
          rw [← Finset.sum_filter, filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [centered, ← count, ← Finset.sum_sub_distrib]
        exact Finset.sum_pow' s (fun p => (if p ∈ t then (1:ℝ) else 0)-rate p) 4
      _ = _ := average_sum s rate tuples model
  have card : (tuples.card:ℝ) = (s.card:ℝ)^4 := by
    simp [tuples]
  calc
    _ = ∑ a ∈ tuples, ∑ k ∈ Finset.range X, actual a k := by
      simp only [expansion]
      rw [Finset.sum_comm]
    _ ≤ ∑ a ∈ tuples, ((X:ℝ)*average s rate (model a)+16) := Finset.sum_le_sum transfer
    _ = (X:ℝ)*average s rate (fun t => (centered s rate t)^4)+16*(s.card:ℝ)^4 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← expectationExpansion,
        Finset.sum_const, nsmul_eq_mul, card]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (centered_moment_bounds s rate rates).2.2 (Nat.cast_nonneg X)) le_rfl

end EnotsWolleyBernoulli

end

-- PrimeExceptions.lean
section

namespace EnotsWolleyExceptions

open scoped BigOperators

private theorem inverse_square_tail_le {Y X : ℕ} (Ypos : 0 < Y) :
    (∑ r ∈ Finset.Ioc Y X, (1:ℝ)/(r:ℝ)^2) ≤ 1/(Y:ℝ) := by
  by_cases bound : Y ≤ X
  · have telescopes : (∑ r ∈ Finset.Ioc Y X, (1:ℝ)/(r:ℝ)^2) ≤ 1/(Y:ℝ)-1/(X:ℝ) := by
      induction X, bound using Nat.le_induction with
      | base => simp
      | succ X hx ih =>
        have split : Finset.Ioc Y (X+1) = insert (X+1) (Finset.Ioc Y X) := by
          ext r
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have notMem : X+1 ∉ Finset.Ioc Y X := fun h => by have := (Finset.mem_Ioc.mp h).2; omega
        have xPos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
        have sPos : 0 < ((X+1:ℕ):ℝ) := by positivity
        have order : (X:ℝ) ≤ ((X+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ X
        have gap : (1:ℝ)/(((X+1:ℕ):ℝ)^2) ≤ 1/(X:ℝ)-1/((X+1:ℕ):ℝ) := by
          calc
            _ ≤ 1/((X:ℝ)*((X+1:ℕ):ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (mul_pos xPos sPos)
                (by rw [pow_two]; exact mul_le_mul_of_nonneg_right order sPos.le)
            _ = _ := by field_simp [xPos.ne', sPos.ne']; push_cast; ring
        rw [split, Finset.sum_insert notMem]
        linarith
    have nonneg : 0 ≤ (1:ℝ)/(X:ℝ) := by positivity
    linarith
  · have empty : Finset.Ioc Y X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hr
      omega
    rw [empty, Finset.sum_empty]
    positivity

open Classical in
/-- Among the first X positive integers, a square divisor with base above Y occurs at most X/Y times. -/
theorem repeated_large_square_count_le (X : ℕ) {Y : ℕ} (Ypos : 0 < Y) :
    (((Finset.range X).filter fun k => ∃ r : ℕ, Y < r ∧ r^2 ∣ k+1).card:ℝ) ≤
      (X:ℝ)/(Y:ℝ) := by
  let bad := (Finset.range X).filter fun k => ∃ r : ℕ, Y < r ∧ r^2 ∣ k+1
  let hit (r : ℕ) := (Finset.range X).filter fun k => r^2 ∣ k+1
  have included : bad ⊆ (Finset.Ioc Y X).biUnion hit := by
    intro k hk
    obtain ⟨kMem, r, rLarge, rDiv⟩ := Finset.mem_filter.mp hk
    have rPos : 0 < r := by omega
    have rSq : r ≤ r^2 := by simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left r rPos
    have upper := rSq.trans (Nat.le_of_dvd (show 0 < k+1 by omega) rDiv)
    have kLe := Nat.succ_le_of_lt (Finset.mem_range.mp kMem)
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ioc.mpr ⟨rLarge, upper.trans kLe⟩,
      Finset.mem_filter.mpr ⟨kMem, rDiv⟩⟩
  have natCount : bad.card ≤ ∑ r ∈ Finset.Ioc Y X, (hit r).card :=
    (Finset.card_le_card included).trans Finset.card_biUnion_le
  change (bad.card:ℝ) ≤ _
  calc
    _ ≤ ∑ r ∈ Finset.Ioc Y X, ((hit r).card:ℝ) := by exact_mod_cast natCount
    _ ≤ ∑ r ∈ Finset.Ioc Y X, (X:ℝ)/(r:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro r hr
      have rPos : 0 < (r:ℝ) := by exact_mod_cast ((Finset.mem_Ioc.mp hr).1.pos)
      unfold hit
      rw [Nat.card_multiples]
      apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
      exact_mod_cast Nat.div_mul_le_self X (r^2)
    _ = (X:ℝ)*(∑ r ∈ Finset.Ioc Y X, (1:ℝ)/(r:ℝ)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ ≤ (X:ℝ)*(1/(Y:ℝ)) := mul_le_mul_of_nonneg_left (inverse_square_tail_le Ypos) (by positivity)
    _ = _ := by ring

open Classical in
/-- A fourth-moment sum bounds the number of values below a specified cutoff. -/
theorem fourth_moment_controls_low_count {items : Finset ℕ} {f : ℕ → ℝ} {cut mean : ℝ}
    (h : cut ≤ mean) :
    (((items.filter fun k => f k ≤ cut).card:ℝ))*(mean-cut)^4 ≤
      ∑ k ∈ items, (f k-mean)^4 := by
  let low := items.filter fun k => f k ≤ cut
  have subset : low ⊆ items := Finset.filter_subset _ _
  change (low.card:ℝ)*(mean-cut)^4 ≤ _
  calc
    _ = ∑ _ ∈ low, (mean-cut)^4 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ low, (f k-mean)^4 := by
      apply Finset.sum_le_sum
      intro k hk
      have bound : f k ≤ cut := (Finset.mem_filter.mp hk).2
      have le : mean-cut ≤ mean-f k := by linarith
      calc
        _ ≤ (mean-f k)^4 := pow_le_pow_left₀ (sub_nonneg.mpr h) le _
        _ = _ := by ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)

open Classical in
/-- A fixed prime support has a uniform bound on the integers with a large target part. -/
theorem large_target_part_count_le (X : ℕ) {support : Finset ℕ} {K : ℝ} (Kpos : 0 < K)
    (prime : ∀ p ∈ support, p.Prime) :
    ((((Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
      K < (EnotsWolleyExchange.targetPart support (k+1):ℝ)).card):ℝ) ≤
      (X:ℝ)*K^(-(3/4):ℝ)*(∏ p : ↥support, (1-((p:ℕ):ℝ)^(-(1/4):ℝ))⁻¹) := by
  let bad := (Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
    K < (EnotsWolleyExchange.targetPart support (k+1):ℝ)
  let values : Finset ℕ := (Finset.range (X+1)).filter fun c => 0 < c ∧ c.primeFactors = support ∧ K < (c:ℝ)
  let hit (c : ℕ) := (Finset.range X).filter fun k => c ∣ k+1
  have included : bad ⊆ values.biUnion hit := by
    intro k hk
    obtain ⟨kMem, full, large⟩ := Finset.mem_filter.mp hk
    have kPos : 0 < k+1 := by omega
    let c := EnotsWolleyExchange.targetPart support (k+1)
    obtain ⟨pos, supportEq, d, _, fact, _⟩ := EnotsWolleyExchange.target_part_factorization kPos full
    have dvd : c ∣ k+1 := ⟨d, fact⟩
    have cLe : c ≤ X := (Nat.le_of_dvd kPos dvd).trans (Nat.succ_le_of_lt (Finset.mem_range.mp kMem))
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le cLe), pos, supportEq, large⟩,
      Finset.mem_filter.mpr ⟨kMem, dvd⟩⟩
  have valid (c : ℕ) (hc : c ∈ values) : 0 < c ∧ c ≤ X ∧ c.primeFactors = support := by
    obtain ⟨cMem, pos, supportEq, _⟩ := Finset.mem_filter.mp hc
    exact ⟨pos, Nat.le_of_lt_succ (Finset.mem_range.mp cMem), supportEq⟩
  have count : bad.card ≤ ∑ c ∈ values, (hit c).card :=
    (Finset.card_le_card included).trans Finset.card_biUnion_le
  change (bad.card:ℝ) ≤ _
  calc
    _ ≤ ∑ c ∈ values, ((hit c).card:ℝ) := by exact_mod_cast count
    _ ≤ ∑ c ∈ values, ((X:ℝ)*K^(-(3/4):ℝ))*(c:ℝ)^(-(1/4):ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      have cPos : 0 < (c:ℝ) := by exact_mod_cast (valid c hc).1
      have order : (c:ℝ)^(-(3/4):ℝ) ≤ K^(-(3/4):ℝ) :=
        Real.rpow_le_rpow_of_nonpos Kpos (Finset.mem_filter.mp hc).2.2.2.le (by norm_num)
      unfold hit
      rw [Nat.card_multiples]
      calc
        _ ≤ (X:ℝ)/(c:ℝ) := (le_div_iff₀ cPos).mpr (by exact_mod_cast Nat.div_mul_le_self X c)
        _ = ((X:ℝ)*(c:ℝ)^(-(3/4):ℝ))*(c:ℝ)^(-(1/4):ℝ) := by
          rw [mul_assoc, ← Real.rpow_add cPos, show (-(3/4):ℝ)+(-(1/4):ℝ) = -1 by norm_num,
            Real.rpow_neg cPos.le, Real.rpow_one, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left order (by positivity)) (by positivity)
    _ = ((X:ℝ)*K^(-(3/4):ℝ))*(∑ c ∈ values, (c:ℝ)^(-(1/4):ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (EnotsWolleyCofactors.sum_supported_reciprocal_powers_le X (by norm_num) prime
      (fun c hc => ⟨(valid c hc).1, (valid c hc).2.1, (valid c hc).2.2.le⟩)) (by positivity)

open Classical in
/-- A finite exceptional-count bound in terms of the reciprocal sum of the test primes. -/
theorem few_large_factors_count_le (X : ℕ) {Y cut : ℕ} (test : Finset ℕ)
    (largePrimes : ∀ p ∈ test, p.Prime ∧ Y < p)
    (meanLe : (cut:ℝ) ≤ ∑ p ∈ test, 1/(p:ℝ)) :
    let μ := ∑ p ∈ test, 1/(p:ℝ)
    ((((Finset.range X).filter fun k =>
      (EnotsWolleyExchange.largeFactors Y (k+1)).card ≤ cut).card):ℝ)*(μ-(cut:ℝ))^4 ≤
      (X:ℝ)*(μ+3*μ^2)+16*(test.card:ℝ)^4 := by
  let μ := ∑ p ∈ test, 1/(p:ℝ)
  let ν (k : ℕ) : ℝ := ∑ p ∈ test, (if p ∣ k+1 then (1:ℝ) else 0)
  let few := (Finset.range X).filter fun k => (EnotsWolleyExchange.largeFactors Y (k+1)).card ≤ cut
  let testFew := (Finset.range X).filter fun k => ν k ≤ (cut:ℝ)
  have included : few ⊆ testFew := by
    intro k hk
    obtain ⟨kMem, count⟩ := Finset.mem_filter.mp hk
    have contribution : test.filter (fun p => p ∣ k+1) ⊆ EnotsWolleyExchange.largeFactors Y (k+1) := by
      intro p hp
      obtain ⟨mem, dvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨prime, big⟩ := largePrimes p mem
      have pos : k+1 ≠ 0 := by omega
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, dvd, pos⟩, big⟩
    have countLe := (Finset.card_le_card contribution).trans count
    apply Finset.mem_filter.mpr ⟨kMem, ?_⟩
    dsimp only [ν]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast countLe
  have size : (few.card:ℝ) ≤ (testFew.card:ℝ) := by exact_mod_cast Finset.card_le_card included
  dsimp only
  change (few.card:ℝ)*(μ-(cut:ℝ))^4 ≤ _
  calc
    _ ≤ (testFew.card:ℝ)*(μ-(cut:ℝ))^4 := mul_le_mul_of_nonneg_right size (by positivity)
    _ ≤ ∑ k ∈ Finset.range X, (ν k-μ)^4 :=
      fourth_moment_controls_low_count (f := ν) meanLe
    _ ≤ _ := EnotsWolleyBernoulli.divisibility_fourth_moment_bound X test
      (fun p hp => (largePrimes p hp).1)

end EnotsWolleyExceptions

end

-- ExceptionAsymptotics.lean
section

namespace EnotsWolleyExceptions

open Filter
open scoped BigOperators

/-- The cutoff used for large prime factors in the exceptional-count estimate. -/
noncomputable def largePrimeThreshold (X : ℕ) : ℕ := ⌊(Real.log (X:ℝ))^3⌋₊

open Classical in
/-- The fourth-moment estimate makes values with at most three large prime factors negligible. -/
theorem few_large_prime_factors_eventually_le :
    ∀ᶠ X : ℕ in atTop,
      (((Finset.range X).filter fun k =>
        (EnotsWolleyExchange.largeFactors (largePrimeThreshold X) (k+1)).card ≤ 3).card:ℝ) ≤
      7680*(X:ℝ)/(Real.log (Real.log (X:ℝ)))^2 := by
  obtain ⟨C, hC, interval⟩ := EnotsWolleyCofactors.prime_interval_reciprocal_error_bound
  let A := C+|Real.log 16|+|Real.log 12|+|Real.log (Real.log 2)|+1
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tNat
  have tDouble : Tendsto (fun X : ℕ => Real.log (Real.log (X:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tLog
  have tRoot : Tendsto (fun X : ℕ => (X:ℝ)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1/16:ℝ) by norm_num)).comp tNat
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_atTop.1 tLog (2:ℝ),
    tendsto_atTop.1 tDouble (max 12 (4*A)), tendsto_atTop.1 tRoot (2:ℝ)]
    with X big logBig doubleBig rootBig
  let x : ℝ := X
  let L := Real.log (Real.log x)
  let q := x^(1/16:ℝ)
  let y := largePrimeThreshold X
  let z := ⌊x^(1/8:ℝ)⌋₊
  let test := (Finset.Ioc y z).filter Nat.Prime
  let μ := ∑ p ∈ test, 1/(p:ℝ)
  have xOne : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have xPos : 0 < x := by linarith
  have logPos : 0 < Real.log x := by change 0 < Real.log (X:ℝ); linarith
  have LBig : 12 ≤ L := (le_max_left _ _).trans doubleBig
  have LPos : 0 < L := by linarith
  have largeA : 4*A ≤ L := (le_max_right _ _).trans doubleBig
  have constLower : C+Real.log 16+Real.log 12 ≤ L/4 := by
    dsimp [A] at largeA
    linarith [le_abs_self (Real.log 16), le_abs_self (Real.log 12),
      abs_nonneg (Real.log (Real.log 2))]
  have constUpper : C-Real.log (Real.log 2) ≤ L := by
    dsimp [A] at largeA
    linarith [neg_abs_le (Real.log (Real.log 2)), abs_nonneg (Real.log 16),
      abs_nonneg (Real.log 12)]
  have yTwo : 2 ≤ y := by
    apply Nat.le_floor
    exact (by norm_num : (2:ℝ) ≤ 2^3).trans
      (pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) logBig 3)
  have yTwoReal : 2 ≤ (y:ℝ) := by exact_mod_cast yTwo
  have yOne : 1 < (y:ℝ) := by linarith
  have yPos : 0 < (y:ℝ) := by linarith
  have yUpper : Real.log (Real.log (y:ℝ)) ≤ L/4+Real.log 12 := by
    have logY : Real.log (y:ℝ) ≤ 3*L := by
      calc
        _ ≤ Real.log ((Real.log x)^3) :=
          Real.log_le_log yPos (Nat.floor_le (by positivity))
        _ = _ := by rw [Real.log_pow]; norm_num [L]
    have scaledPos : 0 < L/4 := by positivity
    calc
      _ ≤ Real.log (3*L) := Real.log_le_log (Real.log_pos yOne) logY
      _ = Real.log 12+Real.log (L/4) := by
        rw [show 3*L = 12*(L/4) by ring, Real.log_mul (by norm_num) scaledPos.ne']
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos scaledPos]
  have qBig : 2 ≤ q := rootBig
  have qSq : q^2 = x^(1/8:ℝ) := by
    change (x^(1/16:ℝ))^2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul xPos.le]
    norm_num
  have qLe : q ≤ (z:ℝ) := by
    have floorGap := Nat.lt_floor_add_one (x^(1/8:ℝ))
    change x^(1/8:ℝ) < (z:ℝ)+1 at floorGap
    rw [← qSq] at floorGap
    nlinarith [sq_nonneg (q-2)]
  have zOne : 1 < (z:ℝ) := by linarith
  have zPos : 0 < (z:ℝ) := by linarith
  have zLower : L-Real.log 16 ≤ Real.log (Real.log (z:ℝ)) := by
    have logZ : (Real.log x)/16 ≤ Real.log (z:ℝ) := by
      calc
        _ = Real.log q := by dsimp [q]; rw [Real.log_rpow xPos]; ring
        _ ≤ _ := Real.log_le_log (by linarith) qLe
    calc
      _ = Real.log (Real.log x/16) := (Real.log_div logPos.ne' (by norm_num)).symm
      _ ≤ _ := Real.log_le_log (by positivity) logZ
  have yz : y ≤ z := by
    by_contra! reverse
    have ry : (z:ℝ) ≤ (y:ℝ) := by exact_mod_cast reverse.le
    have logs := Real.log_le_log (Real.log_pos zOne) (Real.log_le_log zPos ry)
    linarith
  have zLe : (z:ℝ) ≤ x^(1/8:ℝ) := Nat.floor_le (by positivity)
  have zNoBigger : (z:ℝ) ≤ x := zLe.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le xOne
      (show (1/8:ℝ) ≤ 1 by norm_num))
  have zUpper : Real.log (Real.log (z:ℝ)) ≤ L :=
    Real.log_le_log (Real.log_pos zOne) (Real.log_le_log zPos zNoBigger)
  have yLower : Real.log (Real.log 2) ≤ Real.log (Real.log (y:ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) yTwoReal)
  have ⟨lo, hi⟩ := abs_le.mp (interval y z yTwo yz)
  change -C ≤ μ-(Real.log (Real.log (z:ℝ))-Real.log (Real.log (y:ℝ))) at lo
  change μ-(Real.log (Real.log (z:ℝ))-Real.log (Real.log (y:ℝ))) ≤ C at hi
  have μLower : L/2 ≤ μ := by linarith
  have μUpper : μ ≤ 2*L := by linarith
  have μNonneg : 0 ≤ μ := by linarith
  have μThree : (3:ℝ) ≤ μ := by linarith
  have testPrimes (p : ℕ) (hp : p ∈ test) : p.Prime ∧ y < p :=
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1⟩
  have cardLe : test.card ≤ z := by
    have sub : test ⊆ Finset.Icc 1 z := by
      intro p hp
      obtain ⟨below, above⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, above⟩
    exact (Finset.card_le_card sub).trans (by simp)
  have cardPow : (test.card:ℝ)^4 ≤ x := by
    have cardLeReal : (test.card:ℝ) ≤ (z:ℝ) := by exact_mod_cast cardLe
    calc
      _ ≤ (x^(1/8:ℝ))^4 := pow_le_pow_left₀ (by positivity) (cardLeReal.trans zLe) 4
      _ = x^(1/2:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul xPos.le]; norm_num
      _ ≤ x := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le xOne
          (show (1/2:ℝ) ≤ 1 by norm_num)
  let few := (Finset.range X).filter fun k => (EnotsWolleyExchange.largeFactors y (k+1)).card ≤ 3
  have bound : (few.card:ℝ)*(μ-3)^4 ≤ x*(μ+3*μ^2)+16*(test.card:ℝ)^4 :=
    few_large_factors_count_le X test testPrimes μThree
  have μMoment : μ+3*μ^2 ≤ 14*L^2 := by
    have squares := pow_le_pow_left₀ μNonneg μUpper 2
    have lSq : L ≤ L^2 := by
      nlinarith [mul_nonneg LPos.le (show 0 ≤ L-1 by linarith)]
    nlinarith only [μUpper, squares, lSq]
  have LsqOne : 1 ≤ L^2 := by
    nlinarith [mul_nonneg LPos.le (show 0 ≤ L-1 by linarith)]
  have scale : (few.card:ℝ)*(L/4)^4 ≤ 30*x*L^2 := by
    calc
      _ ≤ (few.card:ℝ)*(μ-3)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (show L/4 ≤ μ-3 by linarith) 4) (by positivity)
      _ ≤ x*(μ+3*μ^2)+16*(test.card:ℝ)^4 := bound
      _ ≤ x*(14*L^2)+16*x := add_le_add (mul_le_mul_of_nonneg_left μMoment xPos.le)
        (mul_le_mul_of_nonneg_left cardPow (by norm_num))
      _ ≤ x*(14*L^2)+(16*x)*L^2 := add_le_add le_rfl (by
        simpa using mul_le_mul_of_nonneg_left LsqOne (show 0 ≤ 16*x by positivity))
      _ = _ := by ring
  change (few.card:ℝ) ≤ 7680*x/L^2
  have divisor : 0 < L^2 := by positivity
  apply (le_div_iff₀ divisor).mpr
  apply (mul_le_mul_iff_right₀ divisor).mp
  nlinarith only [scale]

/-- The three arithmetic conditions on a full value used in the prime exchange argument. -/
def GoodSource (support : Finset ℕ) (X n : ℕ) : Prop :=
  (EnotsWolleyExchange.targetPart support n:ℝ) ≤ (Real.log (Real.log (X:ℝ)))^4 ∧
    (∀ r : ℕ, r.Prime → largePrimeThreshold X < r → ¬ r^2 ∣ n) ∧
    4 ≤ (EnotsWolleyExchange.largeFactors (largePrimeThreshold X) n).card

open Classical in
/-- The integers with full target support that fail any source condition have density of order
at most the inverse square of log log X. -/
theorem exceptional_full_values_eventually_le (support : Finset ℕ)
    (primes : ∀ p ∈ support, p.Prime) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (((Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
        ¬ GoodSource support X (k+1)).card:ℝ) ≤
      C*(X:ℝ)/(Real.log (Real.log (X:ℝ)))^2 := by
  let B : ℝ := ∏ p : ↥support, (1-((p:ℕ):ℝ)^(-(1/4):ℝ))⁻¹
  have BPos : 0 < B := Finset.prod_pos fun p _ => by
    have pOne : 1 < ((p:ℕ):ℝ) := by exact_mod_cast (primes p p.property).one_lt
    exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg pOne (by norm_num)))
  refine ⟨B+7681, by linarith, ?_⟩
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tNat
  have tDouble : Tendsto (fun X : ℕ => Real.log (Real.log (X:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tLog
  filter_upwards [tendsto_atTop.1 tLog (2:ℝ), tendsto_atTop.1 tDouble (1:ℝ),
    few_large_prime_factors_eventually_le] with X logBig doubleBig fewBound
  let x : ℝ := X
  let L := Real.log (Real.log x)
  let y := largePrimeThreshold X
  let huge := (Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
    L^4 < (EnotsWolleyExchange.targetPart support (k+1):ℝ)
  let square := (Finset.range X).filter fun k => ∃ r : ℕ, y < r ∧ r^2 ∣ k+1
  let few := (Finset.range X).filter fun k => (EnotsWolleyExchange.largeFactors y (k+1)).card ≤ 3
  let bad := (Finset.range X).filter fun k => support ⊆ (k+1).primeFactors ∧
    ¬ GoodSource support X (k+1)
  have LOne : 1 ≤ L := doubleBig
  have LPos : 0 < L := by linarith
  have included : bad ⊆ (huge ∪ square) ∪ few := by
    intro k hk
    obtain ⟨kMem, covered, notGood⟩ := Finset.mem_filter.mp hk
    by_cases partOk : (EnotsWolleyExchange.targetPart support (k+1):ℝ) ≤ L^4
    · by_cases repeated : ∃ r : ℕ, y < r ∧ r^2 ∣ k+1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨kMem, repeated⟩))
      · have tooFew : (EnotsWolleyExchange.largeFactors y (k+1)).card ≤ 3 := by
          by_contra! enough
          refine notGood ⟨partOk, fun r _ high div => repeated ⟨r, high, div⟩, ?_⟩
          change 4 ≤ (EnotsWolleyExchange.largeFactors y (k+1)).card
          omega
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨kMem, tooFew⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨kMem, covered, lt_of_not_ge partOk⟩))
  have count : bad.card ≤ huge.card+square.card+few.card :=
    (Finset.card_le_card included).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hugeBound : (huge.card:ℝ) ≤ B*x/L^2 := by
    have first : (huge.card:ℝ) ≤ x*(L^4)^(-(3/4):ℝ)*B :=
      large_target_part_count_le X (pow_pos LPos 4) primes
    have power : (L^4)^(-(3/4):ℝ) = 1/L^3 := by
      calc
        _ = L^((4:ℝ)*(-(3/4):ℝ)) := by rw [Real.rpow_mul LPos.le]; norm_num
        _ = L^(-((3:ℕ):ℝ)) := by norm_num
        _ = _ := by rw [Real.rpow_neg LPos.le, Real.rpow_natCast, one_div]
    have cube : L^2 ≤ L^3 := by
      calc
        _ = L^2*1 := by ring
        _ ≤ L^2*L := mul_le_mul_of_nonneg_left LOne (sq_nonneg L)
        _ = _ := by ring
    calc
      _ ≤ x*(L^4)^(-(3/4):ℝ)*B := first
      _ = B*x/L^3 := by rw [power]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) cube
  have sqBound : (square.card:ℝ) ≤ x/L^2 := by
    have logTwo : 2 ≤ Real.log x := logBig
    have logXPos : 0 < Real.log x := by linarith
    have floorGap := Nat.lt_floor_add_one ((Real.log x)^3)
    change (Real.log x)^3 < (y:ℝ)+1 at floorGap
    have sqFour : (4:ℝ) ≤ (Real.log x)^2 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) logTwo 2
      norm_num at h
      exact h
    have cubeLarge := mul_le_mul_of_nonneg_left logTwo (sq_nonneg (Real.log x))
    have sqFloor : (Real.log x)^2 ≤ (y:ℝ) := by nlinarith only [floorGap, sqFour, cubeLarge]
    have LLeLog : L ≤ Real.log x := by
      have upper := Real.log_le_sub_one_of_pos logXPos
      change L ≤ Real.log x - 1 at upper
      linarith
    have floorLarge : L^2 ≤ (y:ℝ) := (pow_le_pow_left₀ LPos.le LLeLog 2).trans sqFloor
    have yPos : 0 < y := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < L^2) floorLarge)
    exact (repeated_large_square_count_le X yPos).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) floorLarge)
  change (bad.card:ℝ) ≤ (B+7681)*x/L^2
  calc
    _ ≤ (huge.card:ℝ)+(square.card:ℝ)+(few.card:ℝ) := by exact_mod_cast count
    _ ≤ B*x/L^2+x/L^2+7680*x/L^2 := add_le_add (add_le_add hugeBound sqBound) fewBound
    _ = _ := by ring

end EnotsWolleyExceptions

end

-- CoverageBridge.lean
section

-- Step oeis-a338059.R1.H2.R1.H2
-- Prime recurrence follows the argument in Lemma 4.1 of https://arxiv.org/abs/2609.18054v5.
namespace EnotsWolleyPrimeRuns

private theorem freshCandidate (previous : List ℕ) {a b p : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hpb : p ∣ b) (hpa : ¬ p ∣ a) :
    ∃ m : ℕ, 1 ≤ m ∧ m ∉ previous ∧ 1 < Nat.gcd m b ∧
      Nat.gcd m a = 1 ∧ ¬ m.primeFactors ⊆ b.primeFactors := by
  obtain ⟨q, hqbig, hq⟩ := Nat.exists_infinite_primes (a + b + previous.sum + 1)
  have hqa : ¬ q ∣ a := fun h => by have := Nat.le_of_dvd ha h; omega
  have hqb : ¬ q ∣ b := fun h => by have := Nat.le_of_dvd hb h; omega
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hqle : q ≤ p * q := by
    simpa using Nat.mul_le_mul_right q hp.pos
  have hqmul : q ∣ p * q := dvd_mul_left q p
  have hpmul : p ∣ p * q := dvd_mul_right p q
  refine ⟨p * q, hpos, ?_, ?_, ?_, ?_⟩
  · intro hm
    have hsum : p * q ≤ previous.sum := List.le_sum_of_mem hm
    omega
  · exact hp.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hpmul hpb))
  · exact ((hp.coprime_iff_not_dvd.mpr hpa).mul_left
      (hq.coprime_iff_not_dvd.mpr hqa)).gcd_eq_one
  · intro hs
    have hin : q ∈ (p * q).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqmul, hpos.ne'⟩
    exact hqb (Nat.mem_primeFactors.mp (hs hin)).2.1

private theorem candidate_not_prime_power {m b : ℕ}
    (hg : 1 < Nat.gcd m b) (hnew : ¬ m.primeFactors ⊆ b.primeFactors) (hb : b ≠ 0) :
    ¬ IsPrimePow m := by
  intro h
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd m b ≠ 1 by omega)
  have hpm := dvd_trans hpg (Nat.gcd_dvd_left m b)
  have hpb := dvd_trans hpg (Nat.gcd_dvd_right m b)
  obtain ⟨q, hq, hu⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  apply hnew
  intro r hr
  have hr' := Nat.mem_primeFactors.mp hr
  have er : r = p := (hu r ⟨hr'.1, hr'.2.1⟩).trans (hu p ⟨hp, hpm⟩).symm
  subst r
  exact Nat.mem_primeFactors.mpr ⟨hp, hpb, hb⟩

open OMA.S_oeis_a338059

private theorem table_length : ∀ n, (wtab n).length = n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n+3 => by
      rw [wtab, List.length_append, List.length_singleton, table_length (n+2)]

private theorem table_succ (n : ℕ) : wtab (n+1) = wtab n ++ [W (n+1)] := by
  obtain ⟨x, hx⟩ : ∃ x, wtab (n+1) = wtab n ++ [x] := by
    rcases n with _ | _ | n
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨_,rfl⟩
  have hW : W (n+1) = x := by
    rw [W, hx, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [table_length]),
      table_length, Nat.sub_self]
    rfl
  rwa [hW]

private theorem W_one : W 1 = 1 := rfl

private theorem W_two : W 2 = 2 := rfl

private def candidates (n : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ wtab (n+2) ∧
    1 < Nat.gcd m (W (n+2)) ∧ Nat.gcd m (W (n+1)) = 1 ∧
    ¬ m.primeFactors ⊆ (W (n+2)).primeFactors}

private theorem W_is_inf (n : ℕ) : W (n+3) = sInf (candidates n) := by
  have eq₁ : (wtab (n+2)).getD (n+1) 0 = W (n+2) := rfl
  have eq₂ : (wtab (n+2)).getD n 0 = W (n+1) := by
    change (wtab (n+1+1)).getD n 0 = W (n+1)
    rw [table_succ (n+1), List.getD_append _ _ _ _ (by rw [table_length]; omega)]
    rfl
  rw [W, show (n+3)-1 = n+2 by omega, wtab,
    List.getD_append_right _ _ _ _ (by rw [table_length]), table_length, Nat.sub_self]
  simp only [List.getD_cons_zero, eq₁, eq₂, candidates]

private theorem W_properties (n : ℕ) :
    0 < W (n+1) ∧ 0 < W (n+2) ∧ W (n+3) ∈ candidates n := by
  have complete (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hnew : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬ p ∣ a) :
      ∃ m : ℕ, 1 ≤ m ∧ m ∉ wtab (k+2) ∧ 1 < Nat.gcd m b ∧ Nat.gcd m a = 1 ∧
        ¬ m.primeFactors ⊆ b.primeFactors := by
    obtain ⟨p, hp, hpb, hpa⟩ := hnew
    exact freshCandidate _ ha hb hp hpb hpa
  induction n with
  | zero =>
    have ha : 0 < W 1 := by simp [W_one]
    have hb : 0 < W 2 := by simp [W_two]
    refine ⟨ha, hb, ?_⟩
    rw [W_is_inf]
    exact Nat.sInf_mem (s := candidates 0)
      (complete 0 (W 1) (W 2) ha hb ⟨2, Nat.prime_two, by simp [W_two], by rw [W_one]; decide⟩)
  | succ n ih =>
    obtain ⟨ha, hb, hg⟩ := ih
    rw [candidates, Set.mem_ofPred_eq] at hg
    have hc : 0 < W (n+3) := hg.1
    refine ⟨hb, hc, ?_⟩
    rw [W_is_inf]
    have hn : ∃ p : ℕ, p.Prime ∧ p ∣ W (n+3) ∧ ¬ p ∣ W (n+2) := by
      obtain ⟨p, hp, hn⟩ := Finset.not_subset.mp hg.2.2.2.2
      have hpm := Nat.mem_primeFactors.mp hp
      exact ⟨p, hpm.1, hpm.2.1,
        fun hd => hn (Nat.mem_primeFactors.mpr ⟨hpm.1,hd,hb.ne'⟩)⟩
    exact Nat.sInf_mem (s := candidates (n+1)) (complete (n+1) (W (n+2)) (W (n+3)) hb hc hn)

private theorem W_not_mem_table (n : ℕ) : W (n+3) ∉ wtab (n+2) :=
  (W_properties n).2.2.2.1

private theorem W_not_prime_power (n : ℕ) : ¬ IsPrimePow (W (n+3)) := by
  have h := W_properties n
  exact candidate_not_prime_power h.2.2.2.2.1 h.2.2.2.2.2.2 h.2.1.ne'

private theorem table_mem_iff {x n : ℕ} :
    x ∈ wtab n ↔ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ W i = x := by
  induction n with
  | zero => simp [wtab]
  | succ n ih =>
    rw [table_succ, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, hn, he⟩ | rfl)
      · exact ⟨i, hi, by omega, he⟩
      · exact ⟨n+1, by omega, le_rfl, rfl⟩
    · rintro ⟨i, hi, hin, he⟩
      by_cases en : i = n+1
      · subst i
        exact Or.inr he.symm
      · exact Or.inl ⟨i, hi, by omega, he⟩

private theorem W_fresh (n : ℕ) : W (n+1) ∉ wtab n := by
  rcases n with _ | _ | n
  · simp [wtab]
  · simp [W_two, wtab]
  · exact W_not_mem_table n

theorem W_injOn : Set.InjOn W {i : ℕ | 0 < i} := by
  have unequal {i j : ℕ} (hi : 0 < i) (hij : i < j) : W i ≠ W j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    intro he
    exact W_fresh k (table_mem_iff.mpr ⟨i, hi, by omega, he⟩)
  intro i hi j hj eq
  rcases lt_trichotomy i j with h | h | h
  · exact (unequal hi h eq).elim
  · exact h
  · exact (unequal hj h eq.symm).elim

private theorem W_eventually_gt (bound : ℕ) :
    ∃ N : ℕ, ∀ i : ℕ, N < i → bound < W i := by
  let low : Set ℕ := { i | 0 < i ∧ W i ≤ bound }
  have fin : low.Finite := Set.Finite.of_injOn (t := { n | n ≤ bound })
    (fun _ hi => hi.2) (fun _ hi _ hj eq => W_injOn hi.1 hj.1 eq) (Set.finite_le_nat bound)
  obtain ⟨N, hN⟩ := fin.bddAbove
  refine ⟨N, fun i hi => ?_⟩
  by_contra! h
  exact (not_le_of_gt hi) (hN (show i ∈ low from ⟨by omega, h⟩))

private theorem W_overlap (n : ℕ) :
    ∃ b : ℕ, b.Prime ∧ b ∣ W (n+3) ∧ b ∣ W (n+2) := by
  have hg : 1 < Nat.gcd (W (n+3)) (W (n+2)) := (W_properties n).2.2.2.2.1
  have hne : Nat.gcd (W (n+3)) (W (n+2)) ≠ 1 := by omega
  obtain ⟨b, hb, hbd⟩ := Nat.exists_prime_and_dvd hne
  exact ⟨b, hb, dvd_trans hbd (Nat.gcd_dvd_left _ _), dvd_trans hbd (Nat.gcd_dvd_right _ _)⟩

private theorem W_lagTwo (n : ℕ) : Nat.Coprime (W (n+3)) (W (n+1)) :=
  (W_properties n).2.2.2.2.2.1

private theorem W_prime_power_bound (n : ℕ) {b q e : ℕ} (hb : b.Prime) (hq : q.Prime)
    (he : 0 < e) (hprev : b ∣ W (n+2)) (hback : ¬ b ∣ W (n+1))
    (hqprev : ¬ q ∣ W (n+2)) (hqback : ¬ q ∣ W (n+1))
    (fresh : ∀ i : ℕ, 0 < i → i ≤ n+2 → W i ≠ b * q^e) :
    W (n+3) ≤ b * q^e := by
  have pos : 0 < b * q^e := Nat.mul_pos hb.pos (pow_pos hq.pos _)
  have hd : q ∣ b * q^e := dvd_trans (dvd_pow_self q he.ne') (dvd_mul_left _ _)
  have hbp : b ∣ b * q^e := dvd_mul_right _ _
  have hc : (b * q^e) ∈ candidates n := by
    refine ⟨pos, ?_, ?_, ?_, ?_⟩
    · intro hm
      obtain ⟨i, hi, hin, eq⟩ := table_mem_iff.mp hm
      exact fresh i hi hin eq
    · exact hb.one_lt.trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ pos) (Nat.dvd_gcd hbp hprev))
    · exact ((hb.coprime_iff_not_dvd.mpr hback).mul_left
        ((hq.coprime_iff_not_dvd.mpr hqback).pow_left e)).gcd_eq_one
    · intro hsub
      have hqf : q ∈ (b * q^e).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, pos.ne'⟩
      exact hqprev (Nat.mem_primeFactors.mp (hsub hqf)).2.1
  rw [W_is_inf]
  exact Nat.sInf_le hc

private theorem W_prime_pair_bound (n : ℕ) {b q : ℕ} (hb : b.Prime) (hq : q.Prime)
    (hprev : b ∣ W (n+2)) (hback : ¬ b ∣ W (n+1))
    (hqprev : ¬ q ∣ W (n+2)) (hqback : ¬ q ∣ W (n+1))
    (fresh : ∀ i : ℕ, 0 < i → i ≤ n+2 → W i ≠ b * q) :
    W (n+3) ≤ b * q := by
  simpa using W_prime_power_bound n hb hq (e := 1) (by decide) hprev hback hqprev hqback
    (fun i hi hin => by simpa using fresh i hi hin)

private theorem large_prime_occurs (bound : ℕ) :
    ∃ q : ℕ, q.Prime ∧ bound < q ∧ ∃ i : ℕ, 0 < i ∧ q ∣ W i := by
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (bound+1)
  by_cases seen : ∃ i : ℕ, 0 < i ∧ q ∣ W i
  · exact ⟨q, hq, by omega, seen⟩
  push Not at seen
  obtain ⟨N, hN⟩ := W_eventually_gt (bound*q)
  obtain ⟨b, hb, hbcur, hbprev⟩ := W_overlap N
  have hnob : ¬ b ∣ W (N+1) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo N).gcd_eq_one ▸ Nat.dvd_gcd hbcur h)
  have le : W (N+3) ≤ b*q :=
    W_prime_pair_bound N hb hq hbprev hnob (seen _ (by omega)) (seen _ (by omega))
      (fun i hi _ eq => seen i hi (eq ▸ dvd_mul_left q b))
  refine ⟨b, hb, ?_, N+2, by omega, hbprev⟩
  by_contra! h
  exact (not_le_of_gt (hN (N+3) (by omega))) (le.trans (Nat.mul_le_mul_right q h))

private theorem debut_shape (n : ℕ) {q : ℕ} (hq : q.Prime) (hqd : q ∣ W (n+3))
    (unseen : ∀ i : ℕ, 0 < i → i ≤ n+2 → ¬ q ∣ W i) :
    ∃ b : ℕ, b.Prime ∧ b ∣ W (n+2) ∧ W (n+3) = b*q := by
  obtain ⟨b, hb, hbcur, hbprev⟩ := W_overlap n
  have qNoPrev : ¬ q ∣ W (n+2) := unseen _ (by omega) le_rfl
  have hnob : ¬ b ∣ W (n+1) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo n).gcd_eq_one ▸ Nat.dvd_gcd hbcur h)
  have hbne : b ≠ q := fun eq => qNoPrev (eq ▸ hbprev)
  have co : Nat.Coprime b q := (Nat.coprime_primes hb hq).2 hbne
  have d : b*q ∣ W (n+3) := co.mul_dvd_of_dvd_of_dvd hbcur hqd
  have le : W (n+3) ≤ b*q :=
    W_prime_pair_bound n hb hq hbprev hnob qNoPrev (unseen _ (by omega) (by omega))
      (fun i hi hn eq => unseen i hi hn (eq ▸ dvd_mul_left q b))
  exact ⟨b, hb, hbprev, le_antisymm le (Nat.le_of_dvd (W_properties n).2.2.1 d)⟩


theorem W_pos {i : ℕ} (hi : 0 < i) : 0 < W i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (W_properties n).1

private theorem prime_eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q) :
    p = q :=
  (hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one

private theorem prime_recurs {p : ℕ} (hp : p.Prime) (cutoff : ℕ) :
    ∃ i : ℕ, cutoff ≤ i ∧ p ∣ W i := by
  classical
  by_contra absent
  push Not at absent
  -- Choose a power of p larger than every term in the possibly p-divisible prefix.
  let B := (wtab cutoff).sum
  let e := B+1
  have he : 0 < e := Nat.succ_pos _
  have hpow : B < p^e := (Nat.lt_succ_self B).trans (Nat.lt_pow_self hp.one_lt)
  obtain ⟨N, hN⟩ := W_eventually_gt (p * p^e)
  let K := max cutoff N
  obtain ⟨Q, hQ, hQbig, occurs⟩ := large_prime_occurs ((wtab (K+2)).sum + p)
  let j := Nat.find occurs
  have hj : 0 < j ∧ Q ∣ W j := Nat.find_spec occurs
  have freshQ (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬ Q ∣ W i :=
    fun hd => Nat.find_min occurs hij ⟨hi, hd⟩
  have hjLate : K+2 < j := by
    by_contra! h
    have small : W j ≤ (wtab (K+2)).sum :=
      List.le_sum_of_mem (table_mem_iff.mpr ⟨j, hj.1, h, rfl⟩)
    have large := Nat.le_of_dvd (W_pos hj.1) hj.2
    omega
  let n := j-3
  have hindex : j = n+3 := by dsimp [n]; omega
  have hn : K ≤ n := by omega
  have hcut : cutoff ≤ n := (Nat.le_max_left _ _).trans hn
  have hlate : N ≤ n := (Nat.le_max_right _ _).trans hn
  have noP (i : ℕ) (hi : n ≤ i) : ¬ p ∣ W i := absent i (hcut.trans hi)
  obtain ⟨b, hb, hbprev, debut⟩ := debut_shape n hQ (hindex ▸ hj.2)
    (fun i hi hile => freshQ i hi (by omega))
  -- The fresh candidate Q*p bounds the term after the debut of Q.
  have hpQ : W (n+4) ≤ Q*p := W_prime_pair_bound (n+1) hQ hp
    (hindex ▸ hj.2) (freshQ _ (by omega) (by omega))
    (noP _ (by omega)) (noP _ (by omega)) (by
      intro i hi hin eq
      by_cases h : i < j
      · exact freshQ i hi h (eq ▸ dvd_mul_right Q p)
      · have hi' : i = n+3 := by omega
        subst i
        exact noP _ (by omega) (eq ▸ dvd_mul_left p Q))
  have hpQlt : W (n+4) < Q*p :=
    lt_of_le_of_ne hpQ (fun eq => noP _ (by omega) (eq ▸ dvd_mul_left p Q))
  have nob : ¬ b ∣ W (n+4) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo (n+1)).gcd_eq_one ▸ Nat.dvd_gcd h hbprev)
  have Qnext : Q ∣ W (n+4) := by
    obtain ⟨r, hr, hrcur, hrprev⟩ := W_overlap (n+1)
    change r ∣ W (n+3) at hrprev
    rw [debut] at hrprev
    rcases hr.dvd_mul.mp hrprev with h | h
    · exact (nob (prime_eq_of_dvd hr hb h ▸ hrcur)).elim
    · exact prime_eq_of_dvd hr hQ h ▸ hrcur
  obtain ⟨v, hv⟩ := Qnext
  have hvl : v < p := Nat.lt_of_mul_lt_mul_left (hv ▸ hpQlt)
  have hvne : v ≠ 1 := by
    intro h
    have Eq : W (n+4) = Q := by simpa [h] using hv
    exact W_not_prime_power (n+1) (Eq.symm ▸ hQ.isPrimePow)
  have hvpos : 0 < v := by
    by_contra! h
    have z : v = 0 := by omega
    exact (W_pos (i := n+4) (by omega)).ne' (by simp [hv, z])
  obtain ⟨u, hu, hud⟩ := Nat.exists_prime_and_dvd hvne
  have huLe := Nat.le_of_dvd hvpos hud
  have huNext : u ∣ W (n+4) := hv.symm ▸ dvd_trans hud (dvd_mul_left v Q)
  have huNoDebut : ¬ u ∣ W (n+3) := by
    intro h
    rw [debut] at h
    rcases hu.dvd_mul.mp h with h | h
    · exact nob (prime_eq_of_dvd hu hb h ▸ huNext)
    · have Eq := prime_eq_of_dvd hu hQ h
      omega
  -- Replacing Q by a fixed power of p makes the following term bounded.
  have candidateFresh (i : ℕ) (hi : 0 < i) (_ : i ≤ n+4) :
      W i ≠ u * p^e := by
    intro eq
    by_cases h : cutoff ≤ i
    · exact absent i h (eq ▸ dvd_trans (dvd_pow_self p he.ne') (dvd_mul_left (p^e) u))
    · have hs : W i ≤ B := List.le_sum_of_mem (table_mem_iff.mpr ⟨i, hi, by omega, rfl⟩)
      have hlarge : p^e ≤ u * p^e := by
        simpa using Nat.mul_le_mul_right (p^e) hu.pos
      omega
  have upper : W (n+5) ≤ u * p^e := W_prime_power_bound (n+2) hu hp he huNext
    huNoDebut (noP _ (by omega)) (noP _ (by omega)) candidateFresh
  exact (not_le_of_gt (hN (n+5) (by omega)))
    (upper.trans (Nat.mul_le_mul_right _ (by omega)))

theorem run_starts : OMA.R_oeis_a338059_R1_H2_R1.H2 := by
  intro p hp bound
  obtain ⟨N, hN⟩ := W_eventually_gt bound
  obtain ⟨j, hj, hpd⟩ := prime_recurs hp (N+3)
  by_cases hprev : p ∣ W (j-1)
  · have lag := W_lagTwo (j-3)
    rw [show j-3+3 = j by omega, show j-3+1 = j-2 by omega] at lag
    have hback : ¬ p ∣ W (j-2) :=
      fun h => hp.not_dvd_one (lag.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
    refine ⟨j-1, by omega, hprev, ?_, ?_⟩
    · rwa [show j-1-1 = j-2 by omega]
    · rw [show j-1+1 = j by omega]
      exact hN _ (by omega)
  · exact ⟨j, by omega, hpd, hprev, hN _ (by omega)⟩

end EnotsWolleyPrimeRuns

end

theorem OMA.solution : OMA.R_oeis_a338059_R1_H2_R1.H2 :=
  EnotsWolleyPrimeRuns.run_starts
