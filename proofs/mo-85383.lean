import OMAStatements.S_mo_85383

/- Infinitely many non-Wolstenholme primes.
Credit: the argument is that of H. Bachmann, There are infinitely many non-Wolstenholme
and non-Wieferich primes (2026), following its public Lean formalization.
The asymptotic theta(x) ~ x is ported from the PrimeNumberTheoremAnd project
(Apache License 2.0), via an accepted proof in this repository. The equivalence of the
binomial and Bernoulli forms is taken from another accepted proof in this repository. -/

section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

end Function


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

end PNTX_Base

-- Ported from PrimeNumberTheoremAnd: Sobolev.lean
section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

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

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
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

end PNTX_Sobolev

-- Ported from PrimeNumberTheoremAnd: Fourier.lean
section PNTX_Fourier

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

end PNTX_Fourier

-- Ported from PrimeNumberTheoremAnd: SmoothExistence.lean
section PNTX_Smooth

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



end PNTX_Smooth

-- Ported from PrimeNumberTheoremAnd: Wiener.lean (up to and including theorem WeakPNT)
section PNTX_Wiener

-- note: the opening of ArithmeticFunction introduces a symbol σ that seems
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
  congr 1; ext t
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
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

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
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
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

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
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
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

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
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

lemma pntx_sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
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
  simp only [nsmul_eq_mul, ← Finset.mul_sum, pntx_sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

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
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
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

  -- Shorter names for clarity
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
    simp only [ofReal_inj, indicator_apply_eq_self, mem_setOf_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end PNTX_Wiener

-- Ported from PrimeNumberTheoremAnd: Consequences.lean (selected lemmas up to chebyshev_asymptotic), followed by the new proof of H1
section PNTX_Conseq

section PNTConseq
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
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
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_setOf_eq]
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

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end PNTConseq
end PNTX_Conseq

section NWFile_Basic
/-
Definitions for the first assertion of the Main Theorem of H. Bachmann, *There are infinitely many non-Wolstenholme and non-Wieferich primes*:
infinitely many primes `p` do not divide the numerator of `B_{p-3}`. The formal proof uses the
interval `2m < n ≤ ⌊p/6⌋` instead of `⌊p/4⌋ < n ≤ ⌊p/3⌋` (see README.md).

Notation of the paper:
* `Hs k N = H_N^{(k)} = ∑_{n=1}^N n^{-k}`,
* `Ds z x k = D_{x,k}(z)`,
* `PF`, `entry`: the partial-fraction expansion of `E_{a,r} O_{b,s}` applied to a function
  `f x k` of the pole position `x` and the order `k`,
* `K m z`: the `2m × 2m` matrix with entries `T_R(z)`. The rational matrix of the paper is
  `K m (-6⁻¹ : ℚ)`.
Inverses are `Ring.inverse`, so that everything is defined over any commutative ring.
-/

open Finset

namespace NonWolstenholme

section Gen
variable {R : Type*} [CommRing R]

/-- `H_N^{(k)}`. -/
noncomputable def Hs (k N : ℕ) : R := ∑ n ∈ Icc 1 N, Ring.inverse (n : R) ^ k

/-- `D_{x,k}(z)`: `∑_{j=1}^x (z+j)^{-k}` for `x ≥ 0` and `-∑_{j=0}^{-x-1} (z-j)^{-k}` for `x < 0`. -/
noncomputable def Ds (z : R) (x : ℤ) (k : ℕ) : R :=
  if 0 ≤ x then ∑ j ∈ Icc 1 x.toNat, Ring.inverse (z + j) ^ k
  else -∑ j ∈ range (-x).toNat, Ring.inverse (z - j) ^ k

/-- Coefficient of `(t+x)^{-k}` in `(t+x)^{-r} (t+y)^{-s}` for `d = y - x ≠ 0`. -/
noncomputable def coef (r s k : ℕ) (d : ℤ) : R :=
  (-1) ^ (r - k) * ((r + s - k - 1).choose (s - 1) : R) * Ring.inverse (d : R) ^ (r + s - k)

/-- Partial fractions of `(t+x)^{-r} (t+y)^{-s}`, with `(t+u)^{-k}` replaced by `f u k`. -/
noncomputable def PF (f : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) : R :=
  if x = y then f x (r + s) else
    (∑ k ∈ Icc 1 r, coef r s k (y - x) * f x k) + ∑ k ∈ Icc 1 s, coef s r k (x - y) * f y k

/-- Partial fractions of `E_{a,r}(t) O_{b,s}(t)`, with `(t+u)^{-k}` replaced by `f u k`. -/
noncomputable def entry (f : ℤ → ℕ → R) (a r b s : ℕ) : R :=
  PF f a r b s + (-1) ^ r * PF f (-a) r b s - (-1) ^ s * PF f a r (-b) s
    - (-1) ^ (r + s) * PF f (-a) r (-b) s

/-- Rows and columns: `(a-1, r-1)` with `1 ≤ a ≤ m`, `r ∈ {1,2}`. -/
abbrev Idx (m : ℕ) := Fin m × Fin 2

/-- The function `x, k ↦ D_{x,k}(z) - H_{2m+x}^{(k)}`. -/
noncomputable def Tf (m : ℕ) (z : R) : ℤ → ℕ → R := fun x k => Ds z x k - Hs k (2 * m + x).toNat

/-- The matrix `K_m` with entries `T_R(z)`. -/
noncomputable def K (m : ℕ) (z : R) : Matrix (Idx m) (Idx m) R :=
  fun i j => entry (Tf m z) (i.1 + 1) (i.2 + 1) (j.1 + 1) (j.2 + 1)

end Gen

/-- The rational matrix of the paper. -/
noncomputable abbrev Kq (m : ℕ) : Matrix (Idx m) (Idx m) ℚ := K m (-(6 : ℚ)⁻¹)

section Field
variable {F : Type*} [Field F]

/-- `E_{a,r}(t)`. -/
def Ef (a r : ℕ) (t : F) : F := (t + a)⁻¹ ^ r + (-1) ^ r * (t - a)⁻¹ ^ r
/-- `O_{a,r}(t)`. -/
def Of (a r : ℕ) (t : F) : F := (t + a)⁻¹ ^ r - (-1) ^ r * (t - a)⁻¹ ^ r

/-- The integers of the oriented interval between `2m` and `h`. -/
def nodes (m h : ℕ) : Finset ℕ := if 2 * m ≤ h then Ioc (2 * m) h else Ioc h (2 * m)

/-- The orientation sign. -/
def sgn (m h : ℕ) : F := if 2 * m ≤ h then 1 else -1

/-- The signed sum of the rank-one matrices `E(n) O(n)^T` over the oriented interval. -/
def Gram (m h : ℕ) : Matrix (Idx m) (Idx m) F := fun i j =>
  sgn m h * ∑ n ∈ nodes m h, Ef (i.1 + 1) (i.2 + 1) (n : F) * Of (j.1 + 1) (j.2 + 1) (n : F)

/-- The matrix `J` (entry `1` for `a = b`, `r + s = 3`). -/
def Jm (m : ℕ) : Matrix (Idx m) (Idx m) F := fun i j => if i.1 = j.1 ∧ i.2 ≠ j.2 then 1 else 0

end Field

/-- The hypothesis to be refuted: `p` is a Wolstenholme prime. -/
def IsW (p : ℕ) : Prop := (p : ℤ) ∣ (bernoulli (p - 3)).num

end NonWolstenholme

end NWFile_Basic

section NWFile_Sixth
/-
`H^{(3)}_{⌊p/6⌋} ≡ -30 B_{p-3} (mod p)`. Only the consequence for Wolstenholme primes is needed.
-/

open Finset

namespace NonWolstenholme

namespace SixthAux

open Polynomial

/-- `k^n ∑_{j<k} B_n(X + j/k) - k B_n(kX)`, which vanishes by the multiplication formula. -/
noncomputable def mulQ (k n : ℕ) : ℚ[X] :=
  C ((k : ℚ) ^ n) * ∑ j ∈ range k, (Polynomial.bernoulli n).comp (X + C ((j : ℚ) / k)) -
    C (k : ℚ) * (Polynomial.bernoulli n).comp (C (k : ℚ) * X)

theorem mulQ_periodic (k n : ℕ) (hk : 0 < k) (x : ℚ) :
    (mulQ k n).eval (x + 1 / k) = (mulQ k n).eval x := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  set f : ℕ → ℚ := fun j => (Polynomial.bernoulli n).eval (x + j / k) with hf
  have hshift : ∑ j ∈ range k, (Polynomial.bernoulli n).eval (x + 1 / k + j / k) =
      ∑ j ∈ range k, f j + f k - f 0 := by
    have h1 := Finset.sum_range_succ' f k
    have h2 := Finset.sum_range_succ f k
    have h3 : ∑ j ∈ range k, (Polynomial.bernoulli n).eval (x + 1 / k + j / k) =
        ∑ j ∈ range k, f (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hf]
      congr 1
      push_cast
      ring
    rw [h3]
    linarith
  have hfk : f k = (Polynomial.bernoulli n).eval x + n * x ^ (n - 1) := by
    simp only [hf]
    rw [div_self hk', add_comm, bernoulli_eval_one_add]
  have hf0 : f 0 = (Polynomial.bernoulli n).eval x := by simp [hf]
  have hkx : (k : ℚ) * (x + 1 / k) = 1 + k * x := by field_simp; ring
  simp only [mulQ, eval_sub, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_add, eval_X]
  rw [hshift, hfk, hf0, hkx, bernoulli_eval_one_add]
  simp only [hf]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

theorem derivative_eq_zero_of_periodic (Q : ℚ[X]) (a : ℚ) (ha : a ≠ 0)
    (h : ∀ x, Q.eval (x + a) = Q.eval x) : derivative Q = 0 := by
  have hR : Q - C (Q.eval 0) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hm : ∀ m : ℕ, Q.eval (m * a) = Q.eval 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show ((m + 1 : ℕ) : ℚ) * a = m * a + a by push_cast; ring, h, ih]
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℚ) * a) ?_ ?_
    · intro m m' hmm
      simp only at hmm
      exact_mod_cast mul_right_cancel₀ ha hmm
    · intro m
      simp [hm]
  have : Q = C (Q.eval 0) := sub_eq_zero.mp hR
  rw [this, derivative_C]

theorem eval_derivative_mulQ (k m : ℕ) (x : ℚ) :
    (derivative (mulQ k (m + 1))).eval x = ((m + 1) * k) * (mulQ k m).eval x := by
  simp only [mulQ, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_sum, derivative_comp, derivative_add, derivative_X, derivative_bernoulli_add_one,
    eval_sub, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_add, eval_X, eval_one,
    eval_natCast, mul_comp, natCast_comp, add_comp, one_comp, eval_zero]
  rw [mul_sub]
  simp only [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

theorem mulQ_eval_eq_zero (k n : ℕ) (hk : 0 < k) (x : ℚ) : (mulQ k n).eval x = 0 := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hd := derivative_eq_zero_of_periodic (mulQ k (n + 1)) (1 / k) (by simpa using hk')
    (mulQ_periodic k (n + 1) hk)
  have h := eval_derivative_mulQ k n x
  rw [hd, eval_zero] at h
  have hne : ((n : ℚ) + 1) * k ≠ 0 := mul_ne_zero (by positivity) hk'
  exact (mul_eq_zero.mp h.symm).resolve_left hne

theorem mul_formula_zero (d k : ℕ) (hk : 0 < k) :
    (k : ℚ) ^ d * ∑ j ∈ range k, (Polynomial.bernoulli d).eval ((j : ℚ) / k) =
      k * _root_.bernoulli d := by
  have h := mulQ_eval_eq_zero k d hk 0
  simp only [mulQ, eval_sub, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_add, eval_X,
    zero_add, mul_zero, bernoulli_eval_zero] at h
  linarith

theorem bernoulli_eval_sixth (d : ℕ) (hd : Even d) :
    2 * 6 ^ d * (Polynomial.bernoulli d).eval (1 / 6) =
      _root_.bernoulli d * (6 - 3 * 2 ^ d - 2 * 3 ^ d + 6 ^ d) := by
  have h6 := mul_formula_zero d 6 (by norm_num)
  have h3 := mul_formula_zero d 3 (by norm_num)
  have h2 := mul_formula_zero d 2 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h6 h3 h2
  norm_num at h6 h3 h2
  have hs := bernoulli_eval_one_sub d (1 / 6)
  rw [hd.neg_one_pow, one_mul] at hs
  norm_num at hs
  have h623 : (6 : ℚ) ^ d = 2 ^ d * 3 ^ d := by rw [← mul_pow]; norm_num
  rw [h623] at h6 ⊢
  linear_combination h6 - 2 ^ d * h3 - 3 ^ d * h2 - 2 ^ d * 3 ^ d * hs

section Red

variable (p : ℕ) [hp : Fact p.Prime]

/-- The rationals whose denominator is prime to `p`. -/
def Zq : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb := fun h =>
    ((Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by simpa using hp.out.one_lt.ne'
  add_mem' {a b} ha hb := fun h =>
    ((Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by simpa using hp.out.one_lt.ne'
  neg_mem' {a} ha := by simpa using ha

theorem den_ne_zero_of_mem {q : ℚ} (h : q ∈ Zq p) : ((q.den : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact h

/-- Reduction modulo `p`. -/
noncomputable def redq : Zq p →+* ZMod p where
  toFun q := ((q : ℚ) : ZMod p)
  map_one' := by simp
  map_mul' a b := Rat.cast_mul_of_ne_zero (den_ne_zero_of_mem p a.2) (den_ne_zero_of_mem p b.2)
  map_zero' := by simp
  map_add' a b := Rat.cast_add_of_ne_zero (den_ne_zero_of_mem p a.2) (den_ne_zero_of_mem p b.2)

theorem coe_ofNat_Zq (n : ℕ) [n.AtLeastTwo] :
    (((no_index (OfNat.ofNat n)) : Zq p) : ℚ) = OfNat.ofNat n :=
  map_ofNat (Zq p).subtype n

theorem redq_apply (q : Zq p) : redq p q = ((q : ℚ) : ZMod p) := rfl

theorem inv_mem_Zq (n : ℕ) (hn : ¬ p ∣ n) : (n : ℚ)⁻¹ ∈ Zq p := by
  show ¬ p ∣ ((n : ℚ)⁻¹).den
  rw [Rat.inv_natCast_den]
  split_ifs
  · exact hp.out.not_dvd_one
  · exact hn

omit hp in
theorem not_dvd_of_lt {n : ℕ} (h0 : 0 < n) (hn : n < p) : ¬ p ∣ n :=
  Nat.not_dvd_of_pos_of_lt h0 hn

theorem natCast_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact not_dvd_of_lt p h0 hn

theorem bernoulli_mem_Zq (j : ℕ) (hj : j + 3 ≤ p) : _root_.bernoulli j ∈ Zq p := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | hodd
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [show k + k = 2 * k by ring]
    have hB : _root_.bernoulli (2 * k) = (z : ℚ) - ∑ q ∈ range (2 * k + 2) with
        q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q := by
      rw [hz]; ring
    rw [hB]
    refine sub_mem (intCast_mem _ z) (sum_mem fun q hq => ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [one_div]
    exact inv_mem_Zq p q (not_dvd_of_lt p hq.2.1.pos (by omega))
  · rcases Nat.lt_or_ge 1 j with h1 | h1
    · rw [bernoulli_eq_zero_of_odd hodd h1]
      exact zero_mem _
    · have : j = 1 := by obtain ⟨m, rfl⟩ := hodd; omega
      subst this
      rw [_root_.bernoulli_one, neg_div, one_div]
      refine neg_mem ?_
      exact_mod_cast inv_mem_Zq p 2 (not_dvd_of_lt p (by norm_num) (by omega))

theorem bernoulliPoly_coeffs (d : ℕ) (hd : d + 3 ≤ p) :
    ((Polynomial.bernoulli d).coeffs : Set ℚ) ⊆ Zq p := by
  intro c hc
  obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
  rw [coeff_bernoulli]
  split_ifs
  · exact mul_mem (bernoulli_mem_Zq p _ (by omega)) (natCast_mem _ _)
  · exact zero_mem _

end Red

end SixthAux

/-- At a Wolstenholme prime `p ≥ 7` the sum `∑_{n ≤ ⌊p/6⌋} n^{-3}` vanishes modulo `p`. -/
theorem sixth_vanish (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (hW : IsW p) :
    (Hs 3 (p / 6) : ZMod p) = 0 := by
  open SixthAux Polynomial in
  have hpp := (Fact.out : p.Prime)
  set e := p - 4 with he
  have hde : p - 3 = e + 1 := by omega
  set q := p / 6 with hq
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hpp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hev : Even (e + 1) := ⟨(p - 3) / 2, by omega⟩
  -- the integral polynomial
  have hco := bernoulliPoly_coeffs p (e + 1) (by omega)
  set Pz := (Polynomial.bernoulli (e + 1)).toSubring (Zq p) hco with hPz
  have hcoe : ∀ x : Zq p, ((Pz.eval x : Zq p) : ℚ) = (Polynomial.bernoulli (e + 1)).eval (x : ℚ) := by
    intro x
    have := Polynomial.eval₂_at_apply (p := Pz) (Zq p).subtype x
    rw [← eval_map, map_toSubring] at this
    exact this.symm
  have hred : ∀ x : Zq p, redq p (Pz.eval x) = (Pz.map (redq p)).eval (redq p x) := by
    intro x
    rw [eval_map, eval₂_at_apply]
  -- the Bernoulli number
  set b : Zq p := ⟨_root_.bernoulli (e + 1), bernoulli_mem_Zq p _ (by omega)⟩ with hb
  have hb0 : redq p b = 0 := by
    rw [redq_apply, Rat.cast_def]
    have : (((_root_.bernoulli (e + 1)).num : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [← hde]
      exact hW
    simp [hb, this]
  -- the point 1/6
  have h6p : ¬ p ∣ 6 := not_dvd_of_lt p (by norm_num) (by omega)
  set s : Zq p := ⟨((6 : ℕ) : ℚ)⁻¹, inv_mem_Zq p 6 h6p⟩ with hs
  have h6ne : (6 : ZMod p) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt p (n := 6) (by norm_num) (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt p (n := 2) (by norm_num) (by omega)
  have hs6 : redq p s * 6 = 1 := by
    have : s * 6 = 1 := by
      apply Subtype.ext
      simp [hs, coe_ofNat_Zq]
    have h := congrArg (redq p) this
    rw [map_mul, map_ofNat, map_one] at h
    exact h
  have hPs : redq p (Pz.eval s) = 0 := by
    have hZ : (2 * 6 ^ (e + 1) : Zq p) * Pz.eval s =
        b * (6 - 3 * 2 ^ (e + 1) - 2 * 3 ^ (e + 1) + 6 ^ (e + 1)) := by
      apply Subtype.ext
      push_cast
      simp only [coe_ofNat_Zq]
      rw [hcoe]
      have := bernoulli_eval_sixth (e + 1) hev
      simpa [hs, hb] using this
    have := congrArg (redq p) hZ
    simp only [map_mul, map_pow, hb0, zero_mul] at this
    rw [map_ofNat, map_ofNat] at this
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2ne (pow_ne_zero _ h6ne))
  have hP1s : redq p (Pz.eval (1 - s)) = 0 := by
    have : Pz.eval (1 - s) = Pz.eval s := by
      apply Subtype.ext
      rw [hcoe, hcoe]
      push_cast
      rw [bernoulli_eval_one_sub, hev.neg_one_pow, one_mul]
    rw [this, hPs]
  have hPN : redq p (Pz.eval ((q + 1 : ℕ) : Zq p)) = 0 := by
    have h6N : ((q + 1 : ℕ) : ZMod p) * 6 = if p % 6 = 5 then 1 else 5 := by
      rcases hmod with h | h
      · have : (q + 1) * 6 = p + 5 := by omega
        have h' := congrArg (fun n : ℕ => (n : ZMod p)) this
        simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add] at h'
        rw [if_neg (show ¬ (p % 6 = 5) by omega)]
        exact_mod_cast h'
      · have : (q + 1) * 6 = p + 1 := by omega
        have h' := congrArg (fun n : ℕ => (n : ZMod p)) this
        simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add] at h'
        rw [if_pos h]
        exact_mod_cast h'
    rw [hred, map_natCast]
    rcases hmod with h | h
    · rw [if_neg (show ¬ (p % 6 = 5) by omega)] at h6N
      have : ((q + 1 : ℕ) : ZMod p) = redq p (1 - s) := by
        apply mul_right_cancel₀ h6ne
        rw [h6N, map_sub, map_one, sub_mul, hs6]
        norm_num
      rw [this, ← hred, hP1s]
    · rw [if_pos h] at h6N
      have : ((q + 1 : ℕ) : ZMod p) = redq p s := by
        apply mul_right_cancel₀ h6ne
        rw [h6N, hs6]
      rw [this, ← hred, hPs]
  -- the power sum
  have hsumQ := sum_range_pow_eq_bernoulli_sub (q + 1) e
  have hZ : ((e + 1 : ℕ) : Zq p) * ∑ k ∈ range (q + 1), (k : Zq p) ^ e =
      Pz.eval ((q + 1 : ℕ) : Zq p) - b := by
    apply Subtype.ext
    push_cast
    rw [hcoe]
    simpa [hb] using hsumQ
  have hZ' := congrArg (redq p) hZ
  simp only [map_mul, map_sum, map_pow, map_natCast, map_sub, hPN, hb0, sub_zero] at hZ'
  have hsum : ∑ k ∈ range (q + 1), (k : ZMod p) ^ e = 0 :=
    (mul_eq_zero.mp hZ').resolve_left (natCast_ne_zero_of_lt p (by omega) (by omega))
  -- Fermat
  have hferm : ∀ a : ZMod p, Ring.inverse a ^ 3 = a ^ e := by
    intro a
    rw [Ring.inverse_eq_inv']
    rcases eq_or_ne a 0 with rfl | ha
    · rw [inv_zero, zero_pow (by norm_num), zero_pow (by omega)]
    · have h1 : a ^ e * a ^ 3 = 1 := by
        rw [← pow_add, show e + 3 = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one ha
      rw [inv_pow, eq_comm]
      exact eq_inv_of_mul_eq_one_left h1
  rw [← hsum]
  unfold Hs
  simp only [hferm]
  refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
  · simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
    omega
  · have : n = 0 := by
      simp only [Finset.mem_Icc, Finset.mem_range] at hn hn'
      omega
    subst this
    simp [zero_pow (show e ≠ 0 by omega)]

end NonWolstenholme

end NWFile_Sixth

section NWFile_Interval
/-
The interval identity: modulo `p`, `K_m` is the signed sum of the rank-one matrices
`E(n) O(n)^T` over `2m < n ≤ ⌊p/6⌋`, plus `2 H^{(3)}_{⌊p/6⌋} J`.
-/

open Finset

namespace NonWolstenholme

section Gen
variable {R : Type*} [CommRing R]

lemma inverse_neg' (u : R) : Ring.inverse (-u) = -Ring.inverse u := by
  by_cases hu : IsUnit u
  · have hu' : IsUnit (-u) := (IsUnit.neg_iff u).2 hu
    calc Ring.inverse (-u) = Ring.inverse (-u) * ((-u) * (-Ring.inverse u)) := by
          rw [neg_mul_neg, Ring.mul_inverse_cancel u hu, mul_one]
      _ = (Ring.inverse (-u) * (-u)) * (-Ring.inverse u) := by ring
      _ = -Ring.inverse u := by rw [Ring.inverse_mul_cancel _ hu', one_mul]
  · have hu' : ¬ IsUnit (-u) := fun h => hu ((IsUnit.neg_iff u).1 h)
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', neg_zero]

lemma inverse_neg_pow (u : R) (k : ℕ) :
    Ring.inverse (-u) ^ k = (-1) ^ k * Ring.inverse u ^ k := by
  rw [inverse_neg', neg_pow]

lemma sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Icc 1 n, f j = ∑ j ∈ range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma Ds_reflect (z : R) (x : ℤ) (k : ℕ) :
    Ds (-1 - z) x k = (-1) ^ (k + 1) * Ds z (-x) k := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : ¬ (0 ≤ x) := by omega
    have h2 : 0 ≤ -x := by omega
    simp only [Ds, h1, h2, ite_false, ite_true, sum_Icc_one_eq_range, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have : -1 - z - (j : R) = -(z + ((j + 1 : ℕ) : R)) := by push_cast; ring
    rw [this, inverse_neg_pow, pow_succ]; ring
  · simp [Ds]
  · have h1 : ¬ (0 ≤ -x) := by omega
    have h2 : 0 ≤ x := by omega
    simp only [Ds, h1, h2, ite_false, ite_true, sum_Icc_one_eq_range, neg_neg, mul_neg, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have : -1 - z + ((j + 1 : ℕ) : R) = -(z - (j : R)) := by push_cast; ring
    rw [this, inverse_neg_pow, pow_succ]; ring

lemma coef_neg (r s k : ℕ) (d : ℤ) :
    (coef r s k (-d) : R) = (-1) ^ (r + s - k) * coef r s k d := by
  simp only [coef, Int.cast_neg, inverse_neg_pow]; ring

lemma PF_reflect (g : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => (-1) ^ (k + 1) * g (-u) k) x r y s
      = (-1) ^ (r + s + 1) * PF g (-x) r (-y) s := by
  by_cases hxy : x = y
  · subst hxy; simp [PF]
  · have hxy' : ¬ (-x = -y) := by omega
    simp only [PF, hxy, hxy', ite_false, mul_add, mul_sum]
    have e1 : -y - -x = -(y - x) := by ring
    have e2 : -x - -y = -(x - y) := by ring
    rw [e1, e2]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ r := (mem_Icc.1 hk).2
      obtain ⟨e, he⟩ : ∃ e, r + s = k + e := ⟨r + s - k, by omega⟩
      rw [coef_neg, show r + s - k = e by omega, he]
      have : ((-1 : R) ^ e) * (-1) ^ e = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (-(-1 : R) ^ (k + 1) * coef r s k (y - x) * g (-x) k) * this
    · refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ s := (mem_Icc.1 hk).2
      obtain ⟨e, he⟩ : ∃ e, s + r = k + e := ⟨s + r - k, by omega⟩
      rw [coef_neg, show s + r - k = e by omega, show r + s = k + e by omega]
      have : ((-1 : R) ^ e) * (-1) ^ e = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (-(-1 : R) ^ (k + 1) * coef s r k (x - y) * g (-y) k) * this

lemma PF_sub (f g : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => f u k - g u k) x r y s = PF f x r y s - PF g x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_sub, sum_sub_distrib]; ring

lemma entry_sub (f g : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => f u k - g u k) a r b s = entry f a r b s - entry g a r b s := by
  simp only [entry, PF_sub]; ring

lemma entry_reflect (g : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => (-1) ^ (k + 1) * g (-u) k) a r b s = entry g a r b s := by
  rw [entry, entry]
  simp only [PF_reflect, neg_neg]
  simp only [pow_add, pow_one]
  rcases neg_one_pow_eq_or R r with hr | hr <;> rcases neg_one_pow_eq_or R s with hs | hs <;>
    rw [hr, hs] <;> ring


lemma PF_add (f g : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => f u k + g u k) x r y s = PF f x r y s + PF g x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_add, sum_add_distrib]; ring

lemma entry_add (f g : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => f u k + g u k) a r b s = entry f a r b s + entry g a r b s := by
  simp only [entry, PF_add]; ring

lemma PF_mul (c : R) (f : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => c * f u k) x r y s = c * PF f x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_add, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ => by ring

lemma entry_mul (c : R) (f : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => c * f u k) a r b s = c * entry f a r b s := by
  simp only [entry, PF_mul]; ring

lemma PF_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => ∑ n ∈ S, f n u k) x r y s = ∑ n ∈ S, PF (f n) x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_sum, sum_add_distrib]
    congr 1 <;> exact sum_comm

lemma entry_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => ∑ n ∈ S, f n u k) a r b s = ∑ n ∈ S, entry (f n) a r b s := by
  simp only [entry, PF_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]

lemma entry_congr (f g : ℤ → ℕ → R) (a r b s : ℕ) (h1 : ∀ k, f a k = g a k)
    (h2 : ∀ k, f (-a) k = g (-a) k) (h3 : ∀ k, f b k = g b k) (h4 : ∀ k, f (-b) k = g (-b) k) :
    entry f a r b s = entry g a r b s := by
  simp only [entry, PF, h1, h2, h3, h4]

lemma Hs_succ (k N : ℕ) : (Hs k (N + 1) : R) = Hs k N + Ring.inverse ((N + 1 : ℕ) : R) ^ k := by
  simp only [Hs]; rw [sum_Icc_succ_top (by omega)]

lemma Hs_add_nat (k h d : ℕ) :
    (Hs k (h + d) : R) = Hs k h + ∑ j ∈ Icc 1 d, Ring.inverse ((h : R) + j) ^ k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Hs_succ, ih, sum_Icc_succ_top (by omega)]
    push_cast; ring_nf

lemma Hs_sub_nat (k h0 v : ℕ) :
    (Hs k (h0 + v) : R) = Hs k h0 + ∑ j ∈ range v, Ring.inverse (((h0 + v : ℕ) : R) - j) ^ k := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [← add_assoc, Hs_succ, ih, sum_range_succ']
    have e : ∀ j : ℕ, ((h0 + v + 1 : ℕ) : R) - ((j + 1 : ℕ) : R) = ((h0 + v : ℕ) : R) - j := by
      intro j; push_cast; ring
    simp only [e, Nat.cast_zero, sub_zero]; ring

lemma Hs_shift (k h : ℕ) (u : ℤ) (hu : -(h : ℤ) ≤ u) :
    (Hs k ((h : ℤ) + u).toNat : R) = Hs k h + Ds (h : R) u k := by
  by_cases h0 : 0 ≤ u
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, u = d := ⟨u.toNat, (Int.toNat_of_nonneg h0).symm⟩
    have : ((h : ℤ) + d).toNat = h + d := by omega
    simp only [this, Ds, h0, ite_true, Int.toNat_natCast, Hs_add_nat]
  · obtain ⟨v, hv⟩ : ∃ v : ℕ, u = -(v : ℤ) := ⟨(-u).toNat, by omega⟩
    obtain ⟨h0', rfl⟩ : ∃ h0' : ℕ, h = h0' + v := ⟨h - v, by omega⟩
    have : ((((h0' + v : ℕ) : ℤ)) + u).toNat = h0' := by omega
    have hv' : (-u).toNat = v := by omega
    simp only [this, Ds, h0, ite_false, hv', Hs_sub_nat]; ring

end Gen

section Field
variable {F : Type*} [Field F]

lemma PF_inv (t : F) (x y : ℤ) (r s : ℕ) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2)
    (hx : t + x ≠ 0) (hy : t + y ≠ 0) (hxy : x ≠ y → (y : F) - x ≠ 0) :
    PF (fun u k => (t + u)⁻¹ ^ k) x r y s = (t + x)⁻¹ ^ r * (t + y)⁻¹ ^ s := by
  unfold PF
  split_ifs with h
  · subst h; exact pow_add _ _ _
  · have hd := hxy h
    have hd' : (x : F) - y ≠ 0 := fun h' => hd (by linear_combination -h')
    have I2 : Icc (1 : ℕ) 2 = {1, 2} := by decide
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp [coef, Ring.inverse_eq_inv', I2] <;> field_simp <;> ring


lemma EO_entry (t : F) (a b r s : ℕ) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2)
    (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) (h3 : t + b ≠ 0) (h4 : t - b ≠ 0)
    (hd1 : a ≠ b → (b : F) - a ≠ 0) (hd2 : (b : F) + a ≠ 0) :
    Ef a r t * Of b s t = entry (fun u k => (t + u)⁻¹ ^ k) a r b s := by
  have h1' : t + ((a : ℤ) : F) ≠ 0 := by simpa using h1
  have h2' : t + ((-(a : ℤ) : ℤ) : F) ≠ 0 := by simpa [sub_eq_add_neg] using h2
  have h3' : t + ((b : ℤ) : F) ≠ 0 := by simpa using h3
  have h4' : t + ((-(b : ℤ) : ℤ) : F) ≠ 0 := by simpa [sub_eq_add_neg] using h4
  unfold entry
  rw [PF_inv t _ _ r s hr hs h1' h3', PF_inv t _ _ r s hr hs h2' h3',
    PF_inv t _ _ r s hr hs h1' h4', PF_inv t _ _ r s hr hs h2' h4']
  · simp only [Ef, Of]; push_cast; ring
  · intro h; push_cast; intro h'
    exact hd1 (by intro e; apply h; rw [e]) (by linear_combination -h')
  · intro _; push_cast; intro h'; exact hd2 (by linear_combination -h')
  · intro _; push_cast; intro h'; exact hd2 (by linear_combination h')
  · intro h; push_cast; intro h'
    exact hd1 (by intro e; apply h; rw [e]) (by linear_combination h')

lemma entry_const (c : ℕ → F) (a b r s : ℕ) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha : (a : F) ≠ 0)
    (hd1 : a ≠ b → (b : F) - a ≠ 0) (hd2 : (b : F) + a ≠ 0) :
    entry (fun _ k => c k) a r b s = if a = b ∧ r ≠ s then 2 * c 3 else 0 := by
  have I2 : Icc (1 : ℕ) 2 = {1, 2} := by decide
  have n1 : (-(a : ℤ)) ≠ b := by omega
  have n2 : (a : ℤ) ≠ -b := by omega
  by_cases hab : a = b
  · subst hab
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp [entry, PF, coef, Ring.inverse_eq_inv', I2, n1, n2] <;> field_simp <;> ring
  · have hd := hd1 hab
    have hab' : (a : ℤ) ≠ b := by exact_mod_cast hab
    have f1 : (a : F) - b = -((b : F) - a) := by ring
    have f2 : -(a : F) - b = -((b : F) + a) := by ring
    have f3 : (a : F) + b = (b : F) + a := by ring
    have f4 : -(b : F) - a = -((b : F) + a) := by ring
    have f5 : -(b : F) + a = -((b : F) - a) := by ring
    have f6 : -(a : F) + b = (b : F) - a := by ring
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp [entry, PF, coef, Ring.inverse_eq_inv', I2, n1, n2, hab, hab'] <;>
      simp only [f1, f2, f3, f4, f5, f6] <;>
      generalize (b : F) - a = X <;> generalize (b : F) + a = Y <;> ring


lemma sum_Ioc_inv (k N1 N2 : ℕ) (hle : N1 ≤ N2) (u : ℤ) (hu : 0 ≤ (N1 : ℤ) + u) :
    ∑ n ∈ Ioc N1 N2, ((n : F) + (u : F))⁻¹ ^ k
      = Hs k ((N2 : ℤ) + u).toNat - Hs k ((N1 : ℤ) + u).toNat := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, sum_Ioc_succ_top (by omega), ih (by omega)]
    have e : (((N1 + d + 1 : ℕ) : ℤ) + u).toNat = (((N1 + d : ℕ) : ℤ) + u).toNat + 1 := by omega
    have e2 : ((((((N1 + d : ℕ) : ℤ) + u).toNat + 1 : ℕ)) : F) = ((N1 + d + 1 : ℕ) : F) + u := by
      rw [Nat.cast_succ, ← Int.cast_natCast (R := F) (((N1 + d : ℕ) : ℤ) + u).toNat,
        Int.toNat_of_nonneg (by omega)]
      push_cast; ring
    rw [e, Hs_succ, Ring.inverse_eq_inv, e2]; ring

lemma node_sum (m h : ℕ) (hmh : m ≤ h) (u : ℤ) (hu1 : -(m : ℤ) ≤ u) (hu2 : u ≤ m) (k : ℕ) :
    sgn m h * ∑ n ∈ nodes m h, ((n : F) + (u : F))⁻¹ ^ k = Tf m (h : F) u k + Hs k h := by
  have hs := Hs_shift (R := F) k h u (by omega)
  simp only [Tf]
  unfold sgn nodes
  split_ifs with hc
  · rw [sum_Ioc_inv k (2 * m) h hc u (by push_cast; omega), hs]
    push_cast; ring
  · rw [sum_Ioc_inv k h (2 * m) (by omega) u (by omega), hs]
    push_cast; ring

lemma intCast_ne_zero_of (N : ℕ) (hF : ∀ n : ℕ, 0 < n → n ≤ N → (n : F) ≠ 0) (x : ℤ) (hx : x ≠ 0)
    (h1 : -(N : ℤ) ≤ x) (h2 : x ≤ N) : (x : F) ≠ 0 := by
  rcases le_or_gt 0 x with h | h
  · have := hF x.toNat (by omega) (by omega)
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg h] at this
  · have := hF (-x).toNat (by omega) (by omega)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg] at this
    exact fun h' => this (by rw [h', neg_zero])

lemma entry_Tf (m h : ℕ) (hmh : m ≤ h) (hF : ∀ n : ℕ, 0 < n → n ≤ h + 3 * m → (n : F) ≠ 0)
    (a b r s : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ m) (hb1 : 1 ≤ b) (hb : b ≤ m)
    (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2) :
    entry (Tf m (h : F)) a r b s = sgn m h * ∑ n ∈ nodes m h, Ef a r (n : F) * Of b s (n : F)
      - (if a = b ∧ r ≠ s then 2 * Hs 3 h else 0) := by
  have hZ := intCast_ne_zero_of (h + 3 * m) hF
  have hd1 : a ≠ b → (b : F) - a ≠ 0 := by
    intro hab; have := hZ ((b : ℤ) - a) (by omega) (by push_cast; omega) (by push_cast; omega)
    push_cast at this; exact this
  have hd2 : (b : F) + a ≠ 0 := by
    have := hZ ((b : ℤ) + a) (by omega) (by push_cast; omega) (by push_cast; omega)
    push_cast at this; exact this
  have ha0 : (a : F) ≠ 0 := hF a (by omega) (by omega)
  have hnode : ∀ n ∈ nodes m h, m < n ∧ n ≤ h + m := by
    intro n hn; unfold nodes at hn; split_ifs at hn <;> (rw [mem_Ioc] at hn; omega)
  have step1 : ∑ n ∈ nodes m h, Ef a r (n : F) * Of b s (n : F)
      = ∑ n ∈ nodes m h, entry (fun u k => ((n : F) + u)⁻¹ ^ k) a r b s := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := hnode n hn
    have g : ∀ v : ℤ, -(m : ℤ) ≤ v → v ≤ m → (n : F) + v ≠ 0 := by
      intro v hv1 hv2
      have := hZ ((n : ℤ) + v) (by omega) (by omega) (by push_cast; omega)
      push_cast at this; exact this
    apply EO_entry _ _ _ _ _ hr hs
    · simpa using g a (by omega) (by omega)
    · simpa [sub_eq_add_neg] using g (-(a : ℤ)) (by omega) (by omega)
    · simpa using g b (by omega) (by omega)
    · simpa [sub_eq_add_neg] using g (-(b : ℤ)) (by omega) (by omega)
    · exact hd1
    · exact hd2
  have step2 : sgn m h * ∑ n ∈ nodes m h, entry (fun u k => ((n : F) + u)⁻¹ ^ k) a r b s
      = entry (fun u k => Tf m (h : F) u k + Hs k h) a r b s := by
    rw [← entry_congr (fun u k => sgn m h * ∑ n ∈ nodes m h, ((n : F) + u)⁻¹ ^ k) _ a r b s
      (fun k => node_sum m h hmh (a : ℤ) (by omega) (by omega) k)
      (fun k => node_sum m h hmh (-(a : ℤ)) (by omega) (by omega) k)
      (fun k => node_sum m h hmh (b : ℤ) (by omega) (by omega) k)
      (fun k => node_sum m h hmh (-(b : ℤ)) (by omega) (by omega) k), entry_mul, entry_sum]
  rw [step1, step2]
  rw [entry_add, entry_const (fun k => Hs k h) a b r s hr hs ha1 hb1 ha0 hd1 hd2]
  ring

end Field

/-- The interval identity in a field, at the point `z = h`. -/
theorem K_eq_gram {F : Type*} [Field F] (m h : ℕ) (hmh : m ≤ h)
    (hF : ∀ n : ℕ, 0 < n → n ≤ h + 3 * m → (n : F) ≠ 0) :
    K m (h : F) = Gram m h - (2 * Hs 3 h : F) • Jm m := by
  ext i j
  simp only [K, Gram, Matrix.sub_apply, Matrix.smul_apply, Jm, smul_eq_mul]
  rw [entry_Tf m h hmh hF _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  have e : ((i.1 : ℕ) + 1 = (j.1 : ℕ) + 1 ∧ (i.2 : ℕ) + 1 ≠ (j.2 : ℕ) + 1) ↔
      (i.1 = j.1 ∧ i.2 ≠ j.2) := by
    simp [Fin.ext_iff]
  by_cases hc : i.1 = j.1 ∧ i.2 ≠ j.2
  · rw [if_pos (e.2 hc), if_pos hc]; ring
  · rw [if_neg (fun h' => hc (e.1 h')), if_neg hc]; ring


/-- The reflection `T_R(-1-z) = T_R(z)`, valid over every commutative ring. -/
theorem K_reflect {R : Type*} [CommRing R] (m : ℕ) (z : R) : K m (-1 - z) = K m z := by
  ext i j
  have h1 : Tf m (-1 - z) = fun u k => (-1) ^ (k + 1) * Ds z (-u) k - Hs k (2 * m + u).toNat := by
    funext u k; simp [Tf, Ds_reflect]
  have h2 : Tf m z = fun u k => Ds z u k - Hs k (2 * m + u).toNat := rfl
  simp only [K, h1, h2]
  rw [entry_sub, entry_sub, entry_reflect (fun u k => Ds z u k)]

/-- The interval identity modulo `p`, at the point `-1/6`, with `h = ⌊p/6⌋`. -/
theorem K_mod_p (m p : ℕ) [Fact p.Prime] (hpm : 6 * m + 1 < p) :
    K m (-(6 : ZMod p)⁻¹) = Gram m (p / 6) - (2 * Hs 3 (p / 6) : ZMod p) • Jm m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact i.1.elim0
  have hp := (Fact.out : p.Prime)
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hF' : ∀ n : ℕ, 0 < n → n < p → (n : ZMod p) ≠ 0 := by
    intro n hn1 hn2 hn
    rw [ZMod.natCast_eq_zero_iff] at hn
    have := Nat.le_of_dvd hn1 hn
    omega
  have hF : ∀ n : ℕ, 0 < n → n ≤ p / 6 + 3 * m → (n : ZMod p) ≠ 0 :=
    fun n hn1 hn2 => hF' n hn1 (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by exact_mod_cast hF' 6 (by omega) (by omega)
  have key := K_eq_gram (F := ZMod p) m (p / 6) (by omega) hF
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hmod with hr | hr
  · have hpe : p = 6 * (p / 6) + 1 := by omega
    have e : -(6 : ZMod p)⁻¹ = ((p / 6 : ℕ) : ZMod p) := by
      have h' : (6 : ZMod p) * ((p / 6 : ℕ) : ZMod p) + 1 = 0 := by
        have h0 : ((6 * (p / 6) + 1 : ℕ) : ZMod p) = 0 := by
          rw [← hpe]; exact ZMod.natCast_self p
        push_cast at h0; exact h0
      field_simp; linear_combination -h'
    rw [e, key]
  · have hpe : p = 6 * (p / 6) + 5 := by omega
    have e : -(6 : ZMod p)⁻¹ = -1 - ((p / 6 : ℕ) : ZMod p) := by
      have h' : (6 : ZMod p) * ((p / 6 : ℕ) : ZMod p) + 5 = 0 := by
        have h0 : ((6 * (p / 6) + 5 : ℕ) : ZMod p) = 0 := by
          rw [← hpe]; exact ZMod.natCast_self p
        push_cast at h0; exact h0
      field_simp; linear_combination h'
    rw [e, K_reflect, key]

end NonWolstenholme

end NWFile_Interval

section NWFile_Reduction
/-
Reduction modulo `p`: the subring `ℤ_(p)` of `p`-integral rationals, the residue map to `ZMod p`,
and the naturality of `K` under ring homomorphisms.
-/

open Finset

namespace NonWolstenholme

variable (p : ℕ) [hp : Fact p.Prime]

/-- The rationals whose denominator is prime to `p`. -/
def Zp : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb := fun h =>
    ((Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by simpa using hp.out.one_lt.ne'
  add_mem' {a b} ha hb := fun h =>
    ((Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by simpa using hp.out.one_lt.ne'
  neg_mem' {a} ha := by simpa using ha

theorem mem_Zp {q : ℚ} : q ∈ Zp p ↔ ¬ p ∣ q.den := Iff.rfl

theorem den_ne_zero_of_mem {q : ℚ} (h : q ∈ Zp p) : ((q.den : ℕ) : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- Reduction modulo `p`. -/
noncomputable def red : Zp p →+* ZMod p where
  toFun q := ((q : ℚ) : ZMod p)
  map_one' := by simp
  map_mul' a b := Rat.cast_mul_of_ne_zero (den_ne_zero_of_mem p a.2) (den_ne_zero_of_mem p b.2)
  map_zero' := by simp
  map_add' a b := Rat.cast_add_of_ne_zero (den_ne_zero_of_mem p a.2) (den_ne_zero_of_mem p b.2)

theorem padicNorm_den_pos (q : ℚ) : 0 < padicNorm p (q.den : ℚ) := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rcases (padicNorm.nonneg (p := p) (q.den : ℚ)).eq_or_lt with h | h
  · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h.symm) hden
  · exact h

theorem mem_Zp_iff_padicNorm {q : ℚ} : q ∈ Zp p ↔ padicNorm p q ≤ 1 := by
  rw [mem_Zp, ← Rat.num_div_den q, padicNorm.div, Rat.num_div_den q]
  constructor
  · intro h
    rw [(padicNorm.nat_eq_one_iff (p := p) q.den).2 h, div_one]
    exact padicNorm.of_int _
  · intro h hd
    have h1 : padicNorm p (q.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff q.den).2 hd
    have h2 : ¬ (p : ℤ) ∣ q.num := by
      intro hn
      have := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hd
      rw [q.reduced] at this
      exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
    have h3 := (padicNorm.int_eq_one_iff (p := p) q.num).2 h2
    rw [h3, div_le_one (padicNorm_den_pos p q)] at h
    linarith

/-- An element of `ℤ_(p)` reducing to zero has norm at most `1/p`. -/
theorem padicNorm_le_of_red_eq_zero {q : Zp p} (h : red p q = 0) :
    padicNorm p (q : ℚ) ≤ (p : ℚ)⁻¹ := by
  have hq : ((q : ℚ) : ZMod p) = 0 := h
  have hd := den_ne_zero_of_mem p q.2
  rw [Rat.cast_def, div_eq_zero_iff] at hq
  have hn : ((q : ℚ).num : ZMod p) = 0 := hq.resolve_right hd
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  have h1 : padicNorm p ((q : ℚ).num : ℚ) ≤ (p : ℚ) ^ (-(1 : ℕ) : ℤ) :=
    padicNorm.dvd_iff_norm_le.1 (by simpa using hn)
  have h2 : padicNorm p (((q : ℚ).den : ℕ) : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).2 (fun h' => hd (by rwa [ZMod.natCast_eq_zero_iff]))
  rw [← Rat.num_div_den (q : ℚ), padicNorm.div, h2, div_one]
  simpa using h1

variable {p}

section Nat
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_ringInverse {u : R} (hu : IsUnit u) : f (Ring.inverse u) = Ring.inverse (f u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit, show f v = ((Units.map f.toMonoidHom v : Sˣ) : S) from rfl,
    Ring.inverse_unit]
  rfl

theorem coef_map (r s k : ℕ) {d : ℤ} (hd : IsUnit (d : R)) :
    f (coef r s k d) = coef r s k d := by
  simp only [coef, map_mul, map_pow, map_neg, map_one, map_natCast,
    map_ringInverse f hd, map_intCast]

theorem PF_map (g : ℤ → ℕ → R) (g' : ℤ → ℕ → S) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ)
    (hd : x ≠ y → IsUnit (((y - x : ℤ)) : R))
    (hx : ∀ k, f (g x k) = g' x k) (hy : ∀ k, f (g y k) = g' y k) :
    f (PF g x r y s) = PF g' x r y s := by
  unfold PF
  split_ifs with h
  · exact hx _
  · have h1 := hd h
    have h2 : IsUnit (((x - y : ℤ)) : R) := by
      have : (((x - y : ℤ)) : R) = -(((y - x : ℤ)) : R) := by push_cast; ring
      rw [this]; exact h1.neg
    simp only [map_add, map_sum, map_mul, coef_map f _ _ _ h1, coef_map f _ _ _ h2, hx, hy]

theorem isUnit_intCast_of {m : ℕ} (hu : ∀ n : ℕ, 0 < n → n ≤ 3 * m → IsUnit (n : R)) {d : ℤ}
    (h0 : d ≠ 0) (h1 : d.natAbs ≤ 3 * m) : IsUnit (d : R) := by
  have hn := hu d.natAbs (by omega) h1
  rcases Int.natAbs_eq d with h | h
  · rw [h]; simpa using hn
  · rw [h]; simpa using hn.neg

theorem Tf_map (m : ℕ) (z : R) (hu : ∀ n : ℕ, 0 < n → n ≤ 3 * m → IsUnit (n : R))
    (hz : ∀ j : ℤ, -(m : ℤ) < j → j ≤ m → IsUnit (z + j)) (x : ℤ) (hx1 : -(m : ℤ) ≤ x)
    (hx2 : x ≤ m) (k : ℕ) : f (Tf m z x k) = Tf m (f z) x k := by
  have hH : f (Hs k (2 * m + x).toNat : R) = Hs k (2 * m + x).toNat := by
    unfold Hs
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    rw [map_pow, map_ringInverse f (hu n (by omega) (by omega)), map_natCast]
  unfold Tf
  rw [map_sub, hH]
  congr 1
  unfold Ds
  split_ifs with h
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hu' : IsUnit (z + (j : R)) := by
      simpa using hz (j : ℤ) (by omega) (by omega)
    rw [map_pow, map_ringInverse f hu', map_add, map_natCast]
  · rw [map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hu' : IsUnit (z - (j : R)) := by
      have := hz (-(j : ℤ)) (by omega) (by omega)
      simpa [sub_eq_add_neg] using this
    rw [map_pow, map_ringInverse f hu', map_sub, map_natCast]

end Nat

/-- Naturality of `K` under ring homomorphisms, provided the inverted elements are units. -/
theorem K_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (z : R)
    (hu : ∀ n : ℕ, 0 < n → n ≤ 3 * m → IsUnit (n : R))
    (hz : ∀ j : ℤ, -(m : ℤ) < j → j ≤ m → IsUnit (z + j)) :
    (K m z).map f = K m (f z) := by
  ext i j
  simp only [Matrix.map_apply, K]
  have ha := i.1.2
  have hb := j.1.2
  set a : ℕ := (i.1 : ℕ) + 1 with ha'
  set b : ℕ := (j.1 : ℕ) + 1 with hb'
  have hT : ∀ x : ℤ, -(m : ℤ) ≤ x → x ≤ m → ∀ k, f (Tf m z x k) = Tf m (f z) x k :=
    fun x h1 h2 k => Tf_map f m z hu hz x h1 h2 k
  have hD : ∀ x y : ℤ, x.natAbs ≤ m → y.natAbs ≤ m → x ≠ y → IsUnit (((y - x : ℤ)) : R) :=
    fun x y hx hy hxy => isUnit_intCast_of hu (by omega) (by omega)
  have hP : ∀ x y : ℤ, x.natAbs ≤ m → y.natAbs ≤ m → ∀ r s : ℕ,
      f (PF (Tf m z) x r y s) = PF (Tf m (f z)) x r y s := fun x y hx hy r s =>
    PF_map f _ _ x r y s (hD x y hx hy) (hT x (by omega) (by omega))
      (hT y (by omega) (by omega))
  unfold entry
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one]
  rw [hP _ _ (by omega) (by omega), hP _ _ (by omega) (by omega), hP _ _ (by omega) (by omega),
    hP _ _ (by omega) (by omega)]

/-- The point `-1/6` in `ℤ_(p)`. -/
noncomputable def z6 : Zp p := -Ring.inverse 6

/-- The matrix `K_m` over `ℤ_(p)`. -/
noncomputable def Kz (m : ℕ) : Matrix (Idx m) (Idx m) (Zp p) := K m (z6 (p := p))

theorem coe_zp_natCast (n : ℕ) : ((n : Zp p) : ℚ) = n := by simp

theorem isUnit_of_padicNorm_eq_one (q : Zp p) (h : padicNorm p (q : ℚ) = 1) : IsUnit q := by
  have hq : (q : ℚ) ≠ 0 := by
    intro h0
    rw [h0, padicNorm.zero] at h
    exact zero_ne_one h
  have hinv : (q : ℚ)⁻¹ ∈ Zp p := (mem_Zp_iff_padicNorm p).2 (by
    rw [inv_eq_one_div, padicNorm.div, padicNorm.one, h]; norm_num)
  exact ⟨⟨q, ⟨_, hinv⟩, Subtype.ext (by simp [hq]), Subtype.ext (by simp [hq])⟩, rfl⟩

theorem isUnit_natCast_zp (n : ℕ) (h0 : 0 < n) (hn : n < p) : IsUnit (n : Zp p) := by
  apply isUnit_of_padicNorm_eq_one
  rw [coe_zp_natCast, padicNorm.nat_eq_one_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

theorem coe_z6 (h6 : 6 < p) : ((z6 (p := p) : Zp p) : ℚ) = -(6 : ℚ)⁻¹ := by
  have hu : IsUnit (6 : Zp p) := by
    simpa using isUnit_natCast_zp (p := p) 6 (by norm_num) h6
  have := map_ringInverse (Zp p).subtype hu
  simp only [Subring.coe_subtype] at this
  have h6' : ((6 : Zp p) : ℚ) = 6 := by simpa using coe_zp_natCast (p := p) 6
  rw [z6, Subring.coe_neg, this, h6', Ring.inverse_eq_inv']

theorem isUnit_z6_add (m : ℕ) (hpm : 6 * m + 1 < p) (hm : 0 < m) (j : ℤ) (h1 : -(m : ℤ) < j)
    (h2 : j ≤ m) : IsUnit (z6 (p := p) + (j : Zp p)) := by
  apply isUnit_of_padicNorm_eq_one
  have hv : ((z6 (p := p) + (j : Zp p) : Zp p) : ℚ) = ((6 * j - 1 : ℤ) : ℚ) / ((6 : ℕ) : ℚ) := by
    rw [Subring.coe_add, coe_z6 (by omega)]
    push_cast
    field_simp
    ring
  rw [hv, padicNorm.div, (padicNorm.nat_eq_one_iff _).2, (padicNorm.int_eq_one_iff _).2, div_one]
  · intro hd
    have hd' := Int.natCast_dvd.1 hd
    exact absurd (Nat.le_of_dvd (by omega) hd') (by omega)
  · intro hd
    exact absurd (Nat.le_of_dvd (by norm_num) hd) (by omega)

/-- For `p > 6m+1` the rational matrix has `p`-integral entries: it is the image of `Kz`. -/
theorem Kz_map_subtype (m : ℕ) (hpm : 6 * m + 1 < p) : (Kz (p := p) m).map (Zp p).subtype = Kq m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i
    exact i.1.elim0
  · unfold Kz
    rw [K_map _ m _ (fun n h0 hn => isUnit_natCast_zp n h0 (by omega))
      (isUnit_z6_add m hpm hm)]
    simp only [Subring.coe_subtype, Kq]
    rw [coe_z6 (by omega)]

/-- For `p > 6m+1` the reduction of `Kz` is the same construction over `ZMod p`. -/
theorem Kz_map_red (m : ℕ) (hpm : 6 * m + 1 < p) :
    (Kz (p := p) m).map (red p) = K m (-(6 : ZMod p)⁻¹) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i
    exact i.1.elim0
  · unfold Kz
    rw [K_map _ m _ (fun n h0 hn => isUnit_natCast_zp n h0 (by omega))
      (isUnit_z6_add m hpm hm)]
    have hu : IsUnit (6 : Zp p) := by
      simpa using isUnit_natCast_zp (p := p) 6 (by norm_num) (by omega)
    rw [z6, map_neg, map_ringInverse _ hu, map_ofNat, Ring.inverse_eq_inv']

theorem det_Kq_eq (m : ℕ) (hpm : 6 * m + 1 < p) : (Kq m).det = ((Kz (p := p) m).det : ℚ) := by
  rw [← Kz_map_subtype m hpm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

theorem red_det_Kz (m : ℕ) (hpm : 6 * m + 1 < p) :
    red p (Kz (p := p) m).det = (K m (-(6 : ZMod p)⁻¹)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Kz_map_red m hpm]

end NonWolstenholme

end NWFile_Reduction

section NWFile_RankVal
/-
If the reduction of a matrix over `ℤ_(p)` factors through `L` dimensions, its determinant is
divisible by `p^{n-L}`.
-/

open Finset

namespace NonWolstenholme

section Aux
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicNorm_coe_le_one (q : Zp p) : padicNorm p (q : ℚ) ≤ 1 :=
  (mem_Zp_iff_padicNorm p).1 q.2

theorem padicNorm_eq_one_of_red_ne_zero {q : Zp p} (h : red p q ≠ 0) :
    padicNorm p (q : ℚ) = 1 := by
  have hq : ((q : ℚ) : ZMod p) ≠ 0 := h
  have hd := den_ne_zero_of_mem p q.2
  rw [Rat.cast_def] at hq
  have hn : ((q : ℚ).num : ZMod p) ≠ 0 := fun h0 => hq (by rw [h0, zero_div])
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  have h1 : padicNorm p ((q : ℚ).num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hn
  have h2 : padicNorm p (((q : ℚ).den : ℕ) : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).2 (fun h' => hd (by rwa [ZMod.natCast_eq_zero_iff]))
  rw [← Rat.num_div_den (q : ℚ), padicNorm.div, h1, h2, div_one]

theorem padicNorm_prod {α : Type*} (s : Finset α) (F : α → ℚ) :
    padicNorm p (∏ i ∈ s, F i) = ∏ i ∈ s, padicNorm p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, padicNorm.mul, ih]

theorem padicNorm_det_le_of_rows {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (Zp p))
    (Z : Finset n) (hZ : ∀ i ∈ Z, ∀ j, padicNorm p (M i j : ℚ) ≤ (p : ℚ)⁻¹) :
    padicNorm p (M.det : ℚ) ≤ (p : ℚ)⁻¹ ^ Z.card := by
  have hdet : ((M.det : Zp p) : ℚ) = (M.map (Zp p).subtype).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hp0 : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
  rw [hdet, Matrix.det_apply']
  refine padicNorm.sum_le' (fun σ _ => ?_) (pow_nonneg hp0 _)
  rw [padicNorm.mul]
  have hs : padicNorm p (((Equiv.Perm.sign σ : ℤ) : ℚ)) ≤ 1 := padicNorm.of_int _
  have hprod : padicNorm p (∏ i, (M.map (Zp p).subtype) (σ i) i) ≤ (p : ℚ)⁻¹ ^ Z.card := by
    rw [padicNorm_prod]
    calc ∏ i, padicNorm p ((M.map (Zp p).subtype) (σ i) i)
        ≤ ∏ i, (fun k => if k ∈ Z then (p : ℚ)⁻¹ else 1) (σ i) := by
          apply Finset.prod_le_prod (fun i _ => padicNorm.nonneg _)
          intro i _
          simp only [Matrix.map_apply, Subring.coe_subtype]
          split_ifs with h
          · exact hZ _ h _
          · exact padicNorm_coe_le_one _
      _ = ∏ k, (if k ∈ Z then (p : ℚ)⁻¹ else 1) :=
          Equiv.prod_comp σ (fun k => if k ∈ Z then (p : ℚ)⁻¹ else 1)
      _ = (p : ℚ)⁻¹ ^ Z.card := by rw [Finset.prod_ite_mem]; simp
  calc _ ≤ 1 * ((p : ℚ)⁻¹ ^ Z.card) := mul_le_mul hs hprod (padicNorm.nonneg _) zero_le_one
    _ = _ := one_mul _

end Aux

theorem padicNorm_det_le_of_red (p : ℕ) [Fact p.Prime] {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] (A : Matrix n n (Zp p)) (U : Matrix n ι (ZMod p)) (V : Matrix ι n (ZMod p))
    (h : A.map (red p) = U * V) :
    padicNorm p (A.det : ℚ) ≤ (p : ℚ) ^ ((Fintype.card ι : ℤ) - Fintype.card n) := by
  classical
  let L : ZMod p → Zp p := fun x => ((x.val : ℕ) : Zp p)
  have hL : ∀ x, red p (L x) = x := fun x => by simp [L]
  obtain ⟨l, l', D, hD⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal (A.map (red p))
  set Pb := (l.map Matrix.TransvectionStruct.toMatrix).prod with hPb
  set Qb := (l'.map Matrix.TransvectionStruct.toMatrix).prod with hQb
  let P : Matrix n n (Zp p) := Pb.map L
  let Q : Matrix n n (Zp p) := Qb.map L
  have hPr : P.map (red p) = Pb := by ext i j; simp [P, hL]
  have hQr : Q.map (red p) = Qb := by ext i j; simp [Q, hL]
  have hdPb : Pb.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod l
  have hdQb : Qb.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod l'
  have hdetP : padicNorm p (P.det : ℚ) = 1 := by
    apply padicNorm_eq_one_of_red_ne_zero
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hPr, hdPb]
    exact one_ne_zero
  have hdetQ : padicNorm p (Q.det : ℚ) = 1 := by
    apply padicNorm_eq_one_of_red_ne_zero
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hQr, hdQb]
    exact one_ne_zero
  let M := P * A * Q
  have hMr : M.map (red p) = Matrix.diagonal D := by
    simp only [M, Matrix.map_mul, hPr, hQr, hD]
  have hrank : (Finset.univ.filter (fun i => D i ≠ 0)).card ≤ Fintype.card ι := by
    have h1 : (Matrix.diagonal D).rank = Fintype.card {i // D i ≠ 0} := Matrix.rank_diagonal D
    have h2 : (Matrix.diagonal D).rank = (A.map (red p)).rank := by
      rw [← hD, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rw [hdQb]; exact isUnit_one),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [hdPb]; exact isUnit_one)]
    have h3 : (A.map (red p)).rank ≤ Fintype.card ι := by
      rw [h]; exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
    rw [Fintype.card_subtype] at h1
    omega
  set Z := Finset.univ.filter (fun i => D i = 0) with hZdef
  have hZc : Fintype.card n ≤ Z.card + Fintype.card ι := by
    have e : Finset.univ.filter (fun i => D i ≠ 0) = Zᶜ := by
      ext i; simp [hZdef]
    rw [e, Finset.card_compl] at hrank
    have := Finset.card_le_univ Z
    omega
  have hZ : ∀ i ∈ Z, ∀ j, padicNorm p (M i j : ℚ) ≤ (p : ℚ)⁻¹ := by
    intro i hi j
    apply padicNorm_le_of_red_eq_zero
    have := congrFun (congrFun hMr i) j
    simp only [Matrix.map_apply] at this
    rw [this, Matrix.diagonal_apply]
    rw [hZdef, Finset.mem_filter] at hi
    split_ifs with hij
    · subst hij; exact hi.2
    · rfl
  have hMdet := padicNorm_det_le_of_rows M Z hZ
  have hdetM : ((M.det : Zp p) : ℚ) = (P.det : ℚ) * A.det * Q.det := by
    simp only [M, Matrix.det_mul, Subring.coe_mul]
  rw [hdetM, padicNorm.mul, padicNorm.mul, hdetP, hdetQ, one_mul, mul_one] at hMdet
  refine hMdet.trans ?_
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  apply zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  omega

end NonWolstenholme

end NWFile_RankVal

section NWFile_Interp
/-
At a prime `q = 24m+1` the matrix `Gram m (4m)` is invertible: the even functions `E_{a,r}`
and the odd functions `O_{a,r}` are independent on the `2m` integers `2m < n ≤ 4m`.
-/

open Finset

namespace NonWolstenholme

section Helpers

lemma natCast_ne_zero_of_lt {q : ℕ} {x : ℕ} (h0 : 0 < x) (h : x < q) : (x : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

lemma eq_of_sq_eq {q : ℕ} [Fact q.Prime] {x y : ℕ} (hx : x < q) (hy : y < q) (h0 : 0 < x + y)
    (hxy : x + y < q) (h : (x : ZMod q) ^ 2 = (y : ZMod q) ^ 2) : x = y := by
  have : ((x : ZMod q) - y) * ((x + y : ℕ) : ZMod q) = 0 := by
    push_cast; linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
    exact h1
  · exact absurd h1 (natCast_ne_zero_of_lt h0 hxy)

variable {F : Type*} [Field F]

lemma Ef_one (a : ℕ) (t : F) (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) :
    Ef a 1 t * (t ^ 2 - (a : F) ^ 2) ^ 2 = -2 * a * (t ^ 2 - (a : F) ^ 2) := by
  have : t ^ 2 - (a : F) ^ 2 = (t + a) * (t - a) := by ring
  rw [this]; unfold Ef; field_simp; ring

lemma Ef_two (a : ℕ) (t : F) (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) :
    Ef a 2 t * (t ^ 2 - (a : F) ^ 2) ^ 2 = 2 * (t ^ 2 + (a : F) ^ 2) := by
  have : t ^ 2 - (a : F) ^ 2 = (t + a) * (t - a) := by ring
  rw [this]; unfold Ef; field_simp; ring

lemma Of_one (a : ℕ) (t : F) (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) :
    Of a 1 t * (t ^ 2 - (a : F) ^ 2) ^ 2 = t * (2 * (t ^ 2 - (a : F) ^ 2)) := by
  have : t ^ 2 - (a : F) ^ 2 = (t + a) * (t - a) := by ring
  rw [this]; unfold Of; field_simp; ring

lemma Of_two (a : ℕ) (t : F) (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) :
    Of a 2 t * (t ^ 2 - (a : F) ^ 2) ^ 2 = t * (-4 * a) := by
  have : t ^ 2 - (a : F) ^ 2 = (t + a) * (t - a) := by ring
  rw [this]; unfold Of; field_simp; ring

open Polynomial in
lemma key_indep {m : ℕ} (β : Fin m → F) (hβ : Function.Injective β)
    (u : Fin m → F) (hu : ∀ a, u a ≠ 0) (L : Fin m → F[X]) (hLdeg : ∀ a, (L a).natDegree ≤ 1)
    (hL : ∀ a, (L a).eval (β a) ≠ 0) (c : Idx m → F) (Y : Finset F) (hY : 2 * m ≤ Y.card)
    (hz : ∀ y ∈ Y, ∑ a, (c (a, 0) * u a * (y - β a) + c (a, 1) * (L a).eval y) *
        ∏ b ∈ univ.erase a, (y - β b) ^ 2 = 0) : c = 0 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · funext i; exact i.1.elim0
  let D : Fin m → F[X] := fun a => ∏ b ∈ univ.erase a, (X - C (β b)) ^ 2
  let T : Fin m → F[X] := fun a => C (c (a, 0) * u a) * (X - C (β a)) + C (c (a, 1)) * L a
  let S : F[X] := ∑ a, T a * D a
  have hev : ∀ y, S.eval y = ∑ a, (c (a, 0) * u a * (y - β a) + c (a, 1) * (L a).eval y) *
        ∏ b ∈ univ.erase a, (y - β b) ^ 2 := by
    intro y; simp [S, T, D, eval_finsetSum, eval_prod]
  have hDdeg : ∀ a, (D a).natDegree ≤ 2 * (m - 1) := by
    intro a
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ b ∈ univ.erase a, ((X - C (β b)) ^ 2).natDegree ≤ ∑ b ∈ univ.erase a, 2 := by
          apply sum_le_sum; intro b _; compute_degree
      _ = 2 * (m - 1) := by simp [card_erase_of_mem, mul_comm]
  have hTdeg : ∀ a, (T a).natDegree ≤ 1 := by
    intro a
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · compute_degree
    · exact (natDegree_C_mul_le _ _).trans (hLdeg a)
  have hSdeg : S.natDegree < 2 * m := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 1 + 2 * (m - 1)) ?_) (by omega)
    intro a _
    exact (natDegree_mul_le).trans (add_le_add (hTdeg a) (hDdeg a))
  have hS0 : S = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' S Y
    (fun y hy => by rw [hev]; exact hz y hy) (by omega)
  have hDa : ∀ a, (D a).eval (β a) ≠ 0 := by
    intro a
    simp only [D, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [prod_ne_zero_iff]
    intro b hb
    exact pow_ne_zero _ (sub_ne_zero.2 (fun h => (mem_erase.1 hb).1 (hβ h).symm))
  have hdvd : ∀ a, (X - C (β a)) ^ 2 ∣ ∑ b ∈ univ.erase a, T b * D b := by
    intro a
    apply dvd_sum
    intro b hb
    apply dvd_mul_of_dvd_right
    exact dvd_prod_of_mem _ (mem_erase.2 ⟨fun h => (mem_erase.1 hb).1 h.symm, mem_univ a⟩)
  have hc : ∀ a, c (a, 0) = 0 ∧ c (a, 1) = 0 := by
    intro a
    obtain ⟨R, hR⟩ := hdvd a
    have hsplit : (0 : F[X]) = T a * D a + (X - C (β a)) ^ 2 * R := by
      rw [← hR, ← hS0]
      exact (add_sum_erase _ _ (mem_univ a)).symm
    have h1 : c (a, 1) = 0 := by
      have := congrArg (eval (β a)) hsplit
      simp only [T, eval_zero, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero,
        zero_add, eval_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        add_zero] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact (mul_eq_zero.1 h).resolve_right (hL a)
      · exact absurd h (hDa a)
    have h0 : c (a, 0) = 0 := by
      have hfac : (X - C (β a)) * (C (c (a, 0) * u a) * D a + (X - C (β a)) * R) = 0 := by
        rw [hsplit]; simp only [T, h1, map_zero, zero_mul, add_zero]; ring
      have := (mul_eq_zero.1 hfac).resolve_left (X_sub_C_ne_zero _)
      have := congrArg (eval (β a)) this
      simp only [eval_zero, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul,
        add_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact (mul_eq_zero.1 h).resolve_right (hu a)
      · exact absurd h (hDa a)
    exact ⟨h0, h1⟩
  funext ⟨a, r⟩
  fin_cases r
  · exact (hc a).1
  · exact (hc a).2

end Helpers

theorem E_indep (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (c : Idx m → ZMod q)
    (h : ∀ n ∈ Ioc (2 * m) (4 * m), ∑ i, c i * Ef (i.1 + 1) (i.2 + 1) (n : ZMod q) = 0) :
    c = 0 := by
  classical
  -- the squares of the nodes are distinct
  have hcard : 2 * m ≤ ((Ioc (2 * m) (4 * m)).image (fun n : ℕ => (n : ZMod q) ^ 2)).card := by
    rw [card_image_of_injOn, Nat.card_Ioc]
    · omega
    intro n1 hn1 n2 hn2 h12
    simp only [coe_Ioc, Set.mem_Ioc] at hn1 hn2
    exact eq_of_sq_eq (by omega) (by omega) (by omega) (by omega) h12
  have hinj : Function.Injective (fun a : Fin m => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2) := by
    intro a b hab
    have := eq_of_sq_eq (q := q) (by omega) (by omega) (by omega) (by omega) hab
    exact Fin.ext (by omega)
  have hpos : ∀ n ∈ Ioc (2 * m) (4 * m), ∀ a : Fin m,
      (n : ZMod q) + (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 ∧
      (n : ZMod q) - (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 := by
    intro n hn a
    rw [mem_Ioc] at hn
    have := a.isLt
    refine ⟨?_, ?_⟩
    · rw [← Nat.cast_add]; exact natCast_ne_zero_of_lt (by omega) (by omega)
    · rw [← Nat.cast_sub (by omega)]; exact natCast_ne_zero_of_lt (by omega) (by omega)
  have hα : ∀ a : Fin m, (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 := fun a =>
    natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
  refine key_indep (fun a : Fin m => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2) hinj
    (fun a => -2 * (((a : ℕ) + 1 : ℕ) : ZMod q)) ?_
    (fun a => Polynomial.C 2 * (Polynomial.X + Polynomial.C ((((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2)))
    (fun a => by compute_degree) ?_ c _ hcard ?_
  · intro a
    have h2 : ((2 * ((a : ℕ) + 1) : ℕ) : ZMod q) ≠ 0 :=
      natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
    intro h0; apply h2; push_cast at h0 ⊢; linear_combination -h0
  · intro a
    have h4 : ((4 : ℕ) : ZMod q) ≠ 0 :=
      natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
    intro h0
    have : ((4 : ℕ) : ZMod q) * (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2 = 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X] at h0
      push_cast at h0 ⊢; linear_combination h0
    rcases mul_eq_zero.1 this with h' | h'
    · exact h4 h'
    · exact hα a (pow_eq_zero_iff (by norm_num) |>.1 h')
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
    have hn0 := congrArg (· * ∏ b : Fin m, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2)
      (h n hn)
    simp only [zero_mul, sum_mul, Fintype.sum_prod_type, Fin.sum_univ_two] at hn0
    rw [← hn0]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← mul_prod_erase univ _ (mem_univ a)]
    obtain ⟨h1, h2⟩ := hpos n hn a
    have e1 := Ef_one _ _ h1 h2
    have e2 := Ef_two _ _ h1 h2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    linear_combination
      (-(c (a, 0)) * ∏ b ∈ univ.erase a, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) * e1
      - (c (a, 1) * ∏ b ∈ univ.erase a, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) * e2

theorem O_indep (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (c : Idx m → ZMod q)
    (h : ∀ n ∈ Ioc (2 * m) (4 * m), ∑ i, c i * Of (i.1 + 1) (i.2 + 1) (n : ZMod q) = 0) :
    c = 0 := by
  classical
  -- the squares of the nodes are distinct
  have hcard : 2 * m ≤ ((Ioc (2 * m) (4 * m)).image (fun n : ℕ => (n : ZMod q) ^ 2)).card := by
    rw [card_image_of_injOn, Nat.card_Ioc]
    · omega
    intro n1 hn1 n2 hn2 h12
    simp only [coe_Ioc, Set.mem_Ioc] at hn1 hn2
    exact eq_of_sq_eq (by omega) (by omega) (by omega) (by omega) h12
  have hinj : Function.Injective (fun a : Fin m => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2) := by
    intro a b hab
    have := eq_of_sq_eq (q := q) (by omega) (by omega) (by omega) (by omega) hab
    exact Fin.ext (by omega)
  have hpos : ∀ n ∈ Ioc (2 * m) (4 * m), ∀ a : Fin m,
      (n : ZMod q) + (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 ∧
      (n : ZMod q) - (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 := by
    intro n hn a
    rw [mem_Ioc] at hn
    have := a.isLt
    refine ⟨?_, ?_⟩
    · rw [← Nat.cast_add]; exact natCast_ne_zero_of_lt (by omega) (by omega)
    · rw [← Nat.cast_sub (by omega)]; exact natCast_ne_zero_of_lt (by omega) (by omega)
  have hα : ∀ a : Fin m, (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 := fun a =>
    natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
  refine key_indep (fun a : Fin m => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2) hinj
    (fun _ => 2) ?_
    (fun a => Polynomial.C (-4 * (((a : ℕ) + 1 : ℕ) : ZMod q)))
    (fun a => (Polynomial.natDegree_C _).le.trans zero_le_one) ?_ c _ hcard ?_
  · intro a
    have h2 : ((2 : ℕ) : ZMod q) ≠ 0 :=
      natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
    exact_mod_cast h2
  · intro a
    have h4 : ((4 * ((a : ℕ) + 1) : ℕ) : ZMod q) ≠ 0 :=
      natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
    intro h0; apply h4
    simp only [Polynomial.eval_C] at h0
    push_cast at h0 ⊢; linear_combination -h0
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
    have hn0 := congrArg (· * ∏ b : Fin m, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2)
      (h n hn)
    simp only [zero_mul, sum_mul, Fintype.sum_prod_type, Fin.sum_univ_two] at hn0
    have hnz : (n : ZMod q) ≠ 0 :=
      natCast_ne_zero_of_lt (by rw [mem_Ioc] at hn; omega) (by rw [mem_Ioc] at hn; omega)
    refine (mul_eq_zero.1 ?_).resolve_left hnz
    rw [← hn0, mul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← mul_prod_erase univ _ (mem_univ a)]
    obtain ⟨h1, h2⟩ := hpos n hn a
    have e1 := Of_one _ _ h1 h2
    have e2 := Of_two _ _ h1 h2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, Polynomial.eval_C]
    linear_combination
      (-(c (a, 0)) * ∏ b ∈ univ.erase a, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) * e1
      - (c (a, 1) * ∏ b ∈ univ.erase a, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) * e2

theorem det_gram_ne_zero (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) :
    (Gram m (4 * m) : Matrix (Idx m) (Idx m) (ZMod q)).det ≠ 0 := by
  classical
  have hcard : Fintype.card (Idx m) = Fintype.card (Ioc (2 * m) (4 * m)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.card_Ioc]
    omega
  let e : Idx m ≃ Ioc (2 * m) (4 * m) := Fintype.equivOfCardEq hcard
  let A : Matrix (Idx m) (Idx m) (ZMod q) := fun i k =>
    Ef (i.1 + 1) (i.2 + 1) (((e k : ℕ)) : ZMod q)
  let B : Matrix (Idx m) (Idx m) (ZMod q) := fun k j =>
    Of (j.1 + 1) (j.2 + 1) (((e k : ℕ)) : ZMod q)
  have hG : (Gram m (4 * m) : Matrix (Idx m) (Idx m) (ZMod q)) = A * B := by
    ext i j
    have h24 : 2 * m ≤ 4 * m := by omega
    simp only [Gram, nodes, sgn, h24, ↓reduceIte, one_mul, A, B]
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e (fun n : Ioc (2 * m) (4 * m) =>
      Ef (i.1 + 1) (i.2 + 1) ((n : ℕ) : ZMod q) * Of (j.1 + 1) (j.2 + 1) ((n : ℕ) : ZMod q))).symm
  have hA : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv
    apply E_indep m q hq v
    intro n hn
    have := congrFun hv0 (e.symm ⟨n, hn⟩)
    simpa [Matrix.vecMul, dotProduct, A] using this
  have hB : B.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv
    apply O_indep m q hq v
    intro n hn
    have := congrFun hv0 (e.symm ⟨n, hn⟩)
    simp only [Matrix.mulVec, dotProduct, B, Equiv.apply_symm_apply, Pi.zero_apply] at this
    rw [← this]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hG, Matrix.det_mul]
  exact mul_ne_zero hA hB

end NonWolstenholme

end NWFile_Interp

section NWFile_Bounds
/-
The denominator of `det K_m` and its ordinary absolute value.
-/

open Finset

namespace NonWolstenholme

/-- The `p`-adic cost of the denominator: `6m ⌊log_p(6m+1)⌋` for `p ≤ 2m`, six times the number
of `1 ≤ a ≤ m` with `p ≤ 2m + a` or `p ≤ 6a + 1` for `2m < p`. -/
def denBound (m p : ℕ) : ℕ :=
  if p ≤ 2 * m then 6 * m * Nat.log p (6 * m + 1)
  else 6 * ((Icc 1 m).filter (fun a => p ≤ 2 * m + a ∨ p ≤ 6 * a + 1)).card

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

lemma pn_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    padicNorm p (∏ i ∈ s, f i) = ∏ i ∈ s, padicNorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, padicNorm.mul, ih]

lemma pn_pow (q : ℚ) (n : ℕ) : padicNorm p (q ^ n) = padicNorm p q ^ n := by
  simpa using pn_prod (p := p) (range n) (fun _ => q)

omit hp in
lemma pn_neg_one_pow (n : ℕ) : padicNorm p ((-1 : ℚ) ^ n) = 1 := by
  rcases neg_one_pow_eq_or ℚ n with h | h <;> simp [h]

lemma pn_det_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ) (u : n → ℕ)
    (h : ∀ i j, padicNorm p (A i j) ≤ (p : ℚ) ^ (u i + u j)) :
    padicNorm p A.det ≤ (p : ℚ) ^ (2 * ∑ i, u i) := by
  rw [Matrix.det_apply]
  refine padicNorm.sum_le' (fun σ _ => ?_) (by positivity)
  have hs : padicNorm p ((Equiv.Perm.sign σ) • ∏ i, A (σ i) i) = padicNorm p (∏ i, A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1, padicNorm.neg]
  rw [hs, pn_prod]
  calc ∏ i, padicNorm p (A (σ i) i) ≤ ∏ i, (p : ℚ) ^ (u (σ i) + u i) :=
        Finset.prod_le_prod (fun i _ => padicNorm.nonneg _) (fun i _ => h _ _)
    _ = (p : ℚ) ^ (2 * ∑ i, u i) := by
        rw [prod_pow_eq_pow_sum, sum_add_distrib, Equiv.sum_comp σ u, two_mul]

lemma pn_inv_int_le (d : ℤ) (c : ℕ) (hd : d ≠ 0) (hlt : d.natAbs < p ^ (c + 1)) :
    padicNorm p ((d : ℚ)⁻¹) ≤ (p : ℚ) ^ c := by
  have hp1 : 1 < p := hp.out.one_lt
  have key : ∀ n : ℕ, 0 < n → n < p ^ (c + 1) → padicNorm p ((n : ℚ)⁻¹) ≤ (p : ℚ) ^ c := by
    intro n hn hnl
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [padicNorm.eq_zpow_of_nonzero (inv_ne_zero hn0), padicValRat.inv, neg_neg,
      padicValRat.of_nat]
    have hv : multiplicity p n ≤ c := by
      have h1 : p ^ multiplicity p n ≤ n := Nat.le_of_dvd hn (pow_multiplicity_dvd p n)
      have h2 : p ^ multiplicity p n < p ^ (c + 1) := lt_of_le_of_lt h1 hnl
      have := (Nat.pow_lt_pow_iff_right (by omega)).1 h2
      omega
    rw [zpow_natCast, padicValNat_def hn.ne']
    exact pow_le_pow_right₀ (by exact_mod_cast hp1.le) hv
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · simp only [Int.natAbs_natCast] at hlt
    have hn : 0 < n := by omega
    simpa only [Int.cast_natCast] using key n hn hlt
  · simp only [Int.natAbs_neg, Int.natAbs_natCast] at hlt
    have hn : 0 < n := by omega
    simpa only [Int.cast_neg, Int.cast_natCast, inv_neg, padicNorm.neg] using key n hn hlt

end Padic

lemma inv_pos_shift (j : ℕ) :
    Ring.inverse (-(6 : ℚ)⁻¹ + (j : ℚ)) = 6 * (((6 * (j : ℤ) - 1 : ℤ)) : ℚ)⁻¹ := by
  rw [Ring.inverse_eq_inv, show (-(6 : ℚ)⁻¹ + j) = (6 * j - 1) / 6 by ring, inv_div]
  push_cast
  rw [div_eq_mul_inv]

lemma inv_neg_shift (j : ℕ) :
    Ring.inverse (-(6 : ℚ)⁻¹ - (j : ℚ)) = 6 * (((-(6 * (j : ℤ) + 1) : ℤ)) : ℚ)⁻¹ := by
  rw [Ring.inverse_eq_inv, show (-(6 : ℚ)⁻¹ - j) = (-(6 * j + 1)) / 6 by ring, inv_div]
  push_cast
  rw [div_eq_mul_inv]

section Padic2
variable {p : ℕ} [hp : Fact p.Prime]

lemma pn_six_mul_inv_le (d : ℤ) (c : ℕ) (hd : d ≠ 0) (hlt : d.natAbs < p ^ (c + 1)) :
    padicNorm p (6 * (d : ℚ)⁻¹) ≤ (p : ℚ) ^ c := by
  rw [padicNorm.mul]
  have h6 : padicNorm p (6 : ℚ) ≤ 1 := by simpa using padicNorm.of_nat (p := p) 6
  have h := pn_inv_int_le d c hd hlt
  calc padicNorm p 6 * padicNorm p ((d : ℚ)⁻¹) ≤ 1 * (p : ℚ) ^ c :=
        mul_le_mul h6 h (padicNorm.nonneg _) zero_le_one
    _ = _ := one_mul _

lemma pn_pow_le (q : ℚ) (k c : ℕ) (h : padicNorm p q ≤ (p : ℚ) ^ c) :
    padicNorm p (q ^ k) ≤ (p : ℚ) ^ (k * c) := by
  rw [pn_pow, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (padicNorm.nonneg _) h _

lemma pn_Ds_le (x : ℤ) (k a c : ℕ) (hx : x.natAbs ≤ a) (h1 : 6 * a + 1 < p ^ (c + 1)) :
    padicNorm p (Ds (-(6 : ℚ)⁻¹) x k) ≤ (p : ℚ) ^ (k * c) := by
  unfold Ds
  split_ifs with h0
  · refine padicNorm.sum_le' (fun j hj => ?_) (by positivity)
    rw [mem_Icc] at hj
    apply pn_pow_le
    rw [inv_pos_shift]
    exact pn_six_mul_inv_le _ c (by omega) (by omega)
  · rw [padicNorm.neg]
    refine padicNorm.sum_le' (fun j hj => ?_) (by positivity)
    rw [mem_range] at hj
    apply pn_pow_le
    rw [inv_neg_shift]
    exact pn_six_mul_inv_le _ c (by omega) (by omega)

lemma pn_Hs_le (k N c : ℕ) (hN : N < p ^ (c + 1)) :
    padicNorm p (Hs k N : ℚ) ≤ (p : ℚ) ^ (k * c) := by
  unfold Hs
  refine padicNorm.sum_le' (fun n hn => ?_) (by positivity)
  rw [mem_Icc] at hn
  apply pn_pow_le
  rw [Ring.inverse_eq_inv]
  have := pn_inv_int_le (p := p) (n : ℤ) c (by omega) (by omega)
  simpa using this

lemma pn_Tf_le (m a c k : ℕ) (x : ℤ) (hx : x.natAbs ≤ a) (h1 : 6 * a + 1 < p ^ (c + 1))
    (h2 : 2 * m + a < p ^ (c + 1)) :
    padicNorm p (Tf m (-(6 : ℚ)⁻¹) x k) ≤ (p : ℚ) ^ (k * c) := by
  unfold Tf
  refine le_trans padicNorm.sub (max_le (pn_Ds_le x k a c hx h1) (pn_Hs_le k _ c ?_))
  omega

lemma pn_coef_le (r s k δ : ℕ) (d : ℤ) (hd : d ≠ 0) (hlt : d.natAbs < p ^ (δ + 1)) :
    padicNorm p (coef r s k d : ℚ) ≤ (p : ℚ) ^ ((r + s - k) * δ) := by
  unfold coef
  rw [padicNorm.mul, padicNorm.mul, pn_neg_one_pow, one_mul, Ring.inverse_eq_inv]
  have h1 := padicNorm.of_nat (p := p) ((r + s - k - 1).choose (s - 1))
  have h2 := pn_pow_le _ (r + s - k) δ (pn_inv_int_le (p := p) d δ hd hlt)
  calc _ ≤ 1 * (p : ℚ) ^ ((r + s - k) * δ) := mul_le_mul h1 h2 (padicNorm.nonneg _) zero_le_one
    _ = _ := one_mul _

lemma pn_PF_le (f : ℤ → ℕ → ℚ) (x y : ℤ) (r s : ℕ) (N : ℚ) (hN : 0 ≤ N)
    (h0 : x = y → padicNorm p (f x (r + s)) ≤ N)
    (h1 : x ≠ y → ∀ k ∈ Icc 1 r, padicNorm p (coef r s k (y - x) * f x k) ≤ N)
    (h2 : x ≠ y → ∀ k ∈ Icc 1 s, padicNorm p (coef s r k (x - y) * f y k) ≤ N) :
    padicNorm p (PF f x r y s) ≤ N := by
  unfold PF
  split_ifs with hxy
  · exact h0 hxy
  · exact le_trans padicNorm.nonarchimedean
      (max_le (padicNorm.sum_le' (h1 hxy) hN) (padicNorm.sum_le' (h2 hxy) hN))

lemma pn_entry_le (f : ℤ → ℕ → ℚ) (a r b s : ℕ) (N : ℚ)
    (h : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → padicNorm p (PF f x r y s) ≤ N) :
    padicNorm p (entry f a r b s) ≤ N := by
  unfold entry
  have e1 := h a b (Or.inl rfl) (Or.inl rfl)
  have e2 := h (-a) b (Or.inr rfl) (Or.inl rfl)
  have e3 := h a (-b) (Or.inl rfl) (Or.inr rfl)
  have e4 := h (-a) (-b) (Or.inr rfl) (Or.inr rfl)
  refine le_trans padicNorm.sub (max_le (le_trans padicNorm.sub (max_le
    (le_trans padicNorm.nonarchimedean (max_le e1 ?_)) ?_)) ?_)
  · rw [padicNorm.mul, pn_neg_one_pow, one_mul]; exact e2
  · rw [padicNorm.mul, pn_neg_one_pow, one_mul]; exact e3
  · rw [padicNorm.mul, pn_neg_one_pow, one_mul]; exact e4

lemma pn_entry_Kq (m : ℕ) (c : ℕ → ℕ) (δ : ℕ)
    (hc : ∀ a, 1 ≤ a → a ≤ m → 6 * a + 1 < p ^ (c a + 1) ∧ 2 * m + a < p ^ (c a + 1))
    (hδ : 2 * m < p ^ (δ + 1)) (hcomp : δ = 0 ∨ ∀ a, c a = δ) (a r b s : ℕ)
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    padicNorm p (entry (Tf m (-(6 : ℚ)⁻¹)) a r b s) ≤ (p : ℚ) ^ (r * c a + s * c b) := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  apply pn_entry_le
  intro x y hx hy
  apply pn_PF_le _ _ _ _ _ _ (by positivity)
  · intro hxy
    have hab : a = b := by omega
    subst hab
    have := pn_Tf_le (p := p) m a (c a) (r + s) x (by omega) (hc a ha1 ham).1 (hc a ha1 ham).2
    rwa [add_mul] at this
  · intro hxy k hk
    rw [mem_Icc] at hk
    rw [padicNorm.mul]
    have e1 := pn_coef_le (p := p) r s k δ (y - x) (by omega) (by omega)
    have e2 := pn_Tf_le (p := p) m a (c a) k x (by omega) (hc a ha1 ham).1 (hc a ha1 ham).2
    calc _ ≤ (p : ℚ) ^ ((r + s - k) * δ) * (p : ℚ) ^ (k * c a) :=
          mul_le_mul e1 e2 (padicNorm.nonneg _) (by positivity)
      _ = (p : ℚ) ^ ((r + s - k) * δ + k * c a) := (pow_add _ _ _).symm
      _ ≤ _ := by
          apply pow_le_pow_right₀ hp1
          rcases hcomp with h | h
          · subst h
            have : k * c a ≤ r * c a := Nat.mul_le_mul_right _ hk.2
            omega
          · rw [h a, h b, ← add_mul (r + s - k) k δ, Nat.sub_add_cancel (by omega)]
            apply le_of_eq; ring
  · intro hxy k hk
    rw [mem_Icc] at hk
    rw [padicNorm.mul]
    have e1 := pn_coef_le (p := p) s r k δ (x - y) (by omega) (by omega)
    have e2 := pn_Tf_le (p := p) m b (c b) k y (by omega) (hc b hb1 hbm).1 (hc b hb1 hbm).2
    calc _ ≤ (p : ℚ) ^ ((s + r - k) * δ) * (p : ℚ) ^ (k * c b) :=
          mul_le_mul e1 e2 (padicNorm.nonneg _) (by positivity)
      _ = (p : ℚ) ^ ((s + r - k) * δ + k * c b) := (pow_add _ _ _).symm
      _ ≤ _ := by
          apply pow_le_pow_right₀ hp1
          rcases hcomp with h | h
          · subst h
            have : k * c b ≤ s * c b := Nat.mul_le_mul_right _ hk.2
            omega
          · rw [h a, h b, ← add_mul (s + r - k) k δ, Nat.sub_add_cancel (by omega)]
            apply le_of_eq; ring

end Padic2

lemma pn_det_Kq_general (m p : ℕ) [Fact p.Prime] (c : ℕ → ℕ) (δ : ℕ)
    (hc : ∀ a, 1 ≤ a → a ≤ m → 6 * a + 1 < p ^ (c a + 1) ∧ 2 * m + a < p ^ (c a + 1))
    (hδ : 2 * m < p ^ (δ + 1)) (hcomp : δ = 0 ∨ ∀ a, c a = δ) :
    padicNorm p (Kq m).det ≤ (p : ℚ) ^ (6 * ∑ a ∈ Icc 1 m, c a) := by
  have h := pn_det_le (p := p) (Kq m) (fun i => ((i.2 : ℕ) + 1) * c ((i.1 : ℕ) + 1))
    (fun i j => pn_entry_Kq m c δ hc hδ hcomp _ _ _ _ (by omega) (by omega) (by omega)
      (by omega))
  have hs : 2 * ∑ i : Idx m, ((i.2 : ℕ) + 1) * c ((i.1 : ℕ) + 1) = 6 * ∑ a ∈ Icc 1 m, c a := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    rw [Fin.sum_univ_eq_sum_range (fun a => (0 + 1) * c (a + 1) + (1 + 1) * c (a + 1)) m,
      ← Nat.Ico_zero_eq_range, Finset.sum_Ico_add' (fun a => (0 + 1) * c a + (1 + 1) * c a) 0 m 1,
      zero_add, Finset.Ico_add_one_right_eq_Icc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  rw [hs] at h
  exact h

theorem padicNorm_det_Kq_le (m p : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    padicNorm p (Kq m).det ≤ (p : ℚ) ^ (denBound m p) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  unfold denBound
  split_ifs with hpm
  · have he : 6 * m + 1 < p ^ (Nat.log p (6 * m + 1) + 1) := Nat.lt_pow_succ_log_self hp1 _
    refine le_trans (pn_det_Kq_general m p (fun _ => Nat.log p (6 * m + 1))
      (Nat.log p (6 * m + 1)) (fun a _ ha => ⟨by omega, by omega⟩) (by omega)
      (Or.inr fun _ => rfl)) (le_of_eq ?_)
    simp only [sum_const, Nat.card_Icc, smul_eq_mul, add_tsub_cancel_right]
    ring
  · rw [not_le] at hpm
    refine le_trans (pn_det_Kq_general m p
      (fun a => if p ≤ 2 * m + a ∨ p ≤ 6 * a + 1 then 1 else 0) 0 ?_ (by simpa using hpm)
      (Or.inl rfl)) (le_of_eq ?_)
    · intro a ha1 ham
      have hsq : 6 * m + 1 < p ^ 2 := by
        have := Nat.mul_le_mul hpm hpm
        rw [pow_two]
        nlinarith
      split_ifs with hact
      · rw [show (1 : ℕ) + 1 = 2 from rfl]
        exact ⟨by omega, by omega⟩
      · rw [not_or, not_le, not_le] at hact
        exact ⟨by simpa using hact.2, by simpa using hact.1⟩
    · rw [Finset.card_filter]

lemma abs_inv_int_le (d : ℤ) : |(d : ℚ)⁻¹| ≤ 1 := by
  rcases eq_or_ne d 0 with h | h
  · simp [h]
  · rw [abs_inv]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Int.one_le_abs h

lemma abs_six_mul_inv_pow_le (d : ℤ) (k : ℕ) (hk : k ≤ 4) : |(6 * (d : ℚ)⁻¹) ^ k| ≤ 1296 := by
  rw [abs_pow, abs_mul]
  have h1 : |(6 : ℚ)| * |(d : ℚ)⁻¹| ≤ 6 := by
    have := abs_inv_int_le d
    rw [abs_of_pos (by norm_num : (0 : ℚ) < 6)]
    linarith
  calc (|(6 : ℚ)| * |(d : ℚ)⁻¹|) ^ k ≤ 6 ^ k := pow_le_pow_left₀ (by positivity) h1 _
    _ ≤ 6 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
    _ = 1296 := by norm_num

lemma abs_Ds_le (x : ℤ) (k m : ℕ) (hk : k ≤ 4) (hx : x.natAbs ≤ m) :
    |Ds (-(6 : ℚ)⁻¹) x k| ≤ 1296 * m := by
  unfold Ds
  split_ifs with h0
  · refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ 1296 (fun j _ => ?_)) ?_
    · rw [inv_pos_shift]; exact abs_six_mul_inv_pow_le _ k hk
    · rw [Nat.card_Icc, nsmul_eq_mul, mul_comm]
      gcongr
      exact_mod_cast (by omega : x.toNat + 1 - 1 ≤ m)
  · rw [abs_neg]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ 1296 (fun j _ => ?_)) ?_
    · rw [inv_neg_shift]; exact abs_six_mul_inv_pow_le _ k hk
    · rw [card_range, nsmul_eq_mul, mul_comm]
      gcongr
      exact_mod_cast (by omega : (-x).toNat ≤ m)

lemma abs_Hs_le (k N : ℕ) : |(Hs k N : ℚ)| ≤ N := by
  unfold Hs
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (sum_le_card_nsmul _ _ 1 (fun n _ => ?_)) ?_
  · rw [abs_pow, Ring.inverse_eq_inv]
    apply pow_le_one₀ (abs_nonneg _)
    simpa using abs_inv_int_le (n : ℤ)
  · simp

lemma abs_Tf_le (m k : ℕ) (x : ℤ) (hk : k ≤ 4) (hx : x.natAbs ≤ m) :
    |Tf m (-(6 : ℚ)⁻¹) x k| ≤ 1299 * m := by
  unfold Tf
  refine le_trans (abs_sub _ _) ?_
  have h1 := abs_Ds_le x k m hk hx
  have h2 := abs_Hs_le k (2 * m + x).toNat
  have h3 : (((2 * m + x).toNat : ℕ) : ℚ) ≤ 3 * m := by exact_mod_cast (by omega : (2 * m + x).toNat ≤ 3 * m)
  linarith

lemma choose_le_two (n j : ℕ) (hn : n ≤ 2) : n.choose j ≤ 2 := by
  interval_cases n <;> rcases j with _ | _ | _ | j <;> simp [Nat.choose]

lemma abs_coef_le (r s k : ℕ) (d : ℤ) (h : r + s - k - 1 ≤ 2) : |(coef r s k d : ℚ)| ≤ 2 := by
  unfold coef
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, Ring.inverse_eq_inv]
  have h1 : |(((r + s - k - 1).choose (s - 1) : ℕ) : ℚ)| ≤ 2 := by
    rw [Nat.abs_cast]; exact_mod_cast choose_le_two _ _ h
  have h2 : |(d : ℚ)⁻¹| ^ (r + s - k) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_inv_int_le d)
  nlinarith [abs_nonneg ((((r + s - k - 1).choose (s - 1) : ℕ) : ℚ)), abs_nonneg ((d : ℚ)⁻¹),
    pow_nonneg (abs_nonneg ((d : ℚ)⁻¹)) (r + s - k)]

lemma abs_PF_le (f : ℤ → ℕ → ℚ) (x y : ℤ) (r s : ℕ) (M : ℚ) (hr : r ≤ 2) (hs : s ≤ 2)
    (hf : ∀ u k, (u = x ∨ u = y) → k ≤ 4 → |f u k| ≤ M) :
    |PF f x r y s| ≤ 8 * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf x 0 (Or.inl rfl) (by norm_num))
  have hsum : ∀ (r s : ℕ) (u v : ℤ), r ≤ 2 → s ≤ 2 → (u = x ∨ u = y) →
      |∑ k ∈ Icc 1 r, coef r s k (v - u) * f u k| ≤ 4 * M := by
    intro r s u v hr hs hu
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ (2 * M) (fun k hk => ?_)) ?_
    · rw [mem_Icc] at hk
      rw [abs_mul]
      have h1 := abs_coef_le r s k (v - u) (by omega)
      have h2 := hf u k hu (by omega)
      nlinarith [abs_nonneg (coef r s k (v - u) : ℚ), abs_nonneg (f u k)]
    · rw [Nat.card_Icc, nsmul_eq_mul]
      have : ((r + 1 - 1 : ℕ) : ℚ) ≤ 2 := by exact_mod_cast (by omega : r + 1 - 1 ≤ 2)
      nlinarith
  unfold PF
  split_ifs with hxy
  · have := hf x (r + s) (Or.inl rfl) (by omega)
    linarith
  · refine le_trans (abs_add_le _ _) ?_
    have h1 := hsum r s x y hr hs (Or.inl rfl)
    have h2 := hsum s r y x hs hr (Or.inr rfl)
    linarith

lemma abs_four_le (A B C D : ℚ) : |A + B - C - D| ≤ |A| + |B| + |C| + |D| := by
  have h1 := abs_sub A B
  have h2 := abs_sub (A + B - C) D
  have h3 := abs_sub (A + B) C
  have h4 := abs_add_le A B
  linarith

lemma abs_sign_mul (n : ℕ) (q : ℚ) : |(-1 : ℚ) ^ n * q| = |q| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma abs_entry_le (f : ℤ → ℕ → ℚ) (a r b s : ℕ) (N : ℚ)
    (h : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → |PF f x r y s| ≤ N) :
    |entry f a r b s| ≤ 4 * N := by
  have e1 := h a b (Or.inl rfl) (Or.inl rfl)
  have e2 := h (-a) b (Or.inr rfl) (Or.inl rfl)
  have e3 := h a (-b) (Or.inl rfl) (Or.inr rfl)
  have e4 := h (-a) (-b) (Or.inr rfl) (Or.inr rfl)
  have := abs_four_le (PF f a r b s) ((-1 : ℚ) ^ r * PF f (-a) r b s)
    ((-1 : ℚ) ^ s * PF f a r (-b) s) ((-1 : ℚ) ^ (r + s) * PF f (-a) r (-b) s)
  rw [abs_sign_mul, abs_sign_mul, abs_sign_mul] at this
  unfold entry
  linarith

lemma abs_Kq_entry_le (m : ℕ) (i j : Idx m) : |Kq m i j| ≤ 64000 * m := by
  have hM := abs_entry_le (Tf m (-(6 : ℚ)⁻¹)) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((j.1 : ℕ) + 1)
    ((j.2 : ℕ) + 1) (8 * (1299 * m)) (fun x y hx hy => abs_PF_le _ x y _ _ _ (by omega)
      (by omega) (fun u k hu hk => abs_Tf_le m k u hk (by omega)))
  have : (0 : ℚ) ≤ m := by positivity
  change |entry (Tf m (-(6 : ℚ)⁻¹)) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((j.1 : ℕ) + 1)
    ((j.2 : ℕ) + 1)| ≤ _
  linarith

theorem abs_det_Kq_le (m : ℕ) (hm : 1 ≤ m) :
    |(Kq m).det| ≤ ((2 * m : ℕ) : ℚ) ^ (2 * m) * (64000 * m) ^ (2 * m) := by
  have h := Matrix.det_le (A := Kq m) (abv := AbsoluteValue.abs) (x := 64000 * (m : ℚ))
    (fun i j => abs_Kq_entry_le m i j)
  have hc : Fintype.card (Idx m) = 2 * m := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  rw [hc, nsmul_eq_mul] at h
  have hf : (((2 * m).factorial : ℕ) : ℚ) ≤ ((2 * m : ℕ) : ℚ) ^ (2 * m) := by
    exact_mod_cast Nat.factorial_le_pow _
  calc |(Kq m).det| = AbsoluteValue.abs (Kq m).det := rfl
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)

end NonWolstenholme

end NWFile_Bounds

section NWFile_Asymp
/-
The two sums over primes, evaluated with the prime number theorem.
-/

open Finset Real
open Filter Topology Chebyshev Asymptotics


theorem nw_tendsto_theta_div_atTop : Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) := by
  have hz : ∀ᶠ x : ℝ in atTop, id x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact hx.ne'
  have := (Asymptotics.isEquivalent_iff_tendsto_one hz).1 chebyshev_asymptotic
  first
    | exact this
    | simpa [Pi.div_def] using this

theorem nw_isLittleO_psi_sub_theta : (fun x : ℝ => ψ x - θ x) =o[atTop] (fun x : ℝ => x) := by
  have h1 := WeakPNT''.isLittleO
  have h2 : (θ - id) =o[atTop] (fun x : ℝ => x) := chebyshev_asymptotic.isLittleO
  refine (h1.sub h2).congr_left (fun x => ?_)
  simp only [Pi.sub_apply, id]
  ring

namespace NonWolstenholme

/-- `∑_{p ≤ X} (X - p) log p`. -/
noncomputable def primeRamp (X : ℝ) : ℝ := ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, (X - p) * Real.log p

theorem primeRamp_nat (n : ℕ) : primeRamp n = ∑ j ∈ range n, θ (j : ℝ) := by
  induction n with
  | zero => simp [primeRamp, Finset.filter_singleton, Nat.not_prime_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [primeRamp, Nat.floor_natCast, sum_filter]
    rw [sum_Icc_succ_top (by omega)]
    rw [theta_eq_sum_Icc, Nat.floor_natCast, sum_filter, ← sum_add_distrib]
    push_cast
    simp only [sub_self, zero_mul, ite_self, add_zero]
    apply sum_congr rfl; intro p _
    split_ifs <;> ring

theorem primeRamp_eq (X : ℝ) : primeRamp X = primeRamp ⌊X⌋₊ + (X - ⌊X⌋₊) * θ X := by
  simp only [primeRamp, Nat.floor_natCast, theta_eq_sum_Icc, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro p _; ring

theorem primeRamp_nat_tendsto : Tendsto (fun n : ℕ => primeRamp n / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have h1 : (fun j : ℕ => θ (j : ℝ) - j) =o[atTop] (fun j : ℕ => (j : ℝ)) :=
    chebyshev_asymptotic.isLittleO.comp_tendsto tendsto_natCast_atTop_atTop
  have hsum : ∀ n : ℕ, ∑ i ∈ range n, (i : ℝ) = (n : ℝ) * (n - 1) / 2 := by
    intro n
    have := sum_range_id_mul_two n
    have h2 : ((∑ i ∈ range n, i : ℕ) : ℝ) * 2 = (n * (n - 1) : ℕ) := by exact_mod_cast this
    push_cast at h2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.cast_sub hn] at h2; push_cast at h2; linarith
  have hg : Tendsto (fun n : ℕ => ∑ i ∈ range n, (i : ℝ)) atTop atTop := by
    simp only [hsum]
    apply tendsto_atTop_mono (f := fun n : ℕ => ((n : ℝ) - 1) / 2)
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
    · apply Tendsto.atTop_div_const (by norm_num)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (h1.sum_range (fun j => Nat.cast_nonneg j) hg).tendsto_div_nhds_zero
  have h3 : Tendsto (fun n : ℕ => (∑ i ∈ range n, (i : ℝ)) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    simp only [hsum]
    have : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
      ((tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).div_const 2)
    rw [show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h4 := (h2.mul h3).add h3
  rw [zero_mul, zero_add] at h4
  apply h4.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 0 < ∑ i ∈ range n, (i : ℝ) := by
    rw [hsum]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_pos _ (by norm_num); nlinarith
  rw [primeRamp_nat, sum_sub_distrib]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem primeRamp_tendsto : Tendsto (fun X : ℝ => primeRamp X / X ^ 2) atTop (𝓝 (1 / 2)) := by
  have hA := (primeRamp_nat_tendsto.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
    ((tendsto_nat_floor_div_atTop (R := ℝ)).pow 2)
  rw [one_pow, mul_one] at hA
  -- error term (X - ⌊X⌋) θ X / X² → 0
  have hB : Tendsto (fun X : ℝ => (X - ⌊X⌋₊) * θ X / X ^ 2) atTop (𝓝 0) := by
    have hC : Tendsto (fun X : ℝ => Real.log 4 / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply squeeze_zero' _ _ hC
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have := Nat.floor_le (show 0 ≤ X by linarith)
      have := theta_nonneg X
      apply div_nonneg (mul_nonneg (by linarith) this) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have h1 := Nat.floor_le (show 0 ≤ X by linarith)
      have h2 := Nat.lt_floor_add_one X
      have h3 := theta_nonneg X
      have h4 := theta_le_log4_mul_x (show 0 ≤ X by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (X - ⌊X⌋₊) * θ X ≤ θ X := by nlinarith
      nlinarith
  have := hA.add hB
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hfl : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hX)
  rw [primeRamp_eq X]
  simp only [Function.comp]
  have : X ≠ 0 := by positivity
  have : (⌊X⌋₊ : ℝ) ≠ 0 := by positivity
  field_simp

theorem asymp_lin_div (a b : ℝ) : Tendsto (fun m : ℕ => (a * m + b) / m) atTop (𝓝 a) := by
  have : Tendsto (fun m : ℕ => a + b / m) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat b)
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem asymp_lin_atTop (a b : ℝ) (ha : 0 < a) : Tendsto (fun m : ℕ => a * m + b) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

theorem asymp_theta_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => θ (a * m + b) / m) atTop (𝓝 a) := by
  have := (nw_tendsto_theta_div_atTop.comp (asymp_lin_atTop a b ha)).mul (asymp_lin_div a b)
  rw [one_mul] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

theorem asymp_psi_sub_theta_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => (ψ (a * m + b) - θ (a * m + b)) / m) atTop (𝓝 0) := by
  have := (nw_isLittleO_psi_sub_theta.tendsto_div_nhds_zero.comp (asymp_lin_atTop a b ha)).mul
    (asymp_lin_div a b)
  rw [zero_mul] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp, Pi.sub_apply, id]
  field_simp

theorem primeRamp_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => primeRamp (a * m + b) / (m : ℝ) ^ 2) atTop (𝓝 (a ^ 2 / 2)) := by
  have := (primeRamp_tendsto.comp (asymp_lin_atTop a b ha)).mul ((asymp_lin_div a b).pow 2)
  rw [show 1 / 2 * a ^ 2 = a ^ 2 / 2 by ring] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

/-- The limit of `∑_{am+b < p ≤ cm+d} (cm+d-p) log p / m²`. -/
theorem asymp_T_lin (a b c d : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun m : ℕ => (primeRamp (c * m + d) - primeRamp (a * m + b)
      - ((c * m + d) - (a * m + b)) * θ (a * m + b)) / (m : ℝ) ^ 2) atTop
      (𝓝 (c ^ 2 / 2 - a ^ 2 / 2 - (c - a) * a)) := by
  have := ((primeRamp_lin c d hc).sub (primeRamp_lin a b ha)).sub ((asymp_lin_div (c - a) (d - b)).mul (asymp_theta_lin a b ha))
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm1
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring


theorem asymp_sum_max_eq (L K : ℕ) (X : ℝ) (hL : (L : ℝ) ≤ X) (hK : ⌊X⌋₊ ≤ K) :
    ∑ p ∈ (Ioc L K).filter Nat.Prime, max (X - p) 0 * Real.log p
      = primeRamp X - primeRamp L - (X - L) * θ (L : ℝ) := by
  have hX0 : 0 ≤ X := le_trans (Nat.cast_nonneg L) hL
  have hLK : L ≤ ⌊X⌋₊ := Nat.le_floor hL
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ ⌊X⌋₊)]
  have h2 : ∑ p ∈ ((Ioc L K).filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊X⌋₊),
      max (X - p) 0 * Real.log p = 0 := by
    apply sum_eq_zero; intro p hp
    simp only [mem_filter, not_le] at hp
    have : X < p := (Nat.floor_lt hX0).1 hp.2
    rw [max_eq_right (by linarith), zero_mul]
  rw [h2, add_zero]
  have hset : ((Ioc L K).filter Nat.Prime).filter (fun p => p ≤ ⌊X⌋₊)
      = (Ioc L ⌊X⌋₊).filter Nat.Prime := by
    ext p; by_cases hp : p.Prime <;> simp [hp]
    omega
  rw [hset]
  have hsplit : primeRamp X = ∑ p ∈ (Icc 0 L).filter Nat.Prime, (X - p) * Real.log p
      + ∑ p ∈ (Ioc L ⌊X⌋₊).filter Nat.Prime, (X - p) * Real.log p := by
    rw [primeRamp, ← sum_filter_add_sum_filter_not _ (fun p => p ≤ L)]
    congr 2 <;> ext p <;> by_cases hp : p.Prime <;> simp [hp] <;> omega
  have hfirst : ∑ p ∈ (Icc 0 L).filter Nat.Prime, (X - p) * Real.log p
      = primeRamp L + (X - L) * θ (L : ℝ) := by
    rw [primeRamp, Nat.floor_natCast, theta_eq_sum_Icc, Nat.floor_natCast, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro p _; ring
  have hmax : ∑ p ∈ (Ioc L ⌊X⌋₊).filter Nat.Prime, max (X - p) 0 * Real.log p
      = ∑ p ∈ (Ioc L ⌊X⌋₊).filter Nat.Prime, (X - p) * Real.log p := by
    apply sum_congr rfl; intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    have : (p : ℝ) ≤ X := (Nat.le_floor_iff hX0).1 hp.1.2
    rw [max_eq_left (by linarith)]
  rw [hmax]; linarith

theorem asymp_sum_log_le_theta (L K : ℕ) :
    ∑ p ∈ (Ioc L K).filter Nat.Prime, Real.log p ≤ θ (K : ℝ) := by
  rw [theta_eq_sum_Icc, Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p; by_cases hp : p.Prime <;> simp [hp]
  · intro p _ _; exact Real.log_natCast_nonneg p

theorem asymp_lower_pt (m p : ℕ) (h2 : p < 24 * m) :
    (1 / 6) * (max (((24 * m : ℕ) : ℝ) - p) 0 - 2 * max (((12 * m : ℕ) : ℝ) - p) 0) - 1 ≤
      (((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) : ℝ) := by
  have hq1 : 6 * (p / 6) ≤ p := Nat.mul_div_le p 6
  have hq2 : p < 6 * (p / 6) + 6 := by omega
  generalize p / 6 = q at hq1 hq2 ⊢
  have r1 : (6 : ℝ) * q ≤ p := by exact_mod_cast hq1
  have r2 : (p : ℝ) < 6 * q + 6 := by exact_mod_cast hq2
  have r3 : (p : ℝ) < 24 * m := by exact_mod_cast h2
  rw [max_eq_left (by push_cast; linarith)]
  rcases le_or_gt q (2 * m) with hq | hq
  · rw [abs_of_nonpos (by omega)]
    rcases le_or_gt p (12 * m) with hp | hp
    · have : (p : ℝ) ≤ 12 * m := by exact_mod_cast hp
      rw [max_eq_left (by push_cast; linarith)]; push_cast; linarith
    · have : (12 * m : ℝ) < p := by exact_mod_cast hp
      rw [max_eq_right (by push_cast; linarith)]; push_cast; linarith
  · rw [abs_of_pos (by omega)]
    have : (12 * m : ℝ) < p := by
      have : 12 * m < p := by omega
      exact_mod_cast this
    rw [max_eq_right (by push_cast; linarith)]; push_cast; linarith

theorem asymp_den_pt (m p : ℕ) (h1 : 2 * m < p) (h2 : p ≤ 6 * m + 1) :
    (denBound m p : ℝ) ≤ max (((6 * m + 1 : ℕ) : ℝ) - p) 0
      + 5 * max ((12 / 5 : ℝ) * m - p) 0 + 6 := by
  have hc : ((Icc 1 m).filter (fun a => p ≤ 2 * m + a ∨ p ≤ 6 * a + 1)).card
      ≤ m + 1 - min (p - 2 * m) ((p + 4) / 6) := by
    calc _ ≤ (Icc (min (p - 2 * m) ((p + 4) / 6)) m).card := by
          apply card_le_card; intro a; simp only [mem_filter, mem_Icc]; omega
      _ = _ := by simp
  simp only [denBound, show ¬ p ≤ 2 * m by omega, ↓reduceIte]
  generalize ((Icc 1 m).filter (fun a => p ≤ 2 * m + a ∨ p ≤ 6 * a + 1)).card = c at hc ⊢
  have r2 : (p : ℝ) ≤ 6 * m + 1 := by exact_mod_cast h2
  rw [max_eq_left (by push_cast; linarith)]
  rcases le_or_gt (5 * p) (12 * m) with hp | hp
  · have h3 : 6 * c + 6 * p ≤ 18 * m + 7 := by omega
    have h4 : (6 * c + 6 * p : ℝ) ≤ 18 * m + 7 := by exact_mod_cast h3
    have hp' : (5 * p : ℝ) ≤ 12 * m := by exact_mod_cast hp
    rw [max_eq_left (by linarith)]; push_cast; linarith
  · have h3 : 6 * c + p ≤ 6 * m + 7 := by omega
    have h4 : (6 * c + p : ℝ) ≤ 6 * m + 7 := by exact_mod_cast h3
    have hp' : (12 * m : ℝ) < 5 * p := by exact_mod_cast hp
    rw [max_eq_right (by linarith)]; push_cast; linarith

/-- The forced numerator: `∑_{6m+1<p<24m} (2m - |⌊p/6⌋ - 2m|) log p ≥ (21 - ε) m²`. -/
theorem lower_sum (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in Filter.atTop,
    (21 - ε) * (m : ℝ) ^ 2 ≤ ∑ p ∈ (Ioo (6 * m + 1) (24 * m)).filter Nat.Prime,
      ((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) * Real.log p := by
  have h := (((asymp_T_lin 6 1 24 0 (by norm_num) (by norm_num)).const_mul (1 / 6)).sub
    ((asymp_T_lin 6 1 12 0 (by norm_num) (by norm_num)).const_mul (1 / 3))).sub
    ((asymp_theta_lin 24 0 (by norm_num)).mul tendsto_one_div_atTop_nhds_zero_nat)
  have hval : (1 / 6 : ℝ) * ((24 : ℝ) ^ 2 / 2 - 6 ^ 2 / 2 - (24 - 6) * 6)
      - 1 / 3 * ((12 : ℝ) ^ 2 / 2 - 6 ^ 2 / 2 - (12 - 6) * 6) - 24 * 0 = 21 := by norm_num
  rw [hval] at h
  simp only [add_zero] at h
  filter_upwards [(tendsto_order.1 h).1 (21 - ε) (by linarith), eventually_ge_atTop 1]
    with m hm hm1
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set A := (Ioo (6 * m + 1) (24 * m)).filter Nat.Prime
  have hA : A = (Ioc (6 * m + 1) (24 * m)).filter Nat.Prime := by
    ext p; simp only [A, mem_filter, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.le⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3⟩
      rintro rfl
      have := h3.eq_one_or_self_of_dvd 2 (Dvd.intro (12 * m) (by ring))
      omega
  have hstep : ∑ p ∈ A, ((1 / 6) * (max (((24 * m : ℕ) : ℝ) - p) 0
      - 2 * max (((12 * m : ℕ) : ℝ) - p) 0) - 1) * Real.log p
      ≤ ∑ p ∈ A, (((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) : ℝ) * Real.log p := by
    apply sum_le_sum; intro p hp
    simp only [A, mem_filter, mem_Ioo] at hp
    exact mul_le_mul_of_nonneg_right (asymp_lower_pt m p hp.1.2) (Real.log_natCast_nonneg p)
  have hexp : ∑ p ∈ A, ((1 / 6) * (max (((24 * m : ℕ) : ℝ) - p) 0
      - 2 * max (((12 * m : ℕ) : ℝ) - p) 0) - 1) * Real.log p
      = (1 / 6) * ∑ p ∈ A, max (((24 * m : ℕ) : ℝ) - p) 0 * Real.log p
        - (1 / 3) * ∑ p ∈ A, max (((12 * m : ℕ) : ℝ) - p) 0 * Real.log p
        - ∑ p ∈ A, Real.log p := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro p _; ring
  have e1 := asymp_sum_max_eq (6 * m + 1) (24 * m) ((24 * m : ℕ) : ℝ) (by push_cast; linarith [(show (1:ℝ) ≤ m by exact_mod_cast hm1)])
    (by rw [Nat.floor_natCast])
  have e2 := asymp_sum_max_eq (6 * m + 1) (24 * m) ((12 * m : ℕ) : ℝ) (by push_cast; linarith [(show (1:ℝ) ≤ m by exact_mod_cast hm1)])
    (by rw [Nat.floor_natCast]; omega)
  have e3 := asymp_sum_log_le_theta (6 * m + 1) (24 * m)
  rw [← hA] at e1 e2 e3
  rw [hexp, e1, e2] at hstep
  generalize (∑ p ∈ A, (((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) : ℝ) * Real.log p) = S
    at hstep ⊢
  push_cast at hstep e3
  have key := mul_le_mul_of_nonneg_right hm.le (sq_nonneg (m : ℝ))
  have hF : ((1 / 6) * ((primeRamp (24 * m) - primeRamp (6 * m + 1) - (24 * m - (6 * m + 1)) * θ (6 * m + 1)) / (m : ℝ) ^ 2)
      - 1 / 3 * ((primeRamp (12 * m) - primeRamp (6 * m + 1) - (12 * m - (6 * m + 1)) * θ (6 * m + 1)) / (m : ℝ) ^ 2)
      - θ (24 * m) / m * (1 / m)) * (m : ℝ) ^ 2
      = (1 / 6) * (primeRamp (24 * m) - primeRamp (6 * m + 1) - (24 * m - (6 * m + 1)) * θ (6 * m + 1))
      - 1 / 3 * (primeRamp (12 * m) - primeRamp (6 * m + 1) - (12 * m - (6 * m + 1)) * θ (6 * m + 1))
      - θ (24 * m) := by
    field_simp
  rw [hF] at key
  linarith

/-- The denominator: `∑_{p ≤ 6m+1} denBound m p · log p ≤ (102/5 + ε) m²`. -/
theorem upper_sum (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in Filter.atTop,
    ∑ p ∈ (Iic (6 * m + 1)).filter Nat.Prime, (denBound m p : ℝ) * Real.log p
      ≤ (102 / 5 + ε) * (m : ℝ) ^ 2 := by
  have h := ((((asymp_theta_lin 2 0 (by norm_num)).add (asymp_psi_sub_theta_lin 6 1 (by norm_num))).const_mul 6).add
    ((asymp_T_lin 2 0 6 1 (by norm_num) (by norm_num)).add
    ((asymp_T_lin 2 0 (12 / 5) 0 (by norm_num) (by norm_num)).const_mul 5))).add
    (((asymp_theta_lin 6 1 (by norm_num)).mul tendsto_one_div_atTop_nhds_zero_nat).const_mul 6)
  have hval : 6 * ((2 : ℝ) + 0) + (((6 : ℝ) ^ 2 / 2 - 2 ^ 2 / 2 - (6 - 2) * 2)
      + 5 * ((12 / 5 : ℝ) ^ 2 / 2 - 2 ^ 2 / 2 - (12 / 5 - 2) * 2)) + 6 * (6 * 0) = 102 / 5 := by
    norm_num
  rw [hval] at h
  simp only [add_zero] at h
  filter_upwards [(tendsto_order.1 h).2 (102 / 5 + ε) (by linarith), eventually_ge_atTop 1]
    with m hm hm1
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set B := (Iic (6 * m + 1)).filter Nat.Prime
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ 2 * m)]
  -- small primes
  have hB1 : ∑ p ∈ B.filter (fun p => p ≤ 2 * m), (denBound m p : ℝ) * Real.log p
      ≤ 6 * m * (θ ((2 * m : ℕ) : ℝ) + (ψ ((6 * m + 1 : ℕ) : ℝ) - θ ((6 * m + 1 : ℕ) : ℝ))) := by
    have e1 : ∀ p ∈ B.filter (fun p => p ≤ 2 * m), (denBound m p : ℝ) * Real.log p
        = 6 * m * (Real.log p + ((Nat.log p (6 * m + 1) : ℝ) - 1) * Real.log p) := by
      intro p hp; simp only [mem_filter] at hp; simp only [denBound, hp.2, ↓reduceIte]; push_cast; ring
    rw [sum_congr rfl e1, ← mul_sum, sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · rw [theta_eq_sum_Icc, Nat.floor_natCast]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p; by_cases hp : p.Prime <;> simp [B, hp]
      · intro p _ _; exact Real.log_natCast_nonneg p
    · rw [psi_eq_sum_mul_log_prime, theta_eq_sum_primesLE_log, ← sum_sub_distrib]
      have : ∑ p ∈ Nat.primesLE (6 * m + 1), ((Nat.log p (6 * m + 1) : ℝ) * Real.log p - Real.log p)
          = ∑ p ∈ Nat.primesLE (6 * m + 1), ((Nat.log p (6 * m + 1) : ℝ) - 1) * Real.log p := by
        apply sum_congr rfl; intro p _; ring
      rw [this]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [B, mem_filter, mem_Iic] at hp
        rw [Nat.mem_primesLE]; exact ⟨hp.1.1, hp.1.2⟩
      · intro p hp _
        rw [Nat.mem_primesLE] at hp
        have : 1 ≤ Nat.log p (6 * m + 1) := Nat.log_pos hp.2.one_lt hp.1
        have : (1 : ℝ) ≤ Nat.log p (6 * m + 1) := by exact_mod_cast this
        exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)
  -- large primes
  have hB2set : B.filter (fun p => ¬ p ≤ 2 * m) = (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime := by
    ext p; by_cases hp : p.Prime <;> simp [B, hp]
    omega
  have hB2 : ∑ p ∈ B.filter (fun p => ¬ p ≤ 2 * m), (denBound m p : ℝ) * Real.log p
      ≤ ∑ p ∈ (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime, max (((6 * m + 1 : ℕ) : ℝ) - p) 0 * Real.log p
        + 5 * ∑ p ∈ (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime, max ((12 / 5 : ℝ) * m - p) 0 * Real.log p
        + 6 * ∑ p ∈ (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime, Real.log p := by
    rw [hB2set, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum; intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    have := mul_le_mul_of_nonneg_right (asymp_den_pt m p hp.1.1 hp.1.2) (Real.log_natCast_nonneg p)
    linarith
  have e1 := asymp_sum_max_eq (2 * m) (6 * m + 1) ((6 * m + 1 : ℕ) : ℝ) (by push_cast; linarith)
    (by rw [Nat.floor_natCast])
  have e2 := asymp_sum_max_eq (2 * m) (6 * m + 1) ((12 / 5 : ℝ) * m) (by push_cast; linarith)
    (Nat.floor_le_of_le (by push_cast; linarith))
  have e3 := asymp_sum_log_le_theta (2 * m) (6 * m + 1)
  rw [e1, e2] at hB2
  push_cast at hB1 hB2 e3
  have key := mul_le_mul_of_nonneg_right hm.le (sq_nonneg (m : ℝ))
  have hF : (6 * (θ (2 * m) / m + (ψ (6 * m + 1) - θ (6 * m + 1)) / m)
      + ((primeRamp (6 * m + 1) - primeRamp (2 * m) - (6 * m + 1 - 2 * m) * θ (2 * m)) / (m : ℝ) ^ 2
      + 5 * ((primeRamp (12 / 5 * m) - primeRamp (2 * m) - (12 / 5 * m - 2 * m) * θ (2 * m)) / (m : ℝ) ^ 2))
      + 6 * (θ (6 * m + 1) / m * (1 / m))) * (m : ℝ) ^ 2
      = 6 * m * (θ (2 * m) + (ψ (6 * m + 1) - θ (6 * m + 1)))
      + (primeRamp (6 * m + 1) - primeRamp (2 * m) - (6 * m + 1 - 2 * m) * θ (2 * m))
      + 5 * (primeRamp (12 / 5 * m) - primeRamp (2 * m) - (12 / 5 * m - 2 * m) * θ (2 * m))
      + 6 * θ (6 * m + 1) := by
    field_simp
    ring
  rw [hF] at key
  linarith

end NonWolstenholme

end NWFile_Asymp

section NWFile_Glue
/-
Elementary glue: the signed sum over the interval as a product of two matrices, the passage
from `p`-adic norms of a nonzero rational to the size of its numerator, and the archimedean term.
-/

open Finset

namespace NonWolstenholme

theorem card_nodes (m h : ℕ) : (nodes m h).card = Int.natAbs ((h : ℤ) - 2 * m) := by
  unfold nodes; split_ifs with h1 <;> simp <;> omega

/-- `Gram m h = U * V` with inner dimension the number of nodes. -/
theorem gram_eq_mul {F : Type*} [Field F] (m h : ℕ) :
    Gram m h = (Matrix.of fun (i : Idx m) (n : nodes m h) =>
        (sgn m h : F) * Ef (i.1 + 1) (i.2 + 1) ((n : ℕ) : F))
      * (Matrix.of fun (n : nodes m h) (j : Idx m) => Of (j.1 + 1) (j.2 + 1) ((n : ℕ) : F)) := by
  ext i j
  simp only [Gram, Matrix.mul_apply, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  exact (Finset.sum_coe_sort (nodes m h) (fun n : ℕ => Ef (i.1 + 1) (i.2 + 1) (n : F) * Of (j.1 + 1) (j.2 + 1) (n : F))).symm

/-- If `‖Δ‖_p ≤ p^{-d_p}` on a set `S` of primes and `‖Δ‖_p ≤ p^{b_p}` for all primes,
with `b_p = 0` outside `T`, then `∑_S d_p log p ≤ log |Δ| + ∑_T b_p log p`. -/
theorem log_bound (Δ : ℚ) (hΔ : Δ ≠ 0) (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (d b : ℕ → ℕ)
    (hd : ∀ p ∈ S, ∀ _ : Fact p.Prime, padicNorm p Δ ≤ (p : ℚ) ^ (-(d p : ℤ)))
    (hb : ∀ p, ∀ _ : Fact p.Prime, padicNorm p Δ ≤ (p : ℚ) ^ (b p))
    (hbT : ∀ p, p.Prime → p ∉ T → b p = 0) :
    ∑ p ∈ S, (d p : ℝ) * Real.log p ≤ Real.log |(Δ : ℝ)| + ∑ p ∈ T, (b p : ℝ) * Real.log p := by
  set N := Δ.num.natAbs with hN
  set D := Δ.den with hD
  have hN0 : N ≠ 0 := by simp [N, Rat.num_ne_zero.mpr hΔ]
  have hD0 : D ≠ 0 := Δ.den_nz
  have habs : Real.log |(Δ : ℝ)| = Real.log N - Real.log D := by
    rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs,
      Real.log_div (by simpa [abs_eq_zero] using Rat.num_ne_zero.mpr hΔ) (by simp)]
  have hv : ∀ p, padicValRat p Δ = (padicValNat p N : ℤ) - padicValNat p D := fun p => rfl
  have hS' : ∀ p ∈ S, d p ≤ N.factorization p := by
    intro p hp
    have hpp := hS p hp
    have h := hd p hp ⟨hpp⟩
    rw [padicNorm.eq_zpow_of_nonzero hΔ,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast hpp.one_lt), hv] at h
    rw [Nat.factorization_def _ hpp]
    omega
  have hT' : ∀ p, p.Prime → D.factorization p ≤ b p := by
    intro p hpp
    have h := hb p ⟨hpp⟩
    rw [padicNorm.eq_zpow_of_nonzero hΔ, ← zpow_natCast,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast hpp.one_lt), hv] at h
    rw [Nat.factorization_def _ hpp]
    by_cases hpD : p ∣ D
    · have hpN : ¬ p ∣ N := fun hpN =>
        (Nat.Prime.coprime_iff_not_dvd hpp).1 (Nat.Coprime.coprime_dvd_left hpN Δ.reduced) hpD
      rw [padicValNat.eq_zero_of_not_dvd hpN] at h
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpD]; omega
  have hlogN : Real.log N = ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hlogD : Real.log D = ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h1 : ∑ p ∈ S, (d p : ℝ) * Real.log p ≤ Real.log N := by
    calc ∑ p ∈ S, (d p : ℝ) * Real.log p
        ≤ ∑ p ∈ S, (N.factorization p : ℝ) * Real.log p := by
          apply sum_le_sum; intro p hp
          have := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hS p hp).one_lt.le)
          gcongr; exact hS' p hp
      _ ≤ ∑ p ∈ S ∪ N.primeFactors, (N.factorization p : ℝ) * Real.log p := by
          apply sum_le_sum_of_subset_of_nonneg subset_union_left
          intro p _ _; exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
      _ = Real.log N := by
          rw [hlogN]; symm
          apply sum_subset subset_union_right
          intro p _ hp
          have : N.factorization p = 0 :=
            Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
          simp [this]
  have h2 : Real.log D ≤ ∑ p ∈ T, (b p : ℝ) * Real.log p := by
    rw [hlogD]
    calc ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log p
        ≤ ∑ p ∈ D.primeFactors, (b p : ℝ) * Real.log p := by
          apply sum_le_sum; intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hpp.one_lt.le)
          gcongr; exact hT' p hpp
      _ ≤ ∑ p ∈ T, (b p : ℝ) * Real.log p := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            by_contra hpT
            have h0 := hbT p hpp hpT
            have h3 := hT' p hpp
            have h4 : 0 < D.factorization p :=
              Nat.Prime.factorization_pos_of_dvd hpp hD0 (Nat.dvd_of_mem_primeFactors hp)
            omega
          · intro p _ _; exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
  rw [habs]; linarith

/-- The archimedean term is `o(m²)`. -/
theorem arch_small : ∀ᶠ m : ℕ in Filter.atTop,
    Real.log ((((2 * m : ℕ) : ℝ) ^ (2 * m)) * (64000 * m) ^ (2 * m)) ≤ (1 / 5 : ℝ) * (m : ℝ) ^ 2 := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ (1 / 1280000 : ℝ) * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1 / 1280000),
      Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (by linarith)] at hx
    exact hx
  have h2 : Filter.Tendsto (fun m : ℕ => (64000 : ℝ) * m) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually h1, Filter.eventually_ge_atTop 1] with m hm hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h3 : Real.log (2 * (m:ℝ)) ≤ Real.log (64000 * m) :=
    Real.log_le_log (by positivity) (by linarith)
  push_cast
  nlinarith

end NonWolstenholme

end NWFile_Glue

section NWFile_Main
/-
First assertion of the Main Theorem of *There are infinitely many non-Wolstenholme and non-Wieferich primes*:
there are infinitely many primes `p` that do not divide the numerator of `B_{p-3}`.
-/

open Finset

namespace NonWolstenholme

/-- At a Wolstenholme prime `p > 6m+1` the reduction of `K_m` is the signed interval sum. -/
theorem red_Kz_of_W (m p : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hpm : 6 * m + 1 < p) (hW : IsW p) :
    (Kz (p := p) m).map (red p) = Gram m (p / 6) := by
  rw [Kz_map_red m hpm, K_mod_p m p hpm, sixth_vanish p (by omega) hW]
  simp

/-- The rank bound at a Wolstenholme prime, as a bound for the `p`-adic norm. -/
theorem padicNorm_det_Kq_W (m p : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hpm : 6 * m + 1 < p)
    (hW : IsW p) :
    padicNorm p (Kq m).det ≤
      (p : ℚ) ^ ((Int.natAbs (((p / 6 : ℕ) : ℤ) - 2 * m) : ℤ) - (m * 2 : ℕ)) := by
  rw [det_Kq_eq m hpm]
  have h := padicNorm_det_le_of_red p (Kz m) _ _
    ((red_Kz_of_W m p hm hpm hW).trans (gram_eq_mul m (p / 6)))
  simpa [Fintype.card_coe, card_nodes, Fintype.card_prod] using h

/-- The determinant is nonzero when `q = 24m+1` is a Wolstenholme prime. -/
theorem det_Kq_ne_zero (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (hm : 1 ≤ m) (hW : IsW q) :
    (Kq m).det ≠ 0 := by
  have hpm : 6 * m + 1 < q := by omega
  rw [det_Kq_eq (p := q) m hpm]
  intro h0
  have h1 := red_det_Kz (p := q) m hpm
  rw [K_mod_p m q hpm, sixth_vanish q (by omega) hW,
    show q / 6 = 4 * m by omega] at h1
  have h2 : (Kz (p := q) m).det = 0 := Subtype.ext h0
  apply det_gram_ne_zero m q hq
  simpa [h2] using h1.symm

theorem denBound_eq_zero (m p : ℕ) (hp : 6 * m + 1 < p) : denBound m p = 0 := by
  unfold denBound
  rw [if_neg (show ¬ p ≤ 2 * m by omega)]
  simp only [mul_eq_zero, card_eq_zero, filter_eq_empty_iff, mem_Icc]
  right
  intro a ha
  omega

/-- **Main Theorem A.** There are infinitely many primes `p` with `p ∤ num(B_{p-3})`. -/
theorem infinite_nonWolstenholme : {p : ℕ | p.Prime ∧ ¬ IsW p}.Infinite := by
  intro hfin
  obtain ⟨P0, hP0⟩ := hfin.bddAbove
  have hWall : ∀ p, p.Prime → P0 < p → IsW p := fun p hp hlt => by
    by_contra h
    exact absurd (hP0 ⟨hp, h⟩) (not_le.2 hlt)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((lower_sum (1 / 20) (by norm_num)).and ((upper_sum (1 / 20) (by norm_num)).and arch_small))
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 24) (a := 1) isUnit_one (24 * (M + P0 + 2))
  have hq24 : q % 24 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' q 1 24).1 (by simpa using hqmod)
    simpa using this
  set m := q / 24 with hmdef
  have hq : q = 24 * m + 1 := by omega
  have hmM : M ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmP : P0 < 6 * m + 1 := by omega
  obtain ⟨hL, hU, hA⟩ := hM m hmM
  have : Fact q.Prime := ⟨hqp⟩
  set Δ := (Kq m).det
  have hΔ : Δ ≠ 0 := det_Kq_ne_zero m q hq (by omega) (hWall q hqp (by omega))
  set S := (Ioo (6 * m + 1) (24 * m)).filter Nat.Prime
  set T := (Iic (6 * m + 1)).filter Nat.Prime
  set d : ℕ → ℕ := fun p => ((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m|).toNat
  have hdS : ∀ p ∈ S, ((d p : ℕ) : ℤ) = (2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| := by
    intro p hp
    simp only [S, mem_filter, mem_Ioo] at hp
    have : |((p / 6 : ℕ) : ℤ) - 2 * m| ≤ 2 * m := by
      rw [abs_le]; constructor <;> omega
    simp only [d]
    omega
  have key := log_bound Δ hΔ S T (fun p hp => (mem_filter.1 hp).2) d (denBound m)
    (fun p hp _ => by
      have hp' := mem_filter.1 hp
      have h := padicNorm_det_Kq_W m p (by omega) (by simp at hp'; omega)
        (hWall p hp'.2 (by simp at hp'; omega))
      convert h using 2
      have := hdS p hp
      rw [Int.natCast_natAbs]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linarith)
    (fun p _ => padicNorm_det_Kq_le m p hm2)
    (fun p hpp hpT => denBound_eq_zero m p (by
      by_contra h
      exact hpT (mem_filter.2 ⟨mem_Iic.2 (by omega), hpp⟩)))
  have hLd : ∑ p ∈ S, (d p : ℝ) * Real.log p =
      ∑ p ∈ S, (((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) : ℝ) * Real.log p := by
    refine sum_congr rfl fun p hp => ?_
    rw [← hdS p hp]; push_cast; ring
  have harch : Real.log |(Δ : ℝ)| ≤ (1 / 5 : ℝ) * (m : ℝ) ^ 2 := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hA
    have := abs_det_Kq_le m (by omega)
    have h' : ((|Δ| : ℚ) : ℝ) ≤ ((((2 * m : ℕ) : ℚ) ^ (2 * m) * (64000 * m) ^ (2 * m) : ℚ) : ℝ) :=
      by exact_mod_cast this
    simpa using h'
  have hmpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  linarith [hLd ▸ key]

end NonWolstenholme

end NWFile_Main

section WBPart
section Helpers

open Finset
open scoped Nat

private lemma zz04 {M a : ℕ} (ha : a.Coprime M) : IsUnit (a : ZMod M) :=
  ⟨ZMod.unitOfCoprime a ha, rfl⟩

private lemma zz03 {M a : ℕ} (ha : a.Coprime M) :
    (a : ZMod M) * Ring.inverse (a : ZMod M) = 1 :=
  Ring.mul_inverse_cancel _ (zz04 ha)

private noncomputable def qmod (M : ℕ) (x : ℚ) : ZMod M :=
  (x.num : ZMod M) * Ring.inverse (x.den : ZMod M)

private lemma qmod_zero (M : ℕ) : qmod M 0 = 0 := by simp [qmod]

private lemma qmod_one (M : ℕ) : qmod M 1 = 1 := by simp [qmod]

private lemma qmod_nat (M n : ℕ) : qmod M (n : ℚ) = (n : ZMod M) := by
  simp [qmod]

private lemma qmod_neg (M : ℕ) (x : ℚ) : qmod M (-x) = -qmod M x := by
  simp [qmod, neg_mul]

private lemma qmod_mul_den {M : ℕ} (x : ℚ) (hx : x.den.Coprime M) :
    (x.den : ZMod M) * qmod M x = (x.num : ZMod M) := by
  unfold qmod
  rw [mul_left_comm, zz03 hx, mul_one]

private lemma qmod_eq_of_eq_div {M : ℕ} {x : ℚ} {a : ℤ} {b : ℕ}
    (hb : b.Coprime M) (hx : x.den.Coprime M) (h : x = (a : ℚ) / (b : ℚ)) :
    (b : ZMod M) * qmod M x = (a : ZMod M) := by
  rcases eq_or_ne M 1 with rfl | hM1
  · exact Subsingleton.elim _ _
  · have hb_ne0 : b ≠ 0 := by
      rintro rfl
      simp at hb
      exact hM1 hb
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne0
    have hq : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
      calc (x.num : ℚ) * (b : ℚ) = (x * (x.den : ℚ)) * (b : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = ((a : ℚ) / (b : ℚ)) * (b : ℚ) * (x.den : ℚ) := by rw [h]; ring
        _ = (a : ℚ) * (x.den : ℚ) := by rw [div_mul_cancel₀ _ hb0]
    have hz : x.num * (b : ℤ) = a * (x.den : ℤ) :=
      Int.cast_injective (α := ℚ) (by push_cast; exact hq)
    have hm : (x.num : ZMod M) * (b : ZMod M) = (a : ZMod M) * (x.den : ZMod M) := by
      simpa using congrArg (Int.cast : ℤ → ZMod M) hz
    have h1 : (x.den : ZMod M) * ((b : ZMod M) * qmod M x) = (x.den : ZMod M) * (a : ZMod M) := by
      calc (x.den : ZMod M) * ((b : ZMod M) * qmod M x)
          = (b : ZMod M) * ((x.den : ZMod M) * qmod M x) := by ring
        _ = (x.num : ZMod M) * (b : ZMod M) := by rw [qmod_mul_den x hx]; ring
        _ = (x.den : ZMod M) * (a : ZMod M) := by rw [hm]; ring
    exact (zz04 hx).mul_left_cancel h1

private lemma qmod_eq_div {M : ℕ} {x : ℚ} {a : ℤ} {b : ℕ}
    (hb : b.Coprime M) (hx : x.den.Coprime M) (h : x = (a : ℚ) / (b : ℚ)) :
    qmod M x = (a : ZMod M) * Ring.inverse (b : ZMod M) := by
  have h1 := congrArg (· * Ring.inverse (b : ZMod M)) (qmod_eq_of_eq_div hb hx h)
  simpa [mul_assoc, mul_comm (b : ZMod M) (qmod M x), zz03 hb] using h1

private lemma qmod_add {M : ℕ} {x y : ℚ} (hx : x.den.Coprime M) (hy : y.den.Coprime M) :
    qmod M (x + y) = qmod M x + qmod M y := by
  have hxy : (x + y).den.Coprime M := (hx.mul_left hy).coprime_dvd_left (Rat.add_den_dvd x y)
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hdiv : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    calc x + y = (x * (x.den : ℚ)) / (x.den : ℚ) + (y * (y.den : ℚ)) / (y.den : ℚ) := by
          rw [mul_div_cancel_right₀ _ hx0, mul_div_cancel_right₀ _ hy0]
      _ = (x.num : ℚ) / (x.den : ℚ) + (y.num : ℚ) / (y.den : ℚ) := by
          rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num]
      _ = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
            ((x.den * y.den : ℕ) : ℚ) := by
          push_cast; field_simp
  have heq := qmod_eq_of_eq_div (hx.mul_left hy) hxy hdiv
  have hprod : ((x.den * y.den : ℕ) : ZMod M) * (qmod M x + qmod M y) =
      ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ZMod M) := by
    push_cast
    calc ((x.den : ZMod M) * (y.den : ZMod M)) * (qmod M x + qmod M y)
        = ((x.den : ZMod M) * qmod M x) * (y.den : ZMod M) +
          ((y.den : ZMod M) * qmod M y) * (x.den : ZMod M) := by ring
      _ = (x.num : ZMod M) * (y.den : ZMod M) + (y.num : ZMod M) * (x.den : ZMod M) := by
          rw [qmod_mul_den x hx, qmod_mul_den y hy]
  exact (zz04 (hx.mul_left hy)).mul_left_cancel (heq.trans hprod.symm)

private lemma qmod_sub {M : ℕ} {x y : ℚ} (hx : x.den.Coprime M) (hy : y.den.Coprime M) :
    qmod M (x - y) = qmod M x - qmod M y := by
  rw [sub_eq_add_neg, qmod_add hx (by simpa using hy), qmod_neg, sub_eq_add_neg]

private lemma qmod_mul {M : ℕ} {x y : ℚ} (hx : x.den.Coprime M) (hy : y.den.Coprime M) :
    qmod M (x * y) = qmod M x * qmod M y := by
  have hxy : (x * y).den.Coprime M := (hx.mul_left hy).coprime_dvd_left (Rat.mul_den_dvd x y)
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hdiv : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    calc x * y = ((x * (x.den : ℚ)) / (x.den : ℚ)) * ((y * (y.den : ℚ)) / (y.den : ℚ)) := by
          rw [mul_div_cancel_right₀ _ hx0, mul_div_cancel_right₀ _ hy0]
      _ = ((x.num : ℚ) / (x.den : ℚ)) * ((y.num : ℚ) / (y.den : ℚ)) := by
          rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num]
      _ = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
          push_cast; ring
  have heq := qmod_eq_of_eq_div (hx.mul_left hy) hxy hdiv
  have hprod : ((x.den * y.den : ℕ) : ZMod M) * (qmod M x * qmod M y) =
      ((x.num * y.num : ℤ) : ZMod M) := by
    push_cast
    calc ((x.den : ZMod M) * (y.den : ZMod M)) * (qmod M x * qmod M y)
        = ((x.den : ZMod M) * qmod M x) * ((y.den : ZMod M) * qmod M y) := by ring
      _ = (x.num : ZMod M) * (y.num : ZMod M) := by
          rw [qmod_mul_den x hx, qmod_mul_den y hy]
  exact (zz04 (hx.mul_left hy)).mul_left_cancel (heq.trans hprod.symm)

private lemma zz06 {M : ℕ} {x : ℚ} (hx : x.den.Coprime M) (n : ℕ) :
    (x ^ n).den.Coprime M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul_left hx).coprime_dvd_left (Rat.mul_den_dvd _ _)

private lemma qmod_pow {M : ℕ} {x : ℚ} (hx : x.den.Coprime M) (n : ℕ) :
    qmod M (x ^ n) = qmod M x ^ n := by
  induction n with
  | zero => simp [qmod_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, qmod_mul (zz06 hx n) hx, ih]

private lemma den_sum_coprime {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, (f i).den.Coprime M) : (∑ i ∈ s, f i).den.Coprime M :=
  (Nat.Coprime.prod_left hf).coprime_dvd_left (Rat.den_sum_dvd_prod_den s f)

private lemma qmod_sum {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, (f i).den.Coprime M) :
    qmod M (∑ i ∈ s, f i) = ∑ i ∈ s, qmod M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qmod_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have ha_den : (f a).den.Coprime M := hf a (mem_insert_self a s)
    have hs_den := den_sum_coprime s f fun i hi => hf i (mem_insert_of_mem hi)
    rw [qmod_add ha_den hs_den, ih fun i hi => hf i (mem_insert_of_mem hi)]

private lemma qmod_cast {M M' : ℕ} (hd : M' ∣ M) {x : ℚ} (hx : x.den.Coprime M) :
    ZMod.castHom hd (ZMod M') (qmod M x) = qmod M' x := by
  have hx' : x.den.Coprime M' := hx.coprime_dvd_right hd
  have h1 := congrArg (ZMod.castHom hd (ZMod M')) (qmod_mul_den x hx)
  simp only [map_mul, map_natCast, map_intCast] at h1
  exact (zz04 hx').mul_left_cancel (h1.trans (qmod_mul_den x hx').symm)

private lemma qmod_zero_iff {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x.den.Coprime p) :
    qmod p x = 0 ↔ (p : ℤ) ∣ x.num := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← (zz04 hx).mul_right_eq_zero, qmod_mul_den x hx]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd x.num p

private lemma qmod_p_pow_mul {p r : ℕ} {y : ℚ} (hy : y.den.Coprime p) :
    ((p : ℚ) ^ r * y).den.Coprime (p ^ r) ∧ qmod (p ^ r) ((p : ℚ) ^ r * y) = 0 := by
  have hpr : y.den.Coprime (p ^ r) := hy.pow_right r
  have hp_den : ((p : ℚ) ^ r).den.Coprime (p ^ r) := by simp
  have hden : ((p : ℚ) ^ r * y).den.Coprime (p ^ r) :=
    (hp_den.mul_left hpr).coprime_dvd_left (Rat.mul_den_dvd _ _)
  refine ⟨hden, ?_⟩
  rw [qmod_mul hp_den hpr, qmod_pow (by simp) r, qmod_nat]
  have hpz : ((p : ZMod (p ^ r)) ^ r) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hpz, zero_mul]

private lemma den_one_div_coprime {M a : ℕ} (ha : a.Coprime M) :
    ((1 : ℚ) / (a : ℚ)).den.Coprime M := by
  have hdiv : ((1 : ℚ) / (a : ℚ)) = Rat.divInt 1 (a : ℤ) := by simp [Rat.divInt_eq_div]
  rw [hdiv]
  exact ha.coprime_dvd_left (Int.natCast_dvd_natCast.mp (Rat.den_dvd 1 (a : ℤ)))

private lemma zz00 {M : ℕ} {x y : ℚ} (hx : x.den.Coprime M) (hy : y.den.Coprime M) :
    (x * y).den.Coprime M := (hx.mul_left hy).coprime_dvd_left (Rat.mul_den_dvd x y)

private lemma den_add_coprime {M : ℕ} {x y : ℚ} (hx : x.den.Coprime M) (hy : y.den.Coprime M) :
    (x + y).den.Coprime M := (hx.mul_left hy).coprime_dvd_left (Rat.add_den_dvd x y)

private lemma den_sub_coprime {M : ℕ} {x y : ℚ} (hx : x.den.Coprime M) (hy : y.den.Coprime M) :
    (x - y).den.Coprime M := (hx.mul_left hy).coprime_dvd_left (Rat.sub_den_dvd x y)

private lemma zz02 {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∀ n : ℕ, n = 0 ∨ ¬ (p - 1) ∣ n → (bernoulli n).den.Coprime p := by
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [bernoulli_one]
      have hden : (-1 / 2 : ℚ).den = 2 := by norm_num
      rw [hden]
      exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    · rcases Nat.even_or_odd n with ⟨k, hk⟩ | hn_odd
      · rw [show k + k = 2 * k by omega] at hk
        subst hk
        have hndvd : ¬ (p - 1) ∣ 2 * k := by
          rcases hn with h | h
          · exact absurd h hn0
          · exact h
        obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen k
        have hB : bernoulli (2 * k) =
            (T : ℚ) - ∑ q ∈ (range (2 * k + 2)).filter
              (fun q => q.Prime ∧ (q - 1) ∣ 2 * k), (1 : ℚ) / q := by
          linarith
        rw [hB]
        have hsum_den :
            (∑ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k),
              (1 : ℚ) / q).den.Coprime p := by
          refine den_sum_coprime _ _ fun q hq => ?_
          simp only [mem_filter, mem_range] at hq
          have hqne : q ≠ p := fun hqp => hndvd (hqp ▸ hq.2.2)
          have hqden : ((1 : ℚ) / q).den = q := by simp [hq.2.1.ne_zero]
          rw [hqden]
          exact (Nat.coprime_primes hq.2.1 hp).mpr hqne
        exact ((by simp : ((T : ℚ)).den.Coprime p).mul_left hsum_den).coprime_dvd_left
          (Rat.sub_den_dvd _ _)
      · rw [bernoulli_eq_zero_of_odd hn_odd (by omega)]
        simp

private lemma zz05 {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ((p : ℚ) * bernoulli (p - 1)).den.Coprime p := by
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = 2 * k :=
    even_iff_two_dvd.mp (Nat.Prime.even_sub_one hp (by omega))
  have hk0 : 0 < k := by omega
  rw [hk]
  obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen k
  set S := ∑ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k), (1 : ℚ) / q
  have hmem : p ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) := by
    simp only [mem_filter, mem_range]
    refine ⟨by omega, hp, by rw [← hk]⟩
  have hsplit : S = (1 : ℚ) / p +
      ∑ q ∈ ((range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)).erase p,
        (1 : ℚ) / q := by
    simpa [S] using (add_sum_erase _ _ hmem).symm
  have hB : (p : ℚ) * bernoulli (2 * k) =
      (p : ℚ) * (T : ℚ) - 1 - (p : ℚ) *
        ∑ q ∈ ((range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)).erase p,
          (1 : ℚ) / q := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hB0 : bernoulli (2 * k) = (T : ℚ) - S := by
      have : bernoulli (2 * k) + S = (T : ℚ) := by simpa [S] using hT.symm
      linarith
    rw [hB0, hsplit]
    field_simp [hp0]
    ring
  rw [hB]
  have hrest_den :
      (∑ q ∈ ((range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)).erase p,
        (1 : ℚ) / q).den.Coprime p := by
    refine den_sum_coprime _ _ fun q hq => ?_
    rw [mem_erase, mem_filter] at hq
    have hqne : q ≠ p := hq.1
    have hqp : q.Prime := hq.2.2.1
    have hqden : ((1 : ℚ) / q).den = q := by simp [hqp.ne_zero]
    rw [hqden]
    exact (Nat.coprime_primes hq.2.2.1 hp).mpr hqne
  have hp_rest :
      ((p : ℚ) * ∑ q ∈ ((range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)).erase p,
        (1 : ℚ) / q).den.Coprime p :=
    zz00 (by simp) hrest_den
  have h1 : ((p : ℚ) * (T : ℚ) - 1).den.Coprime p := by
    have hpt : (p : ℚ) * (T : ℚ) - 1 = (((p : ℤ) * T - 1 : ℤ) : ℚ) := by push_cast; ring
    rw [hpt, Rat.den_intCast]
    simp
  exact den_sub_coprime h1 hp_rest

private lemma exp_sub_one_ne_zero : PowerSeries.exp ℚ - 1 ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 1) h
  simp at this

private lemma exp_add_rescale (x y : ℚ) :
    PowerSeries.rescale x (PowerSeries.exp ℚ) * PowerSeries.rescale y (PowerSeries.exp ℚ) =
      PowerSeries.rescale (x + y) (PowerSeries.exp ℚ) := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self]
  have hne : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_left_inj' hne, Finset.sum_mul]
  have hrw : ((x + y) ^ n * (RingHom.id ℚ) (1 / (n ! : ℚ))) * (n ! : ℚ) = (x + y) ^ n := by
    simp; field_simp
  rw [hrw, add_pow]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hc : (n.choose i : ℚ) * (i ! : ℚ) * ((n - i)! : ℚ) = (n ! : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hi0 : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  simp only [RingHom.id_apply]
  calc (x ^ i * (1 / (i ! : ℚ)) * (y ^ (n - i) * (1 / ((n - i)! : ℚ)))) * (n ! : ℚ)
      = x ^ i * y ^ (n - i) * ((n ! : ℚ) / ((i ! : ℚ) * ((n - i)! : ℚ))) := by ring
    _ = x ^ i * y ^ (n - i) * (n.choose i : ℚ) := by
        rw [← hc]; field_simp [hi0, hni0]

private lemma bernoulli_eval_add (n : ℕ) (x y : ℚ) :
    (Polynomial.bernoulli n).eval (x + y) =
      ∑ j ∈ range (n + 1), (n.choose j : ℚ) * (Polynomial.bernoulli j).eval x * y ^ (n - j) := by
  let G : ℚ → PowerSeries ℚ := fun t =>
    PowerSeries.mk fun k => Polynomial.aeval t ((1 / (k ! : ℚ)) • Polynomial.bernoulli k)
  have hG : ∀ t, G t * (PowerSeries.exp ℚ - 1) = PowerSeries.X * PowerSeries.rescale t (PowerSeries.exp ℚ) :=
    fun t => Polynomial.bernoulli_generating_function t
  have heq : G (x + y) * (PowerSeries.exp ℚ - 1) =
      (G x * PowerSeries.rescale y (PowerSeries.exp ℚ)) * (PowerSeries.exp ℚ - 1) := by
    rw [hG (x + y), mul_right_comm, hG x, mul_assoc, exp_add_rescale x y]
  have hser : G (x + y) = G x * PowerSeries.rescale y (PowerSeries.exp ℚ) :=
    mul_right_cancel₀ exp_sub_one_ne_zero heq
  have hc := congrArg (PowerSeries.coeff n) hser
  simp only [G, PowerSeries.coeff_mk, Algebra.algebraMap_self, map_smul,
    Polynomial.coe_aeval_eq_eval, RingHom.id_apply, smul_eq_mul,
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at hc
  have hne : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc2 := congrArg (· * (n ! : ℚ)) hc
  have hl : 1 / (n ! : ℚ) * (Polynomial.bernoulli n).eval (x + y) * (n ! : ℚ) =
      (Polynomial.bernoulli n).eval (x + y) := by field_simp
  rw [hl, sum_mul] at hc2
  rw [hc2]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hch : (n.choose j : ℚ) * (j ! : ℚ) * ((n - j)! : ℚ) = (n ! : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  calc 1 / (j ! : ℚ) * (Polynomial.bernoulli j).eval x * (y ^ (n - j) * (1 / ((n - j)! : ℚ))) * (n ! : ℚ)
      = (Polynomial.bernoulli j).eval x * y ^ (n - j) *
          ((n ! : ℚ) / ((j ! : ℚ) * ((n - j)! : ℚ))) := by ring
    _ = (n.choose j : ℚ) * (Polynomial.bernoulli j).eval x * y ^ (n - j) := by
        rw [← hch]; field_simp [hj0, hnj0]

private lemma bernoulli_eval_one_half (n : ℕ) :
    (Polynomial.bernoulli n).eval (1 / 2 : ℚ) =
      (2 * (1 / 2 : ℚ) ^ n - 1) * bernoulli n := by
  let B0 : PowerSeries ℚ := bernoulliPowerSeries ℚ
  let G12 : PowerSeries ℚ :=
    PowerSeries.mk fun k => Polynomial.aeval (1 / 2 : ℚ) ((1 / (k ! : ℚ)) • Polynomial.bernoulli k)
  have hB0 : B0 * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
    bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hG12 : G12 * (PowerSeries.exp ℚ - 1) =
      PowerSeries.X * PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) :=
    Polynomial.bernoulli_generating_function (1 / 2 : ℚ)
  have hres : PowerSeries.rescale (1 / 2 : ℚ) B0 *
      (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) - 1) =
      PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X := by
    have := congrArg (PowerSeries.rescale (1 / 2 : ℚ)) hB0
    simpa [PowerSeries.rescale_X] using this
  have hexp_sq : PowerSeries.exp ℚ - 1 =
      (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) - 1) *
        (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) + 1) := by
    have h2 : PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) *
        PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ := by
      rw [exp_add_rescale, add_halves, PowerSeries.rescale_one, RingHom.id_apply]
    linear_combination -h2
  have heq : (PowerSeries.C (2 : ℚ) * PowerSeries.rescale (1 / 2 : ℚ) B0 - B0) *
      (PowerSeries.exp ℚ - 1) = G12 * (PowerSeries.exp ℚ - 1) := by
    rw [sub_mul, hB0, hG12, hexp_sq]
    have h2x : PowerSeries.C (2 : ℚ) * (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) =
        PowerSeries.X := by
      rw [← mul_assoc, ← map_mul]
      norm_num
    calc PowerSeries.C (2 : ℚ) * PowerSeries.rescale (1 / 2 : ℚ) B0 *
          ((PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) - 1) *
            (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) + 1)) - PowerSeries.X
        = (PowerSeries.C (2 : ℚ) * (PowerSeries.rescale (1 / 2 : ℚ) B0 *
            (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) - 1))) *
            (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) + 1) - PowerSeries.X := by ring
      _ = PowerSeries.X * (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) + 1) -
            PowerSeries.X := by rw [hres, h2x]
      _ = PowerSeries.X * PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) := by ring
  have hser := mul_right_cancel₀ exp_sub_one_ne_zero heq
  have hc := congrArg (PowerSeries.coeff n) hser
  simp only [B0, bernoulliPowerSeries, G12, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Algebra.algebraMap_self, map_smul,
    Polynomial.coe_aeval_eq_eval, RingHom.id_apply, smul_eq_mul] at hc
  have hne : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc2 := congrArg (· * (n ! : ℚ)) hc.symm
  field_simp [hne] at hc2 ⊢
  linarith [hc2]

private lemma prod_one_add_mod_quartic {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R) (t : R) (ht : t ^ 4 = 0) :
    (6 : R) * ∏ i ∈ s, (1 + t * f i) =
      6 + 6 * t * (∑ i ∈ s, f i) +
      3 * t ^ 2 * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) +
      t ^ 3 * ((∑ i ∈ s, f i) ^ 3 - 3 * (∑ i ∈ s, f i) * (∑ i ∈ s, f i ^ 2) +
        2 * ∑ i ∈ s, f i ^ 3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha, sum_insert ha]
    have hmul : (6 : R) * ((1 + t * f a) * ∏ i ∈ s, (1 + t * f i)) =
        (1 + t * f a) * ((6 : R) * ∏ i ∈ s, (1 + t * f i)) := by ring
    rw [hmul, ih]
    set s1 := ∑ i ∈ s, f i
    set s2 := ∑ i ∈ s, f i ^ 2
    set s3 := ∑ i ∈ s, f i ^ 3
    linear_combination
      (f a * s1 ^ 3 - 3 * f a * s1 * s2 + 2 * f a * s3 +
        t * f a * 0) * ht

private lemma sum_inv_pow_eq_zero_zmod {p m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m)
    (h2m : ¬ p ∣ 2 ^ m - 1) (hp2 : 2 < p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ m = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hfull : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ m = ∑ x : ZMod p, (x⁻¹) ^ m := by
    have hz : (0 : ZMod p)⁻¹ ^ m = 0 := by simp [zero_pow (by omega : m ≠ 0)]
    have hbij : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ m = ∑ x ∈ univ.erase (0 : ZMod p), (x⁻¹) ^ m := by
      refine sum_bij (fun k _ => (k : ZMod p)) (fun k hk => ?_)
        (fun a ha b hb hab => by
          rw [mem_Ico] at ha hb
          have : a % p = b % p := by
            have ha' : ((a : ZMod p)).val = ((b : ZMod p)).val := congrArg ZMod.val hab
            simpa [ZMod.val_natCast] using ha'
          rwa [Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this)
        (fun x hx => by
          rw [mem_erase] at hx
          have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx.1 (by
            have := congrArg (Nat.cast : ℕ → ZMod p) h0
            simpa using this)
          exact ⟨x.val, mem_Ico.mpr ⟨hpos, ZMod.val_lt x⟩, by simp⟩)
        (fun _ _ => rfl)
      rw [mem_Ico] at hk
      rw [mem_erase]
      refine ⟨?_, mem_univ _⟩
      intro hz0
      rw [ZMod.natCast_eq_zero_iff] at hz0
      exact absurd (Nat.le_of_dvd hk.1 hz0) (by omega)
    rw [hbij, ← add_sum_erase univ (fun x : ZMod p => (x⁻¹) ^ m) (mem_univ (0 : ZMod p)), hz, zero_add]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
  let e := Equiv.mulLeft₀ (2 : ZMod p) h2ne
  have hperm : ∑ x : ZMod p, (x⁻¹) ^ m = ∑ x : ZMod p, ((2 * x)⁻¹) ^ m :=
    (Fintype.sum_equiv e (fun x => ((e x)⁻¹) ^ m) (fun x => (x⁻¹) ^ m) (fun _ => rfl)).symm
  have hmul : ∑ x : ZMod p, ((2 * x)⁻¹) ^ m =
      ((2 : ZMod p)⁻¹) ^ m * ∑ x : ZMod p, (x⁻¹) ^ m := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_inv_rev, mul_pow, mul_comm ((2 : ZMod p)⁻¹ ^ m)]
  have hfact : (((2 : ZMod p)⁻¹) ^ m - 1) * ∑ x : ZMod p, (x⁻¹) ^ m = 0 := by
    have h1 := hperm.trans hmul
    linear_combination -h1
  have hne1 : ((2 : ZMod p)⁻¹) ^ m - 1 ≠ 0 := by
    intro h
    have hpow : (2 : ZMod p) ^ m = 1 := by
      have hh : ((2 : ZMod p)⁻¹) ^ m = 1 := sub_eq_zero.mp h
      calc (2 : ZMod p) ^ m = (2 : ZMod p) ^ m * (((2 : ZMod p)⁻¹) ^ m) := by rw [hh, mul_one]
        _ = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ m := by rw [← mul_pow]
        _ = 1 := by rw [mul_inv_cancel₀ h2ne, one_pow]
    have h2dvd : p ∣ 2 ^ m - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h1le : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
    exact h2m h2dvd
  rw [hfull]
  exact (mul_eq_zero.mp hfact).resolve_left hne1

private lemma choose_mod_p_pow_four {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    ((2 * p - 1).choose (p - 1) : ZMod (p ^ 4)) =
      1 - (p : ZMod (p ^ 4)) ^ 2 * ∑ k ∈ Ico 1 p, Ring.inverse (k : ZMod (p ^ 4)) ^ 2 := by
  let R := ZMod (p ^ 4)
  let t : R := (p : R)
  have ht4 : t ^ 4 = 0 := by
    change (p : ZMod (p ^ 4)) ^ 4 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hk_cop : ∀ k ∈ Ico 1 p, k.Coprime (p ^ 4) := by
    intro k hk
    rw [mem_Ico] at hk
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm.pow_right 4
  let u : ℕ → R := fun k => Ring.inverse (k : R)
  have hu : ∀ k ∈ Ico 1 p, (k : R) * u k = 1 := fun k hk => zz03 (hk_cop k hk)
  have hdesc : (2 * p - 1).descFactorial (p - 1) = (p - 1)! * (2 * p - 1).choose (p - 1) :=
    Nat.descFactorial_eq_factorial_mul_choose (2 * p - 1) (p - 1)
  have hdesc_prod : (2 * p - 1).descFactorial (p - 1) = ∏ k ∈ Ico 1 p, (p + k) := by
    rw [Nat.descFactorial_eq_prod_range]
    refine prod_bij (fun i _ => p - 1 - i) (fun i hi => ?_)
      (fun i₁ hi₁ i₂ hi₂ h => by rw [mem_range] at hi₁ hi₂; omega)
      (fun k hk => by rw [mem_Ico] at hk; exact ⟨p - 1 - k, mem_range.mpr (by omega), by omega⟩)
      (fun i hi => by rw [mem_range] at hi; omega)
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  have hfac_prod : (p - 1)! = ∏ k ∈ Ico 1 p, k := by
    have h := Finset.prod_Ico_id_eq_factorial (p - 1)
    rw [show p - 1 + 1 = p by omega] at h
    exact h.symm
  have hD_cop : (p - 1)!.Coprime (p ^ 4) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right 4
    rw [Nat.Prime.dvd_factorial hp]
    omega
  have hprod_eq : (p - 1)! * (2 * p - 1).choose (p - 1) = ∏ k ∈ Ico 1 p, (p + k) := by
    rw [← hdesc, hdesc_prod]
  have hR_eq : ((p - 1)! : R) * ((2 * p - 1).choose (p - 1) : R) =
      ((p - 1)! : R) * ∏ k ∈ Ico 1 p, (1 + t * u k) := by
    have h0 : ((p - 1)! : R) * ((2 * p - 1).choose (p - 1) : R) = ∏ k ∈ Ico 1 p, (t + (k : R)) := by
      have hcast := congrArg (Nat.cast : ℕ → R) hprod_eq
      rw [Nat.cast_mul, Nat.cast_prod (fun k => p + k) (Ico 1 p)] at hcast
      refine hcast.trans (prod_congr rfl fun k _ => ?_)
      push_cast
      rfl
    have hfac_R : ((p - 1)! : R) = ∏ k ∈ Ico 1 p, (k : R) := by
      rw [hfac_prod]
      exact Nat.cast_prod (fun k : ℕ => k) (Ico 1 p)
    rw [h0, hfac_R, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    exact (by rw [mul_add, mul_one, mul_left_comm, hu k hk, mul_one, add_comm] :
      (k : R) * (1 + t * u k) = t + (k : R)).symm
  have hP : ((2 * p - 1).choose (p - 1) : R) = ∏ k ∈ Ico 1 p, (1 + t * u k) := by
    exact (zz04 hD_cop).mul_left_cancel hR_eq
  have h6P : (6 : R) * ((2 * p - 1).choose (p - 1) : R) =
      6 + 6 * t * (∑ i ∈ Ico 1 p, u i) +
      3 * t ^ 2 * ((∑ i ∈ Ico 1 p, u i) ^ 2 - ∑ i ∈ Ico 1 p, u i ^ 2) +
      t ^ 3 * ((∑ i ∈ Ico 1 p, u i) ^ 3 - 3 * (∑ i ∈ Ico 1 p, u i) * (∑ i ∈ Ico 1 p, u i ^ 2) +
        2 * ∑ i ∈ Ico 1 p, u i ^ 3) := by
    rw [hP]
    exact prod_one_add_mod_quartic (Ico 1 p) u t ht4
  set S1 := ∑ k ∈ Ico 1 p, u k
  set S2 := ∑ k ∈ Ico 1 p, u k ^ 2
  set S3 := ∑ k ∈ Ico 1 p, u k ^ 3
  set S4 := ∑ k ∈ Ico 1 p, u k ^ 4
  have hS3_cast : ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) S3 = 0 := by
    letI : Fact p.Prime := ⟨hp⟩
    simp only [S3, map_sum, map_pow, u]
    have hmap : ∀ k ∈ Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R)) =
          (k : ZMod p)⁻¹ := by
      intro k hk
      have hk_ne : (k : ZMod p) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        rw [mem_Ico] at hk
        exact absurd (Nat.le_of_dvd hk.1 hz) (by omega)
      have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p)) (hu k hk)
      simp only [map_mul, map_natCast, map_one] at h1
      calc ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R))
          = (k : ZMod p)⁻¹ * ((k : ZMod p) *
              ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
        _ = (k : ZMod p)⁻¹ := by rw [h1, mul_one]
    rw [sum_congr rfl fun k hk => by rw [hmap k hk]]
    exact sum_inv_pow_eq_zero_zmod hp (by omega)
      (by norm_num; exact Nat.not_dvd_of_pos_of_lt (by omega) hp7) (by omega)
  have hS2_cast : ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) S2 = 0 := by
    letI : Fact p.Prime := ⟨hp⟩
    simp only [S2, map_sum, map_pow, u]
    have hmap : ∀ k ∈ Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R)) =
          (k : ZMod p)⁻¹ := by
      intro k hk
      have hk_ne : (k : ZMod p) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        rw [mem_Ico] at hk
        exact absurd (Nat.le_of_dvd hk.1 hz) (by omega)
      have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p)) (hu k hk)
      simp only [map_mul, map_natCast, map_one] at h1
      calc ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R))
          = (k : ZMod p)⁻¹ * ((k : ZMod p) *
              ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (Ring.inverse (k : R))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
        _ = (k : ZMod p)⁻¹ := by rw [h1, mul_one]
    rw [sum_congr rfl fun k hk => by rw [hmap k hk]]
    exact sum_inv_pow_eq_zero_zmod hp (by omega)
      (by norm_num; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 3 < p)) (by omega)
  have hcast_zero_dvd : ∀ x : R,
      ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) x = 0 → ∃ c : R, x = t * c := by
    intro x hx
    haveI : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
    have hdvd : p ∣ x.val := by
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
      exact hx
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨(c : R), ?_⟩
    have hcast := congrArg (Nat.cast : ℕ → R) hc
    rw [ZMod.natCast_zmod_val, Nat.cast_mul] at hcast
    exact hcast
  have hcast_zero_iff_mul_p3 : ∀ x : R,
      ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) x = 0 → t ^ 3 * x = 0 := by
    intro x hx
    obtain ⟨c, hc⟩ := hcast_zero_dvd x hx
    rw [hc]
    linear_combination c * ht4
  have ht3S3 : t ^ 3 * S3 = 0 := hcast_zero_iff_mul_p3 S3 hS3_cast
  have ht3S2 : t ^ 3 * S2 = 0 := hcast_zero_iff_mul_p3 S2 hS2_cast
  have hS2_dvd : ∃ d : R, S2 = t * d := hcast_zero_dvd S2 hS2_cast
  have hpair : 2 * S1 = -(t * S2 + t ^ 2 * S3 + t ^ 3 * S4) := by
    have h2S1 : 2 * S1 = ∑ k ∈ Ico 1 p, (u k + u (p - k)) := by
      rw [sum_add_distrib, two_mul]
      congr 1
      refine sum_bij (fun k _ => p - k) (fun k hk => ?_)
        (fun a ha b hb h => by rw [mem_Ico] at ha hb; omega)
        (fun k hk => by rw [mem_Ico] at hk; exact ⟨p - k, mem_Ico.mpr (by omega), by omega⟩)
        (fun k hk => by rw [mem_Ico] at hk; rw [Nat.sub_sub_self (by omega)])
      rw [mem_Ico] at hk ⊢; omega
    rw [h2S1]
    have hterm : ∀ k ∈ Ico 1 p,
        u k + u (p - k) = -(t * u k ^ 2 + t ^ 2 * u k ^ 3 + t ^ 3 * u k ^ 4) := by
      intro k hk
      rw [mem_Ico] at hk
      have hpk_mem : p - k ∈ Ico 1 p := mem_Ico.mpr (by omega)
      have hpk_sum : (k : R) + ((p - k : ℕ) : R) = t := by
        have h1 := congrArg (Nat.cast : ℕ → R) (show k + (p - k) = p by omega)
        simpa [Nat.cast_add, t] using h1
      have hsum_u : u k + u (p - k) = t * u k * u (p - k) := by
        calc u k + u (p - k)
            = u k * (((p - k : ℕ) : R) * u (p - k)) +
              u (p - k) * ((k : R) * u k) := by
                rw [hu (p - k) hpk_mem, mul_one, hu k (mem_Ico.mpr hk), mul_one]
          _ = ((p - k : ℕ) : R) * (u k * u (p - k)) + (k : R) * (u k * u (p - k)) := by ring
          _ = ((k : R) + ((p - k : ℕ) : R)) * (u k * u (p - k)) := by ring
          _ = t * u k * u (p - k) := by rw [hpk_sum]; ring
      have hprod_k : (k : R) * ((p - k : ℕ) : R) = t * (k : R) - (k : R) ^ 2 := by
        have hk_eq : ((p - k : ℕ) : R) = t - (k : R) := eq_sub_of_add_eq' hpk_sum
        rw [hk_eq]; ring
      have hid : (t * (k : R) - (k : R) ^ 2) * (u k ^ 2 + t * u k ^ 3 + t ^ 2 * u k ^ 4) =
          -1 + t ^ 3 * u k ^ 3 := by
        have hku : (k : R) * u k = 1 := hu k (mem_Ico.mpr hk)
        calc (t * (k : R) - (k : R) ^ 2) * (u k ^ 2 + t * u k ^ 3 + t ^ 2 * u k ^ 4)
            = t * ((k : R) * u k) * u k + t ^ 2 * ((k : R) * u k) * u k ^ 2 +
              t ^ 3 * ((k : R) * u k) * u k ^ 3 - ((k : R) * u k) ^ 2 -
              t * ((k : R) * u k) ^ 2 * u k - t ^ 2 * ((k : R) * u k) ^ 2 * u k ^ 2 := by ring
          _ = -1 + t ^ 3 * u k ^ 3 := by rw [hku]; ring
      have hid2 := congrArg (· * (t * u k * u (p - k))) hid
      have hlhs : (t * (k : R) - (k : R) ^ 2) * (u k ^ 2 + t * u k ^ 3 + t ^ 2 * u k ^ 4) *
          (t * u k * u (p - k)) = t * u k ^ 2 + t ^ 2 * u k ^ 3 + t ^ 3 * u k ^ 4 := by
        rw [← hprod_k]
        calc ((k : R) * ((p - k : ℕ) : R)) * (u k ^ 2 + t * u k ^ 3 + t ^ 2 * u k ^ 4) *
              (t * u k * u (p - k))
            = (((k : R) * u k) * (((p - k : ℕ) : R) * u (p - k))) *
                (t * (u k ^ 2 + t * u k ^ 3 + t ^ 2 * u k ^ 4)) := by ring
          _ = t * u k ^ 2 + t ^ 2 * u k ^ 3 + t ^ 3 * u k ^ 4 := by
              rw [hu k (mem_Ico.mpr hk), hu (p - k) hpk_mem, mul_one, one_mul]; ring
      have hrhs : (-1 + t ^ 3 * u k ^ 3) * (t * u k * u (p - k)) = -(u k + u (p - k)) := by
        calc (-1 + t ^ 3 * u k ^ 3) * (t * u k * u (p - k))
            = -(t * u k * u (p - k)) + t ^ 4 * u k ^ 4 * u (p - k) := by ring
          _ = -(u k + u (p - k)) := by rw [ht4, hsum_u]; ring
      rw [hlhs, hrhs] at hid2
      linear_combination hid2
    rw [sum_congr rfl hterm]
    simp only [sum_neg_distrib, sum_add_distrib, ← Finset.mul_sum]
    ring
  have hS1_dvd : ∃ c : R, S1 = t ^ 2 * c := by
    obtain ⟨d, hd⟩ := hS2_dvd
    have h2S1_t2 : 2 * S1 = t ^ 2 * (-d - S3 - t * S4) := by
      rw [hpair, hd]
      ring
    have h2_cop : Nat.Coprime 2 (p ^ 4) :=
      ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_right 4
    refine ⟨Ring.inverse (2 : R) * (-d - S3 - t * S4), ?_⟩
    have hinv2 : Ring.inverse (2 : R) * 2 = 1 := by
      rw [mul_comm]; exact zz03 h2_cop
    calc S1 = Ring.inverse (2 : R) * (2 * S1) := by
          rw [← mul_assoc, hinv2, one_mul]
      _ = Ring.inverse (2 : R) * (t ^ 2 * (-d - S3 - t * S4)) := by rw [h2S1_t2]
      _ = t ^ 2 * (Ring.inverse (2 : R) * (-d - S3 - t * S4)) := by ring
  obtain ⟨c, hc⟩ := hS1_dvd
  have hS1_sq : S1 ^ 2 = 0 := by
    rw [hc]
    linear_combination (t ^ 4 * c ^ 2) * 0 + (c ^ 2) * ht4
  have hS1_cu : S1 ^ 3 = 0 := by rw [pow_succ, hS1_sq, zero_mul]
  have ht3_S1_S2 : t ^ 3 * (S1 * S2) = 0 := by
    rw [hc]
    linear_combination (t * c * S2) * ht4
  have h6tS1 : 6 * t * S1 = -3 * t ^ 2 * S2 := by
    have := congrArg (3 * t * ·) hpair
    calc 6 * t * S1 = 3 * t * (2 * S1) := by ring
      _ = 3 * t * -(t * S2 + t ^ 2 * S3 + t ^ 3 * S4) := this
      _ = -3 * t ^ 2 * S2 - 3 * (t ^ 3 * S3) - 3 * (t ^ 4 * S4) := by ring
      _ = -3 * t ^ 2 * S2 := by rw [ht3S3, ht4]; ring
  have h6eq : (6 : R) * ((2 * p - 1).choose (p - 1) : R) = (6 : R) * (1 - t ^ 2 * S2) := by
    rw [h6P, hS1_sq, hS1_cu, h6tS1]
    calc 6 + -3 * t ^ 2 * S2 + 3 * t ^ 2 * (0 - S2) +
          t ^ 3 * (0 - 3 * S1 * S2 + 2 * S3)
        = 6 - 6 * t ^ 2 * S2 - 3 * (t ^ 3 * (S1 * S2)) + 2 * (t ^ 3 * S3) := by ring
      _ = (6 : R) * (1 - t ^ 2 * S2) := by rw [ht3_S1_S2, ht3S3]; ring
  have h6_cop : Nat.Coprime 6 (p ^ 4) := by
    have h6p : Nat.Coprime 6 p := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 6 < p)
    exact h6p.pow_right 4
  exact (zz04 h6_cop).mul_left_cancel h6eq

private lemma zz01 {a b : ℕ} (_ha : 0 < a) (hb0 : 0 < b) (hb1 : b ≠ a)
    (hb2 : b < 2 * a) : ¬ a ∣ b := by
  rintro ⟨t, rfl⟩
  rcases Nat.lt_trichotomy t 1 with ht | rfl | ht
  · have : t = 0 := by omega
    subst this; simp at hb0
  · exact hb1 (by simp)
  · have hle : 2 * a ≤ a * t := by
      rw [mul_comm 2 a]
      exact Nat.mul_le_mul_left a (by omega)
    omega

private lemma sum_pow_mod_p_sq {p m : ℕ} (hp : p.Prime) (hp7 : 7 < p)
    (hm_pos : 0 < m) (hm_lt : m < 2 * p - 2) (hndvd : ¬ (p - 1) ∣ m)
    (hm_gap : m ≠ p - 1 ∧ m ≠ p) (hm_cop : (m + 1).Coprime p) :
    ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ m =
      (p : ZMod (p ^ 2)) * qmod (p ^ 2) (bernoulli m) := by
  have hp2 : 2 < p := by omega
  have hfull : ∑ k ∈ Ico 1 p, (k : ℚ) ^ m = ∑ k ∈ range p, (k : ℚ) ^ m := by
    rw [Finset.sum_range_eq_add_Ico _ hp.pos, Nat.cast_zero, zero_pow hm_pos.ne', zero_add]
  have hfau := sum_range_pow p m
  rw [← hfull] at hfau
  have hm1_cop : (m + 1).Coprime (p ^ 2) := hm_cop.pow_right 2
  have hB_m_den : (bernoulli m).den.Coprime (p ^ 2) :=
    (zz02 hp hp2 m (Or.inr hndvd)).pow_right 2
  have hterm_den : ∀ i ∈ range (m + 1),
      (bernoulli i * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ)).den.Coprime
        (p ^ 2) := by
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases him : i = m
    · subst him
      have heq : bernoulli i * ((i + 1).choose i : ℚ) * (p : ℚ) ^ (i + 1 - i) / (i + 1 : ℚ) =
          bernoulli i * (p : ℚ) := by
        have hi0 : (i + 1 : ℚ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
        push_cast; field_simp
      rw [heq]
      exact zz00 hB_m_den (by simp)
    · by_cases hip : i = p - 1
      · subst hip
        have hexp : 3 ≤ m + 1 - (p - 1) := by have := hm_gap.1; have := hm_gap.2; omega
        have hp_split : (p : ℚ) ^ (m + 1 - (p - 1)) =
            (p : ℚ) ^ 3 * (p : ℚ) ^ (m + 1 - (p - 1) - 3) := by
          rw [← pow_add]; congr 1; omega
        have heq : bernoulli (p - 1) * ((m + 1).choose (p - 1) : ℚ) *
              (p : ℚ) ^ (m + 1 - (p - 1)) / (m + 1 : ℚ) =
            (p : ℚ) ^ 2 * (((p : ℚ) * bernoulli (p - 1)) * ((m + 1).choose (p - 1) : ℚ) *
              (p : ℚ) ^ (m + 1 - (p - 1) - 3) * (1 / (m + 1 : ℚ))) := by
          rw [hp_split]
          ring
        rw [heq]
        have hy_den : (((p : ℚ) * bernoulli (p - 1)) * ((m + 1).choose (p - 1) : ℚ) *
            (p : ℚ) ^ (m + 1 - (p - 1) - 3) * (1 / (m + 1 : ℚ))).den.Coprime p := by
          have h1 := zz05 hp hp2
          have h2 : (((m + 1).choose (p - 1) : ℚ)).den.Coprime p := by simp
          have h2b : ((p : ℚ) ^ (m + 1 - (p - 1) - 3)).den.Coprime p := by
            rw [← Nat.cast_pow, Rat.den_natCast]; exact Nat.coprime_one_left p
          have h3 : (1 / (m + 1 : ℚ)).den.Coprime p := by
            simpa [Nat.cast_add, Nat.cast_one] using den_one_div_coprime hm_cop
          exact zz00 (zz00 (zz00 h1 h2) h2b) h3
        exact (qmod_p_pow_mul (r := 2) hy_den).1
      · have hBi : (bernoulli i).den.Coprime p := by
          refine zz02 hp hp2 i ?_
          rcases eq_or_ne i 0 with rfl | hi0
          · left; rfl
          · right
            exact zz01 (by omega) (Nat.pos_of_ne_zero hi0) hip (by omega)
        have hexp : 2 ≤ m + 1 - i := by omega
        have hp_split : (p : ℚ) ^ (m + 1 - i) = (p : ℚ) ^ 2 * (p : ℚ) ^ (m + 1 - i - 2) := by
          rw [← pow_add]; congr 1; omega
        have heq : bernoulli i * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ) =
            (p : ℚ) ^ 2 * (bernoulli i * ((m + 1).choose i : ℚ) *
              (p : ℚ) ^ (m + 1 - i - 2) * (1 / (m + 1 : ℚ))) := by
          rw [hp_split]
          ring
        rw [heq]
        have hy_den : (bernoulli i * ((m + 1).choose i : ℚ) *
            (p : ℚ) ^ (m + 1 - i - 2) * (1 / (m + 1 : ℚ))).den.Coprime p := by
          have h2 : (((m + 1).choose i : ℚ)).den.Coprime p := by simp
          have h2b : ((p : ℚ) ^ (m + 1 - i - 2)).den.Coprime p := by
            rw [← Nat.cast_pow, Rat.den_natCast]; exact Nat.coprime_one_left p
          have h3 : (1 / (m + 1 : ℚ)).den.Coprime p := by
            simpa [Nat.cast_add, Nat.cast_one] using den_one_div_coprime hm_cop
          exact zz00 (zz00 (zz00 hBi h2) h2b) h3
        exact (qmod_p_pow_mul (r := 2) hy_den).1
  have hl_den : (∑ k ∈ Ico 1 p, (k : ℚ) ^ m).den.Coprime (p ^ 2) := by
    refine den_sum_coprime _ _ fun k _ => by norm_cast; simp
  have hq := congrArg (qmod (p ^ 2)) hfau
  rw [qmod_sum _ _ fun k _ => by norm_cast; simp, qmod_sum _ _ hterm_den] at hq
  have hlhs : ∑ k ∈ Ico 1 p, qmod (p ^ 2) ((k : ℚ) ^ m) =
      ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ m := by
    refine sum_congr rfl fun k _ => ?_
    rw [qmod_pow (by simp), qmod_nat]
  rw [hlhs, Finset.sum_range_succ] at hq
  have hrest_zero : ∑ i ∈ range m,
      qmod (p ^ 2) (bernoulli i * ((m + 1).choose i : ℚ) *
        (p : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < m := mem_range.mp hi
    by_cases hip : i = p - 1
    · subst hip
      have hexp : 3 ≤ m + 1 - (p - 1) := by have := hm_gap.1; have := hm_gap.2; omega
      have hp_split : (p : ℚ) ^ (m + 1 - (p - 1)) =
          (p : ℚ) ^ 3 * (p : ℚ) ^ (m + 1 - (p - 1) - 3) := by
        rw [← pow_add]; congr 1; omega
      have heq : bernoulli (p - 1) * ((m + 1).choose (p - 1) : ℚ) *
            (p : ℚ) ^ (m + 1 - (p - 1)) / (m + 1 : ℚ) =
          (p : ℚ) ^ 2 * (((p : ℚ) * bernoulli (p - 1)) * ((m + 1).choose (p - 1) : ℚ) *
            (p : ℚ) ^ (m + 1 - (p - 1) - 3) * (1 / (m + 1 : ℚ))) := by
        rw [hp_split]; ring
      rw [heq]
      have hy_den : (((p : ℚ) * bernoulli (p - 1)) * ((m + 1).choose (p - 1) : ℚ) *
          (p : ℚ) ^ (m + 1 - (p - 1) - 3) * (1 / (m + 1 : ℚ))).den.Coprime p := by
        have h1 := zz05 hp hp2
        have h2 : (((m + 1).choose (p - 1) : ℚ)).den.Coprime p := by simp
        have h2b : ((p : ℚ) ^ (m + 1 - (p - 1) - 3)).den.Coprime p := by
          rw [← Nat.cast_pow, Rat.den_natCast]; exact Nat.coprime_one_left p
        have h3 : (1 / (m + 1 : ℚ)).den.Coprime p := by
          simpa [Nat.cast_add, Nat.cast_one] using den_one_div_coprime hm_cop
        exact zz00 (zz00 (zz00 h1 h2) h2b) h3
      exact (qmod_p_pow_mul (r := 2) hy_den).2
    · have hBi : (bernoulli i).den.Coprime p := by
        refine zz02 hp hp2 i ?_
        rcases eq_or_ne i 0 with rfl | hi0
        · left; rfl
        · right
          exact zz01 (by omega) (Nat.pos_of_ne_zero hi0) hip (by omega)
      have hp_split : (p : ℚ) ^ (m + 1 - i) = (p : ℚ) ^ 2 * (p : ℚ) ^ (m + 1 - i - 2) := by
        rw [← pow_add]; congr 1; omega
      have heq : bernoulli i * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ) =
          (p : ℚ) ^ 2 * (bernoulli i * ((m + 1).choose i : ℚ) *
            (p : ℚ) ^ (m + 1 - i - 2) * (1 / (m + 1 : ℚ))) := by
        rw [hp_split]; ring
      rw [heq]
      have hy_den : (bernoulli i * ((m + 1).choose i : ℚ) *
          (p : ℚ) ^ (m + 1 - i - 2) * (1 / (m + 1 : ℚ))).den.Coprime p := by
        have h2 : (((m + 1).choose i : ℚ)).den.Coprime p := by simp
        have h2b : ((p : ℚ) ^ (m + 1 - i - 2)).den.Coprime p := by
          rw [← Nat.cast_pow, Rat.den_natCast]; exact Nat.coprime_one_left p
        have h3 : (1 / (m + 1 : ℚ)).den.Coprime p := by
          simpa [Nat.cast_add, Nat.cast_one] using den_one_div_coprime hm_cop
        exact zz00 (zz00 (zz00 hBi h2) h2b) h3
      exact (qmod_p_pow_mul (r := 2) hy_den).2
  have hlast : qmod (p ^ 2)
      (bernoulli m * ((m + 1).choose m : ℚ) * (p : ℚ) ^ (m + 1 - m) / (m + 1 : ℚ)) =
      (p : ZMod (p ^ 2)) * qmod (p ^ 2) (bernoulli m) := by
    have heq : bernoulli m * ((m + 1).choose m : ℚ) * (p : ℚ) ^ (m + 1 - m) / (m + 1 : ℚ) =
        (p : ℚ) * bernoulli m := by
      have hm0 : (m + 1 : ℚ) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
      push_cast; field_simp
    rw [heq, qmod_mul (by simp) hB_m_den, qmod_nat]
  rw [hrest_zero, zero_add, hlast] at hq
  exact hq

private lemma sum_inv_sq_mod_p_sq {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    ∑ k ∈ Ico 1 p, Ring.inverse (k : ZMod (p ^ 2)) ^ 2 =
      (p : ZMod (p ^ 2)) *
        (2 * qmod (p ^ 2) (bernoulli (p - 3)) - qmod (p ^ 2) (bernoulli (2 * p - 4))) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ k ∈ Ico 1 p,
      Ring.inverse (k : ZMod (p ^ 2)) ^ 2 =
        2 * (k : ZMod (p ^ 2)) ^ (p - 3) - (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by
    intro k hk
    rw [mem_Ico] at hk
    have hkc : k.Coprime (p ^ 2) :=
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm).pow_right 2
    have hflt : ((k : ZMod p) ^ (p - 1)) = 1 := by
      refine ZMod.pow_card_sub_one_eq_one ?_
      intro hz
      rw [ZMod.natCast_eq_zero_iff] at hz
      exact absurd (Nat.le_of_dvd hk.1 hz) (by omega)
    have hp_dvd : p ∣ ((k : ZMod (p ^ 2)) ^ (p - 1) - 1).val := by
      have hc : (ZMod.castHom (dvd_pow_self p (by omega : 2 ≠ 0)) (ZMod p))
          ((k : ZMod (p ^ 2)) ^ (p - 1) - 1) = 0 := by
        simp [hflt]
      have hval := congrArg (ZMod.castHom (dvd_pow_self p (by omega : 2 ≠ 0)) (ZMod p))
        (ZMod.natCast_zmod_val ((k : ZMod (p ^ 2)) ^ (p - 1) - 1))
      rw [map_natCast, hc] at hval
      exact (ZMod.natCast_eq_zero_iff _ p).mp hval
    obtain ⟨c, hc⟩ := hp_dvd
    have ht_eq : (k : ZMod (p ^ 2)) ^ (p - 1) - 1 = (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hc
      simpa using this
    have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hsq0 : ((k : ZMod (p ^ 2)) ^ (p - 1) - 1) ^ 2 = 0 := by
      rw [ht_eq]; linear_combination (c : ZMod (p ^ 2)) ^ 2 * hp2_zero
    have hmul := congrArg (· * Ring.inverse (k : ZMod (p ^ 2)) ^ 2) hsq0
    have hku : (k : ZMod (p ^ 2)) * Ring.inverse (k : ZMod (p ^ 2)) = 1 :=
      zz03 hkc
    have hp3 : p - 1 = (p - 3) + 2 := by omega
    have h2p4 : 2 * (p - 1) = (2 * p - 4) + 2 := by omega
    have h1 : (k : ZMod (p ^ 2)) ^ (p - 1) * Ring.inverse (k : ZMod (p ^ 2)) ^ 2 =
        (k : ZMod (p ^ 2)) ^ (p - 3) := by
      rw [hp3, pow_add, mul_assoc, ← mul_pow, hku, one_pow, mul_one]
    have h2 : ((k : ZMod (p ^ 2)) ^ (p - 1)) ^ 2 * Ring.inverse (k : ZMod (p ^ 2)) ^ 2 =
        (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by
      rw [← pow_mul, mul_comm (p - 1) 2, h2p4, pow_add, mul_assoc, ← mul_pow, hku, one_pow, mul_one]
    have hzero : ((k : ZMod (p ^ 2)) ^ (p - 1) - 1) ^ 2 * Ring.inverse (k : ZMod (p ^ 2)) ^ 2 =
        (k : ZMod (p ^ 2)) ^ (2 * p - 4) - 2 * (k : ZMod (p ^ 2)) ^ (p - 3) +
          Ring.inverse (k : ZMod (p ^ 2)) ^ 2 := by
      calc ((k : ZMod (p ^ 2)) ^ (p - 1) - 1) ^ 2 * Ring.inverse (k : ZMod (p ^ 2)) ^ 2
          = ((k : ZMod (p ^ 2)) ^ (p - 1)) ^ 2 * Ring.inverse (k : ZMod (p ^ 2)) ^ 2 -
              2 * ((k : ZMod (p ^ 2)) ^ (p - 1) * Ring.inverse (k : ZMod (p ^ 2)) ^ 2) +
              Ring.inverse (k : ZMod (p ^ 2)) ^ 2 := by ring
        _ = (k : ZMod (p ^ 2)) ^ (2 * p - 4) - 2 * (k : ZMod (p ^ 2)) ^ (p - 3) +
              Ring.inverse (k : ZMod (p ^ 2)) ^ 2 := by rw [h2, h1]
    rw [zero_mul] at hmul
    linear_combination hmul - hzero
  rw [sum_congr rfl hterm, sum_sub_distrib, ← Finset.mul_sum]
  have hs1 := sum_pow_mod_p_sq hp hp7 (m := p - 3) (by omega) (by omega)
    (zz01 (by omega) (by omega) (by omega) (by omega))
    ⟨by omega, by omega⟩
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm)
  have hs2 := sum_pow_mod_p_sq hp hp7 (m := 2 * p - 4) (by omega) (by omega)
    (zz01 (by omega) (by omega) (by omega) (by omega))
    ⟨by omega, by omega⟩
    ((hp.coprime_iff_not_dvd.mpr (fun hd => by
      have hd' : p ∣ 2 * p - 3 := by rwa [show (2 * p - 4) + 1 = 2 * p - 3 by omega] at hd
      have hsub : p ∣ 2 * p - (2 * p - 3) := Nat.dvd_sub (dvd_mul_left p 2) hd'
      have : 2 * p - (2 * p - 3) = 3 := by omega
      rw [this] at hsub
      exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega))).symm)
  rw [hs1, hs2]
  ring

private lemma kummer_congr_p_sub_three {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    (3 : ZMod p) * qmod p (bernoulli (2 * p - 4)) =
      (4 : ZMod p) * qmod p (bernoulli (p - 3)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let q := (p + 1) / 2
  have h2q : 2 * q = p + 1 := by
    have : 2 ∣ p + 1 := by
      rcases hp_odd with ⟨k, rfl⟩
      exact ⟨k + 1, by omega⟩
    exact Nat.mul_div_cancel' this
  have hq_eq : (q : ℚ) = (1 / 2 : ℚ) + (p : ℚ) / 2 := by
    have : (2 : ℚ) * (q : ℚ) = (p : ℚ) + 1 := by exact_mod_cast h2q
    linarith
  have hmod_step : ∀ m : ℕ, 0 < m → m + 1 < 2 * p - 2 → ¬ (p - 1) ∣ (m + 1) →
      m + 1 ≠ p →
      (m + 1 : ZMod p) * ∑ k ∈ range q, (k : ZMod p) ^ m =
        ((2 : ZMod p) * Ring.inverse (2 : ZMod p) ^ (m + 1) - 2) *
          qmod p (bernoulli (m + 1)) := by
    intro m hm_pos hm_lt hndvd hm_ne_p
    have hf := Polynomial.sum_range_pow_eq_bernoulli_sub q m
    rw [hq_eq, bernoulli_eval_add (m + 1) (1 / 2 : ℚ) ((p : ℚ) / 2),
      Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
      Nat.cast_one, one_mul, bernoulli_eval_one_half (m + 1)] at hf
    have h2_cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have h12_den : (1 / 2 : ℚ).den.Coprime p := by
      have : (1 / 2 : ℚ).den = 2 := by norm_num
      rw [this]; exact h2_cop
    have h2_rat_den : (2 : ℚ).den.Coprime p := by norm_num
    have h1_rat_den : (1 : ℚ).den.Coprime p := by norm_num
    have hB_m1_den : (bernoulli (m + 1)).den.Coprime p :=
      zz02 hp hp2 (m + 1) (Or.inr hndvd)
    have hB_half_den : ∀ j : ℕ, j = 0 ∨ ¬ (p - 1) ∣ j →
        ((Polynomial.bernoulli j).eval (1 / 2 : ℚ)).den.Coprime p := by
      intro j hj
      rw [bernoulli_eval_one_half]
      have h_pow : (2 * (1 / 2 : ℚ) ^ j - 1).den.Coprime p := by
        have hp1 := zz06 h12_den j
        have hp2' := zz00 h2_rat_den hp1
        exact den_sub_coprime hp2' h1_rat_den
      exact zz00 h_pow (zz02 hp hp2 j hj)
    have htail_den : ∀ j ∈ range (m + 1),
        (((m + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
          ((p : ℚ) / 2) ^ (m + 1 - j)).den.Coprime p := by
      intro j hj
      have hj_lt : j < m + 1 := mem_range.mp hj
      by_cases hjp : j = p - 1
      · subst hjp
        have hexp : 2 ≤ m + 1 - (p - 1) := by omega
        have hp_split : (p : ℚ) ^ (m + 1 - (p - 1)) =
            (p : ℚ) ^ 2 * (p : ℚ) ^ (m + 1 - (p - 1) - 2) := by
          rw [← pow_add]; congr 1; omega
        have hp_half : ((p : ℚ) / 2) ^ (m + 1 - (p - 1)) =
            (p : ℚ) ^ (m + 1 - (p - 1)) * (1 / 2 : ℚ) ^ (m + 1 - (p - 1)) := by ring
        have heq : ((m + 1).choose (p - 1) : ℚ) * (Polynomial.bernoulli (p - 1)).eval (1 / 2 : ℚ) *
              ((p : ℚ) / 2) ^ (m + 1 - (p - 1)) =
            (p : ℚ) * (((m + 1).choose (p - 1) : ℚ) *
              (2 * (1 / 2 : ℚ) ^ (p - 1) - 1) * ((p : ℚ) * bernoulli (p - 1)) *
              (1 / 2 : ℚ) ^ (m + 1 - (p - 1)) * (p : ℚ) ^ (m + 1 - (p - 1) - 2)) := by
          rw [bernoulli_eval_one_half, hp_half, hp_split]
          ring
        rw [heq]
        have hy_den : (((m + 1).choose (p - 1) : ℚ) *
            (2 * (1 / 2 : ℚ) ^ (p - 1) - 1) * ((p : ℚ) * bernoulli (p - 1)) *
            (1 / 2 : ℚ) ^ (m + 1 - (p - 1)) * (p : ℚ) ^ (m + 1 - (p - 1) - 2)).den.Coprime p := by
          have ha : (2 * (1 / 2 : ℚ) ^ (p - 1) - 1).den.Coprime p :=
            den_sub_coprime (zz00 h2_rat_den (zz06 h12_den (p - 1))) h1_rat_den
          have hb := zz05 hp hp2
          have hc := zz06 h12_den (m + 1 - (p - 1))
          have h1 : (((m + 1).choose (p - 1) : ℚ)).den.Coprime p := by
            rw [Rat.den_natCast]; exact Nat.coprime_one_left p
          have h2 : ((p : ℚ) ^ (m + 1 - (p - 1) - 2)).den.Coprime p := by
            rw [← Nat.cast_pow, Rat.den_natCast]; exact Nat.coprime_one_left p
          exact zz00 (zz00 (zz00 (zz00 h1 ha) hb) hc) h2
        simpa only [pow_one] using (qmod_p_pow_mul (r := 1) hy_den).1
      · have h2p2 : j < 2 * (p - 1) := by omega
        have hBj := hB_half_den j (by
          rcases eq_or_ne j 0 with rfl | hj0
          · left; rfl
          · right
            exact zz01 (by omega) (Nat.pos_of_ne_zero hj0) hjp h2p2)
        have hp_split : (p : ℚ) ^ (m + 1 - j) = (p : ℚ) * (p : ℚ) ^ (m + 1 - j - 1) := by
          conv_lhs => rw [show m + 1 - j = (m + 1 - j - 1) + 1 by omega, pow_succ']
        have hp_half : ((p : ℚ) / 2) ^ (m + 1 - j) =
            (p : ℚ) ^ (m + 1 - j) * (1 / 2 : ℚ) ^ (m + 1 - j) := by ring
        have heq : ((m + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
              ((p : ℚ) / 2) ^ (m + 1 - j) =
            (p : ℚ) * (((m + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
              (1 / 2 : ℚ) ^ (m + 1 - j) * (p : ℚ) ^ (m + 1 - j - 1)) := by
          rw [hp_half, hp_split]; ring
        rw [heq]
        have hy_den : (((m + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
            (1 / 2 : ℚ) ^ (m + 1 - j) * (p : ℚ) ^ (m + 1 - j - 1)).den.Coprime p := by
          have h1 : (((m + 1).choose j : ℚ)).den.Coprime p := by
            rw [Rat.den_natCast]; exact Nat.coprime_one_left p
          have hc := zz06 h12_den (m + 1 - j)
          have h2 : ((p : ℚ) ^ (m + 1 - j - 1)).den.Coprime p := by
            rw [← Nat.cast_pow, Rat.den_natCast]; exact Nat.coprime_one_left p
          exact zz00 (zz00 (zz00 h1 hBj) hc) h2
        simpa only [pow_one] using (qmod_p_pow_mul (r := 1) hy_den).1
    have hq_congr := congrArg (qmod p) hf
    have hl_den1 : ((m + 1 : ℚ)).den.Coprime p := by
      have : (m : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [this, Rat.den_natCast]; exact Nat.coprime_one_left p
    have hl_den2 : (∑ k ∈ range q, (k : ℚ) ^ m).den.Coprime p :=
      den_sum_coprime _ _ fun k _ => by
        rw [← Nat.cast_pow, Rat.den_natCast]; exact Nat.coprime_one_left p
    have hmain_den : ((2 * (1 / 2 : ℚ) ^ (m + 1) - 1) * bernoulli (m + 1)).den.Coprime p := by
      have h_p := zz06 h12_den (m + 1)
      have h_p2 := zz00 h2_rat_den h_p
      have h_sub := den_sub_coprime h_p2 h1_rat_den
      exact zz00 h_sub hB_m1_den
    have hsum_tail_den := den_sum_coprime _ _ htail_den
    rw [qmod_mul hl_den1 hl_den2, qmod_sum _ _ fun k _ => by
        rw [← Nat.cast_pow, Rat.den_natCast]; exact Nat.coprime_one_left p,
      qmod_sub (den_add_coprime hsum_tail_den hmain_den) hB_m1_den,
      qmod_add hsum_tail_den hmain_den, qmod_sum _ _ htail_den] at hq_congr
    have htail_zero : ∑ j ∈ range (m + 1),
        qmod p (((m + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
          ((p : ℚ) / 2) ^ (m + 1 - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < m + 1 := mem_range.mp hj
      by_cases hjp : j = p - 1
      · subst hjp
        have hexp : 2 ≤ m + 1 - (p - 1) := by omega
        have hp_split : (p : ℚ) ^ (m + 1 - (p - 1)) =
            (p : ℚ) ^ 2 * (p : ℚ) ^ (m + 1 - (p - 1) - 2) := by
          rw [← pow_add]; congr 1; omega
        have hp_half : ((p : ℚ) / 2) ^ (m + 1 - (p - 1)) =
            (p : ℚ) ^ (m + 1 - (p - 1)) * (1 / 2 : ℚ) ^ (m + 1 - (p - 1)) := by ring
        have heq : ((m + 1).choose (p - 1) : ℚ) * (Polynomial.bernoulli (p - 1)).eval (1 / 2 : ℚ) *
              ((p : ℚ) / 2) ^ (m + 1 - (p - 1)) =
            (p : ℚ) * (((m + 1).choose (p - 1) : ℚ) *
              (2 * (1 / 2 : ℚ) ^ (p - 1) - 1) * ((p : ℚ) * bernoulli (p - 1)) *
              (1 / 2 : ℚ) ^ (m + 1 - (p - 1)) * (p : ℚ) ^ (m + 1 - (p - 1) - 2)) := by
          rw [bernoulli_eval_one_half, hp_half, hp_split]; ring
        rw [heq]
        have hy_den : (((m + 1).choose (p - 1) : ℚ) *
            (2 * (1 / 2 : ℚ) ^ (p - 1) - 1) * ((p : ℚ) * bernoulli (p - 1)) *
            (1 / 2 : ℚ) ^ (m + 1 - (p - 1)) * (p : ℚ) ^ (m + 1 - (p - 1) - 2)).den.Coprime p := by
          have ha : (2 * (1 / 2 : ℚ) ^ (p - 1) - 1).den.Coprime p :=
            den_sub_coprime (zz00 h2_rat_den (zz06 h12_den (p - 1))) h1_rat_den
          have hb := zz05 hp hp2
          have hc := zz06 h12_den (m + 1 - (p - 1))
          have h1 : (((m + 1).choose (p - 1) : ℚ)).den.Coprime p := by
            rw [Rat.den_natCast]; exact Nat.coprime_one_left p
          have h2 : ((p : ℚ) ^ (m + 1 - (p - 1) - 2)).den.Coprime p := by
            rw [← Nat.cast_pow, Rat.den_natCast]; exact Nat.coprime_one_left p
          exact zz00 (zz00 (zz00 (zz00 h1 ha) hb) hc) h2
        rw [qmod_mul (by rw [Rat.den_natCast]; exact Nat.coprime_one_left p) hy_den,
          qmod_nat, ZMod.natCast_self, zero_mul]
      · have h2p2 : j < 2 * (p - 1) := by omega
        have hBj := hB_half_den j (by
          rcases eq_or_ne j 0 with rfl | hj0
          · left; rfl
          · right
            exact zz01 (by omega) (Nat.pos_of_ne_zero hj0) hjp h2p2)
        have hp_split : (p : ℚ) ^ (m + 1 - j) = (p : ℚ) * (p : ℚ) ^ (m + 1 - j - 1) := by
          conv_lhs => rw [show m + 1 - j = (m + 1 - j - 1) + 1 by omega, pow_succ']
        have hp_half : ((p : ℚ) / 2) ^ (m + 1 - j) =
            (p : ℚ) ^ (m + 1 - j) * (1 / 2 : ℚ) ^ (m + 1 - j) := by ring
        have heq : ((m + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
              ((p : ℚ) / 2) ^ (m + 1 - j) =
            (p : ℚ) * (((m + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
              (1 / 2 : ℚ) ^ (m + 1 - j) * (p : ℚ) ^ (m + 1 - j - 1)) := by
          rw [hp_half, hp_split]; ring
        rw [heq]
        have hy_den : (((m + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
            (1 / 2 : ℚ) ^ (m + 1 - j) * (p : ℚ) ^ (m + 1 - j - 1)).den.Coprime p := by
          have h1 : (((m + 1).choose j : ℚ)).den.Coprime p := by
            rw [Rat.den_natCast]; exact Nat.coprime_one_left p
          have hc := zz06 h12_den (m + 1 - j)
          have h2 : ((p : ℚ) ^ (m + 1 - j - 1)).den.Coprime p := by
            rw [← Nat.cast_pow, Rat.den_natCast]; exact Nat.coprime_one_left p
          exact zz00 (zz00 (zz00 h1 hBj) hc) h2
        rw [qmod_mul (by rw [Rat.den_natCast]; exact Nat.coprime_one_left p) hy_den,
          qmod_nat, ZMod.natCast_self, zero_mul]
    have hq12 : qmod p (1 / 2 : ℚ) = Ring.inverse (2 : ZMod p) := by
      simpa using qmod_eq_div (a := 1) h2_cop h12_den (by norm_num)
    have hq2_val : qmod p (2 : ℚ) = (2 : ZMod p) := by simpa using qmod_nat p 2
    have hmain_q : qmod p ((2 * (1 / 2 : ℚ) ^ (m + 1) - 1) * bernoulli (m + 1)) =
        (2 * Ring.inverse (2 : ZMod p) ^ (m + 1) - 1) * qmod p (bernoulli (m + 1)) := by
      have h_p := zz06 h12_den (m + 1)
      have h_p2 := zz00 h2_rat_den h_p
      rw [qmod_mul (den_sub_coprime h_p2 h1_rat_den) hB_m1_den,
        qmod_sub h_p2 h1_rat_den, qmod_mul h2_rat_den h_p,
        qmod_pow h12_den, hq12, hq2_val, qmod_one]
    rw [htail_zero, zero_add, hmain_q] at hq_congr
    have hpow_l : ∑ k ∈ range q, qmod p ((k : ℚ) ^ m) = ∑ k ∈ range q, (k : ZMod p) ^ m := by
      refine sum_congr rfl fun k _ => ?_
      rw [qmod_pow (by simp), qmod_nat]
    have hm1_l : qmod p ((m : ℚ) + 1) = (m : ZMod p) + 1 := by
      rw [show (m : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) by push_cast; rfl, qmod_nat]
      push_cast; rfl
    rw [hm1_l, hpow_l] at hq_congr
    rw [hq_congr]
    ring
  have h1 := hmod_step (p - 4) (by omega) (by omega)
    (zz01 (by omega) (by omega) (by omega) (by omega)) (by omega)
  have h2 := hmod_step (2 * p - 5) (by omega) (by omega)
    (zz01 (by omega) (by omega) (by omega) (by omega)) (by omega)
  have hp_sub1_4 : p - 4 + 1 = p - 3 := by omega
  have h2p_sub1_5 : 2 * p - 5 + 1 = 2 * p - 4 := by omega
  rw [hp_sub1_4] at h1
  rw [h2p_sub1_5] at h2
  have hpow_sum : ∑ k ∈ range q, (k : ZMod p) ^ (2 * p - 5) =
      ∑ k ∈ range q, (k : ZMod p) ^ (p - 4) := by
    refine sum_congr rfl fun k _ => ?_
    by_cases hkz : (k : ZMod p) = 0
    · rw [hkz, zero_pow (by omega), zero_pow (by omega)]
    · have hflt := ZMod.pow_card_sub_one_eq_one hkz
      have hrw : 2 * p - 5 = (p - 1) + (p - 4) := by omega
      rw [hrw, pow_add, hflt, one_mul]
  have h2_cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hz
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at hz
    exact absurd (Nat.le_of_dvd (by omega) hz) (by omega)
  have h2_inv_flt : Ring.inverse (2 : ZMod p) ^ (p - 1) = 1 := by
    rw [Ring.inverse_eq_inv, ZMod.pow_card_sub_one_eq_one (inv_ne_zero h2ne)]
  have h2p4_eq : Ring.inverse (2 : ZMod p) ^ (2 * p - 4) =
      Ring.inverse (2 : ZMod p) ^ (p - 3) := by
    have hrw : 2 * p - 4 = (p - 1) + (p - 3) := by omega
    rw [hrw, pow_add, h2_inv_flt, one_mul]
  have hcoeff6 : (2 : ZMod p) * Ring.inverse (2 : ZMod p) ^ (p - 3) - 2 = 6 := by
    have hinv_eq : Ring.inverse (2 : ZMod p) ^ (p - 3) = (2 : ZMod p) ^ 2 := by
      have hmul2 : (2 : ZMod p) ^ (p - 3) * Ring.inverse (2 : ZMod p) ^ (p - 3) = 1 := by
        rw [← mul_pow, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num,
          zz03 h2_cop, one_pow]
      have hp1 : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
      have hrw : p - 1 = (p - 3) + 2 := by omega
      rw [hrw, pow_add] at hp1
      calc Ring.inverse (2 : ZMod p) ^ (p - 3)
          = (2 : ZMod p) ^ (p - 3) * (2 : ZMod p) ^ 2 * Ring.inverse (2 : ZMod p) ^ (p - 3) := by
            rw [hp1, one_mul]
        _ = ((2 : ZMod p) ^ (p - 3) * Ring.inverse (2 : ZMod p) ^ (p - 3)) * (2 : ZMod p) ^ 2 := by
            ring
        _ = (2 : ZMod p) ^ 2 := by rw [hmul2, one_mul]
    rw [hinv_eq]
    norm_num
  rw [h2p4_eq, hcoeff6] at h2
  rw [hcoeff6] at h1
  have hm1_a : ((p - 4 : ℕ) : ZMod p) + 1 = -3 := by
    have : (p - 4 : ℕ) + 4 = p := by omega
    have h := congrArg (Nat.cast : ℕ → ZMod p) this
    push_cast at h
    rw [ZMod.natCast_self] at h
    linear_combination h
  have hm1_b : ((2 * p - 5 : ℕ) : ZMod p) + 1 = -4 := by
    have : (2 * p - 5 : ℕ) + 5 = 2 * p := by omega
    have h := congrArg (Nat.cast : ℕ → ZMod p) this
    push_cast at h
    rw [ZMod.natCast_self, mul_zero] at h
    linear_combination h
  rw [hm1_a] at h1
  rw [hm1_b, hpow_sum] at h2
  set S := ∑ k ∈ range q, (k : ZMod p) ^ (p - 4)
  have hrel : (6 : ZMod p) * (3 * qmod p (bernoulli (2 * p - 4)) - 4 * qmod p (bernoulli (p - 3))) = 0 := by
    calc (6 : ZMod p) * (3 * qmod p (bernoulli (2 * p - 4)) - 4 * qmod p (bernoulli (p - 3)))
        = 3 * (6 * qmod p (bernoulli (2 * p - 4))) - 4 * (6 * qmod p (bernoulli (p - 3))) := by ring
      _ = 3 * (-4 * S) - 4 * (-3 * S) := by rw [← h2, ← h1]
      _ = 0 := by ring
  have h6ne : (6 : ZMod p) ≠ 0 := by
    intro hz
    rw [show (6 : ZMod p) = ((6 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at hz
    exact absurd (Nat.le_of_dvd (by omega) hz) (by omega)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left h6ne)

end Helpers

theorem nw_wolst_bern (p : ℕ) : (p > 7 ∧ p.Prime ∧ (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 4]) ↔
    (p > 7) ∧ Nat.Prime p ∧ ↑p ∣ (bernoulli' (p - 3)).num := by
  constructor
  · rintro ⟨hp7, hp, hcong⟩
    refine ⟨hp7, hp, ?_⟩
    letI : Fact p.Prime := ⟨hp⟩
    have hp2 : 2 < p := by omega
    have hR : ((2 * p - 1).choose (p - 1) : ZMod (p ^ 4)) = 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 4)) hcong
      simpa [Nat.ModEq, ZMod.natCast_eq_natCast_iff] using this
    rw [choose_mod_p_pow_four hp hp7] at hR
    have hp2S2 : (p : ZMod (p ^ 4)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, Ring.inverse (k : ZMod (p ^ 4)) ^ 2 = 0 := by
      linear_combination -hR
    have hcast2 :
        ZMod.castHom (show p ^ 2 ∣ p ^ 4 from ⟨p ^ 2, by ring⟩) (ZMod (p ^ 2))
          (∑ k ∈ Finset.Ico 1 p, Ring.inverse (k : ZMod (p ^ 4)) ^ 2) =
        ∑ k ∈ Finset.Ico 1 p, Ring.inverse (k : ZMod (p ^ 2)) ^ 2 := by
      simp only [map_sum, map_pow]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hkc4 : k.Coprime (p ^ 4) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm).pow_right 4
      have hkc2 : k.Coprime (p ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm).pow_right 2
      have h1 := congrArg (ZMod.castHom (show p ^ 2 ∣ p ^ 4 from ⟨p ^ 2, by ring⟩) (ZMod (p ^ 2)))
        (zz03 hkc4)
      simp only [map_mul, map_natCast, map_one] at h1
      congr 1
      exact (zz04 hkc2).mul_left_cancel (h1.trans (zz03 hkc2).symm)
    have hp2_dvd_S2 : p ^ 2 ∣ (∑ k ∈ Finset.Ico 1 p, Ring.inverse (k : ZMod (p ^ 4)) ^ 2).val := by
      set S2 := ∑ k ∈ Finset.Ico 1 p, Ring.inverse (k : ZMod (p ^ 4)) ^ 2
      have hp4_pos : 0 < p ^ 4 := pow_pos hp.pos 4
      letI : NeZero (p ^ 4) := ⟨hp4_pos.ne'⟩
      have hp2_lt : p ^ 2 < p ^ 4 := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt
        nlinarith
      have hmul_val : (p ^ 2 * S2.val) % p ^ 4 = 0 := by
        have h := congrArg ZMod.val hp2S2
        rw [ZMod.val_mul, ← Nat.cast_pow, ZMod.val_natCast_of_lt hp2_lt, ZMod.val_zero] at h
        exact h
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmul_val
      have hd : p ^ 4 ∣ p ^ 2 * S2.val := ⟨q, hq⟩
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp (by rwa [show p ^ 2 * p ^ 2 = p ^ 4 by ring])
    have hS2_p2_zero : ∑ k ∈ Finset.Ico 1 p, Ring.inverse (k : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [← hcast2]
      have : ((∑ k ∈ Finset.Ico 1 p, Ring.inverse (k : ZMod (p ^ 4)) ^ 2).val : ZMod (p ^ 2)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr hp2_dvd_S2
      rw [ZMod.castHom_apply, ← this]
      simp
    rw [sum_inv_sq_mod_p_sq hp hp7] at hS2_p2_zero
    have hp_dvd_diff : p ∣ (2 * qmod (p ^ 2) (bernoulli (p - 3)) - qmod (p ^ 2) (bernoulli (2 * p - 4))).val := by
      set D := 2 * qmod (p ^ 2) (bernoulli (p - 3)) - qmod (p ^ 2) (bernoulli (2 * p - 4))
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      letI : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
      have hp_lt : p < p ^ 2 := by nlinarith
      have hmul_val : (p * D.val) % p ^ 2 = 0 := by
        have h := congrArg ZMod.val hS2_p2_zero
        rw [ZMod.val_mul, ZMod.val_natCast_of_lt hp_lt, ZMod.val_zero] at h
        exact h
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmul_val
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (by rw [show p * p = p ^ 2 by ring]; exact ⟨q, hq⟩)
    have hD_p : (2 * qmod p (bernoulli (p - 3)) - qmod p (bernoulli (2 * p - 4))) = 0 := by
      have hB1 : (bernoulli (p - 3)).den.Coprime (p ^ 2) :=
        (zz02 hp hp2 (p - 3) (Or.inr
          (zz01 (by omega) (by omega) (by omega) (by omega)))).pow_right 2
      have hB2 : (bernoulli (2 * p - 4)).den.Coprime (p ^ 2) :=
        (zz02 hp hp2 (2 * p - 4) (Or.inr
          (zz01 (by omega) (by omega) (by omega) (by omega)))).pow_right 2
      have hdvd_p : p ∣ p ^ 2 := ⟨p, by ring⟩
      have hcast := congrArg (ZMod.castHom hdvd_p (ZMod p))
        (show 2 * qmod (p ^ 2) (bernoulli (p - 3)) - qmod (p ^ 2) (bernoulli (2 * p - 4)) =
          ((2 * qmod (p ^ 2) (bernoulli (p - 3)) - qmod (p ^ 2) (bernoulli (2 * p - 4))).val : ZMod (p ^ 2)) by
          simp)
      have hzero : (ZMod.castHom hdvd_p (ZMod p))
          ((2 * qmod (p ^ 2) (bernoulli (p - 3)) - qmod (p ^ 2) (bernoulli (2 * p - 4))).val : ZMod (p ^ 2)) = 0 := by
        simpa [ZMod.castHom_apply] using (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_diff
      rw [hzero, map_sub, map_mul, map_ofNat, qmod_cast hdvd_p hB1, qmod_cast hdvd_p hB2] at hcast
      exact hcast
    have h2B : (2 : ZMod p) * qmod p (bernoulli (p - 3)) = 0 := by
      have hk := kummer_congr_p_sub_three hp hp7
      have heq : qmod p (bernoulli (2 * p - 4)) = 2 * qmod p (bernoulli (p - 3)) := (sub_eq_zero.mp hD_p).symm
      rw [heq] at hk
      linear_combination hk
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro hz
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at hz
      exact absurd (Nat.le_of_dvd (by omega) hz) (by omega)
    have hBp : qmod p (bernoulli (p - 3)) = 0 := (mul_eq_zero.mp h2B).resolve_left h2ne
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)] at hBp
    exact (qmod_zero_iff hp (by
      rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
      exact zz02 hp hp2 (p - 3) (Or.inr
        (zz01 (by omega) (by omega) (by omega) (by omega))))).mp hBp
  · rintro ⟨hp7, hp, hdvd⟩
    refine ⟨hp7, hp, ?_⟩
    letI : Fact p.Prime := ⟨hp⟩
    have hp2 : 2 < p := by omega
    have hBp_den : (bernoulli (p - 3)).den.Coprime p :=
      zz02 hp hp2 (p - 3) (Or.inr
        (zz01 (by omega) (by omega) (by omega) (by omega)))
    have hBp : qmod p (bernoulli (p - 3)) = 0 := by
      rw [qmod_zero_iff hp hBp_den, bernoulli_eq_bernoulli'_of_ne_one (by omega)]
      exact hdvd
    have hk := kummer_congr_p_sub_three hp hp7
    rw [hBp, mul_zero] at hk
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro hz
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at hz
      exact absurd (Nat.le_of_dvd (by omega) hz) (by omega)
    have hB2p : qmod p (bernoulli (2 * p - 4)) = 0 := (mul_eq_zero.mp hk).resolve_left h3ne
    have hD_p : (2 * qmod p (bernoulli (p - 3)) - qmod p (bernoulli (2 * p - 4))) = 0 := by
      rw [hBp, hB2p]; ring
    have hdvd_p : p ∣ p ^ 2 := ⟨p, by ring⟩
    have hB1 : (bernoulli (p - 3)).den.Coprime (p ^ 2) := hBp_den.pow_right 2
    have hB2 : (bernoulli (2 * p - 4)).den.Coprime (p ^ 2) :=
      (zz02 hp hp2 (2 * p - 4) (Or.inr
        (zz01 (by omega) (by omega) (by omega) (by omega)))).pow_right 2
    set D := 2 * qmod (p ^ 2) (bernoulli (p - 3)) - qmod (p ^ 2) (bernoulli (2 * p - 4))
    have hD_cast : (D.val : ZMod p) = 0 := by
      have := congrArg (ZMod.castHom hdvd_p (ZMod p)) (show D = (D.val : ZMod (p ^ 2)) by simp)
      rw [map_sub, map_mul, map_ofNat, qmod_cast hdvd_p hB1, qmod_cast hdvd_p hB2, hD_p] at this
      simpa [ZMod.castHom_apply] using this.symm
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff D.val p).mp hD_cast
    have hD_eq : D = (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hc
      simpa using this
    have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hS2_p2 : ∑ k ∈ Finset.Ico 1 p, Ring.inverse (k : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [sum_inv_sq_mod_p_sq hp hp7]
      change (p : ZMod (p ^ 2)) * D = 0
      rw [hD_eq]
      linear_combination (c : ZMod (p ^ 2)) * hp2_zero
    have hcast2 :
        ZMod.castHom (show p ^ 2 ∣ p ^ 4 from ⟨p ^ 2, by ring⟩) (ZMod (p ^ 2))
          (∑ k ∈ Finset.Ico 1 p, Ring.inverse (k : ZMod (p ^ 4)) ^ 2) = 0 := by
      rw [← hS2_p2]
      simp only [map_sum, map_pow]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hkc4 : k.Coprime (p ^ 4) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm).pow_right 4
      have hkc2 : k.Coprime (p ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm).pow_right 2
      have h1 := congrArg (ZMod.castHom (show p ^ 2 ∣ p ^ 4 from ⟨p ^ 2, by ring⟩) (ZMod (p ^ 2)))
        (zz03 hkc4)
      simp only [map_mul, map_natCast, map_one] at h1
      congr 1
      exact (zz04 hkc2).mul_left_cancel (h1.trans (zz03 hkc2).symm)
    set S2 := ∑ k ∈ Finset.Ico 1 p, Ring.inverse (k : ZMod (p ^ 4)) ^ 2
    have hdvd_S2 : p ^ 2 ∣ S2.val := by
      have : (S2.val : ZMod (p ^ 2)) = 0 := by simpa [ZMod.castHom_apply] using hcast2
      exact (ZMod.natCast_eq_zero_iff S2.val (p ^ 2)).mp this
    obtain ⟨d, hd⟩ := hdvd_S2
    have hS2_eq : S2 = (p : ZMod (p ^ 4)) ^ 2 * (d : ZMod (p ^ 4)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 4)) hd
      simpa [Nat.cast_pow] using this
    have hp4_zero : (p : ZMod (p ^ 4)) ^ 4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hR : ((2 * p - 1).choose (p - 1) : ZMod (p ^ 4)) = 1 := by
      rw [choose_mod_p_pow_four hp hp7]
      change 1 - (p : ZMod (p ^ 4)) ^ 2 * S2 = 1
      rw [hS2_eq]
      linear_combination -(d : ZMod (p ^ 4)) * hp4_zero
    have hval := congrArg ZMod.val hR
    letI : NeZero (p ^ 4) := ⟨(pow_pos hp.pos 4).ne'⟩
    rw [ZMod.val_natCast, ← Nat.cast_one (R := ZMod (p ^ 4)), ZMod.val_natCast] at hval
    exact hval

end WBPart

theorem OMA.solution : type_of% @OMA.S_mo_85383.main := by
  refine (NonWolstenholme.infinite_nonWolstenholme.diff (Set.finite_Iic 7)).mono ?_
  rintro p ⟨⟨hp, hW⟩, h7⟩
  simp only [Set.mem_Iic, not_le] at h7
  refine ⟨hp, ?_⟩
  rintro ⟨-, hc⟩
  apply hW
  obtain ⟨-, -, hd⟩ := (nw_wolst_bern p).1 ⟨h7, hp, hc⟩
  unfold NonWolstenholme.IsW
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  exact hd
