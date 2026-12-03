import OMAStatements.S_burdzy_synchronous_coupling_exterior_of_disc
import Mathlib
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Synchronous reflection outside a closed disc. Credit: @pmaster -/

section

/- RegulatorGronwall -/

open MeasureTheory Set Filter
open scoped Topology
open scoped NNReal

namespace ExteriorDisc

/-- A continuous clock of mass at most n/4 can amplify the initial
energy by at most 2^n under the indicated integral comparison. -/
theorem regulator_gronwall {T : ℝ≥0} {f B : ℝ≥0 → ℝ}
    (hf : ContinuousOn f (Iic T)) (hB : ContinuousOn B (Iic T))
    (hmono : Monotone B) (hn : ∀ x ≤ T, 0 ≤ f x)
    (hstep : ∀ a t : ℝ≥0, a ≤ t → t ≤ T → ∀ M : ℝ,
      (∀ x ∈ Icc a t, f x ≤ M) → f t ≤ f a + 2 * (B t - B a) * M)
    (n : ℕ) {a t : ℝ≥0} (hat : a ≤ t) (ht : t ≤ T)
    (hmass : B t - B a ≤ (n : ℝ) / 4) : f t ≤ (2 : ℝ)^n * f a := by
  have short : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T → B v - B u ≤ 1/4 →
      f v ≤ 2 * f u := by
    intro u v huv hv hm
    have hsub : Icc u v ⊆ Iic T := fun x hx => hx.2.trans hv
    obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) (hf.mono hsub)
    have hwT := hw.2.trans hv
    have h := hstep u w hw.1 hwT (f w) (fun x hx => hmax ⟨hx.1, hx.2.trans hw.2⟩)
    have hcoef : 2 * (B w - B u) ≤ 1/2 := by linarith [hmono hw.2]
    have hprod := mul_le_mul_of_nonneg_right hcoef (hn w hwT)
    have hvw : f v ≤ f w := hmax (right_mem_Icc.mpr huv)
    linarith
  induction n generalizing a t with
  | zero =>
    rw [pow_zero, one_mul]
    obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hat)
      (hf.mono (show Icc a t ⊆ Iic T from fun x hx => hx.2.trans ht))
    have h := hstep a t hat ht (f w) (fun x hx => hmax hx)
    have hb : B t - B a = 0 := by
      simp at hmass
      linarith [hmono hat]
    simpa [hb] using h
  | succ n ih =>
    by_cases small : B t - B a ≤ (n : ℝ) / 4
    · have h := ih hat ht small
      rw [pow_succ]
      nlinarith [mul_nonneg (show 0 ≤ (2 : ℝ)^n by positivity) (hn a (hat.trans ht))]
    · have hy : B a + (n : ℝ)/4 ∈ Icc (B a) (B t) := by
        constructor
        · have : 0 ≤ (n : ℝ) := by positivity
          linarith
        · linarith
      obtain ⟨u, hu, huB⟩ := intermediate_value_Icc hat
        (hB.mono (show Icc a t ⊆ Iic T from fun x hx => hx.2.trans ht)) hy
      have h1 := ih hu.1 (hu.2.trans ht) (by linarith [huB])
      have h2 := short hu.2 ht (by push_cast at hmass; linarith [huB])
      rw [pow_succ]
      linarith

/-- Atomlessness gives a continuous cumulative mass on nonnegative time. -/
theorem continuous_regulator_clock (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    [NullSingletonClass μ] : Continuous (fun t : ℝ≥0 => μ.real (Iic t)) := by
  let g := fun (t : ℝ≥0) => (Iic t).indicator (fun _ : ℝ≥0 => (1 : ℝ))
  have hg (t : ℝ≥0) : (∫ x, g t x ∂μ) = μ.real (Iic t) := by
    simp [g, integral_indicator measurableSet_Iic]
  simp_rw [← hg]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall (fun u => aestronglyMeasurable_const.indicator measurableSet_Iic)
  · exact Eventually.of_forall (fun u => ae_of_all _ (fun x => by
      by_cases h : x ≤ u <;> simp [g,h]))
  · exact integrable_const _
  · filter_upwards [μ.ae_ne t] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · apply tendsto_const_nhds.congr'
      filter_upwards [Ioi_mem_nhds h] with u hu
      change x < u at hu
      simp [g,h.le,hu.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [Iio_mem_nhds h] with u hu
      change u < x at hu
      simp [g,not_le.mpr h,not_le.mpr hu]

/-- Gronwall's bound for a finite atomless boundary measure. -/
theorem regulator_integral_gronwall {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    [NullSingletonClass μ] {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : ContinuousOn f (Iic T)) (hn : ∀ x ≤ T, 0 ≤ f x)
    (hstep : ∀ a t : ℝ≥0, a ≤ t → t ≤ T →
      f t ≤ f a + 2 * ∫ x in Ioc a t, f x ∂μ)
    (n : ℕ) {a t : ℝ≥0} (hat : a ≤ t) (ht : t ≤ T)
    (hmass : μ.real (Ioc a t) ≤ (n : ℝ)/4) : f t ≤ (2 : ℝ)^n * f a := by
  have hdiff (u v : ℝ≥0) (huv : u ≤ v) :
      μ.real (Ioc u v) = μ.real (Iic v) - μ.real (Iic u) := by
    rw [← measureReal_sdiff (Iic_subset_Iic.mpr huv) measurableSet_Iic]
    congr 1
    ext x
    simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]
    tauto
  apply regulator_gronwall hf (continuous_regulator_clock μ).continuousOn
    (fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)) hn _ n hat ht
    (by rwa [← hdiff a t hat])
  intro u v huv hv M hM
  have hi : IntegrableOn f (Ioc u v) μ :=
    ((hf.mono (show Icc u v ⊆ Iic T from fun x hx => hx.2.trans hv)).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hbound := setIntegral_mono_on hi (integrable_const M).integrableOn measurableSet_Ioc
    (fun x hx => hM x ⟨hx.1.le,hx.2⟩)
  rw [setIntegral_const, smul_eq_mul, hdiff u v huv] at hbound
  linarith [hstep u v huv hv]

end ExteriorDisc

end

section

/- StieltjesEnergy -/

open MeasureTheory Set
open scoped NNReal InnerProductSpace

namespace ExteriorDisc

/-- Fubini splits an integral over the two possible time orders. Atomlessness
allows both triangular integrals to include their common diagonal. -/
theorem integral_time_order {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ]
    {F : ℝ≥0 × ℝ≥0 → ℝ} (hF : Integrable F (μ.prod ν)) :
    (∫ p, F p ∂(μ.prod ν)) =
      (∫ x, ∫ y in Iic x, F (x,y) ∂ν ∂μ) + (∫ y, ∫ x in Iic y, F (x,y) ∂μ ∂ν) := by
  let A : Set (ℝ≥0 × ℝ≥0) := {p | p.2 ≤ p.1}
  have hA : MeasurableSet A := measurableSet_le measurable_snd measurable_fst
  have heq : F = fun p => A.indicator F p + Aᶜ.indicator F p := by
    funext p
    by_cases hp : p ∈ A <;> simp [hp]
  have h1 (x : ℝ≥0) : (fun y => A.indicator F (x,y)) = (Iic x).indicator (fun y => F (x,y)) := by
    funext y
    by_cases hy : y ≤ x <;> simp [A, hy]
  have h2 (y : ℝ≥0) : (fun x => Aᶜ.indicator F (x,y)) = (Iio y).indicator (fun x => F (x,y)) := by
    funext x
    by_cases hx : y ≤ x <;> simp [A, hx, lt_of_not_ge, not_lt_of_ge]
  calc
    _ = ∫ p, A.indicator F p + Aᶜ.indicator F p ∂(μ.prod ν) := congrArg _ heq
    _ = (∫ p, A.indicator F p ∂(μ.prod ν)) + ∫ p, Aᶜ.indicator F p ∂(μ.prod ν) :=
      integral_add (hF.indicator hA) (hF.indicator hA.compl)
    _ = _ := by
      rw [integral_prod _ (hF.indicator hA), integral_prod_symm _ (hF.indicator hA.compl)]
      simp_rw [h1, h2, integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iio,
        integral_Iic_eq_integral_Iio (μ := μ)]

/-- Integration by parts for indefinite atomless vector measures. It applies
to the two singular boundary regulators without any time density hypothesis. -/
theorem stieltjes_inner_product {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] {u v : ℝ≥0 → ℂ} (hu : Integrable u μ) (hv : Integrable v ν)
    (mu : Measurable u) (mv : Measurable v) :
    ⟪∫ x, u x ∂μ, ∫ y, v y ∂ν⟫_ℝ =
      (∫ x, ⟪u x, ∫ y in Iic x, v y ∂ν⟫_ℝ ∂μ) +
      (∫ y, ⟪v y, ∫ x in Iic y, u x ∂μ⟫_ℝ ∂ν) := by
  let F (p : ℝ≥0 × ℝ≥0) := ⟪u p.1, v p.2⟫_ℝ
  have hm : Measurable F := by unfold F; fun_prop
  have hi : Integrable F (μ.prod ν) := (hu.norm.mul_prod hv.norm).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => norm_inner_le_norm _ _)
  have htot : (∫ p, F p ∂(μ.prod ν)) = ⟪∫ x, u x ∂μ, ∫ y, v y ∂ν⟫_ℝ := by
    rw [integral_prod _ hi]
    calc
      _ = ∫ x, ⟪∫ y, v y ∂ν, u x⟫_ℝ ∂μ := by
        apply integral_congr_ae <| ae_of_all _ fun x => ?_
        change (∫ y, ⟪u x, v y⟫_ℝ ∂ν) = _
        exact (integral_inner (𝕜 := ℝ) hv (u x)).trans (real_inner_comm _ _)
      _ = ⟪∫ y, v y ∂ν, ∫ x, u x ∂μ⟫_ℝ := integral_inner hu _
      _ = _ := real_inner_comm _ _
  rw [← htot, integral_time_order hi]
  congr 1
  · apply integral_congr_ae <| ae_of_all _ fun x => ?_
    change (∫ y in Iic x, ⟪u x,v y⟫_ℝ ∂ν) = _
    exact integral_inner (𝕜 := ℝ) hv.integrableOn (u x)
  · apply integral_congr_ae <| ae_of_all _ fun y => ?_
    simp only [F, real_inner_comm (v y)]
    exact integral_inner hu.integrableOn _

end ExteriorDisc

end

section

/- RegulatorEnergy -/

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace ExteriorDisc

private theorem integrable_inner_history {μ ν : Measure ℝ≥0}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {u v : ℝ≥0 → ℂ}
    (hu : Integrable u μ) (hv : Integrable v ν) (mu : Measurable u) (mv : Measurable v) :
    Integrable (fun x => ⟪u x, ∫ y in Iic x, v y ∂ν⟫_ℝ) μ := by
  let F (p : ℝ≥0 × ℝ≥0) := ⟪u p.1, v p.2⟫_ℝ
  let A : Set (ℝ≥0 × ℝ≥0) := {p | p.2 ≤ p.1}
  have ha : MeasurableSet A := measurableSet_le measurable_snd measurable_fst
  have hm : Measurable F := by unfold F; fun_prop
  have hi : Integrable F (μ.prod ν) := (hu.norm.mul_prod hv.norm).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => norm_inner_le_norm _ _)
  refine (hi.indicator ha).integral_prod_left.congr (ae_of_all _ fun x => ?_)
  have heq : (fun y => A.indicator F (x,y)) = (Iic x).indicator (fun y => ⟪u x,v y⟫_ℝ) := by
    funext y
    by_cases hy : y ≤ x <;> simp [A,F,hy]
  change (∫ y, A.indicator F (x,y) ∂ν) = _
  rw [heq, integral_indicator measurableSet_Iic]
  exact integral_inner (𝕜 := ℝ) hv.integrableOn _

/-- Exact energy identity for the signed difference of two atomless regulators. -/
theorem signed_regulator_energy {μ ν : Measure ℝ≥0}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    {u v : ℝ≥0 → ℂ} (hu : Integrable u μ) (hv : Integrable v ν)
    (mu : Measurable u) (mv : Measurable v) :
    let Q := fun t => (∫ s in Iic t, u s ∂μ) - ∫ s in Iic t, v s ∂ν
    ‖(∫ s, u s ∂μ) - ∫ s, v s ∂ν‖^2 =
      2*((∫ t, ⟪u t,Q t⟫_ℝ ∂μ) - ∫ t, ⟪v t,Q t⟫_ℝ ∂ν) := by
  dsimp only
  simp_rw [inner_sub_right]
  rw [integral_sub (integrable_inner_history hu hu mu mu) (integrable_inner_history hu hv mu mv),
    integral_sub (integrable_inner_history hv hu mv mu) (integrable_inner_history hv hv mv mv)]
  have h1 := stieltjes_inner_product hu hu mu mu
  have h2 := stieltjes_inner_product hv hv mv mv
  have h3 := stieltjes_inner_product hu hv mu mv
  rw [real_inner_self_eq_norm_sq] at h1 h2
  rw [norm_sub_sq_real]
  linarith

/-- In the exterior of the unit disc the normal only contributes a quadratic
separation term and an error controlled by the distance between the two drivers. -/
theorem regulator_normal_bound {p p' q e : ℂ} {η : ℝ}
    (hp : ‖p‖ = 1) (hp' : 1 ≤ ‖p'‖) (hd : p-p' = q+e) (he : ‖e‖ ≤ η) :
    2*⟪p,q⟫_ℝ ≤ 2*‖q‖^2 + 2*η^2 + 2*η := by
  have hnorm : ‖p-p'‖^2 = ‖p‖^2 - 2*⟪p,p'⟫_ℝ + ‖p'‖^2 := norm_sub_sq_real _ _
  have hins : 2*⟪p,p-p'⟫_ℝ ≤ ‖p-p'‖^2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hp]
    rw [hp] at hnorm
    nlinarith [sq_nonneg (‖p'‖-1)]
  have herr : -⟪p,e⟫_ℝ ≤ η :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm p e).trans (by simpa [hp] using he))
  have hsum := (norm_add_le q e).trans (add_le_add (le_refl ‖q‖) he)
  have hsq := pow_le_pow_left₀ (norm_nonneg (q+e)) hsum 2
  rw [hd,inner_add_right] at hins
  nlinarith [sq_nonneg (‖q‖ - η)]

end ExteriorDisc

end

section

/- RegulatorStability -/

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace ExteriorDisc

/-- Quadratic energy up to a specified time, for two atomless regulators. -/
theorem regulator_energy_to {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {u v Q : ℝ≥0 → ℂ}
    (hu : Integrable u μ) (hv : Integrable v ν) (mu : Measurable u) (mv : Measurable v)
    (hQ : ∀ x, Q x = (∫ s in Iic x, u s ∂μ) - ∫ s in Iic x, v s ∂ν) (t : ℝ≥0) :
    ‖Q t‖^2 = 2 * ((∫ x in Iic t, ⟪u x,Q x⟫_ℝ ∂μ) - ∫ x in Iic t, ⟪v x,Q x⟫_ℝ ∂ν) := by
  let F := fun x => (∫ y in Iic x, u y ∂μ.restrict (Iic t)) -
    ∫ y in Iic x, v y ∂ν.restrict (Iic t)
  have heq : Set.EqOn F Q (Iic t) := by
    intro x hx
    change x ≤ t at hx
    simp [F, min_eq_left hx, hQ x]
  have H := signed_regulator_energy (μ := μ.restrict (Iic t)) (ν := ν.restrict (Iic t))
    hu.integrableOn hv.integrableOn mu mv
  change ‖(∫ s in Iic t, u s ∂μ) - ∫ s in Iic t, v s ∂ν‖^2 =
    2 * ((∫ x in Iic t, ⟪u x,F x⟫_ℝ ∂μ) - ∫ x in Iic t, ⟪v x,F x⟫_ℝ ∂ν) at H
  rw [← hQ t] at H
  rw [H]
  congr 2
  · apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    exact congrArg (fun z => ⟪u x,z⟫_ℝ) (heq hx)
  · apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    exact congrArg (fun z => ⟪v x,z⟫_ℝ) (heq hx)

private theorem compact_integrable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (h : Continuous f) :
    IntegrableOn f (Iic t) μ ∧ IntegrableOn f (Ioc s t) μ := by
  have hc : IntegrableOn f (Icc 0 t) μ := h.continuousOn.integrableOn_compact isCompact_Icc
  have hi : IntegrableOn f (Iic t) μ := hc.mono_set (fun x hx => ⟨bot_le,hx⟩)
  exact ⟨hi,hi.mono_set (fun _ hx => hx.2)⟩

private theorem clock_integral_diff {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    {f : ℝ≥0 → ℝ} (hf : Continuous f) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ x in Ioc s t, f x ∂μ) = (∫ x in Iic t, f x ∂μ) - ∫ x in Iic s, f x ∂μ := by
  have he : Ioc s t = Iic t \ Iic s := by
    ext x
    simp [and_comm]
  rw [he]
  exact setIntegral_sdiff measurableSet_Iic (compact_integrable (s := s) hf).1
    (Iic_subset_Iic.mpr hst)

/-- The signed boundary energy on an arbitrary time interval. -/
theorem regulator_energy_increment {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {u v Q : ℝ≥0 → ℂ}
    (hu : Integrable u μ) (hv : Integrable v ν)
    (cu : Continuous u) (cv : Continuous v) (cQ : Continuous Q)
    (hQ : ∀ x, Q x = (∫ s in Iic x, u s ∂μ) - ∫ s in Iic x, v s ∂ν)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ‖Q t‖^2 - ‖Q s‖^2 =
      2 * ((∫ x in Ioc s t, ⟪u x,Q x⟫_ℝ ∂μ) - ∫ x in Ioc s t, ⟪v x,Q x⟫_ℝ ∂ν) := by
  rw [clock_integral_diff (cu.inner cQ) hst, clock_integral_diff (cv.inner cQ) hst,
    regulator_energy_to hu hv cu.measurable cv.measurable hQ t,
    regulator_energy_to hu hv cu.measurable cv.measurable hQ s]
  ring

/-- For exterior unit-circle reflection, changing the driver by at most η
changes the signed regulator by a quantity tending to zero uniformly on every
class with bounded total boundary mass. -/
theorem regulator_stability_energy {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {u v Q : ℝ≥0 → ℂ}
    (hu : Integrable u μ) (hv : Integrable v ν)
    (cu : Continuous u) (cv : Continuous v) (cQ : Continuous Q)
    (hQ : ∀ x, Q x = (∫ s in Iic x, u s ∂μ) - ∫ s in Iic x, v s ∂ν)
    (hmu : ∀ᵐ x ∂μ, ‖u x‖ = 1) (hnu : ∀ᵐ x ∂ν, ‖v x‖ = 1)
    {T : ℝ≥0} (heu : ∀ x ≤ T, 1 ≤ ‖u x‖) (hev : ∀ x ≤ T, 1 ≤ ‖v x‖)
    {η : ℝ} (hη : 0 ≤ η) (herr : ∀ x ≤ T, ‖u x - v x - Q x‖ ≤ η)
    (n : ℕ) {t : ℝ≥0} (ht : t ≤ T) (hK : (μ+ν).real (Ioc 0 t) ≤ (n : ℝ)/4) :
    ‖Q t‖^2 + η^2 + η ≤ (2 : ℝ)^n * (η^2 + η) := by
  let F := fun x => ‖Q x‖^2 + η^2 + η
  have cF : Continuous F := ((cQ.norm.pow 2).add continuous_const).add continuous_const
  have hF0 : F 0 = η^2 + η := by
    have hz : Iic (0 : ℝ≥0) = {0} := by ext x; simp
    simp [F, hQ 0, hz]
  rw [← hF0]
  let : NullSingletonClass (μ+ν) := ⟨fun x => by simp⟩
  apply regulator_integral_gronwall cF.continuousOn (fun x _ => by dsimp [F]; positivity) _ n
    bot_le ht hK
  intro a b hab hb
  have h1 : (∫ x in Ioc a b, ⟪u x,Q x⟫_ℝ ∂μ) ≤ ∫ x in Ioc a b, F x ∂μ := by
    apply setIntegral_mono_on_ae (compact_integrable (cu.inner cQ)).2
      (compact_integrable cF).2 measurableSet_Ioc
    filter_upwards [hmu] with x hx hxI
    have h := regulator_normal_bound hx (hev x (hxI.2.trans hb))
      (show u x - v x = Q x + (u x - v x - Q x) by abel) (herr x (hxI.2.trans hb))
    change ⟪u x, Q x⟫_ℝ ≤ ‖Q x‖^2 + η^2 + η
    linarith
  have h2 : (∫ x in Ioc a b, -⟪v x,Q x⟫_ℝ ∂ν) ≤ ∫ x in Ioc a b, F x ∂ν := by
    apply setIntegral_mono_on_ae (compact_integrable (cv.inner cQ).neg).2
      (compact_integrable cF).2 measurableSet_Ioc
    filter_upwards [hnu] with x hx hxI
    have h := regulator_normal_bound hx (heu x (hxI.2.trans hb))
      (show v x - u x = -Q x + -(u x - v x - Q x) by abel)
      (show ‖-(u x-v x-Q x)‖ ≤ η by rw [norm_neg]; exact herr x (hxI.2.trans hb))
    simp only [inner_neg_right, norm_neg] at h
    change -⟪v x, Q x⟫_ℝ ≤ ‖Q x‖^2 + η^2 + η
    linarith
  rw [integral_neg] at h2
  have hE := regulator_energy_increment hu hv cu cv cQ hQ hab
  rw [Measure.restrict_add, integral_add_measure (compact_integrable cF).2 (compact_integrable cF).2]
  dsimp only [F] at *
  linarith

end ExteriorDisc

end

section

/- ReflectionHistory -/

open MeasureTheory Set
open scoped NNReal Topology

namespace ExteriorDisc

abbrev DiscHistory (T : ℝ≥0) := C(Icc (0 : ℝ≥0) T, ℂ)

/-- Extend a finite history constantly after its last time. -/
noncomputable def pathAt {T : ℝ≥0} (w : DiscHistory T) (s : ℝ≥0) : ℂ :=
  w ⟨min s T, bot_le, min_le_right _ _⟩

theorem continuous_pathAt {T : ℝ≥0} (w : DiscHistory T) : Continuous (pathAt w) := by
  apply w.continuous.comp
  fun_prop

@[simp] theorem pathAt_on {T : ℝ≥0} (w : DiscHistory T) (x : Icc (0 : ℝ≥0) T) :
    pathAt w x = w x := by
  unfold pathAt
  congr 1
  exact Subtype.ext (min_eq_left x.property.2)

/-- A unit exterior-disc reflection on a finite history, with at most K units
of boundary mass. The same driving path can be used with any starting point. -/
def UnitResponse {T : ℝ≥0} (z : ℂ) (K : ℕ) (w p : DiscHistory T) : Prop :=
  (∀ x, 1 ≤ ‖p x‖) ∧ ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ NullSingletonClass μ ∧
    μ.real univ ≤ (K : ℝ) ∧ (∀ᵐ s ∂μ, ‖pathAt p s‖ = 1) ∧
    ∀ s, pathAt p s = z + pathAt w s + ∫ x in Iic s, pathAt p x ∂μ

theorem unitResponse_mono {T : ℝ≥0} {z : ℂ} {K L : ℕ} {w p : DiscHistory T}
    (h : UnitResponse z K w p) (hKL : K ≤ L) : UnitResponse z L w p := by
  obtain ⟨he,μ,hf,hn,hb,hs,hr⟩ := h
  exact ⟨he,μ,hf,hn,hb.trans (by exact_mod_cast hKL),hs,hr⟩

/-- A uniform continuity estimate in the two sup distances. -/
theorem unitResponse_dist {T : ℝ≥0} {z : ℂ} {K : ℕ} {w w' p p' : DiscHistory T}
    (h : UnitResponse z K w p) (h' : UnitResponse z K w' p') :
    dist p p' ≤ dist w w' +
      Real.sqrt ((2 : ℝ)^(8*K) * ((dist w w')^2 + dist w w')) := by
  obtain ⟨pe,μ,hfm,hnm,hKm,hum,hem⟩ := h
  obtain ⟨pe',ν,hfn,hnn,hKn,hvn,hen⟩ := h'
  let := hfm
  let := hfn
  let := hnm
  let := hnn
  let η := dist w w'
  have he : 0 ≤ η := dist_nonneg
  let Q := fun s => pathAt p s - pathAt p' s - (pathAt w s - pathAt w' s)
  have cQ : Continuous Q := ((continuous_pathAt p).sub (continuous_pathAt p')).sub
    ((continuous_pathAt w).sub (continuous_pathAt w'))
  have hQ (s) : Q s = (∫ x in Iic s, pathAt p x ∂μ) - ∫ x in Iic s, pathAt p' x ∂ν := by
    dsimp [Q]
    rw [hem s, hen s]
    abel
  have intp : Integrable (pathAt p) μ :=
    (integrable_const (1 : ℝ)).mono' (continuous_pathAt p).aestronglyMeasurable
      (hum.mono (fun _ hx => le_of_eq hx))
  have intp' : Integrable (pathAt p') ν :=
    (integrable_const (1 : ℝ)).mono' (continuous_pathAt p').aestronglyMeasurable
      (hvn.mono (fun _ hx => le_of_eq hx))
  have hd (s : ℝ≥0) : ‖pathAt w s - pathAt w' s‖ ≤ η := by
    simpa only [pathAt, η, dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := w) (g := w')
      (⟨min s T, bot_le, min_le_right _ _⟩ : Icc (0 : ℝ≥0) T)
  apply (ContinuousMap.dist_le (by positivity)).2
  intro x
  let s : ℝ≥0 := x
  have hmass : (μ+ν).real (Ioc 0 s) ≤ ((8*K : ℕ) : ℝ)/4 := by
    have h := measureReal_mono (μ := μ+ν) (Set.subset_univ (Ioc 0 s))
    have hsum : (μ+ν).real univ = μ.real univ + ν.real univ := by
      simp [Measure.real, ENNReal.toReal_add, measure_ne_top]
    rw [hsum] at h
    push_cast
    linarith
  have hE := regulator_stability_energy intp intp' (continuous_pathAt p) (continuous_pathAt p')
    cQ hQ hum hvn (T := T) (fun y _ => pe _) (fun y _ => pe' _) he
    (fun y _ => by simpa [Q] using hd y) (8*K) (t := s) x.property.2 hmass
  have hs : ‖Q s‖ ≤ Real.sqrt ((2 : ℝ)^(8*K)*(η^2+η)) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    nlinarith [sq_nonneg η]
  have hsum : pathAt p s - pathAt p' s = Q s + (pathAt w s - pathAt w' s) := by
    dsimp only [Q]; abel
  have hnorm := (norm_add_le (Q s) (pathAt w s - pathAt w' s)).trans (add_le_add hs (hd s))
  rw [← hsum] at hnorm
  simpa only [s, pathAt_on, η, dist_eq_norm, add_comm] using hnorm

/-- Responses to the same driving path coincide, even when their two given
mass bounds differ. -/
theorem unitResponse_unique {T : ℝ≥0} {z : ℂ} {K L : ℕ} {w p p' : DiscHistory T}
    (h : UnitResponse z K w p) (h' : UnitResponse z L w p') : p = p' := by
  have he := unitResponse_dist (unitResponse_mono h (le_max_left K L))
    (unitResponse_mono h' (le_max_right K L))
  simpa using he

noncomputable def responsePath {T : ℝ≥0} (z : ℂ) (w : DiscHistory T) : DiscHistory T :=
  open scoped Classical in
  if h : ∃ p, ∃ K, UnitResponse z K w p then h.choose else 0

theorem responsePath_eq {T : ℝ≥0} {z : ℂ} {w p : DiscHistory T} {K : ℕ}
    (h : UnitResponse z K w p) : responsePath z w = p := by
  have he : ∃ q, ∃ L, UnitResponse z L w q := ⟨p,K,h⟩
  rw [responsePath,dif_pos he]
  obtain ⟨L,hL⟩ := he.choose_spec
  exact unitResponse_unique hL h

def driverClass {T : ℝ≥0} (z : ℂ) (K : ℕ) : Set (DiscHistory T) :=
  {w | ∃ p, UnitResponse z K w p}

theorem driverClass_mono {T : ℝ≥0} (z : ℂ) : Monotone (driverClass (T := T) z) := by
  intro K L h w hw
  obtain ⟨p,hp⟩ := hw
  exact ⟨p,unitResponse_mono hp h⟩

theorem continuousOn_responsePath {T : ℝ≥0} (z : ℂ) (K : ℕ) :
    ContinuousOn (responsePath (T := T) z) (driverClass z K) := by
  rw [Metric.continuousOn_iff]
  intro w hw ε hε
  let φ := fun r : ℝ => r + Real.sqrt ((2 : ℝ)^(8*K)*(r^2+r))
  have hc : Continuous φ := by unfold φ; fun_prop
  have hzero : φ 0 = 0 := by simp [φ]
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨δ,hδ,?_⟩
  intro w' hw' hd
  obtain ⟨p,hp⟩ := hw
  obtain ⟨p',hp'⟩ := hw'
  have hb : dist p' p ≤ φ (dist w' w) := unitResponse_dist hp' hp
  have hd' : dist (dist w' w) 0 < δ := by simpa using hd
  have hsmall := hnear hd'
  rw [hzero, Real.dist_eq, sub_zero] at hsmall
  rw [responsePath_eq hp, responsePath_eq hp']
  exact hb.trans_lt ((le_abs_self _).trans_lt hsmall)

end ExteriorDisc

end

section

/- NormalizeResponse -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ExteriorDisc

open OMA.S_burdzy_synchronous_coupling_exterior_of_disc

/-- A reflected path on the original disc gives a unit-disc response on every
finite interval. The regulator is restricted before the histories are extended
constantly past their endpoint. -/
theorem unitResponse_of_reflects_on {c start : ℂ} {r : ℝ} (hr : 0 < r)
    {W X : ℝ≥0 → ℂ} (hX : Reflects c r start W X) {T : ℝ≥0}
    {w p : DiscHistory T}
    (hw : ∀ t, w t = W t / (r : ℂ))
    (hp : ∀ t, p t = (X t - c) / (r : ℂ)) :
    ∃ K : ℕ, UnitResponse ((start - c) / (r : ℂ)) K w p := by
  obtain ⟨_, _, hOutside, ν, hPoint, hFinite, hCircle, hEq⟩ := hX
  let μ : Measure ℝ≥0 := ENNReal.ofReal (1 / r) • ν.restrict (Iic T)
  have intervals (t : ℝ≥0) : Icc (0 : ℝ≥0) t = Iic t := by
    ext x
    simp
  have hf : IsFiniteMeasure μ := by
    constructor
    change ((ENNReal.ofReal (1 / r)) • ν.restrict (Iic T)) univ < ∞
    rw [Measure.smul_apply, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (intervals T ▸ hFinite T)
  have hn : NullSingletonClass μ := by
    constructor
    intro t
    change (ENNReal.ofReal (1 / r) • ν.restrict (Iic T)) {t} = 0
    rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton t)]
    simp [measure_mono_null inter_subset_left (hPoint t)]
  have normScaled (z : ℂ) : ‖z / (r : ℂ)‖ = ‖z‖ / r := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have pAt (s : ℝ≥0) : pathAt p s = (X (min s T) - c) / (r : ℂ) :=
    hp ⟨min s T, bot_le, min_le_right _ _⟩
  have wAt (s : ℝ≥0) : pathAt w s = W (min s T) / (r : ℂ) :=
    hw ⟨min s T, bot_le, min_le_right _ _⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (μ.real univ)
  refine ⟨K, ?_, μ, hf, hn, hK, ?_, ?_⟩
  · intro t
    rw [hp, normScaled]
    exact (one_le_div hr).mpr (hOutside t)
  · apply Measure.ae_smul_measure (μ := ν.restrict (Iic T)) _ _
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [hCircle] with x hx hxt
    rw [pAt, min_eq_left hxt, normScaled, hx, div_self hr.ne']
  · intro s
    let F := fun x : ℝ≥0 => (X x - c) / (r : ℂ)
    have onInterval : EqOn (pathAt p) F (Iic (min s T)) := by
      intro x hx
      exact (pAt x).trans (by rw [min_eq_left (hx.trans (min_le_right s T))])
    have scaledIntegral : (∫ x in Iic s, pathAt p x ∂μ) =
        ((r : ℂ)⁻¹) * ∫ x in Iic (min s T), F x ∂ν := by
      dsimp only [μ]
      rw [Measure.restrict_smul, integral_smul_measure,
        Measure.restrict_restrict measurableSet_Iic, Iic_inter_Iic]
      rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
      change ((1 / r : ℝ) : ℂ) * (∫ x in Iic (min s T), pathAt p x ∂ν) = _
      rw [setIntegral_congr_fun measurableSet_Iic onInterval]
      simp
    rw [pAt, wAt, scaledIntegral]
    have h := hEq (min s T)
    rw [intervals] at h
    change X (min s T) = start + W (min s T) + ∫ x in Iic (min s T), F x ∂ν at h
    calc
      _ = ((start + W (min s T) + ∫ x in Iic (min s T), F x ∂ν) - c) / (r : ℂ) :=
        congrArg (fun z : ℂ => (z - c) / (r : ℂ)) h
      _ = _ := by ring

/-- Almost every path gives simultaneous responses at both starting points and
all finite horizons, using the same normalized driving history. -/
theorem ae_unitResponses_of_reflects {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : ℝ≥0 → Ω → ℝ} {X Y : ℝ≥0 → Ω → ℂ} {c x y : ℂ} {r : ℝ}
    (hr : 0 < r) (hU : IsBrownianReal U P) (hV : IsBrownianReal V P)
    (hXY : ∀ᵐ ω ∂P, let d := fun t => Complex.mk (U t ω) (V t ω)
      Reflects c r x d (X · ω) ∧ Reflects c r y d (Y · ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ (w p q : DiscHistory T) (K L : ℕ),
      UnitResponse ((x - c) / (r : ℂ)) K w p ∧
      UnitResponse ((y - c) / (r : ℂ)) L w q ∧
      (∀ t, w t = Complex.mk (U t ω) (V t ω) / (r : ℂ)) ∧
      (∀ t, p t = (X t ω - c) / (r : ℂ)) ∧
      (∀ t, q t = (Y t ω - c) / (r : ℂ)) := by
  filter_upwards [hXY, hU.cont, hV.cont] with ω hω hu hv
  intro T
  let d := fun t => Complex.mk (U t ω) (V t ω)
  obtain ⟨hx, hy⟩ := hω
  have hd : Continuous d := by
    dsimp [d]
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  have hcx := hx.1
  have hcy := hy.1
  let w : DiscHistory T := ⟨fun t => d t / (r : ℂ), by fun_prop⟩
  let p : DiscHistory T := ⟨fun t => (X t ω - c) / (r : ℂ), by fun_prop⟩
  let q : DiscHistory T := ⟨fun t => (Y t ω - c) / (r : ℂ), by fun_prop⟩
  obtain ⟨K, hK⟩ := unitResponse_of_reflects_on hr hx (w := w) (p := p)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨L, hL⟩ := unitResponse_of_reflects_on hr hy (w := w) (p := q)
    (fun _ => rfl) (fun _ => rfl)
  exact ⟨w, p, q, K, L, hK, hL, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end ExteriorDisc

end

section

/- DriverHistory -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace ExteriorDisc

private theorem measurePreserving_shuffle
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (MeasurePreserving.id a).prod
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc b c d))
  have hswap : MeasurePreserving Prod.swap (b.prod c) (c.prod b) := Measure.measurePreserving_swap
  have h3 := (MeasurePreserving.id a).prod (hswap.prod (MeasurePreserving.id d))
  have h4 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h5 := MeasurePreserving.symm _ (measurePreserving_prodAssoc a c (b.prod d))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Two independent experiments, each producing an independent pair, still have
independent first and second outputs when the respective coordinates are grouped. -/
theorem independent_grouped_pairs {Ω A B C D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → A} {Y₁ : Ω → B} {X₂ : Ω → C} {Y₂ : Ω → D}
    (m₁ : AEMeasurable X₁ P) (n₁ : AEMeasurable Y₁ P)
    (m₂ : AEMeasurable X₂ P) (n₂ : AEMeasurable Y₂ P)
    (h₁ : X₁ ⟂ᵢ[P] Y₁) (h₂ : X₂ ⟂ᵢ[P] Y₂)
    (hc : (fun ω => (X₁ ω, Y₁ ω)) ⟂ᵢ[P] (fun ω => (X₂ ω, Y₂ ω))) :
    (fun ω => (X₁ ω, X₂ ω)) ⟂ᵢ[P] (fun ω => (Y₁ ω, Y₂ ω)) := by
  have a : HasLaw X₁ (P.map X₁) P := ⟨m₁, rfl⟩
  have b : HasLaw Y₁ (P.map Y₁) P := ⟨n₁, rfl⟩
  have c : HasLaw X₂ (P.map X₂) P := ⟨m₂, rfl⟩
  have d : HasLaw Y₂ (P.map Y₂) P := ⟨n₂, rfl⟩
  have hac := hc.comp measurable_fst measurable_fst
  have hbd := hc.comp measurable_snd measurable_snd
  have hfull := hc.hasLaw_prod (h₁.hasLaw_prod a b) (h₂.hasLaw_prod c d)
  exact (indepFun_iff_hasLaw_prodMk_prod (hac.hasLaw_prod a c) (hbd.hasLaw_prod b d)).mpr
    ((measurePreserving_shuffle (P.map X₁) (P.map Y₁) (P.map X₂) (P.map Y₂)).hasLaw.comp hfull)

/-- A new complex Brownian increment is independent of any countable sampling of
both real driver histories through s. Continuous pasts can be sampled at dense times. -/
theorem driver_increment_indep_history {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsPreBrownianReal U P) (hV : IsPreBrownianReal V P)
    (hind : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω))
    (s h : ℝ≥0) (k : ι → Set.Iic s) :
    (fun ω => Complex.mk (U (s+h) ω - U s ω) (V (s+h) ω - V s ω)) ⟂ᵢ[P]
      (fun ω => ((fun i => U (k i) ω), (fun i => V (k i) ω))) := by
  let inc (u : ℝ≥0 → ℝ) := u (s+h) - u s
  let past (u : ℝ≥0 → ℝ) := fun i => u (k i)
  have m (W : ℝ≥0 → Ω → ℝ) (hb : IsPreBrownianReal W P) :
      AEMeasurable (fun ω => inc (fun t => W t ω)) P :=
    (hb.aemeasurable _).sub (hb.aemeasurable _)
  have n (W : ℝ≥0 → Ω → ℝ) (hb : IsPreBrownianReal W P) :
      AEMeasurable (fun ω => past (fun t => W t ω)) P :=
    aemeasurable_pi_lambda _ fun i => hb.aemeasurable _
  have hi (W : ℝ≥0 → Ω → ℝ) (hb : IsPreBrownianReal W P) :
      (fun ω => inc (fun t => W t ω)) ⟂ᵢ[P] (fun ω => past (fun t => W t ω)) :=
    (hb.indepFun_shift s).comp (measurable_pi_apply h)
      (measurable_pi_lambda _ fun i => measurable_pi_apply (k i))
  have mp : Measurable (fun u : ℝ≥0 → ℝ => (inc u, past u)) :=
    ((measurable_pi_apply (s+h)).sub (measurable_pi_apply s)).prodMk
      (measurable_pi_lambda _ fun i => measurable_pi_apply ((k i : Set.Iic s) : ℝ≥0))
  have hj := independent_grouped_pairs (m U hU) (n U hU) (m V hV) (n V hV)
    (hi U hU) (hi V hV) (hind.comp mp mp)
  apply hj.comp (φ := fun p : ℝ × ℝ => Complex.mk p.1 p.2) (ψ := id) _ measurable_id
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

end ExteriorDisc

end

section

/- ContinuousHistory -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace ExteriorDisc



/-- A countable dense sample of a continuous planar past determines it through
a measurable inverse in the uniform topology. -/
theorem history_embedding {s : ℝ≥0} [MeasurableSpace C((Icc (0 : ℝ≥0) s), ℂ)] [BorelSpace C((Icc (0 : ℝ≥0) s), ℂ)]
    {k : ℕ → (Icc (0 : ℝ≥0) s)} (hk : DenseRange k) :
    MeasurableEmbedding (fun w : C((Icc (0 : ℝ≥0) s), ℂ) => fun i => w (k i)) := by
  apply Continuous.measurableEmbedding (continuous_pi fun i => continuous_eval_const (k i))
  intro f g h
  exact DFunLike.coe_injective (hk.equalizer f.continuous g.continuous h)

/-- The next increment of the two independent Brownian drivers is independent
of their entire continuous past in the sup topology, on any realization. -/
theorem driver_increment_indep_continuous_history {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsPreBrownianReal U P) (hV : IsPreBrownianReal V P)
    (hind : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω))
    (s h : ℝ≥0) [MeasurableSpace C((Icc (0 : ℝ≥0) s), ℂ)] [BorelSpace C((Icc (0 : ℝ≥0) s), ℂ)]
    {k : ℕ → (Icc (0 : ℝ≥0) s)} (hk : DenseRange k) (w : Ω → C((Icc (0 : ℝ≥0) s), ℂ))
    (hw : ∀ᵐ ω ∂P, ∀ i, w ω (k i) = Complex.mk (U (k i) ω) (V (k i) ω)) :
    (fun ω => Complex.mk (U (s+h) ω - U s ω) (V (s+h) ω - V s ω)) ⟂ᵢ[P] w := by
  let e := history_embedding hk
  let pair (p : (ℕ → ℝ) × (ℕ → ℝ)) := fun i => Complex.mk (p.1 i) (p.2 i)
  have m : Measurable pair := by
    unfold pair
    apply measurable_pi_lambda
    intro i
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  have hi := driver_increment_indep_history hU hV hind s h (fun i => ⟨k i, (k i).2.2⟩)
  have hj := hi.comp measurable_id (e.measurable_invFun.comp m)
  apply hj.congr (Filter.EventuallyEq.rfl) _
  filter_upwards [hw] with ω hω
  calc
    _ = e.invFun (fun i => w ω (k i)) := congrArg e.invFun (funext fun i => (hω i).symm)
    _ = w ω := e.leftInverse_invFun (w ω)

/-- The usual continuous realization of the entire past, with zero on
exceptional discontinuous paths, is independent of the future increment. -/
theorem brownian_increment_indep_past {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsBrownianReal U P) (hV : IsBrownianReal V P)
    (hind : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω))
    (s h : ℝ≥0) [MeasurableSpace C((Icc (0 : ℝ≥0) s), ℂ)] [BorelSpace C((Icc (0 : ℝ≥0) s), ℂ)] :
    (fun ω => Complex.mk (U (s+h) ω - U s ω) (V (s+h) ω - V s ω)) ⟂ᵢ[P]
      (fun ω => ContinuousMap.mkD (fun t : (Icc (0 : ℝ≥0) s) => Complex.mk (U t ω) (V t ω)) 0) := by
  let : Nonempty ((Icc (0 : ℝ≥0) s)) := ⟨⟨0, le_rfl, bot_le⟩⟩
  apply driver_increment_indep_continuous_history hU.toIsPreBrownianReal hV.toIsPreBrownianReal
    hind s h (TopologicalSpace.denseRange_denseSeq (α := (Icc (0 : ℝ≥0) s)))
  filter_upwards [hU.cont,hV.cont] with ω hu hv
  have hc : Continuous (fun t : (Icc (0 : ℝ≥0) s) => Complex.mk (U t ω) (V t ω)) := by
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  intro i
  exact ContinuousMap.mkD_apply_of_continuous hc

end ExteriorDisc

end

section

/- StratifiedHistory -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace ExteriorDisc

/-- Continuity on an increasing countable cover makes a response measurable on
the covered drivers, even when the individual driver classes need not be measurable. -/
theorem measurable_response_on_strata {W X : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {D : ℕ → Set W} (hD : Monotone D) {f : W → X} (hf : ∀ n, ContinuousOn f (D n)) :
    Measurable (fun w : (⋃ n, D n) => f w) := by
  apply measurable_of_isClosed
  intro S hS
  let T := ⋃ n, closure (D n ∩ f ⁻¹' S)
  have hT : MeasurableSet T := .iUnion fun n => isClosed_closure.measurableSet
  have heq : (fun w : (⋃ n, D n) => f w) ⁻¹' S = Subtype.val ⁻¹' T := by
    ext ⟨w,hw⟩
    obtain ⟨m,hm⟩ := mem_iUnion.mp hw
    change f w ∈ S ↔ w ∈ T
    constructor
    · intro hs
      exact mem_iUnion.mpr ⟨m, subset_closure ⟨hm, hs⟩⟩
    · intro ht
      obtain ⟨k,hk⟩ := mem_iUnion.mp ht
      have hc := (hf (max k m) w (hD (le_max_right k m) hm)).mono
        (fun u (hu : u ∈ D k ∩ f ⁻¹' S) => hD (le_max_left k m) hu.1)
      exact hS.closure_eq ▸ hc.mem_closure hk (fun u hu => hu.2)
  rw [heq]
  exact measurable_subtype_coe hT

/-- A response specified only on realized driver histories inherits their
independence from a fresh increment. No measurable test for a regulator bound
is required when each bounded class has a continuous response. -/
theorem indep_of_response_on_strata {Ω W X Z : Type*} [MeasurableSpace Ω]
    [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z]
    {P : Measure Ω} {driver : Ω → W} {value : Ω → X} {increment : Ω → Z}
    (hind : driver ⟂ᵢ[P] increment) {D : ℕ → Set W} (hD : Monotone D) {f : W → X}
    (hf : ∀ n, ContinuousOn f (D n))
    (hrep : ∀ᵐ ω ∂P, driver ω ∈ ⋃ n, D n ∧ value ω = f (driver ω)) :
    value ⟂ᵢ[P] increment := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S T hS hT
  have hm := measurable_response_on_strata hD hf hS
  obtain ⟨S',hS',heq⟩ := MeasurableSpace.measurableSet_comap.mp hm
  have ha : value ⁻¹' S =ᵐ[P] driver ⁻¹' S' := by
    filter_upwards [hrep] with ω hω
    change (value ω ∈ S) = (driver ω ∈ S')
    rw [hω.2]
    exact propext (Set.ext_iff.mp heq ⟨driver ω,hω.1⟩).symm
  have hab : (value ⁻¹' S ∩ increment ⁻¹' T : Set Ω) =ᵐ[P]
      (driver ⁻¹' S' ∩ increment ⁻¹' T : Set Ω) := by
    filter_upwards [ha] with ω hω
    exact propext (and_congr_left fun _ => Iff.of_eq hω)
  rw [measure_congr hab, measure_congr ha]
  exact hind.measure_inter_preimage_eq_mul _ _ hS' hT

end ExteriorDisc

end

section

/- ReflectedIndependence -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExteriorDisc

noncomputable def dividedHistory {T : ℝ≥0} (r : ℝ) (w : DiscHistory T) : DiscHistory T :=
  (r : ℂ)⁻¹ • w

@[simp] theorem dividedHistory_apply {T : ℝ≥0} (r : ℝ) (w : DiscHistory T)
    (x : Icc (0 : ℝ≥0) T) : dividedHistory r w x = w x / (r : ℂ) := by
  simp [dividedHistory, div_eq_mul_inv, mul_comm]

theorem continuous_dividedHistory {T : ℝ≥0} (r : ℝ) :
    Continuous (dividedHistory (T := T) r) := by
  unfold dividedHistory
  fun_prop

/-- The next independent increment stays independent of the entire sampled
history of two synchronously reflected paths and their common driver. -/
theorem independent_reflected_samples {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {T : ℝ≥0} [MeasurableSpace (DiscHistory T)] [BorelSpace (DiscHistory T)]
    {w p q : Ω → DiscHistory T} {inc : Ω → Z} (hind : w ⟂ᵢ[P] inc)
    (z z' : ℂ) (r : ℝ) (a : ℕ → Icc (0 : ℝ≥0) T)
    (hrep : ∀ᵐ ω ∂P, (∃ K, UnitResponse z K (dividedHistory r (w ω)) (p ω)) ∧
      (∃ L, UnitResponse z' L (dividedHistory r (w ω)) (q ω))) :
    (fun ω j => (p ω (a j), q ω (a j), w ω (a j))) ⟂ᵢ[P] inc := by
  let D := fun K : ℕ => {v : DiscHistory T | dividedHistory r v ∈ driverClass z K ∧
    dividedHistory r v ∈ driverClass z' K}
  let F := fun (v : DiscHistory T) (j : ℕ) =>
    (responsePath z (dividedHistory r v) (a j), responsePath z' (dividedHistory r v) (a j), v (a j))
  have hm : Monotone D := by
    intro K L hKL v hv
    exact ⟨driverClass_mono z hKL hv.1,driverClass_mono z' hKL hv.2⟩
  have hc : ∀ K, ContinuousOn F (D K) := by
    intro K
    have hX := (continuousOn_responsePath z K).comp
      (continuous_dividedHistory (T := T) r).continuousOn (fun _ (hv : _ ∈ D K) => hv.1)
    have hY := (continuousOn_responsePath z' K).comp
      (continuous_dividedHistory (T := T) r).continuousOn (fun _ (hv : _ ∈ D K) => hv.2)
    apply continuousOn_pi.mpr
    intro j
    exact ((continuous_eval_const (a j)).comp_continuousOn hX).prodMk
      (((continuous_eval_const (a j)).comp_continuousOn hY).prodMk
        (continuous_eval_const (a j)).continuousOn)
  apply indep_of_response_on_strata hind hm hc
  filter_upwards [hrep] with ω hω
  obtain ⟨⟨K,hK⟩,⟨L,hL⟩⟩ := hω
  refine ⟨mem_iUnion.mpr ⟨max K L,?_,?_⟩,?_⟩
  · exact ⟨p ω,unitResponse_mono hK (le_max_left K L)⟩
  · exact ⟨q ω,unitResponse_mono hL (le_max_right K L)⟩
  · funext j
    simp [F,responsePath_eq hK,responsePath_eq hL]

end ExteriorDisc

end

section

/- OriginalSampleHistory -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal
open OMA.S_burdzy_synchronous_coupling_exterior_of_disc

namespace ExteriorDisc

/-- From the original reflection assumptions, all past normalized path samples
are independent of the following increment of the two raw Brownian coordinates. -/
theorem original_samples_indep_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : ℝ≥0 → Ω → ℝ} {X Y : ℝ≥0 → Ω → ℂ}
    {c x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hU : IsBrownianReal U P) (hV : IsBrownianReal V P)
    (huv : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω))
    (hXY : ∀ᵐ ω ∂P, let d := fun t => Complex.mk (U t ω) (V t ω)
      Reflects c r x d (X · ω) ∧ Reflects c r y d (Y · ω))
    {s t : ℝ≥0} (hst : s ≤ t) (a : ℕ → Icc (0 : ℝ≥0) s) :
    (fun ω j => ((X (a j) ω-c)/(r:ℂ), (Y (a j) ω-c)/(r:ℂ),
      Complex.mk (U (a j) ω) (V (a j) ω)/(r:ℂ))) ⟂ᵢ[P]
      (fun ω => Complex.mk (U t ω-U s ω) (V t ω-V s ω)) := by
  let : MeasurableSpace (DiscHistory s) := borel _
  let : BorelSpace (DiscHistory s) := ⟨rfl⟩
  let W := fun ω => ContinuousMap.mkD (fun u : Icc (0 : ℝ≥0) s => Complex.mk (U u ω) (V u ω)) 0
  let A := fun ω => ContinuousMap.mkD (fun u : Icc (0 : ℝ≥0) s => (X u ω - c)/(r : ℂ)) 0
  let B := fun ω => ContinuousMap.mkD (fun u : Icc (0 : ℝ≥0) s => (Y u ω - c)/(r : ℂ)) 0
  let inc := fun ω => Complex.mk (U t ω-U s ω) (V t ω-V s ω)
  have hi : W ⟂ᵢ[P] inc := by
    simpa only [W,inc,add_tsub_cancel_of_le hst] using
      (brownian_increment_indep_past hU hV huv s (t-s)).symm
  have hw : ∀ᵐ ω ∂P, ∀ u : Icc (0 : ℝ≥0) s, W ω u = Complex.mk (U u ω) (V u ω) := by
    filter_upwards [hU.cont,hV.cont] with ω h1 h2
    have hc : Continuous (fun u : Icc (0 : ℝ≥0) s => Complex.mk (U u ω) (V u ω)) := by
      simp_rw [Complex.mk_eq_add_mul_I]
      fun_prop
    exact fun u => ContinuousMap.mkD_apply_of_continuous hc
  have he := ae_unitResponses_of_reflects hr hU hV hXY
  have hep : ∀ᵐ ω ∂P, (∃ K, UnitResponse ((x-c)/(r:ℂ)) K (dividedHistory r (W ω)) (A ω)) ∧
      (∃ L, UnitResponse ((y-c)/(r:ℂ)) L (dividedHistory r (W ω)) (B ω)) := by
    filter_upwards [he,hw] with ω ho hd
    obtain ⟨w,p,q,K,L,hK,hL,ew,ep,eq⟩ := ho s
    have ew' : dividedHistory r (W ω) = w := by ext u; rw [dividedHistory_apply,hd,ew]
    have ep' : A ω = p := by
      change ContinuousMap.mkD _ 0 = p
      rw [show (fun u : Icc (0 : ℝ≥0) s => (X u ω - c)/(r:ℂ)) = ⇑p from funext fun u => (ep u).symm]
      exact ContinuousMap.mkD_eq_self
    have eq' : B ω = q := by
      change ContinuousMap.mkD _ 0 = q
      rw [show (fun u : Icc (0 : ℝ≥0) s => (Y u ω - c)/(r:ℂ)) = ⇑q from funext fun u => (eq u).symm]
      exact ContinuousMap.mkD_eq_self
    rw [ew',ep',eq']
    exact ⟨⟨K,hK⟩,⟨L,hL⟩⟩
  have hp := independent_reflected_samples hi ((x-c)/(r:ℂ)) ((y-c)/(r:ℂ)) r a hep
  let G := fun (h : ℕ → ℂ × ℂ × ℂ) (j : ℕ) => ((h j).1,(h j).2.1,(h j).2.2/(r:ℂ))
  have hG : Measurable G := by dsimp only [G]; fun_prop
  apply (hp.comp hG measurable_id).congr _ (Filter.EventuallyEq.rfl)
  filter_upwards [hXY,hw] with ω hxy hd
  have hx := hxy.1.1
  have hy := hxy.2.1
  have cx : Continuous (fun u : Icc (0 : ℝ≥0) s => (X u ω-c)/(r:ℂ)) := by fun_prop
  have cy : Continuous (fun u : Icc (0 : ℝ≥0) s => (Y u ω-c)/(r:ℂ)) := by fun_prop
  funext j
  change (A ω (a j), B ω (a j), W ω (a j)/(r:ℂ)) = _
  rw [hd]
  simp only [A,B,ContinuousMap.mkD_apply_of_continuous cx,ContinuousMap.mkD_apply_of_continuous cy]

end ExteriorDisc

end

section

/- FrozenLog -/

open Filter InnerProductSpace Metric Set
open scoped ComplexConjugate Topology

namespace ExteriorDisc

/-- The conjugate of the difference of the disc coordinates after translating both
particles by the same increment. This expression is holomorphic in the increment. -/
noncomputable def frozenDifference (x y u : ℂ) : ℂ :=
  conj (x-y) + (x+u)⁻¹ - (y+u)⁻¹

theorem conj_frozenDifference (x y u : ℂ) :
    conj (frozenDifference x y u) =
      ((x+u) + (conj (x+u))⁻¹) - ((y+u) + (conj (y+u))⁻¹) := by
  simp [frozenDifference]
  ring

noncomputable def frozenLog (R : ℝ) (x y u : ℂ) : ℝ :=
  Real.log R - Real.log ‖frozenDifference x y u‖

theorem harmonicAt_frozenLog {R : ℝ} {x y u : ℂ} (hx : x+u ≠ 0) (hy : y+u ≠ 0)
    (hxy : frozenDifference x y u ≠ 0) : HarmonicAt (frozenLog R x y) u := by
  have ha : AnalyticAt ℂ (frozenDifference x y) u := by
    unfold frozenDifference
    fun_prop
  exact (harmonicAt_const (Real.log R)).sub (ha.harmonicAt_log_norm hxy)

private theorem norm_shift_lower (x u : ℂ) : ‖x‖ ≤ ‖x+u‖ + ‖u‖ := by
  simpa using norm_sub_le (x+u) u

private theorem inv_shift_bound {x u : ℂ} (hx : 1 ≤ ‖x‖) (hu : ‖u‖ ≤ 1/2) :
    ‖(x+u)⁻¹-x⁻¹‖ ≤ 2*‖u‖ := by
  have hhalf : 1/2 ≤ ‖x+u‖ := by linarith [norm_shift_lower x u]
  have h0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have h1 : x+u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hhalf
    norm_num at hhalf
  have hi : (x+u)⁻¹-x⁻¹ = -u/((x+u)*x) := by
    field_simp [h0,h1]
    ring
  rw [hi, norm_div, norm_neg, norm_mul]
  have hden : 1/2 ≤ ‖x+u‖ * ‖x‖ :=
    hhalf.trans (le_mul_of_one_le_right (norm_nonneg _) hx)
  apply (div_le_iff₀ (by linarith : 0 < ‖x+u‖ * ‖x‖)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hden (norm_nonneg u)]

theorem frozenDifference_displacement {x y u : ℂ} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖)
    (hu : ‖u‖ ≤ 1/2) : ‖frozenDifference x y u - frozenDifference x y 0‖ ≤ 4 * ‖u‖ := by
  have h : frozenDifference x y u - frozenDifference x y 0 =
      ((x+u)⁻¹-x⁻¹) - ((y+u)⁻¹-y⁻¹) := by
    simp only [frozenDifference, add_zero]
    ring
  rw [h]
  exact (norm_sub_le _ _).trans (by linarith [inv_shift_bound hx hu, inv_shift_bound hy hu])

/-- The same closed ball of frozen increments works at every pair of exterior positions
whose coordinate difference has distance at least ε from zero. -/
theorem harmonicOnNhd_frozenLog {R ε : ℝ} {x y : ℂ} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖)
    (hε : 0 < ε) (hxy : ε ≤ ‖frozenDifference x y 0‖) :
    HarmonicOnNhd (frozenLog R x y) (closedBall 0 (min (1/2) (ε/8))) := by
  intro u hu
  rw [mem_closedBall, dist_zero_right] at hu
  obtain ⟨hu1, hu2⟩ := le_min_iff.mp hu
  have hpos (z : ℂ) (hz : 1 ≤ ‖z‖) : z+u ≠ 0 := by
    intro heq
    have hl := norm_shift_lower z u
    rw [heq, norm_zero, zero_add] at hl
    linarith
  apply harmonicAt_frozenLog (hpos x hx) (hpos y hy)
  intro hzero
  have hdisp := frozenDifference_displacement hx hy hu1
  rw [hzero, zero_sub, norm_neg] at hdisp
  linarith

theorem circleAverage_frozenLog {R ε ρ : ℝ} {x y : ℂ}
    (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) (hε : 0 < ε) (hxy : ε ≤ ‖frozenDifference x y 0‖)
    (hρ : |ρ| ≤ min (1/2) (ε/8)) :
    Real.circleAverage (frozenLog R x y) 0 ρ = frozenLog R x y 0 := by
  apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
  exact (harmonicOnNhd_frozenLog hx hy hε hxy).mono (closedBall_subset_closedBall hρ)

/-- A bounded truncation of the logarithmic test for a stopped annular experiment. -/
noncomputable def clippedLog (R ε : ℝ) (x y u : ℂ) : ℝ :=
  Real.log R - Real.log (max (ε/2) (min (2*R) ‖frozenDifference x y u‖))

theorem clippedLog_eq_on_small_increment {R ε : ℝ} {x y u : ℂ}
    (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) (hlo : ε ≤ ‖frozenDifference x y 0‖)
    (hhi : ‖frozenDifference x y 0‖ ≤ R) (hu : ‖u‖ ≤ min (1/2) (ε/8)) :
    clippedLog R ε x y u = frozenLog R x y u := by
  obtain ⟨h1, h2⟩ := le_min_iff.mp hu
  have hdev := (abs_sub_le_iff.mp (abs_norm_sub_norm_le
    (frozenDifference x y u) (frozenDifference x y 0)))
  have hb := frozenDifference_displacement hx hy h1
  rw [clippedLog, frozenLog, min_eq_right (by linarith [hdev.1]),
    max_eq_right (by linarith [hdev.2])]

theorem circleAverage_clippedLog {R ε ρ : ℝ} {x y : ℂ}
    (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) (hε : 0 < ε)
    (hlo : ε ≤ ‖frozenDifference x y 0‖) (hhi : ‖frozenDifference x y 0‖ ≤ R)
    (hρ : |ρ| ≤ min (1/2) (ε/8)) :
    Real.circleAverage (clippedLog R ε x y) 0 ρ = clippedLog R ε x y 0 := by
  rw [clippedLog_eq_on_small_increment hx hy hlo hhi (by simpa using (abs_nonneg ρ).trans hρ)]
  rw [← circleAverage_frozenLog hx hy hε hlo hρ]
  apply Real.circleAverage_congr_sphere
  intro u hu
  rw [mem_sphere, dist_zero_right] at hu
  exact clippedLog_eq_on_small_increment hx hy hlo hhi (hu.le.trans hρ)

end ExteriorDisc

end

section

/- GaussianCircle -/

open MeasureTheory ProbabilityTheory Set Real Complex
open scoped ENNReal

namespace ExteriorDisc

private theorem rotated_circle (z : ℂ) (θ : ℝ) :
    circleMap 0 ‖z‖ (θ + arg z) = (Circle.exp θ : ℂ) * z := by
  simp only [circleMap, zero_add, Complex.ofReal_add, add_mul, Complex.exp_add, Circle.coe_exp]
  rw [← mul_assoc, mul_comm (‖z‖ : ℂ), mul_assoc, Complex.norm_mul_exp_arg_mul_I]

/-- A planar standard Gaussian averages every bounded measurable test by first taking
its circle average. The proof uses orthogonal invariance and Fubini. -/
theorem gaussian_integral_circleAverage {f : ℂ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    (∫ z, f z ∂stdGaussian ℂ) =
      ∫ z, Real.circleAverage f 0 ‖z‖ ∂stdGaussian ℂ := by
  let G := stdGaussian ℂ
  let F (θ : ℝ) (z : ℂ) := f ((Circle.exp θ : ℂ) * z)
  have hrot (θ : ℝ) : (∫ z, F θ z ∂G) = ∫ z, f z ∂G := by
    have key := stdGaussian_map (_root_.rotation (Circle.exp θ))
    have ht : (∫ z, f z ∂G) =
        ∫ z, f z ∂G.map (_root_.rotation (Circle.exp θ)) := by rw [key]
    rw [ht, integral_map (by fun_prop) hf.aestronglyMeasurable]
    rfl
  have hmeas : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × ℂ => f ((Circle.exp p.1 : ℂ) * p.2))
    apply hf.comp
    fun_prop
  have hi : Integrable (Function.uncurry F) ((volume.restrict (uIoc 0 (2*π))).prod G) := by
    rw [uIoc_of_le (by positivity)]
    exact (integrable_const C).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun p => hC _)
  have hrad (z : ℂ) :
      Real.circleAverage f 0 ‖z‖ = (2*π)⁻¹ * ∫ θ in 0..2*π, F θ z := by
    rw [Real.circleAverage_eq_integral_add (η := arg z)]
    simp only [rotated_circle, smul_eq_mul, F]
  change (∫ z, f z ∂G) = ∫ z, Real.circleAverage f 0 ‖z‖ ∂G
  simp_rw [hrad]
  rw [integral_const_mul, ← intervalIntegral_integral_swap hi]
  simp only [hrot, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- When the circular means of a bounded observable equal its central value up to radius
δ, the bias of its Gaussian mean is controlled solely by the Gaussian tail beyond δ. -/
theorem gaussian_bias_le_tail {f : ℂ → ℝ} (hf : Measurable f) {C δ : ℝ}
    (hC : ∀ z, |f z| ≤ C)
    (hmean : ∀ r : ℝ, 0 ≤ r → r ≤ δ → Real.circleAverage f 0 r = f 0) :
    |(∫ z, f z ∂stdGaussian ℂ) - f 0| ≤
      (2*C) * (stdGaussian ℂ).real {z | δ < ‖z‖} := by
  let s : Set ℂ := {z | ‖z‖ ≤ δ}
  have hs : MeasurableSet s := measurableSet_le measurable_norm measurable_const
  let g := s.piecewise f (fun _ => f 0)
  have hgm : Measurable g := hf.piecewise hs measurable_const
  have hg (z : ℂ) : |g z| ≤ C := by
    by_cases hz : z ∈ s <;> simp [g, hz, hC]
  have hcircle (z : ℂ) : Real.circleAverage g 0 ‖z‖ = f 0 := by
    by_cases hz : ‖z‖ ≤ δ
    · rw [← hmean ‖z‖ (norm_nonneg _) hz]
      apply Real.circleAverage_congr_sphere
      intro w hw
      have hw' : ‖w‖ = ‖z‖ := by simpa [Metric.mem_sphere] using hw
      simp [g, show w ∈ s from hw'.le.trans hz]
    · apply Real.circleAverage_const_on_circle
      intro w hw
      have hw' : ‖w‖ = ‖z‖ := by simpa [Metric.mem_sphere] using hw
      simp [g, show w ∉ s from fun h => hz (hw' ▸ h)]
  have hzero : (∫ z, g z ∂stdGaussian ℂ) = f 0 := by
    rw [gaussian_integral_circleAverage hgm hg]
    simp_rw [hcircle]
    simp
  have hfi : Integrable f (stdGaussian ℂ) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  have hgi : Integrable g (stdGaussian ℂ) :=
    (integrable_const C).mono' hgm.aestronglyMeasurable (ae_of_all _ hg)
  have hdiff : (fun z => f z - g z) = sᶜ.indicator (fun z => f z - f 0) := by
    funext z
    by_cases hz : z ∈ s <;> simp [g, hz]
  rw [← hzero, ← integral_sub hfi hgi, hdiff, integral_indicator hs.compl]
  have h := norm_integral_le_of_norm_le_const (μ := (stdGaussian ℂ).restrict sᶜ)
    (f := fun z => f z - f 0) (C := 2*C)
    (ae_of_all _ fun z => (abs_sub _ _).trans (by linarith [hC z, hC 0]))
  have hset : sᶜ = {z : ℂ | δ < ‖z‖} := by ext; simp [s]
  simpa [Real.norm_eq_abs, Measure.real, hset] using h

theorem gaussian_tail_fourth (δ : ℝ) (hδ : 0 ≤ δ) :
    δ^4 * (stdGaussian ℂ).real {z : ℂ | δ < ‖z‖} ≤
      ∫ z : ℂ, ‖z‖^4 ∂stdGaussian ℂ := by
  have hi : Integrable (fun z : ℂ => ‖z‖^4) (stdGaussian ℂ) := by
    have h : MemLp (id : ℂ → ℂ) (4 : ℕ) (stdGaussian ℂ) :=
      IsGaussian.memLp_id _ _ (by norm_num)
    exact h.integrable_norm_pow (by norm_num)
  have hsub : {z : ℂ | δ < ‖z‖} ⊆ {z : ℂ | δ^4 ≤ ‖z‖^4} :=
    fun _ hz => pow_le_pow_left₀ hδ (le_of_lt hz) 4
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity : 0 ≤ δ^4)).trans ?_
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity) hi _

/-- For increments σZ with Z standard complex Gaussian, a bounded observable with exact
circle means out to radius δ has bias O(σ⁴). -/
theorem scaled_gaussian_bias {f : ℂ → ℝ} (hf : Measurable f) {C δ σ : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hδ : 0 < δ) (hσ : 0 < σ)
    (hmean : ∀ r : ℝ, 0 ≤ r → r ≤ δ → Real.circleAverage f 0 r = f 0) :
    |(∫ z, f ((σ : ℂ)*z) ∂stdGaussian ℂ) - f 0| ≤
      (2*C * (∫ z : ℂ, ‖z‖^4 ∂stdGaussian ℂ)) * σ^4 / δ^4 := by
  let g (z : ℂ) := f ((σ : ℂ)*z)
  have hmeans (r : ℝ) (hr : 0 ≤ r) (hrd : r ≤ δ/σ) :
      Real.circleAverage g 0 r = g 0 := by
    have hscale : Real.circleAverage g 0 r = Real.circleAverage f 0 (r*σ) := by
      unfold Real.circleAverage
      congr 2
      funext θ
      simp [g, circleMap]
      ring_nf
    rw [hscale, hmean _ (mul_nonneg hr hσ.le) ((le_div_iff₀ hσ).mp hrd)]
    simp [g]
  have h1 := gaussian_bias_le_tail (f := g) (hf.comp (by fun_prop))
    (fun z => hC _) hmeans
  have ht := gaussian_tail_fourth (δ/σ) (by positivity)
  have hc : 0 ≤ 2*C := by linarith [(abs_nonneg (f 0)).trans (hC 0)]
  have hd : 0 < (δ/σ)^4 := by positivity
  have h2 : (stdGaussian ℂ).real {z : ℂ | δ/σ < ‖z‖} ≤
      (∫ z : ℂ, ‖z‖^4 ∂stdGaussian ℂ) / (δ/σ)^4 :=
    (le_div_iff₀ hd).mpr ((mul_comm _ _).trans_le ht)
  have hend := h1.trans (mul_le_mul_of_nonneg_left h2 hc)
  simp only [g, mul_zero] at hend
  refine hend.trans_eq ?_
  field_simp [hδ.ne', hσ.ne']


end ExteriorDisc

end

section

/- PlanarGaussian -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace ExteriorDisc

private theorem measurable_complex_pair : Measurable (fun p : ℝ × ℝ => Complex.mk p.1 p.2) := by
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

/-- Combining two independent standard real coordinates gives the standard
Gaussian on the real Hilbert space underlying the complex plane. -/
theorem gaussian_pair_map_complex :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => Complex.mk p.1 p.2) = stdGaussian ℂ := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI,
    ← (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).map_eq,
    Measure.map_map measurable_complex_pair (MeasurableEquiv.measurable _)]
  congr 1
  funext x
  simp [Fin.sum_univ_two, MeasurableEquiv.piFinTwo_apply, Complex.real_smul,
    Complex.mk_eq_add_mul_I]

/-- Multiplying the standard planar Gaussian by σ gives two independent
real Gaussian coordinates of variance σ², also for σ = 0. -/
theorem scaled_gaussian_pair_map_complex (σ : ℝ) :
    let v : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
      (fun p : ℝ × ℝ => Complex.mk p.1 p.2) =
      (stdGaussian ℂ).map (fun z : ℂ => (σ : ℂ) * z) := by
  dsimp only
  have hσ : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 ⟨σ^2, sq_nonneg _⟩ := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    rfl
  rw [← hσ, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← gaussian_pair_map_complex, Measure.map_map measurable_complex_pair (by fun_prop),
    Measure.map_map (by fun_prop) measurable_complex_pair]
  congr 1
  funext p
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- The law of a planar increment for which only the two real laws and
their independence are given. -/
theorem independent_gaussian_coordinates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} {σ : ℝ}
    (hU : HasLaw U (gaussianReal 0 ⟨σ^2, sq_nonneg _⟩) P)
    (hV : HasLaw V (gaussianReal 0 ⟨σ^2, sq_nonneg _⟩) P)
    (hind : U ⟂ᵢ[P] V) :
    HasLaw (fun ω => Complex.mk (U ω) (V ω))
      ((stdGaussian ℂ).map (fun z : ℂ => (σ : ℂ) * z)) P := by
  let F (p : ℝ × ℝ) := Complex.mk p.1 p.2
  have hlaw : HasLaw F
      ((stdGaussian ℂ).map (fun z : ℂ => (σ : ℂ) * z))
      ((gaussianReal 0 ⟨σ^2, sq_nonneg _⟩).prod (gaussianReal 0 ⟨σ^2, sq_nonneg _⟩)) :=
    ⟨measurable_complex_pair.aemeasurable, scaled_gaussian_pair_map_complex σ⟩
  exact hlaw.comp (hind.hasLaw_prod hU hV)

end ExteriorDisc

end

section

/- FrozenBlock -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace ExteriorDisc

noncomputable def annulusLogBound (R ε : ℝ) : ℝ :=
  |Real.log R| + |Real.log (ε/2)| + |Real.log (2*R)|

theorem abs_clippedLog_le {R ε : ℝ} (hε : 0 < ε) (hR : ε ≤ R) (x y u : ℂ) :
    |clippedLog R ε x y u| ≤ annulusLogBound R ε := by
  let s := max (ε/2) (min (2*R) ‖frozenDifference x y u‖)
  have hlo : ε/2 ≤ s := le_max_left _ _
  have hhi : s ≤ 2*R := max_le (by linarith) (min_le_left _ _)
  have hlow := Real.log_le_log (by positivity : 0 < ε/2) hlo
  have hhigh := Real.log_le_log (by linarith : 0 < s) hhi
  change |Real.log R - Real.log s| ≤ _
  unfold annulusLogBound
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (Real.log R), neg_abs_le (Real.log R),
    le_abs_self (Real.log (2*R)), neg_abs_le (Real.log (ε/2)),
    abs_nonneg (Real.log (2*R)), abs_nonneg (Real.log (ε/2))]

theorem measurable_clippedLog (R ε : ℝ) (x y : ℂ) : Measurable (clippedLog R ε x y) := by
  unfold clippedLog frozenDifference
  fun_prop

/-- Uniform mean error in the frozen logarithmic test for one Brownian increment
of variance h. The independent real coordinate laws are sufficient. -/
theorem frozen_block_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} {h : ℝ≥0}
    (hh : 0 < h) (hU : HasLaw U (gaussianReal 0 h) P) (hV : HasLaw V (gaussianReal 0 h) P)
    (hind : U ⟂ᵢ[P] V) {R ε : ℝ} {x y : ℂ}
    (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) (hε : 0 < ε)
    (hlo : ε ≤ ‖frozenDifference x y 0‖) (hhi : ‖frozenDifference x y 0‖ ≤ R) :
    |(∫ ω, clippedLog R ε x y (Complex.mk (U ω) (V ω)) ∂P) - clippedLog R ε x y 0| ≤
      (2*annulusLogBound R ε * (∫ z : ℂ, ‖z‖^4 ∂stdGaussian ℂ)) *
      (h : ℝ)^2 / (min (1/2) (ε/8))^4 := by
  let σ := Real.sqrt (h : ℝ)
  have hs : 0 < σ := Real.sqrt_pos_of_pos (by exact_mod_cast hh)
  have hv : (⟨σ^2, sq_nonneg _⟩ : ℝ≥0) = h := by
    apply Subtype.ext
    exact Real.sq_sqrt h.2
  have hlaw := independent_gaussian_coordinates (σ := σ)
    (hv ▸ hU) (hv ▸ hV) hind
  have hf := measurable_clippedLog R ε x y
  have hInt := hlaw.integral_comp hf.aestronglyMeasurable
  simp only [Function.comp_apply] at hInt
  rw [hInt, integral_map (by fun_prop) hf.aestronglyMeasurable]
  have hb := scaled_gaussian_bias hf (abs_clippedLog_le hε (hlo.trans hhi) x y)
    (lt_min (by norm_num : (0 : ℝ) < 1/2) (by positivity : 0 < ε/8)) hs
    (fun r hr hrδ => circleAverage_clippedLog hx hy hε hlo hhi (by rwa [abs_of_nonneg hr]))
  have hpow : σ^4 = (h : ℝ)^2 := calc
    σ^4 = (σ^2)^2 := by ring
    _ = (h : ℝ)^2 := congrArg (fun v : ℝ => v^2) (Real.sq_sqrt h.2)
  simpa only [hpow] using hb

theorem brownian_frozen_block_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsPreBrownianReal U P) (hV : IsPreBrownianReal V P)
    (hind : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω)) {s t : ℝ≥0} (hst : s < t)
    {R ε : ℝ} {x y : ℂ} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) (hε : 0 < ε)
    (hlo : ε ≤ ‖frozenDifference x y 0‖) (hhi : ‖frozenDifference x y 0‖ ≤ R) :
    |(∫ ω, clippedLog R ε x y (Complex.mk (U t ω - U s ω) (V t ω - V s ω)) ∂P) -
      clippedLog R ε x y 0| ≤
      (2*annulusLogBound R ε * (∫ z : ℂ, ‖z‖^4 ∂stdGaussian ℂ)) *
      ((t : ℝ) - s)^2 / (min (1/2) (ε/8))^4 := by
  have hm : Measurable (fun p : ℝ≥0 → ℝ => p t - p s) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hst' : (s : ℝ) < (t : ℝ) := hst
  have hd : 0 < nndist (t : ℝ) (s : ℝ) := by
    change (0 : ℝ) < dist (t : ℝ) (s : ℝ)
    exact dist_pos.mpr hst'.ne'
  have hb := frozen_block_bias hd (hU.hasLaw_sub t s) (hV.hasLaw_sub t s)
    (hind.comp hm hm) hx hy hε hlo hhi
  simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst'.le)]
    using hb

end ExteriorDisc

end

section

/- ClippedError -/

open scoped ComplexConjugate

namespace ExteriorDisc

private theorem log_difference_bound {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a-b|/c := by
  have hone {x y : ℝ} (hx : c ≤ x) (hy : c ≤ y) (hyx : y ≤ x) :
      Real.log x - Real.log y ≤ (x-y)/c := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hc.trans_le hx) (hc.trans_le hy))
    rw [Real.log_div (hc.trans_le hx).ne' (hc.trans_le hy).ne'] at h1
    have h2 : x/y - 1 = (x-y)/y := by field_simp [(hc.trans_le hy).ne']
    exact h1.trans (h2 ▸ div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) hc hy)
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hc.trans_le ha) h)),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub]
    exact hone hb ha h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hc.trans_le hb) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hone ha hb h

noncomputable def discCoordinate (z : ℂ) := z + (conj z)⁻¹

theorem clipped_error_of_coord_errors {R ε : ℝ} (hε : 0 < ε) (x y p p' u : ℂ) :
    |clippedLog R ε p p' 0 - clippedLog R ε x y u| ≤
      (‖discCoordinate p - discCoordinate (x+u)‖ + ‖discCoordinate p' - discCoordinate (y+u)‖)/(ε/2) := by
  let clamp (a : ℝ) := max (ε/2) (min (2*R) a)
  have hcl (a b : ℝ) : |clamp a - clamp b| ≤ |a-b| := by
    calc
      _ ≤ max |ε/2-ε/2| |min (2*R) a - min (2*R) b| := abs_max_sub_max_le_max _ _ _ _
      _ = _ := by simp
      _ ≤ max |2*R-2*R| |a-b| := abs_min_sub_min_le_max _ _ _ _
      _ = _ := by simp
  have hlog := log_difference_bound (c := ε/2) (by positivity)
    (le_max_left (ε/2) (min (2*R) ‖frozenDifference p p' 0‖))
    (le_max_left (ε/2) (min (2*R) ‖frozenDifference x y u‖))
  have hnd (a b v : ℂ) : ‖frozenDifference a b v‖ = ‖discCoordinate (a+v)-discCoordinate (b+v)‖ := by
    rw [← Complex.norm_conj (frozenDifference a b v), conj_frozenDifference]
    rfl
  have hdist : |‖frozenDifference p p' 0‖-‖frozenDifference x y u‖| ≤
      ‖discCoordinate p-discCoordinate (x+u)‖ + ‖discCoordinate p'-discCoordinate (y+u)‖ := by
    simp only [hnd, add_zero]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show (discCoordinate p - discCoordinate p') - (discCoordinate (x+u)-discCoordinate (y+u)) =
       (discCoordinate p - discCoordinate (x+u)) - (discCoordinate p' - discCoordinate (y+u)) by abel]
    exact norm_sub_le _ _
  unfold clippedLog
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact hlog.trans (div_le_div_of_nonneg_right
    ((hcl _ _).trans hdist) (by positivity))

end ExteriorDisc

end

section

/- RegulatorEstimate -/

open MeasureTheory Set
open scoped ComplexConjugate

namespace ExteriorDisc

/-- The variation due to a unit normal vanishes to first order when both endpoints
approach its point of application. -/
theorem normal_error {p q z : ℂ} (hp : 1 ≤ ‖p‖) (hq : 1/2 ≤ ‖q‖) (hz : ‖z‖ = 1) :
    ‖z - conj z / (conj p * conj q)‖ ≤ ‖p-z‖ + 2*‖q-z‖ := by
  have hp' : p ≠ 0 := by rintro rfl; norm_num at hp
  have hq' : q ≠ 0 := by rintro rfl; norm_num at hq
  have hu : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have heq : z - conj z / (conj p * conj q) =
      z * conj (p-z) / conj p + conj (q-z) / (conj p * conj q) := by
    simp only [map_sub]
    field_simp [hp', hq']
    linear_combination (norm := ring) conj q * hu
  have hden : 1/2 ≤ ‖p‖ * ‖q‖ :=
    hq.trans (le_mul_of_one_le_left (norm_nonneg _) hp)
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_mul, Complex.norm_conj, hz, one_mul]
  refine add_le_add (div_le_self (norm_nonneg _) hp) ?_
  apply (div_le_iff₀ (by linarith : 0 < ‖p‖ * ‖q‖)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hden (norm_nonneg (q-z))]

/-- A bound for one time block. Here q is the frozen endpoint moved only by the
Brownian increment, p is the actual reflected endpoint, and μ is the regulator on the
block. This uses only the pathwise Skorokhod equation. -/
theorem reflection_block_error {I : Type*} [MeasurableSpace I] {μ : Measure I}
    [IsFiniteMeasure μ] {normal : I → ℂ} (hint : Integrable normal μ)
    {p q : ℂ} (hp : 1 ≤ ‖p‖) (hq : 1/2 ≤ ‖q‖)
    (hreg : p - q = ∫ s, normal s ∂μ) (hn : ∀ᵐ s ∂μ, ‖normal s‖ = 1)
    {α β : ℝ} (hα : ∀ᵐ s ∂μ, ‖p - normal s‖ ≤ α)
    (hβ : ∀ᵐ s ∂μ, ‖q - normal s‖ ≤ β) :
    ‖(p + (conj p)⁻¹) - (q + (conj q)⁻¹)‖ ≤ (α+2*β)*μ.real univ := by
  have hp' : p ≠ 0 := by rintro rfl; norm_num at hp
  have hq' : q ≠ 0 := by rintro rfl; norm_num at hq
  have heq : (p + (conj p)⁻¹) - (q + (conj q)⁻¹) =
      (p-q) - conj (p-q) / (conj p * conj q) := by
    simp only [map_sub]
    field_simp [hp', hq']
    ring
  have hI : Integrable (fun s => conj (normal s) / (conj p * conj q)) μ := by
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hint).div_const _
  rw [heq, hreg, ← integral_conj, ← integral_div, ← integral_sub hint hI]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hn,hα,hβ] with s hs ha hb
  exact (normal_error hp hq hs).trans (by linarith)

end ExteriorDisc

end

section

/- PathBlock -/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace ExteriorDisc

/-- Subtracting two evaluations of the unit-disc Skorokhod equation gives
the actual displacement correction on the half-open mesh interval. -/
theorem path_regulator_block {μ : Measure ℝ≥0} {p w : ℝ≥0 → ℂ} {x : ℂ}
    (hp : Continuous p) (hn : ∀ᵐ s ∂μ, ‖p s‖ = 1)
    (hfin : ∀ t, μ (Iic t) < ∞)
    (hsk : ∀ t, p t = x + w t + ∫ r in Iic t, p r ∂μ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    p t - (p s + (w t-w s)) = ∫ r in Ioc s t, p r ∂μ := by
  have hi (a : ℝ≥0) : IntegrableOn p (Iic a) μ := by
    let : IsFiniteMeasure (μ.restrict (Iic a)) := isFiniteMeasure_restrict.mpr (hfin a).ne
    exact (integrable_const (1 : ℝ)).mono' hp.aestronglyMeasurable
      ((ae_restrict_of_ae hn).mono fun _ h => h.le)
  have h := setIntegral_union (f := p) (Iic_disjoint_Ioc (a := s) (b := s) (c := t) le_rfl)
    measurableSet_Ioc (hi s) ((hi t).mono_set fun _ h => h.2)
  rw [Iic_union_Ioc_eq_Iic hst] at h
  rw [hsk t, hsk s, h]
  abel

/-- Uniform small-mesh bound from the oscillations of the reflected path
and common driver on one interval. -/
theorem path_block_coord_error {μ : Measure ℝ≥0} {p w : ℝ≥0 → ℂ} {x : ℂ}
    (hp : Continuous p) (hn : ∀ᵐ s ∂μ, ‖p s‖ = 1)
    (hext : ∀ t, 1 ≤ ‖p t‖) (hfin : ∀ t, μ (Iic t) < ∞)
    (hsk : ∀ t, p t = x + w t + ∫ r in Iic t, p r ∂μ) {s t : ℝ≥0} (hst : s ≤ t)
    {a b : ℝ} (ho : ∀ j ∈ Icc s t, ∀ k ∈ Icc s t, ‖p j-p k‖ ≤ a)
    (hw : ‖w t-w s‖ ≤ b) (hb : b ≤ 1/2) :
    ‖discCoordinate (p t) - discCoordinate (p s + (w t-w s))‖ ≤
      (3*a+2*b) * μ.real (Ioc s t) := by
  let : IsFiniteMeasure (μ.restrict (Ioc s t)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono (fun _ h => h.2 : Ioc s t ⊆ Iic t)).trans_lt (hfin t)).ne
  have hn' : ∀ᵐ j ∂μ.restrict (Ioc s t), ‖p j‖ = 1 := ae_restrict_of_ae hn
  have hi : Integrable p (μ.restrict (Ioc s t)) := (integrable_const (1 : ℝ)).mono'
    hp.aestronglyMeasurable (hn'.mono fun _ h => h.le)
  have hstart : s ∈ Icc s t := left_mem_Icc.mpr hst
  have hend : t ∈ Icc s t := right_mem_Icc.mpr hst
  have hq : 1/2 ≤ ‖p s+(w t-w s)‖ := by
    have h := norm_sub_le (p s+(w t-w s)) (w t-w s)
    simp only [add_sub_cancel_right] at h
    linarith [hext s]
  have hα : ∀ᵐ j ∂μ.restrict (Ioc s t), ‖p t - p j‖ ≤ a := by
    exact (ae_restrict_mem measurableSet_Ioc).mono fun j hj => ho _ hend _ ⟨hj.1.le,hj.2⟩
  have hβ : ∀ᵐ j ∂μ.restrict (Ioc s t), ‖p s + (w t-w s) - p j‖ ≤ a+b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with j hj
    rw [show p s+(w t-w s)-p j = (p s-p j)+(w t-w s) by abel]
    exact (norm_add_le _ _).trans (add_le_add (ho _ hstart _ ⟨hj.1.le,hj.2⟩) hw)
  have h := reflection_block_error hi (hext t) hq (path_regulator_block hp hn hfin hsk hst)
    hn' hα hβ
  simpa only [discCoordinate, measureReal_restrict_apply_univ, show a+2*(a+b)=3*a+2*b by ring] using h

end ExteriorDisc

end

section

/- TimeMesh -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ExteriorDisc

noncomputable def gridTime (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) * T / ((n : ℝ≥0)+1)

theorem gridTime_mono (T : ℝ≥0) (n : ℕ) : Monotone (gridTime T n) := by
  intro i j hij
  unfold gridTime
  gcongr

@[simp] theorem gridTime_end (T : ℝ≥0) (n : ℕ) : gridTime T n (n+1) = T := by
  unfold gridTime
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]

/-- On the uniform grid of [0,T], every continuous path has a joint modulus
on all the complete mesh rectangles. -/
theorem uniform_mesh_oscillation {E : Type*} [PseudoMetricSpace E] {f : ℝ≥0 → E}
    (hf : Continuous f) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n+1, ∀ j ∈ Icc (gridTime T n i) (gridTime T n (i+1)),
      ∀ k ∈ Icc (gridTime T n i) (gridTime T n (i+1)), dist (f j) (f k) ≤ η := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) T) hf.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  have hsmall : Tendsto (fun n : ℕ => (T : ℝ)/((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_const_nhds (x := (T : ℝ))).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  filter_upwards [hsmall.eventually_lt_const hδ] with n hn i hi j hj k hk
  have hlast : gridTime T n (i+1) ≤ T := by
    simpa only [gridTime_end] using gridTime_mono T n (show i+1 ≤ n+1 by omega)
  apply (hd j ⟨bot_le,hj.2.trans hlast⟩ k ⟨bot_le,hk.2.trans hlast⟩ _).le
  change |(j : ℝ) - (k : ℝ)| < δ
  have hl : (gridTime T n (i+1) : ℝ) - (gridTime T n i : ℝ) = (T : ℝ)/((n : ℝ)+1) := by
    simp [gridTime]
    ring
  have hj₁ : (gridTime T n i : ℝ) ≤ (j : ℝ) := hj.1
  have hj₂ : (j : ℝ) ≤ (gridTime T n (i+1) : ℝ) := hj.2
  have hk₁ : (gridTime T n i : ℝ) ≤ (k : ℝ) := hk.1
  have hk₂ : (k : ℝ) ≤ (gridTime T n (i+1) : ℝ) := hk.2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem sum_interval_masses_le (μ : Measure ℝ≥0) (hfin : ∀ t, μ (Iic t) < ∞)
    {r : ℕ → ℝ≥0} (hr : Monotone r) (n : ℕ) :
    (∑ i ∈ Finset.range n, μ.real (Ioc (r i) (r (i+1)))) ≤ μ.real (Iic (r n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn := hr (Nat.le_succ n)
    have h := measureReal_union (μ := μ)
      (Iic_disjoint_Ioc (a := r n) (b := r n) (c := r (n+1)) le_rfl) measurableSet_Ioc
      (hfin _).ne ((measure_mono (fun _ h => h.2 : Ioc (r n) (r (n+1)) ⊆ Iic (r (n+1)))).trans_lt (hfin _)).ne
    rw [Iic_union_Ioc_eq_Iic hn] at h
    linarith

end ExteriorDisc

end

section

/- GridPathError -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ExteriorDisc

structure UnitReflection (p w : ℝ≥0 → ℂ) (x : ℂ) (μ : Measure ℝ≥0) : Prop where
  continuous : Continuous p
  exterior : ∀ t, 1 ≤ ‖p t‖
  normal : ∀ᵐ t ∂μ, ‖p t‖ = 1
  finite : ∀ t, μ (Iic t) < ∞
  equation : ∀ t, p t = x + w t + ∫ s in Iic t, p s ∂μ

noncomputable def gridError (R ε : ℝ) (T : ℝ≥0) (p q w : ℝ≥0 → ℂ) (n i : ℕ) : ℝ :=
  let a := gridTime T n i
  let b := gridTime T n (i+1)
  |clippedLog R ε (p b) (q b) 0 - clippedLog R ε (p a) (q a) (w b-w a)|

/-- Along every regulated pair, the sum of absolute one-step freezing errors
vanishes on every finite horizon, with no bound assumed on regulator moments. -/
theorem total_path_error_tendsto_zero {p q w : ℝ≥0 → ℂ} {x y : ℂ} {μ ν : Measure ℝ≥0}
    (hp : UnitReflection p w x μ) (hq : UnitReflection q w y ν) (hw : Continuous w)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), gridError R ε T p q w n i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro tol htol
  let M := μ.real (Iic T) + ν.real (Iic T)
  have hM : 0 ≤ M := add_nonneg measureReal_nonneg measureReal_nonneg
  let η := min (1/2 : ℝ) (tol*(ε/2)/(10*(M+1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηh : η ≤ 1/2 := min_le_left _ _
  have hη' : η < tol*(ε/2)/(5*(M+1)) := by
    refine (min_le_right _ _).trans_lt ?_
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have hnum : (5*η/(ε/2))*M < tol := by
    have h := (lt_div_iff₀ (by positivity : 0 < 5*(M+1))).mp hη'
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ε/2)]
    nlinarith
  filter_upwards [uniform_mesh_oscillation hp.continuous T hη,
    uniform_mesh_oscillation hq.continuous T hη, uniform_mesh_oscillation hw T hη] with n hP hQ hW
  simp only [dist_eq_norm] at hP hQ hW
  let r := gridTime T n
  have hmono : Monotone r := gridTime_mono _ _
  have hstep (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      gridError R ε T p q w n i ≤ (5*η/(ε/2))*
      (μ.real (Ioc (r i) (r (i+1))) + ν.real (Ioc (r i) (r (i+1)))) := by
    have hm := hmono (Nat.le_succ i)
    have ha := left_mem_Icc.mpr hm
    have hb := right_mem_Icc.mpr hm
    have hw' : ‖w (r (i+1)) - w (r i)‖ ≤ η := hW i (Finset.mem_range.mp hi) _ hb _ ha
    have h₁ := path_block_coord_error hp.continuous hp.normal hp.exterior hp.finite hp.equation hm
      (hP i (Finset.mem_range.mp hi)) hw' hηh
    have h₂ := path_block_coord_error hq.continuous hq.normal hq.exterior hq.finite hq.equation hm
      (hQ i (Finset.mem_range.mp hi)) hw' hηh
    refine (clipped_error_of_coord_errors hε _ _ _ _ _).trans ?_
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [h₁,h₂]
  have hsμ : (∑ i ∈ Finset.range (n+1), μ.real (Ioc (r i) (r (i+1)))) ≤ μ.real (Iic T) := by
    simpa only [r,gridTime_end] using sum_interval_masses_le μ hp.finite hmono (n+1)
  have hsν : (∑ i ∈ Finset.range (n+1), ν.real (Ioc (r i) (r (i+1)))) ≤ ν.real (Iic T) := by
    simpa only [r,gridTime_end] using sum_interval_masses_le ν hq.finite hmono (n+1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  refine (Finset.sum_le_sum hstep).trans_lt ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hsμ hsν) (by positivity)).trans_lt hnum

end ExteriorDisc

end

section

/- OriginalUnitProcess -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal ENNReal
open OMA.S_burdzy_synchronous_coupling_exterior_of_disc

namespace ExteriorDisc

theorem unitReflection_of_reflects {c start : ℂ} {r : ℝ} (hr : 0 < r)
    {W X : ℝ≥0 → ℂ} (hX : Reflects c r start W X) :
    ∃ μ : Measure ℝ≥0, UnitReflection (fun t => (X t-c)/(r:ℂ))
      (fun t => W t/(r:ℂ)) ((start-c)/(r:ℂ)) μ := by
  obtain ⟨hx,_,he,ν,_,hfin,hcircle,heq⟩ := hX
  refine ⟨ENNReal.ofReal (1/r) • ν, ?_,?_,?_,?_,?_⟩
  · fun_prop
  · intro t
    simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using
      (one_le_div hr).2 (he t)
  · apply Measure.ae_smul_measure
    filter_upwards [hcircle] with t ht
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,ht,hr.ne']
  · intro t
    rw [Measure.smul_apply]
    have hI : Icc (0 : ℝ≥0) t = Iic t := by ext x; simp
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hI ▸ hfin t)
  · intro t
    rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul]
    have hI : Icc (0 : ℝ≥0) t = Iic t := by ext x; simp
    have h := heq t
    rw [hI] at h
    calc
      _ = ((start + W t + ∫ x in Iic t, (X x-c)/(r:ℂ) ∂ν) - c)/(r:ℂ) :=
        congrArg (fun z : ℂ => (z-c)/(r:ℂ)) h
      _ = _ := by push_cast; ring

theorem normalized_increment {r : ℝ} (U V : ℝ≥0 → ℝ) (s t : ℝ≥0) :
    Complex.mk (U t) (V t)/(r:ℂ) - Complex.mk (U s) (V s)/(r:ℂ) =
      Complex.mk ((1/r)*(U t-U s)) ((1/r)*(V t-V s)) := by
  rw [← sub_div]
  by_cases hr : r = 0
  · simp [hr,Complex.ext_iff]
  · have h : r * (r⁻¹ * r⁻¹) = r⁻¹ := by field_simp
    simp [div_eq_mul_inv,Complex.ext_iff,Complex.mul_re,Complex.mul_im,mul_comm,h]

/-- The exact grid process used by the stopped annular estimate. -/
theorem original_grid_indep_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : ℝ≥0 → Ω → ℝ} {X Y : ℝ≥0 → Ω → ℂ}
    {c x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hU : IsBrownianReal U P) (hV : IsBrownianReal V P)
    (huv : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω))
    (hXY : ∀ᵐ ω ∂P, let d := fun t => Complex.mk (U t ω) (V t ω)
      Reflects c r x d (X · ω) ∧ Reflects c r y d (Y · ω))
    (T : ℝ≥0) (n i : ℕ) :
    (fun ω j => let u := gridTime T n (min j i)
      ((X u ω-c)/(r:ℂ), (Y u ω-c)/(r:ℂ), Complex.mk (U u ω) (V u ω)/(r:ℂ))) ⟂ᵢ[P]
      (fun ω => Complex.mk (U (gridTime T n (i+1)) ω-U (gridTime T n i) ω)
        (V (gridTime T n (i+1)) ω-V (gridTime T n i) ω)) :=
  original_samples_indep_increment hr hU hV huv hXY
    (gridTime_mono T n (Nat.le_succ i))
    (fun j => ⟨gridTime T n (min j i),bot_le,gridTime_mono T n (min_le_right j i)⟩)

end ExteriorDisc

end

section

/- ExteriorCore -/

open Filter Set
open scoped Topology ComplexConjugate NNReal

namespace ExteriorDisc

/-- A harmonic coordinate for normal reflection on the exterior of the unit circle. -/
noncomputable def coord (z : ℂ) : ℂ := z + (conj z)⁻¹

theorem coord_radial (z : ℂ) :
    coord z = z * ((1 + (‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [coord, Complex.inv_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq]
  push_cast
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

theorem norm_coord {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖coord z‖ = ‖z‖ + ‖z‖⁻¹ := by
  have h : ‖z‖ ≠ 0 := by linarith
  rw [coord_radial, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  field_simp

theorem strictMonoOn_radius : StrictMonoOn (fun r : ℝ => r + r⁻¹) (Ici 1) := by
  intro x hx y _ hxy
  change 1 ≤ x at hx
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := lt_trans hxp hxy
  have hprod : 1 < x * y :=
    lt_of_lt_of_le (by linarith : 1 < y) (le_mul_of_one_le_left hyp.le hx)
  have hpos := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hprod)
  field_simp
  nlinarith

theorem coord_injOn : InjOn coord {z : ℂ | 1 ≤ ‖z‖} := by
  intro z hz w hw h
  have hnorm := congrArg norm h
  rw [norm_coord hz, norm_coord hw] at hnorm
  have heq : ‖z‖ = ‖w‖ := strictMonoOn_radius.injOn hz hw hnorm
  rw [coord_radial z, coord_radial w, heq] at h
  have hpos : 0 < 1 + (‖w‖ ^ 2)⁻¹ := by positivity
  exact mul_right_cancel₀ (by exact_mod_cast hpos.ne') h

theorem coord_distance {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    ‖coord z - coord w‖ ≤ 2 * ‖z - w‖ := by
  have hnz : z ≠ 0 := by rintro rfl; norm_num at hz
  have hnw : w ≠ 0 := by rintro rfl; norm_num at hw
  have hprod : 1 ≤ ‖z‖ * ‖w‖ := one_le_mul_of_one_le_of_one_le hz hw
  have hid : (conj z)⁻¹ - (conj w)⁻¹ = conj (w - z) / (conj z * conj w) := by
    simp only [map_sub]
    field_simp [hnz, hnw]
  calc
    ‖coord z - coord w‖ = ‖(z-w) + ((conj z)⁻¹ - (conj w)⁻¹)‖ := by
      unfold coord
      congr 1
      ring
    _ ≤ ‖z-w‖ + ‖(conj z)⁻¹ - (conj w)⁻¹‖ := norm_add_le _ _
    _ = ‖z-w‖ + ‖z-w‖ / (‖z‖ * ‖w‖) := by
      rw [hid, norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj,
        Complex.norm_conj, norm_sub_rev w z]
    _ ≤ 2 * ‖z - w‖ := by
      linarith [div_le_self (norm_nonneg (z-w)) hprod]

end ExteriorDisc

end

section

/- AnnularTransfer -/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SynchronousReflection

/-- Transfer the stopped-logarithm estimate for a coordinate separation m
to an estimate for the physical separation d on a finite time horizon. -/
theorem transfer_annular_estimate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (m d : Ω → ℝ≥0 → ℝ) (initial : ℝ) (hi : 0 < initial)
    (hlip : ∀ᵐ ω ∂P, ∀ t, m ω t ≤ 2 * d ω t)
    (hstop : ∀ B : ℝ, initial < B → ∀ δ : ℝ, 0 < δ → δ < B → ∀ N : ℕ,
      P {ω | (∀ t ≤ (N : ℝ≥0), m ω t < B) ∧ ∃ t ≤ (N : ℝ≥0), m ω t < δ} ≤
      ENNReal.ofReal (Real.log (B / initial) / Real.log (B / δ))) :
    ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k N : ℕ,
      P {ω | (∀ t ≤ (N : ℝ≥0), d ω t ≤ R) ∧
        ∃ t ≤ (N : ℝ≥0), d ω t < 1 / ((k : ℝ) + 1)} ≤
      ENNReal.ofReal (C / Real.log ((k : ℝ) + 2)) := by
  intro R
  let B : ℝ := 2 * R + initial + 4
  have hr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hB : 4 ≤ B := by dsimp [B]; linarith
  have hBi : initial < B := by dsimp [B]; linarith
  have hC : 0 ≤ Real.log (B / initial) :=
    Real.log_nonneg ((one_le_div hi).mpr hBi.le)
  refine ⟨Real.log (B / initial), hC, fun k N => ?_⟩
  let δ : ℝ := 2 / ((k : ℝ) + 1)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδB : δ < B := by
    dsimp [δ]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ B by linarith) hk]
  have hden : (k : ℝ) + 2 ≤ B / δ := by
    dsimp [δ]
    rw [div_div_eq_mul_div]
    apply (le_div_iff₀ (by norm_num)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) hk]
  have hlog : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
  apply le_trans _ ((hstop B hBi δ hδ hδB N).trans ?_)
  · apply measure_mono_ae
    filter_upwards [hlip] with ω hω
    rintro ⟨hout, t, ht, hin⟩
    constructor
    · intro s hs
      calc m ω s ≤ 2 * d ω s := hω s
           _ ≤ 2 * R := by gcongr; exact hout s hs
           _ < B := by dsimp [B]; linarith
    · refine ⟨t, ht, (hω t).trans_lt ?_⟩
      simpa only [δ, ← mul_div_assoc, mul_one] using
        mul_lt_mul_of_pos_left hin (by norm_num : (0 : ℝ) < 2)
  · apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_left hC hlog (Real.log_le_log (by positivity) hden)


end SynchronousReflection

end

section

/- PhysicalTransfer -/

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate

namespace ExteriorDisc

theorem norm_frozen_zero_eq_coord (z w : ℂ) :
    ‖frozenDifference z w 0‖ = ‖coord z - coord w‖ := by
  rw [← Complex.norm_conj (frozenDifference z w 0), conj_frozenDifference]
  simp [coord]

private theorem normalized_exterior {c z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : r ≤ ‖z - c‖) : 1 ≤ ‖(z - c) / (r : ℂ)‖ := by
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using (one_le_div hr).mpr hz

/-- The coordinate distance in the units of the original disc. -/
noncomputable def physicalCoordGap (c : ℂ) (r : ℝ) (x y : ℂ) : ℝ :=
  r * ‖frozenDifference ((x - c) / (r : ℂ)) ((y - c) / (r : ℂ)) 0‖

theorem physical_coord_distance_le {c x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hx : r ≤ ‖x - c‖) (hy : r ≤ ‖y - c‖) :
    physicalCoordGap c r x y ≤ 2 * dist x y := by
  unfold physicalCoordGap
  rw [norm_frozen_zero_eq_coord]
  have hdiff : (x-c)/(r : ℂ) - (y-c)/(r : ℂ) = (x-y)/(r : ℂ) := by ring
  calc
    _ ≤ r * (2 * ‖(x-c)/(r : ℂ) - (y-c)/(r : ℂ)‖) :=
      mul_le_mul_of_nonneg_left (coord_distance (normalized_exterior hr hx)
        (normalized_exterior hr hy)) hr.le
    _ = _ := by
      rw [hdiff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm]
      field_simp

theorem physical_coord_gap_pos {c x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hx : r ≤ ‖x - c‖) (hy : r ≤ ‖y - c‖) (hxy : x ≠ y) :
    0 < physicalCoordGap c r x y := by
  unfold physicalCoordGap
  rw [norm_frozen_zero_eq_coord]
  apply mul_pos hr (norm_pos_iff.mpr (sub_ne_zero.mpr ?_))
  intro heq
  have h := coord_injOn (normalized_exterior hr hx) (normalized_exterior hr hy) heq
  exact hxy (sub_left_inj.mp ((div_left_inj' (Complex.ofReal_ne_zero.mpr hr.ne')).mp h))

/-- Convert the unit-coordinate annulus estimate to physical radii. When the
inner radius is at or above the starting gap, the claimed bound is at least one. -/
theorem physical_annulus_of_normalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : Ω → ℝ≥0 → ℝ) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hstop : ∀ (B δ : ℝ), 0 < δ → δ < a → a < B → ∀ T : ℝ≥0,
      P {ω | (∀ t ≤ T, D ω t < B) ∧ ∃ t ≤ T, D ω t < δ} ≤
        ENNReal.ofReal (Real.log (B / a) / Real.log (B / δ))) :
    ∀ B : ℝ, r*a < B → ∀ δ : ℝ, 0 < δ → δ < B → ∀ T : ℝ≥0,
      P {ω | (∀ t ≤ T, r*D ω t < B) ∧ ∃ t ≤ T, r*D ω t < δ} ≤
        ENNReal.ofReal (Real.log (B / (r*a)) / Real.log (B / δ)) := by
  intro B hi δ hδ hδB T
  by_cases hδi : δ < r*a
  · have hn := hstop (B/r) (δ/r) (div_pos hδ hr)
      ((div_lt_iff₀ hr).2 (by simpa [mul_comm] using hδi))
      ((lt_div_iff₀ hr).2 (by simpa [mul_comm] using hi)) T
    rw [div_div, div_div_div_cancel_right₀ hr.ne'] at hn
    refine (measure_mono ?_).trans hn
    rintro ω ⟨hout,t,ht,hlo⟩
    exact ⟨fun s hs => (lt_div_iff₀ hr).2 (by simpa [mul_comm] using hout s hs),
      t,ht,(lt_div_iff₀ hr).2 (by simpa [mul_comm] using hlo)⟩
  · have hp (E : Set Ω) : P E ≤ 1 := by
      simpa using (measure_mono (μ := P) (subset_univ E))
    apply (hp _).trans
    apply ENNReal.one_le_ofReal.mpr
    apply (one_le_div (Real.log_pos ((one_lt_div hδ).2 hδB))).mpr
    apply Real.log_le_log (div_pos (hδ.trans hδB) hδ)
    exact div_le_div_of_nonneg_left (hδ.trans hδB).le (mul_pos hr ha) (le_of_not_gt hδi)

theorem physical_bounds_of_normalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℂ} {c x y : ℂ} {r : ℝ}
    (hr : 0 < r) (hx : r ≤ ‖x - c‖) (hy : r ≤ ‖y - c‖) (hxy : x ≠ y)
    (hext : ∀ᵐ ω ∂P, ∀ t, r ≤ ‖X t ω-c‖ ∧ r ≤ ‖Y t ω-c‖)
    (hstop : let D := fun ω t =>
        ‖frozenDifference ((X t ω-c)/(r : ℂ)) ((Y t ω-c)/(r : ℂ)) 0‖
      let a := ‖frozenDifference ((x-c)/(r : ℂ)) ((y-c)/(r : ℂ)) 0‖
      ∀ (B δ : ℝ), 0 < δ → δ < a → a < B → ∀ T : ℝ≥0,
        P {ω | (∀ t ≤ T, D ω t < B) ∧ ∃ t ≤ T, D ω t < δ} ≤
          ENNReal.ofReal (Real.log (B/a) / Real.log (B/δ))) :
    ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k N : ℕ,
      P {ω | (∀ t ≤ (N : ℝ≥0), dist (X t ω) (Y t ω) ≤ R) ∧
        ∃ t ≤ (N : ℝ≥0), dist (X t ω) (Y t ω) < 1 / ((k : ℝ)+1)} ≤
          ENNReal.ofReal (C / Real.log ((k : ℝ)+2)) := by
  let a := ‖frozenDifference ((x-c)/(r : ℂ)) ((y-c)/(r : ℂ)) 0‖
  let D := fun ω t => ‖frozenDifference ((X t ω-c)/(r : ℂ)) ((Y t ω-c)/(r : ℂ)) 0‖
  have hi : 0 < r*a := physical_coord_gap_pos hr hx hy hxy
  have ha : 0 < a := (mul_pos_iff_of_pos_left hr).mp hi
  apply SynchronousReflection.transfer_annular_estimate P (fun ω t => r*D ω t) _ (r*a) hi
  · filter_upwards [hext] with ω h t
    exact physical_coord_distance_le hr (h t).1 (h t).2
  · intro B hB δ hδ hδB N
    exact physical_annulus_of_normalized D hr ha hstop B hB δ hδ hδB N

end ExteriorDisc

end

section

/- ConditionalBlock -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace ExteriorDisc

/-- An independent increment can be averaged with the past parameter held fixed. -/
theorem independent_parameter_bias {Ω S Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → S} {Y : Ω → Z} (mX : AEMeasurable X P) (mY : AEMeasurable Y P)
    (hind : X ⟂ᵢ[P] Y) {F : S × Z → ℝ} (mF : Measurable F) {C D : ℝ}
    (hC : ∀ p, |F p| ≤ C) (hD : ∀ x, |∫ ω, F (x,Y ω) ∂P| ≤ D) :
    |∫ ω, F (X ω, Y ω) ∂P| ≤ D := by
  have hx : HasLaw X (P.map X) P := ⟨mX, rfl⟩
  have hy : HasLaw Y (P.map Y) P := ⟨mY, rfl⟩
  let : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map mX
  let : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map mY
  have hxy := hind.hasLaw_prod hx hy
  have hi : Integrable F ((P.map X).prod (P.map Y)) :=
    (integrable_const C).mono' mF.aestronglyMeasurable (ae_of_all _ hC)
  have heq := hxy.integral_comp mF.aestronglyMeasurable
  simp only [Function.comp_apply] at heq
  rw [heq, integral_prod _ hi]
  have hr (x : S) : |∫ y, F (x,y) ∂(P.map Y)| ≤ D := by
    have hfy : Measurable (fun y => F (x,y)) := mF.comp measurable_prodMk_left
    have h := hy.integral_comp hfy.aestronglyMeasurable
    simp only [Function.comp_apply] at h
    rw [← h]
    exact hD x
  simpa using norm_integral_le_of_norm_le_const (μ := P.map X) (C := D)
    (f := fun x => ∫ y, F (x,y) ∂(P.map Y)) (ae_of_all _ hr)

/-- Frozen Brownian increments at measurable random annular positions have the same
uniform bias bound as at fixed positions, including a measurable past stopping flag. -/
theorem active_brownian_block_bias {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsPreBrownianReal U P) (hV : IsPreBrownianReal V P)
    (hUV : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω)) {s t : ℝ≥0} (hst : s < t)
    {X : Ω → S} (hX : AEMeasurable X P)
    (hind : X ⟂ᵢ[P] (fun ω => Complex.mk (U t ω - U s ω) (V t ω - V s ω)))
    {x y : S → ℂ} (mx : Measurable x) (my : Measurable y) {active : Set S}
    (ha : MeasurableSet active) {R ε : ℝ} (hε : 0 < ε) (hR : ε ≤ R)
    (hx : ∀ p ∈ active, 1 ≤ ‖x p‖) (hy : ∀ p ∈ active, 1 ≤ ‖y p‖)
    (hlo : ∀ p ∈ active, ε ≤ ‖frozenDifference (x p) (y p) 0‖)
    (hhi : ∀ p ∈ active, ‖frozenDifference (x p) (y p) 0‖ ≤ R) :
    |∫ ω, active.indicator (fun p => clippedLog R ε (x p) (y p)
      (Complex.mk (U t ω - U s ω) (V t ω - V s ω)) - clippedLog R ε (x p) (y p) 0)
      (X ω) ∂P| ≤
      (2*annulusLogBound R ε * (∫ z : ℂ, ‖z‖^4 ∂stdGaussian ℂ)) *
      ((t : ℝ)-s)^2 / (min (1/2) (ε/8))^4 := by
  classical
  let Y (ω : Ω) := Complex.mk (U t ω - U s ω) (V t ω - V s ω)
  let F (p : S × ℂ) := active.indicator
    (fun a => clippedLog R ε (x a) (y a) p.2 - clippedLog R ε (x a) (y a) 0) p.1
  have mY : AEMeasurable Y P := by
    unfold Y
    simp_rw [Complex.mk_eq_add_mul_I]
    have := hU.aemeasurable t
    have := hU.aemeasurable s
    have := hV.aemeasurable t
    have := hV.aemeasurable s
    fun_prop
  have mF : Measurable F := by
    have heq : F = (Prod.fst ⁻¹' active).indicator (fun p : S × ℂ =>
        clippedLog R ε (x p.1) (y p.1) p.2 - clippedLog R ε (x p.1) (y p.1) 0) := by
      funext p
      by_cases h : p.1 ∈ active <;> simp [F, h]
    rw [heq]
    apply Measurable.indicator _ (measurable_fst ha)
    unfold clippedLog frozenDifference
    fun_prop
  refine independent_parameter_bias (F := F) hX mY hind mF
    (C := 2*annulusLogBound R ε) (fun p => ?_) (fun p => ?_)
  · by_cases hp : p.1 ∈ active
    · simp only [F, indicator_of_mem hp]
      apply (abs_sub _ _).trans
      linarith [abs_clippedLog_le hε hR (x p.1) (y p.1) p.2,
        abs_clippedLog_le hε hR (x p.1) (y p.1) 0]
    · simp only [F, indicator_of_notMem hp, abs_zero]
      unfold annulusLogBound
      positivity
  · by_cases hp : p ∈ active
    · simp only [F, hp, indicator_of_mem]
      have hi : Integrable (fun ω => clippedLog R ε (x p) (y p) (Y ω)) P :=
        (integrable_const (annulusLogBound R ε)).mono'
          ((measurable_clippedLog R ε (x p) (y p)).comp_aemeasurable mY).aestronglyMeasurable
          (ae_of_all _ fun ω => abs_clippedLog_le hε hR _ _ _)
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
      exact brownian_frozen_block_bias hU hV hUV hst (hx p hp) (hy p hp) hε (hlo p hp) (hhi p hp)
    · simp only [F, indicator_of_notMem hp, integral_zero, abs_zero]
      unfold annulusLogBound
      positivity

end ExteriorDisc

end

section

/- SampledAnnulus -/

open Filter Set
open scoped NNReal Topology

namespace ExteriorDisc

private theorem stop_exists (N : ℕ) (bad : ℕ → Prop) : ∃ k, N ≤ k ∨ bad k := ⟨N, Or.inl le_rfl⟩

noncomputable def firstStop (N : ℕ) (bad : ℕ → Prop) : ℕ := by
  classical exact Nat.find (stop_exists N bad)

theorem firstStop_le (N : ℕ) (bad : ℕ → Prop) : firstStop N bad ≤ N := by
  classical exact Nat.find_min' (stop_exists N bad) (Or.inl le_rfl)

theorem firstStop_le_of_bad (N : ℕ) (bad : ℕ → Prop) {i : ℕ} (h : bad i) : firstStop N bad ≤ i := by
  classical exact Nat.find_min' (stop_exists N bad) (Or.inr h)

theorem firstStop_spec (N : ℕ) (bad : ℕ → Prop) : firstStop N bad = N ∨ bad (firstStop N bad) := by
  classical
  rcases Nat.find_spec (stop_exists N bad) with h | h
  · exact Or.inl (le_antisymm (firstStop_le N bad) h)
  · exact Or.inr h

theorem active_at_left (N : ℕ) (bad : ℕ → Prop) (i : ℕ) :
    i < firstStop N bad ↔ i < N ∧ ∀ j ≤ i, ¬bad j := by
  constructor
  · intro h
    exact ⟨h.trans_le (firstStop_le N bad), fun j hj hb =>
      (not_le.mpr h) ((firstStop_le_of_bad N bad hb).trans hj)⟩
  · rintro ⟨hi,h⟩
    by_contra! hk
    rcases firstStop_spec N bad with heq | heq
    · omega
    · exact h _ hk heq

theorem stopped_telescope (N : ℕ) (bad : ℕ → Prop) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range N, if i < firstStop N bad then f (i+1)-f i else 0) =
      f (firstStop N bad)-f 0 := by
  classical
  have hset : (Finset.range N).filter (· < firstStop N bad) = Finset.range (firstStop N bad) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun h => h.trans_le (firstStop_le N bad)
  rw [← Finset.sum_filter, hset, Finset.sum_range_sub]

theorem grid_covers (T : ℝ≥0) {v : ℝ≥0} (hv : v ≤ T) (n : ℕ) :
    ∃ i < n+1, v ∈ Icc (gridTime T n i) (gridTime T n (i+1)) := by
  have he : ∃ i, v ≤ gridTime T n (i+1) := ⟨n, by simpa only [gridTime_end] using hv⟩
  let i := Nat.find he
  have hi : i ≤ n := Nat.find_min' he (by simpa only [gridTime_end] using hv)
  refine ⟨i, by omega, ?_, Nat.find_spec he⟩
  rcases Nat.eq_zero_or_pos i with hi0 | hip
  · simp [hi0,gridTime]
  · have hm : ¬v ≤ gridTime T n (i-1+1) := Nat.find_min he (by omega : i-1 < i)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hm
    exact (lt_of_not_ge hm).le

theorem eventually_grid_below {m : ℝ≥0 → ℝ} (hm : Continuous m) {T : ℝ≥0} {δ : ℝ}
    (hhit : ∃ t ≤ T, m t < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ i < n+1, m (gridTime T n i) < δ := by
  obtain ⟨t,ht,hd⟩ := hhit
  let η := (δ-m t)/2
  have hη : 0 < η := by dsimp [η]; linarith
  filter_upwards [uniform_mesh_oscillation hm T hη] with n h
  obtain ⟨i,hi,ht'⟩ := grid_covers T ht n
  have hinc := gridTime_mono T n (Nat.le_succ i)
  have ho := h i hi _ (left_mem_Icc.mpr hinc) _ ht'
  rw [Real.dist_eq] at ho
  exact ⟨i,hi,by dsimp [η] at ho; linarith [(abs_le.mp ho).2]⟩

noncomputable def annulusStop (T : ℝ≥0) (δ B : ℝ) (m : ℝ≥0 → ℝ) (e : ℕ → ℕ → ℝ) (n : ℕ) : ℕ :=
  firstStop (n+1) (fun i => m (gridTime T n i) ≤ δ ∨ B ≤ m (gridTime T n i) ∨
    1 < ∑ j ∈ Finset.range i, e n j)

theorem eventually_terminal_low {m : ℝ≥0 → ℝ} (hm : Continuous m) {T : ℝ≥0} {δ B : ℝ}
    {e : ℕ → ℕ → ℝ} (he : ∀ n i, 0 ≤ e n i)
    (hvan : Tendsto (fun n => ∑ j ∈ Finset.range (n+1), e n j) atTop (𝓝 0))
    (hout : ∀ t ≤ T, m t < B) (hhit : ∃ t ≤ T, m t < δ) :
    ∀ᶠ n : ℕ in atTop, m (gridTime T n (annulusStop T δ B m e n)) ≤ δ := by
  filter_upwards [eventually_grid_below hm hhit, hvan.eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with n hlow herr
  let bad := fun i => m (gridTime T n i) ≤ δ ∨ B ≤ m (gridTime T n i) ∨
    1 < ∑ j ∈ Finset.range i, e n j
  let k := firstStop (n+1) bad
  obtain ⟨i,hi,hm'⟩ := hlow
  have hki : k ≤ i := firstStop_le_of_bad _ _ (Or.inl hm'.le : bad i)
  have hkN : k < n+1 := hki.trans_lt hi
  have hk : bad k := (firstStop_spec (n+1) bad).resolve_left (by omega)
  rcases hk with h | h | h
  · exact h
  · have ht : gridTime T n k ≤ T := by simpa only [gridTime_end] using gridTime_mono T n hkN.le
    exact (not_le.mpr (hout _ ht) h).elim
  · have hs : (∑ j ∈ Finset.range k, e n j) ≤ ∑ j ∈ Finset.range (n+1), e n j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN.le) (fun j _ _ => he n j)
    linarith

theorem negative_terminal_tendsto_zero {m z : ℝ≥0 → ℝ} (hz : Continuous z) {T : ℝ≥0}
    {δ B : ℝ} {e : ℕ → ℕ → ℝ} (hz0 : 0 ≤ z 0)
    (hsafe : ∀ t, δ < m t → m t < B → 0 ≤ z t) :
    Tendsto (fun n => max (-z (gridTime T n (annulusStop T δ B m e n))) 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [uniform_mesh_oscillation hz T (by linarith : 0 < η/2)] with n hosc
  let bad := fun i => m (gridTime T n i) ≤ δ ∨ B ≤ m (gridTime T n i) ∨
    1 < ∑ j ∈ Finset.range i, e n j
  let k := firstStop (n+1) bad
  change dist (max (-(z (gridTime T n k))) 0) 0 < η
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _), max_lt_iff]
  refine ⟨?_,hη⟩
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · simp [h0,gridTime]
    linarith
  · let i := k-1
    have hik : i+1=k := Nat.sub_add_cancel (by omega : 1 ≤ k)
    have hlt : i < k := by omega
    have hs := (active_at_left (n+1) bad i).mp hlt
    have hgood := hs.2 i le_rfl
    have hlo : δ < m (gridTime T n i) := lt_of_not_ge (fun h => hgood (Or.inl h))
    have hhi : m (gridTime T n i) < B := lt_of_not_ge (fun h => hgood (Or.inr (Or.inl h)))
    have hinc := gridTime_mono T n (Nat.le_succ i)
    have ho := hosc i hs.1 _ (left_mem_Icc.mpr hinc) _ (right_mem_Icc.mpr hinc)
    rw [hik,Real.dist_eq] at ho
    linarith [(abs_le.mp ho).2, hsafe _ hlo hhi]

end ExteriorDisc

end

section

/- GridGate -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace ExteriorDisc

abbrev GridState := ℂ × ℂ × ℂ
abbrev GridHistory := ℕ → GridState

noncomputable def stateDistance (a : GridState) : ℝ := ‖frozenDifference a.1 a.2.1 0‖
noncomputable def sampleValue (B δ : ℝ) (a : GridState) := clippedLog B δ a.1 a.2.1 0
noncomputable def sampleFrozen (B δ : ℝ) (a b : GridState) :=
  clippedLog B δ a.1 a.2.1 (b.2.2-a.2.2)
noncomputable def sampleError (B δ : ℝ) (H : GridHistory) (i : ℕ) :=
  |sampleValue B δ (H (i+1)) - sampleFrozen B δ (H i) (H (i+1))|
def leftHistory (H : GridHistory) (i : ℕ) : GridHistory := fun j => H (min j i)

noncomputable def gridBad (B δ : ℝ) (H : GridHistory) (i : ℕ) : Prop :=
  stateDistance (H i) ≤ δ ∨ B ≤ stateDistance (H i) ∨
    1 < ∑ j ∈ Finset.range i, sampleError B δ H j

def gridGate (B δ : ℝ) (i : ℕ) : Set GridHistory :=
  {H | 1 ≤ ‖(H i).1‖ ∧ 1 ≤ ‖(H i).2.1‖ ∧ ∀ j ≤ i, ¬gridBad B δ H j}

theorem measurable_stateDistance : Measurable stateDistance := by
  unfold stateDistance frozenDifference
  fun_prop

theorem measurable_sampleValue (B δ : ℝ) : Measurable (sampleValue B δ) := by
  unfold sampleValue clippedLog frozenDifference
  fun_prop

theorem measurable_sampleFrozen (B δ : ℝ) :
    Measurable (fun p : GridState × GridState => sampleFrozen B δ p.1 p.2) := by
  unfold sampleFrozen clippedLog frozenDifference
  fun_prop

theorem measurable_sampleError (B δ : ℝ) (i : ℕ) :
    Measurable (fun H => sampleError B δ H i) := by
  unfold sampleError sampleFrozen sampleValue clippedLog frozenDifference
  fun_prop

theorem measurable_gridGate (B δ : ℝ) (i : ℕ) : MeasurableSet (gridGate B δ i) := by
  have mb (j : ℕ) : MeasurableSet {H : GridHistory | gridBad B δ H j} := by
    unfold gridBad
    have hdist : Measurable (fun H : GridHistory => stateDistance (H j)) :=
      measurable_stateDistance.comp (measurable_pi_apply j : Measurable (fun H : GridHistory => H j))
    have hsum : Measurable (fun H => ∑ k ∈ Finset.range j, sampleError B δ H k) :=
      Finset.measurable_fun_sum _ (fun k _ => measurable_sampleError B δ k)
    refine (measurableSet_le hdist measurable_const).union
      ((measurableSet_le measurable_const hdist).union
        (measurableSet_lt (measurable_const (a := (1 : ℝ))) hsum))
  unfold gridGate
  have h1 : Measurable (fun H : GridHistory => ‖(H i).1‖) := by fun_prop
  have h2 : Measurable (fun H : GridHistory => ‖(H i).2.1‖) := by fun_prop
  refine (measurableSet_le measurable_const h1).inter
    ((measurableSet_le measurable_const h2).inter ?_)
  change MeasurableSet {H : GridHistory | ∀ j, j ≤ i → ¬ gridBad B δ H j}
  simp only [Set.ofPred_forall]
  exact .iInter fun j => .iInter fun _ => (mb j).compl

theorem leftHistory_bad_iff (B δ : ℝ) (H : GridHistory) {i j : ℕ} (hj : j ≤ i) :
    gridBad B δ (leftHistory H i) j ↔ gridBad B δ H j := by
  have he : (∑ k ∈ Finset.range j, sampleError B δ (leftHistory H i) k) =
      ∑ k ∈ Finset.range j, sampleError B δ H k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_range.mp hk
    simp [sampleError, leftHistory, min_eq_left (by omega : k ≤ i), min_eq_left (by omega : k+1 ≤ i)]
  simp only [gridBad, he,leftHistory,min_eq_left hj]

theorem leftHistory_mem_gate (B δ : ℝ) (H : GridHistory) {i N : ℕ} (hi : i < N)
    (hx : 1 ≤ ‖(H i).1‖) (hy : 1 ≤ ‖(H i).2.1‖) :
    leftHistory H i ∈ gridGate B δ i ↔ i < firstStop N (gridBad B δ H) := by
  rw [active_at_left]
  change (1 ≤ ‖(H (min i i)).1‖ ∧ 1 ≤ ‖(H (min i i)).2.1‖ ∧ _) ↔ _
  simp only [min_self, hx, hy, hi, true_and]
  exact forall_congr' fun j => forall_congr' fun h => not_congr (leftHistory_bad_iff _ _ _ h)

theorem state_gate_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : ℝ≥0 → Ω → ℝ} (hU : IsPreBrownianReal U P) (hV : IsPreBrownianReal V P)
    (hUV : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω)) {s t : ℝ≥0} (hst : s < t)
    (H : Ω → GridHistory) (hH : AEMeasurable H P)
    (hind : H ⟂ᵢ[P] (fun ω => Complex.mk (U t ω - U s ω) (V t ω - V s ω)))
    (i : ℕ) {B δ : ℝ} (hδ : 0 < δ) (hB : δ ≤ B) :
    |∫ ω, (gridGate B δ i).indicator (fun A =>
      clippedLog B δ (A i).1 (A i).2.1 (Complex.mk (U t ω-U s ω) (V t ω-V s ω)) -
        clippedLog B δ (A i).1 (A i).2.1 0) (H ω) ∂P| ≤
      (2*annulusLogBound B δ * (∫ z : ℂ, ‖z‖^4 ∂stdGaussian ℂ)) *
      ((t : ℝ)-s)^2 / (min (1/2) (δ/8))^4 := by
  apply active_brownian_block_bias hU hV hUV hst hH hind (by fun_prop) (by fun_prop)
    (measurable_gridGate B δ i) hδ hB
  · exact fun p hp => hp.1
  · exact fun p hp => hp.2.1
  · intro p hp
    exact (lt_of_not_ge fun h => hp.2.2 i le_rfl (Or.inl h)).le
  · intro p hp
    exact (lt_of_not_ge fun h => hp.2.2 i le_rfl (Or.inr (Or.inl h))).le

end ExteriorDisc

end

section

/- GridExpectation -/

open Filter MeasureTheory
open scoped Topology

namespace ExteriorDisc

/-- The number of complete grid steps grows linearly, so a uniform quadratic
time-step bias gives a vanishing expected total frozen increment. -/
theorem total_grid_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : ℕ → ℕ → Ω → ℝ) (C : ℝ)
    (hi : ∀ n i, i < n+1 → Integrable (F n i) P)
    (hb : ∀ n i, i < n+1 → |∫ ω, F n i ω ∂P| ≤ C/((n : ℝ)+1)^2) :
    ∀ n, |∫ ω, ∑ i ∈ Finset.range (n+1), F n i ω ∂P| ≤ C/((n : ℝ)+1) := by
  intro n
  rw [integral_finsetSum _ fun i h => hi n i (Finset.mem_range.mp h)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), C/((n : ℝ)+1)^2 :=
      Finset.sum_le_sum fun i h => hb n i (Finset.mem_range.mp h)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp [(by positivity : ((n : ℝ)+1) ≠ 0)]

end ExteriorDisc

end

section

/- GridStopping -/

open Filter MeasureTheory
open scoped Topology

namespace ExteriorDisc

/-- Checking accumulated error at the left endpoint of each interval leaves
at most one overshoot beyond the cap. -/
theorem sum_capped_error (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) {K : ℝ} (hK : ∀ i, e i ≤ K)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, if (∑ j ∈ Finset.range i, e j) ≤ 1 then e i else 0) ≤ 1+K := by
  induction n with
  | zero => simpa using (show (0 : ℝ) ≤ 1+K by linarith [he 0,hK 0])
  | succ n ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h
    · have hu : (∑ i ∈ Finset.range n, if (∑ j ∈ Finset.range i, e j) ≤ 1 then e i else 0)
            ≤ ∑ i ∈ Finset.range n, e i := by
        apply Finset.sum_le_sum
        intro i hi
        split_ifs <;> simp [he]
      linarith [hK n]
    · simpa using ih

/-- A grid process can stop on its observed cumulative error. This produces
an integrable dominating constant without a moment bound on a regulator. -/
theorem stopped_grid_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A F e : ℕ → ℕ → Ω → ℝ) (C K : ℝ)
    (ha : ∀ n i, i < n+1 → Integrable (A n i) P)
    (hf : ∀ n i, i < n+1 → Integrable (F n i) P)
    (hb : ∀ n i, i < n+1 → |∫ ω, F n i ω ∂P| ≤ C/((n : ℝ)+1)^2)
    (he : ∀ n i ω, 0 ≤ e n i ω ∧ e n i ω ≤ K)
    (hcompare : ∀ n i ω, |A n i ω - F n i ω| ≤
      if (∑ j ∈ Finset.range i, e n j ω) ≤ 1 then e n i ω else 0)
    (hvanish : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range (n+1), e n i ω) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ∑ i ∈ Finset.range (n+1), A n i ω ∂P) atTop (𝓝 0) := by
  let D n (ω : Ω) := ∑ i ∈ Finset.range (n+1), (A n i ω - F n i ω)
  have hd (n : ℕ) : Integrable (D n) P := integrable_finsetSum _ fun i hi =>
    (ha n i (Finset.mem_range.mp hi)).sub (hf n i (Finset.mem_range.mp hi))
  have hE (n : ℕ) (ω : Ω) : |D n ω| ≤
      ∑ i ∈ Finset.range (n+1), if (∑ j ∈ Finset.range i, e n j ω) ≤ 1 then e n i ω else 0 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hcompare n i ω)
  have hdom n (ω : Ω) : |D n ω| ≤ 1+K := (hE n ω).trans
    (sum_capped_error (fun i => e n i ω) (fun i => (he n i ω).1) (fun i => (he n i ω).2) _)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 0) := by
    filter_upwards [hvanish] with ω hω
    have hd' (n : ℕ) : |D n ω| ≤ ∑ i ∈ Finset.range (n+1), e n i ω := by
      refine (hE n ω).trans (Finset.sum_le_sum fun i _ => ?_)
      split_ifs <;> simp [(he n i ω).1]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hω.neg) hω
    · exact fun n => (abs_le.mp (hd' n)).1
    · exact fun n => (abs_le.mp (hd' n)).2
  have hD := tendsto_integral_of_dominated_convergence
    (μ := P) (F := D) (f := fun _ => (0 : ℝ)) (fun _ => 1+K)
    (fun n => (hd n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hdom n)) hlim
  simp only [integral_zero] at hD
  have hC : Tendsto (fun n : ℕ => C/((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_const_nhds (x := C)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have small := total_grid_bias F C hf hb
  have hF : Tendsto (fun n => ∫ ω, ∑ i ∈ Finset.range (n+1), F n i ω ∂P) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hC.neg) hC
    · exact fun n => (abs_le.mp (small n)).1
    · exact fun n => (abs_le.mp (small n)).2
  have hg := hD.add hF
  simp only [add_zero] at hg
  refine hg.congr fun n => ?_
  rw [← integral_add (hd n) (integrable_finsetSum _ fun i hi => hf n i (Finset.mem_range.mp hi))]
  congr 1
  funext ω
  simp [D, Finset.sum_sub_distrib]

end ExteriorDisc

end

section

/- StoppedTest -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ExteriorDisc

noncomputable def actualStep (B δ : ℝ) (H : GridHistory) (i : ℕ) : ℝ := by
  classical exact if leftHistory H i ∈ gridGate B δ i then
    sampleValue B δ (H (i+1))-sampleValue B δ (H i) else 0

noncomputable def frozenStep (B δ : ℝ) (H : GridHistory) (i : ℕ) : ℝ := by
  classical exact if leftHistory H i ∈ gridGate B δ i then
    sampleFrozen B δ (H i) (H (i+1))-sampleValue B δ (H i) else 0

noncomputable def terminalValue (B δ : ℝ) (n : ℕ) (H : GridHistory) : ℝ :=
  sampleValue B δ (H (firstStop (n+1) (gridBad B δ H)))

noncomputable def pathSamples (T : ℝ≥0) (p q w : ℝ≥0 → ℂ) (n : ℕ) : GridHistory :=
  fun i => let t := gridTime T n i; (p t,q t,w t)

theorem measurable_leftHistory (i : ℕ) : Measurable (fun H => leftHistory H i) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply (min j i)

private theorem measurable_steps (B δ : ℝ) (i : ℕ) :
    Measurable (fun H => actualStep B δ H i) ∧ Measurable (fun H => frozenStep B δ H i) := by
  have hset := (measurable_leftHistory i) (measurable_gridGate B δ i)
  have mi : Measurable (fun H : GridHistory => H i) := measurable_pi_apply i
  have mj : Measurable (fun H : GridHistory => H (i+1)) := measurable_pi_apply (i+1)
  constructor
  · apply Measurable.ite hset _ measurable_const
    exact ((measurable_sampleValue B δ).comp mj).sub ((measurable_sampleValue B δ).comp mi)
  · apply Measurable.ite hset _ measurable_const
    exact ((measurable_sampleFrozen B δ).comp (mi.prodMk mj)).sub ((measurable_sampleValue B δ).comp mi)

theorem terminal_mean_of_gate_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H : ℕ → Ω → GridHistory) (mH : ∀ n, AEMeasurable (H n) P)
    {B δ initial C : ℝ} (hδ : 0 < δ) (hB : δ ≤ B)
    (hext : ∀ᵐ ω ∂P, ∀ n i, 1 ≤ ‖(H n ω i).1‖ ∧ 1 ≤ ‖(H n ω i).2.1‖)
    (hinit : ∀ᵐ ω ∂P, ∀ n, sampleValue B δ (H n ω 0) = initial)
    (hbias : ∀ n i, i < n+1 → |∫ ω, frozenStep B δ (H n ω) i ∂P| ≤ C/((n : ℝ)+1)^2)
    (herror : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range (n+1), sampleError B δ (H n ω) i)
      atTop (𝓝 0)) :
    (∀ n, Integrable (fun ω => terminalValue B δ n (H n ω)) P) ∧
      Tendsto (fun n => ∫ ω, terminalValue B δ n (H n ω) ∂P) atTop (𝓝 initial) := by
  classical
  let A n i (ω : Ω) := actualStep B δ (H n ω) i
  let F n i (ω : Ω) := frozenStep B δ (H n ω) i
  let e n i (ω : Ω) := sampleError B δ (H n ω) i
  let K := 2*annulusLogBound B δ
  have hval (a : GridState) : |sampleValue B δ a| ≤ annulusLogBound B δ :=
    abs_clippedLog_le hδ hB _ _ _
  have hfro (a b : GridState) : |sampleFrozen B δ a b| ≤ annulusLogBound B δ :=
    abs_clippedLog_le hδ hB _ _ _
  have hdiff {a b : ℝ} (ha : |a| ≤ annulusLogBound B δ) (hb : |b| ≤ annulusLogBound B δ) :
      |a-b| ≤ K := (abs_sub _ _).trans <| by dsimp [K]; linarith
  have hK : 0 ≤ K := (abs_nonneg _).trans (hdiff (hval (0,0,0)) (hval (0,0,0)))
  have ha (n i : ℕ) : Integrable (A n i) P := by
    have hm := ((measurable_steps B δ i).1.comp_aemeasurable (mH n)).aestronglyMeasurable
    refine (integrable_const K).mono' hm (ae_of_all _ fun ω => ?_)
    change |actualStep B δ (H n ω) i| ≤ K
    unfold actualStep
    split_ifs <;> first | exact hdiff (hval _) (hval _) | simpa using hK
  have hf (n i : ℕ) : Integrable (F n i) P := by
    have hm := ((measurable_steps B δ i).2.comp_aemeasurable (mH n)).aestronglyMeasurable
    refine (integrable_const K).mono' hm (ae_of_all _ fun ω => ?_)
    change |frozenStep B δ (H n ω) i| ≤ K
    unfold frozenStep
    split_ifs <;> first | exact hdiff (hfro _ _) (hval _) | simpa using hK
  have he (n i : ℕ) (ω : Ω) : 0 ≤ e n i ω ∧ e n i ω ≤ K :=
    ⟨abs_nonneg _, hdiff (hval _) (hfro _ _)⟩
  have hcmp (n i : ℕ) (ω : Ω) : |A n i ω - F n i ω| ≤
      if (∑ j ∈ Finset.range i, e n j ω) ≤ 1 then e n i ω else 0 := by
    by_cases h : leftHistory (H n ω) i ∈ gridGate B δ i
    · have hn := (leftHistory_bad_iff B δ (H n ω) (i := i) le_rfl).not.mp (h.2.2 i le_rfl)
      have hc : (∑ j ∈ Finset.range i, e n j ω) ≤ 1 := le_of_not_gt (fun hh => hn (Or.inr (Or.inr hh)))
      rw [if_pos hc]
      simp [A,F,actualStep,frozenStep,h,e,sampleError]
    · simp only [A,F,actualStep,frozenStep,if_neg h,sub_zero,abs_zero]
      split_ifs <;> first | exact (he _ _ _).1 | exact le_rfl
  have hdrift := stopped_grid_drift A F e C K (fun n i _ => ha n i) (fun n i _ => hf n i)
    hbias he hcmp herror
  have htel (n : ℕ) : (fun ω => terminalValue B δ n (H n ω)) =ᵐ[P]
      (fun ω => initial + ∑ i ∈ Finset.range (n+1), A n i ω) := by
    filter_upwards [hext, hinit] with ω hω h0
    have ht := stopped_telescope (n+1) (gridBad B δ (H n ω)) (fun i => sampleValue B δ (H n ω i))
    change sampleValue B δ ((H n ω) (firstStop (n+1) (gridBad B δ (H n ω)))) = _
    rw [← (h0 n)]
    have hsum : (∑ i ∈ Finset.range (n+1), A n i ω) =
        ∑ i ∈ Finset.range (n+1), if i < firstStop (n+1) (gridBad B δ (H n ω)) then
          sampleValue B δ (H n ω (i+1))-sampleValue B δ (H n ω i) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [A,actualStep,leftHistory_mem_gate _ _ _ (Finset.mem_range.mp hi) (hω n i).1 (hω n i).2]
    rw [hsum,ht]
    ring
  have hs (n : ℕ) : Integrable (fun ω => ∑ i ∈ Finset.range (n+1), A n i ω) P :=
    integrable_finsetSum _ fun i _ => ha n i
  refine ⟨fun n => ((integrable_const initial).add (hs n)).congr (htel n).symm, ?_⟩
  have htot := (tendsto_const_nhds (x := initial)).add hdrift
  simp only [add_zero] at htot
  refine htot.congr fun n => ?_
  rw [integral_congr_ae (htel n), integral_add (integrable_const initial) (hs n), integral_const,
    probReal_univ, one_smul]

end ExteriorDisc

end

section

/- ScaledGridGate -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExteriorDisc

/-- Scaling both Brownian coordinates by λ multiplies the fourth-order
one-step bound by λ^4, on the original grid of times. -/
theorem scaled_state_gate_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsPreBrownianReal U P) (hV : IsPreBrownianReal V P)
    (hUV : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω)) {s t : ℝ≥0} (hst : s < t)
    (H : Ω → GridHistory) (hH : AEMeasurable H P)
    (hind : H ⟂ᵢ[P] (fun ω => Complex.mk (U t ω - U s ω) (V t ω - V s ω)))
    {scale : ℝ} (hscalePos : 0 < scale) (i : ℕ) {B δ : ℝ} (hδ : 0 < δ) (hB : δ ≤ B) :
    |∫ ω, (gridGate B δ i).indicator (fun A =>
      clippedLog B δ (A i).1 (A i).2.1 (Complex.mk (scale*(U t ω-U s ω)) (scale*(V t ω-V s ω))) -
        clippedLog B δ (A i).1 (A i).2.1 0) (H ω) ∂P| ≤
      (2*annulusLogBound B δ * (∫ z : ℂ, ‖z‖^4 ∂stdGaussian ℂ)) *
      ((t : ℝ)-s)^2 * scale^4 / (min (1/2) (δ/8))^4 := by
  let a : ℝ≥0 := ⟨scale,hscalePos.le⟩
  let d := a^2
  have ha : 0 < a := hscalePos
  have hd : 0 < d := sq_pos_of_pos ha
  have hdReal : (d : ℝ) = scale^2 := rfl
  have hd' : (d⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero hd.ne'
  have hscale : (Real.sqrt ((d⁻¹ : ℝ≥0) : ℝ))⁻¹ = scale := by
    rw [NNReal.coe_inv, Real.sqrt_inv, inv_inv, hdReal, Real.sqrt_sq hscalePos.le]
  have hcancel (x : ℝ≥0) : d⁻¹ * (d*x) = x := by rw [← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]
  let A := fun (u : ℝ≥0 → Ω → ℝ) (v : ℝ≥0) (ω : Ω) => scale * u (d⁻¹*v) ω
  have hU' : IsPreBrownianReal (A U) P := by simpa only [A,hscale] using hU.smul hd'
  have hV' : IsPreBrownianReal (A V) P := by simpa only [A,hscale] using hV.smul hd'
  have hM : Measurable (fun (v : ℝ≥0 → ℝ) x => scale * v (d⁻¹*x)) :=
    measurable_pi_lambda _ fun x => measurable_const.mul (measurable_pi_apply (d⁻¹*x))
  have hUV' : (fun ω x => A U x ω) ⟂ᵢ[P] (fun ω x => A V x ω) := hUV.comp hM hM
  have hZ : Measurable (fun z : ℂ => Complex.mk (scale*z.re) (scale*z.im)) := by
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  have hind' : H ⟂ᵢ[P] (fun ω => Complex.mk (A U (d*t) ω - A U (d*s) ω)
    (A V (d*t) ω - A V (d*s) ω)) := by
    simp only [A, hcancel, ← mul_sub]
    exact hind.comp measurable_id hZ
  have hp := state_gate_bias hU' hV' hUV' (mul_lt_mul_of_pos_left hst hd) H hH hind' i hδ hB
  simp only [A,hcancel,← mul_sub,NNReal.coe_mul] at hp
  refine hp.trans (le_of_eq ?_)
  rw [hdReal]
  ring

end ExteriorDisc

end

section

/- ScaledMesh -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace ExteriorDisc

/-- Applying the scaled Gaussian estimate on every active grid interval
gives a single mesh constant for a fixed physical horizon. -/
theorem scaled_mesh_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : ℝ≥0 → Ω → ℝ} (hU : IsPreBrownianReal U P) (hV : IsPreBrownianReal V P)
    (hUV : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω))
    (p q w : Ω → ℝ≥0 → ℂ) (mp : ∀ t, AEMeasurable (fun ω => p ω t) P)
    (mq : ∀ t, AEMeasurable (fun ω => q ω t) P)
    (mw : ∀ t, AEMeasurable (fun ω => w ω t) P)
    {scale : ℝ} (hscale : 0 < scale) (hw : ∀ s t, ∀ᵐ ω ∂P, w ω t-w ω s =
      Complex.mk (scale*(U t ω-U s ω)) (scale*(V t ω-V s ω)))
    {B δ : ℝ} (hδ : 0 < δ) (hB : δ ≤ B) {T : ℝ≥0} (hT : 0 < T)
    (hind : ∀ n i, i < n+1 →
      (fun ω => leftHistory (pathSamples T (p ω) (q ω) (w ω) n) i) ⟂ᵢ[P]
      (fun ω => Complex.mk (U (gridTime T n (i+1)) ω - U (gridTime T n i) ω)
        (V (gridTime T n (i+1)) ω - V (gridTime T n i) ω))) :
    ∃ C : ℝ, ∀ n i, i < n+1 →
      |∫ ω, frozenStep B δ (pathSamples T (p ω) (q ω) (w ω) n) i ∂P| ≤ C/((n : ℝ)+1)^2 := by
  let D := 2*annulusLogBound B δ * (∫ z : ℂ, ‖z‖^4 ∂stdGaussian ℂ)
  refine ⟨D*(T : ℝ)^2*scale^4/(min (1/2) (δ/8))^4, ?_⟩
  intro n i hi
  let s := gridTime T n i
  let t := gridTime T n (i+1)
  let H (ω : Ω) := pathSamples T (p ω) (q ω) (w ω) n
  let A (ω : Ω) := leftHistory (H ω) i
  have htime : (t : ℝ)-(s : ℝ) = (T : ℝ)/((n : ℝ)+1) := by
    simp [s,t,gridTime]
    ring
  have hst : s < t := by
    change (s : ℝ) < (t : ℝ)
    linarith [show (0 : ℝ) < (T : ℝ)/((n : ℝ)+1) by positivity]
  have mhist : AEMeasurable H P := aemeasurable_pi_lambda _ fun j =>
    (mp _).prodMk ((mq _).prodMk (mw _))
  have mA : AEMeasurable A P := (measurable_leftHistory i).comp_aemeasurable mhist
  have h := scaled_state_gate_bias hU hV hUV hst A mA (hind n i hi) hscale i hδ hB
  have heq : (fun ω => frozenStep B δ (H ω) i) =ᵐ[P] fun ω =>
      (gridGate B δ i).indicator (fun M => clippedLog B δ (M i).1 (M i).2.1
        (Complex.mk (scale*(U t ω-U s ω)) (scale*(V t ω-V s ω))) -
        clippedLog B δ (M i).1 (M i).2.1 0) (A ω) := by
    filter_upwards [hw s t] with ω hω
    classical
    by_cases hkeep : A ω ∈ gridGate B δ i
    · rw [indicator_of_mem hkeep]
      change (if leftHistory (H ω) i ∈ gridGate B δ i then _ else _) = _
      rw [if_pos hkeep]
      simpa only [sampleFrozen,sampleValue,A,leftHistory,min_self,H,pathSamples,s,t] using
        congrArg (fun z => clippedLog B δ (p ω s) (q ω s) z - clippedLog B δ (p ω s) (q ω s) 0) hω
    · rw [indicator_of_notMem hkeep]
      exact if_neg hkeep
  rw [integral_congr_ae heq]
  refine h.trans_eq ?_
  rw [htime,div_pow]
  dsimp only [D]
  simp only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

end ExteriorDisc

end

section

/- GridEvent -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ExteriorDisc

/-- Terminal tests whose negative parts vanish asymptotically bound the
outer probability of an event on which they eventually exceed a fixed level. -/
theorem probability_of_grid_tests {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {Z : ℕ → Ω → ℝ} {c L C : ℝ} (hL : 0 < L)
    (hi : ∀ n, Integrable (Z n) P) (hC : ∀ n, ∀ᵐ ω ∂P, |Z n ω| ≤ C)
    (hmeans : Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 c))
    (hneg : ∀ᵐ ω ∂P, Tendsto (fun n => max (-(Z n ω)) 0) atTop (𝓝 0))
    (hevent : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop, L ≤ Z n ω) :
    P E ≤ ENNReal.ofReal (c/L) := by
  let J n (ω : Ω) := max (-(Z n ω)) 0
  have hJ (n : ℕ) : Integrable (J n) P := (hi n).neg_part
  have hdom (n : ℕ) : ∀ᵐ ω ∂P, ‖J n ω‖ ≤ C := by
    filter_upwards [hC n] with ω hω
    change |max (-(Z n ω)) 0| ≤ C
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans hω) ((abs_nonneg _).trans hω)
  have hAV := tendsto_integral_of_dominated_convergence
    (μ := P) (F := J) (f := fun _ => (0 : ℝ)) (fun _ => C)
    (fun n => (hJ n).aestronglyMeasurable) (integrable_const _) hdom hneg
  simp only [integral_zero] at hAV
  have htotal : Tendsto (fun n => ∫ ω, Z n ω + J n ω ∂P) atTop (𝓝 c) := by
    simpa only [integral_add (hi _) (hJ _), add_zero] using hmeans.add hAV
  let A k := {ω : Ω | ∀ n ≥ k, L ≤ Z n ω}
  have hm : Monotone A := fun _ _ h _ hω n hn => hω n (h.trans hn)
  have ha (k : ℕ) : P (A k) ≤ ENNReal.ofReal (c/L) := by
    have hb : L * P.real (A k) ≤ c := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds htotal
      filter_upwards [eventually_ge_atTop k] with n hn
      have hsub : A k ⊆ {ω : Ω | L ≤ Z n ω + J n ω} := fun ω hω =>
        (hω n hn).trans (le_add_of_nonneg_right (le_max_right _ _))
      refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hL.le).trans ?_
      apply mul_meas_ge_le_integral_of_nonneg _ ((hi n).add (hJ n)) _
      exact ae_of_all _ fun ω => by
        change 0 ≤ Z n ω + max (-(Z n ω)) 0
        linarith [le_max_left (-(Z n ω)) 0]
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ hL).mpr ((mul_comm _ _).trans_le hb)
  apply (measure_mono_ae (t := ⋃ k, A k) ?_).trans
  · rw [hm.measure_iUnion]
    exact iSup_le ha
  · filter_upwards [hevent] with ω hω hE
    exact mem_iUnion.mpr (eventually_atTop.mp (hω hE))

end ExteriorDisc

end

section

/- PathAnnulus -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace ExteriorDisc

noncomputable def coordinateGap (p q : ℂ) : ℝ := ‖frozenDifference p q 0‖

private noncomputable def level (B δ a : ℝ) := Real.log B - Real.log (max (δ/2) (min (2*B) a))

private theorem continuous_gap {p q : ℝ≥0 → ℂ} (hp : Continuous p) (hq : Continuous q)
    (he : ∀ t, 1 ≤ ‖p t‖) (he' : ∀ t, 1 ≤ ‖q t‖) :
    Continuous (fun t => coordinateGap (p t) (q t)) := by
  have hnp (t : ℝ≥0) : p t ≠ 0 := norm_pos_iff.mp <| lt_of_lt_of_le (by norm_num) (he t)
  have hnq (t : ℝ≥0) : q t ≠ 0 := norm_pos_iff.mp <| lt_of_lt_of_le (by norm_num) (he' t)
  unfold coordinateGap frozenDifference
  simp only [add_zero]
  fun_prop

private theorem continuous_level {δ : ℝ} (B : ℝ) (hδ : 0 < δ) : Continuous (level B δ) := by
  have nz (x : ℝ) : max (δ/2) (min (2*B) x) ≠ 0 :=
    ((by positivity : 0 < δ/2).trans_le (le_max_left _ _)).ne'
  unfold level
  fun_prop

private theorem level_inside {B δ a : ℝ} (hδ : 0 < δ) (hlo : δ ≤ a) (hhi : a ≤ B) :
    level B δ a = Real.log (B/a) := by
  unfold level
  rw [min_eq_right (by linarith), max_eq_right (by linarith),
    Real.log_div (by linarith) (by linarith)]

private theorem level_low {B δ a : ℝ} (hδ : 0 < δ) (hB : δ ≤ B) (hlo : a ≤ δ) :
    Real.log (B/δ) ≤ level B δ a := by
  rw [Real.log_div (by linarith) hδ.ne']
  unfold level
  apply sub_le_sub_left
  apply Real.log_le_log ((by positivity : 0 < δ/2).trans_le (le_max_left _ _))
  exact max_le (by linarith) ((min_le_right _ _).trans hlo)

/-- The finite-time annulus estimate derived from the stopped-step bias. This
form accepts any common Brownian scale through the constant in the mesh bound. -/
theorem annulus_probability_of_frozen_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p q w : Ω → ℝ≥0 → ℂ) {x y : ℂ}
    (mp : ∀ t, AEMeasurable (fun ω => p ω t) P)
    (mq : ∀ t, AEMeasurable (fun ω => q ω t) P)
    (mw : ∀ t, AEMeasurable (fun ω => w ω t) P)
    (hw : ∀ᵐ ω ∂P, Continuous (w ω))
    (hreg : ∀ᵐ ω ∂P, ∃ μ ν, UnitReflection (p ω) (w ω) x μ ∧ UnitReflection (q ω) (w ω) y ν)
    {a : ℝ} (hzero : ∀ᵐ ω ∂P, coordinateGap (p ω 0) (q ω 0) = a)
    {B δ : ℝ} (hδ : 0 < δ) (hδa : δ < a) (haB : a < B) (T : ℝ≥0)
    (hbi : ∃ C : ℝ, ∀ n i, i < n+1 →
      |∫ ω, frozenStep B δ (pathSamples T (p ω) (q ω) (w ω) n) i ∂P| ≤ C/((n : ℝ)+1)^2) :
    P {ω | (∀ t ≤ T, coordinateGap (p ω t) (q ω t) < B) ∧
      ∃ t ≤ T, coordinateGap (p ω t) (q ω t) < δ} ≤
      ENNReal.ofReal (Real.log (B/a) / Real.log (B/δ)) := by
  let H n (ω : Ω) := pathSamples T (p ω) (q ω) (w ω) n
  let D (ω : Ω) (t : ℝ≥0) := coordinateGap (p ω t) (q ω t)
  let Z n (ω : Ω) := terminalValue B δ n (H n ω)
  have hB := (hδa.trans haB).le
  have herror : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range (n+1), sampleError B δ (H n ω) i)
      atTop (𝓝 0) := by
    filter_upwards [hreg,hw] with ω ⟨μ,ν,hp,hq⟩ hω
    exact total_path_error_tendsto_zero hp hq hω B hδ T
  have hext : ∀ᵐ ω ∂P, ∀ n i, 1 ≤ ‖(H n ω i).1‖ ∧ 1 ≤ ‖(H n ω i).2.1‖ := by
    filter_upwards [hreg] with ω ⟨μ,ν,hp,hq⟩ n i
    exact ⟨hp.exterior _,hq.exterior _⟩
  have h0 : ∀ᵐ ω ∂P, ∀ n, sampleValue B δ (H n ω 0) = Real.log (B/a) := by
    filter_upwards [hzero] with ω hω n
    change level B δ (coordinateGap (p ω (gridTime T n 0)) (q ω (gridTime T n 0))) = _
    simp only [gridTime,Nat.cast_zero,zero_mul,zero_div,hω]
    exact level_inside hδ hδa.le haB.le
  have mH n : AEMeasurable (H n) P :=
    aemeasurable_pi_lambda _ fun i => (mp _).prodMk ((mq _).prodMk (mw _))
  obtain ⟨C,hbias⟩ := hbi
  obtain ⟨hZ,hmean⟩ := terminal_mean_of_gate_bias H mH hδ hB hext h0 hbias herror
  refine probability_of_grid_tests (Z := Z) (C := annulusLogBound B δ)
    (Real.log_pos ((one_lt_div hδ).mpr (hδa.trans haB))) hZ ?_ hmean ?_ ?_
  · intro n
    exact ae_of_all P fun ω => abs_clippedLog_le hδ hB _ _ 0
  · filter_upwards [hreg,hzero] with ω ⟨μ,ν,hp,hq⟩ hω
    have hc := continuous_gap hp.continuous hq.continuous hp.exterior hq.exterior
    apply negative_terminal_tendsto_zero (T := T) (δ := δ) (B := B) (m := D ω) (z := fun t => level B δ (D ω t))
      (e := fun n i => sampleError B δ (H n ω) i) ((continuous_level B hδ).comp hc)
    · change 0 ≤ level B δ (coordinateGap (p ω 0) (q ω 0))
      rw [hω,level_inside hδ hδa.le haB.le]
      exact Real.log_nonneg ((one_le_div (hδ.trans hδa)).mpr haB.le)
    · intro t h₁ h₂
      rw [level_inside hδ h₁.le h₂.le]
      exact Real.log_nonneg ((one_le_div (hδ.trans h₁)).mpr h₂.le)
  · filter_upwards [hreg,herror] with ω ⟨μ,ν,hp,hq⟩ her ⟨hout,hhit⟩
    have hc := continuous_gap hp.continuous hq.continuous hp.exterior hq.exterior
    have ht := eventually_terminal_low (m := D ω) (e := fun n i => sampleError B δ (H n ω) i)
      hc (fun _ _ => abs_nonneg _) her hout hhit
    filter_upwards [ht] with n hn
    exact level_low hδ hB hn

end ExteriorDisc

end

section

/- ScaledAnnulus -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace ExteriorDisc

/-- A finite-time annular escape estimate for unit disc coordinates of any
synchronously reflected pair driven by a fixed positive Brownian scale. -/
theorem synchronous_annular_estimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsPreBrownianReal U P) (hV : IsPreBrownianReal V P)
    (hUV : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω))
    (p q w : Ω → ℝ≥0 → ℂ) {x y : ℂ}
    (mp : ∀ t, AEMeasurable (fun ω => p ω t) P)
    (mq : ∀ t, AEMeasurable (fun ω => q ω t) P)
    (mw : ∀ t, AEMeasurable (fun ω => w ω t) P)
    (hw : ∀ᵐ ω ∂P, Continuous (w ω))
    (hreg : ∀ᵐ ω ∂P, ∃ μ ν, UnitReflection (p ω) (w ω) x μ ∧ UnitReflection (q ω) (w ω) y ν)
    {scale : ℝ} (hscale : 0 < scale)
    (hinc : ∀ s t, ∀ᵐ ω ∂P, w ω t-w ω s =
      Complex.mk (scale*(U t ω-U s ω)) (scale*(V t ω-V s ω)))
    (hind : ∀ (T : ℝ≥0) (n i : ℕ), i < n+1 →
      (fun ω => leftHistory (pathSamples T (p ω) (q ω) (w ω) n) i) ⟂ᵢ[P]
      (fun ω => Complex.mk (U (gridTime T n (i+1)) ω - U (gridTime T n i) ω)
        (V (gridTime T n (i+1)) ω - V (gridTime T n i) ω)))
    {a : ℝ} (ha : 0 < a) (hzero : ∀ᵐ ω ∂P, coordinateGap (p ω 0) (q ω 0) = a)
    {B : ℝ} (haB : a < B) {δ : ℝ} (hδ : 0 < δ) (hδB : δ < B) (T : ℝ≥0) :
    P {ω | (∀ t ≤ T, coordinateGap (p ω t) (q ω t) < B) ∧
      ∃ t ≤ T, coordinateGap (p ω t) (q ω t) < δ} ≤
      ENNReal.ofReal (Real.log (B/a) / Real.log (B/δ)) := by
  by_cases hδa : δ < a
  · rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with hT | hT
    · subst T
      have he : P {ω | (∀ t ≤ (0 : ℝ≥0), coordinateGap (p ω t) (q ω t) < B) ∧
          ∃ t ≤ (0 : ℝ≥0), coordinateGap (p ω t) (q ω t) < δ} ≤ P ∅ := by
        apply measure_mono_ae
        filter_upwards [hzero] with ω hω hhit
        obtain ⟨t,ht,hd⟩ := hhit.2
        have ht0 : t = 0 := le_antisymm ht bot_le
        rw [ht0,hω] at hd
        exact (not_lt.mpr hδa.le hd).elim
      exact he.trans (by simp)
    · apply annulus_probability_of_frozen_bias p q w mp mq mw hw hreg hzero hδ hδa haB T
      exact scaled_mesh_bias hU hV hUV p q w mp mq mw hscale hinc hδ hδB.le hT (hind T)
  · have hden : 0 < Real.log (B/δ) := Real.log_pos ((one_lt_div hδ).mpr hδB)
    have hbig : 1 ≤ Real.log (B/a) / Real.log (B/δ) := by
      apply (one_le_div hden).mpr
      apply Real.log_le_log (div_pos (ha.trans haB) hδ)
      exact div_le_div_of_nonneg_left (ha.trans haB).le ha (le_of_not_gt hδa)
    exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hbig)

end ExteriorDisc

end

section

/- FullAnnularBound -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal ENNReal
open OMA.S_burdzy_synchronous_coupling_exterior_of_disc

namespace ExteriorDisc

/-- The physical Brownian pair with the shared driver satisfies the
finite-horizon logarithmic estimate, uniformly in the time horizon. -/
theorem exterior_annular_bounds (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : ℝ≥0 → Ω → ℝ) (X Y : ℝ≥0 → Ω → ℂ) (c : ℂ) (r : ℝ) (x y : ℂ)
    (hr : 0 < r) (hx : r ≤ ‖x-c‖) (hy : r ≤ ‖y-c‖) (hxy : x ≠ y)
    (hU : IsBrownianReal U P) (hV : IsBrownianReal V P)
    (hind : (fun ω t => U t ω) ⟂ᵢ[P] (fun ω t => V t ω))
    (hmeas : ∀ t, AEMeasurable (X t) P ∧ AEMeasurable (Y t) P)
    (hrefl : ∀ᵐ ω ∂P, let driver := fun t => Complex.mk (U t ω) (V t ω)
      Reflects c r x driver (X · ω) ∧ Reflects c r y driver (Y · ω)) :
    ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k N : ℕ,
      P {ω | (∀ t ≤ (N : ℝ≥0), dist (X t ω) (Y t ω) ≤ R) ∧
        ∃ t ≤ (N : ℝ≥0), dist (X t ω) (Y t ω) < 1 / ((k : ℝ) + 1)} ≤
        ENNReal.ofReal (C / Real.log ((k : ℝ) + 2)) := by
  let p := fun ω t => (X t ω-c)/(r:ℂ)
  let q := fun ω t => (Y t ω-c)/(r:ℂ)
  let w := fun ω t => Complex.mk (U t ω) (V t ω)/(r:ℂ)
  let a := coordinateGap ((x-c)/(r:ℂ)) ((y-c)/(r:ℂ))
  have he : ∀ᵐ ω ∂P, ∀ t, r ≤ ‖X t ω-c‖ ∧ r ≤ ‖Y t ω-c‖ := by
    filter_upwards [hrefl] with ω ho
    intro t
    exact ⟨ho.1.2.2.1 t,ho.2.2.2.1 t⟩
  have hstart : ∀ᵐ ω ∂P, coordinateGap (p ω 0) (q ω 0) = a := by
    filter_upwards [hrefl] with ω ho
    dsimp only [p,q,a]
    have hx0 : X 0 ω = x := ho.1.2.1
    have hy0 : Y 0 ω = y := ho.2.2.1
    rw [hx0,hy0]
  have ha : 0 < a := (mul_pos_iff_of_pos_left hr).mp (physical_coord_gap_pos hr hx hy hxy)
  have hp (t) : AEMeasurable (fun ω => p ω t) P :=
    ((hmeas t).1.sub aemeasurable_const).div_const _
  have hq (t) : AEMeasurable (fun ω => q ω t) P :=
    ((hmeas t).2.sub aemeasurable_const).div_const _
  have hw (t) : AEMeasurable (fun ω => w ω t) P := by
    have := hU.toIsPreBrownianReal.aemeasurable t
    have := hV.toIsPreBrownianReal.aemeasurable t
    dsimp only [w]
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  have cw : ∀ᵐ ω ∂P, Continuous (w ω) := by
    filter_upwards [hU.cont,hV.cont] with ω hu hv
    dsimp only [w]
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  have regs : ∀ᵐ ω ∂P, ∃ μ ν, UnitReflection (p ω) (w ω) ((x-c)/(r:ℂ)) μ ∧
      UnitReflection (q ω) (w ω) ((y-c)/(r:ℂ)) ν := by
    filter_upwards [hrefl] with ω ho
    obtain ⟨μ,hμ⟩ := unitReflection_of_reflects hr ho.1
    obtain ⟨ν,hν⟩ := unitReflection_of_reflects hr ho.2
    exact ⟨μ,ν,hμ,hν⟩
  apply physical_bounds_of_normalized hr hx hy hxy he
  dsimp only
  intro B δ hδ hδa haB T
  exact synchronous_annular_estimate hU.toIsPreBrownianReal hV.toIsPreBrownianReal hind
    p q w hp hq hw cw regs (one_div_pos.mpr hr)
    (fun s t => ae_of_all _ fun ω => normalized_increment (r := r) (U · ω) (V · ω) s t)
    (fun T n i _ => original_grid_indep_increment hr hU hV hind hrefl T n i)
    ha hstart haB hδ (hδa.trans haB) T

end ExteriorDisc

end

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ExteriorAnnularBounds

/-- A uniform finite-horizon hitting estimate also bounds the event of hitting
the target at any time while staying below the outer radius forever. -/
theorem global_bound_of_finite_horizon {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : Ω → ℝ≥0 → ℝ) (R ε : ℝ) (b : ℝ≥0∞)
    (h : ∀ N : ℕ, P {ω | (∀ t ≤ (N : ℝ≥0), d ω t ≤ R) ∧
      ∃ t ≤ (N : ℝ≥0), d ω t < ε} ≤ b) :
    P {ω | (∀ t, d ω t ≤ R) ∧ ∃ t, d ω t < ε} ≤ b := by
  let s (N : ℕ) := {ω | (∀ t, d ω t ≤ R) ∧ ∃ t ≤ (N : ℝ≥0), d ω t < ε}
  have hm : Monotone s := by
    intro M N hMN ω hω
    obtain ⟨t, ht, hd⟩ := hω.2
    exact ⟨hω.1, t, ht.trans (by exact_mod_cast hMN), hd⟩
  have hu : {ω | (∀ t, d ω t ≤ R) ∧ ∃ t, d ω t < ε} ⊆ ⋃ N, s N := by
    rintro ω ⟨hr, t, hsmall⟩
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨N, hr, t, hN, hsmall⟩
  apply (measure_mono hu).trans
  rw [hm.measure_iUnion]
  refine iSup_le fun N => (measure_mono ?_).trans (h N)
  intro ω hω
  exact ⟨fun t _ => hω.1 t, hω.2⟩

theorem logarithmic_bound_tends_to_zero (C : ℝ) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (C / Real.log ((k : ℝ) + 2))) atTop (𝓝 0) := by
  have hk : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := C)).div_atTop (Real.tendsto_log_atTop.comp hk)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

theorem separation_of_annular_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : Ω → ℝ≥0 → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (d ω))
    (bounds : ∀ R : ℕ, ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧ ∀ k : ℕ,
      P {ω | (∀ t, d ω t ≤ R) ∧ ∃ t, d ω t < 1 / ((k : ℝ) + 1)} ≤ b k) :
    ∀ᵐ ω ∂P, ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ≥0, ∃ t ≥ T, ε ≤ d ω t := by
  let bad (R : ℕ) := {ω | (∀ t, d ω t ≤ R) ∧
      ∀ k : ℕ, ∃ t, d ω t < 1 / ((k : ℝ) + 1)}
  have hnull (R : ℕ) : P (bad R) = 0 := by
    obtain ⟨b, hlim, hb⟩ := bounds R
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    intro k
    refine (measure_mono ?_).trans (hb k)
    intro ω hω
    exact ⟨hω.1, hω.2 k⟩
  have hgood : ∀ᵐ ω ∂P, ∀ R : ℕ, ω ∉ bad R :=
    ae_all_iff.mpr (fun R => ae_iff.mpr (by simpa using hnull R))
  filter_upwards [hc, hgood] with ω hcont hω
  by_contra! h
  obtain ⟨T, hT⟩ := h 1 zero_lt_one
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ T from bot_le)) hcont.continuousOn
  obtain ⟨R, hR⟩ := exists_nat_ge (max 1 (d ω s))
  apply hω R
  constructor
  · intro t
    rcases le_total t T with ht | ht
    · exact (hs ⟨bot_le, ht⟩).trans ((le_max_right _ _).trans hR)
    · exact (hT t ht).le.trans ((le_max_left _ _).trans hR)
  · intro k
    obtain ⟨t, ht⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨t, ht t le_rfl⟩

end ExteriorAnnularBounds


open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
open ExteriorAnnularBounds
open OMA.S_burdzy_synchronous_coupling_exterior_of_disc

/-- For every distinct fixed pair, the distance is bounded away from zero at
arbitrarily late times, almost surely. -/
theorem ExteriorDisc.separation_ae : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : ℝ≥0 → Ω → ℝ) (X Y : ℝ≥0 → Ω → ℂ)
    (c : ℂ) (r : ℝ) (x y : ℂ),
    0 < r → r ≤ ‖x - c‖ → r ≤ ‖y - c‖ → x ≠ y →
    IsBrownianReal U P → IsBrownianReal V P →
    IndepFun (fun ω t => U t ω) (fun ω t => V t ω) P →
    (∀ t, AEMeasurable (X t) P ∧ AEMeasurable (Y t) P) →
    (∀ᵐ ω ∂P,
      let driver := fun t => Complex.mk (U t ω) (V t ω)
      Reflects c r x driver (fun t => X t ω) ∧
      Reflects c r y driver (fun t => Y t ω)) →
    ∀ᵐ ω ∂P, ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ≥0, ∃ t ≥ T, ε ≤ dist (X t ω) (Y t ω) := by
  intro Ω mΩ P hP U V X Y c r x y hr hx hy hxy hU hV hind hm hR
  have bounds := ExteriorDisc.exterior_annular_bounds Ω P U V X Y c r x y
    hr hx hy hxy hU hV hind hm hR
  apply separation_of_annular_bounds P (fun ω t => dist (X t ω) (Y t ω))
  · filter_upwards [hR] with ω ho
    exact ho.1.1.dist ho.2.1
  · intro R
    obtain ⟨C,_,hC⟩ := bounds R
    exact ⟨_,logarithmic_bound_tends_to_zero C,fun k =>
      global_bound_of_finite_horizon P _ R _ _ (hC k)⟩

theorem OMA.solution : type_of% @OMA.S_burdzy_synchronous_coupling_exterior_of_disc.main := by
  intro Ω mΩ P hP U V X Y c r x y hr hx hy hxy hU hV hind hm hR
  have H := ExteriorDisc.separation_ae Ω P U V X Y c r x y hr hx hy hxy hU hV hind hm hR
  have heq := measure_congr (ae_eq_univ.mpr (ae_iff.mp H))
  exact lt_of_lt_of_eq (by simp : 0 < P (univ : Set Ω)) heq.symm
