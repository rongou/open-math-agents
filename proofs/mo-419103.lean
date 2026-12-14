import OMAStatements.S_mo_419103

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Convolution
open OMA.S_mo_419103

namespace OMA
lemma powInt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {p : ℝ≥0∞}
    (hp : p ≠ 0) (ht : p ≠ ⊤) (hf : Integrable (fun x => ‖f x‖ ^ p.toReal) μ) :
    eLpNorm f p μ = (ENNReal.ofReal (∫ x, ‖f x‖ ^ p.toReal ∂μ)) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht, ofReal_integral_eq_lintegral_ofReal hf]
  · congr 1
    apply lintegral_congr
    intro x
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]
  · exact ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _

lemma intOfPower {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]
    {f : β → ℝ} {r : ℝ} (hr : 1 ≤ r) (hm : AEStronglyMeasurable f ν)
    (hi : Integrable (fun z => ‖f z‖ ^ r) ν) : Integrable f ν := by
  apply ((integrable_const (1 : ℝ)).add hi).mono' hm
  refine ae_of_all _ fun y => ?_
  change ‖f y‖ ≤ 1 + ‖f y‖ ^ r
  by_cases hy : 1 ≤ ‖f y‖
  · exact (by simpa using Real.rpow_le_rpow_of_exponent_le hy hr : ‖f y‖ ≤ ‖f y‖ ^ r).trans (by linarith)
  · exact (not_le.mp hy).le.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))

lemma avgPower {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hm : AEStronglyMeasurable F (μ.prod ν))
    (hi : Integrable (fun z => ‖F z‖ ^ r) (μ.prod ν)) :
    Integrable (fun x => ‖∫ y, F (x,y) ∂ν‖ ^ r) μ ∧
    (∫ x, ‖∫ y, F (x,y) ∂ν‖ ^ r ∂μ) ≤ ∫ y, ∫ x, ‖F (x,y)‖ ^ r ∂μ ∂ν := by
  have hm' := hm.integral_prod_right'
  have he : ∀ᵐ x ∂μ, ‖∫ y, F (x,y) ∂ν‖ ^ r ≤ ∫ y, ‖F (x,y)‖ ^ r ∂ν := by
    filter_upwards [hi.prod_right_ae, hm.prodMk_left] with x hx hx'
    have hh := (intOfPower hr hx' hx).norm
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) (by linarith)).trans ?_
    exact (convexOn_rpow hr).map_integral_le (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))
      isClosed_Ici (ae_of_all _ fun _ => norm_nonneg _) hh hx
  have hA : Integrable (fun x => ‖∫ y, F (x,y) ∂ν‖ ^ r) μ := by
    apply hi.integral_prod_left.mono' ((Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp_aestronglyMeasurable hm'.norm)
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hx
  exact ⟨hA, (integral_mono_ae hA hi.integral_prod_left he).trans (le_of_eq (integral_integral_swap hi))⟩

lemma memPow {B : Type*} [MeasurableSpace B] {m : Measure B} {f : B → ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (ht : p ≠ ⊤) (hm : AEStronglyMeasurable f m)
    (hi : Integrable (fun x => ‖f x‖ ^ p.toReal) m) : MemLp f p m := by
  refine ⟨hm, ?_⟩
  rw [powInt hp0 ht hi]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

lemma baseLp {A : Type*} [MeasurableSpace A] {μ ν : Measure A} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (ht : p ≠ ⊤) [IsProbabilityMeasure ν] {f : A → ℝ} (hf : MemLp f p μ) :
    MemLp (fun z : A × A => f z.1) p (μ.prod ν) :=
  memPow hp0 ht hf.1.comp_fst (by simpa using
    (hf.integrable_norm_rpow hp0 ht).mul_prod (integrable_const (1 : ℝ) (μ := ν)))

noncomputable def avg {A : Type*} [MeasurableSpace A] [Sub A] (ν : Measure A) (f : A → ℝ) (x : A) :=
  ∫ y, f (x-y) ∂ν

section
variable {A : Type*} [NormedAddCommGroup A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
variable {μ : Measure A} [SFinite μ] [μ.IsAddRightInvariant]

lemma transMeas {ν : Measure A} [SFinite ν] {f : A → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun z : A × A => f (z.1-z.2)) (μ.prod ν) := by
  simpa using AEStronglyMeasurable.convolution_integrand (μ := μ) (ν := ν)
    (ContinuousLinearMap.lsmul ℝ ℝ) (aestronglyMeasurable_const (b := (1 : ℝ))) hf

lemma transInt {ν : Measure A} [IsProbabilityMeasure ν] {f : A → ℝ} (hf : Integrable f μ) :
    Integrable (fun z : A × A => f (z.1-z.2)) (μ.prod ν) := by
  simpa using Integrable.convolution_integrand (μ := μ) (ν := ν)
    (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_const (1 : ℝ)) hf

lemma transLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (ht : p ≠ ⊤) {ν : Measure A}
    [IsProbabilityMeasure ν] {f : A → ℝ} (hf : MemLp f p μ) :
    MemLp (fun z : A × A => f (z.1-z.2)) p (μ.prod ν) :=
  memPow hp0 ht (transMeas hf.1) (transInt (hf.integrable_norm_rpow hp0 ht))

lemma avg_translate {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤) {ν : Measure A}
    [IsProbabilityMeasure ν] {f : A → ℝ} (hf : MemLp f p μ) :
    MemLp (avg ν f) p μ ∧ eLpNorm (avg ν f) p μ ≤ eLpNorm f p μ ∧
    eLpNorm (avg ν f - f) p μ ≤
      (ENNReal.ofReal (∫ y, (∫ x : A, ‖f (x-y) - f x‖ ^ p.toReal ∂μ) ∂ν)) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hpr : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono ht hp
  have hf' := hf.integrable_norm_rpow hp0 ht
  have hme := transMeas (ν := ν) hf.1
  have hin := transInt (ν := ν) hf'
  obtain ⟨hi, hb⟩ := avgPower hpr hme hin
  simp_rw [show ∀ y : A, (∫ x : A, ‖f (x-y)‖ ^ p.toReal ∂μ) = ∫ x : A, ‖f x‖ ^ p.toReal ∂μ from
    fun y => integral_sub_right_eq_self (fun x : A => ‖f x‖ ^ p.toReal) y] at hb
  rw [integral_const, probReal_univ, one_smul] at hb
  have hle : eLpNorm (avg ν f) p μ ≤ eLpNorm f p μ := by
    unfold avg
    rw [powInt hp0 ht hi, powInt hp0 ht hf']
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hb) (by positivity)
  refine ⟨⟨hme.integral_prod_right', hle.trans_lt hf.eLpNorm_lt_top⟩, hle, ?_⟩
  have ha := (transLp (ν := ν) hp0 ht hf).sub (baseLp (ν := ν) hp0 ht hf)
  obtain ⟨hi', hb'⟩ := avgPower hpr ha.1 (ha.integrable_norm_rpow hp0 ht)
  simp only [Pi.sub_apply] at hi' hb'
  have he : (fun x : A => ∫ y, f (x-y) - f x ∂ν) =ᵐ[μ] avg ν f - f := by
    filter_upwards [hin.prod_right_ae, hme.prodMk_left] with x hx hx'
    change (∫ y, f (x-y) - f x ∂ν) = (∫ y, f (x-y) ∂ν) - f x
    rw [integral_sub (intOfPower hpr hx' hx) (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [← eLpNorm_congr_ae he, powInt hp0 ht hi']
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hb') (by positivity)

variable [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
lemma shiftLp {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤) {f : A → ℝ} (hf : MemLp f p μ) :
    Continuous (fun z : A => eLpNorm (fun x => f (x-z) - f x) p μ) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let S (z : A) : C(A, A) := ⟨fun x => x-z, continuous_id.sub continuous_const⟩
  have hS : Continuous S := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : A × A => z.2 - z.1)
    fun_prop
  have hm (z : A) : MeasurePreserving (S z) μ μ := by
    change MeasurePreserving (fun x => x-z) μ μ
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μ (-z)
  have hc := (continuous_const (y := hf.toLp f)).compMeasurePreservingLp hS hm ht
  have hh : Continuous (fun z => ‖Lp.compMeasurePreserving (S z) (hm z) (hf.toLp f) - hf.toLp f‖ₑ) :=
    (hc.sub continuous_const).enorm
  have he (z : A) : ‖Lp.compMeasurePreserving (S z) (hm z) (hf.toLp f) - hf.toLp f‖ₑ =
      eLpNorm (fun x => f (x-z) - f x) p μ := by
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (S z) (hm z) (hf.toLp f)) (hf.toLp f),
      Lp.coeFn_compMeasurePreserving (hf.toLp f) (hm z), hf.coeFn_toLp,
      (hm z).quasiMeasurePreserving.ae hf.coeFn_toLp] with x h1 h2 h3 h4
    simp only [h1, Pi.sub_apply, h2, Function.comp_apply, h3, h4]
    rfl
  simpa only [he] using hh

set_option maxHeartbeats 1500000 in
lemma avgLimit {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤) {f : A → ℝ} (hf : MemLp f p μ)
    {ν : Measure R3} [IsProbabilityMeasure ν] (S : ℝ → R3 → A)
    (hSm : ∀ r, Measurable (S r)) (hS : ∀ y, Tendsto (fun r => S r y) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => eLpNorm (avg (ν.map (S r)) f - f) p μ) (𝓝[>] 0) (𝓝 0) := by
  let D (z : A) := eLpNorm (fun x => f (x-z) - f x) p μ
  let B (z : A) := (D z ^ p.toReal).toReal
  let C := eLpNorm f p μ + eLpNorm f p μ
  have hD : Continuous D := shiftLp hp ht hf
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hf.eLpNorm_lt_top.ne⟩
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 ht
  have hm (z : A) : MeasurePreserving (fun x : A => x-z) μ μ := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μ (-z)
  have hDb (z : A) : D z ≤ C := by
    have h := eLpNorm_sub_le (hf.comp_measurePreserving (hm z)).1 hf.1 hp
    rw [eLpNorm_comp_measurePreserving hf.1 (hm z)] at h
    exact h
  have hCt := ENNReal.rpow_lt_top_of_nonneg hpr.le hC
  have hBt (z : A) : D z ^ p.toReal ≠ ⊤ :=
    ((ENNReal.rpow_le_rpow (hDb z) hpr.le).trans_lt hCt).ne
  have hB' : Continuous (fun z => D z ^ p.toReal) := (ENNReal.continuous_rpow_const (y := p.toReal)).comp hD
  have hB : Continuous B := continuous_iff_continuousAt.mpr fun z =>
    (ENNReal.continuousAt_toReal (hBt z)).comp_of_eq hB'.continuousAt rfl
  have hB0 : B 0 = 0 := by simp [B, D, ENNReal.zero_rpow_of_pos hpr]
  have hBeq (z : A) : B z = ∫ x : A, ‖f (x-z) - f x‖ ^ p.toReal ∂μ := by
    have hfz : Integrable (fun x => ‖f (x-z) - f x‖ ^ p.toReal) μ :=
      ((hf.comp_measurePreserving (hm z)).sub hf).integrable_norm_rpow hp0 ht
    unfold B D
    rw [powInt hp0 ht hfz, ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  have hL : Tendsto (fun r : ℝ => ∫ y : R3, B (S r y) ∂ν) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, AEStronglyMeasurable (fun y => B (S r y)) ν :=
      Eventually.of_forall fun r => (hB.measurable.comp (hSm r)).aestronglyMeasurable
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᵐ y ∂ν, ‖B (S r y)‖ ≤ (C ^ p.toReal).toReal :=
      Eventually.of_forall fun r => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (show 0 ≤ B (S r y) from ENNReal.toReal_nonneg)]
        exact ENNReal.toReal_mono hCt.ne (ENNReal.rpow_le_rpow (hDb _) hpr.le)
    have h3 : ∀ᵐ y ∂ν, Tendsto (fun r => B (S r y)) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
      ae_of_all _ fun y => by simpa only [Function.comp_def, hB0] using (hB.tendsto 0).comp (hS y)
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (f := fun _ => (0:ℝ)) (fun _ => (C ^ p.toReal).toReal) h1 h2 (integrable_const _) h3
  have hL' : Tendsto (fun r : ℝ => ENNReal.ofReal (∫ y : R3, B (S r y) ∂ν)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hL
  have hh : Tendsto (fun r : ℝ => (ENNReal.ofReal (∫ y : R3, B (S r y) ∂ν)) ^ (1 / p.toReal)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] using
      ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hL'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun r => ?_)
  let := Measure.isProbabilityMeasure_map (μ := ν) (hSm r).aemeasurable
  have eB : (∫ z, B z ∂ν.map (S r)) = ∫ y, B (S r y) ∂ν :=
    integral_map (hSm r).aemeasurable hB.aestronglyMeasurable
  rw [← eB]
  simp_rw [hBeq]
  exact (avg_translate (ν := ν.map (S r)) hp ht hf).2.2
end

lemma probDensity {k : R3 → ℝ} (hn : ∀ x, 0 ≤ k x)
    (hi : Integrable k) (h1 : ∫ x, k x = 1) :
    IsProbabilityMeasure ((volume : Measure R3).withDensity fun x => (k x).toNNReal) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x, ENNReal.ofReal (k x)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn), h1, ENNReal.ofReal_one]

noncomputable def dil (k : R3 → ℝ) (r : ℝ) (x : R3) := (r ^ 3)⁻¹ * k (r⁻¹ • x)

lemma scaledIntegral (f k : R3 → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y : R3, dil k r y * f y) = ∫ y : R3, k y * f (r • y) := by
  let F : R3 → ℝ := fun y => k y * f (r • y)
  have he := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure R3) F hr.le
  rw [finrank_euclideanSpace, Fintype.card_fin] at he
  simp only [smul_eq_mul, F, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at he
  simp_rw [dil, mul_assoc]
  rw [integral_const_mul, he, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

lemma scaledConv (f : R3 → ℝ) {k : R3 → ℝ} (hk : Measurable k) (hn : ∀ x, 0 ≤ k x)
    {r : ℝ} (hr : 0 < r) :
    f ⋆ dil k r = avg (((volume : Measure R3).withDensity fun y => (k y).toNNReal).map (fun y => r • y)) f := by
  funext x
  let e : R3 ≃ᵐ R3 := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
  change _ = ∫ z, f (x-z) ∂Measure.map e _
  rw [integral_map_equiv e (fun z => f (x-z)), convolution_lsmul_swap]
  have hh : Measurable (fun z => (k z).toNNReal) := by fun_prop
  rw [integral_withDensity_eq_integral_smul hh]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hn _), smul_eq_mul]
  change _ = ∫ y, k y * f (x-r • y)
  rw [← scaledIntegral (fun z => f (x-z)) k hr]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

noncomputable abbrev pSob : ℝ≥0∞ := 12 / 5
noncomputable abbrev pK : ℝ≥0∞ := 7 / 5
noncomputable abbrev qTest : ℝ≥0∞ := 7 / 2
lemma one_le_frac {m n : ℝ≥0∞} (hn : n ≠ 0) (ht : n ≠ ⊤) (h : n ≤ m) : 1 ≤ m / n := by
  rwa [ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl ht), one_mul]
lemma pSob_ge : 1 ≤ pSob := one_le_frac (by norm_num) (by norm_num) (by norm_num)
lemma pK_ge : 1 ≤ pK := one_le_frac (by norm_num) (by norm_num) (by norm_num)
lemma qTest_ge : 1 ≤ qTest := one_le_frac (by norm_num) (by norm_num) (by norm_num)
lemma pSob_tt : pSob ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
lemma pK_tt : pK ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
lemma qTest_tt : qTest ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
lemma pK_nz : pK ≠ 0 := ne_of_gt (zero_lt_one.trans_le pK_ge)
lemma qTest_nz : qTest ≠ 0 := ne_of_gt (zero_lt_one.trans_le qTest_ge)
lemma pConj : pK.HolderTriple qTest 1 := by
  constructor
  change ((7 : ℝ≥0∞) / 5)⁻¹ + ((7 : ℝ≥0∞) / 2)⁻¹ = (1 : ℝ≥0∞)⁻¹
  rw [ENNReal.inv_div, ENNReal.inv_div, ← ENNReal.add_div] <;> norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
lemma derivative_conv {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ}
    (hf : LocallyIntegrable f volume)
    (hw : ∀ (i : Fin 3) (ψ : R3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, f x * (fderiv ℝ ψ x) (EuclideanSpace.single i (1 : ℝ))) = -(∫ x, g i x * ψ x))
    {k : R3 → ℝ} (hk : ContDiff ℝ (↑(⊤ : ℕ∞)) k) (hc : HasCompactSupport k) (x : R3) (i : Fin 3) :
    fderiv ℝ (f ⋆ k) x (EuclideanSpace.single i (1 : ℝ)) = (g i ⋆ k) x := by
  let D := EuclideanSpace.single i (1 : ℝ)
  have hh : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : R3 => k (x-y)) := hk.comp (contDiff_const.sub contDiff_id)
  have hb : HasCompactSupport (fun y : R3 => k (x-y)) := by
    let e : R3 ≃ₜ R3 := (Homeomorph.neg R3).trans (Homeomorph.addLeft x)
    exact hc.comp_homeomorph e
  have hψ (y : R3) : (fderiv ℝ (fun z : R3 => k (x-z)) y) D = -(fderiv ℝ k (x-y) D) := by
    have hsub : HasFDerivAt (fun y : R3 => x-y) (-(ContinuousLinearMap.id ℝ R3)) y := by
      simpa only [Pi.neg_apply, id_eq, sub_eq_add_neg] using ((hasFDerivAt_id (𝕜 := ℝ) y).neg.const_add x)
    have hk' := (hk.differentiable (by simp) (x-y)).hasFDerivAt
    change (fderiv ℝ (k ∘ (fun z : R3 => x-z)) y) D = _
    rw [(hk'.comp y hsub).fderiv]
    change fderiv ℝ k (x-y) (-D) = _
    exact map_neg _ _
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf (hk.of_le (by simp) : ContDiff ℝ 1 k) x
  rw [h.fderiv, convolution_precompR_apply _ hf (hc.fderiv ℝ) (hk.continuous_fderiv (by simp))]
  have hweak := hw i (fun y => k (x-y)) hh hb
  change (∫ y, f y * (fderiv ℝ (fun z : R3 => k (x-z)) y) D) = -(∫ y, g i y * k (x-y)) at hweak
  simp_rw [hψ, mul_neg, integral_neg] at hweak
  change (∫ y, f y * (fderiv ℝ k (x-y)) D) = ∫ y, g i y * k (x-y)
  exact neg_injective hweak

lemma clmBound (L : R3 →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin 3, ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  have hx : ∑ i : Fin 3, x i • EuclideanSpace.single i (1 : ℝ) = x := by
    ext i
    simp [Pi.single_apply, eq_comm (a := i)]
  conv_lhs => rw [← hx]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [map_smul, norm_smul, mul_comm]
  gcongr
  exact PiLp.norm_apply_le x i

set_option maxHeartbeats 2200000 in
lemma cutoffLp_aux {f χ : R3 → ℝ} (hf : InSobolevW1 pSob f)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {k : ℕ → R3 → ℝ} (hk : ∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (k n)) (hkc : ∀ n, HasCompactSupport (k n))
    (hcontract : ∀ (a : R3 → ℝ), MemLp a pSob volume → ∀ n, eLpNorm (a ⋆ k n) pSob volume ≤ eLpNorm a pSob volume)
    (hlimit : Tendsto (fun n => eLpNorm ((f ⋆ k n) - f) pSob volume) atTop (𝓝 0)) : MemLp (χ * f) qTest volume := by
  rcases hf with ⟨hf, g, hg, hw⟩
  have hp : 1 ≤ pSob := pSob_ge
  let u (n : ℕ) := f ⋆ k n
  let v (n : ℕ) := χ * u n
  have hu (n : ℕ) : ContDiff ℝ 1 (u n) :=
    (hkc n).contDiff_convolution_right _ (hf.locallyIntegrable hp) ((hk n).of_le (by simp))
  have hg' (i : Fin 3) (n : ℕ) : Continuous (g i ⋆ k n) :=
    (hkc n).continuous_convolution_right _ ((hg i).locallyIntegrable hp) (hk n).continuous
  have hv (n : ℕ) : ContDiff ℝ 1 (v n) := hχ.mul (hu n)
  obtain ⟨A, hA⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨B, hB⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  let D := ENNReal.ofReal A * (∑ i : Fin 3, eLpNorm (g i) pSob volume) + ENNReal.ofReal B * eLpNorm f pSob volume
  have hDt : D < ⊤ := by
    apply ENNReal.add_lt_top.mpr
    exact ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun i _ => (hg i).eLpNorm_lt_top),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top⟩
  have hDeriv (n : ℕ) : eLpNorm (fderiv ℝ (v n)) pSob volume ≤ D := by
    let a (x : R3) := A • (∑ i : Fin 3, (fun y => ‖(g i ⋆ k n) y‖)) x
    let b (x : R3) := B • ‖u n x‖
    have ha : Continuous a := by
      simp only [a, Finset.sum_apply]
      exact (continuous_finsetSum _ fun i _ => (hg' i n).norm).const_smul A
    have hb : Continuous b := (hu n).continuous.norm.const_smul B
    have hb₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have ha₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    refine (eLpNorm_mono (g := a + b) ?_).trans ((eLpNorm_add_le ha.aestronglyMeasurable hb.aestronglyMeasurable hp).trans ?_)
    · intro x
      change ‖fderiv ℝ (χ * u n) x‖ ≤ ‖a x + b x‖
      rw [fderiv_mul (hχ.differentiable (by simp) x) ((hu n).differentiable (by simp) x)]
      refine (norm_add_le _ _).trans ((le_abs_self _).trans' ?_)
      simp only [norm_smul]
      have hcl := clmBound (fderiv ℝ (u n) x)
      simp_rw [show ∀ i : Fin 3, fderiv ℝ (u n) x (EuclideanSpace.single i (1 : ℝ)) = (g i ⋆ k n) x from
        fun i => derivative_conv (hf.locallyIntegrable hp) hw (hk n) (hkc n) x i] at hcl
      simp only [a, b, Finset.sum_apply, smul_eq_mul, mul_comm B]
      gcongr <;> first | exact hA x | exact hB x
    · unfold D
      change eLpNorm (A • (∑ i : Fin 3, (fun y => ‖(g i ⋆ k n) y‖))) pSob volume +
        eLpNorm (B • (fun x => ‖u n x‖)) pSob volume ≤ _
      rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_of_nonneg ha₀, Real.enorm_of_nonneg hb₀]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ bot_le) (mul_le_mul_of_nonneg_left (hcontract f hf n) bot_le)
      refine (eLpNorm_sum_le (fun i _ => (hg' i n).norm.aestronglyMeasurable) hp).trans ?_
      simp_rw [eLpNorm_norm]
      exact Finset.sum_le_sum fun i _ => hcontract (g i) (hg i) n
  let C := (eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure R3) (tsupport χ) (12/5) (7/2) : ℝ≥0)
  have hSob (n : ℕ) : eLpNorm (v n) qTest volume ≤ (C : ℝ≥0∞) * D := by
    have hs : Function.support (v n) ⊆ tsupport χ := by
      intro x hx
      apply subset_tsupport χ
      exact fun he => hx (by simp [v, he])
    have hS := eLpNorm_le_eLpNorm_fderiv_of_le (volume : Measure R3) (hv n) hs
      (p := (12/5 : ℝ≥0)) (q := (7/2 : ℝ≥0)) (by rw [le_div_iff₀ (by norm_num : (0:ℝ≥0)<5)]; norm_num)
      (by norm_num [finrank_euclideanSpace]) (by norm_num [finrank_euclideanSpace]) hχc.isBounded
    have he : (↑(12 / 5 : ℝ≥0) : ℝ≥0∞) = pSob := by norm_num [pSob]
    have he' : (↑(7 / 2 : ℝ≥0) : ℝ≥0∞) = qTest := by norm_num [qTest]
    rw [he, he'] at hS
    exact hS.trans (by gcongr; exact hDeriv n)
  have hm := hχ.continuous.aestronglyMeasurable.mul hf.1
  have hlim : Tendsto (fun n => ENNReal.ofReal A * eLpNorm ((f ⋆ k n) - f) pSob volume) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) hlimit (Or.inr ENNReal.ofReal_ne_top)
  have hLim : Tendsto (fun n => eLpNorm (v n - χ * f) pSob volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := u n - f) _
    exact ae_of_all _ fun x => by
      change ‖χ x * u n x - χ x * f x‖ ≤ A * ‖u n x - f x‖
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  have hin := tendstoInMeasure_of_tendsto_eLpNorm (p := pSob) (ne_of_gt (zero_lt_one.trans_le hp))
    (fun n => (hv n).continuous.aestronglyMeasurable) hm hLim
  exact ⟨hm, (eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hSob) hin
    (fun n => (hv n).continuous.aestronglyMeasurable)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hDt)⟩

set_option maxHeartbeats 1200000 in
lemma cutoffLp {f χ : R3 → ℝ} (hf : InSobolevW1 pSob f) (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) : MemLp (χ * f) qTest volume := by
  let b : ContDiffBump (0 : R3) := ⟨1, 2, by norm_num, by norm_num⟩
  let k := b.normed (volume : Measure R3)
  let ν := (volume : Measure R3).withDensity fun x => (k x).toNNReal
  let : IsProbabilityMeasure ν := probDensity b.nonneg_normed b.integrable_normed b.integral_normed
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrL : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hr⟩
  have hk : ContDiff ℝ (↑(⊤ : ℕ∞)) k := b.contDiff_normed
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  have hm (s : ℝ) : Measurable (fun y : R3 => s • y) := by fun_prop
  refine cutoffLp_aux hf hχ hχc (k := fun n => dil k (r n)) ?_ ?_ ?_ ?_
  · intro n
    have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : R3 => (r n)⁻¹ • x) := by fun_prop
    exact contDiff_const.mul (hk.comp h)
  · intro n
    let e : R3 ≃ₜ R3 := Homeomorph.smul (Units.mk0 (r n)⁻¹ (inv_ne_zero (hr n).ne'))
    apply (hc.comp_homeomorph e).mono
    intro x hx
    change k ((r n)⁻¹ • x) ≠ 0
    exact fun he => hx (by simp [dil, he])
  · intro a ha n
    rw [scaledConv a hk.continuous.measurable b.nonneg_normed (hr n)]
    let := Measure.isProbabilityMeasure_map (μ := ν) (hm (r n)).aemeasurable
    exact (avg_translate (ν := ν.map (fun y => r n • y)) pSob_ge pSob_tt ha).2.1
  · have hl := avgLimit pSob_ge pSob_tt hf.1 (ν := ν) (fun s y => s • y) hm (fun y => by
      have h : Continuous (fun s : ℝ => s • y) := by fun_prop
      simpa only [zero_smul] using (h.tendsto 0).mono_left nhdsWithin_le_nhds)
    refine (hl.comp hrL).congr (fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [scaledConv f hk.continuous.measurable b.nonneg_normed (hr n)]

lemma gaussInt (ε : ℝ) (hε : 0 < ε) :
    Integrable (gaussianKernel ε) volume ∧ (∫ z : R3, gaussianKernel ε z) = 1 := by
  have hb : 0 < ε⁻¹ := inv_pos.mpr hε
  have hr : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  have hi : (∫ z : R3, gaussianKernel ε z) = 1 := by
    unfold gaussianKernel
    simp_rw [show ∀ z : R3, -(‖z‖ ^ 2) / ε = -ε⁻¹ * ‖z‖ ^ 2 by intro; ring]
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, div_inv_eq_mul]
    change (Real.pi * ε) ^ (-(3 : ℝ) / 2) * (Real.pi * ε) ^ ((3 : ℝ) / 2) = 1
    rw [← Real.rpow_add hr]
    norm_num
  exact ⟨by by_contra h; rw [integral_undef h] at hi; norm_num at hi, hi⟩

lemma gaussScale (r : ℝ) (hr : 0 < r) (x : R3) :
    gaussianKernel (r^2) x = dil (gaussianKernel 1) r x := by
  unfold gaussianKernel dil
  simp only [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_one]
  change (Real.pi * r ^ 2) ^ (-(3:ℝ) / 2) * _ = (r ^ 3)⁻¹ * (Real.pi ^ (-(3:ℝ) / 2) * _)
  have h1 : (r ^ (2:ℕ)) ^ (-(3:ℝ) / 2) = (r ^ (3:ℕ))⁻¹ := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, show (↑(2:ℕ) : ℝ) * (-3 / 2) = -3 by norm_num, Real.rpow_neg hr.le]
    exact congrArg Inv.inv (Real.rpow_natCast r 3)
  rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg r), h1]
  have h2 : -(‖x‖ ^ 2) / r ^ 2 = -((r⁻¹ * ‖x‖) ^ 2) := by rw [mul_pow, inv_pow]; ring
  rw [h2]
  ring

lemma gaussCont (ε : ℝ) : Continuous (gaussianKernel ε) := by
  unfold gaussianKernel
  fun_prop
lemma gaussNonneg (ε : ℝ) (hε : 0 < ε) (x : R3) : 0 ≤ gaussianKernel ε x := by
  unfold gaussianKernel
  exact mul_nonneg (Real.rpow_nonneg (mul_nonneg Real.pi_pos.le hε.le) _) (Real.exp_nonneg _)
lemma gauss_eq (ε : ℝ) (hε : 0 < ε) : gaussianKernel ε = dil (gaussianKernel 1) (Real.sqrt ε) := by
  simpa only [Real.sq_sqrt hε.le] using funext (gaussScale (Real.sqrt ε) (Real.sqrt_pos.2 hε))

abbrev SpaceTime := ℝ × R3
instance : (volume : Measure SpaceTime).IsAddRightInvariant := by
  constructor
  intro x
  exact ((measurePreserving_add_right (volume : Measure ℝ) x.1).prod
    (measurePreserving_add_right (volume : Measure R3) x.2)).map_eq

noncomputable def baseGauss : Measure R3 := (volume : Measure R3).withDensity fun y => (gaussianKernel 1 y).toNNReal
instance : IsProbabilityMeasure baseGauss := probDensity (gaussNonneg 1 one_pos) (gaussInt 1 one_pos).1 (gaussInt 1 one_pos).2

def liftSpace (y : R3) : SpaceTime := (0,y)
lemma liftClosed : Topology.IsClosedEmbedding liftSpace := by
  refine ⟨isEmbedding_prodMkRight (0 : ℝ), ?_⟩
  have he : Set.range liftSpace = (Prod.fst : SpaceTime → ℝ) ⁻¹' {0} := by
    ext p
    constructor
    · rintro ⟨y,rfl⟩
      rfl
    · intro hp
      exact ⟨p.2, Prod.ext hp.symm rfl⟩
  rw [he]
  exact isClosed_singleton.preimage continuous_fst

noncomputable def spaceGauss (ε : ℝ) : Measure SpaceTime :=
  (baseGauss.map (fun y : R3 => Real.sqrt ε • y)).map liftSpace

lemma spaceGauss_eq (ε : ℝ) : spaceGauss ε = baseGauss.map (fun y : R3 => liftSpace (Real.sqrt ε • y)) := by
  unfold spaceGauss
  rw [Measure.map_map liftClosed.continuous.measurable (by fun_prop)]
  rfl

instance (ε : ℝ) : IsProbabilityMeasure (spaceGauss ε) := by
  rw [spaceGauss_eq]
  have hm : Measurable (fun y : R3 => Real.sqrt ε • y) := by fun_prop
  exact Measure.isProbabilityMeasure_map (liftClosed.continuous.measurable.comp hm).aemeasurable

lemma spaceGauss_symm {ε : ℝ} (hε : 0 < ε) (H : SpaceTime → ℝ) :
    (∫ y, H (-y) ∂spaceGauss ε) = ∫ y, H y ∂spaceGauss ε := by
  let r := Real.sqrt ε
  let e : R3 ≃ᵐ R3 := (Homeomorph.smul (Units.mk0 r (Real.sqrt_pos.2 hε).ne')).toMeasurableEquiv
  unfold spaceGauss
  rw [liftClosed.integral_map, liftClosed.integral_map]
  change (∫ y, H (-liftSpace y) ∂baseGauss.map e) = ∫ y, H (liftSpace y) ∂baseGauss.map e
  rw [integral_map_equiv, integral_map_equiv]
  unfold baseGauss
  have hh : Measurable (fun y => (gaussianKernel 1 y).toNNReal) := (gaussCont 1).measurable.real_toNNReal
  rw [integral_withDensity_eq_integral_smul hh, integral_withDensity_eq_integral_smul hh]
  have h := integral_neg_eq_self (μ := (volume : Measure R3))
    (fun y => (gaussianKernel 1 y).toNNReal • H (liftSpace (r • y)))
  simpa [e, liftSpace, gaussianKernel] using h

lemma avg_space_eq (a : SpaceTime → ℝ) {ε : ℝ} (hε : 0 < ε) (x : SpaceTime) :
    avg (spaceGauss ε) a x = spatialConv (fun y => a (x.1,y)) ε x.2 := by
  unfold avg spaceGauss
  rw [liftClosed.integral_map]
  have hh (y : R3) : x - liftSpace y = (x.1, x.2 - y) := Prod.ext (sub_zero _) rfl
  simp_rw [hh]
  change avg (baseGauss.map (fun y : R3 => Real.sqrt ε • y)) (fun y => a (x.1,y)) x.2 = _
  unfold baseGauss
  rw [← scaledConv _ (gaussCont 1).measurable (gaussNonneg 1 one_pos) (Real.sqrt_pos.2 hε), ← gauss_eq ε hε]
  rfl

lemma spaceGaussLimit {w : SpaceTime → ℝ} (hw : MemLp w qTest volume) :
    Tendsto (fun ε : ℝ => eLpNorm (avg (spaceGauss ε) w - w) qTest volume) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using Real.sqrt_pos.2 hε
  have h := avgLimit qTest_ge qTest_tt hw (ν := baseGauss) (fun r y => liftSpace (r • y))
    (fun r => liftClosed.continuous.measurable.comp (by fun_prop)) (fun y => by
      have hh : Continuous (fun r : ℝ => liftSpace (r • y)) := liftClosed.continuous.comp (by fun_prop)
      simpa only [zero_smul, show liftSpace 0 = 0 from rfl] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds)
  simpa only [Function.comp_def, spaceGauss_eq] using h.comp hs

lemma pairing_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {k u : A → ℝ} (hk : MemLp k pK μ) (hu : MemLp u qTest μ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : eLpNorm k pK μ ≤ C) : ‖∫ x, k x * u x ∂μ‖ ≤ (C * eLpNorm u qTest μ).toReal := by
  let := pConj
  apply (norm_integral_le_integral_norm _).trans
  change (∫ x, ‖(k * u) x‖ ∂μ) ≤ _
  rw [integral_norm_eq_lintegral_enorm (hk.1.mul hu.1), ← eLpNorm_one_eq_lintegral_enorm]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hC hu.eLpNorm_lt_top.ne) ?_
  exact (eLpNorm_smul_le_mul_eLpNorm hu.1 hk.1).trans (by gcongr)

set_option maxHeartbeats 1000000 in
lemma avgPair {ν : Measure SpaceTime} [IsProbabilityMeasure ν]
    (hν : ∀ H : SpaceTime → ℝ, (∫ y, H (-y) ∂ν) = ∫ y, H y ∂ν)
    {k w : SpaceTime → ℝ} (hk : MemLp k pK volume) (hw : MemLp w qTest volume) :
    (∫ x, avg ν k x * w x) = ∫ x, k x * avg ν w x := by
  let := pConj
  let J : SpaceTime × SpaceTime → ℝ := fun z => k (z.1-z.2) * w z.1
  let J' : SpaceTime × SpaceTime → ℝ := fun z => k z.1 * w (z.1-z.2)
  have hJ : Integrable J (volume.prod ν) :=
    (transLp pK_nz pK_tt hk).integrable_mul (baseLp qTest_nz qTest_tt hw)
  have hJ' : Integrable J' (volume.prod ν) :=
    (baseLp pK_nz pK_tt hk).integrable_mul (transLp qTest_nz qTest_tt hw)
  calc
    _ = ∫ x, ∫ y, J (x,y) ∂ν := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change (∫ y, k (x-y) ∂ν) * w x = ∫ y, k (x-y) * w x ∂ν
      exact (integral_mul_const _ _).symm
    _ = ∫ y, (∫ x, J (x,y)) ∂ν := integral_integral_swap hJ
    _ = ∫ y, (∫ x, J' (x,-y)) ∂ν := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      have h := integral_sub_right_eq_self (μ := (volume : Measure SpaceTime)) (fun x => k x * w (x+y)) y
      simpa [J, J', sub_neg_eq_add] using h
    _ = ∫ y, (∫ x, J' (x,y)) ∂ν := hν (fun y => ∫ x, J' (x,y))
    _ = ∫ x, ∫ y, J' (x,y) ∂ν := (integral_integral_swap hJ').symm
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change (∫ y, k x * w (x-y) ∂ν) = k x * ∫ y, w (x-y) ∂ν
      exact integral_const_mul _ _

lemma normProdBound {p : ℝ≥0∞} (hp : p ≠ 0) (ht : p ≠ ⊤)
    {a : SpaceTime → ℝ} (hm : AEStronglyMeasurable a volume)
    {s : Set ℝ} (hs : MeasurableSet s) {M : ℝ≥0∞}
    (hb : ∀ᵐ t ∂volume, eLpNorm (fun x => a (t,x)) p volume ≤ s.indicator (fun _ => M) t) :
    eLpNorm a p volume ≤ ((volume : Measure ℝ) s * M ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht]
  change (∫⁻ z, ‖a z‖ₑ ^ p.toReal ∂(volume.prod volume)) ^ (1 / p.toReal) ≤ _
  have hme : AEMeasurable (fun z => ‖a z‖ₑ) (volume : Measure SpaceTime) := hm.enorm
  rw [lintegral_prod _ (hme.pow_const _)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  calc
    _ ≤ ∫⁻ t, s.indicator (fun _ => M ^ p.toReal) t := by
      apply lintegral_mono_ae
      filter_upwards [hb] with t ht'
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht] at ht'
      have hpr := ENNReal.toReal_pos hp ht
      have h := ENNReal.rpow_le_rpow ht' hpr.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at h
      by_cases hx : t ∈ s
      · simpa only [indicator_of_mem hx] using h
      · simpa only [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hpr] using h
    _ = _ := by rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, mul_comm]

lemma normProdConstFinite {p M : ℝ≥0∞} {s : Set ℝ} (hM : M ≠ ⊤) (hs : (volume : Measure ℝ) s < ⊤) :
    ((volume : Measure ℝ) s * M ^ p.toReal) ^ (1 / p.toReal) < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top hs.ne (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hM).ne)

end OMA

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_419103.main := by
  intro f hf K hKm hC φ hφ hcφ
  obtain ⟨M, hMt, hM⟩ := hC
  obtain ⟨R, hR⟩ := hcφ.isBounded.subset_closedBall (0 : SpaceTime)
  let s := Metric.closedBall (0 : ℝ) R
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  let χ : ContDiffBump (0 : R3) := ⟨max R 1, max R 1 + 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), by linarith⟩
  let F : R3 → ℝ := (χ : R3 → ℝ) * f
  have hF : MemLp F qTest volume := cutoffLp hf χ.contDiff χ.hasCompactSupport
  let w (x : SpaceTime) := F x.2 * φ x
  have hφt (x : SpaceTime) (hx : φ x ≠ 0) : x.1 ∈ s := by
    have hh := hR (subset_tsupport φ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hh ⊢
    exact (norm_fst_le x).trans hh
  have hχ (x : SpaceTime) (hx : φ x ≠ 0) : χ x.2 = 1 := by
    apply χ.one_of_mem_closedBall
    have hh := hR (subset_tsupport φ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hh ⊢
    exact (norm_snd_le x).trans (hh.trans (le_max_left _ _))
  obtain ⟨B,hB⟩ := hcφ.exists_bound_of_continuous hφ.continuous
  have hwm : AEStronglyMeasurable w volume := hF.1.comp_snd.mul hφ.continuous.aestronglyMeasurable
  have hw : MemLp w qTest volume := by
    let C := ENNReal.ofReal B * eLpNorm F qTest volume
    refine ⟨hwm, (normProdBound qTest_nz qTest_tt hwm hs (M := C) ?_).trans_lt
      (normProdConstFinite (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.eLpNorm_lt_top.ne) measure_closedBall_lt_top)⟩
    refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ s
    · rw [indicator_of_mem ht]
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := F) _
      exact ae_of_all _ fun x => by
        change ‖F x * φ (t,x)‖ ≤ B * ‖F x‖
        rw [norm_mul, mul_comm ‖F x‖]
        exact mul_le_mul_of_nonneg_right (hB (t,x)) (norm_nonneg _)
    · have he : (fun x : R3 => w (t,x)) = 0 := by
        funext x
        have hz : φ (t,x) = 0 := by by_contra hn; exact ht (hφt (t,x) hn)
        simp [w, hz]
      simp [he, indicator_of_notMem ht]
  let a (ε : ℝ) : SpaceTime → ℝ := (Prod.fst ⁻¹' s).indicator (Function.uncurry (K ε))
  let C := ((volume : Measure ℝ) s * M ^ pK.toReal) ^ (1 / pK.toReal)
  have hCt : C ≠ ⊤ := (normProdConstFinite hMt measure_closedBall_lt_top).ne
  have ha (ε : ℝ) (hε : 0 < ε) : MemLp (a ε) pK volume ∧ eLpNorm (a ε) pK volume ≤ C := by
    have hm : AEStronglyMeasurable (a ε) volume := (hKm ε hε).indicator (hs.preimage measurable_fst)
    have hb : eLpNorm (a ε) pK volume ≤ C := by
      apply normProdBound pK_nz pK_tt hm hs
      refine ae_of_all _ fun t => ?_
      by_cases ht : t ∈ s
      · simpa [a, ht, Function.uncurry] using (hM ε hε t).2
      · simp [a, ht]
    exact ⟨⟨hm, hb.trans_lt hCt.lt_top⟩, hb⟩
  let := pConj
  have he (ε : ℝ) (hε : 0 < ε) :
      (∫ x : SpaceTime, f x.2 * (K ε x.1 x.2 - spatialConv (K ε x.1) ε x.2) * φ x) =
      -(∫ x : SpaceTime, a ε x * ((avg (spaceGauss ε) w) x - w x)) := by
    have hk := (ha ε hε).1
    have hka := (avg_translate pK_ge pK_tt (ν := spaceGauss ε) hk).1
    have hwa := (avg_translate qTest_ge qTest_tt (ν := spaceGauss ε) hw).1
    calc
      _ = ∫ x : SpaceTime, (a ε x - avg (spaceGauss ε) (a ε) x) * w x := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        change f x.2 * (K ε x.1 x.2 - spatialConv (K ε x.1) ε x.2) * φ x =
          (a ε x - avg (spaceGauss ε) (a ε) x) * w x
        by_cases hz : φ x = 0
        · simp [w, hz]
        · have ht := hφt x hz
          have ha' : a ε x = K ε x.1 x.2 := by simp [a, ht, Function.uncurry]
          have he' : (fun y : R3 => a ε (x.1,y)) = K ε x.1 := by
            funext y
            simp [a, ht, Function.uncurry]
          rw [ha', avg_space_eq _ hε, he']
          simp only [w, F, Pi.mul_apply, hχ x hz, one_mul]
          ring
      _ = _ := by
        have hi₀ : Integrable (fun x => a ε x * w x) := hk.integrable_mul hw
        have hi₁ : Integrable (fun x => avg (spaceGauss ε) (a ε) x * w x) := hka.integrable_mul hw
        have hi₂ : Integrable (fun x => a ε x * avg (spaceGauss ε) w x) := hk.integrable_mul hwa
        simp_rw [sub_mul, mul_sub]
        rw [integral_sub hi₀ hi₁, integral_sub hi₂ hi₀, avgPair (spaceGauss_symm hε) hk hw]
        ring
  have hlim := spaceGaussLimit hw
  have hlim' : Tendsto (fun ε : ℝ => (C * eLpNorm (avg (spaceGauss ε) w - w) qTest volume).toReal) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := C) hlim (Or.inr hCt)
    rw [mul_zero] at h
    simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hfin : Tendsto (fun ε : ℝ => ∫ x : SpaceTime, a ε x * (avg (spaceGauss ε) w x - w x)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim'
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact pairing_le (ha ε hε).1 (((avg_translate qTest_ge qTest_tt (ν := spaceGauss ε) hw).1).sub hw) hCt (ha ε hε).2
  refine (by simpa only [neg_zero] using hfin.neg : Tendsto
    (fun ε : ℝ => -(∫ x : SpaceTime, a ε x * (avg (spaceGauss ε) w x - w x))) (𝓝[>] 0) (𝓝 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (he ε hε).symm