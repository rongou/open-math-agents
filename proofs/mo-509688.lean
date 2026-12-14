import OMAStatements.S_mo_509688

-- Credit: @ilpoli (Codex)
-- Julian Bleicher proposed first minimizing over probability measures in
-- https://mathoverflow.net/questions/509688. The step to prove is absolute continuity.
-- Vary the measure by shifting a tapered part in both directions. Fourth-power
-- convexity gains a weighted Fourier integral, whereas both the mass loss and
-- the frequency translation error are quadratic in the shift.

section
open MeasureTheory Filter Set FourierTransform
open scoped ENNReal NNReal Real FourierTransform SchwartzMap Convolution
namespace White
noncomputable section

def hat (μ : Measure ℝ) (t : ℝ) : ℂ := charFun μ (-(2 * Real.pi) * t)

lemma hat_eq (μ : Measure ℝ) :
    hat μ = VectorFourier.fourierIntegral 𝐞 μ (innerₗ ℝ) (1 : ℝ → ℂ) := by
  ext1 t
  rw [hat, charFun_eq_fourierIntegral', smul_eq_mul, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ (by positivity), one_mul]

lemma dual (μ : Measure ℝ) [IsFiniteMeasure μ] (g : 𝓢(ℝ, ℂ)) :
    ∫ t, g t * hat μ t = ∫ x, (𝓕 g) x ∂μ := by
  rw [hat_eq]
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar
    continuous_inner (ν := volume) (show Integrable (1 : ℝ → ℂ) μ from integrable_const 1) g.integrable
  simpa [mul_comm] using! h

lemma inverse (μ : Measure ℝ) [IsFiniteMeasure μ] (h : MemLp (hat μ) 2 volume)
    (g : 𝓢(ℝ, ℂ)) :
    ∫ x, g x * (𝓕⁻ (h.toLp (hat μ)) : Lp ℂ 2 (volume : Measure ℝ)) x = ∫ x, g x ∂μ := by
  have he := DFunLike.congr_fun (Lp.fourierInv_toTemperedDistribution_eq (h.toLp (hat μ))) g
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at he
  simp only [smul_eq_mul] at he
  have hdual := dual μ (𝓕⁻ g)
  rw [fourier_fourierInv_eq] at hdual
  rw [← he, ← hdual]
  exact integral_congr_ae (EventuallyEq.rfl.mul h.coeFn_toLp)


lemma eq_tests (μ : Measure ℝ) {a b : ℝ → ℂ}
    (ha : LocallyIntegrable a μ) (hb : LocallyIntegrable b μ)
    (ht : ∀ g : 𝓢(ℝ, ℂ), ∫ x, g x * a x ∂μ = ∫ x, g x * b x ∂μ) :
    a =ᵐ[μ] b := by
  refine ae_eq_of_integral_contDiff_smul_eq ha hb fun g hg hk => ?_
  have hgc := Complex.ofRealCLM.contDiff.comp hg
  have hkc : HasCompactSupport (fun x => (g x : ℂ)) :=
    hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  simpa only [Complex.real_smul] using! ht (hkc.toSchwartzMap hgc)

lemma local_weight {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν] (ac : μ ≪ ν)
    {f : ℝ → ℂ} (hf : LocallyIntegrable f μ) :
    LocallyIntegrable (fun x => (μ.rnDeriv ν x).toReal • f x) ν := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  rw [← integrable_indicator_iff hk.measurableSet]
  have hi := (integrable_indicator_iff hk.measurableSet).mpr (hf.integrableOn_isCompact hk)
  have e : K.indicator (fun x => (μ.rnDeriv ν x).toReal • f x) =
      fun x => (μ.rnDeriv ν x).toReal • K.indicator f x := by
    ext1 x
    by_cases hx : x ∈ K <;> simp [hx]
  rw [e]
  exact (integrable_rnDeriv_smul_iff ac).mpr hi

lemma test_ac (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℂ)
    (hf : LocallyIntegrable f) (ht : ∀ g : 𝓢(ℝ, ℂ), ∫ x, g x * f x = ∫ x, g x ∂μ) :
    μ ≪ volume := by
  let ν := μ + volume
  have ac : μ ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right _
  have av : volume ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right' _
  have e := eq_tests ν (local_weight ac (integrable_const (1 : ℂ)).locallyIntegrable)
    (local_weight av hf) (by
      intro g
      simp only [mul_smul_comm, mul_one, integral_rnDeriv_smul ac, integral_rnDeriv_smul av]
      exact (ht g).symm)
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have h := integral_congr_ae (ae_restrict_of_ae (s := s) e)
  rw [setIntegral_rnDeriv_smul ac hs, setIntegral_rnDeriv_smul av hs, Measure.restrict_eq_zero.mpr h0,
    integral_zero_measure, setIntegral_const] at h
  simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using h

lemma hat_cont (μ : Measure ℝ) [IsFiniteMeasure μ] : Continuous (hat μ) :=
  continuous_charFun.comp (continuous_const.mul continuous_id')

lemma ac_of_hat {μ : Measure ℝ} [IsFiniteMeasure μ] (h : eLpNorm (hat μ) 2 < ∞) :
    μ ≪ volume := by
  have hm : MemLp (hat μ) 2 volume := ⟨(hat_cont μ).aestronglyMeasurable, h⟩
  apply test_ac μ (𝓕⁻ (hm.toLp (hat μ)) : Lp ℂ 2 volume)
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  exact inverse μ hm

lemma norm_hat (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℂ}
    (hf : Integrable f) (ht : ∀ g : 𝓢(ℝ, ℂ), ∫ x, g x * f x = ∫ x, g x ∂μ) :
    eLpNorm (hat μ) 2 = eLpNorm f 2 := by
  by_cases h : eLpNorm (hat μ) 2 < ∞
  · have hm : MemLp (hat μ) 2 volume := ⟨(hat_cont μ).aestronglyMeasurable, h⟩
    let u : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hm.toLp (hat μ))
    have hu := eq_tests volume ((Lp.memLp u).locallyIntegrable (by norm_num))
      hf.locallyIntegrable fun g => (inverse μ hm g).trans (ht g).symm
    rw [← eLpNorm_congr_ae hu, ← Lp.enorm_def, ← Lp.enorm_toLp hm]
    exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm.enorm_map _ |>.symm
  by_cases h' : eLpNorm f 2 < ∞
  · have hm : MemLp f 2 volume := ⟨hf.aestronglyMeasurable, h'⟩
    let u : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hm.toLp f)
    have hu : (u : ℝ → ℂ) =ᵐ[volume] hat μ := by
      refine eq_tests volume ((Lp.memLp u).locallyIntegrable (by norm_num))
        (hat_cont μ).locallyIntegrable fun g => ?_
      have he := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (hm.toLp f)) g
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply] at he
      simp only [smul_eq_mul] at he
      rw [dual, ← ht]
      exact he.symm.trans (integral_congr_ae (EventuallyEq.rfl.mul hm.coeFn_toLp))
    exact (h ((eLpNorm_congr_ae hu).symm.trans_lt (Lp.memLp u).2)).elim
  exact le_antisymm (le_top.trans (not_lt.mp h')) (le_top.trans (not_lt.mp h))

def dens (μ : Measure ℝ) (x : ℝ) : ℝ := (μ.rnDeriv volume x).toReal

lemma norm_dens {μ : Measure ℝ} [IsFiniteMeasure μ] (ac : μ ≪ volume) :
    eLpNorm (hat μ) 2 = eLpNorm (dens μ) 2 := by
  rw [norm_hat μ (f := fun x => (dens μ x : ℂ))]
  · exact eLpNorm_congr_norm_ae (Eventually.of_forall fun x => Complex.norm_real _)
  · exact Measure.integrable_toReal_rnDeriv.ofReal
  · intro g
    simpa [dens, Complex.real_smul, mul_comm] using
      (integral_rnDeriv_smul (f := fun x => g x) ac)

lemma norm_hat_mono {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (le : μ ≤ ν) :
    eLpNorm (hat μ) 2 ≤ eLpNorm (hat ν) 2 := by
  by_cases h : eLpNorm (hat ν) 2 < ∞
  · have av := ac_of_hat h
    rw [norm_dens av, norm_dens (le.absolutelyContinuous.trans av)]
    apply eLpNorm_mono_ae
    have he := Measure.rnDeriv_add (ν - μ) μ volume
    rw [Measure.sub_add_cancel_of_le le] at he
    filter_upwards [he, Measure.rnDeriv_lt_top ν volume] with x hx hfin
    simp only [dens, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hfin.ne (le_trans (le_add_self) hx.ge)
  exact le_top.trans (not_lt.mp h)

def energy (μ : Measure ℝ) : ℝ≥0∞ := ∫⁻ t, ‖hat μ t‖ₑ ^ 4

lemma energy_eq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    energy μ = eLpNorm (hat (μ ∗ μ)) 2 ^ 2 := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (f := hat (μ ∗ μ)) (μ := volume) (p := 2) (by norm_num)
  norm_num at he
  rw [energy, he]
  apply lintegral_congr
  intro t
  rw [hat, hat, charFun_conv, enorm_mul, ← sq, ← pow_mul]

lemma energy_mono {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (le : μ ≤ ν) :
    energy μ ≤ energy ν := by
  rw [energy_eq, energy_eq]
  exact ENNReal.pow_le_pow_left (norm_hat_mono
    (Measure.map_mono (Measure.prod_mono le le) (measurable_fst.add measurable_snd)))

lemma energy_ac {μ : Measure ℝ} [IsFiniteMeasure μ] (h : energy μ < ∞) :
    μ ∗ μ ≪ volume := by
  apply ac_of_hat
  rw [energy_eq] at h
  by_contra! h'
  rw [top_unique h', ENNReal.top_pow (by decide : 2 ≠ 0)] at h
  exact lt_irrefl _ h

lemma energy_density (μ : Measure ℝ) [IsFiniteMeasure μ] (ac : μ ≪ volume)
    {f : ℝ → ℝ} (hf : f =ᵐ[volume] dens μ) :
    energy μ = eLpNorm (convolution f f (ContinuousLinearMap.lsmul ℝ ℝ) volume) 2 ^ 2 := by
  rw [energy_eq, norm_dens (Measure.conv_absolutelyContinuous ac),
    convolution_congr _ hf hf]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [rnDeriv_conv ac ac] with x hx
  rw [dens, hx, lconvolution_def, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have md : Measurable (dens μ) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    apply lintegral_congr_ae
    have hh := Measure.rnDeriv_lt_top μ volume
    filter_upwards [hh, (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hh]
      with y hy hy'
    rw [dens, dens, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne,
      ENNReal.ofReal_toReal hy'.ne, sub_eq_neg_add]
  · exact Eventually.of_forall fun y => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact (md.mul (md.comp (measurable_const.sub measurable_id))).aestronglyMeasurable

open scoped Topology

def box : Set ℝ := Icc (-1 / 2) (1 / 2)

def Best (μ : Measure ℝ) : Prop :=
  μ boxᶜ = 0 ∧ ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν boxᶜ = 0 → energy μ ≤ energy ν

lemma energy_lsc : LowerSemicontinuous (fun μ : ProbabilityMeasure ℝ => energy μ) := by
  intro μ
  apply lowerSemicontinuousAt_iff_le_liminf.mpr
  let F (ν : ProbabilityMeasure ℝ) (t : ℝ) := ‖hat ν t‖ₑ ^ 4
  have h (t : ℝ) : Tendsto (fun ν => F ν t) (𝓝 μ) (𝓝 (F μ t)) := by
    have hc : Tendsto (fun ν : ProbabilityMeasure ℝ => hat ν t) (𝓝 μ) (𝓝 (hat μ t)) := by
      have hh := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
        (show Tendsto id (𝓝 μ) (𝓝 μ) from tendsto_id)
      simp_rw [hat, charFun_eq_integral_innerProbChar]
      exact hh (BoundedContinuousFunction.innerProbChar (-(2 * Real.pi) * t))
    exact ((ENNReal.continuous_pow 4).tendsto _).comp hc.enorm
  refine le_trans ?_ (lintegral_liminf_le (f := F) (u := 𝓝 μ) fun ν =>
    ((ENNReal.continuous_pow 4).comp (hat_cont ν).enorm).measurable)
  exact lintegral_mono fun x => (h x).liminf_eq.ge

set_option maxHeartbeats 800000 in
lemma minimum : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Best μ := by
  let S := {μ : ProbabilityMeasure ℝ | ∀ _ : ℕ, μ boxᶜ ≤ 0}
  have hc : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ => 0) (K := fun _ => box) tendsto_const_nhds (fun _ => isCompact_Icc) (.inl inferInstance)
  have he (μ : ProbabilityMeasure ℝ) : μ ∈ S ↔ (μ : Measure ℝ) boxᶜ = 0 := by
    simp [S]
  have hs : S.Nonempty := by
    refine ⟨⟨Measure.dirac 0, inferInstance⟩, (he _).mpr ?_⟩
    change Measure.dirac (0 : ℝ) boxᶜ = 0
    have hh : (0 : ℝ) ∈ box := by norm_num [box]
    have hb : MeasurableSet boxᶜ := measurableSet_Icc.compl
    rw [Measure.dirac_apply' _ hb, Set.indicator_of_notMem (notMem_compl_iff.mpr hh)]
  obtain ⟨μ, hμ, hbest⟩ := (energy_lsc.lowerSemicontinuousOn S).exists_isMinOn hs hc
  exact ⟨μ, inferInstance, (he μ).mp hμ, fun ν hv hz => hbest ((he ⟨ν,hv⟩).mpr hz)⟩

open Real

def taper (x : ℝ) : ℝ := (1 + cos (2 * π * x)) / 8

lemma taper_pos (x : ℝ) : 0 ≤ taper x := by
  unfold taper
  linarith [neg_one_le_cos (2 * π * x)]

lemma taper_cont : Continuous taper := by unfold taper; fun_prop

def middle (μ : Measure ℝ) : Measure ℝ := μ.withDensity fun x => ENNReal.ofReal (taper x)

lemma twice_le (μ : Measure ℝ) : middle μ + middle μ ≤ μ := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.add_apply, middle, withDensity_apply _ hs, ← lintegral_add_left
    taper_cont.measurable.ennreal_ofReal]
  calc
    _ ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_add (taper_pos _) (taper_pos _), ENNReal.ofReal_le_one]
      unfold taper
      linarith [cos_le_one (2 * π * x)]
    _ = _ := by simp

instance middleFinite (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (middle μ) :=
  isFiniteMeasure_of_le μ (le_trans (le_add_of_nonneg_right (show 0 ≤ middle μ from bot_le)) (twice_le μ))

def shift (μ : Measure ℝ) (h : ℝ) : Measure ℝ := μ.map fun x => x + h

instance shiftFinite (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) : IsFiniteMeasure (shift μ h) :=
  inferInstanceAs (IsFiniteMeasure (μ.map fun x => x + h))

def pulse (μ : Measure ℝ) (h : ℝ) : Measure ℝ :=
  (μ - (middle μ + middle μ)) + (shift (middle μ) h + shift (middle μ) (-h))

instance pulseFinite (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) : IsFiniteMeasure (pulse μ h) := by
  unfold pulse
  infer_instance

lemma hat_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    hat (μ + ν) t = hat μ t + hat ν t := by
  simp only [hat, charFun_eq_integral_innerProbChar]
  rw [integral_add_measure (BoundedContinuousFunction.integrable _ _)
    (BoundedContinuousFunction.integrable _ _)]

lemma hat_pulse (μ : Measure ℝ) [IsFiniteMeasure μ] (h t : ℝ) :
    hat (pulse μ h) t = hat μ t - 2 * (1 - (cos (2 * π * h * t) : ℂ)) * hat (middle μ) t := by
  have hm := hat_add (μ - (middle μ + middle μ)) (middle μ + middle μ) t
  rw [Measure.sub_add_cancel_of_le (twice_le μ), hat_add] at hm
  rw [pulse, hat_add, hat_add, hm]
  simp only [shift, hat, charFun_map_add_const, RCLike.inner_apply, conj_trivial,
    Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf

open Real BoundedContinuousFunction

def wave (t : ℝ) := innerProbChar (-(2 * π) * t)

lemma wave_eq (t x : ℝ) :
    (taper x : ℂ) * wave t x =
    (2 * wave t x + wave (t + 1) x + wave (t - 1) x) / 16 := by
  simp only [wave, innerProbChar_apply, RCLike.inner_apply, conj_trivial,
    taper, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_sub, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf
  simp only [sub_eq_add_neg, Complex.exp_add]
  ring

lemma hat_middle (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    hat (middle μ) t = (2 * hat μ t + hat μ (t + 1) + hat μ (t - 1)) / 16 := by
  have hh (u : ℝ) : hat μ u = ∫ x, wave u x ∂μ := charFun_eq_integral_innerProbChar
  have hi (u : ℝ) : Integrable (fun x => wave u x) μ := BoundedContinuousFunction.integrable _ _
  rw [hat, charFun_eq_integral_innerProbChar, middle, integral_withDensity_eq_integral_toReal_smul
    taper_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (taper_pos _), Complex.real_smul]
  change ∫ x, (taper x : ℂ) * wave t x ∂μ = _
  simp_rw [wave_eq, hh]
  rw [integral_div, integral_add (show Integrable (fun x => 2 * wave t x + wave (t+1) x) μ from
      ((hi t).const_mul (2:ℂ)).add (hi (t+1))) (hi (t - 1)),
    integral_add ((hi t).const_mul _) (hi (t + 1)), integral_const_mul]

lemma cos_cost (x : ℝ) : 1 - cos x ≤ x^2 / 2 := by
  have hs := sq_le_sq.mpr (abs_sin_le_abs (x := x/2))
  have hc := sin_sq_add_cos_sq (x/2)
  have he := cos_two_mul (x/2)
  rw [show 2 * (x/2) = x by ring] at he
  linarith

lemma edge_cost {x h : ℝ} (hx : x ∈ box) (ho : x + h ∉ box) :
    taper x ≤ π^2 * h^2 := by
  simp only [box, mem_Icc] at hx ho
  unfold taper
  by_cases hp : x + h < -1/2
  · have he := cos_cost (2 * π * x + π)
    rw [cos_add_pi] at he
    have hc : (x + 1/2)^2 ≤ h^2 := sq_le_sq.mpr (by rw [abs_le]; constructor <;> linarith [le_abs_self h, neg_le_abs h])
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg π), sq_nonneg (π*h)]
  · have he := cos_cost (2 * π * x - π)
    rw [cos_sub_pi] at he
    have hs : 1/2 < x+h := lt_of_not_ge (fun hu => ho ⟨le_of_not_gt hp,hu⟩)
    have hc : (x - 1/2)^2 ≤ h^2 := sq_le_sq.mpr (by rw [abs_le]; constructor <;> linarith [le_abs_self h, neg_le_abs h])
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg π), sq_nonneg (π*h)]

open Real

lemma box_meas : MeasurableSet box := measurableSet_Icc

lemma shift_loss {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ boxᶜ = 0) (h : ℝ) :
    shift (middle μ) h boxᶜ ≤ ENNReal.ofReal (π ^ 2 * h ^ 2) := by
  let S := (fun x => x+h) ⁻¹' boxᶜ
  have ms : MeasurableSet S := box_meas.compl.preimage (measurable_id'.add_const h)
  rw [shift, Measure.map_apply (measurable_id'.add_const h) box_meas.compl,
    middle, withDensity_apply _ ms]
  calc
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal (π^2 * h^2) ∂μ := by
      have hb : ∀ᵐ x ∂μ, x ∈ box := hs
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem ms] with x hx hx'
      exact ENNReal.ofReal_le_ofReal (edge_cost hx (h := h) hx')
    _ ≤ _ := by
      rw [setLIntegral_const]
      exact mul_le_of_le_one_right' prob_le_one

lemma pulse_mass {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : ℝ) : (pulse μ h).real univ = 1 := by
  have he := hat_pulse μ h 0
  simp [hat, charFun_zero] at he
  exact he

lemma mass_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ boxᶜ = 0) (h : ℝ) :
    1 - 8 * π^2 * h^2 ≤ ((pulse μ h).restrict box).real univ ^ 4 := by
  have hl : pulse μ h boxᶜ ≤ ENNReal.ofReal (π^2*h^2) + ENNReal.ofReal (π^2*h^2) := by
    have hz : (μ - (middle μ + middle μ)) boxᶜ = 0 :=
      le_antisymm ((Measure.sub_le (μ := μ) (ν := middle μ + middle μ) boxᶜ).trans hs.le) bot_le
    rw [pulse, Measure.add_apply, hz, zero_add, Measure.add_apply]
    apply add_le_add (shift_loss hs _)
    simpa using shift_loss hs (-h)
  have he := ENNReal.toReal_mono (by finiteness) hl
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity)] at he
  change (pulse μ h).real boxᶜ ≤ _ at he
  rw [measureReal_compl box_meas, pulse_mass] at he
  rw [measureReal_restrict_apply_univ]
  generalize (pulse μ h).real box = m at *
  nlinarith [sq_nonneg (m^2 - 1), sq_nonneg (m - 1)]

open Real

lemma scale_energy (μ : Measure ℝ) (a : ℝ≥0∞) (ha : a ≠ ∞) :
    energy (a • μ) = a ^ 4 * energy μ := by
  rw [energy, energy, ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro t
  simp only [hat, charFun_apply_real, integral_smul_measure, enorm_smul, Real.enorm_eq_ofReal
    ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha, mul_pow]

lemma scaled_best {μ : Measure ℝ} (hb : Best μ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hs : ν boxᶜ = 0) :
    (ν univ)^4 * energy μ ≤ energy ν := by
  by_cases h : ν univ = 0
  · simp [h]
  let ρ := (ν univ)⁻¹ • ν
  have hp : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (by finiteness)⟩
  have he : ν univ • ρ = ν := by
    unfold ρ
    rw [smul_smul, ENNReal.mul_inv_cancel h (by finiteness), one_smul]
  have hm := hb.2 ρ hp (by simp [ρ, Measure.smul_apply, hs])
  refine le_trans (mul_le_mul_right hm _) ?_
  rw [← scale_energy _ _ (by finiteness), he]

lemma pulse_lower {μ : Measure ℝ} [IsProbabilityMeasure μ] (hb : Best μ)
    {h : ℝ} (hp : energy (pulse μ h) < ∞) :
    (1 - 8 * π^2 * h^2) * (energy μ).toReal ≤ (energy (pulse μ h)).toReal := by
  have hs : (pulse μ h).restrict box boxᶜ = 0 := by
    rw [Measure.restrict_apply box_meas.compl, compl_inter_self, measure_empty]
  have he := (scaled_best hb _ hs).trans (energy_mono Measure.restrict_le_self)
  have he' := ENNReal.toReal_mono hp.ne he
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at he'
  exact (mul_le_mul_of_nonneg_right (mass_bound hb.1 h) ENNReal.toReal_nonneg).trans he'

open Real

lemma mid_four (x y : ℂ) :
    ‖(x+y)/2‖^4 + ‖(x-y)/2‖^4 ≤ (‖x‖^4 + ‖y‖^4)/2 := by
  have he : ‖x+y‖^2 + ‖x-y‖^2 = 2 * (‖x‖^2 + ‖y‖^2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have he' := congrArg (fun z : ℝ => z^2) he
  rw [norm_div, norm_div]
  norm_num
  nlinarith only [he', sq_nonneg (‖x‖^2 - ‖y‖^2), mul_nonneg (sq_nonneg ‖x+y‖) (sq_nonneg ‖x-y‖)]

lemma mix (x y : ℂ) (w : ℝ) (hw : 0 ≤ w) (hw' : 4*w ≤ 1) :
    ‖x - 4 * (w : ℂ) * (x-y)‖^4 ≤ (1-4*w)*‖x‖^4+4*w*‖y‖^4 := by
  have hc : ConvexOn ℝ (univ : Set ℂ) (fun z => ‖z‖^4) :=
    (convexOn_norm (convex_univ)).pow (fun _ _ => norm_nonneg _) 4
  have h := hc.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr hw') (by positivity : 0 ≤ 4*w)
    (by ring)
  rw [Complex.real_smul, Complex.real_smul, smul_eq_mul, smul_eq_mul] at h
  push_cast at h
  rw [show (1 - 4 * (w:ℂ)) * x + 4 * (w:ℂ) * y = x - 4*(w:ℂ)*(x-y) by ring] at h
  exact h

lemma four_gap (x a b : ℂ) (w : ℝ) (hw : 0 ≤ w) (hw' : 4*w ≤ 1) :
    let m := (2*x+a+b)/16
    ‖x - 16 * (w : ℂ) * m‖^4 + w*‖m‖^4 ≤
      (1-2*w)*‖x‖^4 + w*‖a‖^4 + w*‖b‖^4 := by
  let y := -((a+b)/2)
  have hy : ‖y‖^4 ≤ (‖a‖^4+‖b‖^4)/2 := by
    unfold y
    rw [norm_neg]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (mid_four a b)
  have hm := mix x ((x+y)/2) w hw hw'
  have he : x - 4*(w:ℂ)*(x-(x+y)/2) = x - 16*(w:ℂ)*((2*x+a+b)/16) := by
    unfold y
    ring
  rw [he] at hm
  have hf : (2*x+a+b)/16 = (x-y)/2 / 4 := by unfold y; ring
  dsimp only
  have hsmall : ‖(2*x+a+b)/16‖^4 ≤ ‖(x-y)/2‖^4 := by
    rw [hf, norm_div]
    norm_num
    gcongr
    all_goals nlinarith [norm_nonneg (x-y)]
  nlinarith only [hm, mul_le_mul_of_nonneg_left (mid_four x y) hw,
    mul_le_mul_of_nonneg_left hy hw, mul_le_mul_of_nonneg_left hsmall hw,
    mul_nonneg hw (show 0 ≤ ‖(x-y)/2‖^4 by positivity)]

def wgt (h t : ℝ) : ℝ := (1 - cos (2 * π * h * t))/8

lemma wgt_rng (h t : ℝ) : 0 ≤ wgt h t ∧ 4*wgt h t ≤ 1 := by
  unfold wgt
  constructor <;> linarith [cos_le_one (2*π*h*t), neg_one_le_cos (2*π*h*t)]

lemma gap (μ : Measure ℝ) [IsFiniteMeasure μ] (h t : ℝ) :
    ‖hat (pulse μ h) t‖^4 + wgt h t * ‖hat (middle μ) t‖^4 ≤
      (1-2*wgt h t)*‖hat μ t‖^4 + wgt h t*‖hat μ (t+1)‖^4 + wgt h t*‖hat μ (t-1)‖^4 := by
  have e : 2 * (1 - (cos (2 * π * h * t) : ℂ)) = 16 * (wgt h t : ℂ) := by
    unfold wgt
    push_cast
    ring
  rw [hat_pulse, e, hat_middle]
  exact four_gap _ _ _ _ (wgt_rng h t).1 (wgt_rng h t).2

open Real

def Y (μ : Measure ℝ) (t : ℝ) : ℝ := ‖hat μ t‖^4

lemma yc (μ : Measure ℝ) [IsFiniteMeasure μ] : Continuous (Y μ) := (hat_cont μ).norm.pow 4

lemma yn (μ : Measure ℝ) (t : ℝ) : 0 ≤ Y μ t := by unfold Y; positivity

lemma yi {μ : Measure ℝ} [IsFiniteMeasure μ] : Integrable (Y μ) ↔ energy μ < ∞ := by
  rw [Integrable, and_iff_right (yc μ).aestronglyMeasurable, HasFiniteIntegral, energy]
  simp only [Y, enorm_pow, enorm_norm]

lemma yint (μ : Measure ℝ) [IsFiniteMeasure μ] : ∫ t, Y μ t = (energy μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (yn μ)) (yc μ).aestronglyMeasurable]
  simp only [Y, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, energy]

lemma wc (h : ℝ) : Continuous (wgt h) := by unfold wgt; fun_prop

lemma delta (h t : ℝ) :
    1-2*wgt h t+wgt h (t-1)+wgt h (t+1) ≤ 1 + π^2*h^2 := by
  unfold wgt
  rw [mul_sub, mul_add, mul_one, cos_sub, cos_add]
  have e : 0 ≤ 1 - cos (2 * π * h) := sub_nonneg.mpr (cos_le_one _)
  linarith [cos_cost (2 * π * h), mul_nonneg (sub_nonneg.mpr (cos_le_one (2*π*h*t))) e,
    sq_nonneg (π*h)]

lemma rhs_bound {f : ℝ → ℝ} (hi : Integrable f) (hn : ∀ t, 0 ≤ f t) (h : ℝ) :
    let r := fun t => (1-2*wgt h t)*f t + wgt h t*f (t+1) + wgt h t*f (t-1)
    Integrable r ∧ ∫ t, r t ≤ (1+π^2*h^2) * ∫ t, f t := by
  have bi {g : ℝ → ℝ} (hg : Integrable g) (k : ℝ → ℝ) (hk : Continuous k) :
      Integrable (fun t => wgt h (k t) * g t) := by
    refine hg.bdd_mul (c := 1) ((wc h).comp hk).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (wgt_rng _ _).1]
    linarith [(wgt_rng h (k x)).2]
  have i0 : Integrable (fun t => (1-2*wgt h t)*f t) := by
    refine hi.bdd_mul (c := 1) (continuous_const.sub (continuous_const.mul (wc h))).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(wgt_rng h x).1,(wgt_rng h x).2]
  have i1 := bi (hi.comp_add_right 1) id continuous_id
  have i2 := bi (hi.comp_sub_right 1) id continuous_id
  have i3 := bi hi (fun t => t-1) (by fun_prop)
  have i4 := bi hi (fun t => t+1) (by fun_prop)
  dsimp only
  refine ⟨(i0.add i1).add i2, ?_⟩
  have e1 := integral_sub_right_eq_self (μ := volume) (fun t => wgt h t*f (t+1)) 1
  have e2 := integral_add_right_eq_self (μ := volume) (fun t => wgt h t*f (t-1)) 1
  simp only [sub_add_cancel, add_sub_cancel_right] at e1 e2
  have cmp := integral_mono ((i0.add i3).add i4) (hi.const_mul (1+π^2*h^2)) (fun t => by
    simp only [Pi.add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (delta h t) (hn t))
  simp only [integral_const_mul, Pi.add_apply] at cmp
  rw [integral_add, integral_add] at cmp
  · rw [integral_add, integral_add, ← e1, ← e2]
    · exact cmp
    all_goals first | exact i0.add i1 | exact i0 | exact i1 | exact i2
  all_goals first | exact i0.add i3 | exact i0 | exact i3 | exact i4

open Real

lemma saving {μ : Measure ℝ} [IsProbabilityMeasure μ] (hb : Best μ)
    (hf : energy μ < ∞) (h : ℝ) :
    Integrable (fun t => wgt h t * Y (middle μ) t) ∧
    ∫ t, wgt h t * Y (middle μ) t ≤ 9 * π^2 * (energy μ).toReal * h^2 := by
  have hc : energy (middle μ) < ∞ := lt_of_le_of_lt (energy_mono
    ((le_add_of_nonneg_right (show 0 ≤ middle μ from bot_le)).trans (twice_le μ))) hf
  have ig : Integrable (fun t => wgt h t * Y (middle μ) t) := by
    refine (yi.mpr hc).bdd_mul (c := 1) (wc h).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (wgt_rng h x).1]
    linarith [(wgt_rng h x).2]
  obtain ⟨ir, br⟩ := rhs_bound (yi.mpr hf) (yn μ) h
  have ip : Integrable (Y (pulse μ h)) := by
    refine ir.mono' (yc _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (yn _ _)]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (wgt_rng h x).1 (yn (middle μ) x))) (gap μ h x)
  have bound : ∫ t, Y (pulse μ h) t + wgt h t * Y (middle μ) t ≤
      (1+π^2*h^2) * ∫ t, Y μ t := by
    exact (integral_mono (ip.add ig) ir (fun t => gap μ h t)).trans br
  rw [integral_add ip ig, yint, yint] at bound
  exact ⟨ig, by linarith only [bound, pulse_lower hb (yi.mp ip)]⟩

open Real
open scoped Topology

lemma wgt_eq (h t : ℝ) :
    wgt h t = h^2 * (π^2 / 4 * (sinc (π*h*t))^2 * t^2) := by
  have he (x : ℝ) : sinc x * x = sin x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
  have hc := sin_sq_add_cos_sq (π*h*t)
  rw [← he] at hc
  rw [wgt, show 2*π*h*t = 2*(π*h*t) by ring, cos_two_mul]
  linarith only [hc]

lemma second {μ : Measure ℝ} [IsProbabilityMeasure μ] (hb : Best μ)
    (hf : energy μ < ∞) : Integrable fun t => t^2 * Y (middle μ) t := by
  let f (h t : ℝ) := π^2/4 * (sinc (π*h*t))^2 * t^2 * Y (middle μ) t
  have fc (h : ℝ) : Continuous (f h) := by
    unfold f
    have := yc (middle μ)
    fun_prop
  have hn (h t : ℝ) : 0 ≤ f h t := mul_nonneg (by positivity) (yn _ _)
  have he (h : ℝ) (hh : h ≠ 0) : ∀ t, f h t = (wgt h t * Y (middle μ) t) / h^2 := by
    intro t
    rw [wgt_eq, eq_div_iff (by positivity)]
    unfold f
    ring
  let C := 9 * π^2 * (energy μ).toReal
  have hlim : (∫⁻ t, ENNReal.ofReal (f 0 t)) ≤ ENNReal.ofReal C := by
    have hm (h : ℝ) : Measurable (fun t => ENNReal.ofReal (f h t)) :=
      (fc h).measurable.ennreal_ofReal
    refine le_trans ?_ ((lintegral_liminf_le (μ := volume) (u := 𝓝[>] (0:ℝ)) hm).trans ?_)
    · apply lintegral_mono
      intro t
      have hh : Continuous (fun h => f h t) := by unfold f; fun_prop
      exact ((ENNReal.continuous_ofReal.comp hh).continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto.liminf_eq.ge
    · apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      obtain ⟨hi, hbound⟩ := saving hb hf h
      have hfi : Integrable (f h) := by
        rw [funext (he h hh.ne')]
        exact hi.div_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall (hn h)),
        funext (he h hh.ne'), integral_div]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr hbound)
  have hz : Integrable (f 0) := by
    refine ⟨(fc 0).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp only [Real.enorm_eq_ofReal (hn 0 _)]
    exact lt_of_le_of_lt hlim ENNReal.ofReal_lt_top
  have heq : (fun t => t^2 * Y (middle μ) t) = fun t => (π^2/4)⁻¹ * f 0 t := by
    ext1 t
    simp only [f, mul_zero, zero_mul, sinc_zero, one_pow, mul_one]
    field_simp
  rw [heq]
  exact hz.const_mul _

open Real

lemma local_ac {μ : Measure ℝ} [IsProbabilityMeasure μ] (hb : Best μ)
    (hf : energy μ < ∞) : middle μ ≪ volume := by
  have hc : energy (middle μ) < ∞ := lt_of_le_of_lt (energy_mono
    ((le_add_of_nonneg_right (show 0 ≤ middle μ from bot_le)).trans (twice_le μ))) hf
  suffices hi : Integrable fun t => ‖hat (middle μ) t‖^2 by
    exact ac_of_hat ((memLp_two_iff_integrable_sq_norm
      (hat_cont (middle μ)).aestronglyMeasurable).mpr hi).2
  have hy := ((yi.mpr hc).add (second hb hf)).add integrable_inv_one_add_sq
  refine hy.mono' ((hat_cont _).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply, Y]
  have ht : 0 < 1 + t^2 := by positivity
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, mul_inv_cancel₀ ht.ne']
  nlinarith only [sq_nonneg ((1+t^2)*‖hat (middle μ) t‖^2 - 1),
    mul_nonneg ht.le (sq_nonneg ‖hat (middle μ) t‖)]

lemma atomless {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : energy μ < ∞) (x : ℝ) :
    μ {x} = 0 := by
  have hz : (μ ∗ μ) {x+x} = 0 := energy_ac hf (measure_singleton (x+x))
  rw [Measure.conv, Measure.map_apply (f := fun x : ℝ × ℝ => x.1 + x.2) (measurable_fst.add measurable_snd)
    (measurableSet_singleton _)] at hz
  have he : μ {x} * μ {x} = 0 := by
    rw [← Measure.prod_prod]
    refine measure_mono_null ?_ hz
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a = x at ha
    change b = x at hb
    exact congrArg₂ (· + ·) ha hb
  exact or_self_iff.mp (mul_eq_zero.mp he)

def inside := Ioo (-1/2 : ℝ) (1/2)

lemma full_inside {μ : Measure ℝ} [IsFiniteMeasure μ] (hb : Best μ)
    (hf : energy μ < ∞) : ∀ᵐ x ∂μ, x ∈ inside := by
  have h (x : ℝ) : ∀ᵐ t ∂μ, t ≠ x := by
    rw [ae_iff]
    simpa using atomless hf x
  have hi : ∀ᵐ x ∂μ, x ∈ box := hb.1
  filter_upwards [hi, h (-1/2), h (1/2)] with t ht hl hr
  exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hl),lt_of_le_of_ne ht.2 hr⟩

lemma regular {μ : Measure ℝ} [IsProbabilityMeasure μ] (hb : Best μ)
    (hf : energy μ < ∞) : μ ≪ volume := by
  have hl := local_ac hb hf
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  have h : ∀ᵐ x ∂middle μ, x ∉ s := by simpa [ae_iff] using hl hs
  rw [middle, ae_withDensity_iff taper_cont.measurable.ennreal_ofReal] at h
  have e : ∀ᵐ x ∂μ, x ∉ s := by
    filter_upwards [h, full_inside hb hf] with x hx xi
    have hc : 0 < cos (π*x) := by
      apply cos_pos_of_mem_Ioo
      constructor <;> nlinarith [mul_lt_mul_of_pos_left xi.1 pi_pos, mul_lt_mul_of_pos_left xi.2 pi_pos]
    apply hx
    apply (ENNReal.ofReal_pos.mpr _).ne'
    rw [taper, mul_assoc, cos_two_mul]
    nlinarith
  simpa [ae_iff] using e

end
end White
end

open MeasureTheory Filter Set OMA.S_mo_509688
open scoped ENNReal Convolution
namespace White
noncomputable section

lemma compare {μ : Measure ℝ} (hb : Best μ)
    (g : ℝ → ℝ) (hg : g ∈ 𝓕) : energy μ ≤ eLpNorm (autoconv g) 2 ^ 2 := by
  obtain ⟨hn,hz,hi,hu⟩ := hg
  let ν := (volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (g t)
  have hp : IsProbabilityMeasure ν := by
    constructor
    rw [show ν univ = _ from withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn), hu, ENNReal.ofReal_one]
  have hs : ν boxᶜ = 0 := by
    rw [show ν boxᶜ = _ from withDensity_apply _ box_meas.compl]
    apply setLIntegral_eq_zero box_meas.compl
    intro x hx
    change ENNReal.ofReal (g x) = 0
    rw [hz x (fun h => hx (Ioo_subset_Icc_self h)), ENNReal.ofReal_zero]
  have he : g =ᵐ[volume] dens ν := by
    filter_upwards [Measure.rnDeriv_withDensity₀ volume hi.aemeasurable.ennreal_ofReal] with t ht
    rw [dens]
    exact ((congrArg ENNReal.toReal ht).trans (ENNReal.toReal_ofReal (hn t))).symm
  exact (hb.2 ν hp hs).trans_eq (energy_density ν (withDensity_absolutelyContinuous _ _) he)

lemma valid {μ : Measure ℝ} [IsProbabilityMeasure μ] (hb : Best μ) (hf : energy μ < ∞) :
    ∃ f ∈ 𝓕, f =ᵐ[volume] dens μ := by
  have ac := regular hb hf
  let f := inside.indicator (dens μ)
  have ms : MeasurableSet inside := measurableSet_Ioo
  have he : f =ᵐ[volume] dens μ := by
    have hr : (volume : Measure ℝ).withDensity (inside.indicator (μ.rnDeriv volume)) = μ := by
      rw [withDensity_indicator ms, ← restrict_withDensity ms, Measure.withDensity_rnDeriv_eq _ _ ac,
        Measure.restrict_eq_self_of_ae_mem (full_inside hb hf)]
    have hh := Measure.rnDeriv_withDensity volume
      ((Measure.measurable_rnDeriv μ volume).indicator ms)
    rw [hr] at hh
    filter_upwards [hh] with t ht
    by_cases h : t ∈ inside
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h] at ht
      rw [show f t = 0 from indicator_of_notMem h _, dens, ht, ENNReal.toReal_zero]
  refine ⟨f, ⟨fun t => ?_, fun t ht => indicator_of_notMem ht _,
    Measure.integrable_toReal_rnDeriv.congr he.symm, ?_⟩, he⟩
  · exact indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) t
  · rw [integral_congr_ae he]
    simpa [dens] using Measure.integral_toReal_rnDeriv ac

lemma nonempty : 𝓕.Nonempty := by
  refine ⟨inside.indicator (fun _ => 1), fun t => indicator_nonneg (fun _ _ => zero_le_one) t,
    fun t ht => indicator_of_notMem ht _, ?_, ?_⟩
  · rw [inside, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  · rw [inside, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo]
    norm_num

lemma solve : ∃ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (autoconv f) 2 volume ≤ eLpNorm (autoconv g) 2 volume := by
  obtain ⟨μ,hp,hb⟩ := minimum
  suffices hh : ∃ f ∈ 𝓕, eLpNorm (autoconv f) 2 ^ 2 ≤ energy μ by
    obtain ⟨f,hf,hle⟩ := hh
    refine ⟨f,hf,fun g hg => le_of_not_gt fun h => ?_⟩
    exact (hle.trans (compare hb g hg)).not_gt ((ENNReal.pow_lt_pow_left_iff (by decide : 2 ≠ 0)).mpr h)
  by_cases hfin : energy μ < ∞
  · obtain ⟨f,hf,he⟩ := valid hb hfin
    exact ⟨f,hf,(energy_density μ (regular hb hfin) he).ge⟩
  obtain ⟨f,hf⟩ := nonempty
  exact ⟨f,hf,le_top.trans (not_lt.mp hfin)⟩

end
end White

theorem OMA.solution : type_of% @OMA.S_mo_509688.main := by
  exact White.solve
