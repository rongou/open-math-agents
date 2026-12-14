import OMAStatements.S_mo_312724

open OMA.S_mo_312724
open MeasureTheory FourierTransform
open scoped ENNReal NNReal Topology
open Filter
open scoped FourierTransform RealInnerProductSpace

namespace Mo312724

noncomputable def complexCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap))

lemma complexCLM_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    complexCLM d x = toComplex x := rfl

lemma norm_complexCLM {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖complexCLM d x‖ = ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun y : ℝ => y ^ 2) (Complex.norm_real (x i))

noncomputable def bump : ContDiffBump (0 : R2) :=
  ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def cutoff (x : R2) : ℂ := (bump x : ℂ)

lemma cutoff_one {x : R2} (hx : ‖x‖ ≤ 1) : cutoff x = 1 := by
  unfold cutoff
  rw [bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, bump] using hx)]
  simp

lemma cutoff_norm (x : R2) : ‖cutoff x‖ ≤ 1 := by
  simpa [cutoff, abs_of_nonneg bump.nonneg] using (bump.le_one (x := x))

lemma cutoff_compact : HasCompactSupport cutoff :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

lemma cutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) cutoff :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

noncomputable def lowSymbol : SchwartzMap R2 ℂ :=
  cutoff_compact.toSchwartzMap cutoff_smooth

noncomputable def annulus (x : R2) : ℂ := cutoff ((2 : ℝ)⁻¹ • x) - cutoff x

lemma annulus_eq_zero {x : R2} (hx : ‖x‖ ≤ 1) : annulus x = 0 := by
  rw [annulus, cutoff_one hx, cutoff_one]
  · exact sub_self _
  · rw [norm_smul]
    norm_num
    linarith

lemma annulus_smooth : ContDiff ℝ (⊤ : ℕ∞) annulus :=
  (cutoff_smooth.comp (contDiff_const_smul _)).sub cutoff_smooth

noncomputable def weight (β : ℝ) (x : R2) : ℝ := (2 * Real.pi * ‖x‖) ^ β

lemma weight_smooth_at (β : ℝ) {x : R2} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (weight β) x := by
  apply (contDiffAt_const.mul (contDiffAt_id.norm ℝ hx)).rpow contDiffAt_const
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (norm_ne_zero_iff.mpr hx)

noncomputable def derivSymbol (m x : R2) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x m : ℂ)

lemma derivSymbol_smooth (m : R2) : ContDiff ℝ (⊤ : ℕ∞) (derivSymbol m) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((innerSL ℝ).flip m).contDiff)

noncomputable def high (β : ℝ) (m x : R2) : ℂ :=
  annulus x * ((weight (-β) x : ℝ) : ℂ) * derivSymbol m x

lemma high_smooth (β : ℝ) (m : R2) : ContDiff ℝ (⊤ : ℕ∞) (high β m) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : R2) zero_lt_one] with y hy
    have h : ‖y‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball] using hy)
    simp [high, annulus_eq_zero h]
  · exact ((annulus_smooth.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (weight_smooth_at (-β) hx))).mul (derivSymbol_smooth m).contDiffAt)

noncomputable def highSymbol (β : ℝ) (m : R2) : SchwartzMap R2 ℂ :=
  (show HasCompactSupport (high β m) from
    ((cutoff_compact.comp_smul (inv_ne_zero (by norm_num : (2 : ℝ) ≠ 0))).sub
      cutoff_compact).mul_right.mul_right).toSchwartzMap (high_smooth β m)

lemma high_identity (β : ℝ) (m ξ : R2) {s : ℝ} (hs : 0 < s) :
    ((s ^ (1 - β) : ℝ) : ℂ) * highSymbol β m (s⁻¹ • ξ) * (weight β ξ : ℂ) =
      annulus (s⁻¹ • ξ) * derivSymbol m ξ := by
  by_cases hξ : ξ = 0
  · subst ξ
    simp [derivSymbol, highSymbol, high]
  change ((s ^ (1 - β) : ℝ) : ℂ) *
    (annulus (s⁻¹ • ξ) * (weight (-β) (s⁻¹ • ξ) : ℂ) * derivSymbol m (s⁻¹ • ξ)) *
      (weight β ξ : ℂ) = _
  have hn : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
  have hw : weight (-β) (s⁻¹ • ξ) = s ^ β * (2 * Real.pi * ‖ξ‖) ^ (-β) := by
    unfold weight
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      show 2 * Real.pi * (s⁻¹ * ‖ξ‖) = s⁻¹ * (2 * Real.pi * ‖ξ‖) by ring,
      Real.mul_rpow (inv_nonneg.mpr hs.le) hn.le, Real.inv_rpow hs.le, Real.rpow_neg hs.le,
      inv_inv]
  have hw' : s ^ (1 - β) * weight (-β) (s⁻¹ • ξ) * weight β ξ * s⁻¹ = 1 := by
    rw [hw, weight]
    calc
      _ = (s ^ (1 - β) * s ^ β) * ((2 * Real.pi * ‖ξ‖) ^ (-β) *
          (2 * Real.pi * ‖ξ‖) ^ β) * s⁻¹ := by ring
      _ = 1 := by
        rw [← Real.rpow_add hs, ← Real.rpow_add hn]
        simp [hs.ne']
  have hd : derivSymbol m (s⁻¹ • ξ) = (↑s⁻¹ : ℂ) * derivSymbol m ξ := by
    simp only [derivSymbol, real_inner_smul_left, Complex.ofReal_mul]
    ring
  rw [hd]
  calc
    _ = (↑(s ^ (1 - β) * weight (-β) (s⁻¹ • ξ) * weight β ξ * s⁻¹) : ℂ) *
        (annulus (s⁻¹ • ξ) * derivSymbol m ξ) := by push_cast; ring
    _ = _ := by rw [hw']; simp

lemma weight_integrable {d : ℕ} (U : SchwartzMap R2 (EuclideanSpace ℂ (Fin d)))
    {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun ξ => (weight β ξ : ℂ) • U ξ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge β
  have hc : Continuous (fun ξ : R2 => weight β ξ) :=
    (Real.continuous_rpow_const hβ).comp (continuous_const.mul continuous_norm)
  refine ((U.integrable.norm.add (U.integrable_pow_mul volume n)).const_mul
      ((2 * Real.pi) ^ β)).mono' (Complex.continuous_ofReal.comp hc |>.smul U.continuous
        |>.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ weight β ξ from Real.rpow_nonneg (by positivity) _)]
  change weight β ξ * ‖U ξ‖ ≤ (2 * Real.pi) ^ β * (‖U ξ‖ + ‖ξ‖ ^ n * ‖U ξ‖)
  rw [weight, Real.mul_rpow (by positivity) (norm_nonneg _)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ‖ξ‖ ^ β ≤ 1 + ‖ξ‖ ^ n := by
    by_cases h : ‖ξ‖ ≤ 1
    · have := Real.rpow_le_one (norm_nonneg ξ) h hβ
      linarith [pow_nonneg (norm_nonneg ξ) n]
    · have := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hn
      rw [Real.rpow_natCast] at this
      linarith
  calc
    _ ≤ (1 + ‖ξ‖ ^ n) * ‖U ξ‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ = _ := by ring

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma inv_cont {F : R2 → E} (hF : Integrable F) : Continuous (𝓕⁻ F) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner (hF.comp_neg (μ := volume))

lemma phase_sub (ξ x y : R2) :
    (𝐞 (inner ℝ ξ (x - y)) : ℂ) =
      (𝐞 (-inner ℝ y ξ) : ℂ) * (𝐞 (inner ℝ ξ x) : ℂ) := by
  rw [inner_sub_right, sub_eq_neg_add, real_inner_comm ξ y, AddChar.map_add_eq_mul, Circle.coe_mul]

lemma inv_mul (S : SchwartzMap R2 ℂ) {F : R2 → E} (hF : Integrable F)
    (hFc : Continuous F) (r : ℝ) (x : R2) :
    𝓕⁻ (fun ξ => S (r • ξ) • F ξ) x =
      ∫ z : R2, ((𝓕⁻ S : SchwartzMap R2 ℂ) : R2 → ℂ) z • (𝓕⁻ F) (x - r • z) := by
  let K : SchwartzMap R2 ℂ := 𝓕⁻ S
  have hK : 𝓕 (⇑K : R2 → ℂ) = S := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg (fun S : SchwartzMap R2 ℂ => (S : R2 → ℂ))
      (FourierInvPair.fourier_fourierInv_eq S)
  have he (ξ z : R2) :
      𝐞 (inner ℝ ξ (x - r • z)) • F ξ =
        (𝐞 (-inner ℝ z (r • ξ)) : ℂ) • (𝐞 (inner ℝ ξ x) • F ξ) := by
    have h : inner ℝ (r • z) ξ = inner ℝ z (r • ξ) := by
      rw [real_inner_smul_left, real_inner_smul_right]
    change (𝐞 (inner ℝ ξ (x - r • z)) : ℂ) • F ξ =
      (𝐞 (-inner ℝ z (r • ξ)) : ℂ) • ((𝐞 (inner ℝ ξ x) : ℂ) • F ξ)
    rw [phase_sub, h, smul_smul]
  have hi : Integrable (Function.uncurry fun z ξ : R2 =>
      K z • (𝐞 (inner ℝ ξ (x - r • z)) • F ξ)) (volume.prod volume) := by
    have hc : Continuous (fun z : R2 × R2 => 𝐞 (inner ℝ z.2 (x - r • z.1))) :=
      Real.continuous_fourierChar.comp
        (show Continuous (fun z : R2 × R2 => inner ℝ z.2 (x - r • z.1)) by fun_prop)
    have hm : AEStronglyMeasurable (fun z : R2 × R2 => F z.2) (volume.prod volume) :=
      (hFc.comp continuous_snd).aestronglyMeasurable
    refine (K.integrable.norm.mul_prod hF.norm).mono'
      ((K.continuous.comp continuous_fst).aestronglyMeasurable.smul
        (hc.aestronglyMeasurable.smul hm)) (ae_of_all _ fun z => ?_)
    simp [Function.uncurry, norm_smul, Circle.norm_smul]
  rw [Real.fourierInv_eq]
  simp_rw [Real.fourierInv_eq (f := F)]
  change (∫ ξ, 𝐞 (inner ℝ ξ x) • (S (r • ξ) • F ξ)) =
    ∫ z, K z • ∫ ξ, 𝐞 (inner ℝ ξ (x - r • z)) • F ξ
  simp_rw [← integral_smul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [← congrFun hK (r • ξ), Real.fourier_eq]
  let L : ℂ →L[ℂ] E :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight ((𝐞 (inner ℝ ξ x) : ℂ) • F ξ)
  have hin : Integrable (fun z : R2 => 𝐞 (-inner ℝ z (r • ξ)) • K z) :=
    (Real.fourierIntegral_convergent_iff _).mpr K.integrable
  have hh := L.integral_comp_comm hin
  change (∫ z, (𝐞 (-inner ℝ z (r • ξ)) • K z) •
    ((𝐞 (inner ℝ ξ x) : ℂ) • F ξ)) =
      (∫ z, 𝐞 (-inner ℝ z (r • ξ)) • K z) • ((𝐞 (inner ℝ ξ x) : ℂ) • F ξ) at hh
  change (𝐞 (inner ℝ ξ x) : ℂ) • (∫ z, 𝐞 (-inner ℝ z (r • ξ)) • K z) • F ξ = _
  rw [smul_comm (𝐞 (inner ℝ ξ x) : ℂ), ← hh]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [he]
  change ((𝐞 (-inner ℝ z (r • ξ)) : ℂ) * K z) • _ = _
  rw [mul_comm, mul_smul]
  rfl

lemma finrank_r2 : Module.finrank ℝ R2 = 2 := by simp [R2]

lemma translated_eLpNorm {f : R2 → E} (hf : Continuous f) {s q : ℝ}
    (hs : 0 < s) (hq : 0 < q) (x : R2) :
    eLpNorm (fun z => f (x - s⁻¹ • z)) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (s ^ (2 / q)) * eLpNorm f (ENNReal.ofReal q) volume := by
  have hp : MeasurePreserving (fun y : R2 => x - y) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left (volume : Measure R2) x).comp
        (Measure.measurePreserving_neg (volume : Measure R2))
  have hmap := Measure.map_addHaar_smul (volume : Measure R2) (inv_ne_zero hs.ne')
  rw [finrank_r2, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg s)] at hmap
  have hm := eLpNorm_map_measure (p := ENNReal.ofReal q) (μ := volume)
      (g := fun y => f (x - y))
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      ((show Continuous (fun z : R2 => s⁻¹ • z) from
        by fun_prop).measurable.aemeasurable)
  refine hm.symm.trans ?_
  rw [hmap, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hs))]
  rw [show (fun y : R2 => f (x - y)) = f ∘ (fun y => x - y) by rfl,
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hp]
  rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le]
  change ENNReal.ofReal (s ^ (2 : ℕ)) ^ q⁻¹ * _ = _
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg s) (inv_nonneg.mpr hq.le),
    ← Real.rpow_natCast_mul hs.le]
  congr 2

lemma integral_smul_enorm_le (K : R2 → ℂ) (f : R2 → E)
    (hK : Continuous K) (hf : Continuous f) {q p : ℝ} (hqp : q.HolderConjugate p) :
    ‖∫ z, K z • f z‖ₑ ≤
      eLpNorm K (ENNReal.ofReal p) volume * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq : 0 < q := hqp.pos
  have hp : 0 < p := hqp.symm.pos
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le]
  apply (enorm_integral_le_lintegral_enorm _).trans
  simp only [enorm_smul]
  have hh := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr (p := 1) (q := p) (r := q)
    zero_lt_one hqp.symm.lt (by simpa [one_div] using hqp.symm.inv_add_inv_eq_one.symm)
    (volume : Measure R2) hK.enorm.measurable.aemeasurable hf.enorm.measurable.aemeasurable
  simpa only [Pi.mul_apply, one_div_one, ENNReal.rpow_one] using hh

noncomputable def kernelConstant (S : SchwartzMap R2 ℂ) (p : ℝ) : ℝ :=
  (eLpNorm (⇑(𝓕⁻ S : SchwartzMap R2 ℂ)) (ENNReal.ofReal p) volume).toReal

lemma kernelConstant_nonneg (S : SchwartzMap R2 ℂ) (p : ℝ) : 0 ≤ kernelConstant S p :=
  ENNReal.toReal_nonneg

lemma multiplier_bound (S : SchwartzMap R2 ℂ) {F : R2 → E} (hF : Integrable F) (hFc : Continuous F)
    {q p : ℝ} (hqp : q.HolderConjugate p) {s A : ℝ} (hs : 0 < s) (hA : 0 ≤ A)
    (hLp : eLpNorm (𝓕⁻ F) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal A) (x : R2) :
    ‖𝓕⁻ (fun ξ => S (s⁻¹ • ξ) • F ξ) x‖ ≤ kernelConstant S p * (s ^ (2 / q) * A) := by
  rw [inv_mul S hF hFc]
  let K : SchwartzMap R2 ℂ := 𝓕⁻ S
  have hcont := inv_cont hF
  have hc : Continuous (fun z => (𝓕⁻ F) (x - s⁻¹ • z)) :=
    hcont.comp (show Continuous (fun z : R2 => x - s⁻¹ • z) by fun_prop)
  have h : ‖∫ z, K z • (𝓕⁻ F) (x - s⁻¹ • z)‖ₑ ≤
      eLpNorm (⇑K) (ENNReal.ofReal p) volume * (ENNReal.ofReal (s ^ (2 / q)) * ENNReal.ofReal A) := by
    refine (integral_smul_enorm_le K _ K.continuous hc hqp).trans ?_
    rw [translated_eLpNorm hcont hs hqp.pos x]
    gcongr
  have hfin := (K.memLp (ENNReal.ofReal p) volume).eLpNorm_ne_top
  unfold kernelConstant
  change _ ≤ (eLpNorm (⇑K) _ volume).toReal * _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ENNReal.ofReal_toReal hfin]
  simpa only [ofReal_norm] using h

end

noncomputable def complexSchwartz {d : ℕ}
    (u : SchwartzMap R2 (EuclideanSpace ℝ (Fin d))) :
    SchwartzMap R2 (EuclideanSpace ℂ (Fin d)) :=
  SchwartzMap.postcompCLM (complexCLM d) u

lemma complexSchwartz_apply {d : ℕ} (u : SchwartzMap R2 (EuclideanSpace ℝ (Fin d))) (x : R2) :
    complexSchwartz u x = toComplex (u x) := rfl

lemma norm_lineDeriv_complex {d : ℕ}
    (u : SchwartzMap R2 (EuclideanSpace ℝ (Fin d))) (m x : R2) :
    ‖(LineDeriv.lineDerivOp m (complexSchwartz u)) x‖ = ‖fderiv ℝ u x m‖ := by
  have hd := (complexCLM d).hasFDerivAt.comp x (u.differentiable x).hasFDerivAt
  have he := (hd.hasLineDerivAt m).lineDeriv
  rw [SchwartzMap.lineDerivOp_apply]
  change ‖lineDeriv ℝ ((complexCLM d) ∘ (u : R2 → EuclideanSpace ℝ (Fin d))) x m‖ = _
  rw [he, ContinuousLinearMap.comp_apply, norm_complexCLM]

lemma fourier_line_apply {d : ℕ} (U : SchwartzMap R2 (EuclideanSpace ℂ (Fin d))) (m ξ : R2) :
    (𝓕 (LineDeriv.lineDerivOp m U)) ξ = derivSymbol m ξ • (𝓕 U) ξ := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have hg : Function.HasTemperateGrowth (fun x : R2 => inner ℝ x m) :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  have h := congrFun (SchwartzMap.smulLeftCLM_apply
    (F := EuclideanSpace ℂ (Fin d)) hg (𝓕 U)) ξ
  change (2 * (Real.pi : ℂ) * Complex.I) •
    ((SchwartzMap.smulLeftCLM _ (fun x : R2 => inner ℝ x m)) (𝓕 U)) ξ = _
  rw [h]
  exact (mul_smul (2 * (Real.pi : ℂ) * Complex.I) (inner ℝ ξ m : ℂ) _).symm

lemma inv_fourier_schwartz {d : ℕ} (U : SchwartzMap R2 (EuclideanSpace ℂ (Fin d))) :
    𝓕⁻ (⇑(𝓕 U : SchwartzMap R2 (EuclideanSpace ℂ (Fin d)))) = ⇑U := by
  rw [← SchwartzMap.fourierInv_coe, FourierPair.fourierInv_fourier_eq]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

noncomputable def lowEval (s : ℝ) (F : R2 → E) (x : R2) : E :=
  𝓕⁻ (fun ξ => cutoff (s⁻¹ • ξ) • F ξ) x

lemma lowEval_tendsto {F : R2 → E} (hF : Integrable F) (hFc : Continuous F)
    {s : ℝ} (hs : 0 < s) (x : R2) :
    Tendsto (fun n : ℕ => lowEval (s * 2 ^ n) F x) atTop (𝓝 (𝓕⁻ F x)) := by
  simp only [lowEval, Real.fourierInv_eq]
  have hphase : Continuous (fun ξ : R2 => 𝐞 (inner ℝ ξ x)) :=
    Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
  apply tendsto_integral_of_dominated_convergence (fun ξ => ‖F ξ‖)
  · intro n
    have hc : Continuous (fun ξ : R2 => cutoff ((s * 2 ^ n)⁻¹ • ξ)) :=
      cutoff_smooth.continuous.comp (by fun_prop)
    exact (hphase.smul (hc.smul hFc)).aestronglyMeasurable
  · exact hF.norm
  · exact fun n => ae_of_all _ fun ξ => by
      rw [Circle.norm_smul, norm_smul]
      simpa using mul_le_mul_of_nonneg_right (cutoff_norm _) (norm_nonneg (F ξ))
  · refine ae_of_all _ (fun ξ => ?_)
    apply tendsto_const_nhds.congr'
    have hpow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_gt_atTop (‖ξ‖ / s))
    filter_upwards [hpow] with n hn
    have ht : 0 < s * (2 : ℝ) ^ n := by positivity
    have hn' : ‖ξ‖ ≤ s * 2 ^ n := by
      have hh := (div_lt_iff₀ hs).mp hn
      linarith
    have he : ‖(s * 2 ^ n)⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
      exact (div_le_one ht).mpr hn'
    rw [cutoff_one he, one_smul]

lemma lowEval_sub {F : R2 → E} (hF : Integrable F) {s : ℝ} (hs : 0 < s) (x : R2) :
    lowEval (s * 2) F x - lowEval s F x =
      𝓕⁻ (fun ξ => annulus (s⁻¹ • ξ) • F ξ) x := by
  have hi (r : ℝ) : Integrable (fun ξ => cutoff (r⁻¹ • ξ) • F ξ) :=
    hF.bdd_smul 1 (cutoff_smooth.continuous.comp
      (show Continuous (fun ξ : R2 => r⁻¹ • ξ) by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ => cutoff_norm _)
  have hj (r : ℝ) : Integrable (fun ξ => 𝐞 (inner ℝ ξ x) • (cutoff (r⁻¹ • ξ) • F ξ)) := by
    have he := (Real.fourierIntegral_convergent_iff (f := fun ξ => cutoff (r⁻¹ • ξ) • F ξ) (-x)).mpr (hi r)
    simpa only [inner_neg_right, neg_neg] using he
  simp only [lowEval, Real.fourierInv_eq]
  rw [← integral_sub (hj (s * 2)) (hj s)]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [annulus, ← mul_smul, ← mul_inv, mul_comm (2 : ℝ) s, sub_smul, smul_sub]

end

noncomputable def freqWeight {d : ℕ} (β : ℝ)
    (U : SchwartzMap R2 (EuclideanSpace ℂ (Fin d))) (ξ : R2) :
    EuclideanSpace ℂ (Fin d) := (weight β ξ : ℂ) • (𝓕 U) ξ

lemma freqWeight_cont {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (U : SchwartzMap R2 (EuclideanSpace ℂ (Fin d))) : Continuous (freqWeight β U) :=
  (Complex.continuous_ofReal.comp
    ((Real.continuous_rpow_const hβ).comp (continuous_const.mul continuous_norm))).smul
    (𝓕 U : SchwartzMap R2 (EuclideanSpace ℂ (Fin d))).continuous

lemma fracDeriv_eq_inv {d : ℕ} (β : ℝ) (u : SchwartzMap R2 (EuclideanSpace ℝ (Fin d))) :
    fracDeriv β u = 𝓕⁻ (freqWeight β (complexSchwartz u)) := by
  unfold fracDeriv
  congr 1

lemma high_eval_eq {d : ℕ} (β : ℝ) (U : SchwartzMap R2 (EuclideanSpace ℂ (Fin d)))
    (m x : R2) {s : ℝ} (hs : 0 < s) :
    𝓕⁻ (fun ξ => annulus (s⁻¹ • ξ) • (𝓕 (LineDeriv.lineDerivOp m U) :
        SchwartzMap R2 (EuclideanSpace ℂ (Fin d))) ξ) x =
      ((s ^ (1 - β) : ℝ) : ℂ) •
        𝓕⁻ (fun ξ => highSymbol β m (s⁻¹ • ξ) • freqWeight β U ξ) x := by
  simp only [Real.fourierInv_eq, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [fourier_line_apply, freqWeight]
  simp only [Circle.smul_def, smul_smul]
  rw [mul_left_comm ((s ^ (1 - β) : ℝ) : ℂ), ← mul_assoc, ← mul_assoc]
  rw [mul_assoc (↑(𝐞 (inner ℝ ξ x)) : ℂ),
    mul_assoc (↑(𝐞 (inner ℝ ξ x)) : ℂ), ← mul_assoc (↑(s ^ (1 - β)) : ℂ),
    high_identity β m ξ hs]

noncomputable def lowConstant (p : ℝ) : ℝ := kernelConstant lowSymbol p

noncomputable def highConstant (q p β : ℝ) (m : R2) : ℝ :=
  kernelConstant (highSymbol β m) p / (1 - (2 : ℝ) ^ (1 + 2 / q - β))

lemma highConstant_nonneg {q p β : ℝ} (hβ : 1 + 2 / q < β) (m : R2) :
    0 ≤ highConstant q p β m := by
  apply div_nonneg (kernelConstant_nonneg _ _) (sub_nonneg.mpr _)
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβ)).le

lemma directional_bound {d : ℕ} {q p β : ℝ} (hqp : q.HolderConjugate p)
    (hβ : 1 + 2 / q < β) (u : SchwartzMap R2 (EuclideanSpace ℝ (Fin d)))
    (m x : R2) (hm : ‖m‖ ≤ 1) {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hALp : eLpNorm (fun x => fderiv ℝ u x) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal A)
    (hBLp : eLpNorm (fracDeriv β u) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal B)
    (hs : 0 < s) :
    ‖fderiv ℝ u x m‖ ≤ lowConstant p * (s ^ (2 / q) * A) +
      highConstant q p β m * (s ^ (1 + 2 / q - β) * B) := by
  let U := complexSchwartz u
  let D := LineDeriv.lineDerivOp m U
  let H : SchwartzMap R2 (EuclideanSpace ℂ (Fin d)) := 𝓕 D
  let G := freqWeight β U
  let δ := 1 + 2 / q - β
  let r := (2 : ℝ) ^ δ
  let K := kernelConstant (highSymbol β m) p
  let L (n : ℕ) := lowEval (s * 2 ^ n) (⇑H) x
  have hβ₀ : 0 ≤ β := le_of_lt (lt_trans (by have := hqp.pos; positivity) hβ)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβ)
  have hH : eLpNorm (𝓕⁻ (⇑H)) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal A := by
    rw [inv_fourier_schwartz D]
    refine (eLpNorm_mono (fun y => ?_)).trans hALp
    change ‖D y‖ ≤ ‖fderiv ℝ u y‖
    rw [norm_lineDeriv_complex]
    exact ((fderiv ℝ u y).le_opNorm m).trans (by nlinarith [norm_nonneg (fderiv ℝ u y)])
  have hG : eLpNorm (𝓕⁻ G) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal B := by
    rw [← fracDeriv_eq_inv]
    exact hBLp
  have hlo : ‖L 0‖ ≤ lowConstant p * (s ^ (2 / q) * A) := by
    simpa [L, lowEval, lowConstant, lowSymbol] using
      (multiplier_bound lowSymbol H.integrable H.continuous hqp hs hA hH x)
  have hstep (n : ℕ) : ‖L (n + 1) - L n‖ ≤ K * (s ^ δ * B) * r ^ n := by
    let t := s * (2 : ℝ) ^ n
    have ht : 0 < t := by dsimp [t]; positivity
    have ht' : s * (2 : ℝ) ^ (n + 1) = t * 2 := by simp [t, pow_succ, mul_assoc]
    have hhigh := multiplier_bound (highSymbol β m)
      (weight_integrable (𝓕 U) hβ₀) (freqWeight_cont hβ₀ U) hqp ht hB hG x
    unfold L
    rw [ht', lowEval_sub H.integrable ht, high_eval_eq β U m x ht, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    refine (mul_le_mul_of_nonneg_left hhigh (Real.rpow_nonneg ht.le _)).trans_eq ?_
    have htp : t ^ (1 - β) * t ^ (2 / q) = t ^ δ := by
      rw [← Real.rpow_add ht]
      congr 1
      dsimp [δ]
      ring
    have hts : t ^ δ = s ^ δ * r ^ n := by
      dsimp [t, r]
      rw [Real.mul_rpow hs.le (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (n : ℝ) δ, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    change t ^ (1 - β) * (K * (t ^ (2 / q) * B)) = _
    calc
      _ = K * ((t ^ (1 - β) * t ^ (2 / q)) * B) := by ring
      _ = _ := by rw [htp, hts]; ring
  have hsum (n : ℕ) : ‖L n‖ ≤ lowConstant p * (s ^ (2 / q) * A) +
      K * (s ^ δ * B) * (∑ j ∈ Finset.range n, r ^ j) := by
    induction n with
    | zero => simpa using hlo
    | succ n ih =>
      calc
        ‖L (n + 1)‖ = ‖L n + (L (n + 1) - L n)‖ := by
          rw [add_sub_cancel]
        _ ≤ ‖L n‖ + ‖L (n + 1) - L n‖ := norm_add_le _ _
        _ ≤ _ := by rw [Finset.sum_range_succ, mul_add, ← add_assoc]
                    exact add_le_add ih (hstep n)
  have hgeom (n : ℕ) : (∑ j ∈ Finset.range n, r ^ j) ≤ (1 - r)⁻¹ := by
    have hh := geom_sum_mul r n
    have hrewrite : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := by
      linarith only [hh]
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hr₁), hrewrite]
    linarith [pow_nonneg hr₀ n]
  have hcap (n : ℕ) : ‖L n‖ ≤ lowConstant p * (s ^ (2 / q) * A) +
      highConstant q p β m * (s ^ δ * B) := by
    refine (hsum n).trans ?_
    have hk : 0 ≤ K := kernelConstant_nonneg _ _
    have ht : 0 ≤ K * (s ^ δ * B) := by positivity
    calc
      _ ≤ lowConstant p * (s ^ (2 / q) * A) + K * (s ^ δ * B) * (1 - r)⁻¹ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgeom n) ht)
      _ = _ := by unfold highConstant; change _ = _ + K / (1 - r) * _; ring
  have htend : Tendsto L atTop (𝓝 (D x)) := by
    have hh := lowEval_tendsto H.integrable H.continuous hs x
    rw [inv_fourier_schwartz D] at hh
    exact hh
  rw [← norm_lineDeriv_complex u m x]
  exact le_of_tendsto htend.norm (Eventually.of_forall hcap)

noncomputable def direction (i : Fin 2) : R2 := EuclideanSpace.basisFun (Fin 2) ℝ i

lemma direction_norm (i : Fin 2) : ‖direction i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one i

lemma norm_le_directions {d : ℕ} (T : R2 →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖T‖ ≤ ∑ i : Fin 2, ‖T (direction i)‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  apply T.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _)
  intro x
  have he : T x = ∑ i, (b.repr x).ofLp i • T (direction i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp [b, direction]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [norm_smul, mul_comm ‖T (direction i)‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (PiLp.norm_apply_le (b.repr x) i).trans_eq (b.repr.norm_map x)

noncomputable def firstConstant (p : ℝ) : ℝ := 2 * lowConstant p

noncomputable def secondConstant (q p β : ℝ) : ℝ :=
  ∑ i : Fin 2, highConstant q p β (direction i)

lemma firstConstant_nonneg (p : ℝ) : 0 ≤ firstConstant p :=
  mul_nonneg (by norm_num) (kernelConstant_nonneg _ _)

lemma secondConstant_nonneg {q p β : ℝ} (hβ : 1 + 2 / q < β) :
    0 ≤ secondConstant q p β :=
  Finset.sum_nonneg fun _ _ => highConstant_nonneg hβ _

lemma derivative_bound {d : ℕ} {q p β : ℝ} (hqp : q.HolderConjugate p)
    (hβ : 1 + 2 / q < β) (u : SchwartzMap R2 (EuclideanSpace ℝ (Fin d)))
    (x : R2) {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hALp : eLpNorm (fun x => fderiv ℝ u x) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal A)
    (hBLp : eLpNorm (fracDeriv β u) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal B)
    (hs : 0 < s) :
    ‖fderiv ℝ u x‖ ≤ firstConstant p * (s ^ (2 / q) * A) +
      secondConstant q p β * (s ^ (2 / q - (β - 1)) * B) := by
  apply (norm_le_directions (fderiv ℝ u x)).trans
  rw [show 2 / q - (β - 1) = 1 + 2 / q - β by ring]
  calc
    _ ≤ ∑ i : Fin 2, (lowConstant p * (s ^ (2 / q) * A) +
        highConstant q p β (direction i) * (s ^ (1 + 2 / q - β) * B)) :=
      Finset.sum_le_sum fun i _ =>
        directional_bound hqp hβ u (direction i) x (direction_norm i).le hA hB hALp hBLp hs
    _ = _ := by
      simp [Finset.sum_add_distrib, firstConstant, secondConstant, add_mul, mul_assoc]

lemma optimize_pos {X K L a b A B : ℝ} (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (h : ∀ s : ℝ, 0 < s → X ≤ K * (s ^ a * A) + L * (s ^ (a - b) * B)) :
    X ≤ (K + L) * A ^ (1 - a / b) * B ^ (a / b) := by
  let s := (B / A) ^ (1 / b)
  have hs : 0 < s := Real.rpow_pos_of_pos (div_pos hB hA) _
  have hscale (t : ℝ) : s ^ t = (B / A) ^ (t / b) := by
    dsimp [s]
    rw [← Real.rpow_mul (div_nonneg hB.le hA.le)]
    congr 1
    ring
  have ha : s ^ a * A = A ^ (1 - a / b) * B ^ (a / b) := by
    rw [hscale, Real.div_rpow hB.le hA.le, Real.rpow_sub hA, Real.rpow_one]
    ring
  have hbb : s ^ (a - b) * B = A ^ (1 - a / b) * B ^ (a / b) := by
    rw [hscale, show (a - b) / b = a / b - 1 by field_simp,
      Real.div_rpow hB.le hA.le, Real.rpow_sub hB, Real.rpow_one]
    calc
      _ = B ^ (a / b) / A ^ (a / b - 1) := by field_simp [hB.ne'] <;> ring
      _ = _ := by
        rw [show 1 - a / b = -(a / b - 1) by ring, Real.rpow_neg hA.le,
          div_eq_mul_inv, mul_comm]
  have hh := h s hs
  rw [ha, hbb] at hh
  convert hh using 1 <;> ring

lemma optimize {X K L a b A B : ℝ} (ha : 0 < a) (hab : a < b)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ s : ℝ, 0 < s → X ≤ K * (s ^ a * A) + L * (s ^ (a - b) * B)) :
    X ≤ (K + L) * A ^ (1 - a / b) * B ^ (a / b) := by
  have hb : 0 < b := ha.trans hab
  have hpos (ε : ℝ) (hε : 0 < ε) :
      X ≤ (K + L) * (A + ε) ^ (1 - a / b) * (B + ε) ^ (a / b) := by
    refine optimize_pos hb (by positivity) (by positivity) (fun s hs => (h s hs).trans ?_)
    gcongr <;> linarith
  have hc : Continuous (fun ε : ℝ =>
      (K + L) * (A + ε) ^ (1 - a / b) * (B + ε) ^ (a / b)) := by
    have h₁ : 0 ≤ 1 - a / b := sub_nonneg.mpr (div_le_one hb |>.mpr hab.le)
    exact (continuous_const.mul
      ((Real.continuous_rpow_const h₁).comp (continuous_const.add continuous_id))).mul
      ((Real.continuous_rpow_const (div_nonneg ha.le hb.le)).comp
        (continuous_const.add continuous_id))
  have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Filter.mem_of_superset self_mem_nhdsWithin (fun ε hε => hpos ε hε))
  simpa only [add_zero] using hh

end Mo312724

open Mo312724

theorem OMA.solution : type_of% @OMA.S_mo_312724.main := by
  intro d q β hd hq hβ
  have hq₀ : 0 < q := by linarith
  let p := q.conjExponent
  have hqp : q.HolderConjugate p := Real.HolderConjugate.conjExponent (by linarith)
  let K := firstConstant p
  let L := secondConstant q p β
  have hK : 0 ≤ K := firstConstant_nonneg p
  have hL : 0 ≤ L := secondConstant_nonneg hβ
  let a := 2 / q
  let b := β - 1
  let α := 2 / (q * (β - 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : 0 < b := ha.trans hab
  have hα : a / b = α := by dsimp [a, b, α]; rw [div_div]
  have hα₀ : 0 < α := hα ▸ div_pos ha hb
  have hα₁ : α < 1 := hα ▸ (div_lt_one hb).mpr hab
  refine ⟨K + L + 1, by positivity, ?_⟩
  intro u
  let F : R2 → R2 →L[ℝ] EuclideanSpace ℝ (Fin d) := fun x => fderiv ℝ u x
  let P := ENNReal.ofReal q
  let A := eLpNorm F P volume
  let B := eLpNorm (fracDeriv β u) P volume
  change eLpNorm F ⊤ volume ≤ ENNReal.ofReal (K + L + 1) * A ^ (1 - α) * B ^ α
  have hF : MemLp F P volume := by
    have he : (⇑((SchwartzMap.fderivCLM ℝ _ _) u)) = F :=
      funext (SchwartzMap.fderivCLM_apply ℝ u)
    rw [← he]
    exact ((SchwartzMap.fderivCLM ℝ _ _) u).memLp P volume
  have hAfin : A ≠ ⊤ := hF.eLpNorm_ne_top
  by_cases hA : A = 0
  · have he := (eLpNorm_eq_zero_iff hF.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hq₀)).mp hA
    rw [eLpNorm_congr_ae he]
    simp
  by_cases hB : B = ⊤
  · have hc : ENNReal.ofReal (K + L + 1) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have hAn : A ^ (1 - α) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA) hAfin).ne'
    rw [hB, ENNReal.top_rpow_of_pos hα₀, ENNReal.mul_top (mul_ne_zero hc hAn)]
    exact le_top
  have ha' : ENNReal.ofReal A.toReal = A := ENNReal.ofReal_toReal hAfin
  have hb' : ENNReal.ofReal B.toReal = B := ENNReal.ofReal_toReal hB
  have hpoint (x : R2) : ‖F x‖ ≤ (K + L + 1) * A.toReal ^ (1 - α) * B.toReal ^ α := by
    have hh := optimize ha hab hK hL A.toReal_nonneg B.toReal_nonneg (X := ‖F x‖)
      (fun s hs => derivative_bound hqp hβ u x A.toReal_nonneg B.toReal_nonneg
        (le_of_eq ha'.symm) (le_of_eq hb'.symm) hs)
    rw [hα] at hh
    have hKL : K + L ≤ K + L + 1 := by linarith
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKL (Real.rpow_nonneg A.toReal_nonneg _))
      (Real.rpow_nonneg B.toReal_nonneg _))
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  refine ae_of_all _ (fun x => ?_)
  have hh := ENNReal.ofReal_le_ofReal (hpoint x)
  rw [ofReal_norm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg A.toReal_nonneg (sub_nonneg.mpr hα₁.le),
    ← ENNReal.ofReal_rpow_of_nonneg B.toReal_nonneg hα₀.le, ha', hb'] at hh
  exact hh
