import OMAStatements.S_mo_3522
import Mathlib

-- Problem: mo-3522
-- Upstream: https://mathoverflow.net/questions/3522
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory ENNReal NNReal
open scoped FourierTransform


namespace OMA.Aux_mo_3522

open Filter
open scoped ComplexConjugate

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Test := SchwartzMap Plane ℂ

noncomputable def multiplier (E : Set Plane) (f : Test) : Plane → ℂ :=
  𝓕⁻ (E.indicator (𝓕 (f : Plane → ℂ)))

theorem integrableFrequency {E : Set Plane} (hE : MeasurableSet E) (f : Test) :
    Integrable (E.indicator (𝓕 (f : Plane → ℂ))) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 f).integrable.indicator hE

theorem continuousMultiplier {E : Set Plane} (hE : MeasurableSet E) (f : Test) :
    Continuous (multiplier E f) := by
  apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
  · exact continuous_inner.neg
  · exact integrableFrequency hE f

noncomputable def pairing (g h : Plane → ℂ) : ℂ :=
  ∫ x, g x * conj (h x)

theorem pairing_symm (g h : Plane → ℂ) : pairing g h = conj (pairing h g) := by
  rw [pairing, pairing, ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [mul_comm]

theorem pairing_fourier (g h : Plane → ℂ) (hg : Integrable g) (hh : Integrable h) :
    pairing (𝓕 g) h = pairing g (𝓕⁻ h) := by
  have aux : -(innerₗ Plane).flip = -innerₗ Plane := by
    congr 1
    ext x y
    exact real_inner_comm (x : Plane) (y : Plane)
  have eq := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (L := innerₗ Plane) (innerSL ℂ) Real.continuous_fourierChar continuous_inner hg hh
  rw [aux] at eq
  have eq' : pairing h (𝓕 g) = pairing (𝓕⁻ h) g := by
    simpa only [pairing, innerSL_apply_apply, RCLike.inner_apply, mul_comm] using! eq
  rw [pairing_symm (𝓕 g) h, pairing_symm g (𝓕⁻ h), eq']

theorem pairing_multiplier {E : Set Plane} (hE : MeasurableSet E) (f g : Test) :
    pairing g (multiplier E f) = pairing (multiplier E g) f := by
  rw [multiplier, ← pairing_fourier _ _ g.integrable (integrableFrequency hE f)]
  rw [pairing_symm (multiplier E g) _, multiplier,
    ← pairing_fourier _ _ f.integrable (integrableFrequency hE g)]
  rw [← pairing_symm]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ E <;> simp [hx]

theorem pairing_le {p q : ℝ≥0∞} [p.HolderConjugate q]
    {g h : Plane → ℂ} (hg : AEStronglyMeasurable g volume)
    (hh : AEStronglyMeasurable h volume) :
    ‖pairing g h‖ₑ ≤ eLpNorm g p volume * eLpNorm h q volume := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  change (∫⁻ x, ‖(fun y => g y * conj (h y)) x‖ₑ) ≤ _
  rw [← eLpNorm_one_eq_lintegral_enorm]
  simpa only [ENNReal.coe_one, one_mul] using
    (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := p) (q := q) (r := 1)
      hg hh (fun a b => a * conj b) 1
      (ae_of_all _ fun x => by
        apply le_of_eq
        apply Subtype.ext
        simp))

/-- A smooth cutoff localizes the pairing to an L^q function,
so Schwartz density extends the bound to tests supported where the cutoff is one. -/
theorem pairing_cutoff {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : p ≠ ∞)
    {h : Plane → ℂ} (hh : Continuous h) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (bound : ∀ g : Test, ‖pairing g h‖ₑ ≤ K * eLpNorm g p volume)
    {c : Plane → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hcomp : HasCompactSupport c)
    (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) {v : Plane → ℂ}
    (hv : MemLp v p volume) (hcv : ∀ x, v x ≠ 0 → c x = 1) :
    ‖pairing v h‖ₑ ≤ K * eLpNorm v p volume := by
  let : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let u : Plane → ℂ := fun x => c x • conj (h x)
  have hu : MemLp u q volume := by
    apply Continuous.memLp_of_hasCompactSupport
    · exact hc.continuous.smul (Complex.continuous_conj.comp hh)
    · exact hcomp.smul_right
  let B : Lp ℂ p (volume : Measure Plane) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume p q).flip (hu.toLp u)
  have B_apply (w : Plane → ℂ) (hw : MemLp w p volume) :
      B (hw.toLp w) = ∫ x, w x * u x := by
    change ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume p q) (hw.toLp w) (hu.toLp u) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, hu.coeFn_toLp] with x hx hy
    simp [hx, hy]
  have B_bound (w : Lp ℂ p (volume : Measure Plane)) : ‖B w‖ₑ ≤ K * ‖w‖ₑ := by
    apply (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure Plane)) hp).induction_on (p := fun w => ‖B w‖ₑ ≤ K * ‖w‖ₑ) w
    · exact isClosed_le B.continuous.enorm ((ENNReal.continuous_const_mul hK).comp continuous_enorm)
    intro g
    rw [SchwartzMap.toLpCLM_apply, Lp.enorm_def,
      eLpNorm_congr_ae (g.coeFn_toLp p volume)]
    change ‖B ((g.memLp p volume).toLp g)‖ₑ ≤ _
    rw [B_apply]
    let k : Test := (hcomp.smul_right (f' := (g : Plane → ℂ))).toSchwartzMap (hc.smul g.smooth')
    have eq : (∫ x, g x * u x) = pairing k h := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change g x * (c x • conj (h x)) = (c x • g x) * conj (h x)
        simp only [Complex.real_smul]
        ring
    rw [eq]
    refine (bound k).trans (mul_le_mul' le_rfl (eLpNorm_mono fun x => ?_))
    change ‖c x • g x‖ ≤ ‖g x‖
    rw [norm_smul, Real.norm_of_nonneg (hc0 x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc1 x)
  have eq : B (hv.toLp v) = pairing v h := by
    rw [B_apply]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : v x = 0
      · simp [hx]
      · simp [u, hcv x hx]
  simpa only [eq, Lp.enorm_def, eLpNorm_congr_ae hv.coeFn_toLp] using B_bound (hv.toLp v)

theorem norming_test_norm {r : ℝ} (hr : 1 < r) (z : ℂ) :
    ‖(‖z‖ ^ (r - 2)) • z‖ = ‖z‖ ^ (r - 1) := by
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow (sub_pos.mpr hr).ne']
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz'.le _)]
  rw [← Real.rpow_add_one hz'.ne']
  congr 1
  ring

theorem norming_test_pair {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((‖z‖ ^ (r - 2)) • z) * conj z = ((‖z‖ ^ r : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow hr.ne']
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Complex.real_smul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, ← Real.rpow_add_natCast hz'.ne']
  norm_num

theorem bound_on_ball {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hpq : p.toReal.HolderConjugate q.toReal)
    {h : Plane → ℂ} (hh : Continuous h) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (bound : ∀ g : Test, ‖pairing g h‖ₑ ≤ K * eLpNorm g p volume)
    (n : ℕ) :
    (∫⁻ x in Metric.closedBall (0 : Plane) (n + 1), ‖h x‖ₑ ^ q.toReal) ^ q.toReal⁻¹ ≤ K := by
  let c : ContDiffBump (0 : Plane) :=
    ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let s := Metric.closedBall (0 : Plane) ((n : ℝ) + 1)
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  let w : Plane → ℝ := fun x => ‖h x‖ ^ q.toReal
  let I := ∫⁻ x in s, ‖h x‖ₑ ^ q.toReal
  have hw : IntegrableOn w s := by
    exact (hh.norm.rpow_const (fun _ => Or.inr hpq.symm.nonneg)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hnonneg : ∀ᵐ x ∂volume.restrict s, 0 ≤ w x :=
    ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hI : ENNReal.ofReal (∫ x in s, w x) = I := by
    rw [ofReal_integral_eq_lintegral_ofReal hw hnonneg]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.nonneg]
  have hIf : I ≠ ∞ := hI ▸ ofReal_ne_top
  -- Truncate the norming test to the ball so that it belongs to L^p.
  let v : Plane → ℂ := s.indicator fun x => (‖h x‖ ^ (q.toReal - 2)) • h x
  have hvc : ∀ x, v x ≠ 0 → c x = 1 := by
    intro x hx
    apply c.one_of_mem_closedBall
    by_contra hn
    exact hx (Set.indicator_of_notMem hn _)
  have hpow (x : Plane) : ‖v x‖ₑ ^ p.toReal =
      s.indicator (fun y => ‖h y‖ₑ ^ q.toReal) x := by
    by_cases hx : x ∈ s
    · simp only [v, Set.indicator_of_mem hx]
      rw [← ofReal_norm, norming_test_norm hpq.symm.lt,
        ← ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.sub_one_pos.le,
        ofReal_norm, ← ENNReal.rpow_mul, hpq.symm.sub_one_mul_conj]
    · simp [v, hx, ENNReal.zero_rpow_of_pos hpq.pos]
  have hen : eLpNorm v p volume = I ^ p.toReal⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp]
    simp_rw [hpow, lintegral_indicator hs, one_div]
    rfl
  have hv : MemLp v p volume := by
    refine ⟨?_, ?_⟩
    · apply Measurable.aestronglyMeasurable
      exact ((hh.norm.measurable.pow_const _).smul hh.measurable).indicator hs
    · rw [hen]
      exact ENNReal.rpow_lt_top_of_nonneg hpq.inv_nonneg hIf
  have hpair : pairing v h = ((∫ x in s, w x : ℝ) : ℂ) := by
    change (∫ x, v x * conj (h x)) = Complex.ofRealCLM (∫ x in s, w x)
    rw [← Complex.ofRealCLM.integral_comp_comm hw]
    change (∫ x, v x * conj (h x)) = ∫ x in s, ((w x : ℝ) : ℂ)
    rw [← integral_indicator hs]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ s
      · simpa only [v, w, Set.indicator_of_mem hx] using norming_test_pair hpq.symm.pos (h x)
      · simp [v, hx]
  have hpairnorm : ‖pairing v h‖ₑ = I := by
    rw [hpair, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg_of_ae hnonneg), hI]
  have b := pairing_cutoff (q := q) hp hh hK bound (c.contDiff (n := ⊤)) c.hasCompactSupport
    (fun _ => c.nonneg) (fun _ => c.le_one) hv hvc
  rw [hpairnorm, hen] at b
  change I ^ q.toReal⁻¹ ≤ K
  by_cases hz : I = 0
  · simp [hz, ENNReal.zero_rpow_of_pos hpq.symm.inv_pos]
  have hcancel : I ^ p.toReal⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hz) hIf).ne'
  have hfin : I ^ p.toReal⁻¹ ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hpq.inv_nonneg hIf).ne
  apply (ENNReal.mul_le_mul_iff_right hcancel hfin).mp
  calc
    I ^ p.toReal⁻¹ * I ^ q.toReal⁻¹ = I := by
      rw [← ENNReal.rpow_add _ _ hz hIf, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
    _ ≤ I ^ p.toReal⁻¹ * K := by simpa only [mul_comm] using b

theorem norm_le_of_pairing_bound {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp : 1 < p) (hpt : p ≠ ∞) (hqt : q ≠ ∞)
    {h : Plane → ℂ} (hh : Continuous h) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (bound : ∀ g : Test, ‖pairing g h‖ₑ ≤ K * eLpNorm g p volume) :
    eLpNorm h q volume ≤ K := by
  have hpq : p.toReal.HolderConjugate q.toReal := by
    apply ENNReal.HolderConjugate.toReal
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp
  have hp0 := ENNReal.HolderConjugate.ne_zero p q
  have hq0 := ENNReal.HolderConjugate.ne_zero q p
  let s := fun n : ℕ => Metric.closedBall (0 : Plane) ((n : ℝ) + 1)
  have hmono : Monotone s := by
    intro m n hm
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hm 1)
  have cover : (⋃ n, s n) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← Metric.iUnion_closedBall_nat (0 : Plane)]
    apply Set.iUnion_mono
    intro n
    exact Metric.closedBall_subset_closedBall (by linarith)
  have upper (n : ℕ) :
      (∫⁻ x in s n, ‖h x‖ₑ ^ q.toReal) ≤ K ^ q.toReal := by
    have H := ENNReal.rpow_le_rpow (bound_on_ball hp0 hpt hpq hh hK bound n) hpq.symm.nonneg
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hpq.symm.ne_zero, ENNReal.rpow_one] at H
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt]
  rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), ← cover,
    setLIntegral_iUnion_of_directed _ hmono.directed_le]
  have H := ENNReal.rpow_le_rpow (iSup_le upper) hpq.symm.inv_nonneg
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hpq.symm.ne_zero, ENNReal.rpow_one] at H
  simpa only [one_div] using H

theorem transfer {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp : 1 < p) (hpt : p ≠ ∞) (hqt : q ≠ ∞) {E : Set Plane} (hE : MeasurableSet E)
    (h : OMA.S_mo_3522.IsLpMultiplier p E) : OMA.S_mo_3522.IsLpMultiplier q E := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun f => ?_⟩
  change eLpNorm (multiplier E f) q volume ≤ _
  apply norm_le_of_pairing_bound hp hpt hqt (continuousMultiplier hE f)
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (f.memLp q volume).eLpNorm_ne_top
  · intro g
    rw [pairing_multiplier hE f g]
    exact (pairing_le (p := p) (q := q) (continuousMultiplier hE g).aestronglyMeasurable
      f.continuous.aestronglyMeasurable).trans (by
        calc
          _ ≤ ((C : ℝ≥0∞) * eLpNorm g p volume) * eLpNorm f q volume :=
            mul_le_mul' (hC g) le_rfl
          _ = _ := by ac_rfl)

end OMA.Aux_mo_3522

theorem OMA.solution : type_of% @OMA.S_mo_3522.main := by
  intro E hE p q hp hpt hpq
  have hqt : q < ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hpt
  exact ⟨OMA.Aux_mo_3522.transfer hp hpt.ne hqt.ne hE,
    OMA.Aux_mo_3522.transfer hq hqt.ne hpt.ne hE⟩
