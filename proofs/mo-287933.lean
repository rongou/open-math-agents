import OMAStatements.S_mo_287933

namespace OMA.P_mo_287933

open Filter MeasureTheory Set Metric
open OMA.S_mo_287933
open scoped ENNReal NNReal Topology Pointwise

-- ============================================================================
-- Section 1: Volumes and probability measure instances
-- ============================================================================

private lemma volume_closedBall_R3 {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : R3) R) = ENNReal.ofReal (4 / 3 * Real.pi * R ^ 3) := by
  rw [EuclideanSpace.volume_closedBall_fin_three]
  rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (pow_nonneg hR 3)]
  congr 1
  ring

private lemma volume_closedBall_R3_pos {R : ℝ} (hR : 0 < R) :
    0 < volume (Metric.closedBall (0 : R3) R) := by
  rw [volume_closedBall_R3 hR.le]
  exact ENNReal.ofReal_pos.mpr (by positivity)

private lemma volume_closedBall_R3_ne_top (R : ℝ) :
    volume (Metric.closedBall (0 : R3) R) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

private lemma isProbabilityMeasure_uniformBall {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (uniformBall R) := by
  constructor
  rw [uniformBall, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (volume_closedBall_R3_pos hR).ne' (volume_closedBall_R3_ne_top R)]

private lemma toSphere_univ_R3 :
    (volume : Measure R3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  have hdim : Module.finrank ℝ R3 = 3 := by simp [R3]
  rw [hdim]
  simp only [Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private lemma isProbabilityMeasure_uniformSphere :
    IsProbabilityMeasure uniformSphere := by
  constructor
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, toSphere_univ_R3,
    ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · exact ENNReal.ofReal_ne_top

private lemma isProbabilityMeasure_diskMeasure {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (diskMeasure R) := by
  have : IsProbabilityMeasure (uniformBall R) := isProbabilityMeasure_uniformBall hR
  have : IsProbabilityMeasure uniformSphere := isProbabilityMeasure_uniformSphere
  unfold diskMeasure
  infer_instance

private lemma isProbabilityMeasure_disksMeasure {R : ℝ} (hR : 0 < R) (n : ℕ) :
    IsProbabilityMeasure (disksMeasure R n) := by
  have : IsProbabilityMeasure (diskMeasure R) := isProbabilityMeasure_diskMeasure hR
  unfold disksMeasure
  infer_instance

-- ============================================================================
-- Section 2: Positivity and upper bound < 1 for limitingRate R
-- ============================================================================

private lemma limitingRate_pos {R : ℝ} (hR : 1 < R) : 0 < limitingRate R := by
  unfold limitingRate
  apply mul_pos
  · positivity
  · apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    · refine ContinuousOn.mul (ContinuousOn.mul continuousOn_id ?_) Real.continuous_arccos.continuousOn
      exact ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_pow 2))
    · intro r hr
      have hr0 : 0 ≤ r := hr.1.le
      have h1 : 0 ≤ Real.sqrt (R ^ 2 - r ^ 2) := Real.sqrt_nonneg _
      have h2 : 0 ≤ Real.arccos r := Real.arccos_nonneg r
      positivity
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hsq : 0 < Real.sqrt (R ^ 2 - (1 / 2 : ℝ) ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith)
      have hac : 0 < Real.arccos (1 / 2 : ℝ) := by
        rw [Real.arccos_pos]
        norm_num
      positivity

private lemma integral_mul_arccos :
    ∫ r in (0 : ℝ)..1, r * Real.arccos r = Real.pi / 8 := by
  let F : ℝ → ℝ := fun r =>
    (r ^ 2 / 2 - 1 / 4) * Real.arccos r - (r / 4) * Real.sqrt (1 - r ^ 2)
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ((continuousOn_pow 2).div_const 2 |>.sub continuousOn_const).mul
        Real.continuous_arccos.continuousOn
    · exact (continuousOn_id.div_const 4).mul
        (ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_pow 2)))
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (r * Real.arccos r) r := by
    intro r hr
    have hr1 : r ≠ -1 := by linarith [hr.1]
    have hr2 : r ≠ 1 := by linarith [hr.2]
    have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsq_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - 1 / 4) r r := by
      have hpow := ((hasDerivAt_pow 2 r).div_const (2 : ℝ)).sub_const (1 / 4 : ℝ)
      have hval : (2 : ℝ) * r ^ (2 - 1) / 2 = r := by ring
      simpa [hval] using hpow
    have h2 : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - r ^ 2))) r :=
      Real.hasDerivAt_arccos hr1 hr2
    have h3 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) r :=
      (hasDerivAt_id r).div_const 4
    have h4 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
        (-2 * r / (2 * Real.sqrt (1 - r ^ 2))) r := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - (2 : ℕ) * r ^ (2 - 1)) r :=
        (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
      have hval : (0 - (2 : ℕ) * r ^ (2 - 1) : ℝ) = -2 * r := by norm_num
      rw [hval] at hsub
      exact hsub.sqrt hpos.ne'
    have hF := (h1.mul h2).sub (h3.mul h4)
    have hsq2 : Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r ^ 2) = 1 - r ^ 2 :=
      Real.mul_self_sqrt hpos.le
    have hEq :
        r * Real.arccos r + (r ^ 2 / 2 - 1 / 4) * -(1 / Real.sqrt (1 - r ^ 2)) -
          (1 / 4 * Real.sqrt (1 - r ^ 2) + r / 4 * (-2 * r / (2 * Real.sqrt (1 - r ^ 2)))) =
        r * Real.arccos r := by
      field_simp [hsq_ne]
      nlinarith [hsq2]
    rw [← hEq]
    exact hF
  have hint : IntervalIntegrable (fun r : ℝ => r * Real.arccos r) volume 0 1 :=
    (continuous_id.mul Real.continuous_arccos).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint]
  simp [F]
  ring

private lemma limitingRate_lt_one {R : ℝ} (hR : 1 < R) : limitingRate R < 1 := by
  unfold limitingRate
  have hle : ∫ r in (0 : ℝ)..1, r * Real.sqrt (R ^ 2 - r ^ 2) * Real.arccos r ≤
      ∫ r in (0 : ℝ)..1, R * (r * Real.arccos r) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (((continuousOn_id.mul
        (ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_pow 2)))).mul
        Real.continuous_arccos.continuousOn).intervalIntegrable_of_Icc (by norm_num))
    · exact (continuous_const.mul (continuous_id.mul Real.continuous_arccos)).intervalIntegrable 0 1
    · intro r hr
      have hsq : Real.sqrt (R ^ 2 - r ^ 2) ≤ R := by
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith, by nlinarith⟩
      have h1 : 0 ≤ r * Real.arccos r := mul_nonneg hr.1 (Real.arccos_nonneg r)
      nlinarith
  rw [intervalIntegral.integral_const_mul, integral_mul_arccos] at hle
  have hpos : 0 < 6 / (Real.pi * R ^ 3) := by positivity
  have hbound : (6 / (Real.pi * R ^ 3)) *
      (∫ r in (0 : ℝ)..1, r * Real.sqrt (R ^ 2 - r ^ 2) * Real.arccos r) ≤
      (6 / (Real.pi * R ^ 3)) * (R * (Real.pi / 8)) :=
    mul_le_mul_of_nonneg_left hle hpos.le
  have heq : (6 / (Real.pi * R ^ 3)) * (R * (Real.pi / 8)) = 3 / (4 * R ^ 2) := by
    have hR0 : R ≠ 0 := by linarith
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [heq] at hbound
  have hlt : 3 / (4 * R ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  linarith

-- ============================================================================
-- Section 3: Exact piercing probability for the z-axis
-- ============================================================================

private noncomputable def e2 : S2 :=
  ⟨EuclideanSpace.single 2 1, by
    rw [mem_sphere_zero_iff_norm]
    simp⟩

private noncomputable def sphereAct (Q : R3 ≃ₗᵢ[ℝ] R3) (u : S2) : S2 :=
  ⟨Q u.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.2⟩

private lemma continuous_sphereAct (Q : R3 ≃ₗᵢ[ℝ] R3) : Continuous (sphereAct Q) :=
  (Q.continuous.comp continuous_subtype_val).subtype_mk _

private lemma volume_preimage_linearIsometryEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) (t : Set R3) :
    volume (Q ⁻¹' t) = volume t := by
  calc
    volume (Q ⁻¹' t) = Measure.map Q.toMeasurableEquiv volume t := by
      rw [Q.toMeasurableEquiv.measurableEmbedding.map_apply]
      rfl
    _ = volume t := by
      rw [Q.coe_toMeasurableEquiv, (LinearIsometryEquiv.measurePreserving Q).map_eq]

/-- Orthogonal invariance of `uniformSphere`. -/
private lemma measurePreserving_sphereAct (Q : R3 ≃ₗᵢ[ℝ] R3) :
    MeasurePreserving (sphereAct Q) uniformSphere uniformSphere := by
  refine ⟨(continuous_sphereAct Q).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_sphereAct Q).measurable hs]
  simp only [uniformSphere, Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.toSphere_apply' _ ((continuous_sphereAct Q).measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereAct Q ⁻¹' s)) =
      Q ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨t, ht, y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨t, ht, Q u.1, ⟨sphereAct Q u, hu, rfl⟩, ?_⟩
      simp [map_smul]
    · rintro ⟨t, ht, y, ⟨u, hu, rfl⟩, hxy⟩
      refine ⟨t, ht, Q.symm u.1, ⟨sphereAct Q.symm u, ?_, rfl⟩, ?_⟩
      · have hact : sphereAct Q (sphereAct Q.symm u) = u := by ext; simp [sphereAct]
        simpa [hact] using hu
      · apply Q.injective
        simpa [map_smul] using hxy
  rw [hset]
  exact volume_preimage_linearIsometryEquiv Q _

/-- Orthogonal invariance of `uniformBall R`. -/
private lemma measurePreserving_uniformBall (R : ℝ) (Q : R3 ≃ₗᵢ[ℝ] R3) :
    MeasurePreserving Q (uniformBall R) (uniformBall R) := by
  refine ⟨Q.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply Q.continuous.measurable hs]
  simp only [uniformBall, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (Q.continuous.measurable hs), Measure.restrict_apply hs]
  congr 1
  have hball : Q ⁻¹' Metric.closedBall (0 : R3) R = Metric.closedBall (0 : R3) R := by
    ext x
    simp
  calc
    volume (Q ⁻¹' s ∩ Metric.closedBall (0 : R3) R)
      = volume (Q ⁻¹' (s ∩ Metric.closedBall (0 : R3) R)) := by
          rw [Set.preimage_inter, hball]
    _ = volume (s ∩ Metric.closedBall (0 : R3) R) :=
          volume_preimage_linearIsometryEquiv Q _

/-- Orthogonal invariance of `diskMeasure R`. -/
private lemma measurePreserving_diskMeasure {R : ℝ} (hR : 0 < R) (Q : R3 ≃ₗᵢ[ℝ] R3) :
    MeasurePreserving (Prod.map Q (sphereAct Q)) (diskMeasure R) (diskMeasure R) := by
  have : IsProbabilityMeasure (uniformBall R) := isProbabilityMeasure_uniformBall hR
  have : IsProbabilityMeasure uniformSphere := isProbabilityMeasure_uniformSphere
  exact (measurePreserving_uniformBall R Q).prod (measurePreserving_sphereAct Q)

/-- Householder reflection along a nonzero vector `d`. -/
private noncomputable def householder (d : R3) (hd : d ≠ 0) : R3 ≃ₗᵢ[ℝ] R3 :=
  have hd_norm : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  let c : R3 → ℝ := fun x => (2 * inner ℝ x d) / ‖d‖ ^ 2
  let T : R3 →ₗ[ℝ] R3 :=
    { toFun := fun x => x - c x • d
      map_add' := fun x y => by
        have hc : c (x + y) = c x + c y := by
          simp only [c, inner_add_left]
          ring
        rw [hc, add_smul]
        abel
      map_smul' := fun r x => by
        have hc : c (r • x) = r * c x := by
          simp only [c, inner_smul_left, conj_trivial]
          ring
        simp only [RingHom.id_apply]
        rw [hc, smul_sub, mul_smul] }
  have hT_inv : Function.Involutive T := fun x => by
    have hinner : inner ℝ (x - c x • d) d = -inner ℝ x d := by
      rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      simp only [c]
      field_simp [hd_norm]
      ring
    have hc2 : c (x - c x • d) = -c x := by
      simp only [c, hinner]
      ring
    change (x - c x • d) - c (x - c x • d) • d = x
    rw [hc2, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hT_norm : ∀ x : R3, ‖T x‖ = ‖x‖ := fun x => by
    have hsq : ‖x - c x • d‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [c]
      field_simp [hd_norm]
      ring
    change ‖x - c x • d‖ = ‖x‖
    nlinarith [norm_nonneg (x - c x • d), norm_nonneg x]
  { toLinearEquiv := LinearEquiv.ofInvolutive T hT_inv
    norm_map' := fun x => hT_norm x }

/-- Householder reflection mapping any unit vector `v` to any unit vector `w`. -/
private lemma exists_linearIsometryEquiv_map_eq (v w : S2) :
    ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Q v.1 = w.1 := by
  by_cases hvw : v.1 = w.1
  · exact ⟨LinearIsometryEquiv.refl ℝ R3, hvw⟩
  · have hd_ne : v.1 - w.1 ≠ 0 := sub_ne_zero.mpr hvw
    refine ⟨householder (v.1 - w.1) hd_ne, ?_⟩
    change v.1 - ((2 * inner ℝ v.1 (v.1 - w.1)) / ‖v.1 - w.1‖ ^ 2) • (v.1 - w.1) = w.1
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hd_norm : ‖v.1 - w.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne)
    have hdn : ‖v.1 - w.1‖ ^ 2 = 2 * inner ℝ v.1 (v.1 - w.1) := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hv, hw]
      ring
    rw [← hdn, div_self hd_norm, one_smul]
    abel

/-- Rotation in the xy-plane fixing `e2`. -/
private noncomputable def xyRotation (cosθ sinθ : ℝ) (hcs : cosθ ^ 2 + sinθ ^ 2 = 1) :
    R3 ≃ₗᵢ[ℝ] R3 :=
  let toF : R3 → R3 := fun x =>
    WithLp.toLp 2 (fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => cosθ * x 0 - sinθ * x 1
      | ⟨1, _⟩ => sinθ * x 0 + cosθ * x 1
      | ⟨2, _⟩ => x 2)
  let invF : R3 → R3 := fun x =>
    WithLp.toLp 2 (fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => cosθ * x 0 + sinθ * x 1
      | ⟨1, _⟩ => -sinθ * x 0 + cosθ * x 1
      | ⟨2, _⟩ => x 2)
  have hnorm : ∀ x : R3, ‖toF x‖ = ‖x‖ := fun x => by
    have hsq : ‖toF x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, toF]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs
    nlinarith [norm_nonneg (toF x), norm_nonneg x]
  { toFun := toF
    invFun := invF
    map_add' := fun x y => by
      ext i; fin_cases i <;> simp [toF] <;> ring
    map_smul' := fun r x => by
      ext i; fin_cases i <;> simp [toF] <;> ring
    left_inv := fun x => by
      ext i
      fin_cases i
      · change cosθ * (cosθ * x 0 - sinθ * x 1) + sinθ * (sinθ * x 0 + cosθ * x 1) = x 0
        linear_combination x 0 * hcs
      · change -sinθ * (cosθ * x 0 - sinθ * x 1) + cosθ * (sinθ * x 0 + cosθ * x 1) = x 1
        linear_combination x 1 * hcs
      · rfl
    right_inv := fun x => by
      ext i
      fin_cases i
      · change cosθ * (cosθ * x 0 + sinθ * x 1) - sinθ * (-sinθ * x 0 + cosθ * x 1) = x 0
        linear_combination x 0 * hcs
      · change sinθ * (cosθ * x 0 + sinθ * x 1) + cosθ * (-sinθ * x 0 + cosθ * x 1) = x 1
        linear_combination x 1 * hcs
      · rfl
    norm_map' := fun x => hnorm x }

/-- Coordinate equivalence `R3 ≃ᵐ ℝ × (ℝ × ℝ)` sending `v ↦ (v 1, (v 2, v 0))`. -/
private noncomputable def equiv120 : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  let e1 : R3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 1
  let e3 : (Fin 2 → ℝ) ≃ᵐ ℝ × (Fin 1 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 1
  let e4 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e34 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := e3.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e4)
  e1.trans (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e34))

private lemma equiv120_apply (v : R3) : equiv120 v = (v 1, (v 2, v 0)) := rfl

private lemma measurePreserving_equiv120 :
    MeasurePreserving equiv120 (volume : Measure R3) (volume : Measure (ℝ × (ℝ × ℝ))) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  have h3 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
  have h4 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  exact h1.trans (h2.trans ((MeasurePreserving.id volume).prod
    (h3.trans ((MeasurePreserving.id volume).prod h4))))

/-- Coordinate equivalence `R3 ≃ᵐ (ℝ × ℝ) × ℝ` sending `v ↦ ((v 0, v 1), v 2)`. -/
private noncomputable def equiv012 : R3 ≃ᵐ (ℝ × ℝ) × ℝ :=
  let e1 : R3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 2
  let e3 : (Fin 2 → ℝ) ≃ᵐ ℝ × (Fin 1 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e4 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e34 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := e3.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e4)
  e1.trans (e2.trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e34).trans
    (MeasurableEquiv.prodComm)))

private lemma equiv012_apply (v : R3) : equiv012 v = ((v 0, v 1), v 2) := rfl

private lemma measurePreserving_equiv012 :
    MeasurePreserving equiv012 (volume : Measure R3) (volume : Measure ((ℝ × ℝ) × ℝ)) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have h4 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  exact h1.trans (h2.trans (((MeasurePreserving.id volume).prod
    (h3.trans ((MeasurePreserving.id volume).prod h4))).trans Measure.measurePreserving_swap))

/-- Angular measure `{θ ∈ (-π, π) | r ≤ |cos θ|}` has Lebesgue measure `4 * arccos r`. -/
private lemma volume_abs_cos_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    volume {θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ r ≤ |Real.cos θ|} =
      ENNReal.ofReal (4 * Real.arccos r) := by
  set α := Real.arccos r
  have hα0 : 0 ≤ α := Real.arccos_nonneg r
  have hα_lt : α < Real.pi / 2 := by
    rw [Real.arccos_lt_pi_div_two]
    exact hr0
  have hcos_α : Real.cos α = r := Real.cos_arccos (by linarith) hr1
  have hset : {θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ r ≤ |Real.cos θ|} =
      Set.Ioc (-Real.pi) (-Real.pi + α) ∪ Set.Icc (-α) α ∪ Set.Ico (Real.pi - α) Real.pi := by
    ext θ
    simp only [mem_ofPred_eq, mem_union, mem_Ioo, mem_Ioc, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hcos⟩
      by_cases hA : θ ≤ -Real.pi + α
      · exact Or.inl (Or.inl ⟨h1, hA⟩)
      · push Not at hA
        by_cases hB : θ < -α
        · exfalso
          by_cases hhalf : θ ≤ -Real.pi / 2
          · have hlt : Real.cos (θ + Real.pi) < r := by
              rw [← hcos_α]
              exact Real.strictAntiOn_cos ⟨hα0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
            have hge0 : 0 ≤ Real.cos (θ + Real.pi) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
            have hc : Real.cos θ = -Real.cos (θ + Real.pi) := by
              rw [Real.cos_add_pi]; ring
            rw [hc, abs_neg, abs_of_nonneg hge0] at hcos
            linarith
          · push Not at hhalf
            have hlt : Real.cos (-θ) < r := by
              rw [← hcos_α]
              exact Real.strictAntiOn_cos ⟨hα0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
            have hge0 : 0 ≤ Real.cos (-θ) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
            rw [← Real.cos_neg, abs_of_nonneg hge0] at hcos
            linarith
        · push Not at hB
          by_cases hC : θ ≤ α
          · exact Or.inl (Or.inr ⟨hB, hC⟩)
          · push Not at hC
            by_cases hD : Real.pi - α ≤ θ
            · exact Or.inr ⟨hD, h2⟩
            · push Not at hD
              exfalso
              by_cases hhalf : θ ≤ Real.pi / 2
              · have hlt : Real.cos θ < r := by
                  rw [← hcos_α]
                  exact Real.strictAntiOn_cos ⟨hα0, by linarith⟩ ⟨by linarith, by linarith⟩ hC
                have hge0 : 0 ≤ Real.cos θ :=
                  Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
                rw [abs_of_nonneg hge0] at hcos
                linarith
              · push Not at hhalf
                have hlt : Real.cos (Real.pi - θ) < r := by
                  rw [← hcos_α]
                  exact Real.strictAntiOn_cos ⟨hα0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
                have hge0 : 0 ≤ Real.cos (Real.pi - θ) :=
                  Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
                have hc : Real.cos θ = -Real.cos (Real.pi - θ) := by
                  rw [Real.cos_pi_sub]; ring
                rw [hc, abs_neg, abs_of_nonneg hge0] at hcos
                linarith
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · refine ⟨⟨h1, by linarith⟩, ?_⟩
        have hge : r ≤ Real.cos (θ + Real.pi) := by
          rw [← hcos_α]
          exact Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨hα0, by linarith⟩ (by linarith)
        have hc : Real.cos θ = -Real.cos (θ + Real.pi) := by
          rw [Real.cos_add_pi]; ring
        rw [hc, abs_neg, abs_of_nonneg (by linarith)]
        exact hge
      · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        have hge : r ≤ Real.cos |θ| := by
          rw [← hcos_α]
          exact Real.antitoneOn_cos ⟨abs_nonneg θ, by rw [abs_le]; constructor <;> linarith⟩
            ⟨hα0, by linarith⟩ (abs_le.mpr ⟨h1, h2⟩)
        rw [Real.cos_abs] at hge
        rw [abs_of_nonneg (by linarith)]
        exact hge
      · refine ⟨⟨by linarith, h2⟩, ?_⟩
        have hge : r ≤ Real.cos (Real.pi - θ) := by
          rw [← hcos_α]
          exact Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨hα0, by linarith⟩ (by linarith)
        have hc : Real.cos θ = -Real.cos (Real.pi - θ) := by
          rw [Real.cos_pi_sub]; ring
        rw [hc, abs_neg, abs_of_nonneg (by linarith)]
        exact hge
  rw [hset]
  have hd1 : Disjoint (Set.Ioc (-Real.pi) (-Real.pi + α)) (Set.Icc (-α) α) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have hd2 : Disjoint (Set.Ioc (-Real.pi) (-Real.pi + α) ∪ Set.Icc (-α) α)
      (Set.Ico (Real.pi - α) Real.pi) := by
    rw [Set.disjoint_left]
    rintro x (hx1 | hx2) hx3
    · linarith [hx1.2, hx3.1]
    · linarith [hx2.2, hx3.1]
  rw [measure_union hd2 measurableSet_Ico, measure_union hd1 measurableSet_Icc,
    Real.volume_Ioc, Real.volume_Icc, Real.volume_Ico]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

/-- 2D area of the double sector `{q : ℝ × ℝ | q.1^2 + q.2^2 < a^2 ∧ r^2*(q.1^2 + q.2^2) ≤ q.1^2}`. -/
private lemma volume_doubleSector {a r : ℝ} (ha : 0 < a) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    volume {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 ∧ r ^ 2 * (q.1 ^ 2 + q.2 ^ 2) ≤ q.1 ^ 2} =
      ENNReal.ofReal (2 * Real.arccos r * a ^ 2) := by
  let S : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 ∧ r ^ 2 * (q.1 ^ 2 + q.2 ^ 2) ≤ q.1 ^ 2}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2} :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const |>.measurableSet
    have h2 : MeasurableSet {q : ℝ × ℝ | r ^ 2 * (q.1 ^ 2 + q.2 ^ 2) ≤ q.1 ^ 2} :=
      isClosed_le (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
        (continuous_fst.pow 2) |>.measurableSet
    exact h1.inter h2
  rw [← lintegral_indicator_one hS_meas, ← lintegral_comp_polarCoord_symm]
  have hfg : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) =
      (Set.Ioo (0 : ℝ) a).indicator (fun ρ => ENNReal.ofReal ρ) p.1 *
      ({θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ r ≤ |Real.cos θ|}).indicator (fun _ => (1 : ℝ≥0∞)) p.2 := by
    intro p hp
    simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp
    rcases hp with ⟨hp1, hp2⟩
    have hnorm : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq p.2
      linear_combination p.1 ^ 2 * hsc
    have hmem : polarCoord.symm p ∈ S ↔ p.1 < a ∧ r ≤ |Real.cos p.2| := by
      simp only [S, polarCoord_symm_apply, mem_ofPred_eq, hnorm]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by nlinarith [hp1, ha], ?_⟩
        have hcos2 : r ^ 2 ≤ (Real.cos p.2) ^ 2 := by
          have : r ^ 2 * p.1 ^ 2 ≤ (Real.cos p.2) ^ 2 * p.1 ^ 2 := by linarith
          exact le_of_mul_le_mul_right this (pow_pos hp1 2)
        have : r ^ 2 ≤ |Real.cos p.2| ^ 2 := by rwa [sq_abs]
        nlinarith [hr0, abs_nonneg (Real.cos p.2)]
      · rintro ⟨h1, h2⟩
        refine ⟨by nlinarith [hp1, ha], ?_⟩
        have hcos2 : r ^ 2 ≤ (Real.cos p.2) ^ 2 := by
          have : r ^ 2 ≤ |Real.cos p.2| ^ 2 := by nlinarith [hr0, abs_nonneg (Real.cos p.2)]
          rwa [sq_abs] at this
        have : r ^ 2 * p.1 ^ 2 ≤ (Real.cos p.2) ^ 2 * p.1 ^ 2 :=
          mul_le_mul_of_nonneg_right hcos2 (pow_nonneg hp1.le 2)
        linarith
    by_cases h1 : p.1 < a <;> by_cases h2 : r ≤ |Real.cos p.2|
    · have hm : polarCoord.symm p ∈ S := hmem.mpr ⟨h1, h2⟩
      have h1' : p.1 ∈ Set.Ioo (0 : ℝ) a := ⟨hp1, h1⟩
      have h2' : p.2 ∈ {θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ r ≤ |Real.cos θ|} := ⟨hp2, h2⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem h1', Set.indicator_of_mem h2']
      simp
    · have hm : polarCoord.symm p ∉ S := fun h => h2 (hmem.mp h).2
      have h2' : p.2 ∉ {θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ r ≤ |Real.cos θ|} := fun hx => h2 hx.2
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h2']
      simp
    · have hm : polarCoord.symm p ∉ S := fun h => h1 (hmem.mp h).1
      have h1' : p.1 ∉ Set.Ioo (0 : ℝ) a := fun hx => h1 hx.2
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h1']
      simp
    · have hm : polarCoord.symm p ∉ S := fun h => h1 (hmem.mp h).1
      have h1' : p.1 ∉ Set.Ioo (0 : ℝ) a := fun hx => h1 hx.2
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h1']
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hfg]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas1 : Measurable ((Set.Ioo (0 : ℝ) a).indicator (fun ρ : ℝ => ENNReal.ofReal ρ)) :=
    ENNReal.measurable_ofReal.indicator measurableSet_Ioo
  have hA_meas : MeasurableSet {θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ r ≤ |Real.cos θ|} :=
    measurableSet_Ioo.inter (isClosed_le continuous_const (Real.continuous_cos.abs)).measurableSet
  have hmeas2 : Measurable (({θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ r ≤ |Real.cos θ|}).indicator
      (fun _ : ℝ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hA_meas
  rw [lintegral_prod_mul hmeas1.aemeasurable hmeas2.aemeasurable]
  have hrad : ∫⁻ ρ in Set.Ioi (0 : ℝ),
      (Set.Ioo (0 : ℝ) a).indicator (fun x => ENNReal.ofReal x) ρ =
      ENNReal.ofReal (a ^ 2 / 2) := by
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (fun x hx => hx.1)]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le]
      simp [integral_id]
    · exact (continuous_id.intervalIntegrable 0 a).1.mono_set Ioo_subset_Ioc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hx.1.le
  have hang : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ({θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ r ≤ |Real.cos θ|}).indicator
        (fun _ => (1 : ℝ≥0∞)) θ =
      ENNReal.ofReal (4 * Real.arccos r) := by
    rw [lintegral_indicator hA_meas, Measure.restrict_restrict hA_meas,
      Set.inter_eq_left.mpr (fun θ hθ => hθ.1), lintegral_one, Measure.restrict_apply_univ]
    exact volume_abs_cos_ge hr0 hr1
  rw [hrad, hang, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The uniform sphere measure of the conical cap `{u : S2 | r^2 * (u0^2 + u2^2) ≤ u2^2}`. -/
private lemma uniformSphere_cone {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    uniformSphere {u : S2 | r ^ 2 * ((u.1 0) ^ 2 + (u.1 2) ^ 2) ≤ (u.1 2) ^ 2} =
      ENNReal.ofReal ((2 / Real.pi) * Real.arccos r) := by
  let S : Set S2 := {u : S2 | r ^ 2 * ((u.1 0) ^ 2 + (u.1 2) ^ 2) ≤ (u.1 2) ^ 2}
  have hS_meas : MeasurableSet S := by
    refine (isClosed_le ?_ ?_).measurableSet
    · exact continuous_const.mul
        ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).pow 2).add
         (((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).pow 2))
    · exact ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).pow 2
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, toSphere_univ_R3,
    Measure.toSphere_apply' _ hS_meas]
  have hdim : Module.finrank ℝ R3 = 3 := by simp [R3]
  rw [hdim]
  let C : Set R3 := {v : R3 | ‖v‖ < 1 ∧ r ^ 2 * ((v 0) ^ 2 + (v 2) ^ 2) ≤ (v 2) ^ 2}
  have hcone_eq : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' S) = C \ {0} := by
    ext v
    simp only [Set.mem_smul, Set.mem_sdiff, mem_singleton_iff, C, S, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, y, ⟨u, hu, rfl⟩, rfl⟩
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hu1, mul_one]; exact ht1
      · simp only [PiLp.smul_apply, smul_eq_mul]
        have : r ^ 2 * ((t * u.1 0) ^ 2 + (t * u.1 2) ^ 2) =
            t ^ 2 * (r ^ 2 * (u.1 0 ^ 2 + u.1 2 ^ 2)) := by ring
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_left hu (pow_nonneg ht0.le 2)
      · exact smul_ne_zero ht0.ne' (by intro h; rw [h, norm_zero] at hu1; norm_num at hu1)
    · rintro ⟨⟨hv1, hv2⟩, hv0⟩
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : S2 := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv),
          inv_mul_cancel₀ hnv.ne']⟩
      refine ⟨‖v‖, ⟨hnv, hv1⟩, u.1, ⟨u, ?_, rfl⟩, ?_⟩
      · change r ^ 2 * ((‖v‖⁻¹ * v 0) ^ 2 + (‖v‖⁻¹ * v 2) ^ 2) ≤ (‖v‖⁻¹ * v 2) ^ 2
        have : r ^ 2 * ((‖v‖⁻¹ * v 0) ^ 2 + (‖v‖⁻¹ * v 2) ^ 2) =
            (‖v‖⁻¹) ^ 2 * (r ^ 2 * (v 0 ^ 2 + v 2 ^ 2)) := by ring
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_left hv2 (pow_nonneg (inv_nonneg.mpr hnv.le) 2)
      · simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
  rw [hcone_eq, measure_sdiff_null (measure_singleton 0)]
  have hC_vol : volume C = ENNReal.ofReal (8 / 3 * Real.arccos r) := by
    let C' : Set (ℝ × (ℝ × ℝ)) :=
      {p | p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2) < 1 ∧ r ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2) ≤ p.2.1 ^ 2}
    have hC_pre : C = equiv120 ⁻¹' C' := by
      ext v
      simp only [C, C', mem_preimage, mem_ofPred_eq, equiv120_apply]
      have hnorm : ‖v‖ < 1 ↔ (v 1) ^ 2 + ((v 2) ^ 2 + (v 0) ^ 2) < 1 := by
        have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_three]
        constructor
        · intro h; nlinarith [norm_nonneg v, hsq]
        · intro h; nlinarith [norm_nonneg v, hsq]
      rw [hnorm]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    have hC'_meas : MeasurableSet C' := by
      have h1 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2) < 1} :=
        isOpen_lt ((continuous_fst.pow 2).add
          (((continuous_fst.comp continuous_snd).pow 2).add
           ((continuous_snd.comp continuous_snd).pow 2))) continuous_const |>.measurableSet
      have h2 : MeasurableSet {p : ℝ × (ℝ × ℝ) |
          r ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2) ≤ p.2.1 ^ 2} :=
        isClosed_le (continuous_const.mul
          (((continuous_fst.comp continuous_snd).pow 2).add
           ((continuous_snd.comp continuous_snd).pow 2)))
          ((continuous_fst.comp continuous_snd).pow 2) |>.measurableSet
      exact h1.inter h2
    rw [hC_pre, measurePreserving_equiv120.measure_preimage hC'_meas.nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_apply hC'_meas]
    have hslice : ∀ y : ℝ,
        volume (Prod.mk y ⁻¹' C') =
          (Set.Ioo (-1 : ℝ) 1).indicator (fun t => ENNReal.ofReal (2 * Real.arccos r * (1 - t ^ 2))) y := by
      intro y
      by_cases hy : y ∈ Set.Ioo (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hy]
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have ha : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hpos
        have ha2 : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hpos.le
        have hpre : Prod.mk y ⁻¹' C' =
            {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < (Real.sqrt (1 - y ^ 2)) ^ 2 ∧
              r ^ 2 * (q.1 ^ 2 + q.2 ^ 2) ≤ q.1 ^ 2} := by
          ext q
          simp only [C', mem_preimage, mem_ofPred_eq, ha2]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
        rw [hpre, volume_doubleSector ha hr0 hr1, ha2]
      · simp only [Set.indicator_of_notMem hy]
        have hge : 1 ≤ y ^ 2 := by
          simp only [mem_Ioo, not_and_or, not_lt] at hy
          rcases hy with h | h <;> nlinarith
        have hemp : Prod.mk y ⁻¹' C' = ∅ := by
          ext q
          simp only [C', mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨h1, _⟩
          nlinarith [sq_nonneg q.1, sq_nonneg q.2]
        rw [hemp, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ioo]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const (continuous_pow 2 |>.intervalIntegrable _ _)]
      simp only [intervalIntegral.integral_const, smul_eq_mul, integral_pow]
      congr 1
      ring
    · exact ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).intervalIntegrable
        (-1) 1).1.mono_set Ioo_subset_Ioc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have : 0 ≤ Real.arccos r := Real.arccos_nonneg r
      positivity
  rw [hC_vol]
  simp only [Nat.cast_ofNat]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 4 * Real.pi),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The equator `{u : S2 | u.1 2 = 0}` has `uniformSphere`-measure zero. -/
private lemma uniformSphere_equator :
    uniformSphere {u : S2 | u.1 2 = 0} = 0 := by
  let E : Set S2 := {u : S2 | u.1 2 = 0}
  have hE_meas : MeasurableSet E :=
    (isClosed_eq ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val) continuous_const).measurableSet
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' _ hE_meas]
  have hsub : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' E) ⊆ equiv012 ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) := by
    rintro v ⟨t, _, y, ⟨u, hu, rfl⟩, rfl⟩
    simp only [mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and, equiv012_apply,
      PiLp.smul_apply, smul_eq_mul]
    simp [E] at hu
    simp [hu]
  have hzero : volume (equiv012 ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ))) = 0 := by
    rw [measurePreserving_equiv012.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have h0 : volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' E)) = 0 :=
    measure_mono_null hsub hzero
  simp [h0]

/-- Exact slice probability `g(x, y) = (2/π) arccos(√(x² + y²))` for `x² + y² ≤ 1`, else `0`. -/
private noncomputable def diskSliceProb (x y : ℝ) : ℝ :=
  if x ^ 2 + y ^ 2 ≤ 1 then (2 / Real.pi) * Real.arccos (Real.sqrt (x ^ 2 + y ^ 2)) else 0

private lemma diskSliceProb_nonneg (x y : ℝ) : 0 ≤ diskSliceProb x y := by
  unfold diskSliceProb
  split_ifs
  · exact mul_nonneg (by positivity) (Real.arccos_nonneg _)
  · exact le_rfl

private lemma diskSliceProb_le_one (x y : ℝ) : diskSliceProb x y ≤ 1 := by
  unfold diskSliceProb
  split_ifs
  · have h1 : Real.arccos (Real.sqrt (x ^ 2 + y ^ 2)) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)
    have hpi : 0 < Real.pi := Real.pi_pos
    calc
      2 / Real.pi * Real.arccos (Real.sqrt (x ^ 2 + y ^ 2))
        ≤ 2 / Real.pi * (Real.pi / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by field_simp
  · norm_num

private lemma measurable_diskSliceProb : Measurable (fun p : ℝ × ℝ => diskSliceProb p.1 p.2) := by
  unfold diskSliceProb
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  · exact measurable_const.mul (Real.continuous_arccos.measurable.comp
      (Real.continuous_sqrt.measurable.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable))

/-- For any center `c : R3`, `uniformSphere {u | linePierces 0 e2 (c, u)} = ofReal (diskSliceProb (c 0) (c 1))`. -/
private lemma uniformSphere_linePierces_e2 (c : R3) :
    uniformSphere {u : S2 | linePierces 0 e2 (c, u)} =
      ENNReal.ofReal (diskSliceProb (c 0) (c 1)) := by
  by_cases hgt : 1 < (c 0) ^ 2 + (c 1) ^ 2
  · have hnot : ¬ (c 0) ^ 2 + (c 1) ^ 2 ≤ 1 := not_le.mpr hgt
    simp only [diskSliceProb, hnot, ite_false, ENNReal.ofReal_zero]
    have hemp : {u : S2 | linePierces 0 e2 (c, u)} = ∅ := by
      ext u
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨t, _, hnorm⟩
      have hsq : ‖0 + t • e2.1 - c‖ ^ 2 = (c 0) ^ 2 + (c 1) ^ 2 + (t - c 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, zero_add, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          e2, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
        simp
      have : ‖0 + t • e2.1 - c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (0 + t • e2.1 - c)]
      nlinarith [sq_nonneg (t - c 2)]
    rw [hemp, measure_empty]
  · push Not at hgt
    by_cases hzero : (c 0) ^ 2 + (c 1) ^ 2 = 0
    · have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      have huniv : {u : S2 | linePierces 0 e2 (c, u)} = Set.univ := by
        ext u
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        refine ⟨c 2, ?_, ?_⟩
        · have heq : (0 : R3) + c 2 • e2.1 - c = 0 := by
            ext i; fin_cases i
            · simp [e2, hc0]
            · simp [e2, hc1]
            · simp [e2]
          rw [heq, inner_zero_left]
        · have heq : (0 : R3) + c 2 • e2.1 - c = 0 := by
            ext i; fin_cases i
            · simp [e2, hc0]
            · simp [e2, hc1]
            · simp [e2]
          rw [heq, norm_zero]
          norm_num
      have : IsProbabilityMeasure uniformSphere := isProbabilityMeasure_uniformSphere
      rw [huniv, measure_univ]
      rw [diskSliceProb, if_pos hgt, hzero, Real.sqrt_zero, Real.arccos_zero]
      have h1 : 2 / Real.pi * (Real.pi / 2) = 1 := by
        have := Real.pi_ne_zero
        field_simp
      rw [h1, ENNReal.ofReal_one]
    · have hpos : 0 < (c 0) ^ 2 + (c 1) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      set r := Real.sqrt ((c 0) ^ 2 + (c 1) ^ 2)
      have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : r ^ 2 = (c 0) ^ 2 + (c 1) ^ 2 := Real.sq_sqrt hpos.le
      have hr1 : r ≤ 1 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by linarith⟩
      have hcs : (c 0 / r) ^ 2 + (c 1 / r) ^ 2 = 1 := by
        have hrne : r ≠ 0 := hr0.ne'
        field_simp
        linarith [hr2]
      let Q : R3 ≃ₗᵢ[ℝ] R3 := xyRotation (c 0 / r) (c 1 / r) hcs
      let cr : R3 := WithLp.toLp 2 (fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => r
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => 0)
      have hQe2 : Q e2.1 = e2.1 := by
        ext i; fin_cases i
        · change (c 0 / r) * e2.1 0 - (c 1 / r) * e2.1 1 = e2.1 0
          simp [e2]
        · change (c 1 / r) * e2.1 0 + (c 0 / r) * e2.1 1 = e2.1 1
          simp [e2]
        · rfl
      have hQc : Q (cr + c 2 • e2.1) = c := by
        ext i; fin_cases i
        · change (c 0 / r) * (r + c 2 * e2.1 0) - (c 1 / r) * (0 + c 2 * e2.1 1) = c 0
          simp [e2, div_mul_cancel₀ _ hr0.ne']
        · change (c 1 / r) * (r + c 2 * e2.1 0) + (c 0 / r) * (0 + c 2 * e2.1 1) = c 1
          simp [e2, div_mul_cancel₀ _ hr0.ne']
        · change (0 + c 2 * e2.1 2) = c 2
          simp [e2]
      have hQc' : Q cr + c 2 • e2.1 = c := by
        have := hQc
        rw [map_add, map_smul, hQe2] at this
        exact this
      have hpre : sphereAct Q ⁻¹' {u : S2 | linePierces 0 e2 (c, u)} =
          {u : S2 | linePierces 0 e2 (cr, u)} := by
        ext u
        simp only [mem_preimage, mem_ofPred_eq, linePierces, unitDisk]
        constructor
        · rintro ⟨t, hin, hnm⟩
          refine ⟨t - c 2, ?_, ?_⟩
          · have hvec : Q ((0 : R3) + (t - c 2) • e2.1 - cr) = 0 + t • e2.1 - c := by
              rw [zero_add, zero_add, map_sub, map_smul, hQe2, sub_smul]
              calc t • e2.1 - c 2 • e2.1 - Q cr = t • e2.1 - (Q cr + c 2 • e2.1) := by abel
                _ = t • e2.1 - c := by rw [hQc']
            rw [← Q.inner_map_map, hvec]
            exact hin
          · have hvec : Q ((0 : R3) + (t - c 2) • e2.1 - cr) = 0 + t • e2.1 - c := by
              rw [zero_add, zero_add, map_sub, map_smul, hQe2, sub_smul]
              calc t • e2.1 - c 2 • e2.1 - Q cr = t • e2.1 - (Q cr + c 2 • e2.1) := by abel
                _ = t • e2.1 - c := by rw [hQc']
            rw [← Q.norm_map, hvec]
            exact hnm
        · rintro ⟨t, hin, hnm⟩
          refine ⟨t + c 2, ?_, ?_⟩
          · have hvec : Q ((0 : R3) + t • e2.1 - cr) = 0 + (t + c 2) • e2.1 - c := by
              rw [zero_add, zero_add, map_sub, map_smul, hQe2, add_smul]
              calc t • e2.1 - Q cr = t • e2.1 + c 2 • e2.1 - (Q cr + c 2 • e2.1) := by abel
                _ = t • e2.1 + c 2 • e2.1 - c := by rw [hQc']
            change inner ℝ (0 + (t + c 2) • e2.1 - c) (Q u.1) = 0
            rw [← hvec, Q.inner_map_map]
            exact hin
          · have hvec : Q ((0 : R3) + t • e2.1 - cr) = 0 + (t + c 2) • e2.1 - c := by
              rw [zero_add, zero_add, map_sub, map_smul, hQe2, add_smul]
              calc t • e2.1 - Q cr = t • e2.1 + c 2 • e2.1 - (Q cr + c 2 • e2.1) := by abel
                _ = t • e2.1 + c 2 • e2.1 - c := by rw [hQc']
            rw [← hvec, Q.norm_map]
            exact hnm
      have hrot : uniformSphere {u : S2 | linePierces 0 e2 (c, u)} =
          uniformSphere {u : S2 | linePierces 0 e2 (cr, u)} := by
        rw [← hpre]
        have hmap := (measurePreserving_sphereAct Q).map_eq
        let f : S2 ≃ᵐ S2 :=
          { toFun := sphereAct Q
            invFun := sphereAct Q.symm
            left_inv := fun u => by ext; simp [sphereAct]
            right_inv := fun u => by ext; simp [sphereAct]
            measurable_toFun := (continuous_sphereAct Q).measurable
            measurable_invFun := (continuous_sphereAct Q.symm).measurable }
        calc
          uniformSphere {u : S2 | linePierces 0 e2 (c, u)}
            = Measure.map f uniformSphere {u : S2 | linePierces 0 e2 (c, u)} := by
                change _ = Measure.map (sphereAct Q) uniformSphere _
                rw [hmap]
          _ = uniformSphere (f ⁻¹' {u : S2 | linePierces 0 e2 (c, u)}) :=
                f.measurableEmbedding.map_apply _ _
          _ = uniformSphere (sphereAct Q ⁻¹' {u : S2 | linePierces 0 e2 (c, u)}) := rfl
      rw [hrot]
      let S_cone : Set S2 := {u : S2 | r ^ 2 * ((u.1 0) ^ 2 + (u.1 2) ^ 2) ≤ (u.1 2) ^ 2}
      have hae : ({u : S2 | linePierces 0 e2 (cr, u)} : Set S2) =ᵐ[uniformSphere] S_cone := by
        have heq_zero : ∀ᵐ u : S2 ∂uniformSphere, u.1 2 ≠ 0 := by
          rw [ae_iff]
          simpa using uniformSphere_equator
        filter_upwards [heq_zero] with u hu2
        simp only [eq_iff_iff, mem_ofPred_eq, S_cone, linePierces, unitDisk]
        have hinner : ∀ t : ℝ, inner ℝ ((0 : R3) + t • e2.1 - cr) u.1 = t * u.1 2 - r * u.1 0 := by
          intro t
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, Fin.sum_univ_three, star_trivial, zero_add, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul, e2, cr, PiLp.single_apply]
          simp
          ring
        have hnorm2 : ∀ t : ℝ, ‖(0 : R3) + t • e2.1 - cr‖ ^ 2 = r ^ 2 + t ^ 2 := by
          intro t
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, zero_add, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            e2, cr, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
          simp
        constructor
        · rintro ⟨t, hin, hnm⟩
          rw [hinner] at hin
          have ht : t = r * u.1 0 / u.1 2 := by
            field_simp [hu2]
            linarith
          have hsq : r ^ 2 + t ^ 2 ≤ 1 := by
            rw [← hnorm2]
            nlinarith [norm_nonneg ((0 : R3) + t • e2.1 - cr)]
          rw [ht] at hsq
          have hu2_pos : 0 < (u.1 2) ^ 2 := sq_pos_of_ne_zero hu2
          have hmul := mul_le_mul_of_nonneg_right hsq hu2_pos.le
          have hlhs : (r ^ 2 + (r * u.1 0 / u.1 2) ^ 2) * (u.1 2) ^ 2 =
              r ^ 2 * ((u.1 0) ^ 2 + (u.1 2) ^ 2) := by
            field_simp [hu2]
            ring
          change r ^ 2 * ((u.1 0) ^ 2 + (u.1 2) ^ 2) ≤ (u.1 2) ^ 2
          linarith
        · intro hcone
          refine ⟨r * u.1 0 / u.1 2, ?_, ?_⟩
          · rw [hinner]
            field_simp [hu2]
            ring
          · have hsq : ‖(0 : R3) + (r * u.1 0 / u.1 2) • e2.1 - cr‖ ^ 2 ≤ 1 := by
              rw [hnorm2]
              have hu2_pos : 0 < (u.1 2) ^ 2 := sq_pos_of_ne_zero hu2
              have hlhs : r ^ 2 + (r * u.1 0 / u.1 2) ^ 2 =
                  r ^ 2 * ((u.1 0) ^ 2 + (u.1 2) ^ 2) / (u.1 2) ^ 2 := by
                field_simp [hu2]
                ring
              rw [hlhs, div_le_one hu2_pos]
              exact hcone
            nlinarith [norm_nonneg ((0 : R3) + (r * u.1 0 / u.1 2) • e2.1 - cr)]
      rw [measure_congr hae, uniformSphere_cone hr0 hr1]
      simp only [diskSliceProb, hgt, ite_true, r]

/-- Measurability of `{d : R3 × S2 | linePierces a v d}` (it is an F_σ set, in fact closed!). -/
private lemma measurableSet_linePierces (a : R3) (v : S2) :
    MeasurableSet {d : R3 × S2 | linePierces a v d} := by
  have hunion : {d : R3 × S2 | linePierces a v d} =
      ⋃ M : ℕ, {d : R3 × S2 | ∃ t ∈ Set.Icc (-(M : ℝ)) (M : ℝ), a + t • v.1 ∈ unitDisk d.1 d.2} := by
    ext d
    simp only [mem_ofPred_eq, mem_iUnion, mem_Icc, linePierces]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨M, hM⟩ := exists_nat_ge |t|
      exact ⟨M, t, abs_le.mp hM, ht⟩
    · rintro ⟨M, t, _, ht⟩
      exact ⟨t, ht⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun M => ?_
  let K : Set ℝ := Set.Icc (-(M : ℝ)) (M : ℝ)
  have hK : IsCompact K := isCompact_Icc
  let Z : Set ((R3 × S2) × ℝ) :=
    {p | p.2 ∈ K ∧ inner ℝ (a + p.2 • v.1 - p.1.1) p.1.2.1 = 0 ∧ ‖a + p.2 • v.1 - p.1.1‖ ≤ 1}
  have hZ_closed : IsClosed Z := by
    have hc1 : Continuous (fun p : (R3 × S2) × ℝ => a + p.2 • v.1 - p.1.1) :=
      (continuous_const.add (continuous_snd.smul continuous_const)).sub
        (continuous_fst.comp continuous_fst)
    have hc2 : Continuous (fun p : (R3 × S2) × ℝ => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    exact (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_eq (hc1.inner hc2) continuous_const).inter
       (isClosed_le hc1.norm continuous_const))
  have himg : {d : R3 × S2 | ∃ t ∈ K, a + t • v.1 ∈ unitDisk d.1 d.2} = Prod.fst '' Z := by
    ext d
    simp [Z, unitDisk]
  rw [himg]
  have hclosed : IsClosed (Prod.fst '' Z) := by
    -- Closed map along compact fiber K:
    have hK_univ : Z ⊆ Set.univ ×ˢ K := fun p hp => ⟨mem_univ _, hp.1⟩
    let Z' : Set ((R3 × S2) × K) := {p | (p.1, p.2.1) ∈ Z}
    have hZ'_closed : IsClosed Z' :=
      hZ_closed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hproj : Prod.fst '' Z = Prod.fst '' Z' := by
      ext d
      simp only [mem_image, Z']
      constructor
      · rintro ⟨⟨d', t⟩, hdt, rfl⟩; exact ⟨⟨d', ⟨t, hdt.1⟩⟩, hdt, rfl⟩
      · rintro ⟨⟨d', ⟨t, _⟩⟩, hdt, rfl⟩; exact ⟨⟨d', t⟩, hdt, rfl⟩
    rw [hproj]
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact isClosedMap_fst_of_compactSpace _ hZ'_closed
  exact hclosed.measurableSet

/-- Exact piercing probability for the z-axis `L₀ = line 0 e2`. -/
private lemma diskMeasure_linePierces_e2 {R : ℝ} (hR : 1 < R) :
    diskMeasure R {d : R3 × S2 | linePierces 0 e2 d} = ENNReal.ofReal (limitingRate R) := by
  have hR0 : 0 < R := by linarith
  have : IsProbabilityMeasure (uniformBall R) := isProbabilityMeasure_uniformBall hR0
  have : IsProbabilityMeasure uniformSphere := isProbabilityMeasure_uniformSphere
  rw [diskMeasure, Measure.prod_apply (measurableSet_linePierces 0 e2)]
  simp_rw [show ∀ c : R3, Prod.mk c ⁻¹' {d : R3 × S2 | linePierces 0 e2 d} =
      {u : S2 | linePierces 0 e2 (c, u)} by intro c; rfl]
  simp_rw [uniformSphere_linePierces_e2]
  rw [uniformBall, lintegral_smul_measure, smul_eq_mul, volume_closedBall_R3 hR0.le]
  have hint_ball :
      ∫⁻ c in Metric.closedBall (0 : R3) R, ENNReal.ofReal (diskSliceProb (c 0) (c 1)) =
      ENNReal.ofReal (8 * ∫ r in (0 : ℝ)..1, r * Real.sqrt (R ^ 2 - r ^ 2) * Real.arccos r) := by
    let B' : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 ≤ R ^ 2}
    have hB_pre : Metric.closedBall (0 : R3) R = equiv012 ⁻¹' B' := by
      ext c
      simp only [mem_closedBall_zero_iff, mem_preimage, mem_ofPred_eq, B', equiv012_apply]
      have hsq : ‖c‖ ^ 2 = (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
      constructor
      · intro h; nlinarith [norm_nonneg c, hsq]
      · intro h; nlinarith [norm_nonneg c, hsq, hR0]
    have hB'_meas : MeasurableSet B' :=
      (isClosed_le (((continuous_fst.comp continuous_fst).pow 2).add
        ((continuous_snd.comp continuous_fst).pow 2) |>.add (continuous_snd.pow 2))
        continuous_const).measurableSet
    rw [← lintegral_indicator measurableSet_closedBall, hB_pre]
    have hcomp : ∀ c : R3,
        (equiv012 ⁻¹' B').indicator (fun x : R3 => ENNReal.ofReal (diskSliceProb (x 0) (x 1))) c =
        B'.indicator (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diskSliceProb p.1.1 p.1.2)) (equiv012 c) := by
      intro c
      by_cases hc : equiv012 c ∈ B'
      · have hc' : c ∈ equiv012 ⁻¹' B' := hc
        rw [Set.indicator_of_mem hc', Set.indicator_of_mem hc]
        rfl
      · have hc' : c ∉ equiv012 ⁻¹' B' := hc
        rw [Set.indicator_of_notMem hc', Set.indicator_of_notMem hc]
    simp_rw [hcomp]
    rw [measurePreserving_equiv012.lintegral_comp_emb equiv012.measurableEmbedding]
    have hmeas_ind : Measurable (B'.indicator
        (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diskSliceProb p.1.1 p.1.2))) :=
      (ENNReal.measurable_ofReal.comp (measurable_diskSliceProb.comp measurable_fst)).indicator hB'_meas
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_ind.aemeasurable]
    have hinner : ∀ q : ℝ × ℝ,
        ∫⁻ z : ℝ, B'.indicator (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diskSliceProb p.1.1 p.1.2)) (q, z) =
        ENNReal.ofReal (diskSliceProb q.1 q.2 * (2 * Real.sqrt (R ^ 2 - (q.1 ^ 2 + q.2 ^ 2)))) := by
      intro q
      by_cases hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1
      · have hpos : 0 < R ^ 2 - (q.1 ^ 2 + q.2 ^ 2) := by nlinarith
        set s := Real.sqrt (R ^ 2 - (q.1 ^ 2 + q.2 ^ 2))
        have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
        have hs2 : s ^ 2 = R ^ 2 - (q.1 ^ 2 + q.2 ^ 2) := Real.sq_sqrt hpos.le
        have hslice : ∀ z : ℝ,
            B'.indicator (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diskSliceProb p.1.1 p.1.2)) (q, z) =
            (Set.Icc (-s) s).indicator (fun _ => ENNReal.ofReal (diskSliceProb q.1 q.2)) z := by
          intro z
          have hmem : (q, z) ∈ B' ↔ z ∈ Set.Icc (-s) s := by
            simp only [B', mem_ofPred_eq, mem_Icc]
            constructor
            · intro hz
              have : z ^ 2 ≤ s ^ 2 := by linarith
              constructor <;> nlinarith [hs0]
            · rintro ⟨hz1, hz2⟩
              have : z ^ 2 ≤ s ^ 2 := by nlinarith [hs0]
              linarith
          by_cases hz : z ∈ Set.Icc (-s) s
          · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem (fun h => hz (hmem.mp h)), Set.indicator_of_notMem hz]
        simp_rw [hslice]
        rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Icc, ← ENNReal.ofReal_mul (diskSliceProb_nonneg q.1 q.2)]
        congr 1
        ring
      · have h0 : diskSliceProb q.1 q.2 = 0 := by simp [diskSliceProb, hq]
        have hzero_fn : ∀ z : ℝ,
            B'.indicator (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diskSliceProb p.1.1 p.1.2)) (q, z) = 0 := by
          intro z
          by_cases hqz : (q, z) ∈ B'
          · rw [Set.indicator_of_mem hqz]; simp [h0]
          · rw [Set.indicator_of_notMem hqz]
        simp_rw [hzero_fn, h0, zero_mul, ENNReal.ofReal_zero, lintegral_zero]
    simp_rw [hinner]
    rw [← lintegral_comp_polarCoord_symm]
    have hfg : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 •
          ENNReal.ofReal (diskSliceProb (polarCoord.symm p).1 (polarCoord.symm p).2 *
            (2 * Real.sqrt (R ^ 2 - ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)))) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun ρ => ENNReal.ofReal (ρ * ((2 / Real.pi) * Real.arccos ρ * (2 * Real.sqrt (R ^ 2 - ρ ^ 2))))) p.1 *
        (1 : ℝ≥0∞) := by
      intro p hp
      simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp
      rcases hp with ⟨hp1, hp2⟩
      have hnorm : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        have hsc := Real.cos_sq_add_sin_sq p.2
        linear_combination p.1 ^ 2 * hsc
      simp only [polarCoord_symm_apply, hnorm, smul_eq_mul, mul_one]
      by_cases hlt : p.1 < 1
      · have hle : p.1 ^ 2 ≤ 1 := by nlinarith [hp1]
        have hp_mem : p.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp1, hlt⟩
        rw [Set.indicator_of_mem hp_mem]
        rw [diskSliceProb, hnorm, if_pos hle, Real.sqrt_sq hp1.le, ← ENNReal.ofReal_mul hp1.le]
      · by_cases heq : p.1 = 1
        · have hp_not : p.1 ∉ Set.Ioo (0 : ℝ) 1 := fun hx => hlt hx.2
          rw [Set.indicator_of_notMem hp_not, diskSliceProb, hnorm, heq]
          simp
        · have hnot : ¬ p.1 ^ 2 ≤ 1 := by
            have : 1 < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            nlinarith
          have hp_not : p.1 ∉ Set.Ioo (0 : ℝ) 1 := fun hx => hlt hx.2
          rw [Set.indicator_of_notMem hp_not, diskSliceProb, hnorm, if_neg hnot]
          simp
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hfg]
    have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas1 : Measurable ((Set.Ioo (0 : ℝ) 1).indicator
        (fun ρ => ENNReal.ofReal (ρ * ((2 / Real.pi) * Real.arccos ρ * (2 * Real.sqrt (R ^ 2 - ρ ^ 2)))))) := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine ENNReal.measurable_ofReal.comp ?_
      exact measurable_id.mul ((measurable_const.mul Real.continuous_arccos.measurable).mul
        (measurable_const.mul (Real.continuous_sqrt.measurable.comp
          (measurable_const.sub (measurable_id.pow_const 2)))))
    rw [lintegral_prod_mul hmeas1.aemeasurable measurable_const.aemeasurable]
    rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (fun x hx => hx.1)]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hfactor : ∀ ρ : ℝ,
          ρ * (2 / Real.pi * Real.arccos ρ * (2 * Real.sqrt (R ^ 2 - ρ ^ 2))) =
          (4 / Real.pi) * (ρ * Real.sqrt (R ^ 2 - ρ ^ 2) * Real.arccos ρ) := by
        intro ρ; ring
      simp_rw [hfactor]
      rw [intervalIntegral.integral_const_mul]
      have hint_nonneg : 0 ≤ ∫ r in (0 : ℝ)..1, r * Real.sqrt (R ^ 2 - r ^ 2) * Real.arccos r := by
        apply intervalIntegral.integral_nonneg (by norm_num)
        intro r hr
        have h0 : 0 ≤ r := hr.1
        have h1 : 0 ≤ Real.sqrt (R ^ 2 - r ^ 2) := Real.sqrt_nonneg _
        have h2 : 0 ≤ Real.arccos r := Real.arccos_nonneg r
        positivity
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / Real.pi * ∫ r in (0 : ℝ)..1, r * Real.sqrt (R ^ 2 - r ^ 2) * Real.arccos r)]
      congr 1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    · refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioo_subset_Icc_self
      exact continuousOn_id.mul ((continuousOn_const.mul Real.continuous_arccos.continuousOn).mul
        (continuousOn_const.mul (ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_pow 2)))))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have h1 : 0 ≤ Real.arccos ρ := Real.arccos_nonneg ρ
      have h2 : 0 ≤ Real.sqrt (R ^ 2 - ρ ^ 2) := Real.sqrt_nonneg _
      have h3 : 0 ≤ ρ := hρ.1.le
      positivity
  rw [hint_ball]
  have hvol_pos : 0 < 4 / 3 * Real.pi * R ^ 3 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hR0 3)
  rw [← ENNReal.ofReal_inv_of_pos hvol_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le)]
  congr 1
  unfold limitingRate
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hRne : R ≠ 0 := hR0.ne'
  field_simp
  ring

-- ============================================================================
-- Section 4: Optimality of lines through the origin
-- ============================================================================

/-- 1D layer cake identity for `y ∈ [0, 1]`. -/
private lemma ofReal_eq_lintegral_Ioo {y : ℝ} (hy1 : y ≤ 1) :
    ENNReal.ofReal y = ∫⁻ s in Set.Ioo (0 : ℝ) 1, if s < y then (1 : ℝ≥0∞) else 0 := by
  have hset : {s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧ s < y} = Set.Ioo (0 : ℝ) y := by
    ext s
    simp only [mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_lt_of_le h2 hy1⟩, h2⟩
  have hfn : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (if s < y then (1 : ℝ≥0∞) else 0) = (Set.Ioo (0 : ℝ) y).indicator (fun _ => (1 : ℝ≥0∞)) s := by
    intro s hs
    by_cases hsy : s < y
    · have hmem : s ∈ Set.Ioo (0 : ℝ) y := ⟨hs.1, hsy⟩
      rw [if_pos hsy, Set.indicator_of_mem hmem]
    · have hnmem : s ∉ Set.Ioo (0 : ℝ) y := fun h => hsy h.2
      rw [if_neg hsy, Set.indicator_of_notMem hnmem]
  rw [setLIntegral_congr_fun measurableSet_Ioo hfn, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hy1),
    lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]

/-- 2D radial decreasing rearrangement inequality for `diskSliceProb` on a disk of radius `b`. -/
private lemma lintegral_diskSliceProb_shift_le (d₁ d₂ b : ℝ) (hb : 0 ≤ b) :
    ∫⁻ p in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ b ^ 2},
        ENNReal.ofReal (diskSliceProb (p.1 - d₁) (p.2 - d₂)) ≤
      ∫⁻ p in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ b ^ 2},
        ENNReal.ofReal (diskSliceProb p.1 p.2) := by
  let B : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ b ^ 2}
  have hB_meas : MeasurableSet B :=
    (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hrewrite : ∀ (u₁ u₂ : ℝ),
      ∫⁻ p in B, ENNReal.ofReal (diskSliceProb (p.1 - u₁) (p.2 - u₂)) =
      ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        volume ({q : ℝ × ℝ | (q.1 - u₁) ^ 2 + (q.2 - u₂) ^ 2 < (Real.cos (Real.pi / 2 * s)) ^ 2} ∩ B) := by
    intro u₁ u₂
    have hlc : ∀ p : ℝ × ℝ,
        ENNReal.ofReal (diskSliceProb (p.1 - u₁) (p.2 - u₂)) =
        ∫⁻ s in Set.Ioo (0 : ℝ) 1,
          if s < diskSliceProb (p.1 - u₁) (p.2 - u₂) then (1 : ℝ≥0∞) else 0 := fun p =>
      ofReal_eq_lintegral_Ioo (diskSliceProb_le_one _ _)
    simp_rw [hlc]
    have hmeas_F : Measurable (fun x : (ℝ × ℝ) × ℝ =>
        if x.2 < diskSliceProb (x.1.1 - u₁) (x.1.2 - u₂) then (1 : ℝ≥0∞) else 0) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      refine measurableSet_lt measurable_snd ?_
      exact measurable_diskSliceProb.comp
        (((measurable_fst.comp measurable_fst).sub measurable_const).prodMk
         ((measurable_snd.comp measurable_fst).sub measurable_const))
    rw [lintegral_lintegral_swap hmeas_F.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hcs_pos : 0 < Real.cos (Real.pi / 2 * s) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
    have hcs_le : Real.cos (Real.pi / 2 * s) ≤ 1 := Real.cos_le_one _
    have hiff : ∀ p : ℝ × ℝ,
        s < diskSliceProb (p.1 - u₁) (p.2 - u₂) ↔
        (p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2 < (Real.cos (Real.pi / 2 * s)) ^ 2 := by
      intro p
      unfold diskSliceProb
      by_cases hle : (p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2 ≤ 1
      · simp only [hle, ite_true]
        have hlt_iff : s < 2 / Real.pi * Real.arccos (Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2)) ↔
            Real.pi / 2 * s < Real.arccos (Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2)) := by
          have hpi : 0 < Real.pi := Real.pi_pos
          constructor <;> intro h
          · have := mul_lt_mul_of_pos_left h (by positivity : 0 < Real.pi / 2)
            have heq : Real.pi / 2 * (2 / Real.pi * Real.arccos (Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2))) =
                Real.arccos (Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2)) := by field_simp
            linarith
          · have := mul_lt_mul_of_pos_left h (by positivity : 0 < 2 / Real.pi)
            have heq : 2 / Real.pi * (Real.pi / 2 * s) = s := by field_simp
            linarith
        rw [hlt_iff]
        have hsq_nonneg : 0 ≤ Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2) := Real.sqrt_nonneg _
        have hsq_le1 : Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
        have hcos_eq : Real.cos (Real.arccos (Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2))) =
            Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2) :=
          Real.cos_arccos (by linarith) hsq_le1
        have harc_mem : Real.arccos (Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2)) ∈ Set.Icc 0 Real.pi :=
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hs_mem : Real.pi / 2 * s ∈ Set.Icc 0 Real.pi :=
          ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
        constructor
        · intro hlt
          have hcos_lt : Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2) < Real.cos (Real.pi / 2 * s) := by
            rw [← hcos_eq]
            exact Real.strictAntiOn_cos hs_mem harc_mem hlt
          have := Real.sq_sqrt (by positivity : 0 ≤ (p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2)
          nlinarith
        · intro hsq_lt
          have hsqrt_lt : Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2) < Real.cos (Real.pi / 2 * s) := by
            rw [Real.sqrt_lt' hcs_pos]
            exact hsq_lt
          by_contra hnot
          push Not at hnot
          have hcos_le' : Real.cos (Real.pi / 2 * s) ≤ Real.sqrt ((p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2) := by
            rw [← hcos_eq]
            exact Real.antitoneOn_cos harc_mem hs_mem hnot
          linarith
      · simp only [hle, ite_false]
        have h1 : ¬ s < 0 := not_lt.mpr hs.1.le
        have h2 : ¬ (p.1 - u₁) ^ 2 + (p.2 - u₂) ^ 2 < (Real.cos (Real.pi / 2 * s)) ^ 2 := by
          push Not at hle ⊢
          nlinarith
        simp [h1, h2]
    let A : Set (ℝ × ℝ) := {q | (q.1 - u₁) ^ 2 + (q.2 - u₂) ^ 2 < (Real.cos (Real.pi / 2 * s)) ^ 2}
    have hA_meas : MeasurableSet A :=
      (isOpen_lt (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)) continuous_const).measurableSet
    have hind : ∀ p : ℝ × ℝ,
        (if s < diskSliceProb (p.1 - u₁) (p.2 - u₂) then (1 : ℝ≥0∞) else 0) =
        A.indicator (fun _ => (1 : ℝ≥0∞)) p := by
      intro p
      by_cases hp : p ∈ A
      · rw [if_pos ((hiff p).mpr hp), Set.indicator_of_mem hp]
      · rw [if_neg (fun h => hp ((hiff p).mp h)), Set.indicator_of_notMem hp]
    simp_rw [hind]
    rw [lintegral_indicator hA_meas, lintegral_one, Measure.restrict_apply_univ,
      Measure.restrict_apply hA_meas]
  have h0 : ∫⁻ p in B, ENNReal.ofReal (diskSliceProb p.1 p.2) =
      ∫⁻ p in B, ENNReal.ofReal (diskSliceProb (p.1 - 0) (p.2 - 0)) := by
    simp
  rw [hrewrite d₁ d₂, h0, hrewrite 0 0]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  set a := Real.cos (Real.pi / 2 * s)
  have ha0 : 0 < a :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
  let A_shift : Set (ℝ × ℝ) := {q | (q.1 - d₁) ^ 2 + (q.2 - d₂) ^ 2 < a ^ 2}
  let A_zero : Set (ℝ × ℝ) := {q | (q.1 - 0) ^ 2 + (q.2 - 0) ^ 2 < a ^ 2}
  have hvol_eq : volume A_shift = volume A_zero := by
    have hpre : A_shift = (fun q : ℝ × ℝ => q + (-(d₁, d₂))) ⁻¹' A_zero := by
      ext q
      simp [A_shift, A_zero, sub_eq_add_neg]
    rw [hpre]
    exact measure_preimage_add_right volume _ _
  rcases le_or_gt a b with hab | hba
  · have hsub : A_zero ⊆ B := by
      intro q hq
      simp only [A_zero, B, mem_ofPred_eq, sub_zero] at hq ⊢
      nlinarith
    calc
      volume (A_shift ∩ B) ≤ volume A_shift := measure_mono inter_subset_left
      _ = volume A_zero := hvol_eq
      _ = volume (A_zero ∩ B) := by rw [Set.inter_eq_left.mpr hsub]
  · have hsub : B ⊆ A_zero := by
      intro q hq
      simp only [A_zero, B, mem_ofPred_eq, sub_zero] at hq ⊢
      nlinarith
    calc
      volume (A_shift ∩ B) ≤ volume B := measure_mono inter_subset_right
      _ = volume (A_zero ∩ B) := by rw [Set.inter_eq_right.mpr hsub]

/-- Every line `(a, v)` pierces a random disk with probability at most `limitingRate R`. -/
private lemma diskMeasure_linePierces_le {R : ℝ} (hR : 1 < R) (a : R3) (v : S2) :
    diskMeasure R {d : R3 × S2 | linePierces a v d} ≤ ENNReal.ofReal (limitingRate R) := by
  have hR0 : 0 < R := by linarith
  have : IsProbabilityMeasure (uniformBall R) := isProbabilityMeasure_uniformBall hR0
  have : IsProbabilityMeasure uniformSphere := isProbabilityMeasure_uniformSphere
  obtain ⟨Q, hQv⟩ := exists_linearIsometryEquiv_map_eq v e2
  have hrot : diskMeasure R {d : R3 × S2 | linePierces a v d} =
      diskMeasure R {d : R3 × S2 | linePierces (Q a) e2 d} := by
    have hpre : Prod.map Q (sphereAct Q) ⁻¹' {d : R3 × S2 | linePierces (Q a) e2 d} =
        {d : R3 × S2 | linePierces a v d} := by
      ext ⟨c, u⟩
      simp only [mem_preimage, Prod.map_apply, mem_ofPred_eq, linePierces, unitDisk]
      constructor
      · rintro ⟨t, hin, hnm⟩
        refine ⟨t, ?_, ?_⟩
        · have hvec : Q (a + t • v.1 - c) = Q a + t • e2.1 - Q c := by
            rw [map_sub, map_add, map_smul, hQv]
          rw [← Q.inner_map_map, hvec]
          exact hin
        · have hvec : Q (a + t • v.1 - c) = Q a + t • e2.1 - Q c := by
            rw [map_sub, map_add, map_smul, hQv]
          rw [← Q.norm_map, hvec]
          exact hnm
      · rintro ⟨t, hin, hnm⟩
        refine ⟨t, ?_, ?_⟩
        · have hvec : Q (a + t • v.1 - c) = Q a + t • e2.1 - Q c := by
            rw [map_sub, map_add, map_smul, hQv]
          change inner ℝ (Q a + t • e2.1 - Q c) (Q u.1) = 0
          rw [← hvec, Q.inner_map_map]
          exact hin
        · have hvec : Q (a + t • v.1 - c) = Q a + t • e2.1 - Q c := by
            rw [map_sub, map_add, map_smul, hQv]
          rw [← hvec, Q.norm_map]
          exact hnm
    rw [← hpre]
    exact ((measurePreserving_diskMeasure hR0 Q).measure_preimage
      (measurableSet_linePierces (Q a) e2).nullMeasurableSet)
  rw [hrot, ← diskMeasure_linePierces_e2 hR]
  set a' := Q a
  rw [diskMeasure, Measure.prod_apply (measurableSet_linePierces a' e2),
    Measure.prod_apply (measurableSet_linePierces 0 e2)]
  have hshift : ∀ c : R3,
      uniformSphere (Prod.mk c ⁻¹' {d : R3 × S2 | linePierces a' e2 d}) =
      ENNReal.ofReal (diskSliceProb (c 0 - a' 0) (c 1 - a' 1)) := by
    intro c
    have hset : Prod.mk c ⁻¹' {d : R3 × S2 | linePierces a' e2 d} =
        {u : S2 | linePierces 0 e2 (c - a', u)} := by
      ext u
      simp only [mem_preimage, mem_ofPred_eq, linePierces, unitDisk]
      have hvec : ∀ t : ℝ, a' + t • e2.1 - c = 0 + t • e2.1 - (c - a') := fun t => by abel
      simp_rw [hvec]
    rw [hset, uniformSphere_linePierces_e2 (c - a')]
    rfl
  have hzero : ∀ c : R3,
      uniformSphere (Prod.mk c ⁻¹' {d : R3 × S2 | linePierces 0 e2 d}) =
      ENNReal.ofReal (diskSliceProb (c 0) (c 1)) := fun c =>
    uniformSphere_linePierces_e2 c
  simp_rw [hshift, hzero]
  rw [uniformBall, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  suffices h : ∫⁻ c in Metric.closedBall (0 : R3) R, ENNReal.ofReal (diskSliceProb (c 0 - a' 0) (c 1 - a' 1)) ≤
      ∫⁻ c in Metric.closedBall (0 : R3) R, ENNReal.ofReal (diskSliceProb (c 0) (c 1)) from
    mul_le_mul' le_rfl h
  let B' : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 ≤ R ^ 2}
  have hB_pre : Metric.closedBall (0 : R3) R = equiv012 ⁻¹' B' := by
    ext c
    simp only [mem_closedBall_zero_iff, mem_preimage, mem_ofPred_eq, B', equiv012_apply]
    have hsq : ‖c‖ ^ 2 = (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    constructor
    · intro h; nlinarith [norm_nonneg c, hsq]
    · intro h; nlinarith [norm_nonneg c, hsq, hR0]
  have hB'_meas : MeasurableSet B' :=
    (isClosed_le (((continuous_fst.comp continuous_fst).pow 2).add
      ((continuous_snd.comp continuous_fst).pow 2) |>.add (continuous_snd.pow 2))
      continuous_const).measurableSet
  have hconv : ∀ (u₁ u₂ : ℝ),
      ∫⁻ c in Metric.closedBall (0 : R3) R, ENNReal.ofReal (diskSliceProb (c 0 - u₁) (c 1 - u₂)) =
      ∫⁻ z : ℝ, ∫⁻ q in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 - z ^ 2},
        ENNReal.ofReal (diskSliceProb (q.1 - u₁) (q.2 - u₂)) := by
    intro u₁ u₂
    rw [← lintegral_indicator measurableSet_closedBall, hB_pre]
    have hcomp : ∀ c : R3,
        (equiv012 ⁻¹' B').indicator
          (fun x : R3 => ENNReal.ofReal (diskSliceProb (x 0 - u₁) (x 1 - u₂))) c =
        B'.indicator
          (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diskSliceProb (p.1.1 - u₁) (p.1.2 - u₂)))
          (equiv012 c) := by
      intro c
      by_cases hc : equiv012 c ∈ B'
      · have hc' : c ∈ equiv012 ⁻¹' B' := hc
        rw [Set.indicator_of_mem hc', Set.indicator_of_mem hc]
        rfl
      · have hc' : c ∉ equiv012 ⁻¹' B' := hc
        rw [Set.indicator_of_notMem hc', Set.indicator_of_notMem hc]
    simp_rw [hcomp]
    rw [measurePreserving_equiv012.lintegral_comp_emb equiv012.measurableEmbedding]
    have hmeas_ind : Measurable (B'.indicator
        (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diskSliceProb (p.1.1 - u₁) (p.1.2 - u₂)))) :=
      (ENNReal.measurable_ofReal.comp (measurable_diskSliceProb.comp
        (((measurable_fst.comp measurable_fst).sub measurable_const).prodMk
         ((measurable_snd.comp measurable_fst).sub measurable_const)))).indicator hB'_meas
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_ind.aemeasurable]
    refine lintegral_congr fun z => ?_
    let S_z : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 - z ^ 2}
    have hslice : ∀ q : ℝ × ℝ,
        B'.indicator (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diskSliceProb (p.1.1 - u₁) (p.1.2 - u₂))) (q, z) =
        S_z.indicator (fun q : ℝ × ℝ => ENNReal.ofReal (diskSliceProb (q.1 - u₁) (q.2 - u₂))) q := by
      intro q
      have hmem : (q, z) ∈ B' ↔ q ∈ S_z := by
        simp only [B', S_z, mem_ofPred_eq]; constructor <;> intro h <;> linarith
      by_cases hq : q ∈ S_z
      · rw [Set.indicator_of_mem (hmem.mpr hq), Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem (fun h => hq (hmem.mp h)), Set.indicator_of_notMem hq]
    simp_rw [hslice]
    have hmeas_z : MeasurableSet S_z :=
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
    rw [lintegral_indicator hmeas_z]
  have hsub0 : (∫⁻ c in Metric.closedBall (0 : R3) R, ENNReal.ofReal (diskSliceProb (c 0) (c 1))) =
      ∫⁻ c in Metric.closedBall (0 : R3) R, ENNReal.ofReal (diskSliceProb (c 0 - 0) (c 1 - 0)) := by
    simp
  rw [hconv (a' 0) (a' 1), hsub0, hconv 0 0]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ^ 2 ≤ R ^ 2
  · have hnonneg : 0 ≤ R ^ 2 - z ^ 2 := by linarith
    set b := Real.sqrt (R ^ 2 - z ^ 2)
    have hb2 : b ^ 2 = R ^ 2 - z ^ 2 := Real.sq_sqrt hnonneg
    simp_rw [← hb2]
    simpa only [sub_zero] using lintegral_diskSliceProb_shift_le (a' 0) (a' 1) b (Real.sqrt_nonneg _)
  · push Not at hz
    have hemp : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 - z ^ 2} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    rw [hemp]
    simp

-- ============================================================================
-- Section 5: Measurability and integrability of maxPiercings
-- ============================================================================

private def fullSet (R : ℝ) (n : ℕ) : Set (Fin n → R3 × S2) :=
  Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : R3) R ×ˢ (Set.univ : Set S2)

private lemma isCompact_fullSet (R : ℝ) (n : ℕ) : IsCompact (fullSet R n) := by
  refine isCompact_univ_pi fun _ => (isCompact_closedBall (0 : R3) R).prod isCompact_univ

private lemma measurableSet_fullSet (R : ℝ) (n : ℕ) : MeasurableSet (fullSet R n) :=
  (isCompact_fullSet R n).isClosed.measurableSet

private lemma disksMeasure_fullSet {R : ℝ} (hR : 0 < R) (n : ℕ) :
    disksMeasure R n (fullSet R n) = 1 := by
  have : IsProbabilityMeasure (uniformBall R) := isProbabilityMeasure_uniformBall hR
  have : IsProbabilityMeasure uniformSphere := isProbabilityMeasure_uniformSphere
  have : IsProbabilityMeasure (diskMeasure R) := isProbabilityMeasure_diskMeasure hR
  rw [disksMeasure, fullSet, Measure.pi_pi]
  have h1 : diskMeasure R (Metric.closedBall (0 : R3) R ×ˢ (Set.univ : Set S2)) = 1 := by
    rw [diskMeasure, Measure.prod_prod, measure_univ, mul_one]
    rw [uniformBall, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_closedBall, Set.inter_self,
      ENNReal.inv_mul_cancel (volume_closedBall_R3_pos hR).ne' (volume_closedBall_R3_ne_top R)]
  simp [h1]

private lemma disksMeasure_fullSet_compl {R : ℝ} (hR : 0 < R) (n : ℕ) :
    disksMeasure R n (fullSet R n)ᶜ = 0 := by
  have : IsProbabilityMeasure (disksMeasure R n) := isProbabilityMeasure_disksMeasure hR n
  rw [measure_compl (measurableSet_fullSet R n) (measure_ne_top _ _), measure_univ,
    disksMeasure_fullSet hR n, tsub_self]

private lemma numPierced_le {n : ℕ} (D : Fin n → R3 × S2) (a : R3) (v : S2) :
    numPierced D a v ≤ n := by
  classical
  unfold numPierced
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma bddAbove_range_numPierced {n : ℕ} (D : Fin n → R3 × S2) :
    BddAbove (Set.range fun p : R3 × S2 => numPierced D p.1 p.2) :=
  ⟨n, by rintro _ ⟨p, rfl⟩; exact numPierced_le D p.1 p.2⟩

private lemma maxPiercings_le {n : ℕ} (D : Fin n → R3 × S2) :
    maxPiercings D ≤ n := by
  unfold maxPiercings
  exact csSup_le ⟨numPierced D 0 e2, ⟨(0, e2), rfl⟩⟩ (by rintro _ ⟨p, rfl⟩; exact numPierced_le D p.1 p.2)

private lemma le_maxPiercings {n : ℕ} (D : Fin n → R3 × S2) (a : R3) (v : S2) :
    numPierced D a v ≤ maxPiercings D :=
  le_csSup (bddAbove_range_numPierced D) ⟨(a, v), rfl⟩

private lemma exists_line_attaining_maxPiercings {n : ℕ} (D : Fin n → R3 × S2) :
    ∃ a : R3, ∃ v : S2, numPierced D a v = maxPiercings D := by
  have hmem : maxPiercings D ∈ Set.range (fun p : R3 × S2 => numPierced D p.1 p.2) :=
    Nat.sSup_mem ⟨numPierced D 0 e2, ⟨(0, e2), rfl⟩⟩ (bddAbove_range_numPierced D)
  rcases hmem with ⟨⟨a, v⟩, h⟩
  exact ⟨a, v, h⟩

private lemma exists_bounded_line_of_pierces {R : ℝ} {n : ℕ} {D : Fin n → R3 × S2}
    (hD : D ∈ fullSet R n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (a : R3) (v : S2) (hp : ∀ i ∈ S, linePierces a v (D i)) :
    ∃ a' ∈ Metric.closedBall (0 : R3) (R + 1),
      (∀ i : Fin n, linePierces a' v (D i) ↔ linePierces a v (D i)) ∧
      ∀ i ∈ S, ∃ t ∈ Set.Icc (-(2 * (R + 1))) (2 * (R + 1)),
        a' + t • v.1 ∈ unitDisk (D i).1 (D i).2 := by
  rcases hS with ⟨i₀, hi₀⟩
  rcases hp i₀ hi₀ with ⟨t₀, ht₀⟩
  set a' := a + t₀ • v.1
  have ha'_norm : ‖a'‖ ≤ R + 1 := by
    have hc : ‖(D i₀).1‖ ≤ R := by
      have := hD i₀ (mem_univ i₀)
      exact mem_closedBall_zero_iff.mp this.1
    calc
      ‖a'‖ = ‖(a' - (D i₀).1) + (D i₀).1‖ := by abel_nf
      _ ≤ ‖a' - (D i₀).1‖ + ‖(D i₀).1‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add ht₀.2 hc
      _ = R + 1 := by ring
  refine ⟨a', mem_closedBall_zero_iff.mpr ha'_norm, ?_, ?_⟩
  · intro i
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t₀ + t, ?_⟩
      have heq : a + (t₀ + t) • v.1 = a' + t • v.1 := by
        simp only [a', add_smul]; abel
      rw [heq]; exact ht
    · rintro ⟨t, ht⟩
      refine ⟨t - t₀, ?_⟩
      have heq : a' + (t - t₀) • v.1 = a + t • v.1 := by
        simp only [a', sub_smul]; abel
      rw [heq]; exact ht
  · intro i hi
    rcases hp i hi with ⟨tᵢ, htᵢ⟩
    refine ⟨tᵢ - t₀, ?_, ?_⟩
    · have hx_norm : ‖a + tᵢ • v.1‖ ≤ R + 1 := by
        have hc : ‖(D i).1‖ ≤ R := by
          have := hD i (mem_univ i)
          exact mem_closedBall_zero_iff.mp this.1
        calc
          ‖a + tᵢ • v.1‖ = ‖((a + tᵢ • v.1) - (D i).1) + (D i).1‖ := by abel_nf
          _ ≤ ‖(a + tᵢ • v.1) - (D i).1‖ + ‖(D i).1‖ := norm_add_le _ _
          _ ≤ 1 + R := add_le_add htᵢ.2 hc
          _ = R + 1 := by ring
      have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      have habs : |tᵢ - t₀| ≤ 2 * (R + 1) := by
        calc
          |tᵢ - t₀| = ‖(tᵢ - t₀) • v.1‖ := by
            rw [norm_smul, Real.norm_eq_abs, hv1, mul_one]
          _ = ‖(a + tᵢ • v.1) - a'‖ := by
            congr 1; simp only [a', sub_smul]; abel
          _ ≤ ‖a + tᵢ • v.1‖ + ‖a'‖ := norm_sub_le _ _
          _ ≤ (R + 1) + (R + 1) := add_le_add hx_norm ha'_norm
          _ = 2 * (R + 1) := by ring
      exact abs_le.mp habs
    · have heq : a' + (tᵢ - t₀) • v.1 = a + tᵢ • v.1 := by
        simp only [a', sub_smul]; abel
      rw [heq]; exact htᵢ

private lemma isClosed_piercedByFinset_inter_fullSet (R : ℝ) (n : ℕ)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    IsClosed {D : Fin n → R3 × S2 | D ∈ fullSet R n ∧ ∃ a v, ∀ i ∈ S, linePierces a v (D i)} := by
  let K : Set (R3 × S2 × (Fin n → ℝ)) :=
    Metric.closedBall (0 : R3) (R + 1) ×ˢ
      ((Set.univ : Set S2) ×ˢ (Set.univ.pi fun _ : Fin n => Set.Icc (-(2 * (R + 1))) (2 * (R + 1))))
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : R3) (R + 1)).prod
      (isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc))
  let Z : Set ((Fin n → R3 × S2) × (R3 × S2 × (Fin n → ℝ))) :=
    {p | p.1 ∈ fullSet R n ∧ p.2 ∈ K ∧
      ∀ i ∈ S, inner ℝ (p.2.1 + p.2.2.2 i • p.2.2.1.1 - (p.1 i).1) (p.1 i).2.1 = 0 ∧
        ‖p.2.1 + p.2.2.2 i • p.2.2.1.1 - (p.1 i).1‖ ≤ 1}
  have hZ_closed : IsClosed Z := by
    have h1 : IsClosed {p : (Fin n → R3 × S2) × (R3 × S2 × (Fin n → ℝ)) | p.1 ∈ fullSet R n} :=
      (isCompact_fullSet R n).isClosed.preimage continuous_fst
    have h2 : IsClosed {p : (Fin n → R3 × S2) × (R3 × S2 × (Fin n → ℝ)) | p.2 ∈ K} :=
      hK.isClosed.preimage continuous_snd
    have h3 : IsClosed {p : (Fin n → R3 × S2) × (R3 × S2 × (Fin n → ℝ)) |
        ∀ i ∈ S, inner ℝ (p.2.1 + p.2.2.2 i • p.2.2.1.1 - (p.1 i).1) (p.1 i).2.1 = 0 ∧
          ‖p.2.1 + p.2.2.2 i • p.2.2.1.1 - (p.1 i).1‖ ≤ 1} := by
      have hbi : {p : (Fin n → R3 × S2) × (R3 × S2 × (Fin n → ℝ)) |
          ∀ i ∈ S, inner ℝ (p.2.1 + p.2.2.2 i • p.2.2.1.1 - (p.1 i).1) (p.1 i).2.1 = 0 ∧
            ‖p.2.1 + p.2.2.2 i • p.2.2.1.1 - (p.1 i).1‖ ≤ 1} =
          ⋂ i ∈ S, {p | inner ℝ (p.2.1 + p.2.2.2 i • p.2.2.1.1 - (p.1 i).1) (p.1 i).2.1 = 0 ∧
            ‖p.2.1 + p.2.2.2 i • p.2.2.1.1 - (p.1 i).1‖ ≤ 1} := by
        ext p; simp
      rw [hbi]
      refine isClosed_biInter fun i _ => ?_
      have hc1 : Continuous (fun p : (Fin n → R3 × S2) × (R3 × S2 × (Fin n → ℝ)) =>
          p.2.1 + p.2.2.2 i • p.2.2.1.1 - (p.1 i).1) :=
        ((continuous_fst.comp continuous_snd).add
          (((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).smul
           (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))).sub
          (continuous_fst.comp ((continuous_apply i).comp continuous_fst))
      have hc2 : Continuous (fun p : (Fin n → R3 × S2) × (R3 × S2 × (Fin n → ℝ)) => (p.1 i).2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst))
      exact (isClosed_eq (hc1.inner hc2) continuous_const).inter
        (isClosed_le hc1.norm continuous_const)
    exact h1.inter (h2.inter h3)
  have hZ_compact : IsCompact Z :=
    ((isCompact_fullSet R n).prod hK).of_isClosed_subset hZ_closed (fun p hp => ⟨hp.1, hp.2.1⟩)
  have himg : {D : Fin n → R3 × S2 | D ∈ fullSet R n ∧ ∃ a v, ∀ i ∈ S, linePierces a v (D i)} =
      Prod.fst '' Z := by
    ext D
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hD, a, v, hp⟩
      obtain ⟨a', ha', _, ht⟩ := exists_bounded_line_of_pierces hD hS a v hp
      have hR1 : -(2 * (R + 1)) ≤ 2 * (R + 1) := by
        rcases hS with ⟨i₀, hi₀⟩
        rcases ht i₀ hi₀ with ⟨t₀, ⟨h1, h2⟩, _⟩
        linarith
      classical
      let tvec : Fin n → ℝ := fun i =>
        if h : i ∈ S then (ht i h).choose else 0
      refine ⟨(D, (a', v, tvec)), ⟨hD, ⟨ha', mem_univ v, ?_⟩, ?_⟩, rfl⟩
      · intro i _
        by_cases hi : i ∈ S
        · simp only [tvec, dif_pos hi]
          exact (ht i hi).choose_spec.1
        · simp only [tvec, dif_neg hi, mem_Icc]
          constructor <;> linarith
      · intro i hi
        simp only [tvec, dif_pos hi]
        exact (ht i hi).choose_spec.2
    · rintro ⟨⟨_, a, v, tvec⟩, ⟨hD, _, hp⟩, rfl⟩
      exact ⟨hD, a, v, fun i hi => ⟨tvec i, hp i hi⟩⟩
  rw [himg]
  exact (hZ_compact.image continuous_fst).isClosed

private lemma measurableSet_superlevel_maxPiercings (R : ℝ) (n k : ℕ) :
    MeasurableSet {D : Fin n → R3 × S2 | D ∈ fullSet R n ∧ k ≤ maxPiercings D} := by
  by_cases hk : k = 0
  · subst hk
    simpa using measurableSet_fullSet R n
  · have hset : {D : Fin n → R3 × S2 | D ∈ fullSet R n ∧ k ≤ maxPiercings D} =
        ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          {D : Fin n → R3 × S2 | D ∈ fullSet R n ∧ ∃ a v, ∀ i ∈ S, linePierces a v (D i)} := by
      ext D
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hD, hle⟩
        obtain ⟨a, v, hav⟩ := exists_line_attaining_maxPiercings D
        classical
        let T := Finset.univ.filter fun i : Fin n => linePierces a v (D i)
        have hcard : k ≤ T.card := by
          have : T.card = numPierced D a v := by
            unfold numPierced
            congr 1
          linarith
        obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hcard
        refine ⟨S, hScard, hD, a, v, fun i hi => ?_⟩
        exact (Finset.mem_filter.mp (hST hi)).2
      · rintro ⟨S, hScard, hD, a, v, hp⟩
        refine ⟨hD, ?_⟩
        classical
        have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => linePierces a v (D i)) :=
          fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp i hi⟩
        have hle : S.card ≤ numPierced D a v := by
          have : (Finset.univ.filter fun i : Fin n => linePierces a v (D i)).card = numPierced D a v := by
            unfold numPierced
            congr 1
          rw [← this]
          exact Finset.card_le_card hsub
        exact (hScard ▸ hle).trans (le_maxPiercings D a v)
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun S hS => ?_
    have hcard : S.card = k := (Finset.mem_filter.mp hS).2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    exact (isClosed_piercedByFinset_inter_fullSet R n S hne).measurableSet

private lemma measurable_indicator_maxPiercings (R : ℝ) (n : ℕ) :
    Measurable ((fullSet R n).indicator (fun D : Fin n → R3 × S2 => (maxPiercings D : ℝ))) := by
  have heq : (fullSet R n).indicator (fun D : Fin n → R3 × S2 => (maxPiercings D : ℝ)) =
      fun D => ∑ k ∈ Finset.range (n + 1),
        ({D' : Fin n → R3 × S2 | D' ∈ fullSet R n ∧ maxPiercings D' = k}).indicator
          (fun _ => (k : ℝ)) D := by
    ext D
    by_cases hD : D ∈ fullSet R n
    · rw [Set.indicator_of_mem hD]
      have hmem : maxPiercings D ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (maxPiercings_le D))
      rw [Finset.sum_eq_single (maxPiercings D)]
      · have hcond : D ∈ {D' : Fin n → R3 × S2 | D' ∈ fullSet R n ∧ maxPiercings D' = maxPiercings D} :=
          ⟨hD, rfl⟩
        rw [Set.indicator_of_mem hcond]
      · intro k _ hne
        have hcond : D ∉ {D' : Fin n → R3 × S2 | D' ∈ fullSet R n ∧ maxPiercings D' = k} :=
          fun h => hne h.2.symm
        rw [Set.indicator_of_notMem hcond]
      · intro hnot; exact absurd hmem hnot
    · rw [Set.indicator_of_notMem hD]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hcond : D ∉ {D' : Fin n → R3 × S2 | D' ∈ fullSet R n ∧ maxPiercings D' = k} :=
        fun h => hD h.1
      rw [Set.indicator_of_notMem hcond]
  rw [heq]
  refine Finset.measurable_sum _ fun k _ => ?_
  have hlevel : {D' : Fin n → R3 × S2 | D' ∈ fullSet R n ∧ maxPiercings D' = k} =
      {D' : Fin n → R3 × S2 | D' ∈ fullSet R n ∧ k ≤ maxPiercings D'} \
      {D' : Fin n → R3 × S2 | D' ∈ fullSet R n ∧ k + 1 ≤ maxPiercings D'} := by
    ext D'
    simp only [mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨hD, rfl⟩; exact ⟨⟨hD, le_rfl⟩, fun h => by omega⟩
    · rintro ⟨⟨hD, h1⟩, h2⟩; refine ⟨hD, ?_⟩; by_contra hne; exact h2 ⟨hD, by omega⟩
  rw [hlevel]
  exact measurable_const.indicator
    ((measurableSet_superlevel_maxPiercings R n k).diff
     (measurableSet_superlevel_maxPiercings R n (k + 1)))

private lemma integrable_maxPiercings {R : ℝ} (hR : 0 < R) (n : ℕ) :
    Integrable (fun D : Fin n → R3 × S2 => (maxPiercings D : ℝ)) (disksMeasure R n) := by
  have : IsProbabilityMeasure (disksMeasure R n) := isProbabilityMeasure_disksMeasure hR n
  have hae : (fun D : Fin n → R3 × S2 => (maxPiercings D : ℝ)) =ᵐ[disksMeasure R n]
      (fullSet R n).indicator (fun D : Fin n → R3 × S2 => (maxPiercings D : ℝ)) := by
    filter_upwards [compl_mem_ae_iff.mpr (disksMeasure_fullSet_compl hR n)] with D hD
    rw [compl_compl] at hD
    rw [Set.indicator_of_mem hD]
  refine Integrable.congr ?_ hae.symm
  refine Integrable.of_bound (measurable_indicator_maxPiercings R n).aestronglyMeasurable (n : ℝ) ?_
  filter_upwards with D
  by_cases hD : D ∈ fullSet R n
  · rw [Set.indicator_of_mem hD, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (maxPiercings_le D)
  · rw [Set.indicator_of_notMem hD, norm_zero]
    exact Nat.cast_nonneg n

-- ============================================================================
-- Section 6: Lower bound for expectedMaxPiercings R n / n
-- ============================================================================

private lemma expectedMaxPiercings_ge {R : ℝ} (hR : 1 < R) {n : ℕ} (hn : 1 ≤ n) :
    limitingRate R ≤ expectedMaxPiercings R n / (n : ℝ) := by
  have hR0 : 0 < R := by linarith
  have : IsProbabilityMeasure (diskMeasure R) := isProbabilityMeasure_diskMeasure hR0
  have : IsProbabilityMeasure (disksMeasure R n) := isProbabilityMeasure_disksMeasure hR0 n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hn_pos]
  let E₀ : Set (R3 × S2) := {d : R3 × S2 | linePierces 0 e2 d}
  have hE₀_meas : MeasurableSet E₀ := measurableSet_linePierces 0 e2
  have hnum_eq : ∀ D : Fin n → R3 × S2,
      (numPierced D 0 e2 : ℝ) = ∑ i : Fin n, E₀.indicator (fun _ => (1 : ℝ)) (D i) := by
    intro D
    unfold numPierced
    classical
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : linePierces 0 e2 (D i)
    · have hi' : D i ∈ E₀ := hi
      rw [if_pos hi, Set.indicator_of_mem hi']; norm_num
    · have hi' : D i ∉ E₀ := hi
      rw [if_neg hi, Set.indicator_of_notMem hi']
  have hint_ind : Integrable (E₀.indicator (fun _ : R3 × S2 => (1 : ℝ))) (diskMeasure R) :=
    (integrable_const (1 : ℝ)).indicator hE₀_meas
  have hint_eval : ∀ i : Fin n,
      Integrable (fun D : Fin n → R3 × S2 => E₀.indicator (fun _ => (1 : ℝ)) (D i))
        (disksMeasure R n) := fun i =>
    integrable_comp_eval (μ := fun _ : Fin n => diskMeasure R) hint_ind
  have hsum_int : ∫ D, (numPierced D 0 e2 : ℝ) ∂(disksMeasure R n) = (n : ℝ) * limitingRate R := by
    simp_rw [hnum_eq]
    rw [integral_finsetSum _ (fun i _ => hint_eval i)]
    have hterm : ∀ i : Fin n,
        ∫ D, E₀.indicator (fun _ => (1 : ℝ)) (D i) ∂(disksMeasure R n) = limitingRate R := by
      intro i
      rw [disksMeasure, integral_comp_eval (μ := fun _ : Fin n => diskMeasure R)
        hint_ind.aestronglyMeasurable]
      rw [integral_indicator_const (1 : ℝ) hE₀_meas, smul_eq_mul, mul_one, Measure.real,
        diskMeasure_linePierces_e2 hR, ENNReal.toReal_ofReal (limitingRate_pos hR).le]
    simp_rw [hterm]
    simp
  have hle : ∫ D, (numPierced D 0 e2 : ℝ) ∂(disksMeasure R n) ≤ expectedMaxPiercings R n := by
    unfold expectedMaxPiercings
    refine integral_mono ?_ (integrable_maxPiercings hR0 n) fun D => ?_
    · simp_rw [hnum_eq]
      exact integrable_finsetSum _ (fun i _ => hint_eval i)
    · exact Nat.cast_le.mpr (le_maxPiercings D 0 e2)
  linarith

-- ============================================================================
-- Section 7: Bracketing upper bound and final limit theorem
-- ============================================================================

private def thickEvent (R : ℝ) (a : R3) (v : S2) (η : ℝ) : Set (R3 × S2) :=
  {d : R3 × S2 | d.1 ∈ Metric.closedBall (0 : R3) R ∧
    ∃ t ∈ Set.Icc (-(2 * (R + 1))) (2 * (R + 1)),
      ∃ x ∈ unitDisk d.1 d.2, ‖(a + t • v.1) - x‖ ≤ η}

private lemma isClosed_thickEvent (R : ℝ) (a : R3) (v : S2) (η : ℝ) :
    IsClosed (thickEvent R a v η) := by
  let B_d : Set (R3 × S2) := Metric.closedBall (0 : R3) R ×ˢ (Set.univ : Set S2)
  let K_tx : Set (ℝ × R3) :=
    Set.Icc (-(2 * (R + 1))) (2 * (R + 1)) ×ˢ Metric.closedBall (0 : R3) (R + 1)
  have hBd : IsCompact B_d := (isCompact_closedBall (0 : R3) R).prod isCompact_univ
  have hKtx : IsCompact K_tx := isCompact_Icc.prod (isCompact_closedBall (0 : R3) (R + 1))
  let Z : Set ((R3 × S2) × (ℝ × R3)) :=
    {p | p.1 ∈ B_d ∧ p.2 ∈ K_tx ∧
      inner ℝ (p.2.2 - p.1.1) p.1.2.1 = 0 ∧ ‖p.2.2 - p.1.1‖ ≤ 1 ∧
      ‖(a + p.2.1 • v.1) - p.2.2‖ ≤ η}
  have hZ_closed : IsClosed Z := by
    have h1 : IsClosed {p : (R3 × S2) × (ℝ × R3) | p.1 ∈ B_d} :=
      hBd.isClosed.preimage continuous_fst
    have h2 : IsClosed {p : (R3 × S2) × (ℝ × R3) | p.2 ∈ K_tx} :=
      hKtx.isClosed.preimage continuous_snd
    have hc_diff : Continuous (fun p : (R3 × S2) × (ℝ × R3) => p.2.2 - p.1.1) :=
      (continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_fst)
    have hc_u : Continuous (fun p : (R3 × S2) × (ℝ × R3) => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hc_line : Continuous (fun p : (R3 × S2) × (ℝ × R3) => (a + p.2.1 • v.1) - p.2.2) :=
      (continuous_const.add ((continuous_fst.comp continuous_snd).smul continuous_const)).sub
        (continuous_snd.comp continuous_snd)
    exact h1.inter (h2.inter ((isClosed_eq (hc_diff.inner hc_u) continuous_const).inter
      ((isClosed_le hc_diff.norm continuous_const).inter
       (isClosed_le hc_line.norm continuous_const))))
  have hZ_compact : IsCompact Z :=
    (hBd.prod hKtx).of_isClosed_subset hZ_closed (fun p hp => ⟨hp.1, hp.2.1⟩)
  have himg : thickEvent R a v η = Prod.fst '' Z := by
    ext d
    simp only [thickEvent, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hd, t, ht, x, hx, hdist⟩
      have hx_ball : x ∈ Metric.closedBall (0 : R3) (R + 1) := by
        rw [mem_closedBall_zero_iff]
        have hc : ‖d.1‖ ≤ R := mem_closedBall_zero_iff.mp hd
        calc
          ‖x‖ = ‖(x - d.1) + d.1‖ := by abel_nf
          _ ≤ ‖x - d.1‖ + ‖d.1‖ := norm_add_le _ _
          _ ≤ 1 + R := add_le_add hx.2 hc
          _ = R + 1 := by ring
      exact ⟨(d, (t, x)), ⟨⟨hd, mem_univ d.2⟩, ⟨ht, hx_ball⟩, hx.1, hx.2, hdist⟩, rfl⟩
    · rintro ⟨⟨_, t, x⟩, ⟨⟨hd, _⟩, ⟨ht, _⟩, hx1, hx2, hdist⟩, rfl⟩
      exact ⟨hd, t, ht, x, ⟨hx1, hx2⟩, hdist⟩
  rw [himg]
  exact (hZ_compact.image continuous_fst).isClosed

private lemma iInter_thickEvent {R : ℝ} (a : R3)
    (ha : a ∈ Metric.closedBall (0 : R3) (R + 1)) (v : S2) :
    (⋂ k : ℕ, thickEvent R a v (1 / ((k : ℝ) + 1))) =
      {d : R3 × S2 | d.1 ∈ Metric.closedBall (0 : R3) R ∧ linePierces a v d} := by
  ext d
  simp only [mem_iInter, mem_ofPred_eq, thickEvent]
  constructor
  · intro hall
    have hd : d.1 ∈ Metric.closedBall (0 : R3) R := (hall 0).1
    refine ⟨hd, ?_⟩
    choose t ht x hx hdist using fun k : ℕ => (hall k).2
    let K_tx : Set (ℝ × R3) :=
      Set.Icc (-(2 * (R + 1))) (2 * (R + 1)) ×ˢ Metric.closedBall (0 : R3) (R + 1)
    have hKtx : IsCompact K_tx := isCompact_Icc.prod (isCompact_closedBall (0 : R3) (R + 1))
    have hmem : ∀ k : ℕ, (t k, x k) ∈ K_tx := fun k => by
      refine ⟨ht k, ?_⟩
      rw [mem_closedBall_zero_iff]
      have hc : ‖d.1‖ ≤ R := mem_closedBall_zero_iff.mp hd
      calc
        ‖x k‖ = ‖(x k - d.1) + d.1‖ := by abel_nf
        _ ≤ ‖x k - d.1‖ + ‖d.1‖ := norm_add_le _ _
        _ ≤ 1 + R := add_le_add (hx k).2 hc
        _ = R + 1 := by ring
    obtain ⟨⟨t₀, x₀⟩, _, φ, hφ_mono, hφ_lim⟩ := hKtx.tendsto_subseq hmem
    have ht_lim : Tendsto (fun k => t (φ k)) atTop (nhds t₀) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have hx_lim : Tendsto (fun k => x (φ k)) atTop (nhds x₀) :=
      (continuous_snd.tendsto _).comp hφ_lim
    have hx₀_disk : x₀ ∈ unitDisk d.1 d.2 := by
      constructor
      · have hinner_lim : Tendsto (fun k => inner ℝ (x (φ k) - d.1) d.2.1) atTop
            (nhds (inner ℝ (x₀ - d.1) d.2.1)) :=
          ((hx_lim.sub tendsto_const_nhds).inner tendsto_const_nhds)
        have hzero : (fun k => inner ℝ (x (φ k) - d.1) d.2.1) = fun _ => (0 : ℝ) :=
          funext fun k => (hx (φ k)).1
        rw [hzero] at hinner_lim
        exact tendsto_nhds_unique hinner_lim tendsto_const_nhds
      · have hnorm_lim : Tendsto (fun k => ‖x (φ k) - d.1‖) atTop (nhds ‖x₀ - d.1‖) :=
          (hx_lim.sub tendsto_const_nhds).norm
        exact le_of_tendsto hnorm_lim (Eventually.of_forall fun k => (hx (φ k)).2)
    have hdist0 : ‖(a + t₀ • v.1) - x₀‖ = 0 := by
      have hlim1 : Tendsto (fun k => ‖(a + t (φ k) • v.1) - x (φ k)‖) atTop
          (nhds ‖(a + t₀ • v.1) - x₀‖) :=
        ((tendsto_const_nhds.add (ht_lim.smul tendsto_const_nhds)).sub hx_lim).norm
      have hlim2 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
      have hle0 : ‖(a + t₀ • v.1) - x₀‖ ≤ 0 :=
        le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun k => hdist (φ k))
      exact le_antisymm hle0 (norm_nonneg _)
    have heq : a + t₀ • v.1 = x₀ := sub_eq_zero.mp (norm_eq_zero.mp hdist0)
    exact ⟨t₀, heq ▸ hx₀_disk⟩
  · rintro ⟨hd, t, ht⟩ k
    refine ⟨hd, t, ?_, a + t • v.1, ht, ?_⟩
    · have ha_norm : ‖a‖ ≤ R + 1 := mem_closedBall_zero_iff.mp ha
      have hx_norm : ‖a + t • v.1‖ ≤ R + 1 := by
        have hc : ‖d.1‖ ≤ R := mem_closedBall_zero_iff.mp hd
        calc
          ‖a + t • v.1‖ = ‖((a + t • v.1) - d.1) + d.1‖ := by abel_nf
          _ ≤ ‖(a + t • v.1) - d.1‖ + ‖d.1‖ := norm_add_le _ _
          _ ≤ 1 + R := add_le_add ht.2 hc
          _ = R + 1 := by ring
      have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      have habs : |t| ≤ 2 * (R + 1) := by
        calc
          |t| = ‖t • v.1‖ := by rw [norm_smul, Real.norm_eq_abs, hv1, mul_one]
          _ = ‖(a + t • v.1) - a‖ := by congr 1; abel
          _ ≤ ‖a + t • v.1‖ + ‖a‖ := norm_sub_le _ _
          _ ≤ (R + 1) + (R + 1) := add_le_add hx_norm ha_norm
          _ = 2 * (R + 1) := by ring
      exact abs_le.mp habs
    · rw [sub_self, norm_zero]
      positivity

private lemma exists_thickEvent_lt {R : ℝ} (hR : 1 < R) (a : R3)
    (ha : a ∈ Metric.closedBall (0 : R3) (R + 1)) (v : S2) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ (diskMeasure R (thickEvent R a v η)).toReal < limitingRate R + ε := by
  have hR0 : 0 < R := by linarith
  have : IsProbabilityMeasure (diskMeasure R) := isProbabilityMeasure_diskMeasure hR0
  have hanti : Antitone (fun k : ℕ => thickEvent R a v (1 / ((k : ℝ) + 1))) := by
    intro k₁ k₂ hk d hd
    rcases hd with ⟨hd1, t, ht, x, hx, hdist⟩
    refine ⟨hd1, t, ht, x, hx, hdist.trans ?_⟩
    have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    exact one_div_le_one_div_of_le (by positivity) hle
  have htend_enn : Tendsto (fun k : ℕ => diskMeasure R (thickEvent R a v (1 / ((k : ℝ) + 1))))
      atTop (nhds (diskMeasure R (⋂ k : ℕ, thickEvent R a v (1 / ((k : ℝ) + 1))))) :=
    MeasureTheory.tendsto_measure_iInter_atTop
      (fun k => (isClosed_thickEvent R a v _).measurableSet.nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
  rw [iInter_thickEvent a ha v] at htend_enn
  have hlim_le : diskMeasure R {d : R3 × S2 | d.1 ∈ Metric.closedBall (0 : R3) R ∧ linePierces a v d} ≤
      ENNReal.ofReal (limitingRate R) :=
    (measure_mono (fun d hd => hd.2)).trans (diskMeasure_linePierces_le hR a v)
  have hlim_toReal :
      (diskMeasure R {d : R3 × S2 | d.1 ∈ Metric.closedBall (0 : R3) R ∧ linePierces a v d}).toReal ≤
      limitingRate R := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim_le
    rwa [ENNReal.toReal_ofReal (limitingRate_pos hR).le] at h1
  have htend_real : Tendsto (fun k : ℕ => (diskMeasure R (thickEvent R a v (1 / ((k : ℝ) + 1)))).toReal)
      atTop (nhds (diskMeasure R {d : R3 × S2 | d.1 ∈ Metric.closedBall (0 : R3) R ∧ linePierces a v d}).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend_enn
  have hev : ∀ᶠ k : ℕ in atTop,
      (diskMeasure R (thickEvent R a v (1 / ((k : ℝ) + 1)))).toReal < limitingRate R + ε :=
    htend_real.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

/-- Variance + AM-GM bound: `𝔼 |∑_{i=1}^n (1_{D_i ∈ E} - q)| ≤ √n`. -/
private lemma integral_abs_sum_sub_le {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n)
    (E : Set (R3 × S2)) (hE : MeasurableSet E) :
    ∫ D, |(∑ i : Fin n, E.indicator (fun _ => (1 : ℝ)) (D i)) -
        (n : ℝ) * (diskMeasure R E).toReal| ∂(disksMeasure R n) ≤
      Real.sqrt (n : ℝ) := by
  have : IsProbabilityMeasure (diskMeasure R) := isProbabilityMeasure_diskMeasure hR
  have : IsProbabilityMeasure (disksMeasure R n) := isProbabilityMeasure_disksMeasure hR n
  set q := (diskMeasure R E).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    have := ENNReal.toReal_mono (measure_ne_top (diskMeasure R) Set.univ)
      (measure_mono (Set.subset_univ E) : diskMeasure R E ≤ diskMeasure R Set.univ)
    simpa [q] using this
  let Y : R3 × S2 → ℝ := fun d => E.indicator (fun _ => (1 : ℝ)) d - q
  have hY_meas : Measurable Y :=
    (measurable_const.indicator hE).sub measurable_const
  have hY_bound : ∀ d : R3 × S2, |Y d| ≤ 1 := by
    intro d
    by_cases hd : d ∈ E
    · simp only [Y, Set.indicator_of_mem hd]
      rw [abs_le]; constructor <;> linarith
    · simp only [Y, Set.indicator_of_notMem hd, zero_sub, abs_neg, abs_of_nonneg hq0]
      exact hq1
  have hY_int : Integrable Y (diskMeasure R) :=
    Integrable.of_bound hY_meas.aestronglyMeasurable 1 (Eventually.of_forall fun d => hY_bound d)
  have hY_mean : ∫ d, Y d ∂(diskMeasure R) = 0 := by
    simp only [Y]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hE) (integrable_const q),
      integral_indicator_const (1 : ℝ) hE, integral_const]
    simp [q, Measure.real]
  have hsum_eq : ∀ D : Fin n → R3 × S2,
      (∑ i : Fin n, E.indicator (fun _ => (1 : ℝ)) (D i)) - (n : ℝ) * q =
      ∑ i : Fin n, Y (D i) := by
    intro D
    simp [Y, Finset.sum_sub_distrib]
  simp_rw [hsum_eq]
  have hY_sq_int : ∀ i j : Fin n,
      Integrable (fun D : Fin n → R3 × S2 => Y (D i) * Y (D j)) (disksMeasure R n) := by
    intro i j
    refine Integrable.of_bound
      ((hY_meas.comp (measurable_pi_apply i)).mul (hY_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
      1 (Eventually.of_forall fun D => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hY_bound (D i)
    have h2 := hY_bound (D j)
    nlinarith [abs_nonneg (Y (D i)), abs_nonneg (Y (D j))]
  have hcross : ∀ i j : Fin n, i ≠ j →
      ∫ D, Y (D i) * Y (D j) ∂(disksMeasure R n) = 0 := by
    intro i j hij
    let f : Fin n → (R3 × S2) → ℝ := fun k d =>
      if k = i then Y d else if k = j then Y d else 1
    have hprod : ∀ D : Fin n → R3 × S2,
        Y (D i) * Y (D j) = ∏ k : Fin n, f k (D k) := by
      intro D
      have h1 : ∏ k : Fin n, f k (D k) =
          f i (D i) * ∏ k ∈ Finset.univ.erase i, f k (D k) :=
        (Finset.mul_prod_erase Finset.univ (fun k => f k (D k)) (Finset.mem_univ i)).symm
      rw [h1]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have h2 : ∏ k ∈ Finset.univ.erase i, f k (D k) =
          f j (D j) * ∏ k ∈ (Finset.univ.erase i).erase j, f k (D k) :=
        (Finset.mul_prod_erase (Finset.univ.erase i) (fun k => f k (D k)) hj_mem).symm
      rw [h2]
      have h3 : ∏ k ∈ (Finset.univ.erase i).erase j, f k (D k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [f, hki, hkj]
      rw [h3, mul_one]
      simp [f, hij.symm]
    simp_rw [hprod]
    rw [disksMeasure, integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [f, hY_mean]
  have hdiag : ∀ i : Fin n,
      ∫ D, Y (D i) * Y (D i) ∂(disksMeasure R n) ≤ 1 := by
    intro i
    have hmeas_sq : AEStronglyMeasurable (fun d : R3 × S2 => Y d * Y d) (diskMeasure R) :=
      (hY_meas.mul hY_meas).aestronglyMeasurable
    rw [disksMeasure, integral_comp_eval (μ := fun _ : Fin n => diskMeasure R) hmeas_sq]
    have hle1 : ∫ d, Y d * Y d ∂(diskMeasure R) ≤ ∫ _d, (1 : ℝ) ∂(diskMeasure R) := by
      refine integral_mono ?_ (integrable_const 1) fun d => ?_
      · exact Integrable.of_bound hmeas_sq 1 (Eventually.of_forall fun d => by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [hY_bound d, abs_nonneg (Y d)])
      · have := hY_bound d
        rw [abs_le] at this
        nlinarith
    simpa using hle1
  have hvar : ∫ D, (∑ i : Fin n, Y (D i)) ^ 2 ∂(disksMeasure R n) ≤ (n : ℝ) := by
    have hsq_exp : ∀ D : Fin n → R3 × S2,
        (∑ i : Fin n, Y (D i)) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, Y (D i) * Y (D j) := by
      intro D
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hsq_exp]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hY_sq_int i j))]
    have hinner : ∀ i : Fin n,
        ∫ D, (∑ j : Fin n, Y (D i) * Y (D j)) ∂(disksMeasure R n) ≤ 1 := by
      intro i
      rw [integral_finsetSum _ (fun j _ => hY_sq_int i j)]
      rw [Finset.sum_eq_single i]
      · exact hdiag i
      · intro j _ hji; exact hcross i j hji.symm
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    calc
      ∑ i : Fin n, ∫ D, (∑ j : Fin n, Y (D i) * Y (D j)) ∂(disksMeasure R n)
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hinner i
      _ = (n : ℝ) := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hint_abs : Integrable (fun D : Fin n → R3 × S2 => |∑ i : Fin n, Y (D i)|) (disksMeasure R n) := by
    refine (integrable_finsetSum _ (fun i _ =>
      integrable_comp_eval (μ := fun _ : Fin n => diskMeasure R) hY_int)).abs
  have hint_sq : Integrable (fun D : Fin n → R3 × S2 => (∑ i : Fin n, Y (D i)) ^ 2) (disksMeasure R n) := by
    have hsq_exp : (fun D : Fin n → R3 × S2 => (∑ i : Fin n, Y (D i)) ^ 2) =
        fun D => ∑ i : Fin n, ∑ j : Fin n, Y (D i) * Y (D j) := by
      ext D; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    rw [hsq_exp]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hY_sq_int i j))
  have hamgm : ∀ D : Fin n → R3 × S2,
      |∑ i : Fin n, Y (D i)| ≤
        Real.sqrt (n : ℝ) / 2 + (∑ i : Fin n, Y (D i)) ^ 2 / (2 * Real.sqrt (n : ℝ)) := by
    intro D
    set z := ∑ i : Fin n, Y (D i)
    have h1 : 0 ≤ (|z| - Real.sqrt (n : ℝ)) ^ 2 := sq_nonneg _
    have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
    have h3 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have h4 : 2 * Real.sqrt (n : ℝ) * |z| ≤ (Real.sqrt (n : ℝ)) ^ 2 + z ^ 2 := by nlinarith
    have hden : 0 < 2 * Real.sqrt (n : ℝ) := by positivity
    rw [← mul_le_mul_iff_right₀ hden]
    have hrhs : (Real.sqrt (n : ℝ) / 2 + z ^ 2 / (2 * Real.sqrt (n : ℝ))) * (2 * Real.sqrt (n : ℝ)) =
        (Real.sqrt (n : ℝ)) ^ 2 + z ^ 2 := by
      field_simp [hsqn_pos.ne']
    linarith
  have hmono : ∫ D, |∑ i : Fin n, Y (D i)| ∂(disksMeasure R n) ≤
      ∫ D, (Real.sqrt (n : ℝ) / 2 + (∑ i : Fin n, Y (D i)) ^ 2 / (2 * Real.sqrt (n : ℝ)))
        ∂(disksMeasure R n) :=
    integral_mono hint_abs ((integrable_const _).add (hint_sq.div_const _)) hamgm
  rw [integral_add (integrable_const _) (hint_sq.div_const _), integral_const, integral_div] at hmono
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
  have hfinal : Real.sqrt (n : ℝ) / 2 +
      (∫ D, (∑ i : Fin n, Y (D i)) ^ 2 ∂(disksMeasure R n)) / (2 * Real.sqrt (n : ℝ)) ≤
      Real.sqrt (n : ℝ) / 2 + (n : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
    gcongr
  have hsimp : Real.sqrt (n : ℝ) / 2 + (n : ℝ) / (2 * Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) := by
    have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [hsqn_pos.ne']
    nlinarith [hsq2]
  linarith

private lemma expectedMaxPiercings_eventually_le {R : ℝ} (hR : 1 < R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, expectedMaxPiercings R n / (n : ℝ) ≤ limitingRate R + ε := by
  have hR0 : 0 < R := by linarith
  have hK : IsCompact (Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2)) :=
    (isCompact_closedBall (0 : R3) (R + 1)).prod isCompact_univ
  have hchoose : ∀ p : R3 × S2, p ∈ Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2) →
      ∃ η : ℝ, 0 < η ∧ (diskMeasure R (thickEvent R p.1 p.2 η)).toReal < limitingRate R + ε / 2 :=
    fun p hp => exists_thickEvent_lt hR p.1 hp.1 p.2 (half_pos hε)
  classical
  let η : R3 × S2 → ℝ := fun p =>
    if h : p ∈ Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2) then (hchoose p h).choose else 1
  let δ : R3 × S2 → ℝ := fun p => η p / (1 + 2 * (R + 1))
  have hη_pos : ∀ p ∈ Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2), 0 < η p := by
    intro p hp; simp only [η, dif_pos hp]; exact (hchoose p hp).choose_spec.1
  have hη_lt : ∀ p ∈ Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2),
      (diskMeasure R (thickEvent R p.1 p.2 (η p))).toReal < limitingRate R + ε / 2 := by
    intro p hp; simp only [η, dif_pos hp]; exact (hchoose p hp).choose_spec.2
  have hδ_pos : ∀ p ∈ Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2), 0 < δ p := by
    intro p hp
    have := hη_pos p hp
    have hden : 0 < 1 + 2 * (R + 1) := by linarith
    exact div_pos this hden
  let U : R3 × S2 → Set (R3 × S2) := fun p => Metric.ball p.1 (δ p) ×ˢ Metric.ball p.2 (δ p)
  have hU_open : ∀ p, IsOpen (U p) := fun p => isOpen_ball.prod isOpen_ball
  have hU_cover : Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2) ⊆
      ⋃ p ∈ Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2), U p := by
    intro p hp
    refine mem_biUnion hp ⟨mem_ball_self (hδ_pos p hp), mem_ball_self (hδ_pos p hp)⟩
  obtain ⟨Jset, hJset_sub, hJset_fin, hJset_cover⟩ :=
    hK.elim_finite_subcover_image (fun p _ => hU_open p) hU_cover
  let J : Finset (R3 × S2) := hJset_fin.toFinset
  have hJ_sub : ∀ p ∈ J, p ∈ Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2) := fun p hp =>
    hJset_sub (hJset_fin.mem_toFinset.mp hp)
  have hJ_cover : Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2) ⊆ ⋃ p ∈ J, U p := by
    intro q hq
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (hJset_cover hq)
    exact mem_biUnion (hJset_fin.mem_toFinset.mpr hp) hqp
  have hbracket : ∀ p ∈ J, ∀ q : R3 × S2, q ∈ U p →
      ∀ a_mem : q.1 ∈ Metric.closedBall (0 : R3) (R + 1),
      ∀ d : R3 × S2, d.1 ∈ Metric.closedBall (0 : R3) R →
        linePierces q.1 q.2 d → d ∈ thickEvent R p.1 p.2 (η p) := by
    intro p hp q hq hq_ball d hd hline
    rcases hline with ⟨t, ht⟩
    have hq_norm : ‖q.1‖ ≤ R + 1 := mem_closedBall_zero_iff.mp hq_ball
    have hx_norm : ‖q.1 + t • q.2.1‖ ≤ R + 1 := by
      have hc : ‖d.1‖ ≤ R := mem_closedBall_zero_iff.mp hd
      calc
        ‖q.1 + t • q.2.1‖ = ‖((q.1 + t • q.2.1) - d.1) + d.1‖ := by abel_nf
        _ ≤ ‖(q.1 + t • q.2.1) - d.1‖ + ‖d.1‖ := norm_add_le _ _
        _ ≤ 1 + R := add_le_add ht.2 hc
        _ = R + 1 := by ring
    have hqv1 : ‖q.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.2
    have ht_abs : |t| ≤ 2 * (R + 1) := by
      calc
        |t| = ‖t • q.2.1‖ := by rw [norm_smul, Real.norm_eq_abs, hqv1, mul_one]
        _ = ‖(q.1 + t • q.2.1) - q.1‖ := by congr 1; abel
        _ ≤ ‖q.1 + t • q.2.1‖ + ‖q.1‖ := norm_sub_le _ _
        _ ≤ (R + 1) + (R + 1) := add_le_add hx_norm hq_norm
        _ = 2 * (R + 1) := by ring
    refine ⟨hd, t, abs_le.mp ht_abs, q.1 + t • q.2.1, ht, ?_⟩
    have h1 : ‖p.1 - q.1‖ < δ p := by
      rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hq.1
    have h2 : ‖p.2.1 - q.2.1‖ < δ p := by
      rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hq.2
    have hvec : (p.1 + t • p.2.1) - (q.1 + t • q.2.1) = (p.1 - q.1) + t • (p.2.1 - q.2.1) := by
      rw [smul_sub]; abel
    have hden : 0 < 1 + 2 * (R + 1) := by linarith
    calc
      ‖(p.1 + t • p.2.1) - (q.1 + t • q.2.1)‖
        = ‖(p.1 - q.1) + t • (p.2.1 - q.2.1)‖ := by rw [hvec]
      _ ≤ ‖p.1 - q.1‖ + ‖t • (p.2.1 - q.2.1)‖ := norm_add_le _ _
      _ = ‖p.1 - q.1‖ + |t| * ‖p.2.1 - q.2.1‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ δ p + (2 * (R + 1)) * δ p := by
        have h2le : ‖p.2.1 - q.2.1‖ ≤ δ p := h2.le
        have hmul := mul_le_mul ht_abs h2le (norm_nonneg _) (by linarith)
        linarith
      _ = (1 + 2 * (R + 1)) * (η p / (1 + 2 * (R + 1))) := by simp only [δ]; ring
      _ = η p := mul_div_cancel₀ _ hden.ne'
  have htend_err : Tendsto (fun n : ℕ => (J.card : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
    have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hsq
  have hev_err : ∀ᶠ n : ℕ in atTop, (J.card : ℝ) / Real.sqrt (n : ℝ) ≤ ε / 2 :=
    htend_err.eventually (Iic_mem_nhds (half_pos hε))
  filter_upwards [hev_err, eventually_ge_atTop (1 : ℕ)] with n hn_err hn
  have : IsProbabilityMeasure (diskMeasure R) := isProbabilityMeasure_diskMeasure hR0
  have : IsProbabilityMeasure (disksMeasure R n) := isProbabilityMeasure_disksMeasure hR0 n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let E : R3 × S2 → Set (R3 × S2) := fun p => thickEvent R p.1 p.2 (η p)
  have hE_meas : ∀ p, MeasurableSet (E p) := fun p => (isClosed_thickEvent R p.1 p.2 (η p)).measurableSet
  let S_fn : (R3 × S2) → (Fin n → R3 × S2) → ℝ := fun p D =>
    |(∑ i : Fin n, (E p).indicator (fun _ => (1 : ℝ)) (D i)) -
      (n : ℝ) * (diskMeasure R (E p)).toReal|
  have hpt : ∀ D ∈ fullSet R n,
      (maxPiercings D : ℝ) ≤ (n : ℝ) * (limitingRate R + ε / 2) + ∑ p ∈ J, S_fn p D := by
    intro D hD
    by_cases h0 : maxPiercings D = 0
    · rw [h0, Nat.cast_zero]
      have h1 : 0 ≤ (n : ℝ) * (limitingRate R + ε / 2) := by
        have := limitingRate_pos hR; positivity
      have h2 : 0 ≤ ∑ p ∈ J, S_fn p D := Finset.sum_nonneg fun p _ => abs_nonneg _
      linarith
    · obtain ⟨a₀, v, hav⟩ := exists_line_attaining_maxPiercings D
      let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => linePierces a₀ v (D i)
      have hT_card : T.card = maxPiercings D := by
        rw [← hav]; unfold numPierced; congr 1
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hT_pierce : ∀ i ∈ T, linePierces a₀ v (D i) := fun i hi => (Finset.mem_filter.mp hi).2
      obtain ⟨a', ha', hiff, _⟩ := exists_bounded_line_of_pierces hD hT_ne a₀ v hT_pierce
      have hmem_K : (a', v) ∈ Metric.closedBall (0 : R3) (R + 1) ×ˢ (Set.univ : Set S2) :=
        ⟨ha', mem_univ v⟩
      obtain ⟨p, hpJ, hqU⟩ := mem_iUnion₂.mp (hJ_cover hmem_K)
      have hle_sum : (maxPiercings D : ℝ) ≤ ∑ i : Fin n, (E p).indicator (fun _ => (1 : ℝ)) (D i) := by
        rw [← hT_card, Finset.card_eq_sum_ones, Nat.cast_sum]
        have hsub : ∑ i ∈ T, (1 : ℝ) ≤ ∑ i ∈ Finset.univ, (E p).indicator (fun _ => (1 : ℝ)) (D i) := by
          calc
            ∑ i ∈ T, (1 : ℝ)
              ≤ ∑ i ∈ T, (E p).indicator (fun _ => (1 : ℝ)) (D i) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hline_a' : linePierces a' v (D i) := (hiff i).mpr (hT_pierce i hi)
                  have hdi : (D i).1 ∈ Metric.closedBall (0 : R3) R := (hD i (mem_univ i)).1
                  have hmemE : D i ∈ E p := hbracket p hpJ (a', v) hqU ha' (D i) hdi hline_a'
                  rw [Set.indicator_of_mem hmemE]
            _ ≤ ∑ i ∈ Finset.univ, (E p).indicator (fun _ => (1 : ℝ)) (D i) := by
                  refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
                  exact Set.indicator_nonneg (fun _ _ => by norm_num) _
        simpa using hsub
      have hq_lt : (diskMeasure R (E p)).toReal < limitingRate R + ε / 2 :=
        hη_lt p (hJ_sub p hpJ)
      have hS_le : S_fn p D ≤ ∑ p' ∈ J, S_fn p' D :=
        Finset.single_le_sum (f := fun p' => S_fn p' D) (fun p' _ => abs_nonneg _) hpJ
      have habs : (∑ i : Fin n, (E p).indicator (fun _ => (1 : ℝ)) (D i)) -
          (n : ℝ) * (diskMeasure R (E p)).toReal ≤ S_fn p D := le_abs_self _
      nlinarith
  have hS_int : ∀ p ∈ J, Integrable (S_fn p) (disksMeasure R n) := by
    intro p _
    have h1 : Integrable (fun D : Fin n → R3 × S2 =>
        ∑ i : Fin n, (E p).indicator (fun _ => (1 : ℝ)) (D i)) (disksMeasure R n) :=
      integrable_finsetSum _ fun i _ =>
        integrable_comp_eval (μ := fun _ : Fin n => diskMeasure R)
          ((integrable_const (1 : ℝ)).indicator (hE_meas p))
    exact (h1.sub (integrable_const _)).abs
  have hae_le : (fun D : Fin n → R3 × S2 => (maxPiercings D : ℝ)) ≤ᵐ[disksMeasure R n]
      fun D => (n : ℝ) * (limitingRate R + ε / 2) + ∑ p ∈ J, S_fn p D := by
    filter_upwards [compl_mem_ae_iff.mpr (disksMeasure_fullSet_compl hR0 n)] with D hD
    rw [compl_compl] at hD
    exact hpt D hD
  have hint_mono : expectedMaxPiercings R n ≤
      ∫ D, ((n : ℝ) * (limitingRate R + ε / 2) + ∑ p ∈ J, S_fn p D) ∂(disksMeasure R n) :=
    integral_mono_ae (integrable_maxPiercings hR0 n)
      ((integrable_const _).add (integrable_finsetSum _ hS_int)) hae_le
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hS_int),
    integral_const, integral_finsetSum _ hS_int] at hint_mono
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint_mono
  have hsum_bound : ∑ p ∈ J, ∫ D, S_fn p D ∂(disksMeasure R n) ≤ (J.card : ℝ) * Real.sqrt (n : ℝ) := by
    calc
      ∑ p ∈ J, ∫ D, S_fn p D ∂(disksMeasure R n)
        ≤ ∑ _p ∈ J, Real.sqrt (n : ℝ) :=
          Finset.sum_le_sum fun p _ => integral_abs_sum_sub_le hR0 hn (E p) (hE_meas p)
      _ = (J.card : ℝ) * Real.sqrt (n : ℝ) := by simp
  have hexp_le : expectedMaxPiercings R n ≤
      (n : ℝ) * (limitingRate R + ε / 2) + (J.card : ℝ) * Real.sqrt (n : ℝ) := by
    linarith
  have hdiv : expectedMaxPiercings R n / (n : ℝ) ≤
      limitingRate R + ε / 2 + (J.card : ℝ) / Real.sqrt (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hrhs : (limitingRate R + ε / 2 + (J.card : ℝ) / Real.sqrt (n : ℝ)) * (n : ℝ) =
        (n : ℝ) * (limitingRate R + ε / 2) + (J.card : ℝ) * Real.sqrt (n : ℝ) := by
      field_simp [hsq_pos.ne']
      nlinarith [hsq2]
    linarith
  linarith

private lemma main_proof :
    ∀ R : ℝ, 1 < R →
      0 < limitingRate R ∧
      limitingRate R < 1 ∧
      Tendsto (fun n : ℕ => expectedMaxPiercings R n / (n : ℝ))
        atTop (nhds (limitingRate R)) := by
  intro R hR
  refine ⟨limitingRate_pos hR, limitingRate_lt_one hR, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := expectedMaxPiercings_eventually_le hR (half_pos hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 : limitingRate R ≤ expectedMaxPiercings R n / (n : ℝ) :=
    expectedMaxPiercings_ge hR (le_trans (le_max_right N 1) hn)
  have h2 : expectedMaxPiercings R n / (n : ℝ) ≤ limitingRate R + ε / 2 :=
    hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.P_mo_287933

theorem OMA.solution : type_of% @OMA.S_mo_287933.main :=
  OMA.P_mo_287933.main_proof
