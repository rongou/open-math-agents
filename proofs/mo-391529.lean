import OMAStatements.S_mo_391529

open OMA.S_mo_391529
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff Pointwise

namespace OMA.P_mo_391529

lemma volumeFactor {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (e : E n ≃L[ℝ] V) (a : ℝ≥0) :
    ∃ c : ℝ≥0, 0 < c ∧ changedHausdorff e n a = c • hausdorff (E n) n a := by
  letI : FiniteDimensional ℝ V := e.toLinearEquiv.finiteDimensional
  have hv : Module.finrank ℝ V = n := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  haveI : (μH[(n : ℝ)] : Measure V).IsAddHaarMeasure := by
    rw [← hv]
    infer_instance
  haveI : (μH[(n : ℝ)] : Measure (E n)).IsAddHaarMeasure := by
    simpa only [finrank_euclideanSpace_fin] using
      (isAddHaarMeasure_hausdorffMeasure (E := E n))
  let m := (μH[(n : ℝ)] : Measure V).map e.symm
  letI : m.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map _
  let c := m.addHaarScalarFactor (μH[(n : ℝ)] : Measure (E n))
  refine ⟨c, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, ?_⟩
  have hm : m = c • (μH[(n : ℝ)] : Measure (E n)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  unfold changedHausdorff hausdorff
  rw [Measure.map_smul, show (μH[(n : ℝ)] : Measure V).map e.symm = m from rfl, hm,
    smul_comm a c]

lemma bounds {n d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (e : E n ≃L[ℝ] V) (a : ℝ≥0) :
    changedHausdorff e d a ≤ ((‖(e : E n →L[ℝ] V)‖₊ : ℝ≥0∞) ^ d) • hausdorff (E n) d a ∧
    hausdorff (E n) d a ≤ ((‖(e.symm : V →L[ℝ] E n)‖₊ : ℝ≥0∞) ^ d) • changedHausdorff e d a := by
  constructor <;> rw [Measure.le_iff] <;> intro s hs
  all_goals
    simp only [changedHausdorff, hausdorff, Measure.map_apply e.symm.continuous.measurable hs,
      ← e.image_eq_preimage_symm, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  · rw [mul_left_comm ((‖(e : E n →L[ℝ] V)‖₊ : ℝ≥0∞) ^ d)]
    gcongr
    simpa only [ENNReal.rpow_natCast] using e.lipschitz.hausdorffMeasure_image_le
      (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) s
  · rw [mul_left_comm ((‖(e.symm : V →L[ℝ] E n)‖₊ : ℝ≥0∞) ^ d)]
    gcongr
    simpa only [ENNReal.rpow_natCast, e.symm_image_image] using
      e.symm.lipschitz.hausdorffMeasure_image_le (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) (e '' s)

lemma transport : GreenTransport := by
  classical
  unfold GreenTransport
  intro n V _ _ _ _ e a b ha hb Ω normal
  dsimp only
  intro hf hgreen
  let ν₀ := (hausdorff (E (n + 1)) n b).restrict (frontier Ω)
  let ν := (changedHausdorff e n b).restrict (frontier Ω)
  haveI : SigmaFinite ν₀ := hf
  obtain ⟨c, hc, hμ⟩ := volumeFactor e a
  have hm : (changedHausdorff e (n + 1) a).restrict Ω =
      c • (hausdorff (E (n + 1)) (n + 1) a).restrict Ω := by rw [hμ, Measure.restrict_smul]
  obtain ⟨h₁, h₂⟩ := bounds (d := n) e b
  have h₁' : ν ≤ ((‖(e : E (n + 1) →L[ℝ] V)‖₊ : ℝ≥0∞) ^ n) • ν₀ := by
    simpa only [ν, ν₀, Measure.restrict_smul] using Measure.restrict_mono_measure h₁ (frontier Ω)
  have h₂' : ν₀ ≤ ((‖(e.symm : V →L[ℝ] E (n + 1))‖₊ : ℝ≥0∞) ^ n) • ν := by
    simpa only [ν, ν₀, Measure.restrict_smul] using Measure.restrict_mono_measure h₂ (frontier Ω)
  have hν : ν ≪ ν₀ := (Measure.absolutelyContinuous_of_le h₁').trans Measure.smul_absolutelyContinuous
  have hν₀ : ν₀ ≪ ν := (Measure.absolutelyContinuous_of_le h₂').trans Measure.smul_absolutelyContinuous
  haveI : SigmaFinite ν := by
    refine ⟨⟨⟨spanningSets ν₀, fun _ => trivial, fun i => ?_, iUnion_spanningSets ν₀⟩⟩⟩
    apply (Measure.le_iff'.mp h₁' _).trans_lt
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_spanningSets_lt_top ν₀ i)
  refine ⟨c, hc, hm, hν₀, hν, ?_, ?_⟩
  · filter_upwards [hν.ae_le (Measure.rnDeriv_pos hν₀), Measure.rnDeriv_lt_top ν₀ ν] with x hx hy
    exact mul_pos (by exact_mod_cast hc) (ENNReal.toReal_pos hx.ne' hy.ne)
  · intro f g hf hg
    rw [hm]
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    have H := hgreen f g hf hg
    let F := fun x => f x * inner ℝ (grad (closure Ω) g x) (normal x)
    have hF : (∫ x, f x * inner ℝ (grad (closure Ω) g x)
        (((c : ℝ) * (ν₀.rnDeriv ν x).toReal) • normal x) ∂ν) =
        (c : ℝ) * ∫ x, F x ∂ν₀ := by
      rw [← integral_toReal_rnDeriv_mul hν₀ (f := F), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [F, real_inner_smul_right]
      ring
    change _ = (∫ x, f x * inner ℝ (grad (closure Ω) g x)
        (((c : ℝ) * (ν₀.rnDeriv ν x).toReal) • normal x) ∂ν) - _
    rw [hF]
    dsimp [F, ν₀] at *
    rw [H]
    ring

lemma diskUnique : UniqueDiffOn ℝ (closure unitDisk) := by
  rw [unitDisk, closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  exact ⟨0, mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) Metric.ball_subset_closedBall)⟩

lemma diskSmooth : ContDiff ℝ ∞ diskQuadratic :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

lemma diskGrad : EqOn (grad (closure unitDisk) diskQuadratic) id (closure unitDisk) := by
  intro x hx
  have h := diskSmooth.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  ext i
  simp only [grad, PiLp.toLp_apply, id_eq]
  rw [(h x).fderivWithin (diskUnique x hx)]
  unfold diskQuadratic
  rw [fderiv_const_mul (by exact (contDiff_norm_sq ℝ (n := 1)).differentiable (by simp) x),
    fderiv_norm_sq_apply]
  simp [EuclideanSpace.inner_single_right]

lemma diskLap (x : E 2) (hx : x ∈ closure unitDisk) :
    laplacian (closure unitDisk) diskQuadratic x = 2 := by
  unfold laplacian
  rw [fderivWithin_congr' diskGrad hx, fderivWithin_id (diskUnique x hx)]
  simp [EuclideanSpace.single]

lemma dilation (d : ℕ) (a : ℝ≥0) :
    changedHausdorff diskDilation d a = (2 : ℝ≥0) ^ d • hausdorff (E 2) d a := by
  ext s hs
  rw [changedHausdorff, Measure.map_apply diskDilation.symm.continuous.measurable hs,
    ← diskDilation.image_eq_preimage_symm]
  have H : diskDilation '' s = (2 : ℝ) • s := by
    have Hf : (diskDilation : E 2 → E 2) = fun x => (2 : ℝ) • x := by
      funext x
      simp [diskDilation]
    rw [Hf, Set.image_smul]
  rw [H]
  simp only [hausdorff, Measure.smul_apply, Measure.hausdorffMeasure_smul₀
    (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) (by norm_num : (2 : ℝ) ≠ 0),
    NNReal.smul_def, smul_eq_mul, NNReal.rpow_natCast]
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow, Real.nnnorm_ofNat, ENNReal.coe_ofNat]
  ac_rfl

lemma disk : UnitDiskFluxObstruction := by
  refine ⟨diskSmooth, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, diskGrad (frontier_subset_closure hx)⟩
    have hx' := Metric.frontier_ball_subset_sphere hx
    simpa [Metric.mem_sphere, dist_zero_right] using hx'
  · intro a b ha hb
    dsimp only
    have hμ := dilation 2 a
    have hν := dilation 1 b
    norm_num at hμ hν
    have hμ' : (changedHausdorff diskDilation 2 a).restrict unitDisk =
        (4 : ℝ≥0) • (hausdorff (E 2) 2 a).restrict unitDisk := by rw [hμ, Measure.restrict_smul]
    have hν' : (changedHausdorff diskDilation 1 b).restrict (frontier unitDisk) =
        (2 : ℝ≥0) • (hausdorff (E 2) 1 b).restrict (frontier unitDisk) := by rw [hν, Measure.restrict_smul]
    let m := hausdorff (E 2) 2 a
    haveI : (μH[((2 : ℕ) : ℝ)] : Measure (E 2)).IsAddHaarMeasure := by
      simpa only [finrank_euclideanSpace_fin] using (isAddHaarMeasure_hausdorffMeasure (E := E 2))
    haveI : m.IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul _ ha.ne'
    have hp : 0 < m unitDisk := Metric.isOpen_ball.measure_pos m (Metric.nonempty_ball.mpr zero_lt_one)
    have ht : m unitDisk < (∞ : ℝ≥0∞) := (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : E 2) 1).measure_lt_top
    have hl : (∫ x, laplacian (closure unitDisk) diskQuadratic x ∂m.restrict unitDisk) =
        ∫ _ : E 2, (2 : ℝ) ∂m.restrict unitDisk := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := m) Metric.isOpen_ball.measurableSet] with x hx
      exact diskLap x (subset_closure hx)
    have hb' : 0 < (∫ x, laplacian (closure unitDisk) diskQuadratic x ∂m.restrict unitDisk) := by
      rw [hl, integral_const, measureReal_def, Measure.restrict_apply_univ]
      exact mul_pos (ENNReal.toReal_pos hp.ne' ht.ne) (by norm_num)
    refine ⟨hμ', hν', hb', ?_⟩
    intro h₀ h
    rw [hμ', hν'] at h
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h
    norm_num at h
    have hz (x : E 2) : grad (closure unitDisk) (fun _ => 1) x = 0 := by
      ext i
      simp [grad, PiLp.toLp_apply, fderivWithin_const_apply]
    simp only [hz, inner_zero_left, integral_zero, mul_zero, zero_sub] at h₀ h
    dsimp [m] at hb'
    linarith

end OMA.P_mo_391529

theorem OMA.solution : type_of% @OMA.S_mo_391529.main :=
  ⟨OMA.P_mo_391529.transport, OMA.P_mo_391529.disk⟩
