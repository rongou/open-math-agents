import OMAStatements.S_mo_259014

/-
Crux.
  ∀ (n m : ℕ), 2 ≤ n → 0 < m →
    ∃ A : ℝ, 0 < A ∧
      ∀ (u : Space n → Space m) (h : Space n → Hessian n m),
        LocallyIntegrable u volume → LocallyIntegrable h volume →
        bmoSeminorm u < ⊤ → IsWeakHessian u h →
        ∃ g : Space n → Gradient n m,
          AEStronglyMeasurable g volume ∧ IsWeakGradient u g ∧
          ∀ r : ℝ, 0 < r → ∀ t : ℝ, 0 < t →
            ∃ v : Space n → ℝ≥0∞, Measurable v ∧
              (∀ᵐ x ∂volume, ‖g x‖ₑ ≤
                ENNReal.ofReal (A * (bmoSeminorm u).toReal / r + r * t) + v x) ∧
              (∫⁻ x, v x) ≤ ENNReal.ofReal r *
                ∫⁻ x in {x | t < ‖h x‖}, ENNReal.ofReal ‖h x‖
-/

open MeasureTheory Set Filter Function
open scoped ENNReal Topology Pointwise Distributions ContDiff
open OMA.S_mo_259014

private noncomputable def shiftTest {n : ℕ} (a : Space n) (φ : Test n) : Test n where
  toFun := fun x => φ (x - a)
  contDiff' := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' := by
    change HasCompactSupport (fun x => φ (x + -a))
    exact φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-a))
  tsupport_subset' := by simp

private noncomputable def dirTest {n : ℕ} (a : Space n) (φ : Test n) : Test n :=
  TestFunction.lineDerivCLM ℝ a φ

private theorem dirTest_apply {n : ℕ} (a : Space n) (φ : Test n) (x : Space n) :
    dirTest a φ x = fderiv ℝ (φ : Space n → ℝ) x a := by
  rw [dirTest, TestFunction.lineDerivCLM_apply,
    (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  simp

private theorem derivTestAlong {n : ℕ} (a x : Space n) (φ : Test n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => φ (x + u • a)) (dirTest a φ (x + t • a)) t := by
  rw [dirTest_apply]
  exact (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (by simpa only [Pi.add_def, id_eq, zero_add, one_smul] using
      (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const a))

private theorem taylorTest {n : ℕ} (a x : Space n) (φ : Test n) :
    φ (x + a) - φ x - dirTest a φ x =
      ∫ t in (0 : ℝ)..1, (1 - t) * dirTest a (dirTest a φ) (x + t • a) := by
  let f := fun t : ℝ => φ (x + t • a)
  let g := fun t : ℝ => dirTest a φ (x + t • a)
  let h := fun t : ℝ => dirTest a (dirTest a φ) (x + t • a)
  have hc : Continuous fun t : ℝ => x + t • a := by fun_prop
  have hg : Continuous g := (dirTest a φ).continuous.comp hc
  have hh : Continuous h := (dirTest a (dirTest a φ)).continuous.comp hc
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => derivTestAlong a x φ t) (hg.intervalIntegrable _ _)
      (a := (0 : ℝ)) (b := 1)
  have hj := intervalIntegral.integral_deriv_mul_eq_sub
    (fun t _ => (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    (fun t _ => derivTestAlong a x (dirTest a φ) t)
    ((continuous_const (y := (0 : ℝ) - 1)).intervalIntegrable 0 1)
    (hh.intervalIntegrable 0 1)
      (a := (0 : ℝ)) (b := 1)
  change (∫ t in (0 : ℝ)..1, (0 - 1) * g t + (1 - t) * h t) =
     (1 - 1) * g 1 - (1 - 0) * g 0 at hj
  have hh' : Continuous (fun t : ℝ => (1 - t) * h t) := (continuous_const.sub continuous_id).mul hh
  simp only [zero_sub, neg_one_mul, sub_self, zero_mul, sub_zero, one_mul, zero_sub] at hj
  have hgi : IntervalIntegrable (fun t => -g t) volume 0 1 := hg.neg.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hgi (hh'.intervalIntegrable 0 1),
    intervalIntegral.integral_neg, hi] at hj
  simp only [g, zero_smul, add_zero, one_smul] at hj
  change φ (x + a) - φ x - dirTest a φ x = _
  linarith

private theorem dirTest_shift {n : ℕ} (a b : Space n) (φ : Test n) (x : Space n) :
    dirTest a (shiftTest b φ) x = dirTest a φ (x - b) := by
  rw [dirTest_apply, dirTest_apply]
  have hf : HasFDerivAt (φ : Space n → ℝ) (fderiv ℝ (φ : Space n → ℝ) (x - b)) (x - b) :=
    (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact congrArg (fun l : Space n →L[ℝ] ℝ => l a)
    (hf.comp x ((hasFDerivAt_id x).sub_const b)).fderiv

private theorem dirTest_basis {n : ℕ} (a : Space n) (φ : Test n) (x : Space n) :
    dirTest a φ x = ∑ j : Fin n, a j * testPartial j φ x := by
  have ha : a = ∑ j : Fin n, a j • (EuclideanSpace.single j (1 : ℝ) : Space n) := by
    ext j
    simp [PiLp.smul_apply, EuclideanSpace.single_apply, Pi.single_apply, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [dirTest_apply]
  conv_lhs => rw [ha]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul]
  rw [← dirTest_apply]; rfl

private theorem dirTest_basis_eq {n : ℕ} (a : Space n) (φ : Test n) :
    dirTest a φ = ∑ j : Fin n, a j • testPartial j φ := by
  ext x
  rw [dirTest_basis]
  simp

private theorem dirTest_twice {n : ℕ} (a : Space n) (φ : Test n) (x : Space n) :
    dirTest a (dirTest a φ) x =
      ∑ j : Fin n, ∑ l : Fin n, (a j * a l) * testPartial l (testPartial j φ) x := by
  conv_lhs => arg 1; arg 2; rw [dirTest_basis_eq]
  unfold dirTest
  rw [map_sum]
  simp only [map_smul, map_sum, Finset.sum_apply, FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change a j * dirTest a (testPartial j φ) x = _
  rw [dirTest_basis, Finset.mul_sum]
  simp_rw [mul_assoc]

private theorem taylorTestCoords {n : ℕ} (a x : Space n) (φ : Test n) :
    φ (x - a) - φ x + (∑ j : Fin n, a j * testPartial j φ x) =
      ∫ t in (0 : ℝ)..1, ∑ jl : Fin n × Fin n,
        ((1 - t) * a jl.1 * a jl.2) * testPartial jl.2 (testPartial jl.1 φ) (x - t • a) := by
  have h := taylorTest (-a) x φ
  rw [dirTest_basis] at h
  simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add,
    smul_neg, ← sub_eq_add_neg] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [dirTest_twice, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [PiLp.neg_apply, neg_mul_neg, smul_neg, ← sub_eq_add_neg]
  ring

private theorem cubeOpen {n : ℕ} (a : Space n) (r : ℝ) : IsOpen (cube a r) := by
  have heq : cube a r = ⋂ i : Fin n, {x : Space n | |x i - a i| < r} := by
    ext x
    simp [cube]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (((PiLp.continuous_apply 2 _ i).sub continuous_const).abs) continuous_const

private theorem cubeVolume {n : ℕ} (a : Space n) (r : ℝ) :
    volume (cube a r) = ENNReal.ofReal (2 * r) ^ n := by
  have hm := PiLp.volume_preserving_toLp (Fin n)
  rw [← hm.map_eq, Measure.map_apply hm.measurable (cubeOpen a r).measurableSet]
  have heq : (WithLp.toLp 2 : (Fin n → ℝ) → Space n) ⁻¹' cube a r =
      univ.pi (fun i => Ioo (a i - r) (a i + r)) := by
    ext x
    simp only [mem_preimage, cube, mem_setOf_eq, PiLp.toLp_apply, Set.mem_pi, mem_univ,
      true_implies, mem_Ioo, abs_lt]
    apply forall_congr'
    intro i
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [heq, volume_pi_pi]
  simp only [Real.volume_Ioo, show ∀ i : Fin n, a i + r - (a i - r) = 2 * r by
    intro i; ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem cubeBounded {n : ℕ} (a : Space n) (r : ℝ) :
    cube a r ⊆ Metric.closedBall a (Real.sqrt ((n : ℝ) * r ^ 2)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  calc
    (∑ i : Fin n, |x i - a i| ^ 2) ≤ ∑ _i : Fin n, r ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i).le _
    _ = _ := by simp

private theorem integrableOnCube {n m : ℕ} {u : Space n → Space m}
    (hu : LocallyIntegrable u volume) (a : Space n) (r : ℝ) :
    IntegrableOn u (cube a r) volume :=
  (hu.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set (cubeBounded a r)

private theorem meanOscillation_le {n m : ℕ} (u : Space n → Space m)
    (a : Space n) {r : ℝ} (hr : 0 < r) (hb : bmoSeminorm u < ⊤) :
    meanOscillation u a r ≤ (bmoSeminorm u).toReal := by
  have h : ENNReal.ofReal (meanOscillation u a r) ≤ bmoSeminorm u := by
    unfold bmoSeminorm
    exact le_iSup_of_le a (le_iSup_of_le ⟨r, hr⟩ le_rfl)
  by_cases hp : 0 ≤ meanOscillation u a r
  · simpa only [ENNReal.toReal_ofReal hp] using ENNReal.toReal_mono hb.ne h
  · exact (le_of_lt (lt_of_not_ge hp)).trans ENNReal.toReal_nonneg

private theorem submean_le {n m : ℕ} {u : Space n → Space m}
    {a b : Space n} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hu : LocallyIntegrable u volume) (hb : bmoSeminorm u < ⊤)
    (hsub : cube a r ⊆ cube b R) :
    ‖average (volume.restrict (cube a r)) u - average (volume.restrict (cube b R)) u‖ ≤
      (R / r) ^ n * (bmoSeminorm u).toReal := by
  let μ := (volume : Measure (Space n)).restrict (cube a r)
  let ν := (volume : Measure (Space n)).restrict (cube b R)
  let c := average ν u
  have hμ : μ.real univ = (2 * r) ^ n := by
    simp [μ, Measure.real, cubeVolume, ENNReal.toReal_pow, hr.le]
  have hν : ν.real univ = (2 * R) ^ n := by
    simp [ν, Measure.real, cubeVolume, ENNReal.toReal_pow, hR.le]
  have hf : Integrable u μ := integrableOnCube hu a r
  have hfinμ : IsFiniteMeasure μ := by
    constructor
    rw [show μ univ = volume (cube a r) by simp [μ], cubeVolume]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  letI := hfinμ
  letI : IsFiniteMeasure ν := by
    constructor
    rw [show ν univ = volume (cube b R) by simp [ν], cubeVolume]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hg : Integrable (fun x => ‖u x - c‖) ν :=
    ((integrableOnCube hu b R).sub (integrable_const c)).norm
  have hmul : (μ.real univ)⁻¹ * ν.real univ = (R / r) ^ n := by
    rw [hμ, hν, ← inv_pow, ← mul_pow]
    congr 1
    field_simp
  change ‖average μ u - c‖ ≤ _
  rw [average_eq]
  have hlin : (μ.real univ)⁻¹ • (∫ x, u x ∂μ) - c =
      (μ.real univ)⁻¹ • (∫ x, u x - c ∂μ) := by
    rw [integral_sub hf (integrable_const _), integral_const, smul_sub, smul_smul,
      inv_mul_cancel₀ (by rw [hμ]; positivity), one_smul]
  rw [hlin, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (μ.real univ)⁻¹ * ∫ x, ‖u x - c‖ ∂μ := by
      gcongr
      exact norm_integral_le_integral_norm _
    _ ≤ (μ.real univ)⁻¹ * ∫ x, ‖u x - c‖ ∂ν := by
      exact mul_le_mul_of_nonneg_left
        (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
          (ae_of_all _ fun x => norm_nonneg _) hg) (by positivity)
    _ = (R / r) ^ n * meanOscillation u b R := by
      unfold meanOscillation
      rw [average_eq]
      change _ = _ * ((ν.real univ)⁻¹ * ∫ x, ‖u x - c‖ ∂ν)
      rw [← hmul, mul_assoc, ← mul_assoc (ν.real univ),
        mul_inv_cancel₀ (by rw [hν]; positivity), one_mul]
    _ ≤ _ := by gcongr; exact meanOscillation_le u b hR hb

private theorem cubeShiftLe {n : ℕ} (a : Space n) {r : ℝ} (hr : 0 < r) (i : Fin n) :
    cube (a + r • EuclideanSpace.single i 1) r ⊆ cube a (2 * r) := by
  intro x hx j
  have h := hx j
  change |x j - ((a + r • EuclideanSpace.single i (1 : ℝ)) : Space n) j| < r at h
  change |x j - a j| < 2 * r
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply] at h
  rw [abs_lt] at h ⊢
  split_ifs at h with hij <;>
    simp only [mul_one, mul_zero, add_zero] at h <;> constructor <;> linarith

private theorem translatedMeanBound {n m : ℕ} {u : Space n → Space m}
    (hu : LocallyIntegrable u volume) (hb : bmoSeminorm u < ⊤)
    (x : Space n) {r : ℝ} (hr : 0 < r) (i : Fin n) :
    ‖average (volume.restrict (cube (x + r • EuclideanSpace.single i 1) r)) u -
      average (volume.restrict (cube x r)) u‖ ≤
        (2 : ℝ) ^ (n + 1) * (bmoSeminorm u).toReal := by
  let a := average (volume.restrict (cube (x + r • EuclideanSpace.single i 1) r)) u
  let b := average (volume.restrict (cube x r)) u
  let c := average (volume.restrict (cube x (2 * r))) u
  have h₁ := submean_le hr (show 0 < 2*r by positivity) hu hb (cubeShiftLe x hr i)
  have h₂ := submean_le hr (show 0 < 2*r by positivity) hu hb
    (show cube x r ⊆ cube x (2*r) from fun z hz j => (hz j).trans (by linarith))
  rw [mul_div_cancel_right₀ _ hr.ne'] at h₁ h₂
  change ‖a - c‖ ≤ _ at h₁
  change ‖b - c‖ ≤ _ at h₂
  change ‖a - b‖ ≤ _
  calc
    ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
      simpa only [dist_eq_norm] using dist_triangle_right a b c
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by rw [pow_succ]; ring

private noncomputable def unitCubeMeasure (n : ℕ) : Measure (Space n) :=
  (ENNReal.ofReal (2 : ℝ) ^ n)⁻¹ • volume.restrict (cube 0 1)

private theorem unitCubeProbability (n : ℕ) : IsProbabilityMeasure (unitCubeMeasure n) := by
  constructor
  have hp : ENNReal.ofReal (2 : ℝ) ^ n ≠ 0 := by positivity
  have ht : ENNReal.ofReal (2 : ℝ) ^ n ≠ ⊤ :=
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  simp only [unitCubeMeasure, Measure.smul_apply, Measure.restrict_apply_univ, cubeVolume, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel hp ht

private theorem unitCube_mem (n : ℕ) : ∀ᵐ y ∂unitCubeMeasure n, y ∈ cube 0 1 := by
  apply (Measure.smul_absolutelyContinuous (c := (ENNReal.ofReal (2 : ℝ) ^ n)⁻¹)).ae_le
  exact ae_restrict_mem (cubeOpen (0 : Space n) 1).measurableSet

private theorem mapUnitCube {n : ℕ} (a : Space n) {r : ℝ} (hr : 0 < r) :
    Measure.map (fun y : Space n => a + r • y) (unitCubeMeasure n) =
      (volume (cube a r))⁻¹ • volume.restrict (cube a r) := by
  have hm : Measurable (fun y : Space n => a + r • y) := by fun_prop
  have hsc : Measurable (fun y : Space n => r • y) := by fun_prop
  have hadd : Measurable (fun y : Space n => a + y) := by fun_prop
  have hs : (fun y : Space n => a + r • y) ⁻¹' cube a r = cube 0 1 := by
    ext y
    simp only [mem_preimage, cube, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      add_sub_cancel_left, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos hr]
    apply forall_congr'
    intro i
    simpa only [mul_one] using (show r * |y i| < r * 1 ↔ |y i| < 1 from
      ⟨fun h => lt_of_mul_lt_mul_left h hr.le, fun h => mul_lt_mul_of_pos_left h hr⟩)
  unfold unitCubeMeasure
  rw [Measure.map_smul, ← hs, ← Measure.restrict_map hm (cubeOpen a r).measurableSet]
  rw [show (fun y : Space n => a + r • y) = (fun y => a + y) ∘ (fun y => r • y) by rfl,
    ← Measure.map_map hadd hsc, Measure.map_addHaar_smul volume hr.ne', Measure.map_smul,
    map_add_left_eq_self, Measure.restrict_smul, smul_smul, cubeVolume,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity : 0 < (r ^ n)⁻¹)]
  congr 1
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← mul_inv, ← mul_pow,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]

private theorem integralUnitCube {n m : ℕ} {u : Space n → Space m} (hu : Measurable u)
    (a : Space n) {r : ℝ} (hr : 0 < r) :
    (∫ y, u (a + r • y) ∂unitCubeMeasure n) = average (volume.restrict (cube a r)) u := by
  have hm : Measurable (fun y : Space n => a + r • y) := by fun_prop
  rw [← integral_map hm.aemeasurable hu.aestronglyMeasurable, mapUnitCube a hr, average_eq',
    Measure.restrict_apply_univ]

private theorem norm_le_sum_coordinates {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i : ι, ‖x i‖ := by
  classical
  have hx : (∑ i : ι, x i • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι)) = x := by
    ext i
    simp [PiLp.smul_apply, EuclideanSpace.single_apply, Pi.single_apply, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [← hx] at ⊢
  conv_rhs => rw [hx]
  exact (norm_sum_le _ _).trans_eq (by
    simp [norm_smul, EuclideanSpace.norm_single])

private theorem bmoCongr {n m : ℕ} {u v : Space n → Space m} (he : u =ᵐ[volume] v) :
    bmoSeminorm u = bmoSeminorm v := by
  unfold bmoSeminorm
  congr 1
  funext a
  congr 1
  funext r
  unfold meanOscillation
  have he' := ae_restrict_of_ae (s := cube a ↑r) he
  dsimp only
  rw [average_congr he']
  congr 1
  apply average_congr
  filter_upwards [he'] with x hx
  rw [hx]

private theorem weakHessianCongr {n m : ℕ} {u v : Space n → Space m}
    {h h' : Space n → Hessian n m} (hu : u =ᵐ[volume] v) (hh : h =ᵐ[volume] h')
    (hwh : IsWeakHessian u h) : IsWeakHessian v h' := by
  intro i j k φ
  calc
    _ = ∫ x, h x (i, j, k) * φ x := by
      apply integral_congr_ae
      filter_upwards [hh] with x hx using by rw [hx]
    _ = _ := hwh i j k φ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx using by rw [hx]

private theorem weakGradientCongr {n m : ℕ} {u v : Space n → Space m}
    {g g' : Space n → Gradient n m} (hu : u =ᵐ[volume] v) (hg : g =ᵐ[volume] g')
    (hw : IsWeakGradient u g) : IsWeakGradient v g' := by
  intro i k φ
  calc
    _ = ∫ x, g x (i, k) * φ x := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx using by rw [hx]
    _ = _ := hw i k φ
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hu] with x hx using by rw [hx]

private theorem weakGradientUnique {n m : ℕ} {u : Space n → Space m}
    {g g' : Space n → Gradient n m}
    (hg : ∀ i k, LocallyIntegrable (fun x => g x (i,k)) volume)
    (hg' : ∀ i k, LocallyIntegrable (fun x => g' x (i,k)) volume)
    (hw : IsWeakGradient u g) (hw' : IsWeakGradient u g') :
    g =ᵐ[volume] g' := by
  have hae (i : Fin n) (k : Fin m) : (fun x => g x (i,k)) =ᵐ[volume] fun x => g' x (i,k) := by
    refine ae_eq_of_integral_contDiff_smul_eq (hg i k) (hg' i k) (fun q hq hc => ?_)
    let φ : Test n := ⟨q, hq, hc, by simp⟩
    have he : (∫ x, g x (i,k) * q x) = ∫ x, g' x (i,k) * q x :=
      (hw i k φ).trans (hw' i k φ).symm
    simpa only [smul_eq_mul, mul_comm (q _)] using he
  filter_upwards [ae_all_iff.mpr (fun i : Fin n × Fin m => hae i.1 i.2)] with x hx
  ext i
  exact hx i

private theorem weightedTranslationTail {n : ℕ} {ι : Type*} [Fintype ι]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (z : Y → Space n) (hz : Measurable z)
    (w : Y → ℝ) (W : ℝ) (hW : 0 ≤ W) (hw : ∀ᵐ y ∂ν, ‖w y‖ ≤ W)
    (h : Space n → EuclideanSpace ℝ ι) (hh : Measurable h) (i : ι)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ v : Space n → ℝ≥0∞, Measurable v ∧
      (∀ x, ‖∫ y, w y * h (x + z y) i ∂ν‖ₑ ≤ ENNReal.ofReal (W * t) + v x) ∧
      (∫⁻ x, v x) = ENNReal.ofReal W * ∫⁻ x in {x | t < ‖h x‖}, ENNReal.ofReal ‖h x‖ := by
  let S := {x | t < ‖h x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hh.norm
  let H : Space n → ℝ≥0∞ := S.indicator (fun x => ENNReal.ofReal ‖h x‖)
  have hH : Measurable H := hh.norm.ennreal_ofReal.indicator hS
  let V : Space n → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal W * H (x + z y) ∂ν
  have hV : Measurable (fun p : Space n × Y => ENNReal.ofReal W * H (p.1 + z p.2)) :=
    measurable_const.mul (hH.comp (measurable_fst.add (hz.comp measurable_snd)))
  refine ⟨V, hV.lintegral_prod_right', ?_, ?_⟩
  · intro x
    apply (enorm_integral_le_lintegral_enorm _).trans
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (W * t) + ENNReal.ofReal W * H (x + z y) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hw] with y hy
        have hnorm : ‖h (x + z y) i‖ ≤ ‖h (x + z y)‖ := PiLp.norm_apply_le _ _
        have hbound : ‖w y * h (x + z y) i‖ ≤ W * ‖h (x + z y)‖ := by
          rw [norm_mul]
          exact mul_le_mul hy hnorm (norm_nonneg _) hW
        rw [← ofReal_norm]
        by_cases hs : x + z y ∈ S
        · rw [show H (x + z y) = ENNReal.ofReal ‖h (x + z y)‖ from indicator_of_mem hs _,
            ← ENNReal.ofReal_mul hW]
          exact (ENNReal.ofReal_le_ofReal hbound).trans le_add_self
        · rw [show H (x + z y) = 0 from indicator_of_notMem hs _, mul_zero, add_zero]
          exact ENNReal.ofReal_le_ofReal (hbound.trans (mul_le_mul_of_nonneg_left
            (le_of_not_gt hs) hW))
      _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  · unfold V
    rw [lintegral_lintegral_swap hV.aemeasurable]
    have houter (y : Y) :
        (∫⁻ x : Space n, ENNReal.ofReal W * H (x + z y)) =
          ENNReal.ofReal W * ∫⁻ x : Space n, H x := by
      have hm : Measurable (fun x : Space n => H (x + z y)) :=
        hH.comp (measurable_id.add measurable_const)
      rw [lintegral_const_mul _ hm]
      congr 1
      exact lintegral_add_right_eq_self H (z y)
    simp_rw [houter, lintegral_const, measure_univ, mul_one]
    rw [lintegral_indicator hS]

private theorem integrableWeightedTranslate {n : ℕ}
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {f : Space n → ℝ} (hf : Measurable f) (hl : LocallyIntegrable f volume)
    {z : Y → Space n} (hz : Measurable z) {L : Set (Space n)} (hL : IsCompact L)
    (hzL : ∀ᵐ y ∂ν, z y ∈ L)
    {w : Y → ℝ} (hw : Measurable w) (W : ℝ) (hwW : ∀ᵐ y ∂ν, ‖w y‖ ≤ W)
    {q : Space n → ℝ} (hq : Measurable q) (Q : ℝ) (hqQ : ∀ x, ‖q x‖ ≤ Q)
    {K : Set (Space n)} (hK : IsCompact K) (hqK : ∀ x ∉ K, q x = 0) :
    Integrable (fun p : Space n × Y => q p.1 * (w p.2 * f (p.1 + z p.2)))
      (volume.prod ν) := by
  let F : Space n → ℝ := (K + L).indicator (fun x => ‖f x‖)
  have hF : Integrable F volume :=
    (integrable_indicator_iff (hK.add hL).measurableSet).2
      (hl.integrableOn_isCompact (hK.add hL)).norm
  have hmeas : Measurable
      (fun p : Space n × Y => q p.1 * (w p.2 * f (p.1 + z p.2))) :=
    (hq.comp measurable_fst).mul ((hw.comp measurable_snd).mul
      (hf.comp (measurable_fst.add (hz.comp measurable_snd))))
  have hbound : ∀ᵐ y ∂ν, ∀ x, ‖q x * (w y * f (x + z y))‖ ≤ (Q * W) * F (x + z y) := by
    filter_upwards [hzL, hwW] with y hy hyw x
    have hQ : 0 ≤ Q := (norm_nonneg _).trans (hqQ x)
    have hW : 0 ≤ W := (norm_nonneg _).trans hyw
    by_cases hx : x ∈ K
    · rw [show F (x + z y) = ‖f (x + z y)‖ from
        indicator_of_mem (mem_add.mpr ⟨x, hx, z y, hy, rfl⟩) _, norm_mul, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hqQ x) hyw (norm_nonneg _) hQ) (norm_nonneg _)
    · rw [hqK x hx, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hQ hW) (indicator_nonneg (fun x hx => norm_nonneg _) _)
  have hmaj (y : Y) : Integrable (fun x => (Q * W) * F (x + z y)) volume :=
    (hF.comp_add_right (z y)).const_mul _
  have hslice : ∀ᵐ y ∂ν, Integrable (fun x => q x * (w y * f (x + z y))) volume := by
    filter_upwards [hbound] with y hy
    exact (hmaj y).mono'
      (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall hy)
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨hslice, ?_⟩
  apply (integrable_const ((Q * W) * ∫ x, F x)).mono'
  · exact hmeas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  · filter_upwards [hslice, hbound] with y hy hyb
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ x, (Q * W) * F (x + z y) := integral_mono hy.norm (hmaj y) hyb
      _ = _ := by rw [integral_const_mul, integral_add_right_eq_self]

private theorem translatePairing {n : ℕ}
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {f : Space n → ℝ} (hf : Measurable f) (hl : LocallyIntegrable f volume)
    {z : Y → Space n} (hz : Measurable z) {L : Set (Space n)} (hL : IsCompact L)
    (hzL : ∀ᵐ y ∂ν, z y ∈ L)
    {w : Y → ℝ} (hw : Measurable w) (W : ℝ) (hwW : ∀ᵐ y ∂ν, ‖w y‖ ≤ W)
    {q : Space n → ℝ} (hq : Continuous q) (hqK : HasCompactSupport q) :
    (∫ x, (∫ y, w y * f (x + z y) ∂ν) * q x) =
      ∫ y, w y * (∫ x, f x * q (x - z y)) ∂ν := by
  obtain ⟨Q, hQ⟩ := hqK.exists_bound_of_continuous hq
  have hint := integrableWeightedTranslate ν hf hl hz hL hzL hw W hwW
    hq.measurable Q hQ hqK.isCompact
    (fun x hx => notMem_support.mp (fun h => hx (subset_tsupport _ h)))
  calc
    _ = ∫ x, ∫ y, q x * (w y * f (x + z y)) ∂ν := by
      simp_rw [integral_const_mul, mul_comm (q _)]
    _ = ∫ y, (∫ x : Space n, q x * (w y * f (x + z y))) ∂ν :=
      integral_integral_swap hint
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [show (fun x => q x * (w y * f (x + z y))) =
          (fun x => (w y * (f x * q (x - z y)))) ∘ (fun x => x + z y) by
        funext x
        simp only [comp_apply, add_sub_cancel_right]
        ring]
      exact (integral_add_right_eq_self (fun x : Space n => w y * (f x * q (x - z y))) (z y)).trans (integral_const_mul _ _)

private theorem locallyIntegrableWeightedTranslate {n : ℕ}
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {f : Space n → ℝ} (hf : Measurable f) (hl : LocallyIntegrable f volume)
    {z : Y → Space n} (hz : Measurable z) {L : Set (Space n)} (hL : IsCompact L)
    (hzL : ∀ᵐ y ∂ν, z y ∈ L)
    {w : Y → ℝ} (hw : Measurable w) (W : ℝ) (hwW : ∀ᵐ y ∂ν, ‖w y‖ ≤ W) :
    LocallyIntegrable (fun x => ∫ y, w y * f (x + z y) ∂ν) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  let q := K.indicator (fun _ : Space n => (1 : ℝ))
  have hq : Measurable q := measurable_const.indicator hK.measurableSet
  have hqQ : ∀ x, ‖q x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ K <;> simp [q, hx]
  have hqK : ∀ x ∉ K, q x = 0 := fun x hx => indicator_of_notMem hx _
  have hi := (integrableWeightedTranslate ν hf hl hz hL hzL hw W hwW hq 1 hqQ hK hqK).integral_prod_left
  rw [← integrable_indicator_iff hK.measurableSet]
  have he : K.indicator (fun x => ∫ y, w y * f (x + z y) ∂ν) =
      fun x => ∫ y, q x * (w y * f (x + z y)) ∂ν := by
    funext x
    rw [integral_const_mul]
    by_cases hx : x ∈ K <;> simp [q, hx]
  rw [he]
  exact hi

private theorem integrableWeightedShiftTest {n : ℕ}
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {f : Space n → ℝ} (hf : Measurable f) (hl : LocallyIntegrable f volume)
    {z : Y → Space n} (hz : Measurable z) {L : Set (Space n)} (hL : IsCompact L)
    (hzL : ∀ᵐ y ∂ν, z y ∈ L)
    {w : Y → ℝ} (hw : Measurable w) (W : ℝ) (hwW : ∀ᵐ y ∂ν, ‖w y‖ ≤ W)
    {q : Space n → ℝ} (hq : Continuous q) (hqK : HasCompactSupport q) :
    Integrable (fun p : Space n × Y => w p.2 * (f p.1 * q (p.1 - z p.2)))
      (volume.prod ν) := by
  obtain ⟨Q, hQ⟩ := hqK.exists_bound_of_continuous hq
  let K := tsupport q + L
  have hK : IsCompact K := hqK.isCompact.add hL
  let F : Space n → ℝ := K.indicator (fun x => ‖f x‖)
  have hF : Integrable F volume :=
    (integrable_indicator_iff hK.measurableSet).2 (hl.integrableOn_isCompact hK).norm
  have hQQ : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
  refine ((hF.const_mul (W * Q)).comp_fst ν).mono' ?_ ?_
  · exact ((hw.comp measurable_snd).mul ((hf.comp measurable_fst).mul
      (hq.measurable.comp (measurable_fst.sub (hz.comp measurable_snd))))).aestronglyMeasurable
  · apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet
      {p : Space n × Y | ‖w p.2 * (f p.1 * q (p.1 - z p.2))‖ ≤ (W * Q) * F p.1} from
        measurableSet_le (by fun_prop)
          (measurable_const.mul ((hf.norm.indicator hK.measurableSet).comp measurable_fst)))).2
    filter_upwards with x
    filter_upwards [hzL, hwW] with y hy hw'
    change ‖w y * (f x * q (x - z y))‖ ≤ (W * Q) * F x
    by_cases hk : x ∈ K
    · rw [show F x = ‖f x‖ from indicator_of_mem hk _, norm_mul, norm_mul,
        mul_comm ‖f x‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hw' (hQ _) (norm_nonneg _) ((norm_nonneg _).trans hw')) (norm_nonneg _)
    · have he : q (x - z y) = 0 := by
        apply notMem_support.mp
        intro hs
        apply hk
        exact mem_add.mpr ⟨x-z y, subset_tsupport _ hs, z y, hy, sub_add_cancel x _⟩
      simp [he, F, hk]

private noncomputable def segmentMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

private theorem segmentProbability : IsProbabilityMeasure segmentMeasure := by
  constructor
  simp [segmentMeasure, Real.volume_Ioc]

private theorem segment_ae : ∀ᵐ t ∂segmentMeasure, 0 < t ∧ t ≤ 1 :=
  ae_restrict_mem measurableSet_Ioc

private theorem segmentBounds {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] {z : Y → Space n} (hz : Measurable z)
    {Z : ℝ} (hZ : 0 ≤ Z) (hb : ∀ᵐ y ∂ν, ‖z y‖ ≤ Z) (jl : Fin n × Fin n) :
    (∀ᵐ p ∂ν.prod segmentMeasure, p.2 • z p.1 ∈ Metric.closedBall 0 Z) ∧
      (∀ᵐ p ∂ν.prod segmentMeasure, ‖(1 - p.2) * z p.1 jl.1 * z p.1 jl.2‖ ≤ Z * Z) := by
  letI : IsProbabilityMeasure segmentMeasure := segmentProbability
  constructor
  · apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet
      {p : Y × ℝ | p.2 • z p.1 ∈ Metric.closedBall 0 Z} from
      (measurable_snd.smul (hz.comp measurable_fst)) Metric.isClosed_closedBall.measurableSet)).2
    filter_upwards [hb] with y hy
    filter_upwards [segment_ae] with t ht
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
  · apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet
      {p : Y × ℝ | ‖(1 - p.2) * z p.1 jl.1 * z p.1 jl.2‖ ≤ Z * Z} from
      measurableSet_le (by fun_prop) measurable_const)).2
    filter_upwards [hb] with y hy
    filter_upwards [segment_ae] with t ht
    change ‖(1 - t) * z y jl.1 * z y jl.2‖ ≤ Z * Z
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul
      ((mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans
        ((PiLp.norm_apply_le _ _).trans hy))
      ((PiLp.norm_apply_le _ _).trans hy) (norm_nonneg _) hZ

private noncomputable def remainderKernel {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (z : Y → Space n) (f : Space n → ℝ) (jl : Fin n × Fin n)
    (x : Space n) : ℝ :=
  ∫ p, ((1 - p.2) * z p.1 jl.1 * z p.1 jl.2) * f (x + p.2 • z p.1) ∂ν.prod segmentMeasure

private theorem avgTaylorPair {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (z : Y → Space n) (hz : Measurable z) {Z : ℝ} (hZ : 0 ≤ Z)
    (hzB : ∀ᵐ y ∂ν, ‖z y‖ ≤ Z)
    (f : Space n → ℝ) (hf : Measurable f) (hfL : LocallyIntegrable f volume)
    (H : (Fin n × Fin n) → Space n → ℝ) (hH : ∀ jl, Measurable (H jl))
    (hHL : ∀ jl, LocallyIntegrable (H jl) volume)
    (hweak : ∀ jl (q : Test n), (∫ x, H jl x * q x) =
      ∫ x, f x * testPartial jl.2 (testPartial jl.1 q) x)
    (φ : Test n) :
    (∫ x, (∫ y, f (x + z y) ∂ν) * φ x) =
      (∫ x, f x * φ x) -
        (∑ j : Fin n, (∫ y, z y j ∂ν) * (∫ x, f x * testPartial j φ x)) +
      ∑ jl : Fin n × Fin n, ∫ x, remainderKernel ν z (H jl) jl x * φ x := by
  let J : Measure (Y × ℝ) := ν.prod segmentMeasure
  letI : IsProbabilityMeasure segmentMeasure := segmentProbability
  letI : IsProbabilityMeasure J := Measure.prod.instIsProbabilityMeasure ν segmentMeasure
  let D := fun p : Y × ℝ => p.2 • z p.1
  let w := fun (jl : Fin n × Fin n) (p : Y × ℝ) => (1 - p.2) * z p.1 jl.1 * z p.1 jl.2
  let P := fun jl : Fin n × Fin n => testPartial jl.2 (testPartial jl.1 φ)
  have hD : Measurable D := measurable_snd.smul (hz.comp measurable_fst)
  have hw (jl : Fin n × Fin n) : Measurable (w jl) := by
    dsimp [w]
    fun_prop
  have hseg (jl : Fin n × Fin n) := segmentBounds ν hz hZ hzB jl
  have hK := isCompact_closedBall (0 : Space n) Z
  have hzb : ∀ᵐ y ∂ν, z y ∈ Metric.closedBall 0 Z := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hzB
  have hPair (jl : Fin n × Fin n) :
      (∫ x, remainderKernel ν z (H jl) jl x * φ x) =
      ∫ p, w jl p * (∫ x, f x * P jl (x - D p)) ∂J := by
    change (∫ x, (∫ p, w jl p * H jl (x + D p) ∂J) * φ x) = _
    rw [translatePairing J (hH jl) (hHL jl) hD hK
      (hseg jl).1 (hw jl) (Z*Z) (hseg jl).2 φ.continuous φ.hasCompactSupport]
    apply integral_congr_ae
    filter_upwards with p
    congr 1
    change (∫ x, H jl x * shiftTest (D p) φ x) = _
    rw [hweak jl (shiftTest (D p) φ)]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    have hcomm (i : Fin n) (q : Test n) :
        testPartial i (shiftTest (D p) q) = shiftTest (D p) (testPartial i q) := by
      ext v
      exact dirTest_shift (EuclideanSpace.single i 1) (D p) q v
    rw [hcomm, hcomm]
    rfl
  have hi (jl : Fin n × Fin n) := integrableWeightedShiftTest J hf hfL hD hK
    (hseg jl).1 (hw jl) (Z*Z) (hseg jl).2 (P jl).continuous (P jl).hasCompactSupport
  have hl (j : Fin n) : Integrable (fun y => z y j) ν := by
    apply (integrable_const Z).mono' ((PiLp.continuous_apply 2 _ j).measurable.comp hz).aestronglyMeasurable
    filter_upwards [hzB] with y hy
    exact (PiLp.norm_apply_le _ _).trans hy
  have hfφ (q : Test n) : Integrable (fun x => f x * q x) volume :=
    hfL.integrable_smul_right_of_hasCompactSupport q.continuous q.hasCompactSupport
  have hfirst := integrableWeightedShiftTest ν hf hfL hz hK hzb
    (measurable_const (a := (1 : ℝ))) 1 (ae_of_all _ (fun _ => by simp))
    φ.continuous φ.hasCompactSupport
  have hFirstPair :
      (∫ x, (∫ y, f (x + z y) ∂ν) * φ x) =
        ∫ y, (∫ x : Space n, f x * φ (x - z y)) ∂ν := by
    simpa only [one_mul] using
      translatePairing ν hf hfL hz hK hzb
        (measurable_const (a := (1 : ℝ))) 1 (ae_of_all _ (fun _ => by simp))
        φ.continuous φ.hasCompactSupport
  rw [hFirstPair]
  simp only [one_mul] at hfirst
  have hPair' (jl : Fin n × Fin n) :
      (∫ x, remainderKernel ν z (H jl) jl x * φ x) =
        ∫ x, ∫ p, w jl p * (f x * P jl (x - D p)) ∂J := by
    rw [hPair]
    simp_rw [← integral_const_mul]
    exact (integral_integral_swap (hi jl)).symm
  simp_rw [hPair']
  rw [← integral_finsetSum Finset.univ (fun jl _ => (hi jl).integral_prod_left)]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun j _ => (hfφ (testPartial j φ)).const_mul _)]
  erw [← integral_sub (hfφ φ)
    (integrable_finsetSum _ (fun j _ => (hfφ (testPartial j φ)).const_mul _)),
    ← integral_add
      ((hfφ φ).sub (integrable_finsetSum _ (fun j _ =>
        (hfφ (testPartial j φ)).const_mul _)))
      (integrable_finsetSum _ (fun jl _ => (hi jl).integral_prod_left)),
    ← integral_integral_swap hfirst]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun jl => (hi jl).prod_right_ae)] with x hx
  have hpoint (y : Y) :
      f x * φ (x - z y) =
        f x * φ x - (∑ j : Fin n, z y j * (f x * testPartial j φ x)) +
          ∑ jl : Fin n × Fin n,
            ∫ t, w jl (y,t) * (f x * P jl (x - D (y,t))) ∂segmentMeasure := by
    have hT := taylorTestCoords (z y) x φ
    rw [intervalIntegral.integral_of_le zero_le_one] at hT
    change _ = ∫ t, ∑ jl : Fin n × Fin n,
      w jl (y,t) * P jl (x - D (y,t)) ∂segmentMeasure at hT
    have ht (jl : Fin n × Fin n) :
        Integrable (fun t => w jl (y,t) * P jl (x - D (y,t))) segmentMeasure := by
      have hc : Continuous (fun t => w jl (y,t) * P jl (x - D (y,t))) := by
        dsimp [w, D]
        exact ((continuous_const.sub continuous_id).mul continuous_const |>.mul continuous_const).mul
          ((P jl).continuous.comp (continuous_const.sub (continuous_id.smul continuous_const)))
      exact (hc.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [integral_finsetSum Finset.univ (fun jl _ => ht jl)] at hT
    simp_rw [show ∀ (jl : Fin n × Fin n) (t : ℝ),
        w jl (y,t) * (f x * P jl (x - D (y,t))) =
          f x * (w jl (y,t) * P jl (x - D (y,t))) by intros; ring,
      integral_const_mul, ← Finset.mul_sum]
    have hsum : (∑ j : Fin n, z y j * (f x * testPartial j φ x)) =
        f x * ∑ j : Fin n, z y j * testPartial j φ x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsum, ← hT]
    ring
  simp_rw [hpoint]
  have hii (jl : Fin n × Fin n) :
      Integrable (fun y => ∫ t, w jl (y,t) * (f x * P jl (x - D (y,t))) ∂segmentMeasure) ν :=
    (hx jl).integral_prod_left
  erw [integral_add ((integrable_const _).sub (integrable_finsetSum _ (fun j _ => (hl j).mul_const _)))
    (integrable_finsetSum _ (fun jl _ => hii jl)),
    integral_sub (integrable_const _) (integrable_finsetSum _ (fun j _ => (hl j).mul_const _)),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ (fun j _ => (hl j).mul_const _),
    integral_finsetSum Finset.univ (fun jl _ => hii jl)]
  have hProd (jl : Fin n × Fin n) :
      (∫ y, ∫ t, w jl (y,t) * (f x * P jl (x - D (y,t))) ∂segmentMeasure ∂ν) =
        ∫ p, w jl p * (f x * P jl (x - D p)) ∂J :=
    (integral_prod _ (show Integrable
       (fun p : Y × ℝ => w jl p * (f x * P jl (x - D p)))
         (ν.prod segmentMeasure) from hx jl)).symm
  simp only [Pi.sub_apply, integral_mul_const, hProd]

private noncomputable def scaleShift {n : ℕ} (s : ℝ) (i : Fin n) (b : Bool)
    (y : Space n) : Space n :=
  s • y + (if b then s • EuclideanSpace.single i 1 else 0)

private theorem scaleShift_measurable {n : ℕ} (s : ℝ) (i : Fin n) (b : Bool) :
    Measurable (scaleShift s i b) := by
  unfold scaleShift
  fun_prop

private theorem scaleShift_bound {n : ℕ} (s : ℝ) (hs : 0 < s) (i : Fin n) (b : Bool) :
    ∀ᵐ y ∂unitCubeMeasure n, ‖scaleShift s i b y‖ ≤ s * (Real.sqrt n + 1) := by
  filter_upwards [unitCube_mem n] with y hy
  have h : ‖y‖ ≤ Real.sqrt n := by
    simpa [Metric.mem_closedBall, dist_zero_right] using cubeBounded (0 : Space n) 1 hy
  have h' : ‖(if b then s • EuclideanSpace.single i (1 : ℝ) else 0 : Space n)‖ ≤ s := by
    cases b <;> simp [norm_smul, EuclideanSpace.norm_single, abs_of_pos hs, hs.le]
  calc
    _ ≤ ‖s • y‖ + ‖(if b then s • EuclideanSpace.single i (1 : ℝ) else 0 : Space n)‖ :=
      norm_add_le _ _
    _ ≤ s * Real.sqrt n + s := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact add_le_add (mul_le_mul_of_nonneg_left h hs.le) h'
    _ = _ := by ring

private noncomputable def scaleMean {n m : ℕ} (u : Space n → Space m)
    (s : ℝ) (i : Fin n) (b : Bool) (k : Fin m) (x : Space n) : ℝ :=
  ∫ y, u (x + scaleShift s i b y) k ∂unitCubeMeasure n

private noncomputable def scaleRem {n m : ℕ} (h : Space n → Hessian n m)
    (s : ℝ) (i : Fin n) (b : Bool) (k : Fin m) (jl : Fin n × Fin n)
    (x : Space n) : ℝ :=
  remainderKernel (unitCubeMeasure n) (scaleShift s i b) (fun q => h q (jl.1,jl.2,k)) jl x

private noncomputable def scaleGradient {n m : ℕ} (u : Space n → Space m)
    (h : Space n → Hessian n m) (s : ℝ) (x : Space n) : Gradient n m :=
  WithLp.toLp 2 (fun ik =>
    s⁻¹ * (scaleMean u s ik.1 true ik.2 x - scaleMean u s ik.1 false ik.2 x -
      ∑ jl : Fin n × Fin n, (scaleRem h s ik.1 true ik.2 jl x - scaleRem h s ik.1 false ik.2 jl x)))

private theorem locallyIntegrableCoord {n : ℕ} {ι : Type*} [Fintype ι]
    {f : Space n → EuclideanSpace ℝ ι} (hf : LocallyIntegrable f volume) (i : ι) :
    LocallyIntegrable (fun x => f x i) volume := by
  rw [locallyIntegrable_iff] at *
  intro K hK
  exact (PiLp.proj 2 (fun _ : ι => ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ).integrable_comp
    (hf K hK)

private theorem locallyIntegrableScale {n m : ℕ} {u : Space n → Space m}
    {h : Space n → Hessian n m} (hu : Measurable u) (hh : Measurable h)
    (huL : LocallyIntegrable u volume) (hhL : LocallyIntegrable h volume)
    {s : ℝ} (hs : 0 < s) (i : Fin n) (k : Fin m) :
    LocallyIntegrable (fun x => scaleGradient u h s x (i,k)) volume := by
  letI : IsProbabilityMeasure (unitCubeMeasure n) := unitCubeProbability n
  letI : IsProbabilityMeasure segmentMeasure := segmentProbability
  let Z : ℝ := s * (Real.sqrt n + 1)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hM (b : Bool) : LocallyIntegrable (scaleMean u s i b k) volume := by
    change LocallyIntegrable (fun x => ∫ y, u (x + scaleShift s i b y) k ∂unitCubeMeasure n) volume
    simpa only [scaleMean, one_mul, Function.comp_apply] using
      locallyIntegrableWeightedTranslate (unitCubeMeasure n)
        ((PiLp.continuous_apply 2 _ k).measurable.comp hu) (locallyIntegrableCoord huL k)
        (scaleShift_measurable s i b) (isCompact_closedBall 0 Z)
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using scaleShift_bound s hs i b)
        (measurable_const (a := (1 : ℝ))) 1 (ae_of_all _ (fun _ => by simp))
  have hR (b : Bool) (jl : Fin n × Fin n) :
      LocallyIntegrable (scaleRem h s i b k jl) volume := by
    have hb := segmentBounds (unitCubeMeasure n) (scaleShift_measurable s i b) hZ
      (scaleShift_bound s hs i b) jl
    exact locallyIntegrableWeightedTranslate ((unitCubeMeasure n).prod segmentMeasure)
      ((PiLp.continuous_apply 2 _ (jl.1,jl.2,k)).measurable.comp hh)
      (locallyIntegrableCoord hhL (jl.1,jl.2,k))
      (measurable_snd.smul ((scaleShift_measurable s i b).comp measurable_fst))
      (isCompact_closedBall 0 Z) hb.1
      ((measurable_const.sub measurable_snd).mul
        ((PiLp.continuous_apply 2 _ jl.1).measurable.comp
          ((scaleShift_measurable s i b).comp measurable_fst)) |>.mul
        ((PiLp.continuous_apply 2 _ jl.2).measurable.comp
          ((scaleShift_measurable s i b).comp measurable_fst))) (Z * Z) hb.2
  exact ((hM true).sub (hM false) |>.sub
    (locallyIntegrable_finsetSum Finset.univ (fun jl _ => (hR true jl).sub (hR false jl)))).smul s⁻¹

private theorem scaleMeanBound {n m : ℕ} {u : Space n → Space m}
    (hu : Measurable u) (huL : LocallyIntegrable u volume) (hb : bmoSeminorm u < ⊤)
    {s : ℝ} (hs : 0 < s) (i : Fin n) (k : Fin m) (x : Space n) :
    ‖scaleMean u s i true k x - scaleMean u s i false k x‖ ≤
      (2 : ℝ) ^ (n + 1) * (bmoSeminorm u).toReal := by
  let a := x + s • EuclideanSpace.single i 1
  have he (c : Space n) :
      (∫ y, u (c + s • y) k ∂unitCubeMeasure n) =
        average (volume.restrict (cube c s)) u k := by
    let L : Space m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) k
    have hm : Measurable (fun y : Space n => c + s • y) := by fun_prop
    have hi : Integrable (fun y : Space n => u (c + s • y)) (unitCubeMeasure n) := by
      apply (integrable_map_measure hu.aestronglyMeasurable hm.aemeasurable).1
      rw [mapUnitCube c hs]
      exact (integrableOnCube huL c s).smul_measure (by
        rw [cubeVolume, ← ENNReal.ofReal_pow (by positivity)]
        exact ENNReal.inv_ne_top.mpr (by positivity))
    exact (L.integral_comp_comm hi).trans
      (congrArg L (integralUnitCube hu c hs))
  have he₁ : scaleMean u s i true k x = average (volume.restrict (cube a s)) u k := by
    unfold scaleMean scaleShift
    simp only [Bool.true_eq, if_true]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (he a)
    have he' : x + (s • y + s • EuclideanSpace.single i (1 : ℝ)) = a + s • y := by
      simp only [a]
      abel
    dsimp only
    rw [he']
  have he₀ : scaleMean u s i false k x = average (volume.restrict (cube x s)) u k := by
    unfold scaleMean scaleShift
    simpa using he x
  rw [he₁, he₀]
  exact (PiLp.norm_apply_le
    (average (volume.restrict (cube a s)) u - average (volume.restrict (cube x s)) u)
    k).trans (translatedMeanBound huL hb x hs i)

private theorem scaleWeakGradient {n m : ℕ} {u : Space n → Space m}
    {h : Space n → Hessian n m} (hu : Measurable u) (hh : Measurable h)
    (huL : LocallyIntegrable u volume) (hhL : LocallyIntegrable h volume)
    (hw : IsWeakHessian u h) {s : ℝ} (hs : 0 < s) :
    IsWeakGradient u (scaleGradient u h s) := by
  intro i k φ
  letI : IsProbabilityMeasure (unitCubeMeasure n) := unitCubeProbability n
  letI : IsProbabilityMeasure segmentMeasure := segmentProbability
  let Z : ℝ := s * (Real.sqrt n + 1)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let T := fun j : Fin n => ∫ x, u x k * testPartial j φ x
  let M := fun b => scaleMean u s i b k
  let R := fun b jl => scaleRem h s i b k jl
  let z := fun b => scaleShift s i b
  let a := fun b j => ∫ y, z b y j ∂unitCubeMeasure n
  have hM (b : Bool) :
      (∫ x, M b x * φ x) = (∫ x, u x k * φ x) - ∑ j, a b j * T j +
        ∑ jl, ∫ x, R b jl x * φ x := by
    exact avgTaylorPair (unitCubeMeasure n) (z b) (scaleShift_measurable s i b) hZ
      (scaleShift_bound s hs i b) (fun x => u x k)
      ((PiLp.continuous_apply 2 _ k).measurable.comp hu) (locallyIntegrableCoord huL k)
      (fun jl x => h x (jl.1,jl.2,k))
      (fun jl => (PiLp.continuous_apply 2 _ (jl.1,jl.2,k)).measurable.comp hh)
      (fun jl => locallyIntegrableCoord hhL (jl.1,jl.2,k))
      (fun jl => hw jl.1 jl.2 k) φ
  have hML (b : Bool) : LocallyIntegrable (M b) volume := by
    change LocallyIntegrable (fun x => ∫ y, u (x + scaleShift s i b y) k ∂unitCubeMeasure n) volume
    simpa only [M, scaleMean, one_mul, Function.comp_apply] using
      locallyIntegrableWeightedTranslate (unitCubeMeasure n)
        ((PiLp.continuous_apply 2 _ k).measurable.comp hu) (locallyIntegrableCoord huL k)
        (scaleShift_measurable s i b) (isCompact_closedBall 0 Z)
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using scaleShift_bound s hs i b)
        (measurable_const (a := (1 : ℝ))) 1 (ae_of_all _ (fun _ => by simp))
  have hRL (b : Bool) (jl : Fin n × Fin n) : LocallyIntegrable (R b jl) volume := by
    have hb := segmentBounds (unitCubeMeasure n) (scaleShift_measurable s i b) hZ
      (scaleShift_bound s hs i b) jl
    exact locallyIntegrableWeightedTranslate ((unitCubeMeasure n).prod segmentMeasure)
      ((PiLp.continuous_apply 2 _ (jl.1,jl.2,k)).measurable.comp hh)
      (locallyIntegrableCoord hhL (jl.1,jl.2,k))
      (measurable_snd.smul ((scaleShift_measurable s i b).comp measurable_fst))
      (isCompact_closedBall 0 Z) hb.1
      ((measurable_const.sub measurable_snd).mul
        ((PiLp.continuous_apply 2 _ jl.1).measurable.comp
          ((scaleShift_measurable s i b).comp measurable_fst)) |>.mul
        ((PiLp.continuous_apply 2 _ jl.2).measurable.comp
          ((scaleShift_measurable s i b).comp measurable_fst))) (Z * Z) hb.2
  have hIntM (b : Bool) : Integrable (fun x => M b x * φ x) volume :=
    (hML b).integrable_smul_right_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hIntR (b : Bool) (jl : Fin n × Fin n) : Integrable (fun x => R b jl x * φ x) volume :=
    (hRL b jl).integrable_smul_right_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have ha (j : Fin n) : a true j = a false j + (s • (EuclideanSpace.single i (1 : ℝ) : Space n)) j := by
    have hI : Integrable (fun y => z false y j) (unitCubeMeasure n) := by
      apply (integrable_const Z).mono'
        ((PiLp.continuous_apply 2 _ j).measurable.comp (scaleShift_measurable s i false)).aestronglyMeasurable
      filter_upwards [scaleShift_bound s hs i false] with y hy
      exact (PiLp.norm_apply_le _ _).trans hy
    unfold a
    have he : (fun y => z true y j) =
        fun y => z false y j + (s • (EuclideanSpace.single i (1 : ℝ) : Space n)) j := by
      funext y
      simp [z, scaleShift, PiLp.add_apply]
    rw [he]
    rw [integral_add hI (integrable_const _), integral_const, probReal_univ, one_smul]
  change (∫ x, (s⁻¹ * (M true x - M false x - ∑ jl, (R true jl x - R false jl x))) * φ x) = -T i
  simp_rw [mul_assoc, sub_mul, Finset.sum_mul, sub_mul]
  erw [integral_const_mul,
    integral_sub ((hIntM true).sub (hIntM false))
      (integrable_finsetSum _ (fun jl _ => (hIntR true jl).sub (hIntR false jl))),
    integral_sub (hIntM true) (hIntM false), integral_finsetSum Finset.univ
      (fun jl _ => (hIntR true jl).sub (hIntR false jl))]
  have hRdiff (jl : Fin n × Fin n) :
      (∫ x, R true jl x * φ x - R false jl x * φ x) =
        (∫ x, R true jl x * φ x) - (∫ x, R false jl x * φ x) :=
    integral_sub (hIntR true jl) (hIntR false jl)
  simp_rw [Pi.sub_apply, hRdiff]
  rw [hM, hM, Finset.sum_sub_distrib]
  have hsum : (∑ j, a true j * T j) = (∑ j, a false j * T j) + s * T i := by
    simp_rw [ha, add_mul, Finset.sum_add_distrib, PiLp.smul_apply, EuclideanSpace.single_apply,
      smul_eq_mul, mul_assoc]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    classical
    simp [ite_mul, Finset.sum_ite_eq']
  rw [hsum, show (∫ x, u x k * φ x) - ((∑ j, a false j * T j) + s * T i) +
      (∑ jl, ∫ x, R true jl x * φ x) -
      ((∫ x, u x k * φ x) - (∑ j, a false j * T j) + (∑ jl, ∫ x, R false jl x * φ x)) -
      ((∑ jl, ∫ x, R true jl x * φ x) - (∑ jl, ∫ x, R false jl x * φ x)) = -(s * T i) by ring]
  rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

private theorem scaleGradientTail {n m : ℕ} {u : Space n → Space m}
    {h : Space n → Hessian n m} (hu : Measurable u) (hh : Measurable h)
    (huL : LocallyIntegrable u volume) (hb : bmoSeminorm u < ⊤)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    let A : ℝ := (n : ℝ) * m * 2 ^ (n+1)
    let D : ℝ := (n : ℝ) * m * (2 * (n : ℝ) * n) * (Real.sqrt n + 1) ^ 2
    ∃ v : Space n → ℝ≥0∞, Measurable v ∧
      (∀ x, ‖scaleGradient u h s x‖ₑ ≤
        ENNReal.ofReal (A * (bmoSeminorm u).toReal / s + D * s * t) + v x) ∧
      (∫⁻ x, v x) = ENNReal.ofReal (D * s) *
        ∫⁻ x in {x | t < ‖h x‖}, ENNReal.ofReal ‖h x‖ := by
  letI : IsProbabilityMeasure (unitCubeMeasure n) := unitCubeProbability n
  letI : IsProbabilityMeasure segmentMeasure := segmentProbability
  let A : ℝ := (n : ℝ) * m * 2 ^ (n+1)
  let D : ℝ := (n : ℝ) * m * (2 * (n : ℝ) * n) * (Real.sqrt n + 1) ^ 2
  let B : ℝ := (2 : ℝ) ^ (n + 1) * (bmoSeminorm u).toReal
  let Z : ℝ := s * (Real.sqrt n + 1)
  let W : ℝ := Z * Z
  let T := ∫⁻ x in {x | t < ‖h x‖}, ENNReal.ofReal ‖h x‖
  have hZ : 0 ≤ Z := by positivity
  have hW : 0 ≤ W := mul_nonneg hZ hZ
  have hB : 0 ≤ B := by positivity
  have htail (ik : Fin n × Fin m) (jl : Fin n × Fin n) (b : Bool) :
      ∃ v : Space n → ℝ≥0∞, Measurable v ∧
        (∀ x, ‖scaleRem h s ik.1 b ik.2 jl x‖ₑ ≤ ENNReal.ofReal (W * t) + v x) ∧
        (∫⁻ x, v x) = ENNReal.ofReal W * T := by
    let z := scaleShift s ik.1 b
    have hz : Measurable z := scaleShift_measurable s ik.1 b
    let w := fun p : Space n × ℝ => (1 - p.2) * z p.1 jl.1 * z p.1 jl.2
    have hw : Measurable w :=
      ((measurable_const.sub measurable_snd).mul
        ((PiLp.continuous_apply 2 _ jl.1).measurable.comp (hz.comp measurable_fst))).mul
        ((PiLp.continuous_apply 2 _ jl.2).measurable.comp (hz.comp measurable_fst))
    exact weightedTranslationTail ((unitCubeMeasure n).prod segmentMeasure)
      (fun p => p.2 • z p.1) (measurable_snd.smul (hz.comp measurable_fst)) w W hW
      (segmentBounds (unitCubeMeasure n) hz hZ (scaleShift_bound s hs ik.1 b) jl).2 h hh
      (jl.1,jl.2,ik.2) t ht
  choose v hvM hvB hvI using htail
  let F : Space n → ℝ≥0∞ := fun x =>
    ∑ ik : Fin n × Fin m, ∑ jl : Fin n × Fin n, (v ik jl true x + v ik jl false x)
  have hF : Measurable F := by
    unfold F
    exact Finset.measurable_fun_sum _ fun ik _ =>
      Finset.measurable_fun_sum _ fun jl _ => (hvM ik jl true).add (hvM ik jl false)
  let V : Space n → ℝ≥0∞ := fun x => ENNReal.ofReal s⁻¹ * F x
  refine ⟨V, measurable_const.mul hF, ?_, ?_⟩
  · intro x
    have hm (ik : Fin n × Fin m) :
        ‖scaleMean u s ik.1 true ik.2 x - scaleMean u s ik.1 false ik.2 x‖ₑ ≤ ENNReal.ofReal B := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (scaleMeanBound hu huL hb hs ik.1 ik.2 x)
    have hr (ik : Fin n × Fin m) (jl : Fin n × Fin n) :
        ‖scaleRem h s ik.1 true ik.2 jl x - scaleRem h s ik.1 false ik.2 jl x‖ₑ ≤
          (ENNReal.ofReal (2 * (W * t))) + (v ik jl true x + v ik jl false x) := by
      calc
        _ ≤ ‖scaleRem h s ik.1 true ik.2 jl x‖ₑ +
            ‖scaleRem h s ik.1 false ik.2 jl x‖ₑ := enorm_sub_le
        _ ≤ (ENNReal.ofReal (W * t) + v ik jl true x) +
            (ENNReal.ofReal (W * t) + v ik jl false x) :=
          add_le_add (hvB ik jl true x) (hvB ik jl false x)
        _ = _ := by rw [two_mul, ENNReal.ofReal_add (mul_nonneg hW ht) (mul_nonneg hW ht)]; ac_rfl
    have hc (ik : Fin n × Fin m) :
        ‖scaleGradient u h s x ik‖ₑ ≤ ENNReal.ofReal s⁻¹ *
          (ENNReal.ofReal B + ∑ jl : Fin n × Fin n,
            (ENNReal.ofReal (2 * (W * t)) + (v ik jl true x + v ik jl false x))) := by
      change ‖s⁻¹ * (_ - ∑ jl, _)‖ₑ ≤ _
      rw [enorm_mul, ← ofReal_norm s⁻¹, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (enorm_sub_le).trans (add_le_add (hm ik)
        ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun jl _ => hr ik jl)))
    have hcoords : ‖scaleGradient u h s x‖ₑ ≤ ∑ ik, ‖scaleGradient u h s x ik‖ₑ := by
      simp_rw [← ofReal_norm, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_le_sum_coordinates _)
    refine hcoords.trans ((Finset.sum_le_sum (fun ik _ => hc ik)).trans_eq ?_)
    unfold V F
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_add, mul_add, ← add_assoc]
    congr 1
    simp only [← ENNReal.ofReal_natCast]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    push_cast
    dsimp [A, B, D, W, Z]
    field_simp <;> ring
  · have hpair (ik : Fin n × Fin m) (jl : Fin n × Fin n) :
        (∫⁻ x, v ik jl true x + v ik jl false x) = 2 * (ENNReal.ofReal W * T) := by
      rw [lintegral_add_left (hvM ik jl true), hvI, hvI, two_mul]
    have hsum (ik : Fin n × Fin m) :
        (∫⁻ x, ∑ jl : Fin n × Fin n, (v ik jl true x + v ik jl false x)) =
          (n * n : ℕ) * (2 * (ENNReal.ofReal W * T)) := by
      erw [lintegral_finsetSum (μ := volume) Finset.univ
        (f := fun jl x => v ik jl true x + v ik jl false x)
        (fun jl _ => (hvM ik jl true).add (hvM ik jl false))]
      simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
    unfold V F
    rw [lintegral_const_mul _ hF]
    erw [lintegral_finsetSum (μ := volume) Finset.univ
      (f := fun ik : Fin n × Fin m => fun x =>
        ∑ jl : Fin n × Fin n, (v ik jl true x + v ik jl false x))
      (fun ik _ => Finset.measurable_fun_sum _ fun jl _ => (hvM ik jl true).add (hvM ik jl false))]
    simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [← mul_assoc]
    congr 1
    rw [← show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
    simp only [← ENNReal.ofReal_natCast]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    dsimp [D, W, Z]
    field_simp <;> ring

private theorem gradientScaleSplit (n m : ℕ) (hn : 2 ≤ n) (hm : 0 < m) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (u : Space n → Space m) (h : Space n → Hessian n m),
        LocallyIntegrable u volume → LocallyIntegrable h volume →
        bmoSeminorm u < ⊤ → IsWeakHessian u h →
        ∃ g : Space n → Gradient n m,
          AEStronglyMeasurable g volume ∧ IsWeakGradient u g ∧
          ∀ r : ℝ, 0 < r → ∀ t : ℝ, 0 < t →
            ∃ v : Space n → ℝ≥0∞, Measurable v ∧
              (∀ᵐ x ∂volume, ‖g x‖ₑ ≤
                ENNReal.ofReal (A * (bmoSeminorm u).toReal / r + r * t) + v x) ∧
              (∫⁻ x, v x) ≤ ENNReal.ofReal r *
                ∫⁻ x in {x | t < ‖h x‖}, ENNReal.ofReal ‖h x‖ := by
  let A : ℝ := (n : ℝ) * m * 2 ^ (n+1)
  let D : ℝ := (n : ℝ) * m * (2 * (n : ℝ) * n) * (Real.sqrt n + 1) ^ 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨A * D, mul_pos hA hD, ?_⟩
  intro u h hu hh hb hw
  let um := hu.aestronglyMeasurable.mk u
  let hm := hh.aestronglyMeasurable.mk h
  have heu : u =ᵐ[volume] um := hu.aestronglyMeasurable.ae_eq_mk
  have heh : h =ᵐ[volume] hm := hh.aestronglyMeasurable.ae_eq_mk
  have hum : Measurable um := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hhm : Measurable hm := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huL := hu.congr heu
  have hhL := hh.congr heh
  have hbm := bmoCongr heu
  have hb' : bmoSeminorm um < ⊤ := hbm ▸ hb
  have hw' := weakHessianCongr heu heh hw
  let g := scaleGradient um hm 1
  have hgl (i : Fin n) (k : Fin m) : LocallyIntegrable (fun x => g x (i,k)) volume :=
    locallyIntegrableScale hum hhm huL hhL zero_lt_one i k
  have hg : AEStronglyMeasurable g volume := by
    apply AEMeasurable.aestronglyMeasurable
    have hc : Continuous (WithLp.toLp 2 : ((Fin n × Fin m) → ℝ) → Gradient n m) :=
      (PiLp.homeomorph 2 (fun _ : Fin n × Fin m => ℝ)).symm.continuous
    exact hc.measurable.comp_aemeasurable
      (aemeasurable_pi_lambda (fun x ik => g x ik)
        (fun ik => (hgl ik.1 ik.2).aestronglyMeasurable.aemeasurable))
  have hgw : IsWeakGradient um g := scaleWeakGradient hum hhm huL hhL hw' zero_lt_one
  refine ⟨g, hg, weakGradientCongr heu.symm EventuallyEq.rfl hgw, ?_⟩
  intro r hr t ht
  let s := r / D
  have hs : 0 < s := div_pos hr hD
  have hsr : D * s = r := by dsimp [s]; field_simp
  obtain ⟨v,hv,hvp,hvi⟩ := scaleGradientTail hum hhm huL hb' hs ht.le
  have hsame := weakGradientUnique hgl (locallyIntegrableScale hum hhm huL hhL hs) hgw
    (scaleWeakGradient hum hhm huL hhL hw' hs)
  have hnorm : A * (bmoSeminorm um).toReal / s = (A * D) * (bmoSeminorm u).toReal / r := by
    rw [← hbm]
    dsimp [s]
    field_simp
    <;> ring
  refine ⟨v,hv,?_,?_⟩
  · filter_upwards [hsame] with x hx
    rw [hx, ← hnorm, ← hsr]
    exact hvp x
  · rw [hvi, hsr]
    have hset : {x | t < ‖h x‖} =ᵐ[volume] {x | t < ‖hm x‖} := by
      filter_upwards [heh] with x hx
      exact congrArg (fun a : Hessian n m => t < ‖a‖) hx
    have hIntegral :
        (∫⁻ x in {x | t < ‖h x‖}, ENNReal.ofReal ‖hm x‖) =
          ∫⁻ x in {x | t < ‖h x‖}, ENNReal.ofReal ‖h x‖ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := {x | t < ‖h x‖}) heh] with x hx
      rw [hx]
    rw [← Measure.restrict_congr_set hset, hIntegral]


private theorem tailMoments {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {F H : X → ℝ} (hF : AEMeasurable F μ) (hH : AEMeasurable H μ)
    (hF₀ : ∀ x, 0 ≤ F x) (hH₀ : ∀ x, 0 ≤ H x)
    {p : ℝ} (hp : 1 < p)
    (hTail : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * μ {x | t < F x} ≤ ∫⁻ x in {x | t < H x}, ENNReal.ofReal (H x) ∂μ) :
    (∫⁻ x, ENNReal.ofReal (F x ^ p) ∂μ) ≤
      ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, ENNReal.ofReal (H x ^ p) ∂μ := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (H x)
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have habs : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hHν : AEMeasurable H ν := hH.mono_ac habs
  have hHpow : AEMeasurable (fun x => ENNReal.ofReal (H x ^ (p - 1))) μ :=
    (hH.pow_const _).ennreal_ofReal
  have hMom : (∫⁻ x, ENNReal.ofReal (H x ^ (p - 1)) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (H x ^ p) ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hH.ennreal_ofReal hHpow]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (H x) * ENNReal.ofReal (H x ^ (p - 1)) = _
    calc
      _ = ENNReal.ofReal (H x ^ (1 : ℝ) * H x ^ (p - 1)) := by
        rw [Real.rpow_one, ENNReal.ofReal_mul (hH₀ x)]
      _ = _ := by
        rw [← Real.rpow_add' (hH₀ x) (by linarith : 1 + (p - 1) ≠ 0)]
        congr 2 <;> ring
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hF₀) hF hp₀]
  have hDom :
      (∫⁻ t in Ioi (0 : ℝ), μ {x | t < F x} * ENNReal.ofReal (t ^ (p - 1))) ≤
        ∫⁻ t in Ioi (0 : ℝ), ν {x | t < H x} * ENNReal.ofReal (t ^ (p - 1 - 1)) := by
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht₀ : 0 < t := ht
    have hpow : ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal t * ENNReal.ofReal (t ^ (p - 1 - 1)) := by
      calc
        _ = ENNReal.ofReal (t ^ ((1 : ℝ) + (p - 1 - 1))) := by congr 2 <;> ring
        _ = _ := by rw [Real.rpow_add ht₀, Real.rpow_one, ENNReal.ofReal_mul ht₀.le]
    have hset : NullMeasurableSet {x | t < H x} μ :=
      nullMeasurableSet_lt aemeasurable_const hH
    rw [hpow, ← mul_assoc, mul_comm (μ _), withDensity_apply₀ _ hset]
    gcongr
    exact hTail t ht₀
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul ν (ae_of_all _ hH₀) hHν hp₁
  rw [hMom] at hlayer
  calc
    _ ≤ ENNReal.ofReal p * (∫⁻ t in Ioi (0 : ℝ),
        ν {x | t < H x} * ENNReal.ofReal (t ^ (p - 1 - 1))) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos hp₁, div_eq_mul_inv, mul_assoc, hlayer,
        ← mul_assoc (ENNReal.ofReal (p - 1))⁻¹,
        ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
private theorem tailsFromScales {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {g : X → E} {H : X → ℝ} {B : ℝ} (hB : 0 < B)
    (hsplit : ∀ r : ℝ, 0 < r → ∀ t : ℝ, 0 < t →
      ∃ v : X → ℝ≥0∞, Measurable v ∧
        (∀ᵐ x ∂μ, ‖g x‖ₑ ≤ ENNReal.ofReal (B / r + r * t) + v x) ∧
        (∫⁻ x, v x ∂μ) ≤ ENNReal.ofReal r *
          ∫⁻ x in {x | t < H x}, ENNReal.ofReal (H x) ∂μ) :
    ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * μ {x | t < ‖g x‖ ^ (2 : ℝ) / (16 * B)} ≤
        ∫⁻ x in {x | t < H x}, ENNReal.ofReal (H x) ∂μ := by
  intro t ht
  let r := Real.sqrt (B / t)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hB ht)
  have hr_sq : r ^ 2 = B / t := Real.sq_sqrt (div_nonneg hB.le ht.le)
  have hB_eq : B = r ^ 2 * t := (eq_div_iff ht.ne').mp hr_sq |>.symm
  have hrt : B / r = r * t := by
    apply (div_eq_iff hr.ne').2
    rw [hB_eq]
    ring
  obtain ⟨v, hv, hle, hint⟩ := hsplit r hr t ht
  rw [hrt] at hle
  have hset : μ {x | t < ‖g x‖ ^ (2 : ℝ) / (16 * B)} ≤
      μ {x | ENNReal.ofReal (r * t) ≤ v x} := by
    apply measure_mono_ae
    filter_upwards [hle] with x hx
    intro hx'
    change t < ‖g x‖ ^ (2 : ℝ) / (16 * B) at hx'
    change ENNReal.ofReal (r * t) ≤ v x
    by_contra! hv_lt
    have hnorm : ‖g x‖ ≤ 4 * r * t := by
      have h₁ : ‖g x‖ₑ ≤ ENNReal.ofReal (r * t + r * t) + ENNReal.ofReal (r * t) :=
        hx.trans (by gcongr)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h₁
      have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
      rw [ENNReal.toReal_ofReal (by positivity)] at h₂
      change ‖g x‖ ≤ _ at h₂
      nlinarith [h₂]
    have h₃ := (lt_div_iff₀ (show 0 < 16 * B by positivity)).mp hx'
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h₃
    have h₄ : ‖g x‖ ^ 2 ≤ (4 * r * t) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm _
    have h₅ : (4 * r * t) ^ 2 = t * (16 * B) := by rw [hB_eq]; ring
    exact (not_le_of_gt h₃) (h₄.trans_eq h₅)
  have hm := mul_meas_ge_le_lintegral (μ := μ) hv (ENNReal.ofReal (r * t))
  have htotal :
      ENNReal.ofReal (r * t) * μ {x | t < ‖g x‖ ^ (2 : ℝ) / (16 * B)} ≤
        ENNReal.ofReal r * ∫⁻ x in {x | t < H x}, ENNReal.ofReal (H x) ∂μ :=
    calc
      _ ≤ ENNReal.ofReal (r * t) * μ {x | ENNReal.ofReal (r * t) ≤ v x} := by gcongr
      _ ≤ _ := hm.trans hint
  rw [ENNReal.ofReal_mul hr.le, mul_assoc] at htotal
  exact (ENNReal.mul_le_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).mp htotal

private theorem lpOfScaledMoments {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] {μ : Measure X}
    {g : X → E} {h : X → F} {p D K : ℝ}
    (hp : 0 < p) (hD : 0 < D) (hK : 0 ≤ K)
    (hg : AEStronglyMeasurable g μ) (hh : MemLp h (ENNReal.ofReal p) μ)
    (hMom : (∫⁻ x, ENNReal.ofReal ((‖g x‖ ^ (2 : ℝ) / D) ^ p) ∂μ) ≤
      ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ p) ∂μ) :
    MemLp g (ENNReal.ofReal (2 * p)) μ ∧
      (eLpNorm g (ENNReal.ofReal (2 * p)) μ).toReal ^ 2 ≤
        D * K ^ (1 / p) * (eLpNorm h (ENNReal.ofReal p) μ).toReal := by
  have hp₂ : 0 < 2 * p := by positivity
  have hp' : ENNReal.ofReal p ≠ 0 := by positivity
  have hp₂' : ENNReal.ofReal (2 * p) ≠ 0 := by positivity
  let G := ∫⁻ x, ‖g x‖ₑ ^ (2 * p) ∂μ
  let H := ∫⁻ x, ‖h x‖ₑ ^ p ∂μ
  have hHfin : H < ⊤ := by
    have ht := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      hp' ENNReal.ofReal_ne_top).mp hh.2
    simpa only [ENNReal.toReal_ofReal hp.le] using ht
  have hH : (∫⁻ x, ENNReal.ofReal (‖h x‖ ^ p) ∂μ) = H := by
    apply lintegral_congr
    intro x
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm_eq_enorm]
  have hM : AEMeasurable (fun x => ENNReal.ofReal ((‖g x‖ ^ (2 : ℝ) / D) ^ p)) μ :=
    ((hg.aemeasurable.norm.pow_const _).div_const _ |>.pow_const _).ennreal_ofReal
  have hG : G = ENNReal.ofReal (D ^ p) *
      ∫⁻ x, ENNReal.ofReal ((‖g x‖ ^ (2 : ℝ) / D) ^ p) ∂μ := by
    rw [← lintegral_const_mul'' _ hM]
    apply lintegral_congr
    intro x
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _),
      ← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₂.le,
      Real.rpow_mul (norm_nonneg _), ← Real.mul_rpow hD.le (by positivity),
      ← mul_div_assoc, mul_div_cancel_left₀ _ hD.ne']
  have hGH : G ≤ ENNReal.ofReal (D ^ p) * (ENNReal.ofReal K * H) := by
    rw [hG, ← hH]
    gcongr
  have hGfin : G < ⊤ :=
    hGH.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hHfin))
  have hgmem : MemLp g (ENNReal.ofReal (2 * p)) μ := by
    refine ⟨hg, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      hp₂' ENNReal.ofReal_ne_top).mpr ?_⟩
    simpa only [ENNReal.toReal_ofReal hp₂.le] using hGfin
  refine ⟨hgmem, ?_⟩
  have hq : 0 ≤ 1 / p := by positivity
  have hpow := ENNReal.rpow_le_rpow hGH hq
  have hGa : eLpNorm g (ENNReal.ofReal (2 * p)) μ ^ (2 : ℕ) = G ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₂' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp₂.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    change G ^ (1 / (2 * p) * (2 : ℝ)) = G ^ (1 / p)
    congr 1
    field_simp
  have hHa : eLpNorm h (ENNReal.ofReal p) μ = H ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
  have hDpow : (ENNReal.ofReal (D ^ p)) ^ (1 / p) = ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hD.le hp.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq, hDpow,
    ENNReal.ofReal_rpow_of_nonneg hK hq, ← hGa, ← hHa] at hpow
  have htop : ENNReal.ofReal D *
      (ENNReal.ofReal (K ^ (1 / p)) * eLpNorm h (ENNReal.ofReal p) μ) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.2)).ne
  have hreal := ENNReal.toReal_mono htop hpow
  simpa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hK _), mul_assoc] using hreal

theorem OMA.solution : type_of% @OMA.S_mo_259014.main := by
  intro n m hn hm p hp
  obtain ⟨A, hA, hSplit⟩ := gradientScaleSplit n m hn hm
  let K := p / (p - 1)
  have hp₀ : 0 < p := by linarith
  have hK : 0 < K := div_pos hp₀ (sub_pos.mpr hp)
  let c := 16 * K ^ (1 / p)
  have hc : 0 < c := by positivity
  refine ⟨c * A, mul_pos hc hA, ?_⟩
  intro u h hu hb hh hwh
  have hloc : LocallyIntegrable h volume :=
    hh.locallyIntegrable (by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact hp.le)
  obtain ⟨g, hg, hwg, hscales⟩ := hSplit u h hu hloc hb hwh
  let b := A * (bmoSeminorm u).toReal
  have hb₀ : 0 ≤ b := mul_nonneg hA.le ENNReal.toReal_nonneg
  have hEstimate (B : ℝ) (hB : b < B) :
      MemLp g (ENNReal.ofReal (2 * p)) volume ∧
        (eLpNorm g (ENNReal.ofReal (2 * p)) volume).toReal ^ 2 ≤
          c * B * (eLpNorm h (ENNReal.ofReal p) volume).toReal := by
    have hB₀ := hb₀.trans_lt hB
    have htail := tailsFromScales (g := g) (H := fun x => ‖h x‖) hB₀ (by
      intro r hr t ht
      obtain ⟨v, hv, hle, hint⟩ := hscales r hr t ht
      refine ⟨v, hv, hle.mono ?_, hint⟩
      intro x hx
      apply hx.trans
      have hbdiv : b / r ≤ B / r := div_le_div_of_nonneg_right hB.le hr.le
      exact add_le_add_left (ENNReal.ofReal_le_ofReal (add_le_add_left hbdiv _)) _)
    have hMom := tailMoments
      ((hg.aemeasurable.norm.pow_const (2 : ℝ)).div_const (16 * B))
      hh.1.aemeasurable.norm (fun _ => by positivity) (fun _ => norm_nonneg _)
      hp htail
    obtain ⟨hmem, hle⟩ := lpOfScaledMoments hp₀
      (show 0 < 16 * B by positivity) hK.le hg hh hMom
    refine ⟨hmem, hle.trans_eq ?_⟩
    dsimp [c]
    ring
  refine ⟨g, (hEstimate (b + 1) (by linarith)).1, hwg, ?_⟩
  have hlimit : (eLpNorm g (ENNReal.ofReal (2 * p)) volume).toReal ^ 2 ≤
      c * b * (eLpNorm h (ENNReal.ofReal p) volume).toReal := by
    apply ge_of_tendsto (f := fun B : ℝ => c * B *
      (eLpNorm h (ENNReal.ofReal p) volume).toReal) (x := 𝓝[Set.Ioi b] b)
    · exact (show Continuous (fun B : ℝ => c * B *
          (eLpNorm h (ENNReal.ofReal p) volume).toReal) by fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with B hB
      exact (hEstimate B hB).2
  simpa only [b, mul_assoc] using hlimit
