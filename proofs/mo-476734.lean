import OMAStatements.S_mo_476734

/- Crux. For every real t with 0 < t ≤ 1/4, let f_t(x) = ∏ i : Fin 3, (max (t - x i) 0)^2.
The gradient energy ∫⁻ x, ENNReal.ofReal (‖gradient f_t x‖^2) over poreVolume (1/4)
is at most ENNReal.ofReal (4*t^13/25). -/

open OMA.S_mo_476734
open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private noncomputable def ramp (t x : ℝ) : ℝ := max (t - x) 0

private noncomputable def bump (t : ℝ) (x : Space) : ℝ :=
  ∏ i, ramp t (x i) ^ 2

private theorem ramp_cont (t : ℝ) : Continuous (ramp t) :=
  (continuous_const.sub continuous_id).max continuous_const

private theorem ramp_nonneg (t x : ℝ) : 0 ≤ ramp t x := le_max_right _ _

private theorem ramp_eq_zero {t x : ℝ} (h : t ≤ x) : ramp t x = 0 :=
  max_eq_right (sub_nonpos.mpr h)

private theorem pos_sq_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    simp [max_eq_right hy.le]
  · simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
    have hc : Continuous (fun y : ℝ => max y 0) := continuous_id.max continuous_const
    have he (y : ℝ) : (max y 0 ^ 2 - max (0 : ℝ) 0 ^ 2) / (y - 0) = max y 0 := by
      by_cases hy : 0 < y
      · simp [max_eq_left hy.le, pow_two, hy.ne']
      · simp [max_eq_right (le_of_not_gt hy)]
    simp_rw [he]
    exact (by simpa using (hc.continuousAt (x := 0)).tendsto : Tendsto (fun y : ℝ => max y 0) (𝓝 0) (𝓝 0))
      |>.mono_left nhdsWithin_le_nhds
  · rw [max_eq_left h.le]
    refine ((hasDerivAt_id x).pow 2 |>.congr_deriv (by simp [id, mul_comm])).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    simp [max_eq_left hy.le]

private theorem ramp_sq_deriv (t x : ℝ) :
    HasDerivAt (fun y => ramp t y ^ 2) (-2 * ramp t x) x := by
  simpa [ramp, Function.comp_def, id] using
    (pos_sq_deriv (t - x)).comp x ((hasDerivAt_const x t).sub (hasDerivAt_id x))

private theorem bump_c1 (t : ℝ) : ContDiff ℝ 1 (bump t) := by
  have hc : ContDiff ℝ 1 (fun y => ramp t y ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (ramp_sq_deriv t x).differentiableAt, ?_⟩
    rw [show deriv (fun y => ramp t y ^ 2) = (fun y => -2 * ramp t y) from
      funext (fun y => (ramp_sq_deriv t y).deriv)]
    exact continuous_const.mul (ramp_cont t)
  have hi (i : Fin 3) : ContDiff ℝ 1 (fun x : Space => ramp t (x i) ^ 2) := by
    let p : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
    exact hc.comp (f := (p : Space → ℝ)) p.contDiff
  change ContDiff ℝ 1 (fun x : Space => ∏ i, ramp t (x i) ^ 2)
  simp only [Fin.prod_univ_three]
  exact ((hi 0).mul (hi 1)).mul (hi 2)

private theorem bump_nonneg (t : ℝ) (x : Space) : 0 ≤ bump t x :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

private theorem bump_gradient_apply (t : ℝ) (x : Space) (i : Fin 3) :
    gradient (bump t) x i =
      (-2 * ramp t (x i)) * ∏ j ∈ Finset.univ.erase i, ramp t (x j) ^ 2 := by
  classical
  let p (j : Fin 3) : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  have hd (j : Fin 3) :
      HasFDerivAt (fun y : Space => ramp t (y j) ^ 2)
        ((-2 * ramp t (x j)) • p j) x := by
    exact (ramp_sq_deriv t (x j)).comp_hasFDerivAt x (p j).hasFDerivAt
  have hp := HasFDerivAt.finsetProd (u := Finset.univ) (fun j _ => hd j)
  have he := congrArg (fun L : Space →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) hp.fderiv
  change fderiv ℝ (bump t) x _ = _ at he
  rw [← toDual_gradient] at he
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, p, PiLp.proj_apply, PiLp.single_apply] at he
  rw [Finset.sum_eq_single i] at he
  · simpa [bump, mul_comm] using he
  · intro j _ hj
    simp [hj]
  · simp

private def box (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

private theorem lintegral_box_prod {n : ℕ} (g : Fin n → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) (hg0 : ∀ i x, 0 ≤ g i x) :
    (∫⁻ x in box n, ENNReal.ofReal (∏ i, g i (x i))) =
      ENNReal.ofReal (∏ i, ∫ y in Icc (0 : ℝ) 1, g i y) := by
  let e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hm : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hr := hm.restrict_preimage_emb e.measurableEmbedding (box n)
  rw [hr.lintegral_map_equiv (fun x => ENNReal.ofReal (∏ i, g i (x i))) e]
  have hpre : e ⁻¹' box n = Set.pi univ (fun _ : Fin n => Icc (0 : ℝ) 1) := by
    ext x
    simp [e, box, Set.mem_pi, Pi.le_def, forall_and]
  rw [hpre]
  change (∫⁻ x, ENNReal.ofReal (∏ i, g i (x i))
      ∂(volume.restrict (Set.pi univ (fun _ : Fin n => Icc (0 : ℝ) 1)))) = _
  rw [volume_pi, Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (fun i =>
      (hg i).integrableOn_Icc)) (ae_of_all _ (fun x =>
      Finset.prod_nonneg fun i _ => hg0 i (x i)))]
  rw [integral_fintype_prod_eq_prod]

private theorem integral_ramp_pow {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {m : ℕ} (hm : 0 < m) :
    (∫ x in Icc (0 : ℝ) 1, ramp t x ^ m) = t ^ (m + 1) / (m + 1) := by
  calc
    _ = ∫ x in Icc (0 : ℝ) t, ramp t x ^ m := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
        (Icc_subset_Icc_right ht1) ?_
      intro x hx
      rw [ramp_eq_zero (le_of_not_ge (fun h => hx.2 ⟨hx.1.1, h⟩)), zero_pow hm.ne']
    _ = ∫ x in Icc (0 : ℝ) t, (t - x) ^ m :=
      setIntegral_congr_fun measurableSet_Icc (fun x hx => by
        rw [ramp, max_eq_left (sub_nonneg.mpr hx.2)])
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le]
      rw [show (∫ x in (0 : ℝ)..t, (t - x) ^ m) = ∫ x in t - t..t - 0, x ^ m from
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ m) t]
      rw [sub_self, sub_zero, integral_pow, zero_pow (by omega), sub_zero]

private theorem pore_subset_box (r : ℝ) : pore r ⊆ box 3 := by
  intro x hx i
  exact ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩

private theorem bump_energy {t : ℝ} (ht : 0 < t) (htq : t ≤ 1 / 4) :
    (∫⁻ x, ENNReal.ofReal (‖gradient (bump t) x‖ ^ 2) ∂poreVolume (1 / 4)) ≤
      ENNReal.ofReal (4 * t ^ 13 / 25) := by
  classical
  have ht1 : t ≤ 1 := htq.trans (by norm_num)
  let g (i j : Fin 3) (x : ℝ) : ℝ :=
    if j = i then 4 * ramp t x ^ 2 else ramp t x ^ 4
  have hg (i j) : Continuous (g i j) := by
    by_cases h : j = i
    · simp only [g, h, if_true]
      exact continuous_const.mul ((ramp_cont t).pow 2)
    · simp only [g, h, if_false]
      exact (ramp_cont t).pow 4
  have hg0 (i j x) : 0 ≤ g i j x := by
    dsimp [g]
    split <;> exact (by positivity)
  have hprod (i : Fin 3) (x : Space) :
      (gradient (bump t) x i) ^ 2 = ∏ j, g i j (x j) := by
    rw [bump_gradient_apply, ← Finset.mul_prod_erase Finset.univ (fun j => g i j (x j))
      (Finset.mem_univ i), show g i i (x i) = 4 * ramp t (x i) ^ 2 by simp [g]]
    rw [show (∏ j ∈ Finset.univ.erase i, g i j (x j)) =
        (∏ j ∈ Finset.univ.erase i, ramp t (x j) ^ 2) ^ 2 by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro j hj
      rw [show g i j (x j) = ramp t (x j) ^ 4 by simp [g, (Finset.mem_erase.mp hj).1]]
      ring]
    ring
  have hterm (i : Fin 3) :
      (∫⁻ x in box 3, ENNReal.ofReal (∏ j, g i j (x j))) =
        ENNReal.ofReal (4 * t ^ 13 / 75) := by
    rw [lintegral_box_prod (g i) (hg i) (hg0 i)]
    congr 1
    rw [Fin.prod_univ_succAbove _ i]
    simp only [g, if_pos rfl, Fin.succAbove_ne, if_false, integral_const_mul,
      integral_ramp_pow ht ht1 (show 0 < (2 : ℕ) by decide),
      integral_ramp_pow ht ht1 (show 0 < (4 : ℕ) by decide), Fin.prod_univ_two]
    push_cast
    ring
  calc
    _ ≤ (∫⁻ x in box 3, ENNReal.ofReal (‖gradient (bump t) x‖ ^ 2)) :=
      lintegral_mono_set (pore_subset_box _)
    _ = ∫⁻ x in box 3, ∑ i, ENNReal.ofReal (∏ j, g i j (x j)) := by
      apply lintegral_congr
      intro x
      rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [hprod]
      exact ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.prod_nonneg fun j _ => hg0 i j (x j))
    _ = ∑ i : Fin 3, ENNReal.ofReal (4 * t ^ 13 / 75) := by
      rw [lintegral_finsetSum]
      · exact Finset.sum_congr rfl (fun i _ => hterm i)
      · intro i _
        exact (continuous_finsetProd _ (fun j _ =>
          (hg i j).comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j))).measurable.ennreal_ofReal
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      congr 1
      simp only [Fin.sum_univ_three]
      ring

private theorem faceEmbedding_cont (i : Fin 3) (a : ℝ) : Continuous (faceEmbedding i a) := by
  unfold faceEmbedding
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simpa only [Fin.insertNth_apply_same] using (continuous_const : Continuous (fun _ : FaceSpace => a))
  · intro j
    simpa only [Fin.insertNth_apply_succAbove] using (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j)

private theorem bump_face (t : ℝ) (i : Fin 3) (a : ℝ) (y : FaceSpace) (k : ℕ) :
    bump t (faceEmbedding i a y) ^ k =
      ramp t a ^ (2 * k) * ∏ j : Fin 2, ramp t (y j) ^ (2 * k) := by
  rw [bump, ← Finset.prod_pow]
  simp_rw [← pow_mul]
  rw [Fin.prod_univ_succAbove _ i]
  simp only [faceEmbedding, WithLp.ofLp_toLp, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private theorem bump_sphere {t : ℝ} (htq : t ≤ 1 / 4)
    (x : Metric.sphere (0 : Space) 1) :
    bump t (cubeCenter + (1 / 4 : ℝ) • (x : Space)) = 0 := by
  have hnorm : ‖(x : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hcoord : |(x : Space) 0| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hnorm] using (PiLp.norm_apply_le (x : Space) 0)
  have hle : t ≤ (cubeCenter + (1 / 4 : ℝ) • (x : Space)) 0 := by
    change t ≤ 1 / 2 + (1 / 4 : ℝ) * (x : Space) 0
    linarith [(abs_le.mp hcoord).1]
  unfold bump
  refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
  rw [ramp_eq_zero hle, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem bump_boundary {t : ℝ} (ht : 0 < t) (htq : t ≤ 1 / 4) {k : ℕ} (hk : 0 < k) :
    (∫⁻ x, ENNReal.ofReal (bump t x ^ k) ∂poreBoundaryArea (1 / 4)) =
      ENNReal.ofReal (3 * t ^ (2 * k) * (t ^ (2 * k + 1) / (2 * k + 1)) ^ 2) := by
  have ht1 : t ≤ 1 := htq.trans (by norm_num)
  have hm : 0 < 2 * k := by omega
  let F : Space → ℝ≥0∞ := fun x => ENNReal.ofReal (bump t x ^ k)
  have hF : Measurable F := (((bump_c1 t).continuous).pow k).measurable.ennreal_ofReal
  have hmap (i : Fin 3) (a : ℝ) :
      (∫⁻ x, F x ∂faceArea i a) =
        ∫⁻ y in box 2, ENNReal.ofReal
          (ramp t a ^ (2 * k) * ∏ j : Fin 2, ramp t (y j) ^ (2 * k)) := by
    rw [faceArea, lintegral_map hF (faceEmbedding_cont i a).measurable]
    exact lintegral_congr (fun y => congrArg ENNReal.ofReal (bump_face t i a y k))
  have hzero (i : Fin 3) : (∫⁻ x, F x ∂faceArea i 1) = 0 := by
    rw [hmap]
    simp [ramp_eq_zero ht1, zero_pow hm.ne']
  let Q : ℝ := t ^ (2 * k) * (t ^ (2 * k + 1) / (2 * k + 1)) ^ 2
  have hlow (i : Fin 3) : (∫⁻ x, F x ∂faceArea i 0) = ENNReal.ofReal Q := by
    have hmeas : Measurable (fun y : FaceSpace =>
        ENNReal.ofReal (∏ j : Fin 2, ramp t (y j) ^ (2 * k))) :=
      (continuous_finsetProd _ (fun j _ =>
        ((ramp_cont t).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j)).pow _)).measurable.ennreal_ofReal
    rw [hmap]
    simp_rw [ENNReal.ofReal_mul (pow_nonneg (ramp_nonneg _ _) _)]
    rw [lintegral_const_mul _ hmeas]
    rw [lintegral_box_prod (fun _ y => ramp t y ^ (2 * k))
      (fun _ => (ramp_cont t).pow _) (fun _ y => pow_nonneg (ramp_nonneg t y) _)]
    simp_rw [integral_ramp_pow ht ht1 hm]
    rw [← ENNReal.ofReal_mul (pow_nonneg (ramp_nonneg _ _) _)]
    simp only [Q, Fin.prod_univ_two, ← pow_two]
    rw [show ramp t 0 = t by simp [ramp, ht.le], Nat.cast_mul]
    norm_num
  have hS : Measurable (fun x : Metric.sphere (0 : Space) 1 =>
      cubeCenter + (1 / 4 : ℝ) • (x : Space)) := by
    fun_prop
  have hsphere : (∫⁻ x, F x ∂Measure.map
      (fun x : Metric.sphere (0 : Space) 1 => cubeCenter + (1 / 4 : ℝ) • (x : Space))
      (volume : Measure Space).toSphere) = 0 := by
    rw [lintegral_map hF hS]
    calc
      _ = ∫⁻ _ : Metric.sphere (0 : Space) 1, 0 ∂(volume : Measure Space).toSphere := by
        apply lintegral_congr
        intro x
        change ENNReal.ofReal (bump t (cubeCenter + (1 / 4 : ℝ) • (x : Space)) ^ k) = 0
        rw [bump_sphere htq, zero_pow hk.ne', ENNReal.ofReal_zero]
      _ = 0 := by simp
  change (∫⁻ x, F x ∂poreBoundaryArea (1 / 4)) = _
  unfold poreBoundaryArea
  simp only [lintegral_add_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    hlow, hzero, add_zero, hsphere, smul_zero]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ Q by dsimp [Q]; positivity)]
  congr 1
  simp only [Fin.sum_univ_three, Q]
  ring

private theorem bump_boundary_two {t : ℝ} (ht : 0 < t) (htq : t ≤ 1 / 4) :
    (∫⁻ x, ENNReal.ofReal (bump t x ^ 2) ∂poreBoundaryArea (1 / 4)) =
      ENNReal.ofReal (3 * t ^ 14 / 25) := by
  rw [bump_boundary ht htq (k := 2) (by decide)]
  congr 1
  norm_num
  <;> ring

private theorem bump_boundary_four {t : ℝ} (ht : 0 < t) (htq : t ≤ 1 / 4) :
    (∫⁻ x, ENNReal.ofReal (|bump t x| ^ 4) ∂poreBoundaryArea (1 / 4)) =
      ENNReal.ofReal (t ^ 26 / 27) := by
  simp_rw [abs_of_nonneg (bump_nonneg t _)]
  rw [bump_boundary ht htq (k := 4) (by decide)]
  congr 1
  norm_num
  <;> ring

private theorem memLp_two_of_lintegral {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Space} {v : Space → E} (hv : Continuous v)
    (h : (∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2) ∂μ) < ⊤) : MemLp v 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable]
  exact ⟨(hv.norm.pow 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ fun x => sq_nonneg ‖v x‖)).mpr h⟩

private theorem bump_gradient_cont (t : ℝ) : Continuous (gradient (bump t)) := by
  exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
    ((bump_c1 t).continuous_fderiv (by norm_num))

private noncomputable def bumpSobolev {t : ℝ} (ht : 0 < t) (htq : t ≤ 1 / 4) :
    PoreSobolev (1 / 4) where
  value := bump t
  weakGradient := gradient (bump t)
  trace := bump t
  value_memLp := by
    apply memLp_two_of_lintegral (bump_c1 t).continuous
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (bump_nonneg t _)]
    calc
      _ ≤ ∫⁻ x in box 3, ENNReal.ofReal (bump t x ^ 2) :=
        lintegral_mono_set (pore_subset_box _)
      _ < ⊤ := by
        simp only [bump, ← Finset.prod_pow, ← pow_mul]
        rw [lintegral_box_prod (fun _ y => ramp t y ^ 4)
          (fun _ => (ramp_cont t).pow _) (fun _ y => pow_nonneg (ramp_nonneg t y) _)]
        exact ENNReal.ofReal_lt_top
  gradient_memLp := memLp_two_of_lintegral (bump_gradient_cont t)
    ((bump_energy ht htq).trans_lt ENNReal.ofReal_lt_top)
  trace_memLp := by
    apply memLp_two_of_lintegral (bump_c1 t).continuous
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (bump_nonneg t _)]
    rw [bump_boundary_two ht htq]
    exact ENNReal.ofReal_lt_top
  approximation := by
    refine ⟨fun _ => bump t, fun _ => bump_c1 t, ?_, ?_, ?_⟩ <;> simp

private theorem compare_bump {A t : ℝ} (hA : 0 < A) (ht : 0 < t) (hAt : A * t ≤ 1 / 100) :
    ENNReal.ofReal (1 / Real.sqrt Real.pi) * ENNReal.ofReal (4 * t ^ 13 / 25) +
        ENNReal.ofReal A * ENNReal.ofReal (3 * t ^ 14 / 25) <
      ENNReal.ofReal (t ^ 26 / 27) ^ (1 / 2 : ℝ) := by
  have hcoef : 1 / Real.sqrt Real.pi ≤ 1 := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)).2
    simpa only [one_mul] using
      (Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ Real.pi by linarith [Real.two_le_pi]))
  have hpow : 0 < t ^ 13 := pow_pos ht _
  have hreal :
      1 / Real.sqrt Real.pi * (4 * t ^ 13 / 25) + A * (3 * t ^ 14 / 25) < t ^ 13 / 6 := by
    calc
      _ ≤ 1 * (4 * t ^ 13 / 25) + A * (3 * t ^ 14 / 25) := by gcongr
      _ = (4 / 25 + 3 / 25 * (A * t)) * t ^ 13 := by ring
      _ ≤ (4 / 25 + 3 / 25 * (1 / 100)) * t ^ 13 := by gcongr
      _ < _ := by linarith
  have hsqrt : t ^ 13 / 6 ≤ Real.sqrt (t ^ 26 / 27) := by
    apply Real.le_sqrt_of_sq_le
    rw [show t ^ 26 = (t ^ 13) ^ 2 by ring]
    nlinarith [sq_nonneg (t ^ 13)]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.sqrt Real.pi),
    ← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity : 0 < t ^ 26 / 27), ← Real.sqrt_eq_rpow]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hreal.trans_le hsqrt)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476734.main) := by
  intro h
  obtain ⟨A, hA, hineq⟩ := h (1 / 4) (by norm_num) (by norm_num)
  let t : ℝ := 1 / (100 * (A + 1))
  have hden : 0 < 100 * (A + 1) := by positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have htq : t ≤ 1 / 4 := by
    dsimp [t]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hAt : A * t ≤ 1 / 100 := by
    dsimp [t]
    rw [mul_one_div]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hu := hineq (bumpSobolev ht htq)
  change (∫⁻ x, ENNReal.ofReal (|bump t x| ^ 4) ∂poreBoundaryArea (1 / 4)) ^ (1 / 2 : ℝ)
    ≤ ENNReal.ofReal (1 / Real.sqrt Real.pi) *
        (∫⁻ x, ENNReal.ofReal (‖gradient (bump t) x‖ ^ 2) ∂poreVolume (1 / 4)) +
      ENNReal.ofReal A * (∫⁻ x, ENNReal.ofReal (bump t x ^ 2) ∂poreBoundaryArea (1 / 4)) at hu
  rw [bump_boundary_four ht htq, bump_boundary_two ht htq] at hu
  apply (compare_bump hA ht hAt).not_ge
  exact hu.trans (add_le_add (mul_le_mul_right (bump_energy ht htq) _) le_rfl)
