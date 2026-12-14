import OMAStatements.S_arxiv_2205_12582

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
open OMA.S_arxiv_2205_12582

namespace OMA.Fab

noncomputable def e3 : Ambient 2 := EuclideanSpace.single (Fin.last 2) 1

lemma e3_norm : ‖e3‖ = 1 := by simp [e3]

lemma e3_inner (x : Ambient 2) : ⟪e3, x⟫ = height (n := 2) x := by
  simp [e3, height, EuclideanSpace.inner_single_left]

lemma inner_e3 (x : Ambient 2) : ⟪x, e3⟫ = height (n := 2) x := by
  rw [real_inner_comm, e3_inner]

lemma e3_self : ⟪e3, e3⟫ = (1:ℝ) := by
  rw [real_inner_self_eq_norm_sq, e3_norm]; norm_num

noncomputable def lvl : Ambient 2 → ℝ := fun x => ⟪e3, x⟫ - 1
noncomputable def ct : Ambient 2 → ℝ := fun x => 2 - ‖x‖ ^ 2

lemma lvl_grad (x : Ambient 2) : HasGradientAt lvl e3 x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun x : Ambient 2 => (innerSL ℝ e3) x - 1) (innerSL ℝ e3) x :=
    ((innerSL ℝ e3).hasFDerivAt).sub_const 1
  refine HasFDerivAt.congr_fderiv (f := lvl) h ?_
  ext y; simp

lemma ct_grad (x : Ambient 2) : HasGradientAt ct ((-2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := h.const_sub 2
  refine HasFDerivAt.congr_fderiv (f := ct) h2 ?_
  ext y
  simp [inner_smul_left]

lemma grad_lvl (x : Ambient 2) : gradient lvl x = e3 := (lvl_grad x).gradient
lemma grad_ct (x : Ambient 2) : gradient ct x = (-2 : ℝ) • x := (ct_grad x).gradient

lemma lvl_smooth : ContDiff ℝ ⊤ lvl :=
  (innerSL ℝ e3).contDiff.sub contDiff_const
lemma ct_smooth : ContDiff ℝ ⊤ ct := by
  unfold ct; exact contDiff_const.sub (contDiff_norm_sq ℝ)

lemma compact_aux : IsCompact {x : Ambient 2 | x ∈ {x : Ambient 2 | 0 < height (n := 2) x} ∧ (lvl x = 0 ∧ 0 ≤ ct x)} := by
  have : {x : Ambient 2 | x ∈ {x : Ambient 2 | 0 < height (n := 2) x} ∧ (lvl x = 0 ∧ 0 ≤ ct x)} =
      {x : Ambient 2 | lvl x = 0} ∩ Metric.closedBall 0 (Real.sqrt 2) := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, Metric.mem_closedBall, dist_zero_right, lvl, ct]
    constructor
    · rintro ⟨_, h1, h2⟩
      refine ⟨h1, ?_⟩
      apply Real.le_sqrt_of_sq_le; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1, ?_⟩
      · rw [← e3_inner]; linarith
      · have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
        have h3 : ‖x‖ ^ 2 ≤ Real.sqrt 2 ^ 2 := by gcongr
        linarith
  rw [this]
  exact (isCompact_closedBall _ _).inter_left (isClosed_eq lvl_smooth.continuous continuous_const)

noncomputable def M0 : Surface 2 where
  neighborhood := {x | 0 < height (n := 2) x}
  open_neighborhood := by
    have : Continuous (fun x : Ambient 2 => height (n := 2) x) := by unfold height; fun_prop
    exact isOpen_lt continuous_const this
  positive_height := fun x hx => hx
  level := lvl
  cut := ct
  smooth_level := lvl_smooth.contDiffOn
  smooth_cut := ct_smooth.contDiffOn
  regular_level := fun x _ _ => by
    rw [grad_lvl]; intro h; have := e3_norm; rw [h] at this; simp at this
  regular_boundary := fun x _ h1 h2 a b hab => by
    rw [grad_lvl, grad_ct] at hab
    have i1 := congrArg (fun v => ⟪e3, v⟫) hab
    have i2 := congrArg (fun v => ⟪x, v⟫) hab
    simp only [inner_add_right, inner_smul_right, e3_self, inner_zero_right, inner_e3,
      real_inner_self_eq_norm_sq, e3_norm, one_pow] at i1 i2
    simp only [lvl, ct] at h1 h2
    rw [e3_inner] at h1 i1
    have hh : height (n := 2) x = 1 := by linarith
    have hn : ‖x‖ ^ 2 = 2 := by linarith
    rw [hh] at i1 i2; rw [hn] at i2
    constructor <;> linarith
  compact_surface := compact_aux

noncomputable def ft (t : ℝ) : Ambient 2 → ℝ := fun x => 1 + t * lvl x

lemma ft_fderiv (t : ℝ) (x : Ambient 2) :
    HasFDerivAt (ft t) (t • InnerProductSpace.toDual ℝ (Ambient 2) e3) x := by
  have h := (hasGradientAt_iff_hasFDerivAt.1 (lvl_grad x))
  exact (h.const_mul t).const_add 1

lemma ft_grad (t : ℝ) (x : Ambient 2) : gradient (ft t) x = t • e3 := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact ft_fderiv t x

lemma ft_smooth (t : ℝ) : ContDiff ℝ ⊤ (ft t) :=
  contDiff_const.add (contDiff_const.mul lvl_smooth)

lemma normal_eq : normal M0 = fun _ => e3 := by
  funext x
  show ‖gradient lvl x‖⁻¹ • gradient lvl x = e3
  rw [grad_lvl, e3_norm]; simp

lemma height_e3 : height (n := 2) e3 = 1 := by rw [← e3_inner, e3_self]

lemma mem_carrier (x : Ambient 2) : x ∈ carrier M0 ↔ height (n := 2) x = 1 ∧ ‖x‖ ^ 2 ≤ 2 := by
  show (0 < height (n := 2) x ∧ (⟪e3, x⟫ - 1 = 0 ∧ 0 ≤ 2 - ‖x‖ ^ 2)) ↔ _
  rw [e3_inner]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, by linarith⟩

lemma boundary_sub (x : Ambient 2) (hx : x ∈ boundary M0) : height (n := 2) x = 1 := by
  have h : (0 < height (n := 2) x ∧ (⟪e3, x⟫ - 1 = 0 ∧ 2 - ‖x‖ ^ 2 = 0)) := hx
  rw [e3_inner] at h; linarith [h.2.1]

lemma ft_one (t : ℝ) (x : Ambient 2) (hx : height (n := 2) x = 1) : ft t x = 1 := by
  simp [ft, lvl, e3_inner, hx]

lemma mean_eq (x : Ambient 2) (hx : height (n := 2) x = 1) : mean M0 x = -1 := by
  unfold mean
  rw [normal_eq]
  simp [height_e3]

lemma tgs_eq (t : ℝ) (x : Ambient 2) : tangentGradSize M0 (ft t) x = 0 := by
  unfold tangentGradSize
  rw [normal_eq, ft_grad]
  simp [inner_smul_left, e3_norm]

lemma nd_eq (t : ℝ) (x : Ambient 2) (hx : height (n := 2) x = 1) :
    normalDerivative M0 (ft t) x = radial (n := 2) x * t + 1 - radial (n := 2) x := by
  unfold normalDerivative
  rw [normal_eq, (ft_fderiv t x).fderiv, ft_one t x hx, inner_e3, height_e3, hx]
  simp [e3_norm]
  ring

lemma radial_ge (x : Ambient 2) (hx : height (n := 2) x = 1) : 1 ≤ radial (n := 2) x := by
  unfold radial
  rw [hx]
  have h := abs_real_inner_le_norm e3 x
  rw [e3_inner, hx, e3_norm] at h
  simp at h
  nlinarith

lemma integrand_eq (t : ℝ) (x : Ambient 2) (hx : height (n := 2) x = 1) :
    radial (n := 2) x * Real.sqrt ((ft t x)^2 * (mean M0 x)^2 + (tangentGradSize M0 (ft t) x)^2) -
      normalDerivative M0 (ft t) x = radial (n := 2) x * (2 - t) - 1 := by
  rw [ft_one t x hx, mean_eq x hx, tgs_eq, nd_eq t x hx]
  norm_num
  ring

lemma meas_carrier : MeasurableSet (carrier M0) :=
  (M0.compact_surface).isClosed.measurableSet

lemma meas_boundary : MeasurableSet (boundary M0) := by
  have h : boundary M0 = {x : Ambient 2 | 0 < height (n := 2) x} ∩ ({x | lvl x = 0} ∩ {x | ct x = 0}) := rfl
  rw [h]
  exact M0.open_neighborhood.measurableSet.inter
    ((isClosed_eq lvl_smooth.continuous continuous_const).measurableSet.inter
      (isClosed_eq ct_smooth.continuous continuous_const).measurableSet)

noncomputable abbrev K : Submodule ℝ (Ambient 2) := (ℝ ∙ e3)ᗮ

lemma finrank_K : Module.finrank ℝ K = 2 := by
  haveI : Fact (Module.finrank ℝ (Ambient 2) = 2 + 1) := ⟨by simp⟩
  have h0 : e3 ≠ 0 := by intro h; have := e3_norm; rw [h] at this; simp at this
  exact Submodule.finrank_orthogonal_span_singleton h0

noncomputable def phi : K → Ambient 2 := fun v => e3 + (v : Ambient 2)

lemma phi_isom : Isometry phi := by
  refine Isometry.of_dist_eq fun v w => ?_
  simp [phi, dist_eq_norm]

lemma carrier_eq : carrier M0 = phi '' Metric.closedBall (0 : K) 1 := by
  ext x
  rw [mem_carrier]
  constructor
  · rintro ⟨h1, h2⟩
    have hmem : x - e3 ∈ K := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, e3_inner, e3_self, h1]
      ring
    refine ⟨⟨x - e3, hmem⟩, ?_, by simp [phi]⟩
    rw [mem_closedBall_zero_iff]
    show ‖x - e3‖ ≤ 1
    have h3 : ‖x - e3‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, e3⟫ + ‖e3‖ ^ 2 := norm_sub_sq_real x e3
    rw [inner_e3, h1, e3_norm] at h3
    nlinarith [norm_nonneg (x - e3)]
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    have hv' : ‖(v : Ambient 2)‖ ≤ 1 := hv
    have ho : ⟪e3, (v : Ambient 2)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2
    have h3 : ‖e3 + (v : Ambient 2)‖ ^ 2 = ‖e3‖ ^ 2 + 2 * ⟪e3, (v : Ambient 2)⟫ + ‖(v : Ambient 2)‖ ^ 2 :=
      norm_add_sq_real e3 _
    rw [ho, e3_norm] at h3
    refine ⟨?_, ?_⟩
    · show height (n := 2) (e3 + (v : Ambient 2)) = 1
      rw [← e3_inner, inner_add_right, e3_self, ho]; ring
    · show ‖e3 + (v : Ambient 2)‖ ^ 2 ≤ 2
      nlinarith [norm_nonneg (v : Ambient 2)]

lemma carrier_meas_pos : 0 < (μHE[2] : Measure (Ambient 2)) (carrier M0) ∧
    (μHE[2] : Measure (Ambient 2)) (carrier M0) < ⊤ := by
  rw [carrier_eq, phi_isom.euclideanHausdorffMeasure_image]
  haveI : (μHE[2] : Measure K).IsAddHaarMeasure := by
    have := MeasureTheory.isAddHaarMeasure_euclideanHausdorffMeasure (E := K)
    rwa [finrank_K] at this
  exact ⟨Metric.measure_closedBall_pos _ _ one_pos, measure_closedBall_lt_top⟩

lemma area_eq : area M0 = (μHE[2] : Measure (Ambient 2)).restrict (carrier M0) := by
  unfold area
  rw [restrict_withDensity meas_carrier]
  have : density (n := 2) 2 =ᵐ[(μHE[2] : Measure (Ambient 2)).restrict (carrier M0)] 1 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' meas_carrier]
    refine Filter.Eventually.of_forall fun x hx => ?_
    have h1 := ((mem_carrier x).1 hx).1
    simp [density, h1]
  rw [withDensity_congr_ae this, withDensity_one]

lemma normsq_ge (x : Ambient 2) (hx : height (n := 2) x = 1) : 1 ≤ ‖x‖ ^ 2 := by
  have h := abs_real_inner_le_norm e3 x
  rw [e3_inner, hx, e3_norm] at h
  simp at h
  nlinarith

lemma radial_eq (x : Ambient 2) (hx : height (n := 2) x = 1) :
    radial (n := 2) x = (‖x‖ ^ 2 + 1) / 2 := by
  unfold radial; rw [hx]; ring

lemma lhs_neg : ∃ t : ℝ, lhs M0 (ft t) < 0 := by
  obtain ⟨hpos, hfin⟩ := carrier_meas_pos
  have ha : 0 < (μHE[2] : Measure (Ambient 2)).real (carrier M0) :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  have hb : ∀ t : ℝ, ∫ x, ft t x ∂boundaryArea M0 = ∫ x, (1:ℝ) ∂boundaryArea M0 := by
    intro t
    unfold boundaryArea
    exact setIntegral_congr_fun meas_boundary (fun x hx => ft_one t x (boundary_sub x hx))
  refine ⟨2 + (|∫ x, (1:ℝ) ∂boundaryArea M0| + 1) / (μHE[2] : Measure (Ambient 2)).real (carrier M0), ?_⟩
  generalize ht : 2 + (|∫ x, (1:ℝ) ∂boundaryArea M0| + 1) / (μHE[2] : Measure (Ambient 2)).real (carrier M0) = t
  have ht2 : 2 ≤ t := by
    rw [← ht]
    have : 0 ≤ (|∫ x, (1:ℝ) ∂boundaryArea M0| + 1) / (μHE[2] : Measure (Ambient 2)).real (carrier M0) := by
      positivity
    linarith
  unfold lhs
  rw [hb t, area_eq]
  have e1 : ∫ x in carrier M0, (radial (n := 2) x *
      Real.sqrt ((ft t x)^2 * (mean M0 x)^2 + (tangentGradSize M0 (ft t) x)^2) -
      normalDerivative M0 (ft t) x) ∂(μHE[2] : Measure (Ambient 2)) =
      ∫ x in carrier M0, ((‖x‖ ^ 2 + 1) / 2 * (2 - t) - 1) ∂(μHE[2] : Measure (Ambient 2)) := by
    refine setIntegral_congr_fun meas_carrier (fun x hx => ?_)
    have h1 := ((mem_carrier x).1 hx).1
    show _ = (‖x‖ ^ 2 + 1) / 2 * (2 - t) - 1
    rw [← radial_eq x h1]
    exact integrand_eq t x h1
  have hint1 : IntegrableOn (fun x : Ambient 2 => (‖x‖ ^ 2 + 1) / 2 * (2 - t) - 1) (carrier M0)
      (μHE[2] : Measure (Ambient 2)) := by
    refine Measure.integrableOn_of_bounded (M := 3 / 2 * |2 - t| + 1) hfin.ne ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [ae_restrict_iff' meas_carrier]
      refine Filter.Eventually.of_forall fun x hx => ?_
      obtain ⟨h1, h2⟩ := (mem_carrier x).1 hx
      rw [Real.norm_eq_abs]
      have h3 : |(‖x‖ ^ 2 + 1) / 2 * (2 - t)| ≤ 3 / 2 * |2 - t| := by
        rw [abs_mul]
        have : |(‖x‖ ^ 2 + 1) / 2| ≤ 3 / 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖x‖]
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      calc |(‖x‖ ^ 2 + 1) / 2 * (2 - t) - 1| ≤ |(‖x‖ ^ 2 + 1) / 2 * (2 - t)| + |(1:ℝ)| := abs_sub _ _
        _ ≤ 3 / 2 * |2 - t| + 1 := by rw [abs_one]; linarith
  have hint2 : IntegrableOn (fun _ : Ambient 2 => (1 - t)) (carrier M0)
      (μHE[2] : Measure (Ambient 2)) := integrableOn_const hfin.ne
  have e2 : ∫ x in carrier M0, ((‖x‖ ^ 2 + 1) / 2 * (2 - t) - 1) ∂(μHE[2] : Measure (Ambient 2)) ≤
      ∫ x in carrier M0, (1 - t) ∂(μHE[2] : Measure (Ambient 2)) := by
    refine setIntegral_mono_on hint1 hint2 meas_carrier (fun x hx => ?_)
    have h1 := normsq_ge x ((mem_carrier x).1 hx).1
    nlinarith
  have e3 : ∫ x in carrier M0, (1 - t) ∂(μHE[2] : Measure (Ambient 2)) =
      (μHE[2] : Measure (Ambient 2)).real (carrier M0) * (1 - t) := by
    rw [setIntegral_const]; simp
  rw [e1]
  have e4 : (μHE[2] : Measure (Ambient 2)).real (carrier M0) * (1 - t) =
      - (μHE[2] : Measure (Ambient 2)).real (carrier M0) - |∫ x, (1:ℝ) ∂boundaryArea M0| - 1 := by
    rw [← ht]; field_simp; ring
  have := le_abs_self (∫ x, (1:ℝ) ∂boundaryArea M0)
  linarith

end OMA.Fab

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_12582.main) := by
  intro h
  obtain ⟨C, hC, hall⟩ := h 2 le_rfl
  obtain ⟨t, ht⟩ := OMA.Fab.lhs_neg
  have key := hall OMA.Fab.M0 (OMA.Fab.ft t) (OMA.Fab.ft_smooth t).contDiffOn
    (fun x hx => by rw [OMA.Fab.ft_one t x ((OMA.Fab.mem_carrier x).1 hx).1]; norm_num)
  have h0 : 0 ≤ OMA.S_arxiv_2205_12582.lhs OMA.Fab.M0 (OMA.Fab.ft t) := by
    refine le_trans (mul_nonneg hC.le (Real.rpow_nonneg ?_ _)) key
    rw [OMA.Fab.area_eq]
    refine setIntegral_nonneg OMA.Fab.meas_carrier (fun x hx => ?_)
    rw [OMA.Fab.ft_one t x ((OMA.Fab.mem_carrier x).1 hx).1]
    simp
  linarith
