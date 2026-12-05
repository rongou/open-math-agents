import OMAStatements.S_arxiv_2205_12582
import Mathlib

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace OMA.S_arxiv_2205_12582

-- the vertical unit vector
noncomputable def e2 : Ambient 2 := basis (n := 2) (Fin.last 2)

lemma height_eq_proj : (height (n := 2)) = fun x => (EuclideanSpace.proj (Fin.last 2) : Ambient 2 →L[ℝ] ℝ) x := rfl

lemma toDual_e2 : InnerProductSpace.toDual ℝ (Ambient 2) e2 = (EuclideanSpace.proj (Fin.last 2) : Ambient 2 →L[ℝ] ℝ) := by
  ext y
  simp [e2, basis, EuclideanSpace.inner_single_left]

lemma height_e2 : height (n := 2) e2 = 1 := by
  simp [height, e2, basis]

lemma inner_e2 (x : Ambient 2) : ⟪x, e2⟫ = height (n := 2) x := by
  simp [height, e2, basis, EuclideanSpace.inner_single_right]

lemma norm_e2 : ‖e2‖ = 1 := by
  simp [e2, basis]

lemma hasFDerivAt_height (x : Ambient 2) :
    HasFDerivAt (height (n := 2)) (InnerProductSpace.toDual ℝ (Ambient 2) e2) x := by
  rw [toDual_e2, height_eq_proj]
  exact (EuclideanSpace.proj (Fin.last 2) : Ambient 2 →L[ℝ] ℝ).hasFDerivAt

lemma gradient_level (x : Ambient 2) :
    gradient (fun y : Ambient 2 => height (n := 2) y - 1) x = e2 := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasFDerivAt_height x).sub_const 1

lemma gradient_cut (x : Ambient 2) :
    gradient (fun y : Ambient 2 => 2 - ‖y‖ ^ 2) x = -((2 : ℝ) • x) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_sub 2
  refine h.congr_fderiv ?_
  ext y
  simp

-- the test function
noncomputable def tf (A : ℝ) : Ambient 2 → ℝ := fun x => 1 + A * (height (n := 2) x - 1)

lemma hasFDerivAt_tf (A : ℝ) (x : Ambient 2) :
    HasFDerivAt (tf A) (InnerProductSpace.toDual ℝ (Ambient 2) (A • e2)) x := by
  have h := (((hasFDerivAt_height x).sub_const 1).const_mul A).const_add 1
  rw [map_smul]
  exact h

lemma gradient_tf (A : ℝ) (x : Ambient 2) : gradient (tf A) x = A • e2 := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_tf A x

lemma fderiv_tf (A : ℝ) (x : Ambient 2) : fderiv ℝ (tf A) x e2 = A := by
  rw [(hasFDerivAt_tf A x).fderiv]
  simp [norm_e2]

lemma contDiff_tf (A : ℝ) : ContDiff ℝ ⊤ (tf A) := by
  unfold tf
  rw [height_eq_proj]
  fun_prop

-- the isometric embedding of the plane at height one
noncomputable def emb (u : EuclideanSpace ℝ (Fin 2)) : Ambient 2 := !₂[u 0, u 1, 1]

lemma emb_isometry : Isometry emb := by
  refine Isometry.of_dist_eq fun u v => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp [emb, Fin.sum_univ_three, Fin.sum_univ_two]

-- the carrier of the flat disc
def S0 : Set (Ambient 2) :=
  {x ∈ {x : Ambient 2 | 0 < height (n := 2) x} |
    (fun y : Ambient 2 => height (n := 2) y - 1) x = 0 ∧ 0 ≤ (fun y : Ambient 2 => 2 - ‖y‖ ^ 2) x}

lemma S0_eq : S0 = emb '' Metric.closedBall 0 1 := by
  ext x
  constructor
  · rintro ⟨hx0, hx1, hx2⟩
    have h1 : x 2 = 1 := by
      have : height (n := 2) x - 1 = 0 := hx1
      have h' : height (n := 2) x = x 2 := rfl
      linarith
    have h2 : ‖x‖ ^ 2 ≤ 2 := by
      have : 0 ≤ 2 - ‖x‖ ^ 2 := hx2
      linarith
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h2
    refine ⟨!₂[x 0, x 1], ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have : ‖(!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp
        nlinarith
      nlinarith [norm_nonneg (!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2))]
    · ext i
      fin_cases i <;> simp [emb, h1]
  · rintro ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hu2
    refine ⟨?_, ?_, ?_⟩
    · show 0 < height (n := 2) (emb u)
      simp [height, emb]
    · show height (n := 2) (emb u) - 1 = 0
      simp [height, emb]
    · show 0 ≤ 2 - ‖emb u‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [emb]
      linarith

-- the flat disc at height one
noncomputable def M0 : Surface 2 where
  neighborhood := {x : Ambient 2 | 0 < height (n := 2) x}
  open_neighborhood := by
    apply isOpen_lt continuous_const
    rw [height_eq_proj]
    exact (EuclideanSpace.proj (Fin.last 2) : Ambient 2 →L[ℝ] ℝ).continuous
  positive_height := fun x hx => hx
  level := fun y : Ambient 2 => height (n := 2) y - 1
  cut := fun y : Ambient 2 => 2 - ‖y‖ ^ 2
  smooth_level := by
    rw [height_eq_proj]
    exact ((EuclideanSpace.proj (Fin.last 2) : Ambient 2 →L[ℝ] ℝ).contDiff.sub
      contDiff_const).contDiffOn
  smooth_cut := (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  regular_level := by
    intro x _ _
    rw [gradient_level]
    intro h
    have := norm_e2
    rw [h] at this
    simp at this
  regular_boundary := by
    intro x hx hl hc a b hab
    rw [gradient_level, gradient_cut] at hab
    have h1 : height (n := 2) x = 1 := by
      have : height (n := 2) x - 1 = 0 := hl
      linarith
    have h2 : ‖x‖ ^ 2 = 2 := by
      have : 2 - ‖x‖ ^ 2 = 0 := hc
      linarith
    have k1 := congrArg (fun v : Ambient 2 => ⟪v, x⟫) hab
    have k2 := congrArg (fun v : Ambient 2 => ⟪v, e2⟫) hab
    simp only [inner_add_left, inner_smul_left, inner_neg_left, inner_zero_left,
      real_inner_self_eq_norm_sq, real_inner_comm x e2, inner_e2, h1, h2, norm_e2] at k1 k2
    simp at k1 k2
    constructor <;> linarith
  compact_surface := by
    have h := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image emb_isometry.continuous
    rw [← S0_eq] at h
    exact h

lemma normal_M0 : normal M0 = fun _ => e2 := by
  funext x
  show ‖gradient (fun y : Ambient 2 => height (n := 2) y - 1) x‖⁻¹ •
    gradient (fun y : Ambient 2 => height (n := 2) y - 1) x = e2
  rw [gradient_level, norm_e2]
  simp

lemma mean_M0 (x : Ambient 2) : mean M0 x = -1 := by
  unfold mean
  rw [normal_M0]
  simp [height_e2]

lemma tgs_M0 (A : ℝ) (x : Ambient 2) : tangentGradSize M0 (tf A) x = 0 := by
  unfold tangentGradSize
  rw [normal_M0, gradient_tf]
  simp [inner_smul_left, norm_e2]

lemma nd_M0 (A : ℝ) (x : Ambient 2) : normalDerivative M0 (tf A) x =
    height (n := 2) x * radial (n := 2) x * A +
      tf A x * (height (n := 2) x - radial (n := 2) x) := by
  unfold normalDerivative
  rw [normal_M0]
  simp only [fderiv_tf, inner_e2, height_e2, mul_one]

-- the integrand of the area term
noncomputable def integrand (A : ℝ) (x : Ambient 2) : ℝ :=
  radial (n := 2) x * Real.sqrt ((tf A x) ^ 2 * (mean M0 x) ^ 2 +
    (tangentGradSize M0 (tf A) x) ^ 2) - normalDerivative M0 (tf A) x

lemma S0_height {x : Ambient 2} (hx : x ∈ S0) : height (n := 2) x = 1 := by
  have : height (n := 2) x - 1 = 0 := hx.2.1
  linarith

lemma S0_norm {x : Ambient 2} (hx : x ∈ S0) : ‖x‖ ^ 2 ≤ 2 := by
  have : 0 ≤ 2 - ‖x‖ ^ 2 := hx.2.2
  linarith

lemma tf_S0 (A : ℝ) {x : Ambient 2} (hx : height (n := 2) x = 1) : tf A x = 1 := by
  simp [tf, hx]

lemma integrand_eq (A : ℝ) {x : Ambient 2} (hx : height (n := 2) x = 1) :
    integrand A x = radial (n := 2) x * (2 - A) - 1 := by
  unfold integrand
  rw [mean_M0, tgs_M0, nd_M0, tf_S0 A hx, hx]
  norm_num
  ring

lemma radial_S0 {x : Ambient 2} (hx : x ∈ S0) :
    1 / 2 ≤ radial (n := 2) x ∧ radial (n := 2) x ≤ 3 / 2 := by
  have h1 := S0_height hx
  have h2 := S0_norm hx
  unfold radial
  rw [h1]
  have e : (‖x‖ ^ 2 + 1) / (2 * (1 : ℝ)) = (‖x‖ ^ 2 + 1) / 2 := by ring
  rw [e]
  constructor <;> linarith [sq_nonneg ‖x‖]

lemma measurable_height : Measurable (height (n := 2)) := by
  rw [height_eq_proj]
  exact (EuclideanSpace.proj (Fin.last 2) : Ambient 2 →L[ℝ] ℝ).continuous.measurable

lemma measurable_radial : Measurable (radial (n := 2)) := by
  show Measurable (fun x : Ambient 2 => (‖x‖ ^ 2 + 1) / (2 * height (n := 2) x))
  exact ((continuous_norm.pow 2).measurable.add measurable_const).div
    (measurable_const.mul measurable_height)

lemma measurable_S0 : MeasurableSet S0 := by
  rw [S0_eq]
  exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image
    emb_isometry.continuous).isClosed.measurableSet

lemma measurable_boundary : MeasurableSet (boundary M0) := by
  have h1 : MeasurableSet {x : Ambient 2 | 0 < height (n := 2) x} :=
    measurableSet_lt measurable_const measurable_height
  have h2 : MeasurableSet {x : Ambient 2 | height (n := 2) x - 1 = 0} :=
    measurableSet_eq_fun (measurable_height.sub measurable_const) measurable_const
  have h3 : MeasurableSet {x : Ambient 2 | 2 - ‖x‖ ^ 2 = 0} :=
    measurableSet_eq_fun (measurable_const.sub (continuous_norm.pow 2).measurable)
      measurable_const
  exact h1.inter (h2.inter h3)

lemma density_S0 {x : Ambient 2} (hx : x ∈ S0) : density (n := 2) 2 x = 1 := by
  simp [density, S0_height hx]

lemma wd_S0 : ((μHE[2] : Measure (Ambient 2)).withDensity (density 2)) S0 =
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have e : ∫⁻ x in S0, density (n := 2) 2 x ∂(μHE[2] : Measure (Ambient 2)) =
      ∫⁻ x in S0, 1 ∂(μHE[2] : Measure (Ambient 2)) :=
    setLIntegral_congr_fun measurable_S0 (fun x hx => density_S0 hx)
  rw [withDensity_apply _ measurable_S0, e, setLIntegral_one, S0_eq,
    emb_isometry.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

lemma wd_S0_ne_top : ((μHE[2] : Measure (Ambient 2)).withDensity (density 2)) S0 ≠ ⊤ := by
  rw [wd_S0]
  exact measure_closedBall_lt_top.ne

lemma wd_S0_pos : 0 < ((μHE[2] : Measure (Ambient 2)).withDensity (density 2)) S0 := by
  rw [wd_S0]
  exact Metric.measure_closedBall_pos volume 0 one_pos

lemma lhs_eq (A : ℝ) : lhs M0 (tf A) =
    (∫ x in S0, integrand A x ∂((μHE[2] : Measure (Ambient 2)).withDensity (density 2))) +
      ∫ x in boundary M0, tf A x
        ∂((μHE[2 - 1] : Measure (Ambient 2)).withDensity (density (2 - 1))) := rfl

lemma area_eq : area M0 = ((μHE[2] : Measure (Ambient 2)).withDensity (density 2)).restrict S0 :=
  rfl

-- the area term is very negative
lemma area_term (μ : Measure (Ambient 2)) (hfin : μ S0 ≠ ⊤) (A : ℝ) (hA : 2 ≤ A) :
    ∫ x in S0, integrand A x ∂μ ≤ μ.real S0 * (-A / 2) := by
  have e1 : ∫ x in S0, integrand A x ∂μ = ∫ x in S0, (radial (n := 2) x * (2 - A) - 1) ∂μ :=
    setIntegral_congr_fun measurable_S0 (fun x hx => integrand_eq A (S0_height hx))
  have hint : IntegrableOn (fun x : Ambient 2 => radial (n := 2) x * (2 - A) - 1) S0 μ := by
    refine Measure.integrableOn_of_bounded (M := 3 / 2 * (A - 2) + 1) hfin
      ((measurable_radial.mul measurable_const).sub measurable_const).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurable_S0] with x hx
    obtain ⟨r1, r2⟩ := radial_S0 hx
    have p1 : 0 ≤ (radial (n := 2) x - 1 / 2) * (A - 2) := mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ (3 / 2 - radial (n := 2) x) * (A - 2) := mul_nonneg (by linarith) (by linarith)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hint2 : IntegrableOn (fun _ : Ambient 2 => (-A / 2 : ℝ)) S0 μ :=
    integrableOn_const hfin
  have e2 : ∫ x in S0, (radial (n := 2) x * (2 - A) - 1) ∂μ ≤ ∫ _ in S0, (-A / 2 : ℝ) ∂μ := by
    refine setIntegral_mono_on hint hint2 measurable_S0 ?_
    intro x hx
    obtain ⟨r1, r2⟩ := radial_S0 hx
    have p1 : 0 ≤ (radial (n := 2) x - 1 / 2) * (A - 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  rw [e1]
  refine e2.trans ?_
  rw [setIntegral_const, smul_eq_mul]

lemma boundary_term (ν : Measure (Ambient 2)) (A : ℝ) :
    ∫ x in boundary M0, tf A x ∂ν = ν.real (boundary M0) := by
  have e1 : ∫ x in boundary M0, tf A x ∂ν = ∫ _ in boundary M0, (1 : ℝ) ∂ν := by
    refine setIntegral_congr_fun measurable_boundary ?_
    intro x hx
    have h : height (n := 2) x - 1 = 0 := hx.2.1
    exact tf_S0 A (by linarith)
  rw [e1, setIntegral_const, smul_eq_mul, mul_one]

end OMA.S_arxiv_2205_12582

open OMA.S_arxiv_2205_12582

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_12582.main) := by
  intro h
  obtain ⟨C, hC, hall⟩ := h 2 le_rfl
  have ha : 0 < ((μHE[2] : Measure (Ambient 2)).withDensity (density 2)).real S0 :=
    ENNReal.toReal_pos wd_S0_pos.ne' wd_S0_ne_top
  have hb : 0 ≤ ((μHE[2 - 1] : Measure (Ambient 2)).withDensity
      (density (2 - 1))).real (boundary M0) := measureReal_nonneg
  set a : ℝ := ((μHE[2] : Measure (Ambient 2)).withDensity (density 2)).real S0 with ha_def
  set b : ℝ := ((μHE[2 - 1] : Measure (Ambient 2)).withDensity
      (density (2 - 1))).real (boundary M0) with hb_def
  have hA2 : (2 : ℝ) ≤ 2 + 2 * (b / a) := by
    have := div_nonneg hb ha.le
    linarith
  have key := hall M0 (tf (2 + 2 * (b / a))) (contDiff_tf _).contDiffOn
    (fun x hx => by rw [tf_S0 _ (S0_height hx)]; exact one_pos)
  have hl : lhs M0 (tf (2 + 2 * (b / a))) < 0 := by
    rw [lhs_eq, boundary_term]
    have h1 := area_term ((μHE[2] : Measure (Ambient 2)).withDensity (density 2))
      wd_S0_ne_top (2 + 2 * (b / a)) hA2
    have h2 : a * (-(2 + 2 * (b / a)) / 2) = -a - b := by
      field_simp
      ring
    rw [← ha_def, h2] at h1
    rw [← hb_def]
    linarith
  refine absurd key (not_le.mpr (lt_of_lt_of_le hl ?_))
  apply mul_nonneg hC.le
  apply Real.rpow_nonneg
  apply integral_nonneg_of_ae
  rw [area_eq]
  filter_upwards [ae_restrict_mem measurable_S0] with x hx
  rw [tf_S0 _ (S0_height hx)]
  simp
