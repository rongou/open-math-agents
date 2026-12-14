import OMAStatements.S_mo_97875
import Mathlib

namespace LabC
open OMA.S_mo_97875 MeasureTheory ProbabilityTheory

/-- W4: for an angle in (-pi, pi), both cosines are positive exactly on the central interval. -/
theorem angle_iff (γ θ : ℝ) (h0 : 0 < γ) (hπ : γ < Real.pi) (h1 : -Real.pi < θ)
    (h2 : θ < Real.pi) :
    (0 < Real.cos (θ - γ / 2) ∧ 0 < Real.cos (θ + γ / 2)) ↔
      (γ / 2 - Real.pi / 2 < θ ∧ θ < Real.pi / 2 - γ / 2) := by
  constructor
  · rintro ⟨h3, h4⟩
    constructor
    · by_contra hcon
      rw [not_lt] at hcon
      have h5 : Real.cos (γ / 2 - θ) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      have e : Real.cos (γ / 2 - θ) = Real.cos (θ - γ / 2) := by
        rw [← Real.cos_neg, neg_sub]
      rw [e] at h5
      linarith
    · by_contra hcon
      rw [not_lt] at hcon
      have h5 : Real.cos (θ + γ / 2) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      linarith
  · rintro ⟨h3, h4⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

/-- The radial integral. -/
theorem radial :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) = 1 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => -r ^ 2 / 2) (-x) x := by
      have h := ((hasDerivAt_pow 2 x).fun_neg).div_const 2
      refine h.congr_deriv ?_
      norm_num
      ring
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (-r ^ 2 / 2))
        (Real.exp (-x ^ 2 / 2) * -x) x := h1.exp
    have h3 := h2.fun_neg
    refine h3.congr_deriv ?_
    ring
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x * Real.exp (-x ^ 2 / 2) :=
    fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
  have hlim : Filter.Tendsto (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ => (-(1 / 2) : ℝ) * r ^ 2) Filter.atTop Filter.atBot :=
      (Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num)
    have h2 : Filter.Tendsto (fun r : ℝ => Real.exp ((-(1 / 2) : ℝ) * r ^ 2)) Filter.atTop
        (nhds 0) := Real.tendsto_exp_atBot.comp h1
    have h3 := h2.neg
    rw [neg_zero] at h3
    refine h3.congr (fun r => ?_)
    show -Real.exp ((-(1 / 2) : ℝ) * r ^ 2) = -Real.exp (-r ^ 2 / 2)
    rw [show (-(1 / 2) : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  have hval : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 0 - -Real.exp (-(0 : ℝ) ^ 2 / 2) :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hpos)), hval]
  simp

/-- W1: the product of two standard Gaussians as a density against Lebesgue measure. -/
theorem prod_eq :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun z => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, Measure.volume_eq_prod]
  exact prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1)

/-- The density in polar coordinates. -/
theorem dens (r θ : ℝ) :
    gaussianPDF 0 1 (r * Real.cos θ) * gaussianPDF 0 1 (r * Real.sin θ) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 2)) := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hs : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have h1 : -(r * Real.cos θ) ^ 2 / 2 + -(r * Real.sin θ) ^ 2 / 2 = -r ^ 2 / 2 := by
    have h := Real.cos_sq_add_sin_sq θ
    have h' : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [h, mul_one]
    rw [← h']
    ring
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, hs, h1]

/-- Part W: the Gaussian measure of the planar wedge of opening pi - gamma. -/
theorem wedge :
    ∀ γ : ℝ, 0 < γ → γ < Real.pi →
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | 0 < p.1 * Real.cos (γ / 2) + p.2 * Real.sin (γ / 2) ∧
          0 < p.1 * Real.cos (γ / 2) - p.2 * Real.sin (γ / 2)} = (Real.pi - γ) / (2 * Real.pi) := by
  intro γ h0 hπ
  have hWm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 * Real.cos (γ / 2) + p.2 * Real.sin (γ / 2) ∧
      0 < p.1 * Real.cos (γ / 2) - p.2 * Real.sin (γ / 2)} := by
    have hc1 : Continuous
        (fun p : ℝ × ℝ => p.1 * Real.cos (γ / 2) + p.2 * Real.sin (γ / 2)) := by
      fun_prop
    have hc2 : Continuous
        (fun p : ℝ × ℝ => p.1 * Real.cos (γ / 2) - p.2 * Real.sin (γ / 2)) := by
      fun_prop
    exact ((isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)).measurableSet
  have hG : AEMeasurable (fun r : ℝ => ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    apply Measurable.aemeasurable
    fun_prop
  have hH : AEMeasurable
      ((Set.Ioo (γ / 2 - Real.pi / 2) (Real.pi / 2 - γ / 2)).indicator
        (fun _ : ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹)))
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    apply Measurable.aemeasurable
    exact measurable_const.indicator measurableSet_Ioo
  have h4 : Set.EqOn
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
        ({p : ℝ × ℝ | 0 < p.1 * Real.cos (γ / 2) + p.2 * Real.sin (γ / 2) ∧
          0 < p.1 * Real.cos (γ / 2) - p.2 * Real.sin (γ / 2)}).indicator
          (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) (polarCoord.symm p))
      (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * Real.exp (-p.1 ^ 2 / 2)) *
        (Set.Ioo (γ / 2 - Real.pi / 2) (Real.pi / 2 - γ / 2)).indicator
          (fun _ : ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹)) p.2)
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ1, hθ2⟩
    have hr' : (0 : ℝ) < r := hr
    have hθ1' : -Real.pi < θ := hθ1
    have hθ2' : θ < Real.pi := hθ2
    have e1 : r * Real.cos θ * Real.cos (γ / 2) + r * Real.sin θ * Real.sin (γ / 2) =
        r * Real.cos (θ - γ / 2) := by rw [Real.cos_sub]; ring
    have e2 : r * Real.cos θ * Real.cos (γ / 2) - r * Real.sin θ * Real.sin (γ / 2) =
        r * Real.cos (θ + γ / 2) := by rw [Real.cos_add]; ring
    have hmem : ((r * Real.cos θ, r * Real.sin θ) ∈
        {p : ℝ × ℝ | 0 < p.1 * Real.cos (γ / 2) + p.2 * Real.sin (γ / 2) ∧
          0 < p.1 * Real.cos (γ / 2) - p.2 * Real.sin (γ / 2)}) ↔
        θ ∈ Set.Ioo (γ / 2 - Real.pi / 2) (Real.pi / 2 - γ / 2) := by
      show (0 < r * Real.cos θ * Real.cos (γ / 2) + r * Real.sin θ * Real.sin (γ / 2) ∧
        0 < r * Real.cos θ * Real.cos (γ / 2) - r * Real.sin θ * Real.sin (γ / 2)) ↔ _
      rw [e1, e2, mul_pos_iff_of_pos_left hr', mul_pos_iff_of_pos_left hr',
        angle_iff γ θ h0 hπ hθ1' hθ2', Set.mem_Ioo]
    show ENNReal.ofReal r •
        ({p : ℝ × ℝ | 0 < p.1 * Real.cos (γ / 2) + p.2 * Real.sin (γ / 2) ∧
          0 < p.1 * Real.cos (γ / 2) - p.2 * Real.sin (γ / 2)}).indicator
          (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2)
          (r * Real.cos θ, r * Real.sin θ) =
      ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) *
        (Set.Ioo (γ / 2 - Real.pi / 2) (Real.pi / 2 - γ / 2)).indicator
          (fun _ : ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹)) θ
    by_cases hθ : θ ∈ Set.Ioo (γ / 2 - Real.pi / 2) (Real.pi / 2 - γ / 2)
    · rw [Set.indicator_of_mem (hmem.mpr hθ), Set.indicator_of_mem hθ, dens, smul_eq_mul,
        ← ENNReal.ofReal_mul hr'.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · rw [Set.indicator_of_notMem (fun h => hθ (hmem.mp h)), Set.indicator_of_notMem hθ,
        smul_zero, mul_zero]
  have hsub : Set.Ioo (γ / 2 - Real.pi / 2) (Real.pi / 2 - γ / 2) ⊆ Set.Ioo (-Real.pi) Real.pi := by
    intro θ hθ
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h6 : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      (Set.Ioo (γ / 2 - Real.pi / 2) (Real.pi / 2 - γ / 2)).indicator
        (fun _ : ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹)) θ =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (Real.pi - γ) := by
    rw [setLIntegral_indicator measurableSet_Ioo, setLIntegral_const,
      Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    congr 2
    ring
  have h5 : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (p.1 * Real.exp (-p.1 ^ 2 / 2)) *
        (Set.Ioo (γ / 2 - Real.pi / 2) (Real.pi / 2 - γ / 2)).indicator
          (fun _ : ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹)) p.2 =
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2))) *
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          (Set.Ioo (γ / 2 - Real.pi / 2) (Real.pi / 2 - γ / 2)).indicator
            (fun _ : ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹)) θ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod_mul hG hH
  have key : ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | 0 < p.1 * Real.cos (γ / 2) + p.2 * Real.sin (γ / 2) ∧
        0 < p.1 * Real.cos (γ / 2) - p.2 * Real.sin (γ / 2)} =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (Real.pi - γ) := by
    rw [prod_eq, withDensity_apply _ hWm, ← lintegral_indicator hWm,
      ← lintegral_comp_polarCoord_symm,
      setLIntegral_congr_fun polarCoord.open_target.measurableSet h4, polarCoord_target,
      h5, radial, one_mul, h6]
  rw [measureReal_def, key, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by linarith)]
  rw [div_eq_inv_mul]

end LabC

namespace LabB
open OMA.S_mo_97875 MeasureTheory ProbabilityTheory

theorem neg_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (S : Set E) :
    (stdGaussian E) {x | -x ∈ S} = (stdGaussian E) S := by
  have e : MeasurableEmbedding (fun x : E => -x) := (Homeomorph.neg E).measurableEmbedding
  have h2 : (stdGaussian E).map (fun x : E => -x) = stdGaussian E :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  calc (stdGaussian E) {x | -x ∈ S} = (stdGaussian E).map (fun x : E => -x) S :=
        (e.map_apply _ S).symm
    _ = (stdGaussian E) S := by rw [h2]

theorem null_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u : E) (hu : u ≠ 0) :
    (stdGaussian E) {x | inner ℝ u x = 0} = 0 := by
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at hmap
  have hv : (‖innerSL ℝ u‖ ^ 2).toNNReal ≠ 0 := by
    simp [innerSL_apply_norm, hu]
  have hns : NullSingletonClass (gaussianReal 0 (‖innerSL ℝ u‖ ^ 2).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  have h0 : (stdGaussian E).map (innerSL ℝ u) {0} = 0 := by
    rw [hmap]
    exact measure_singleton 0
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at h0
  exact h0

theorem pi_map_pair :
    (Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)).map (fun y : Fin 4 → ℝ => (y 0, y 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hpre : (fun y : Fin 4 → ℝ => (y 0, y 1)) ⁻¹' (s ×ˢ t) =
      Set.pi Set.univ (![s, t, Set.univ, Set.univ] : Fin 4 → Set ℝ) := by
    ext y
    simp [Set.mem_pi, Fin.forall_fin_succ]
  rw [hpre, Measure.pi_pi]
  simp [Fin.prod_univ_four]

theorem plane_aux (e1 e2 : EuclideanSpace ℝ (Fin 4)) (h1 : ‖e1‖ = 1) (h2 : ‖e2‖ = 1)
    (h12 : inner ℝ e1 e2 = 0) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | (inner ℝ e1 x, inner ℝ e2 x) ∈ S} =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) S := by
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 4)).domRestrict
      (![e1, e2, 0, 0] : Fin 4 → EuclideanSpace ℝ (Fin 4))) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases hi with rfl | rfl
      · simpa using h1
      · simpa using h2
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · simpa using h12
      · simpa [real_inner_comm] using h12
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = e1 := by simpa using hb 0 (by simp)
  have hb1 : b 1 = e2 := by simpa using hb 1 (by simp)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 4) => (inner ℝ e1 x, inner ℝ e2 x)) := by
    fun_prop
  have hset : {x : EuclideanSpace ℝ (Fin 4) | (inner ℝ e1 x, inner ℝ e2 x) ∈ S} =
      (fun x : EuclideanSpace ℝ (Fin 4) => (inner ℝ e1 x, inner ℝ e2 x)) ⁻¹' S := rfl
  rw [hset, stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_apply (by fun_prop) (hmeas hS),
    ← pi_map_pair, Measure.map_apply (by fun_prop) hS]
  congr 1
  ext y
  simp only [Set.mem_preimage]
  rw [← hb0, ← hb1, b.orthonormal.inner_right_fintype, b.orthonormal.inner_right_fintype]

theorem plane :
    ∀ e1 e2 : EuclideanSpace ℝ (Fin 4), ‖e1‖ = 1 → ‖e2‖ = 1 → inner ℝ e1 e2 = 0 →
      ∀ S : Set (ℝ × ℝ), MeasurableSet S →
        (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | (inner ℝ e1 x, inner ℝ e2 x) ∈ S} =
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) S :=
  fun e1 e2 h1 h2 h12 S hS => plane_aux e1 e2 h1 h2 h12 S hS

theorem null :
    ∀ u : EuclideanSpace ℝ (Fin 4), u ≠ 0 →
      (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | inner ℝ u x = 0} = 0 :=
  fun u hu => null_aux u hu

theorem neg :
    ∀ S : Set (EuclideanSpace ℝ (Fin 4)),
      (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | -x ∈ S} = (stdGaussian (EuclideanSpace ℝ (Fin 4))) S :=
  fun S => neg_aux S

end LabB

namespace LabD
open OMA.S_mo_97875 MeasureTheory ProbabilityTheory

theorem core
    (hG : ∀ e1 e2 : EuclideanSpace ℝ (Fin 4), ‖e1‖ = 1 → ‖e2‖ = 1 → inner ℝ e1 e2 = 0 →
        ∀ S : Set (ℝ × ℝ), MeasurableSet S →
          (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | (inner ℝ e1 x, inner ℝ e2 x) ∈ S} =
            ((gaussianReal 0 1).prod (gaussianReal 0 1)) S)
    (u v : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (c s : ℝ) (hc : 0 < c) (hs : 0 < s)
    (hc2 : 2 * c ^ 2 - 1 = inner ℝ u v) (hs2 : 1 - 2 * s ^ 2 = inner ℝ u v) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
        {p : ℝ × ℝ | 0 < p.1 * c + p.2 * s ∧ 0 < p.1 * c - p.2 * s} := by
  have hci : (2 * c)⁻¹ * (2 * c) = 1 := inv_mul_cancel₀ (by positivity)
  have hsi : (2 * s)⁻¹ * (2 * s) = 1 := inv_mul_cancel₀ (by positivity)
  have hf1 : inner ℝ (u + v) (u + v) = (2 * c) * (2 * c) := by
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm u v,
      hu, hv]
    linear_combination (-2 : ℝ) * hc2
  have hf2 : inner ℝ (u - v) (u - v) = (2 * s) * (2 * s) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u v,
      hu, hv]
    linear_combination (2 : ℝ) * hs2
  have hf12 : inner ℝ (u + v) (u - v) = 0 := by
    simp only [inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u v,
      hu, hv]
    ring
  obtain ⟨e1, he1⟩ : ∃ e : EuclideanSpace ℝ (Fin 4), e = (2 * c)⁻¹ • (u + v) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e : EuclideanSpace ℝ (Fin 4), e = (2 * s)⁻¹ • (u - v) := ⟨_, rfl⟩
  have h1 : ‖e1‖ = 1 := by
    have h : inner ℝ e1 e1 = 1 := by
      rw [he1, real_inner_smul_left, real_inner_smul_right, hf1]
      linear_combination ((2 * c)⁻¹ * (2 * c) + 1) * hci
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have h2 : ‖e2‖ = 1 := by
    have h : inner ℝ e2 e2 = 1 := by
      rw [he2, real_inner_smul_left, real_inner_smul_right, hf2]
      linear_combination ((2 * s)⁻¹ * (2 * s) + 1) * hsi
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have h12 : inner ℝ e1 e2 = 0 := by
    rw [he1, he2, real_inner_smul_left, real_inner_smul_right, hf12, mul_zero, mul_zero]
  have hk1 : ∀ x : EuclideanSpace ℝ (Fin 4),
      inner ℝ e1 x * c + inner ℝ e2 x * s = inner ℝ u x := by
    intro x
    rw [he1, he2, real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_sub_left]
    linear_combination (inner ℝ u x + inner ℝ v x) / 2 * hci +
      (inner ℝ u x - inner ℝ v x) / 2 * hsi
  have hk2 : ∀ x : EuclideanSpace ℝ (Fin 4),
      inner ℝ e1 x * c - inner ℝ e2 x * s = inner ℝ v x := by
    intro x
    rw [he1, he2, real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_sub_left]
    linear_combination (inner ℝ u x + inner ℝ v x) / 2 * hci -
      (inner ℝ u x - inner ℝ v x) / 2 * hsi
  have hWm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 * c + p.2 * s ∧ 0 < p.1 * c - p.2 * s} := by
    have m1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1 * c + p.2 * s} :=
      measurableSet_lt measurable_const (by fun_prop)
    have m2 : MeasurableSet {p : ℝ × ℝ | 0 < p.1 * c - p.2 * s} :=
      measurableSet_lt measurable_const (by fun_prop)
    exact m1.inter m2
  refine Eq.trans ?_ (hG e1 e2 h1 h2 h12 _ hWm)
  congr 1
  ext x
  show (0 < inner ℝ u x ∧ 0 < inner ℝ v x) ↔
    (0 < inner ℝ e1 x * c + inner ℝ e2 x * s ∧ 0 < inner ℝ e1 x * c - inner ℝ e2 x * s)
  rw [hk1 x, hk2 x]

theorem unit_case
    (hW : ∀ γ : ℝ, 0 < γ → γ < Real.pi →
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
          {p : ℝ × ℝ | 0 < p.1 * Real.cos (γ / 2) + p.2 * Real.sin (γ / 2) ∧
            0 < p.1 * Real.cos (γ / 2) - p.2 * Real.sin (γ / 2)} = (Real.pi - γ) / (2 * Real.pi))
    (hG : ∀ e1 e2 : EuclideanSpace ℝ (Fin 4), ‖e1‖ = 1 → ‖e2‖ = 1 → inner ℝ e1 e2 = 0 →
        ∀ S : Set (ℝ × ℝ), MeasurableSet S →
          (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | (inner ℝ e1 x, inner ℝ e2 x) ∈ S} =
            ((gaussianReal 0 1).prod (gaussianReal 0 1)) S)
    (u v : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hr1 : -1 < inner ℝ u v) (hr2 : inner ℝ u v < 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      1 / 4 + Real.arcsin (inner ℝ u v) / (2 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hg0 : 0 < Real.arccos (inner ℝ u v) := Real.arccos_pos.mpr hr2
  have hgpi : Real.arccos (inner ℝ u v) < Real.pi := Real.arccos_lt_pi.mpr hr1
  have hc : 0 < Real.cos (Real.arccos (inner ℝ u v) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin (Real.arccos (inner ℝ u v) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : Real.cos (Real.arccos (inner ℝ u v)) = inner ℝ u v :=
    Real.cos_arccos hr1.le hr2.le
  have h2g : 2 * (Real.arccos (inner ℝ u v) / 2) = Real.arccos (inner ℝ u v) := by ring
  have hc2 : 2 * Real.cos (Real.arccos (inner ℝ u v) / 2) ^ 2 - 1 = inner ℝ u v := by
    rw [← Real.cos_two_mul, h2g, hcos]
  have hs2 : 1 - 2 * Real.sin (Real.arccos (inner ℝ u v) / 2) ^ 2 = inner ℝ u v := by
    have h := Real.sin_sq_add_cos_sq (Real.arccos (inner ℝ u v) / 2)
    linarith
  have key := core hG u v hu hv _ _ hc hs hc2 hs2
  have hw := hW (Real.arccos (inner ℝ u v)) hg0 hgpi
  rw [measureReal_def] at hw ⊢
  rw [key, hw, Real.arccos_eq_pi_div_two_sub_arcsin]
  have h4 : Real.pi * (2 * Real.pi)⁻¹ = 1 / 2 := by
    rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hpi]
    norm_num
  linear_combination (1 / 2 : ℝ) * h4

theorem sheppard
    (hW : ∀ γ : ℝ, 0 < γ → γ < Real.pi →
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
          {p : ℝ × ℝ | 0 < p.1 * Real.cos (γ / 2) + p.2 * Real.sin (γ / 2) ∧
            0 < p.1 * Real.cos (γ / 2) - p.2 * Real.sin (γ / 2)} = (Real.pi - γ) / (2 * Real.pi))
    (hG : ∀ e1 e2 : EuclideanSpace ℝ (Fin 4), ‖e1‖ = 1 → ‖e2‖ = 1 → inner ℝ e1 e2 = 0 →
        ∀ S : Set (ℝ × ℝ), MeasurableSet S →
          (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | (inner ℝ e1 x, inner ℝ e2 x) ∈ S} =
            ((gaussianReal 0 1).prod (gaussianReal 0 1)) S) :
    ∀ u v : EuclideanSpace ℝ (Fin 4), u ≠ 0 → v ≠ 0 → |inner ℝ u v| < ‖u‖ * ‖v‖ →
      (stdGaussian (EuclideanSpace ℝ (Fin 4))).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
        1 / 4 + Real.arcsin (inner ℝ u v / (‖u‖ * ‖v‖)) / (2 * Real.pi) := by
  intro u v hu hv huv
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hb : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hab : 0 < ‖u‖ * ‖v‖ := mul_pos ha hb
  have hu1 : ‖(‖u‖⁻¹ • u : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
  have hv1 : ‖(‖v‖⁻¹ • v : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb.ne']
  have hin : inner ℝ (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) = inner ℝ u v / (‖u‖ * ‖v‖) := by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hlt := abs_lt.mp huv
  have hr1 : -1 < inner ℝ (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) := by
    rw [hin, lt_div_iff₀ hab]
    linarith [hlt.1]
  have hr2 : inner ℝ (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) < 1 := by
    rw [hin, div_lt_one hab]
    exact hlt.2
  have hmain := unit_case hW hG (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) hu1 hv1 hr1 hr2
  rw [hin] at hmain
  refine Eq.trans ?_ hmain
  congr 1
  ext x
  show (0 < inner ℝ u x ∧ 0 < inner ℝ v x) ↔
    (0 < inner ℝ (‖u‖⁻¹ • u) x ∧ 0 < inner ℝ (‖v‖⁻¹ • v) x)
  rw [real_inner_smul_left, real_inner_smul_left, mul_pos_iff_of_pos_left (inv_pos.mpr ha),
    mul_pos_iff_of_pos_left (inv_pos.mpr hb)]

end LabD

namespace LabE
open OMA.S_mo_97875 MeasureTheory ProbabilityTheory

/-- Inclusion-exclusion for three measurable sets under a finite measure. -/
theorem incl_excl {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {A B C : Set α} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    μ.real (A ∪ B ∪ C) = μ.real A + μ.real B + μ.real C - μ.real (A ∩ B) - μ.real (A ∩ C) -
      μ.real (B ∩ C) + μ.real (A ∩ B ∩ C) := by
  have h1 := measureReal_union_add_inter (μ := μ) (s := A ∪ B) (t := C) hC
  have h2 := measureReal_union_add_inter (μ := μ) (s := A) (t := B) hB
  have h3 := measureReal_union_add_inter (μ := μ) (s := A ∩ C) (t := B ∩ C) (hB.inter hC)
  have e1 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Set.union_inter_distrib_right A B C
  have e2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  rw [e1] at h1
  rw [e2] at h3
  linarith

/-- A function whose zero set is null and whose negative and positive parts have the same mass
is positive with probability one half. -/
theorem half {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (nf : μ {x | f x = 0} = 0)
    (sf : μ {x | f x < 0} = μ {x | 0 < f x}) :
    μ.real {x | 0 < f x} = 1 / 2 := by
  have mA : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf
  have aef : ∀ᵐ x ∂μ, f x ≠ 0 := measure_eq_zero_iff_ae_notMem.mp nf
  have h1 : μ.real {x | 0 < f x}ᶜ = μ.real {x | f x < 0} := by
    apply measureReal_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [aef] with x hx
    show ¬ (0 < f x) ↔ f x < 0
    exact ⟨fun hn => lt_of_le_of_ne (not_lt.mp hn) hx, fun hn => not_lt.mpr (le_of_lt hn)⟩
  have h2 : μ.real {x | 0 < f x}ᶜ = 1 - μ.real {x | 0 < f x} := probReal_compl_eq_one_sub mA
  have h3 : μ.real {x | f x < 0} = μ.real {x | 0 < f x} := by
    simp only [measureReal_def, sf]
  linarith

/-- The abstract form of Part T: three functions with null zero sets and central symmetry. -/
theorem core {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f g k : α → ℝ) (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (nf : μ {x | f x = 0} = 0) (ng : μ {x | g x = 0} = 0) (nk : μ {x | k x = 0} = 0)
    (sf : μ {x | f x < 0} = μ {x | 0 < f x}) (sg : μ {x | g x < 0} = μ {x | 0 < g x})
    (sk : μ {x | k x < 0} = μ {x | 0 < k x})
    (sfgk : μ {x | f x < 0 ∧ g x < 0 ∧ k x < 0} = μ {x | 0 < f x ∧ 0 < g x ∧ 0 < k x}) :
    μ.real {x | 0 < f x ∧ 0 < g x ∧ 0 < k x} =
      (μ.real {x | 0 < f x ∧ 0 < g x} + μ.real {x | 0 < f x ∧ 0 < k x} +
        μ.real {x | 0 < g x ∧ 0 < k x} - 1 / 2) / 2 := by
  have mA : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf
  have mB : MeasurableSet {x | 0 < g x} := measurableSet_lt measurable_const hg
  have mC : MeasurableSet {x | 0 < k x} := measurableSet_lt measurable_const hk
  have aef : ∀ᵐ x ∂μ, f x ≠ 0 := measure_eq_zero_iff_ae_notMem.mp nf
  have aeg : ∀ᵐ x ∂μ, g x ≠ 0 := measure_eq_zero_iff_ae_notMem.mp ng
  have aek : ∀ᵐ x ∂μ, k x ≠ 0 := measure_eq_zero_iff_ae_notMem.mp nk
  have hA := half μ f hf nf sf
  have hB := half μ g hg ng sg
  have hC := half μ k hk nk sk
  have ie := incl_excl μ (A := {x | 0 < f x}) mB mC
  have mU : MeasurableSet ({x | 0 < f x} ∪ {x | 0 < g x} ∪ {x | 0 < k x}) :=
    (mA.union mB).union mC
  have c1 : μ.real ({x | 0 < f x} ∪ {x | 0 < g x} ∪ {x | 0 < k x})ᶜ =
      1 - μ.real ({x | 0 < f x} ∪ {x | 0 < g x} ∪ {x | 0 < k x}) :=
    probReal_compl_eq_one_sub mU
  have c2 : μ.real ({x | 0 < f x} ∪ {x | 0 < g x} ∪ {x | 0 < k x})ᶜ =
      μ.real {x | f x < 0 ∧ g x < 0 ∧ k x < 0} := by
    apply measureReal_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [aef, aeg, aek] with x hx hy hz
    show ¬ ((0 < f x ∨ 0 < g x) ∨ 0 < k x) ↔ (f x < 0 ∧ g x < 0 ∧ k x < 0)
    constructor
    · intro hn
      have h1 : ¬ (0 < f x) := fun h => hn (Or.inl (Or.inl h))
      have h2 : ¬ (0 < g x) := fun h => hn (Or.inl (Or.inr h))
      have h3 : ¬ (0 < k x) := fun h => hn (Or.inr h)
      exact ⟨lt_of_le_of_ne (not_lt.mp h1) hx, lt_of_le_of_ne (not_lt.mp h2) hy,
        lt_of_le_of_ne (not_lt.mp h3) hz⟩
    · rintro ⟨h1, h2, h3⟩ hn
      rcases hn with (hn | hn) | hn
      · exact lt_asymm h1 hn
      · exact lt_asymm h2 hn
      · exact lt_asymm h3 hn
  have c3 : μ.real {x | f x < 0 ∧ g x < 0 ∧ k x < 0} =
      μ.real {x | 0 < f x ∧ 0 < g x ∧ 0 < k x} := by
    simp only [measureReal_def, sfgk]
  have eAB : ({x | 0 < f x} ∩ {x | 0 < g x} : Set α) = {x | 0 < f x ∧ 0 < g x} := rfl
  have eAC : ({x | 0 < f x} ∩ {x | 0 < k x} : Set α) = {x | 0 < f x ∧ 0 < k x} := rfl
  have eBC : ({x | 0 < g x} ∩ {x | 0 < k x} : Set α) = {x | 0 < g x ∧ 0 < k x} := rfl
  have eABC : ({x | 0 < f x} ∩ {x | 0 < g x} ∩ {x | 0 < k x} : Set α) =
      {x | 0 < f x ∧ 0 < g x ∧ 0 < k x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [eABC, eAB, eAC, eBC] at ie
  linarith

/-- Central symmetry transported to an open half space. -/
theorem neg_half
    (hNeg : ∀ S : Set (EuclideanSpace ℝ (Fin 4)),
        (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | -x ∈ S} = (stdGaussian (EuclideanSpace ℝ (Fin 4))) S)
    (u : EuclideanSpace ℝ (Fin 4)) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | inner ℝ u x < 0} =
      (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | 0 < inner ℝ u x} := by
  rw [← hNeg {x | 0 < inner ℝ u x}]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, inner_neg_right]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Central symmetry transported to an intersection of three open half spaces. -/
theorem neg_triple
    (hNeg : ∀ S : Set (EuclideanSpace ℝ (Fin 4)),
        (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | -x ∈ S} = (stdGaussian (EuclideanSpace ℝ (Fin 4))) S)
    (u v w : EuclideanSpace ℝ (Fin 4)) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4)))
        {x | inner ℝ u x < 0 ∧ inner ℝ v x < 0 ∧ inner ℝ w x < 0} =
      (stdGaussian (EuclideanSpace ℝ (Fin 4)))
        {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x ∧ 0 < inner ℝ w x} := by
  rw [← hNeg {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x ∧ 0 < inner ℝ w x}]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, inner_neg_right]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

theorem triple
    (hS : ∀ u v : EuclideanSpace ℝ (Fin 4), u ≠ 0 → v ≠ 0 → |inner ℝ u v| < ‖u‖ * ‖v‖ →
        (stdGaussian (EuclideanSpace ℝ (Fin 4))).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
          1 / 4 + Real.arcsin (inner ℝ u v / (‖u‖ * ‖v‖)) / (2 * Real.pi))
    (hN : ∀ u : EuclideanSpace ℝ (Fin 4), u ≠ 0 →
        (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | inner ℝ u x = 0} = 0)
    (hNeg : ∀ S : Set (EuclideanSpace ℝ (Fin 4)),
        (stdGaussian (EuclideanSpace ℝ (Fin 4))) {x | -x ∈ S} = (stdGaussian (EuclideanSpace ℝ (Fin 4))) S) :
    ∀ u v w : EuclideanSpace ℝ (Fin 4), u ≠ 0 → v ≠ 0 → w ≠ 0 →
      |inner ℝ u v| < ‖u‖ * ‖v‖ → |inner ℝ u w| < ‖u‖ * ‖w‖ → |inner ℝ v w| < ‖v‖ * ‖w‖ →
      (stdGaussian (EuclideanSpace ℝ (Fin 4))).real
        {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x ∧ 0 < inner ℝ w x} =
        1 / 8 + (Real.arcsin (inner ℝ u v / (‖u‖ * ‖v‖)) + Real.arcsin (inner ℝ u w / (‖u‖ * ‖w‖)) +
          Real.arcsin (inner ℝ v w / (‖v‖ * ‖w‖))) / (4 * Real.pi) := by
  intro u v w hu hv hw huv huw hvw
  have mu : Measurable (fun x : EuclideanSpace ℝ (Fin 4) => inner ℝ u x) :=
    (continuous_const.inner continuous_id).measurable
  have mv : Measurable (fun x : EuclideanSpace ℝ (Fin 4) => inner ℝ v x) :=
    (continuous_const.inner continuous_id).measurable
  have mw : Measurable (fun x : EuclideanSpace ℝ (Fin 4) => inner ℝ w x) :=
    (continuous_const.inner continuous_id).measurable
  have key := core (stdGaussian (EuclideanSpace ℝ (Fin 4)))
    (fun x => inner ℝ u x) (fun x => inner ℝ v x) (fun x => inner ℝ w x) mu mv mw
    (hN u hu) (hN v hv) (hN w hw) (neg_half hNeg u) (neg_half hNeg v) (neg_half hNeg w)
    (neg_triple hNeg u v w)
  rw [key, hS u v hu hv huv, hS u w hu hw huw, hS v w hv hw hvw]
  ring

end LabE

namespace LabA
open OMA.S_mo_97875 MeasureTheory ProbabilityTheory

/-- Four times the Gram matrix of the bridge vectors: `4 * (min j k - j * k / 4)`. -/
def G (j k : Fin 4) : ℤ :=
  4 * (if j ≤ k then ((j : ℕ) : ℤ) else ((k : ℕ) : ℤ)) - ((j : ℕ) : ℤ) * ((k : ℕ) : ℤ)

/-- Four times the inner product of `B b - B a` and `B d - B c`. -/
def g (a b c d : Fin 4) : ℤ := G b d - G b c - G a d + G a c

/-- The exact data of an ordering: four times the Gram matrix of the three difference vectors,
in the order `uu, vv, ww, uv, uw, vw`. -/
def data (σ : Equiv.Perm (Fin 4)) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (g (σ 0) (σ 1) (σ 0) (σ 1), g (σ 1) (σ 2) (σ 1) (σ 2), g (σ 2) (σ 3) (σ 2) (σ 3),
   g (σ 0) (σ 1) (σ 1) (σ 2), g (σ 0) (σ 1) (σ 2) (σ 3), g (σ 1) (σ 2) (σ 2) (σ 3))

/-- One or three cyclic ascents: all three correlations are `-1/3`. -/
theorem cl1 : ∀ σ : Equiv.Perm (Fin 4),
    ((Finset.univ.filter (fun i => asc σ i)).card = 1 ∨
      (Finset.univ.filter (fun i => asc σ i)).card = 3) → data σ = (3, 3, 3, -1, -1, -1) := by
  decide +kernel

/-- Two alternating cyclic ascents. -/
theorem cl2 : ∀ σ : Equiv.Perm (Fin 4),
    ¬ ((Finset.univ.filter (fun i => asc σ i)).card = 1 ∨
      (Finset.univ.filter (fun i => asc σ i)).card = 3) →
    (∀ i : Fin 4, asc σ i ↔ ¬ asc σ (i + 1)) → data σ = (4, 3, 4, -2, 0, -2) := by
  decide +kernel

/-- Two adjacent cyclic ascents. -/
theorem cl3 : ∀ σ : Equiv.Perm (Fin 4),
    ¬ ((Finset.univ.filter (fun i => asc σ i)).card = 1 ∨
      (Finset.univ.filter (fun i => asc σ i)).card = 3) →
    ¬ (∀ i : Fin 4, asc σ i ↔ ¬ asc σ (i + 1)) → data σ = (3, 4, 3, -2, 1, -2) := by
  decide +kernel

/-- The vector representing the bridge at time `k`: `bridge x k = ⟪B k, x⟫`. -/
noncomputable def B (k : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun i : Fin 4 => (if i < k then (1 : ℝ) else 0) - ((k : ℕ) : ℝ) / 4)

/-- The difference vector `B b - B a`. -/
noncomputable def D (a b : Fin 4) : EuclideanSpace ℝ (Fin 4) := B b - B a

theorem inner_eq (u v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [Real.inner_apply]

theorem bridge_eq (x : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) : bridge x k = inner ℝ (B k) x := by
  fin_cases k <;> simp [bridge, B, PiLp.inner_apply, Fin.sum_univ_four] <;> ring

theorem inner_B (j k : Fin 4) : inner ℝ (B j) (B k) = ((G j k : ℤ) : ℝ) / 4 := by
  rw [inner_eq]
  fin_cases j <;> fin_cases k <;> simp [B, G] <;> norm_num

theorem inner_D (a b c d : Fin 4) : inner ℝ (D a b) (D c d) = ((g a b c d : ℤ) : ℝ) / 4 := by
  simp only [D, g, inner_sub_left, inner_sub_right, inner_B]
  push_cast
  ring

theorem s_pos : (0 : ℝ) < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)

theorem s_sq : Real.sqrt (3 / 4) * Real.sqrt (3 / 4) = (3 / 4 : ℝ) :=
  Real.mul_self_sqrt (by norm_num)

theorem s_gt : (1 / 2 : ℝ) < Real.sqrt (3 / 4) :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

/-- `arcsin (1 / sqrt 3) = pi / 4 - arcsin (1 / 3) / 2`, with `1 / sqrt 3` written as
`(1 / 2) / sqrt (3 / 4)`. -/
theorem arcsin_half :
    Real.arcsin ((1 / 2) / Real.sqrt (3 / 4)) = Real.pi / 4 - Real.arcsin (1 / 3) / 2 := by
  have hc0 : (0 : ℝ) < (1 / 2) / Real.sqrt (3 / 4) := div_pos (by norm_num) s_pos
  have hc2 : ((1 / 2) / Real.sqrt (3 / 4)) ^ 2 = (1 / 3 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc1 : (1 / 2) / Real.sqrt (3 / 4) ≤ (1 : ℝ) := by nlinarith
  have hsin : Real.sin (Real.arcsin ((1 / 2) / Real.sqrt (3 / 4))) = (1 / 2) / Real.sqrt (3 / 4) :=
    Real.sin_arcsin (by linarith) hc1
  have h0 : 0 ≤ Real.arcsin ((1 / 2) / Real.sqrt (3 / 4)) := Real.arcsin_nonneg.mpr hc0.le
  have h1 : Real.arcsin ((1 / 2) / Real.sqrt (3 / 4)) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  have key : Real.arcsin (1 / 3) = Real.pi / 2 - 2 * Real.arcsin ((1 / 2) / Real.sqrt (3 / 4)) := by
    apply Real.arcsin_eq_of_sin_eq
    · rw [Real.sin_pi_div_two_sub, Real.cos_two_mul, Real.cos_sq', hsin, hc2]
      norm_num
    · constructor <;> linarith
  linarith

/-- The three-half-space formula with the norms and inner products named. -/
theorem orth
    (hT : ∀ u v w : EuclideanSpace ℝ (Fin 4), u ≠ 0 → v ≠ 0 → w ≠ 0 →
        |inner ℝ u v| < ‖u‖ * ‖v‖ → |inner ℝ u w| < ‖u‖ * ‖w‖ → |inner ℝ v w| < ‖v‖ * ‖w‖ →
        (stdGaussian (EuclideanSpace ℝ (Fin 4))).real
          {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x ∧ 0 < inner ℝ w x} =
          1 / 8 + (Real.arcsin (inner ℝ u v / (‖u‖ * ‖v‖)) + Real.arcsin (inner ℝ u w / (‖u‖ * ‖w‖)) +
            Real.arcsin (inner ℝ v w / (‖v‖ * ‖w‖))) / (4 * Real.pi))
    (u v w : EuclideanSpace ℝ (Fin 4)) (a b c p q r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : inner ℝ u u = a * a) (hv : inner ℝ v v = b * b) (hw : inner ℝ w w = c * c)
    (huv : inner ℝ u v = p) (huw : inner ℝ u w = q) (hvw : inner ℝ v w = r)
    (hp : |p| < a * b) (hq : |q| < a * c) (hr : |r| < b * c) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).real
        {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x ∧ 0 < inner ℝ w x} =
      1 / 8 + (Real.arcsin (p / (a * b)) + Real.arcsin (q / (a * c)) +
        Real.arcsin (r / (b * c))) / (4 * Real.pi) := by
  have hnu : ‖u‖ = a := by
    rw [norm_eq_sqrt_real_inner, hu, Real.sqrt_mul_self ha.le]
  have hnv : ‖v‖ = b := by
    rw [norm_eq_sqrt_real_inner, hv, Real.sqrt_mul_self hb.le]
  have hnw : ‖w‖ = c := by
    rw [norm_eq_sqrt_real_inner, hw, Real.sqrt_mul_self hc.le]
  subst hnu hnv hnw huv huw hvw
  exact hT u v w (norm_pos_iff.mp ha) (norm_pos_iff.mp hb) (norm_pos_iff.mp hc) hp hq hr

theorem final
    (hT : ∀ u v w : EuclideanSpace ℝ (Fin 4), u ≠ 0 → v ≠ 0 → w ≠ 0 →
        |inner ℝ u v| < ‖u‖ * ‖v‖ → |inner ℝ u w| < ‖u‖ * ‖w‖ → |inner ℝ v w| < ‖v‖ * ‖w‖ →
        (stdGaussian (EuclideanSpace ℝ (Fin 4))).real
          {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x ∧ 0 < inner ℝ w x} =
          1 / 8 + (Real.arcsin (inner ℝ u v / (‖u‖ * ‖v‖)) + Real.arcsin (inner ℝ u w / (‖u‖ * ‖w‖)) +
            Real.arcsin (inner ℝ v w / (‖v‖ * ‖w‖))) / (4 * Real.pi)) :
    type_of% @OMA.S_mo_97875.main := by
  intro σ
  have hset : {x : EuclideanSpace ℝ (Fin 4) | bridge x (σ 0) < bridge x (σ 1) ∧
      bridge x (σ 1) < bridge x (σ 2) ∧ bridge x (σ 2) < bridge x (σ 3)} =
      {x | 0 < inner ℝ (D (σ 0) (σ 1)) x ∧ 0 < inner ℝ (D (σ 1) (σ 2)) x ∧
        0 < inner ℝ (D (σ 2) (σ 3)) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, D, inner_sub_left, bridge_eq, sub_pos]
  rw [hset]
  have huu := inner_D (σ 0) (σ 1) (σ 0) (σ 1)
  have hvv := inner_D (σ 1) (σ 2) (σ 1) (σ 2)
  have hww := inner_D (σ 2) (σ 3) (σ 2) (σ 3)
  have huv := inner_D (σ 0) (σ 1) (σ 1) (σ 2)
  have huw := inner_D (σ 0) (σ 1) (σ 2) (σ 3)
  have hvw := inner_D (σ 1) (σ 2) (σ 2) (σ 3)
  have hs := s_pos
  have hss := s_sq
  have hsg := s_gt
  have hA := arcsin_half
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : (-1 / 2 : ℝ) / (1 * Real.sqrt (3 / 4)) = -((1 / 2) / Real.sqrt (3 / 4)) := by
    rw [one_mul]; ring
  have e' : (-1 / 2 : ℝ) / (Real.sqrt (3 / 4) * 1) = -((1 / 2) / Real.sqrt (3 / 4)) := by
    rw [mul_one]; ring
  by_cases h1 : ((Finset.univ.filter (fun i => asc σ i)).card = 1 ∨
      (Finset.univ.filter (fun i => asc σ i)).card = 3)
  · have hd := cl1 σ h1
    simp only [data, Prod.mk.injEq] at hd
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hd
    rw [e1] at huu
    rw [e2] at hvv
    rw [e3] at hww
    rw [e4] at huv
    rw [e5] at huw
    rw [e6] at hvw
    rw [prob, if_pos h1]
    rw [orth hT _ _ _ (Real.sqrt (3 / 4)) (Real.sqrt (3 / 4)) (Real.sqrt (3 / 4))
      (-1 / 4) (-1 / 4) (-1 / 4) hs hs hs
      (by rw [huu, hss]; norm_num) (by rw [hvv, hss]; norm_num) (by rw [hww, hss]; norm_num)
      (by rw [huv]; norm_num) (by rw [huw]; norm_num) (by rw [hvw]; norm_num)
      (by rw [hss, abs_lt]; constructor <;> norm_num)
      (by rw [hss, abs_lt]; constructor <;> norm_num)
      (by rw [hss, abs_lt]; constructor <;> norm_num)]
    rw [hss]
    have e3 : (-1 / 4 : ℝ) / (3 / 4) = -(1 / 3) := by norm_num
    rw [e3, Real.arcsin_neg]
    ring
  · by_cases h2 : (∀ i : Fin 4, asc σ i ↔ ¬ asc σ (i + 1))
    · have hd := cl2 σ h1 h2
      simp only [data, Prod.mk.injEq] at hd
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hd
      rw [e1] at huu
      rw [e2] at hvv
      rw [e3] at hww
      rw [e4] at huv
      rw [e5] at huw
      rw [e6] at hvw
      rw [prob, if_neg h1, if_pos h2]
      rw [orth hT _ _ _ (1) (Real.sqrt (3 / 4)) (1)
        (-1 / 2) (0) (-1 / 2) one_pos hs one_pos
        (by rw [huu]; norm_num) (by rw [hvv, hss]; norm_num) (by rw [hww]; norm_num)
        (by rw [huv]; norm_num) (by rw [huw]; norm_num) (by rw [hvw]; norm_num)
        (by rw [abs_lt]; constructor <;> linarith)
        (by norm_num)
        (by rw [abs_lt]; constructor <;> linarith)]
      rw [e, e', zero_div, Real.arcsin_zero, Real.arcsin_neg, hA]
      field_simp
      ring
    · have hd := cl3 σ h1 h2
      simp only [data, Prod.mk.injEq] at hd
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hd
      rw [e1] at huu
      rw [e2] at hvv
      rw [e3] at hww
      rw [e4] at huv
      rw [e5] at huw
      rw [e6] at hvw
      rw [prob, if_neg h1, if_neg h2]
      rw [orth hT _ _ _ (Real.sqrt (3 / 4)) (1) (Real.sqrt (3 / 4))
        (-1 / 2) (1 / 4) (-1 / 2) hs one_pos hs
        (by rw [huu, hss]; norm_num) (by rw [hvv]; norm_num) (by rw [hww, hss]; norm_num)
        (by rw [huv]; norm_num) (by rw [huw]; norm_num) (by rw [hvw]; norm_num)
        (by rw [abs_lt]; constructor <;> linarith)
        (by rw [hss, abs_lt]; constructor <;> norm_num)
        (by rw [abs_lt]; constructor <;> linarith)]
      have e4 : (1 / 4 : ℝ) / (3 / 4) = 1 / 3 := by norm_num
      rw [hss, e, e', e4, Real.arcsin_neg, hA]
      field_simp
      ring

end LabA

namespace LabA

/-- The statement: the planar wedge, the Gaussian plumbing, two and three half spaces, and the
classification of the 24 orderings put together. -/
theorem result : type_of% @OMA.S_mo_97875.main :=
  LabA.final (LabE.triple (LabD.sheppard LabC.wedge LabB.plane) LabB.null LabB.neg)

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_97875.main := LabA.result
