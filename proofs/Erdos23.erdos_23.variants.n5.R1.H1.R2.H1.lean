import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2

-- Step Erdos23.erdos_23.variants.n5.R1.H1.R2.H1: hypothesis H1 of reduction Erdos23.erdos_23.variants.n5.R1.H1.R2
-- Credit: @lastguru-net

/-
Assign each vertex a vector with coordinate 10 at the vertex itself,
−5 on its neighbors and 1 elsewhere. For adjacent vertices, the angle
between their vectors is at least 2π/3. Gaussian hyperplane rounding
therefore cuts each edge with probability at least 2/3. The expected
number of uncut edges is at most 77/3, which gives a cut losing at most
25 edges by integrality. Only triangle-freeness and the edge bound enter.
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Source: https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Optimization/Conic/HyperplaneRounding.lean
-- Adapted for Lean 4.33.1. Using the Gaussian sign identity and its prerequisites.
namespace Optimization
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Real RealInnerProductSpace Topology

/- Gaussian signs and random hyperplanes. -/

/-- Binary sign threshold mapping $[0, \infty)$ to $1$ and $(-\infty, 0)$ to $-1$. -/
noncomputable def hyperplaneSign (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- Definitional unfolding of `Optimization.hyperplaneSign`. -/
lemma hyperplaneSign_def (t : ℝ) : hyperplaneSign t = if 0 ≤ t then 1 else -1 := by rfl

/-- `Optimization.hyperplaneSign` evaluates to `1` on $[0, \infty)$. -/
@[simp] lemma hyperplaneSign_of_nonneg {t : ℝ} (ht : 0 ≤ t) : hyperplaneSign t = 1 := by
  simp [hyperplaneSign, ht]

/-- `Optimization.hyperplaneSign` evaluates to `-1` on $(-\infty, 0)$. -/
@[simp] lemma hyperplaneSign_of_neg {t : ℝ} (ht : t < 0) : hyperplaneSign t = -1 := by
  simp [hyperplaneSign, not_le.mpr ht]

/-- Every value of `Optimization.hyperplaneSign` equals `1` or `-1`. -/
lemma hyperplaneSign_mem_pair (t : ℝ) : hyperplaneSign t = 1 ∨ hyperplaneSign t = -1 :=
  if ht : 0 ≤ t then Or.inl (hyperplaneSign_of_nonneg ht)
  else Or.inr (hyperplaneSign_of_neg (lt_of_not_ge ht))

/-- The square of `Optimization.hyperplaneSign` is identically `1`. -/
@[simp] lemma hyperplaneSign_sq (t : ℝ) : hyperplaneSign t ^ 2 = 1 := by
  rcases hyperplaneSign_mem_pair t with h | h <;> simp [h]

/-- Self-product identity for `Optimization.hyperplaneSign`. -/
@[simp] lemma hyperplaneSign_mul_self (t : ℝ) :
    hyperplaneSign t * hyperplaneSign t = 1 := by rw [← sq, hyperplaneSign_sq]

/-- Unit absolute value of `Optimization.hyperplaneSign`. -/
@[simp] lemma abs_hyperplaneSign (t : ℝ) : |hyperplaneSign t| = 1 := by
  rcases hyperplaneSign_mem_pair t with h | h <;> simp [h]

/-- Polar decomposition `|t| * hyperplaneSign t = t` on `ℝ`. -/
@[simp] lemma abs_mul_hyperplaneSign (t : ℝ) : |t| * hyperplaneSign t = t := by
  by_cases ht : 0 ≤ t
  · simp [abs_of_nonneg ht, hyperplaneSign_of_nonneg ht]
  · simp [abs_of_neg (lt_of_not_ge ht), hyperplaneSign_of_neg (lt_of_not_ge ht)]

/-- Away from `0`, `Optimization.hyperplaneSign` is odd. -/
lemma hyperplaneSign_neg_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    hyperplaneSign (-t) = -hyperplaneSign t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · simp [hyperplaneSign_of_neg hlt, hyperplaneSign_of_nonneg (show 0 ≤ -t by linarith)]
  · simp [hyperplaneSign_of_nonneg hgt.le, hyperplaneSign_of_neg (show -t < 0 by linarith)]

/-- Positive scalar invariance of `Optimization.hyperplaneSign`. -/
lemma hyperplaneSign_mul_pos {c : ℝ} (hc : 0 < c) (t : ℝ) :
    hyperplaneSign (c * t) = hyperplaneSign t := by
  simp only [hyperplaneSign, mul_nonneg_iff_of_pos_left hc]

lemma measurable_hyperplaneSign : Measurable hyperplaneSign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Standard isotropic Gaussian measure $\mathcal{N}(0, I_\iota)$ on $\iota \to \mathbb{R}$. -/
noncomputable def stdGaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1

/-- Definitional unfolding of `Optimization.stdGaussianPi`. -/
lemma stdGaussianPi_def (ι : Type*) [Fintype ι] :
    stdGaussianPi ι = Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by rfl

/-- `Optimization.stdGaussianPi` is a probability measure for every finite index type `ι`. -/
instance instIsProbabilityMeasureStdGaussianPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGaussianPi ι) := by rw [stdGaussianPi_def]; infer_instance

/-- Random hyperplane rounding of the columns of $V \in \mathbb{R}^{\kappa \times \iota}$. -/
noncomputable def hyperplaneRound {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (r : κ → ℝ) : ι → ℝ :=
  fun i ↦ hyperplaneSign (dotProduct (fun k ↦ V k i) r)

/-- Definitional unfolding of `Optimization.hyperplaneRound`. -/
lemma hyperplaneRound_def {ι κ : Type*} [Fintype κ] (V : Matrix κ ι ℝ) (r : κ → ℝ) :
    hyperplaneRound V r = fun i ↦ hyperplaneSign (dotProduct (fun k ↦ V k i) r) := by rfl

/-- Coordinate evaluation of `Optimization.hyperplaneRound`. -/
@[simp] lemma hyperplaneRound_apply {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (r : κ → ℝ) (i : ι) :
    hyperplaneRound V r i = hyperplaneSign (dotProduct (fun k ↦ V k i) r) := by rfl

lemma measurable_hyperplaneRound_coord {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (i : ι) : Measurable (fun r : κ → ℝ ↦ hyperplaneRound V r i) :=
  measurable_hyperplaneSign.comp (show Continuous fun r : κ → ℝ ↦ dotProduct (fun k ↦ V k i) r by
    simp only [dotProduct]; fun_prop).measurable

/- Sheppard’s Gaussian angle identity. -/

lemma integral_radial_gaussian : ∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2 / 2) = 1 := by
  let g : ℝ → ℝ := fun r ↦ -Real.exp (-r ^ 2 / 2)
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (r * Real.exp (-r ^ 2 / 2)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-r) r :=
      ((hasDerivAt_pow 2 r).neg.div_const 2).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp r h1).neg).congr_deriv (by ring)
  have hsq : Tendsto (fun r : ℝ ↦ -r ^ 2 / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const (by positivity)
  have hlim : Tendsto g atTop (𝓝 0) := by simpa [g] using (Real.tendsto_exp_atBot.comp hsq).neg
  simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun r hr ↦ mul_nonneg hr.le (Real.exp_nonneg _)) hlim

lemma angular_sign_prod_integrableOn (θ a b : ℝ) :
    IntervalIntegrable (fun φ ↦ hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)))
      volume a b :=
  intervalIntegrable_iff.mpr <|
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      ((measurable_hyperplaneSign.comp Real.continuous_cos.measurable).mul
        (measurable_hyperplaneSign.comp (Real.continuous_cos.comp
          (continuous_id.sub continuous_const)).measurable)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by simp)

lemma intervalIntegral_eq_const_of_eqOn_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : EqOn f (fun _ ↦ c) (Ioo a b)) : ∫ x in a..b, f x = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h, setIntegral_const,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]

lemma intervalIntegral_angular_half (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
    ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
      hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) = Real.pi - 2 * θ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (angular_sign_prod_integrableOn θ (-Real.pi / 2) (θ - Real.pi / 2))
    (angular_sign_prod_integrableOn θ (θ - Real.pi / 2) (Real.pi / 2))]
  have hleft : ∫ φ in (-Real.pi / 2)..(θ - Real.pi / 2),
      hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) =
      ((θ - Real.pi / 2) - (-Real.pi / 2)) * (-1) :=
    intervalIntegral_eq_const_of_eqOn_Ioo (by linarith [hθ.1]) fun φ hφ ↦ by
      have hc1 : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2, hθ.2]⟩
      have hc2 : 0 < Real.cos (φ - θ + Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hθ.2], by linarith [hφ.2]⟩
      simp [hyperplaneSign_of_nonneg hc1.le, hyperplaneSign_of_neg
        (show Real.cos (φ - θ) < 0 by linarith [Real.cos_add_pi (φ - θ), hc2])]
  have hright : ∫ φ in (θ - Real.pi / 2)..(Real.pi / 2),
      hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) =
      (Real.pi / 2 - (θ - Real.pi / 2)) * 1 :=
    intervalIntegral_eq_const_of_eqOn_Ioo (by linarith [hθ.2]) fun φ hφ ↦ by
      have hc1 : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hθ.1], hφ.2⟩
      have hc2 : 0 < Real.cos (φ - θ) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2, hθ.1]⟩
      simp [hyperplaneSign_of_nonneg hc1.le, hyperplaneSign_of_nonneg hc2.le]
  rw [hleft, hright]; ring

lemma ae_angular_shift_pi (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
    ∀ᵐ u ∂volume, u ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      (hyperplaneSign (Real.cos (u - Real.pi)) * hyperplaneSign (Real.cos (u - Real.pi - θ)) =
        hyperplaneSign (Real.cos u) * hyperplaneSign (Real.cos (u - θ))) ∧
      (hyperplaneSign (Real.cos (u + Real.pi)) * hyperplaneSign (Real.cos (u + Real.pi - θ)) =
        hyperplaneSign (Real.cos u) * hyperplaneSign (Real.cos (u - θ))) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (θ - Real.pi / 2))] with u hne hu
  have hc1 : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩
  have hc2 : Real.cos (u - θ) ≠ 0 := by
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with hlt | hgt
    · have hp : 0 < Real.cos (u - θ + Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, hθ.2], by linarith [hlt]⟩
      linarith [Real.cos_add_pi (u - θ)]
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hgt], by linarith [hu.2, hθ.1]⟩).ne'
  simp [Real.cos_sub_pi, Real.cos_add_pi, show u - Real.pi - θ = (u - θ) - Real.pi by ring,
    show u + Real.pi - θ = (u - θ) + Real.pi by ring,
    hyperplaneSign_neg_of_ne_zero hc1.ne', hyperplaneSign_neg_of_ne_zero hc2]

lemma setIntegral_angular_full (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
    ∫ φ in Ioo (-Real.pi) Real.pi,
      hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) = 2 * Real.pi - 4 * θ := by
  let f : ℝ → ℝ := fun φ ↦ hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ))
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← intervalIntegral.integral_add_adjacent_intervals
      (angular_sign_prod_integrableOn θ (-Real.pi) (-Real.pi / 2))
      (angular_sign_prod_integrableOn θ (-Real.pi / 2) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
      (angular_sign_prod_integrableOn θ (-Real.pi / 2) (Real.pi / 2))
      (angular_sign_prod_integrableOn θ (Real.pi / 2) Real.pi)]
  have h1 : ∫ φ in (-Real.pi)..(-Real.pi / 2), f φ = ∫ u in (0 : ℝ)..(Real.pi / 2), f u := by
    have hs := intervalIntegral.integral_comp_sub_right f Real.pi (a := 0) (b := Real.pi / 2)
    rw [show (0 : ℝ) - Real.pi = -Real.pi by ring,
      show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring] at hs; rw [← hs]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_angular_shift_pi θ hθ,
      compl_mem_ae_iff.mpr (measure_singleton (Real.pi / 2))] with u hsh hne hm
    rw [uIoc_of_le (by positivity)] at hm
    exact (hsh ⟨by linarith [hm.1, Real.pi_pos], lt_of_le_of_ne hm.2 hne⟩).1
  have h2 : ∫ φ in (Real.pi / 2)..Real.pi, f φ = ∫ u in (-Real.pi / 2)..(0 : ℝ), f u := by
    have ha := intervalIntegral.integral_comp_add_right f Real.pi (a := -Real.pi / 2) (b := 0)
    rw [show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring,
      show (0 : ℝ) + Real.pi = Real.pi by ring] at ha; rw [← ha]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_angular_shift_pi θ hθ,
      compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hsh hne hm
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hm
    exact (hsh ⟨hm.1, by linarith [lt_of_le_of_ne hm.2 hne, Real.pi_pos]⟩).2
  have hcomb := intervalIntegral.integral_add_adjacent_intervals
    (angular_sign_prod_integrableOn θ (-Real.pi / 2) 0)
    (angular_sign_prod_integrableOn θ 0 (Real.pi / 2))
  linarith [intervalIntegral_angular_half θ hθ]

/-- **Planar Sheppard's Gaussian angle formula**: for $\theta \in [0, \pi]$ and independent
$(X, Y) \sim \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$,
$\mathbb{E}[\mathrm{hyperplaneSign}(X)\,\mathrm{hyperplaneSign}(\cos\theta\,X + \sin\theta\,Y)]
= 1 - \frac{2}{\pi}\theta$. -/
theorem integral_hyperplaneSign_mul_prod_gaussianReal {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    ∫ p : ℝ × ℝ, hyperplaneSign p.1 * hyperplaneSign (Real.cos θ * p.1 + Real.sin θ * p.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 1 - (2 / Real.pi) * θ := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    hyperplaneSign p.1 * hyperplaneSign (Real.cos θ * p.1 + Real.sin θ * p.2)
  have hg_meas : Measurable g := (measurable_hyperplaneSign.comp measurable_fst).mul
    (measurable_hyperplaneSign.comp
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
  have hg_int : Integrable g ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by simp [g])
  have hp_pdf := (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
  have hpdf_int : Integrable (fun p : ℝ × ℝ ↦
      gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 * g p) (volume.prod volume) :=
    hp_pdf.mono' (hp_pdf.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by simp [g, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)])
  have hdens : ∫ p, g p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * g p := by
    rw [MeasureTheory.integral_prod g hg_int]
    simp_rw [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul,
      ← MeasureTheory.integral_const_mul]
    have hvol := (MeasureTheory.integral_prod
      (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 * g p) hpdf_int).symm
    change _ = ∫ p : ℝ × ℝ,
      (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * g p ∂(volume.prod volume)
    refine (Eq.trans (by congr 1 with x; congr 1 with y; ring) hvol).trans
      (integral_congr_ae (ae_of_all _ fun p ↦ ?_))
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [show (√(2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2 / 2)) * g p =
        ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
        (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) * g p by ring,
      ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add,
      show -p.1 ^ 2 / 2 + -p.2 ^ 2 / 2 = -(p.1 ^ 2 + p.2 ^ 2) / 2 by ring]
  rw [hdens, ← integral_comp_polarCoord_symm, polarCoord_target]
  have hpolar : EqOn
      (fun q : ℝ × ℝ ↦ q.1 • ((2 * Real.pi)⁻¹ *
        Real.exp (-((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2) / 2) *
          g (polarCoord.symm q)))
      (fun q : ℝ × ℝ ↦ (q.1 * Real.exp (-q.1 ^ 2 / 2)) * ((2 * Real.pi)⁻¹ *
        (hyperplaneSign (Real.cos q.2) * hyperplaneSign (Real.cos (q.2 - θ)))))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, φ⟩ ⟨hr, _⟩; simp only [polarCoord_symm_apply, smul_eq_mul, g]
    have hrad : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
    rw [hrad, show Real.cos θ * (r * Real.cos φ) + Real.sin θ * (r * Real.sin φ) =
      r * Real.cos (φ - θ) by rw [Real.cos_sub]; ring,
      hyperplaneSign_mul_pos hr, hyperplaneSign_mul_pos hr]; ring
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpolar]
  have hprod_eq := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2))
    (fun φ : ℝ ↦ (2 * Real.pi)⁻¹ *
      (hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ))))
    (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  change ∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (z.1 * Real.exp (-z.1 ^ 2 / 2)) *
    ((2 * Real.pi)⁻¹ * (hyperplaneSign (Real.cos z.2) * hyperplaneSign (Real.cos (z.2 - θ))))
    ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = _
  rw [hprod_eq, integral_radial_gaussian, one_mul, MeasureTheory.integral_const_mul,
    setIntegral_angular_full θ hθ]
  field_simp [Real.pi_ne_zero]; ring

lemma map_eval_stdGaussianPi (κ : Type*) [Fintype κ] (k : κ) :
    (stdGaussianPi κ).map (Function.eval k) = gaussianReal 0 1 := by
  classical
  rw [stdGaussianPi_def, Measure.pi_map_eval]; simp

lemma iIndepFun_coord_stdGaussianPi (κ : Type*) [Fintype κ] :
    iIndepFun (fun (k : κ) (r : κ → ℝ) ↦ r k) (stdGaussianPi κ) := by
  rw [stdGaussianPi_def]
  simpa using ProbabilityTheory.iIndepFun_pi (μ := fun _ : κ ↦ gaussianReal 0 1)
    (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)

lemma hasGaussianLaw_id_stdGaussianPi (κ : Type*) [Fintype κ] :
    HasGaussianLaw (fun r : κ → ℝ ↦ r) (stdGaussianPi κ) :=
  (iIndepFun_coord_stdGaussianPi κ).hasGaussianLaw fun k ↦
    HasLaw.hasGaussianLaw ⟨(measurable_pi_apply k).aemeasurable, map_eval_stdGaussianPi κ k⟩

lemma memLp_two_coord_stdGaussianPi (κ : Type*) [Fintype κ] (k : κ) :
    MemLp (fun r : κ → ℝ ↦ r k) 2 (stdGaussianPi κ) :=
  ((hasGaussianLaw_id_stdGaussianPi κ).map_fun (ContinuousLinearMap.proj k)).memLp_two

lemma integral_coord_stdGaussianPi (κ : Type*) [Fintype κ] (k : κ) :
    ∫ r, r k ∂(stdGaussianPi κ) = 0 := by
  have hid := integral_map (φ := Function.eval k) (f := fun y : ℝ ↦ y)
    (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id (μ := stdGaussianPi κ)
  rw [map_eval_stdGaussianPi κ k, ProbabilityTheory.integral_id_gaussianReal] at hid; exact hid.symm

lemma covariance_coord_stdGaussianPi (κ : Type*) [Fintype κ] [DecidableEq κ] (j k : κ) :
    cov[fun r : κ → ℝ ↦ r j, fun r : κ → ℝ ↦ r k; stdGaussianPi κ] =
      if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have hc := covariance_self (μ := stdGaussianPi κ) (measurable_pi_apply j).aemeasurable
    have hv := variance_id_map (μ := stdGaussianPi κ) (measurable_pi_apply j).aemeasurable
    rw [map_eval_stdGaussianPi κ j, ProbabilityTheory.variance_id_gaussianReal,
      NNReal.coe_one] at hv
    exact hc.trans hv.symm
  · simp only [hjk, ↓reduceIte]
    exact ((iIndepFun_coord_stdGaussianPi κ).indepFun hjk).covariance_eq_zero
      (memLp_two_coord_stdGaussianPi κ j) (memLp_two_coord_stdGaussianPi κ k)

lemma covariance_dotProduct_stdGaussianPi {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    cov[fun r : κ → ℝ ↦ dotProduct u r, fun r : κ → ℝ ↦ dotProduct v r; stdGaussianPi κ] =
      dotProduct u v := by
  classical
  simp only [dotProduct]
  rw [covariance_fun_sum_fun_sum (fun i ↦ (memLp_two_coord_stdGaussianPi κ i).const_mul (u i))
    (fun j ↦ (memLp_two_coord_stdGaussianPi κ j).const_mul (v j))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, covariance_coord_stdGaussianPi]
  simp [mul_ite, mul_zero, Finset.sum_ite_eq]

noncomputable def dotProductCLM {κ : Type*} [Fintype κ] (u : κ → ℝ) : (κ → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r ↦ dotProduct u r
      map_add' := dotProduct_add u
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }

lemma aemeasurable_dotProduct {κ : Type*} [Fintype κ] (u : κ → ℝ)
    (μ : Measure (κ → ℝ)) : AEMeasurable (fun r : κ → ℝ ↦ dotProduct u r) μ :=
  (dotProductCLM u).continuous.measurable.aemeasurable

/-- Pushing `Optimization.stdGaussianPi κ` forward along `r ↦ dotProduct u r` for unit `u` yields
`gaussianReal 0 1`. -/
theorem stdGaussianPi_map_dotProduct {κ : Type*} [Fintype κ] {u : κ → ℝ} (hu : dotProduct u u = 1) :
    (stdGaussianPi κ).map (fun r ↦ dotProduct u r) = gaussianReal 0 1 := by
  change (stdGaussianPi κ).map (fun r ↦ dotProductCLM u r) = gaussianReal 0 1
  rw [((hasGaussianLaw_id_stdGaussianPi κ).map_fun (dotProductCLM u)).map_eq_gaussianReal]
  change gaussianReal (∫ r, dotProduct u r ∂(stdGaussianPi κ))
      (Var[fun r : κ → ℝ ↦ dotProduct u r; stdGaussianPi κ]).toNNReal = gaussianReal 0 1
  have hmean : ∫ r, dotProduct u r ∂(stdGaussianPi κ) = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun k _ ↦
      ((memLp_two_coord_stdGaussianPi κ k).integrable one_le_two).const_mul (u k)]
    simp [integral_const_mul, integral_coord_stdGaussianPi]
  have hvar : Var[fun r : κ → ℝ ↦ dotProduct u r; stdGaussianPi κ] = 1 := by
    rw [← covariance_self (aemeasurable_dotProduct u _), covariance_dotProduct_stdGaussianPi, hu]
  simp [hmean, hvar]

/-- Pushing `Optimization.stdGaussianPi κ` forward along an orthonormal pair of linear functionals
yields `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem stdGaussianPi_map_dotProduct_pair {κ : Type*} [Fintype κ] {e₁ e₂ : κ → ℝ}
    (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1) (horth : dotProduct e₁ e₂ = 0) :
    (stdGaussianPi κ).map (fun r ↦ (dotProduct e₁ r, dotProduct e₂ r)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hgauss : HasGaussianLaw (fun r : κ → ℝ ↦ (dotProduct e₁ r, dotProduct e₂ r))
      (stdGaussianPi κ) :=
    (hasGaussianLaw_id_stdGaussianPi κ).map_fun ((dotProductCLM e₁).prod (dotProductCLM e₂))
  have hcov : cov[fun r : κ → ℝ ↦ dotProduct e₁ r,
      fun r : κ → ℝ ↦ dotProduct e₂ r; stdGaussianPi κ] = 0 := by
    rw [covariance_dotProduct_stdGaussianPi, horth]
  rw [(indepFun_iff_map_prod_eq_prod_map_map (aemeasurable_dotProduct e₁ _)
    (aemeasurable_dotProduct e₂ _)).mp (hgauss.indepFun_of_covariance_eq_zero hcov),
    stdGaussianPi_map_dotProduct he₁, stdGaussianPi_map_dotProduct he₂]

lemma inner_toLp_two {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = dotProduct u v := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma norm_toLp_two_sq {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = dotProduct u u := by rw [← real_inner_self_eq_norm_sq, inner_toLp_two]

lemma dotProduct_mem_Icc_of_unit {κ : Type*} [Fintype κ] {u v : κ → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1) :
    dotProduct u v ∈ Icc (-1 : ℝ) 1 := abs_le.mp <| by
  rw [← inner_toLp_two]; exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hu, hv, mul_one])

/-- **Sheppard's Gaussian angle identity (1899)**: for unit Euclidean vectors `u, v : κ → ℝ`,
$\mathbb{E}_{r \sim \mathcal{N}(0, I_\kappa)}[\mathrm{hyperplaneSign}(\langle u, r \rangle)\,
\mathrm{hyperplaneSign}(\langle v, r \rangle)] = 1 - \frac{2}{\pi}\arccos(\langle u, v \rangle)$. -/
theorem integral_hyperplaneSign_mul_gaussian {κ : Type*} [Fintype κ] {u v : κ → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1) :
    ∫ r, hyperplaneSign (dotProduct u r) * hyperplaneSign (dotProduct v r) ∂(stdGaussianPi κ) =
      1 - (2 / Real.pi) * Real.arccos (dotProduct u v) := by
  have hu_dot : dotProduct u u = 1 := by rw [← norm_toLp_two_sq, hu, one_pow]
  have hmem : dotProduct u v ∈ Icc (-1 : ℝ) 1 := dotProduct_mem_Icc_of_unit hu hv
  rcases eq_or_lt_of_le hmem.2 with h1 | hlt1
  · have hdiff : ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, inner_toLp_two, hu, hv, h1]; ring
    have huv : u = v :=
      congr_arg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)))
    subst huv
    simp [hu_dot, Real.arccos_one]
  · rcases eq_or_lt_of_le hmem.1 with hm1 | hgt_m1
    · have hsum : ‖WithLp.toLp 2 u + WithLp.toLp 2 v‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, inner_toLp_two, hu, hv, ← hm1]; ring
      have hv_eq : v = -u := congr_arg WithLp.ofLp <| eq_neg_iff_add_eq_zero.mpr <| by
        rw [add_comm]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsum)
      rw [← hm1, hv_eq, Real.arccos_neg_one]; simp only [neg_dotProduct]
      have hf_meas : Measurable (fun x : ℝ ↦ hyperplaneSign x * hyperplaneSign (-x)) :=
        measurable_hyperplaneSign.mul (measurable_hyperplaneSign.comp measurable_neg)
      have hint := integral_map (aemeasurable_dotProduct u _)
        hf_meas.aestronglyMeasurable (μ := stdGaussianPi κ)
      rw [stdGaussianPi_map_dotProduct hu_dot] at hint; rw [← hint]
      have hpi := integral_hyperplaneSign_mul_prod_gaussianReal
        (θ := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
      simp only [Real.cos_pi, Real.sin_pi, zero_mul, add_zero, neg_one_mul] at hpi
      have hprod := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun x : ℝ ↦ hyperplaneSign x * hyperplaneSign (-x)) (fun _ : ℝ ↦ (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, one_smul] at hprod
      exact hprod.symm.trans hpi
    · set c := dotProduct u v; set θ := Real.arccos c
      have hθ : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
      have hcos : Real.cos θ = c := Real.cos_arccos hmem.1 hmem.2
      have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
      have hsin_pos : 0 < Real.sin θ := by rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr h1mc2
      let E₂ : EuclideanSpace ℝ κ := (Real.sin θ)⁻¹ • (WithLp.toLp 2 v - c • WithLp.toLp 2 u)
      let e₂ : κ → ℝ := E₂.ofLp
      have horth : dotProduct u e₂ = 0 := by
        rw [← inner_toLp_two, show WithLp.toLp 2 e₂ = E₂ from rfl]
        simp [E₂, inner_smul_right, inner_sub_right, inner_toLp_two, hu, show u ⬝ᵥ v = c from rfl]
      have he₂_dot : dotProduct e₂ e₂ = 1 := by
        rw [← norm_toLp_two_sq, show WithLp.toLp 2 e₂ = E₂ from rfl, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          inner_smul_right, real_inner_comm, inner_toLp_two, hu, hv]
        have hsin_sq : Real.sin θ ^ 2 = 1 - c ^ 2 := by rw [Real.sin_arccos, Real.sq_sqrt h1mc2.le]
        rw [show dotProduct u v = c from rfl]; field_simp [hsin_pos.ne']
        linear_combination -hsin_sq
      have hv_decomp : ∀ r : κ → ℝ,
          dotProduct v r = Real.cos θ * dotProduct u r + Real.sin θ * dotProduct e₂ r := fun r ↦ by
        simp only [e₂, E₂, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [hcos]; field_simp [hsin_pos.ne']; ring
      simp_rw [hv_decomp]
      let F : ℝ × ℝ → ℝ := fun p ↦
        hyperplaneSign p.1 * hyperplaneSign (Real.cos θ * p.1 + Real.sin θ * p.2)
      have hF_meas : Measurable F := (measurable_hyperplaneSign.comp measurable_fst).mul
        (measurable_hyperplaneSign.comp
          ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
      have hint := integral_map
        ((aemeasurable_dotProduct u _).prodMk (aemeasurable_dotProduct e₂ _))
        hF_meas.aestronglyMeasurable (μ := stdGaussianPi κ)
      rw [stdGaussianPi_map_dotProduct_pair hu_dot he₂_dot horth] at hint
      exact hint.symm.trans (integral_hyperplaneSign_mul_prod_gaussianReal hθ)

lemma integrable_hyperplaneRound_pair {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (i j : ι) :
    Integrable (fun r : κ → ℝ ↦ hyperplaneRound V r i * hyperplaneRound V r j)
      (stdGaussianPi κ) :=
  Integrable.of_bound ((measurable_hyperplaneRound_coord V i).mul
    (measurable_hyperplaneRound_coord V j)).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by simp [hyperplaneRound])

end Optimization

namespace Sparse25
open Finset Optimization Real
open scoped Classical BigOperators

abbrev Vertex := Fin 25

noncomputable def vec (G : SimpleGraph Vertex) (i k : Vertex) : ℝ :=
  if i = k then 10 else if G.Adj i k then -5 else 1

noncomputable def len (G : SimpleGraph Vertex) (i : Vertex) : ℝ :=
  ‖WithLp.toLp 2 (vec G i)‖

noncomputable def unitVec (G : SimpleGraph Vertex) (i k : Vertex) : ℝ :=
  vec G i k / len G i

variable {G : SimpleGraph Vertex} {i j : Vertex}

lemma len_sq (G : SimpleGraph Vertex) (i : Vertex) :
    len G i ^ 2 = dotProduct (vec G i) (vec G i) := norm_toLp_two_sq _

lemma len_pos (G : SimpleGraph Vertex) (i : Vertex) : 0 < len G i := by
  apply norm_pos_iff.mpr
  intro h
  have he := congrArg (fun w : EuclideanSpace ℝ Vertex => w i) h
  change vec G i i = 0 at he
  norm_num [vec] at he

lemma normalized_dot (G : SimpleGraph Vertex) (i j : Vertex) :
    dotProduct (unitVec G i) (unitVec G j) =
    dotProduct (vec G i) (vec G j) / (len G i * len G j) := by
  simp only [dotProduct,unitVec,div_mul_div_comm,sum_div]

lemma unit_len (G : SimpleGraph Vertex) (i : Vertex) :
    ‖WithLp.toLp 2 (unitVec G i)‖ = 1 := by
  have h : ‖WithLp.toLp 2 (unitVec G i)‖ ^ 2 = 1 := by
    rw [norm_toLp_two_sq, normalized_dot, ← len_sq, sq, div_self (mul_pos (len_pos G i) (len_pos G i)).ne']
  nlinarith [norm_nonneg (WithLp.toLp 2 (unitVec G i))]

/-- At each endpoint the quadratic expression is −75. At every other
coordinate it is exactly 6 since no third vertex can see both endpoints. -/
lemma vector_angle (tri : G.CliqueFree 3) (e : G.Adj i j) :
    dotProduct (unitVec G i) (unitVec G j) ≤ -(1 / 2) := by
  have row (k : Vertex) :
      4 * (vec G i k * vec G j k) + vec G i k * vec G i k + vec G j k * vec G j k =
      6 - (if i = k then 81 else 0) - (if j = k then 81 else 0) := by
    by_cases hi : i = k
    · subst k
      norm_num [vec,e.symm,e.ne.symm]
    by_cases hj : j = k
    · subst k
      norm_num [vec,e,e.ne]
    by_cases a : G.Adj i k
    · have b : ¬ G.Adj j k := fun h =>
        tri {i,j,k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,a,h⟩)
      norm_num [vec,hi,hj,a,b]
    by_cases b : G.Adj j k <;> norm_num [vec,hi,hj,a,b]
  have s : 4 * dotProduct (vec G i) (vec G j) + len G i ^ 2 + len G j ^ 2 = -12 := by
    rw [len_sq,len_sq]
    simp only [dotProduct,mul_sum,← sum_add_distrib,row]
    norm_num [sum_sub_distrib,Vertex]
  rw [normalized_dot, div_le_iff₀ (mul_pos (len_pos G i) (len_pos G j))]
  nlinarith only [s, sq_nonneg (len G i - len G j)]

lemma angular (tri : G.CliqueFree 3) (e : G.Adj i j) :
    1 - 2 / π * arccos (dotProduct (unitVec G i) (unitVec G j)) ≤ -(1 / 3) := by
  have h := arccos_le_arccos (vector_angle tri e)
  have a : arccos (1 / 2) = π / 3 := by
    rw [← cos_pi_div_three]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  rw [arccos_neg,a] at h
  rw [div_mul_eq_mul_div]
  have hp := Real.pi_pos
  field_simp
  linarith only [h]
end Sparse25

namespace Sparse25
open Finset MeasureTheory Real Optimization
open scoped BigOperators Classical

noncomputable def sgn (G : SimpleGraph Vertex) (r : Vertex → ℝ) (i : Vertex) :=
  hyperplaneSign (dotProduct (unitVec G i) r)

noncomputable def col (G : SimpleGraph Vertex) (r : Vertex → ℝ) (i : Vertex) : Bool :=
  decide (sgn G r i = 1)

noncomputable def charge (G : SimpleGraph Vertex) (i j : Vertex) (r : Vertex → ℝ) : ℝ :=
  if G.Adj i j then (1 + sgn G r i * sgn G r j) / 2 else 0

lemma charge_eq (G : SimpleGraph Vertex) (i j : Vertex) (r : Vertex → ℝ) :
    charge G i j r = if G.Adj i j ∧ col G r i = col G r j then (1 : ℝ) else 0 := by
  have pm (k : Vertex) : sgn G r k = 1 ∨ sgn G r k = -1 := hyperplaneSign_mem_pair _
  by_cases e : G.Adj i j
  · rcases pm i with a|a <;> rcases pm j with b|b <;> norm_num [charge,col,e,a,b]
  · simp [charge,e]

lemma sign_pair_integrable (G : SimpleGraph Vertex) (i j : Vertex) :
    Integrable (fun r => sgn G r i * sgn G r j) (stdGaussianPi Vertex) :=
  integrable_hyperplaneRound_pair (Matrix.of (fun k u => unitVec G u k)) i j

lemma charge_integrable (G : SimpleGraph Vertex) (i j : Vertex) :
    Integrable (charge G i j) (stdGaussianPi Vertex) := by
  unfold charge
  by_cases e : G.Adj i j
  · simp only [e,if_true]
    exact ((integrable_const (1:ℝ)).add (sign_pair_integrable G i j)).div_const 2
  · simp [e]

lemma charge_bound (G : SimpleGraph Vertex) (tri : G.CliqueFree 3) (i j : Vertex) :
    (∫ r, charge G i j r ∂stdGaussianPi Vertex) ≤
      (if G.Adj i j then (1 : ℝ) else 0) / 3 := by
  by_cases e : G.Adj i j
  · simp only [charge,e,if_true]
    rw [integral_div,integral_add (integrable_const _) (sign_pair_integrable G i j)]
    have h := integral_hyperplaneSign_mul_gaussian (unit_len G i) (unit_len G j)
    simp only [integral_const,probReal_univ,one_smul,sgn,h]
    linarith only [angular tri e]
  · simp [charge,e]

/-- Every monochromatic edge contributes twice to the ordered loss. -/
lemma loss_even (G : SimpleGraph Vertex) (c : Vertex → Bool) :
    ∃ t : ℕ, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) = t + t := by
  let w (i j : Vertex) : ℕ := if G.Adj i j ∧ c i = c j ∧ i < j then 1 else 0
  refine ⟨∑ i, ∑ j, w i j, ?_⟩
  have he (i j : Vertex) : (if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) = w i j + w j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [w,h,not_lt_of_ge h.le]
    · subst j
      simp [w]
    · have a : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
      have b : c j = c i ↔ c i = c j := eq_comm
      simp [w,h,not_lt_of_ge h.le,a,b]
  simp only [he,sum_add_distrib]
  rw [sum_comm (f := fun i j => w j i)]

theorem sparse (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (size : (∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) ≤ 154) :
    ∃ c : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 50 := by
  let μ := stdGaussianPi Vertex
  let F (r : Vertex → ℝ) := ∑ i, ∑ j, charge G i j r
  have hrow (i : Vertex) : Integrable (fun r => ∑ j, charge G i j r) μ :=
    integrable_finsetSum _ fun j _ => charge_integrable G i j
  have hF : Integrable F μ := integrable_finsetSum _ fun i _ => hrow i
  have upper : (∫ r, F r ∂μ) ≤ 154 / 3 := by
    have D : (∑ i, ∑ j, if G.Adj i j then (1:ℝ) else 0) ≤ 154 := by exact_mod_cast size
    refine le_trans ?_ (div_le_div_of_nonneg_right D (by norm_num : (0:ℝ) ≤ 3))
    unfold F
    rw [integral_finsetSum _ (fun i _ => hrow i),sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => charge_integrable G i j),sum_div]
    exact sum_le_sum fun j _ => charge_bound G tri i j
  by_contra! h
  have lower (r : Vertex → ℝ) : 52 ≤ F r := by
    have b : 50 < (∑ i, ∑ j, if G.Adj i j ∧ col G r i = col G r j then (1:ℕ) else 0) := h (col G r)
    obtain ⟨t,ht⟩ := loss_even G (col G r)
    have bound : 52 ≤ (∑ i, ∑ j, if G.Adj i j ∧ col G r i = col G r j then (1:ℕ) else 0) := by
      rw [ht] at b ⊢
      omega
    simp only [F, charge_eq]
    exact_mod_cast bound
  have low : (52:ℝ) ≤ ∫ r, F r ∂μ := by
    simpa [μ] using integral_mono (integrable_const _) hF lower
  linarith only [low,upper]
end Sparse25

namespace Sparse25
open Finset SimpleGraph
open scoped Classical

lemma ordered_edges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, sum_boole]

lemma edge_goal (h : ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) ≤ 154 →
    ∃ c : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 50) :
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2.H1 := by
  intro G dec tri _ _ _ upper _ _ _
  obtain ⟨c, hc⟩ := h G tri (by
    refine le_trans ?_ ((ordered_edges G).le.trans (by omega))
    apply le_of_eq
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : G.Adj i j <;> simp [e])
  let S := univ.filter (fun i => c i = true)
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩
    loopless := ⟨fun i e => G.loopless.irrefl i e.1⟩ }
  have card : M.edgeFinset =
      G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) := by
    ext e
    induction e using Sym2.ind with
    | h i j =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_filter,
        OMA.R_Erdos23_erdos_23_variants_n5_R1.same_mk]
      change (G.Adj i j ∧ c i = c j) ↔ _
      cases hi : c i <;> cases hj : c j <;> simp [S,hi,hj]
  have cost : 2 * M.edgeFinset.card ≤ 50 := by
    rw [← ordered_edges]
    refine le_trans (le_of_eq ?_) hc
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : M.Adj i j
    · exact (if_pos e).trans (if_pos (show G.Adj i j ∧ c i = c j from e)).symm
    · exact (if_neg e).trans (if_neg (show ¬(G.Adj i j ∧ c i = c j) from e)).symm
  refine ⟨S, ?_⟩
  rw [← card]
  omega

end Sparse25

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2.H1 := by
  exact Sparse25.edge_goal Sparse25.sparse
