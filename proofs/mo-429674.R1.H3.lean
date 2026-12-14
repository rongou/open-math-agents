import OMAReductions.R_mo_429674_R1
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

-- Credit: @zy32tang
/-
The normalized comparison holds for any complex-valued homogeneous
function on a nontrivial finite-dimensional real normed space. Apply
polar integration twice, once in degree k and once in degree zero.
This cancels the surface mass without computing the Gaussian mass.

The polar-coordinate calculation adapts the unnormalized arguments of
@evnsnclr and @bufoproover for the parent problem.
Sources: https://github.com/lefttosolve2/open-math-agents/pull/266662
         https://github.com/lefttosolve2/open-math-agents/pull/267128
-/

open MeasureTheory Set Metric OMA.S_mo_429674
open scoped ENNReal

namespace GaussianComparison

private lemma radius_integral (n k : ℕ) :
    (∫ r : Ioi (0 : ℝ), ((r.val ^ k * Real.exp (-r.val ^ 2) : ℝ) : ℂ)
      ∂Measure.volumeIoiPow n) = ((Real.Gamma (((n + k : ℕ) : ℝ) / 2 + 1 / 2) / 2 : ℝ) : ℂ) := by
  rw [integral_complex_ofReal]
  congr 1
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => (r ^ n).toNNReal • (r ^ k * Real.exp (-r ^ 2)))]
  calc
    _ = ∫ r : ℝ in Ioi 0, r ^ ((n + k : ℕ) : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul,
        ← mul_assoc, ← pow_add, Real.rpow_natCast, Real.rpow_two]
    _ = _ := by
      have h : (-1 : ℝ) < ((n + k : ℕ) : ℝ) :=
        lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
      rw [integral_rpow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 2) h, add_div]
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

private theorem polar (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℕ) (F : E → ℂ)
    (hom : ∀ (r : ℝ) (x : E), F (r • x) = (r : ℂ) ^ k * F x) :
    (∫ x, (Real.exp (-‖x‖ ^ 2) : ℂ) * F x ∂μ) =
      (∫ z : sphere (0 : E) 1, F z.val ∂μ.toSphere) *
        (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + k / 2) / 2 : ℝ) := by
  let n := Module.finrank ℝ E - 1
  let e := homeomorphUnitSphereProd E
  let ν := μ.toSphere.prod (Measure.volumeIoiPow n)
  let W := fun x : E => (Real.exp (-‖x‖ ^ 2) : ℂ) * F x
  let R := fun r : Ioi (0 : ℝ) => ((r.val ^ k * Real.exp (-r.val ^ 2) : ℝ) : ℂ)
  have hd : n + 1 = Module.finrank ℝ E := Nat.sub_add_cancel Module.finrank_pos
  have arg : ((n + k : ℕ) : ℝ) / 2 + 1 / 2 =
      (Module.finrank ℝ E : ℝ) / 2 + k / 2 := by
    rw [← hd]
    push_cast
    ring
  calc
    _ = ∫ x : ({(0 : E)}ᶜ : Set E), W x.val ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl W, restrict_compl_singleton]
    _ = ∫ p, W (e.symm p).val ∂ν := by
      rw [← μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        e.measurableEmbedding (fun p => W (e.symm p).val)]
      simp only [e, Homeomorph.symm_apply_apply]
    _ = ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), F p.1.val * R p.2 ∂ν := by
      apply integral_congr_ae
      filter_upwards with p
      have hnorm := mem_sphere_zero_iff_norm.mp p.1.property
      have hr : 0 < p.2.val := p.2.property
      simp only [W, e, homeomorphUnitSphereProd_symm_apply_coe, norm_smul,
        Real.norm_of_nonneg hr.le, hnorm, mul_one, hom, R, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    _ = _ := by
      have rad := radius_integral n k
      rw [arg] at rad
      rw [← rad]
      exact integral_prod_mul (fun z : sphere (0 : E) 1 => F z.val) R

private theorem normalized (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℕ) (F : E → ℂ)
    (hom : ∀ (r : ℝ) (x : E), F (r • x) = (r : ℂ) ^ k * F x) :
    (∫ x, (Real.exp (-‖x‖ ^ 2) : ℂ) * F x ∂μ) *
      (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) : ℂ) =
    (∫ x, (Real.exp (-‖x‖ ^ 2) : ℂ) ∂μ) *
      (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + k / 2) : ℂ) *
      (∫ z : sphere (0 : E) 1, F z.val ∂(μ.toSphere univ)⁻¹ • μ.toSphere) := by
  have mass := polar μ 0 (fun _ => 1) (by simp)
  simp only [mul_one, Nat.cast_zero, zero_div, add_zero, integral_const,
    Complex.real_smul] at mass
  have pos : μ.toSphere univ ≠ 0 :=
    fun h => μ.toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)
  have nz : ((μ.toSphere univ).toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos pos (measure_ne_top _ _)).ne'
  rw [polar μ k F hom, mass, integral_smul_measure, ENNReal.toReal_inv,
    Complex.real_smul, Complex.ofReal_inv, measureReal_def]
  push_cast
  field_simp

end GaussianComparison

theorem OMA.solution : OMA.R_mo_429674_R1.H3 := by
  intro ι _ _ a b
  let _ : (coordinateVolume ι).IsAddHaarMeasure :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).symm.isAddHaarMeasure_map volume
  let F := fun x : EuclideanSpace ℂ ι => ∏ i, x i ^ a i * star (x i) ^ b i
  let k := ∑ i, (a i + b i)
  have hom (r : ℝ) (x : EuclideanSpace ℂ ι) : F (r • x) = (r : ℂ) ^ k * F x := by
    simp only [F, k, PiLp.smul_apply, Complex.real_smul, Complex.star_def,
      map_mul, Complex.conj_ofReal, mul_pow, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_add]
    ring
  have dim : (Module.finrank ℝ (EuclideanSpace ℂ ι) : ℝ) / 2 = Fintype.card ι := by
    rw [(WithLp.linearEquiv 2 ℝ (ι → ℂ)).finrank_eq, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  have result := GaussianComparison.normalized (coordinateVolume ι) k F hom
  rw [dim] at result
  exact result
