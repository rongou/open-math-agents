import FormalConjectures.GreensOpenProblems.«42»

/-! One-dimensional Cohn-Elkies optimal certificate via the tent function `max 0 (2 - |x|)`. -/

open Real Complex MeasureTheory
open scoped Real EuclideanGeometry FourierTransform Convolution

theorem OMA.solution : type_of% @Green42.green_42.variants.dimension_one := by
  classical
  let e : ℝ^1 ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  let b : ℝ → ℂ := (Set.Icc (-1 : ℝ) 1).indicator fun _ => 1
  let g (x : ℝ) : ℝ := max 0 (2 - |x|)
  have hb : Integrable b :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  have hconv : (fun x => (g x : ℂ)) = b ⋆[ContinuousLinearMap.mul ℂ ℂ] b := by
    ext x
    rw [convolution_mul, show (fun y => b y * b (x - y)) =
        (Set.Icc (max (-1) (x - 1)) (min 1 (x + 1))).indicator fun _ => 1 by
      ext y; simp only [b, Set.indicator_apply, Set.mem_Icc, max_le_iff, le_min_iff]
      split_ifs <;> try simp_all
      all_goals linarith,
      integral_indicator measurableSet_Icc, setIntegral_const, volume_real_Icc, real_smul, mul_one]
    congr 1
    rcases le_total 0 x with h | h <;>
      simp [g, abs_of_nonneg, abs_of_nonpos, max_def, *] <;> split_ifs <;> linarith
  have hgf (t : ℝ^1) : Green42.fHat (g ∘ e) t = (2 * sinc (-2 * π * e t)) ^ 2 := by
    change (𝓕 ((fun x => (g x : ℂ)) ∘ e) t).re = _
    rw [fourier_comp_linearIsometry e, hconv, fourier_mul_convolution_eq hb hb, show 𝓕 b (e t) =
        ((2 * sinc (-2 * π * e t) : ℝ) : ℂ) by
      rw [fourier_eq', show (fun x : ℝ => exp (↑(-2 * π * inner ℝ x (e t)) * I) • b x) =
          (Set.Icc (-1 : ℝ) 1).indicator (fun x => exp (↑(-2 * π * e t * x) * I)) by
        ext x; by_cases h : x ∈ Set.Icc (-1 : ℝ) 1
        · simp [b, h]; ring_nf
        · simp [b, h],
        integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      by_cases ht : e t = 0
      · norm_num [ht]
      · rw [intervalIntegral.integral_comp_mul_left (fun r : ℝ => exp ((r : ℂ) * I))
          (by simp [pi_ne_zero, ht]), mul_neg_one, mul_one, integral_exp_mul_I_eq_sinc, real_smul]
        push_cast; field_simp [ht, pi_ne_zero], ← ofReal_mul, ofReal_re, sq]
  have hn (x : ℝ^1) : |e x| = ‖x‖ := by rw [← norm_eq_abs, e.norm_map]
  have hd : (Module.finrank ℝ (ℝ^1) : ℝ) + 1 = 2 := by simp; norm_num
  refine ⟨g ∘ e, ⟨⟨(by fun_prop : Continuous g).comp e.continuous, 16, by norm_num, 1,
    by norm_num, fun x => ?_, fun t => ?_⟩, fun x y h => by simp [g, hn, h],
    fun x hx => by simp [g, hn]; linarith, fun t => by rw [hgf]; positivity,
    by simp [hgf, map_zero], by simp [g, map_zero]⟩,
    by simp [g, hgf, map_zero]; norm_num⟩
  · dsimp [g]
    rw [hn, hd, rpow_two, abs_of_nonneg (le_max_left _ _), max_le_iff]
    exact ⟨by positivity, (le_div_iff₀ (by positivity)).2 <| by
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]⟩
  · rw [hgf, hd, rpow_two, abs_of_nonneg (sq_nonneg _), le_div_iff₀ (by positivity)]
    set u := -2 * π * e t
    have : |sinc u| * |u| ≤ 1 := by
      by_cases hu : u = 0 <;> simp [hu, sinc_of_ne_zero, abs_div, abs_sin_le_one]
    have : ‖t‖ ≤ |u| := by
      rw [← hn, show |u| = 2 * π * |e t| by simp [u, abs_mul, abs_of_pos pi_pos]]
      nlinarith [pi_gt_three, abs_nonneg (e t)]
    have h1 : |sinc u| * (1 + ‖t‖) ≤ 2 := by nlinarith [abs_sinc_le_one u, abs_nonneg (sinc u)]
    have h2 : 0 ≤ |sinc u| * (1 + ‖t‖) := by positivity
    nlinarith [sq_abs (sinc u), mul_nonneg (sub_nonneg.2 h1) (add_nonneg h2 zero_le_two)]
