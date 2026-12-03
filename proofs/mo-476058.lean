import OMAStatements.S_mo_476058
import Mathlib
open MeasureTheory Set Filter Topology
open scoped ContDiff
 theorem OMA.solution : type_of% @OMA.S_mo_476058.main := by
  intro h
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  obtain ⟨u, hu, hw⟩ := h b hb b.hasCompactSupport
  have hp : 0 < ∫ x, b x := b.integral_pos
  let d := deriv (b : ℝ → ℝ)
  have hd : Continuous d := hb.continuous_deriv (by simp)
  have hc_d : HasCompactSupport d := b.hasCompactSupport.deriv
  have hu2 := hu.integrable_sq
  let A := (∫ x, u x ^ 2) + (∫ x, d x ^ 2)
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2) (div_pos hp (by positivity : 0 < |A|+1)))
  have ht1 := lt_of_lt_of_le ht' (min_le_left _ _)
  have hsmall := (lt_div_iff₀ (by positivity : 0 < |A|+1)).mp (lt_of_lt_of_le ht' (min_le_right _ _))
  let s := t^2
  have hs : 0 < s := sq_pos_of_pos ht
  let φ := fun x : ℝ => b (s*x)
  let e := Homeomorph.mulLeft₀ s hs.ne'
  have hφ : ContDiff ℝ ∞ φ := hb.comp (contDiff_const.mul contDiff_id)
  have hc : HasCompactSupport φ := b.hasCompactSupport.comp_homeomorph e
  have hder (x : ℝ) : deriv φ x = s * d (s*x) := by
    have H := ((hb.differentiable (by simp)).differentiableAt (x := s*x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul s)
    simpa [φ,d, Function.comp_def,mul_comm] using H.deriv
  have H := hw φ hφ hc
  have heq (x : ℝ) : b x * φ x = b x := by
    by_cases hx : b x = 0
    · simp [hx]
    · have hmem : x ∈ Function.support (b : ℝ → ℝ) := hx
      rw [b.support_eq] at hmem
      have hx2 : |x| < 2 := by simpa [Metric.mem_ball, Real.dist_eq,b] using hmem
      have hh : s ≤ 1/2 := by dsimp [s]; nlinarith [sq_nonneg (t-1/2),mul_nonneg ht.le (sub_nonneg.mpr ht1.le)]
      have hh' : s*x ∈ Metric.closedBall 0 b.rIn := by
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,abs_of_pos hs]
        change s * |x| ≤ 1
        nlinarith [mul_le_mul_of_nonneg_left hx2.le hs.le]
      simp [φ,b.one_of_mem_closedBall hh']
  simp_rw [heq,hder] at H
  have hdc : HasCompactSupport (fun x : ℝ => d (s*x)) := hc_d.comp_homeomorph e
  have hdc' : Continuous (fun x : ℝ => d (s*x)) := hd.comp (continuous_const.mul continuous_id)
  have hv := hdc'.memLp_of_hasCompactSupport hdc (p := 2) (μ := volume)
  have huv : Integrable (fun x : ℝ => u x * (s*d (s*x))) := hu.integrable_mul (hv.const_mul s)
  have hv2 := hv.integrable_sq
  have hi := integral_mono ((huv.const_mul (-2))) ((hu2.const_mul t).add (hv2.const_mul (t*s))) (fun x => by
    change -2*(u x*(s*d (s*x))) ≤ t*u x^2 + t*s*d (s*x)^2
    dsimp [s]; nlinarith [mul_nonneg ht.le (sq_nonneg (u x + t*d (t^2*x)))])
  change (∫ x, (-2:ℝ)*(u x*(s*d (s*x)))) ≤ ∫ x, t*u x^2 + t*s*d (s*x)^2 at hi
  rw [integral_add (hu2.const_mul t) (hv2.const_mul (t*s)),integral_const_mul,integral_const_mul,integral_const_mul, Measure.integral_comp_mul_left (fun x => d x^2) s,smul_eq_mul,abs_of_pos (inv_pos.mpr hs)] at hi
  have he : t*s*(s⁻¹*(∫ x, d x^2)) = t*(∫ x, d x^2) := by field_simp
  rw [he] at hi
  have hA := mul_le_mul_of_nonneg_left (le_abs_self A) ht.le
  dsimp [A] at hA hsmall
  linarith
