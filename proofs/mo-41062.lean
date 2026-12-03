import OMAStatements.S_mo_41062
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
private lemma img (a x r : ℝ) (h : 0 < a) :
    (fun y : ℝ => a*y) '' Metric.ball x r = Ioo (a*(x-r)) (a*(x+r)) := by
  rw [Real.ball_eq_Ioo]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mul_lt_mul_of_pos_left hy.1 h, mul_lt_mul_of_pos_left hy.2 h⟩
  · intro hz
    refine ⟨z/a, ⟨(lt_div_iff₀ h).2 (by linarith [hz.1]), (div_lt_iff₀ h).2 (by linarith [hz.2])⟩, ?_⟩
    field_simp
private lemma voliter (t x r : ℝ) (n : ℕ) : volume ((fun y : ℝ => Real.exp t*y)^[n] '' Metric.ball x r) = ENNReal.ofReal ((2*r)*(Real.exp t)^n) := by
  have he : (fun y : ℝ => Real.exp t*y)^[n] = fun y => (Real.exp t)^n*y := by
    funext y
    induction n generalizing y with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply, ih, pow_succ]; ring
  rw [he, img _ _ _ (pow_pos (Real.exp_pos _) _), Real.volume_Ioo]
  congr 1 <;> ring
theorem OMA.solution : type_of% @OMA.S_mo_41062.main := by
  refine ⟨fun t x => Real.exp t*x, by fun_prop, by simp, ?_, ?_⟩
  · intro s t x
    simp only
    rw [Real.exp_add]
    ring
  · intro x r hr
    simp only [voliter]
    constructor
    · rw [Real.volume_univ]
      apply ENNReal.tendsto_ofReal_atTop.comp
      exact Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.2 (by norm_num)))
    · change Tendsto (ENNReal.ofReal ∘ fun n : ℕ => 2*r*Real.exp (-1)^n) atTop (𝓝 0)
      rw [← ENNReal.ofReal_zero]
      apply (ENNReal.continuous_ofReal.tendsto 0).comp
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.2 (by norm_num))).const_mul (2*r)
