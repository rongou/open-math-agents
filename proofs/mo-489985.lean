import OMAStatements.S_mo_489985
import Mathlib

open MeasureTheory Filter Real Set

theorem OMA.solution : type_of% @OMA.S_mo_489985.main := by
  rintro ⟨Ω, _, P, _, Z, f, M, _, _, hM, hZm, hZ0, _, h, ht⟩
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp ht 3).exists_forall_of_atTop
  have hn : 2 ≤ max N 2 := le_max_right _ _
  have hn' : (2 : ℝ) ≤ max N 2 := by exact_mod_cast hn
  have h3 := hN _ (le_max_left N 2)
  obtain ⟨hi, hx, hF, hlog⟩ := h _ hn (-M⁻¹) (by simp [hM.le])
  set n := max N 2
  have hs : ∀ s ∈ Ioo (0 : ℝ) (1 / n), (-1 : ℝ) ≤ ∫ x in Ioi 0,
      exp (-x ^ 2 / (2 * s)) * (exp (-M⁻¹ * f x) - 1) / (π * √(s * (1 - s))) := by
    intro s hs
    have s0 := hs.1
    have s2 : s ≤ 1 / 2 := hs.2.le.trans (one_div_le_one_div_of_le (by norm_num) hn')
    have e : ∀ x, exp (-x ^ 2 / (2 * s)) / (π * √(s * (1 - s))) =
        (π * √(s * (1 - s)))⁻¹ * exp (-(2 * s)⁻¹ * x ^ 2) := fun x => by
      rw [div_eq_inv_mul]; congr 3; ring
    have hk : IntegrableOn (fun x => -((π * √(s * (1 - s)))⁻¹ * exp (-(2 * s)⁻¹ * x ^ 2))) (Ioi 0) :=
      (((integrableOn_Ioi_exp_neg_mul_sq_iff (b := (2 * s)⁻¹)).2 (by have := hs.1; positivity)).const_mul
      (π * √(s * (1 - s)))⁻¹).neg
    have := setIntegral_mono_on hk (hx s hs) measurableSet_Ioi fun x _ => by
      rw [mul_div_right_comm, ← e]
      have : 0 ≤ exp (-x ^ 2 / (2 * s)) / (π * √(s * (1 - s))) := by have := hs.1; positivity
      nlinarith [mul_nonneg this (exp_pos (-M⁻¹ * f x)).le]
    rw [integral_neg, integral_const_mul, integral_gaussian_Ioi] at this
    refine le_trans ?_ this
    rw [neg_le_neg_iff, ← sq_le_one_iff₀ (by positivity), mul_pow, inv_pow, div_pow, sq_sqrt (by positivity),
      mul_pow, sq_sqrt (by nlinarith), inv_mul_le_iff₀ (by have : 0 < s * (1 - s) := (by nlinarith); positivity)]
    field_simp
    nlinarith [pi_gt_three, mul_pos s0 pi_pos, mul_pos (mul_pos s0 pi_pos) pi_pos]
  have hl : -(1 / (n : ℝ)) ≤ log (∫ ω, exp (-M⁻¹ * Z n ω) ∂P) := by
    rw [hlog]; simpa using intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) intervalIntegrable_const hF hs
  have hE := (exp_le_exp.2 hl).trans_eq (exp_log (integral_exp_pos hi))
  have hA : MeasurableSet {ω | M < Z n ω} := measurableSet_lt measurable_const (hZm n)
  have hle := integral_mono hi ((integrable_const 1).sub ((integrable_const (1 - exp (-1))).indicator hA)) fun ω => by
    by_cases h : M < Z n ω
    · simp only [Pi.sub_apply, indicator_of_mem (show ω ∈ {ω | M < Z n ω} from h)]
      have : exp (-M⁻¹ * Z n ω) ≤ exp (-1) := exp_le_exp.2 (by
        rw [neg_mul, neg_le_neg_iff, ← div_eq_inv_mul, le_div_iff₀ hM]; linarith)
      linarith
    · simp only [Pi.sub_apply, indicator_of_notMem (show ω ∉ {ω | M < Z n ω} from h)]
      exact (exp_le_one_iff.2 (by nlinarith [hZ0 n ω, inv_pos.2 hM])).trans_eq (sub_zero 1).symm
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (integrable_const 1) ((integrable_const _).indicator hA), integral_const, integral_indicator hA,
    setIntegral_const] at hle
  simp only [probReal_univ, smul_eq_mul, mul_one] at hle
  have := add_one_le_exp (-(1 / (n : ℝ)))
  have : (0 : ℝ) < n := by linarith
  nlinarith [exp_neg_one_lt_d9, mul_le_mul_of_nonneg_left (show P.real {ω | M < Z n ω} * (1 - exp (-1)) ≤ 1 / n by
    nlinarith) this.le, mul_div_cancel₀ (1 : ℝ) this.ne']
