import OMAStatements.S_mo_82118
import Mathlib

open MeasureTheory
open scoped NNReal

lemma OMA.resp_key (second : Bool) (m : ℕ) (z w : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (hw0 : 0 < w) (hw1 : w < 1) :
    |if second then w * (z ^ (m - 1) - z ^ m) else w * z| ≤ 1 := by
  cases second
  · simp only [Bool.false_eq_true, if_false]
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · simp only [if_true]
    have hp1 : z ^ (m - 1) ≤ 1 := pow_le_one₀ hz0.le hz1.le
    have hp0 : 0 ≤ z ^ (m - 1) := by positivity
    have hpm : z ^ m ≤ z ^ (m - 1) := pow_le_pow_of_le_one hz0.le hz1.le (Nat.sub_le m 1)
    have hpm0 : 0 ≤ z ^ m := by positivity
    have h1 : 0 ≤ z ^ (m - 1) - z ^ m := by linarith
    rw [abs_of_nonneg (mul_nonneg hw0.le h1)]
    nlinarith

lemma OMA.resp_bound (second : Bool) (r γ : ℝ) (hr : 0 < r) (hγ : 0 < γ) (m : ℕ) :
    |OMA.S_mo_82118.response second r γ m| ≤ 1 := by
  unfold OMA.S_mo_82118.response
  by_cases hm : m = 0
  · simp [hm]
  · rw [if_neg hm]
    have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hx : 0 < ((m : ℝ) + 1) / m * r := by positivity
    have h2 : 1 < (2 : ℝ) ^ (((m : ℝ) + 1) / m * r) := Real.one_lt_rpow (by norm_num) hx
    have hneg : -((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ < 0 := by
      apply div_neg_of_neg_of_pos _ hγ
      linarith
    have hw1 : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact OMA.resp_key second m _ _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr hneg)
      (by positivity) hw1

theorem OMA.solution : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ hr hγ second A
  have hE : ∫ m, OMA.S_mo_82118.response second r γ m ∂(PMF.binomial p hp n).toMeasure
      = ∑ m, OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m := by
    rw [PMF.integral_eq_sum]
    rfl
  intro E
  have hE' : E = ∑ m, OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m :=
    hE
  refine ⟨hE', ?_⟩
  rw [hE', ← Finset.sum_add_sum_compl A, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have hw : 0 ≤ OMA.S_mo_82118.weight n p hp m := ENNReal.toReal_nonneg
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (OMA.resp_bound second r γ hr hγ m)
