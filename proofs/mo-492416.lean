import OMAStatements.S_mo_492416
import Mathlib

theorem OMA.mo492416_aux (k : ℕ) :
    HasSum (fun n : ℕ => (2 : ℝ) ^ k * (n.choose k : ℝ) * (1 / 3 : ℝ) ^ n) (3 / 2) := by
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num
  have h := hasSum_choose_mul_geometric_of_norm_lt_one k hr
  have h2 := h.mul_left ((2 : ℝ) ^ k * (1 / 3 : ℝ) ^ k)
  rw [← hasSum_nat_add_iff' k]
  have hz : ∑ i ∈ Finset.range k, (2 : ℝ) ^ k * (i.choose k : ℝ) * (1 / 3 : ℝ) ^ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    simp
  rw [hz, sub_zero]
  have hv : (2 : ℝ) ^ k * (1 / 3 : ℝ) ^ k * (1 / (1 - (1 / 3 : ℝ)) ^ (k + 1)) = 3 / 2 := by
    have : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
    rw [this, pow_succ, div_pow, div_pow, one_pow]
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  rw [hv] at h2
  refine h2.congr_fun ?_
  intro n
  rw [pow_add]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_492416.main := by
  intro a b
  have h := (OMA.mo492416_aux a).sub (OMA.mo492416_aux b)
  rw [sub_self] at h
  refine h.congr_fun ?_
  intro n
  ring
