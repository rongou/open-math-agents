-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1
/-! Compare the two divisor counts and bound the iterated real logarithm. -/

open Finset Real
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨N, hN⟩ := h (3 * m) (by omega)
  refine ⟨max N 16, fun n hn => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hsets : (n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n) =
      (n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n) := by
    ext k
    simp only [mem_filter, ArithmeticFunction.sigma_apply, pow_one]
    constructor
    · rintro ⟨hd, hk, he⟩
      refine ⟨hd, ?_, hk, he⟩
      by_contra! hsmall
      interval_cases k <;> simp at he <;> omega
    · rintro ⟨hd, _, hk, he⟩
      exact ⟨hd, hk, he⟩
  rw [hsets]
  let a := Nat.log 2 n
  let L := Nat.log 2 a
  have ha : 4 ≤ a := Nat.le_log_of_pow_le (by decide) hn16
  have hL : 2 ≤ L := Nat.le_log_of_pow_le (by decide) ha
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogn : Real.log n ≤ 2 * (a : ℝ) := by
    have hu : (n : ℝ) ≤ (2 : ℝ) ^ (a + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    have hb := Real.log_le_log hnpos hu
    rw [Real.log_pow] at hb
    push_cast at hb
    have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [mul_nonneg (by positivity : 0 ≤ (a : ℝ) + 1) (sub_nonneg.mpr hlog2)]
  have hlo : 1 < Real.log n := by
    have hb := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ 4)
      (show (2 : ℝ) ^ 4 ≤ n by exact_mod_cast hn16)
    rw [Real.log_pow] at hb
    norm_num at hb
    linarith [Real.log_two_gt_d9]
  have hloglog := Real.log_pos hlo
  have hbound : Real.log (Real.log n) ≤ 3 * (L : ℝ) := by
    have hu : (a : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le
    have hpower : Real.log n ≤ (2 : ℝ) ^ (L + 2) := by
      rw [pow_succ (2 : ℝ) (L + 1)]
      linarith
    have hb := Real.log_le_log (by linarith : 0 < Real.log n) hpower
    rw [Real.log_pow] at hb
    push_cast at hb
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [mul_nonneg (by positivity : 0 ≤ (L : ℝ) + 2) (sub_nonneg.mpr hlog2)]
  let C := (n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n).card
  let E := 3 * m * L
  have hpow : C ^ E ≤ n := hN n (le_trans (le_max_left _ _) hn)
  have hE : 0 < (E : ℝ) := by
    dsimp [E]
    positivity
  have hreal : (C : ℝ) ^ (E : ℝ) ≤ n := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow
  change (C : ℝ) ≤ _
  calc
    (C : ℝ) = ((C : ℝ) ^ (E : ℝ)) ^ (1 / (E : ℝ)) := by
      rw [← Real.rpow_mul (by positivity), one_div, mul_inv_cancel₀ hE.ne', Real.rpow_one]
    _ ≤ (n : ℝ) ^ (1 / (E : ℝ)) := Real.rpow_le_rpow (by positivity) hreal (by positivity)
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      apply one_div_le_one_div_of_le (mul_pos (by exact_mod_cast hm) hloglog)
      dsimp [E]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (m : ℝ))]
