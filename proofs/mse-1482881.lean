import OMAStatements.S_mse_1482881
import Mathlib
open Finset Nat Real
open OMA.S_mse_1482881
open Finset Filter

namespace NondivisorSum

lemma delta_lower (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 16 * delta n := by
  let s := Finset.Ico (n / 2 + 1) n
  have hsub : s ⊆ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n) := by
    intro k hk
    have hk' : n / 2 + 1 ≤ k ∧ k < n := mem_Ico.mp hk
    apply mem_filter.mpr
    constructor
    · apply mem_Icc.mpr
      omega
    · intro hd
      obtain ⟨d, hd⟩ := hd
      have hd2 : 2 ≤ d := by
        by_contra h
        interval_cases d <;> simp_all
      have hmul := mul_le_mul_left k hd2
      have hhalf := div_add_mod n 2
      have hmk : 2 * k ≤ n := by simpa [hd, mul_comm] using hmul
      omega
  have hsum : (∑ k ∈ s, (n / 2 + 1)) ≤ delta n := by
    calc
      _ ≤ ∑ k ∈ s, k := sum_le_sum fun k hk => (mem_Ico.mp hk).1
      _ ≤ _ := sum_le_sum_of_subset hsub
  have hhalf := div_add_mod n 2
  have hmod := mod_lt n (by omega : 0 < 2)
  have hcard : s.card = n - (n / 2 + 1) := by simp [s]
  have hlen : n ≤ 4 * s.card := by omega
  have hstart : n ≤ 2 * (n / 2 + 1) := by omega
  simp only [sum_const, smul_eq_mul] at hsum
  have hprod := mul_le_mul hlen hstart
  nlinarith

lemma loglog_pos {x : ℝ} (hx : 3 ≤ x) : 0 < log (log x) := by
  have h := strictMonoOn_log (exp_pos 1) (by linarith : 0 < x)
    (exp_one_lt_three.trans_le hx)
  rw [log_exp] at h
  exact log_pos h

lemma loglog_le_sqrt {x : ℝ} (hx : 3 ≤ x) :
    log (log x) ≤ 2 * sqrt x := by
  have hlog := log_le_rpow_div (by linarith : 0 ≤ x) (by norm_num : 0 < (1/2 : ℝ))
  rw [← sqrt_eq_rpow] at hlog
  have hpos : 0 < log x := log_pos (by linarith)
  linarith [log_le_sub_one_of_pos hpos]

end NondivisorSum

theorem OMA.solution : type_of% @OMA.S_mse_1482881.main := by
  open NondivisorSum in
  constructor
  · have hs : Tendsto (fun n : ℕ => sqrt (n : ℝ) / 32) atTop atTop :=
      ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : 0 < (1/32 : ℝ))).congr (by intro n; dsimp; ring)
    refine tendsto_atTop_mono' _ ?_ hs
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
    have hx : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have hn0 : (0 : ℝ) < n := by linarith
    have hsq := sq_sqrt hn0.le
    have hr := sqrt_nonneg (n : ℝ)
    have hbound : (n : ℝ)^2 ≤ 16 * (delta n : ℝ) := by exact_mod_cast delta_lower n hn
    apply (le_div_iff₀ (mul_pos hn0 (loglog_pos hx))).mpr
    calc
      _ ≤ (sqrt (n : ℝ) / 32) * ((n : ℝ) * (2 * sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (loglog_le_sqrt hx) hn0.le)
          (div_nonneg hr (by norm_num))
      _ = (n : ℝ)^2 / 16 := by nlinarith [congrArg (fun x : ℝ => x * n) hsq]
      _ ≤ _ := by linarith
  · have hp : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
      summable_one_div_nat_pow.mpr (by decide)
    have hp' : Summable (fun n : ℕ => 16 * (1 / ((n + 5041 : ℕ) : ℝ)^2)) :=
      ((summable_nat_add_iff 5041).mpr hp).mul_left 16
    refine hp'.of_nonneg_of_le ?_ ?_
    · intro n
      have hx : (3 : ℝ) ≤ ((n + 5041 : ℕ) : ℝ) := by
        exact_mod_cast (show 3 ≤ n + 5041 by omega)
      exact one_div_nonneg.mpr (add_nonneg (cast_nonneg _)
        (mul_nonneg (mul_nonneg (exp_pos _).le (cast_nonneg _)) (loglog_pos hx).le))
    · intro n
      let m := n + 5041
      have hm : 4 ≤ m := by dsimp [m]; omega
      have hx : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
      have hm0 : (0 : ℝ) < m := by linarith
      have hbound : (m : ℝ)^2 ≤ 16 * (delta m : ℝ) := by exact_mod_cast delta_lower m hm
      have hadd : 0 ≤ exp eulerMascheroniConstant * (m : ℝ) *
          log (log (m : ℝ)) :=
        mul_nonneg (mul_nonneg (exp_pos _).le hm0.le) (loglog_pos hx).le
      change 1 / ((delta m : ℝ) + _) ≤ 16 * (1 / (m : ℝ)^2)
      have hd : 0 < (delta m : ℝ) + exp eulerMascheroniConstant * (m : ℝ) *
          log (log (m : ℝ)) := by nlinarith [sq_pos_of_pos hm0]
      rw [mul_one_div]
      apply (div_le_div_iff₀ hd (sq_pos_of_pos hm0)).mpr
      nlinarith