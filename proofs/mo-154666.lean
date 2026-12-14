import OMAStatements.S_mo_154666
import Mathlib
open OMA.S_mo_154666 Filter Topology
private theorem lower (x : ℝ) (h : x ≤ 1) (m : ℕ) : 1 - m*x ≤ (1-x)^m := by
  simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -x) (by linarith) m
theorem OMA.solution : type_of% @OMA.S_mo_154666.main := by
  intro hc
  have he := (tendsto_order.mp hc).2 (3/4) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  specialize hN N le_rfl
  have hp : 0 < p N := by unfold p; positivity
  have hq : (N+1 : ℝ)*p N ≤ 1/4 := by
    unfold p
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (N:ℝ)]
  have hp' : p N < 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)) hp.le]
  have hs : 0 < Real.sqrt (((N:ℝ)+1)*p N*(1-p N)) := by positivity
  have heq : cdf N 0 = (1-p N)^(N+1) := by
    unfold cdf
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.cast_zero, zero_sub]
      rw [if_pos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs.le)]
      simp
    · intro k hk hk0
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      rw [if_neg (not_le.mpr (div_pos (by linarith) hs))]
    · simp
  rw [heq] at hN
  have hb := lower (p N) hp'.le (N+1)
  rw [Nat.cast_add_one] at hb
  linarith
