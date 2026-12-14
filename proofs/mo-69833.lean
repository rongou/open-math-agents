import OMAStatements.S_mo_69833

-- With C = 1. For every real y, (1 + y²/4) sinc(y)² ≤ 1: for |y| ≤ π write
-- sin y = 2 sin(y/2) cos(y/2) and use cos(z)² ≤ 1/(1 + z²); for |y| > π use sin² ≤ 1.
-- Then ∏ sinc(π ξᵢ)² ≤ 1/∏(1 + π² ξᵢ²/4) ≤ 1/(1 + π² |ξ|²/4), so m² ≤ 4/π² ≤ 1.

namespace OMA.P_mo_69833

open Real

theorem key1 (y : ℝ) : (1 + y ^ 2 / 4) * sinc y ^ 2 ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [sinc_of_ne_zero hy, div_pow]
  have hy2 : 0 < y ^ 2 := by positivity
  rw [mul_div_assoc', div_le_one hy2]
  rcases le_or_gt |y| π with h | h
  · have hz1 : -(π / 2) ≤ y / 2 := by
      have := neg_abs_le y
      linarith
    have hz2 : y / 2 ≤ π / 2 := by
      have := le_abs_self y
      linarith
    have hc0 : 0 ≤ cos (y / 2) := cos_nonneg_of_mem_Icc ⟨hz1, hz2⟩
    have hc := cos_le_one_div_sqrt_sq_add_one (x := y / 2) (by linarith [pi_pos])
      (by linarith [pi_pos])
    have hpos : 0 < (y / 2) ^ 2 + 1 := by positivity
    have hc2 : cos (y / 2) ^ 2 * ((y / 2) ^ 2 + 1) ≤ 1 := by
      have h1 : cos (y / 2) ^ 2 ≤ (1 / √((y / 2) ^ 2 + 1)) ^ 2 := pow_le_pow_left₀ hc0 hc 2
      rw [div_pow, one_pow, sq_sqrt hpos.le] at h1
      rwa [le_div_iff₀ hpos] at h1
    have hs : sin y = 2 * sin (y / 2) * cos (y / 2) := by
      rw [← sin_two_mul]
      ring_nf
    have hsz : sin (y / 2) ^ 2 ≤ (y / 2) ^ 2 := sin_sq_le_sq
    rw [hs]
    have : (2 * sin (y / 2) * cos (y / 2)) ^ 2 = 4 * sin (y / 2) ^ 2 * cos (y / 2) ^ 2 := by ring
    rw [this]
    have hcc : 0 ≤ cos (y / 2) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hsz hcc]
  · have hs := sin_sq_le_one y
    have hpi : (3 : ℝ) < π := pi_gt_three
    have hyy : π ^ 2 < y ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_nonneg y, neg_abs_le y] : -|y| < π) h
      rw [sq_abs] at this
      nlinarith [sq_abs y, abs_nonneg y, pi_pos]
    nlinarith

theorem key2 {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have h0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => ha i
    have := ha j
    nlinarith

theorem bound (n : ℕ) (ξ : Fin n → ℝ) :
    |Real.sqrt (∑ i, ξ i ^ 2) * ∏ i, sinc (π * ξ i)| ≤ 1 := by
  set S := ∑ i, ξ i ^ 2 with hS
  set P := ∏ i, sinc (π * ξ i) ^ 2 with hP
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => sq_nonneg _
  have h1 : P * ∏ i, (1 + (π * ξ i) ^ 2 / 4) ≤ 1 := by
    rw [hP, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_one
    · intro i _
      positivity
    · intro i _
      rw [mul_comm]
      exact key1 _
  have h2 : 1 + ∑ i, (π * ξ i) ^ 2 / 4 ≤ ∏ i, (1 + (π * ξ i) ^ 2 / 4) :=
    key2 _ _ fun i => by positivity
  have h3 : ∑ i, (π * ξ i) ^ 2 / 4 = π ^ 2 / 4 * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h3] at h2
  have h4 : P * (1 + π ^ 2 / 4 * S) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 hP0).trans h1
  have hpi : (3 : ℝ) < π := pi_gt_three
  have h5 : S * P ≤ 1 := by nlinarith [mul_nonneg hS0 hP0]
  have hsq : (Real.sqrt S * ∏ i, sinc (π * ξ i)) ^ 2 = S * P := by
    rw [mul_pow, sq_sqrt hS0, hP, Finset.prod_pow]
  rw [← sq_le_one_iff_abs_le_one, hsq]
  exact h5

end OMA.P_mo_69833

open OMA.P_mo_69833 in
theorem OMA.solution : type_of% @OMA.S_mo_69833.main :=
  ⟨1, fun n ξ => bound n ξ⟩
