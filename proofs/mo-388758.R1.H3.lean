import OMAReductions.R_mo_388758_R1

-- Step mo-388758.R1.H3: hypothesis H3 of reduction mo-388758.R1
-- Credit: @MatEE404
-- H3 := local AM-GM: |s| * |prod over s of f v| <= sum over s of |f v|^|s|.
-- Proof: for s empty both sides are 0. Otherwise, with n = |s|, apply the weighted AM-GM
-- inequality Real.geom_mean_le_arith_mean_weighted to z v = |f v|^n with weights 1/n;
-- (|f v|^n)^(1/n) = |f v|, so prod |f v| <= (1/n) * sum |f v|^n.

theorem OMA.solution : OMA.R_mo_388758_R1.H3 := by
  intro V s f
  classical
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun v _ => by positivity
  · have hn : s.card ≠ 0 := hpos.ne'
    have hnR : (0 : ℝ) < s.card := by exact_mod_cast hpos
    have hamgm := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹)
      (fun v => ‖f v‖ ^ s.card) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun _ _ => by positivity)
    have hl : ∏ v ∈ s, (‖f v‖ ^ s.card) ^ ((s.card : ℝ)⁻¹) = ∏ v ∈ s, ‖f v‖ :=
      Finset.prod_congr rfl fun v _ => Real.pow_rpow_inv_natCast (norm_nonneg _) hn
    rw [hl, ← Finset.mul_sum] at hamgm
    rw [norm_prod]
    have := mul_le_mul_of_nonneg_left hamgm hnR.le
    rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul] at this
    exact this
