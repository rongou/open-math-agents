import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R2

-- Olivier's theorem: `n * f n ≤ 2 * (f (n / 2) + ... + f (n - 1))`, and the right side tends to 0
-- (the same estimate as in the first merged proof).
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2.H2 := fun f p a s => by
  have t := s.hasSum.tendsto_sum_nat
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (p n)) (fun n => ?_)
    (by simpa using (t.sub (t.comp (Nat.tendsto_div_const_atTop two_ne_zero))).const_mul 2)
  have h := (Finset.Ico (n / 2) n).card_nsmul_le_sum f (f n) fun i j => a (Finset.mem_Ico.1 j).2.le
  have : (n : ℝ) ≤ 2 * (n - n / 2 : ℕ) := by exact_mod_cast (by omega)
  simp [Finset.sum_Ico_eq_sub f (n.div_le_self 2)] at h ⊢
  nlinarith [p n]
