import OMAStatements.S_arxiv_2202_10607

open OMA.S_arxiv_2202_10607

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_10607.main := by
  intro J q δ hJq hJ hq hδ
  have key (z : ℂ) : (z - 1) * P J q δ z = z ^ (q + 1) - (1 + (δ : ℂ)) * z ^ J + δ := by
    rw [P, show Finset.Icc J q = Finset.Ico J (q + 1) from by ext; simp,
      Finset.sum_Ico_eq_sub _ (by omega : J ≤ q + 1)]
    linear_combination mul_geom_sum z (q + 1) - (1 + (δ : ℂ)) * mul_geom_sum z J
  set g : ℝ → ℝ := fun x => x ^ (q + 1) - (1 + δ) * x ^ J - δ
  have h1 : (1 : ℝ) ≤ 2 + δ := by linarith
  have hM : 0 < g (2 + δ) := by
    have := le_self_pow₀ h1 hJ.pos.ne'
    have h2 : (2 + δ) ^ J * (2 + δ) ≤ (2 + δ) ^ (q + 1) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ h1 (by omega)
    dsimp [g]; nlinarith
  have h0 : g 0 = -δ := by simp [g, hJ.pos.ne']
  obtain ⟨R, hRmem, hR0⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 + δ)
    (by fun_prop : Continuous g).continuousOn ⟨by linarith, hM.le⟩
  have hRpos : 0 < R := lt_of_le_of_ne hRmem.1 fun h => by rw [← h, h0] at hR0; linarith
  have hReq : R ^ (q + 1) = (1 + δ) * R ^ J + δ := by dsimp [g] at hR0; linarith
  have hbd (z : ℂ) (hz : P J q δ z = 0) : ‖z‖ ≤ R := by
    have hk := key z; rw [hz, mul_zero] at hk
    have hn : ‖z‖ ^ (q + 1) ≤ (1 + δ) * ‖z‖ ^ J + δ := by
      rw [← norm_pow, show z ^ (q + 1) = ((1 + δ : ℝ) : ℂ) * z ^ J - (δ : ℂ) by
        push_cast; linear_combination -hk]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hδ.le]
    by_contra! hlt
    have hqJ : q + 1 = (q + 1 - J) + J := by omega
    rw [hqJ, pow_add] at hn hReq
    have := pow_le_pow_left₀ hRpos.le hlt.le J
    have := pow_lt_pow_left₀ hlt hRpos.le (by omega : q + 1 - J ≠ 0)
    have := pow_pos hRpos J
    have : 1 + δ < R ^ (q + 1 - J) := by nlinarith
    nlinarith
  refine ⟨-R, by linarith, ?_, by simpa using hbd, fun ρ hρ hP => ?_⟩
  · have hk := key ((-R : ℝ) : ℂ)
    have hr : ((-R : ℝ) : ℂ) ^ (q + 1) - (1 + (δ : ℂ)) * ((-R : ℝ) : ℂ) ^ J + δ = 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hq.add_one.neg_pow, hJ.neg_pow]
      exact_mod_cast (by linarith : -(R ^ (q + 1)) - (1 + δ) * -(R ^ J) + δ = 0)
    rw [hr] at hk
    exact (mul_eq_zero.mp hk).resolve_left (by exact_mod_cast (by linarith : -R - 1 ≠ 0))
  · refine lt_of_le_of_ne (by simpa [Real.norm_of_nonneg hρ.le] using hbd _ hP) fun he => ?_
    rw [neg_neg] at he
    have hk := key (ρ : ℂ); rw [hP, mul_zero, he] at hk
    have : R ^ (q + 1) - (1 + δ) * R ^ J + δ = 0 := by exact_mod_cast hk.symm
    linarith
