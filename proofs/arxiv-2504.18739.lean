import OMAStatements.S_arxiv_2504_18739

open OMA.S_arxiv_2504_18739

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_18739.main) := by
  intro h
  let e : Lattice 20 := Pi.single 0 1
  have he : coeff 20 ≤ 1 := le_trans (le_abs_self (coeff 20)) (by
    simpa [finiteNorm, sampled, radius, embed, e, Pi.single_apply, apply_ite,
      show max (2 : ℝ) (2 / (2 - 1)) - 1 = 1 by norm_num] using
      (((h 20 (by norm_num) 2 (by norm_num)).1 0 1 (by decide)).2).1.1.2 {0} {e} 1 1)
  have hc : coeff 20 = (3628800 : ℝ) / Real.pi ^ 10 := by
    norm_num [coeff, show (20 : ℝ) / 2 = (10 : ℕ) by norm_num, Real.Gamma_nat_eq_factorial,
      Real.rpow_natCast]
  have hp : Real.pi ^ 10 < (4 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by decide)
  rw [hc, div_le_iff₀ (pow_pos Real.pi_pos 10)] at he
  norm_num at hp
  linarith
