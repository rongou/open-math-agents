import OMAReductions.R_oeis_a059917_R1

theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := by
  intro n h6 h11
  have key : ∀ p : ℕ, 2 ≤ p → p < OMA.S_oeis_a059917.a n → p ∣ OMA.S_oeis_a059917.a n →
      ¬ (OMA.S_oeis_a059917.a n).Prime := by
    intro p hp hlt hd hpr
    rcases hpr.eq_one_or_self_of_dvd p hd with h | h <;> omega
  interval_cases n
  · exact key 257 (by norm_num) (by decide +kernel) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  · exact key 12289 (by norm_num) (by decide +kernel) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  · exact key 134382593 (by norm_num) (by decide +kernel)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  · exact key 59393 (by norm_num) (by decide +kernel) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  · exact key 790529 (by norm_num) (by decide +kernel) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
