import OMAReductions.R_oeis_a151750_R1

theorem OMA.solution : OMA.R_oeis_a151750_R1.H1 := by
  intro p n hp
  have := Fact.mk hp
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hp.ne_one]
  have h : (2*n).choose n % p = _ % p := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
  rw [Nat.digits_def' hp.one_lt hn, List.forall_mem_cons, ← (ih _ (Nat.div_lt_self hn hp.one_lt)).trans Iff.rfl, Nat.dvd_iff_mod_eq_zero, h, ← Nat.dvd_iff_mod_eq_zero, hp.dvd_mul]
  have := Nat.mod_lt n hp.pos
  have e := (Nat.mod_add_div n p).symm
  generalize n % p = r, n / p = q at *
  subst e
  rcases lt_or_ge (2*r) p with h2 | h2
  · rw [show 2*(r+p*q) = 2*r + p*(2*q) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt h2]
    simp [h2, hp.coprime_iff_not_dvd.1 (hp.coprime_choose_of_lt (a := r) h2 (by omega))]
  · rw [show 2*(r+p*q) = (2*r-p) + p*(2*q+1) by zify [h2]; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp [not_lt.2 h2]
