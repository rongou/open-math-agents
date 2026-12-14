import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R2.H1 := by
  intro p q e hp hp2 hq he hs hw
  have hpgt : 2 < p := by have := hp.two_le; omega
  have hw' := (ZMod.natCast_eq_zero_iff _ _).2 hw
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos), Nat.cast_pow, Nat.cast_one,
    sub_eq_zero] at hw'
  have hqp : (q : ZMod (p ^ 2)) ^ p = q := by
    calc
      _ = (q : ZMod (p ^ 2)) ^ ((p - 1) + 1) :=
        congrArg (fun n : ℕ => (q : ZMod (p ^ 2)) ^ n) (by omega)
      _ = _ := by rw [pow_succ (q : ZMod (p ^ 2)) (p - 1), hw', one_mul]
  have hsub : (p : ℤ) ∣ (q : ℤ) ^ e - (-1) := by
    simpa using (show (p : ℤ) ∣ ((q ^ e + 1 : ℕ) : ℤ) by exact_mod_cast hs)
  have hgeom := dvd_geom_sum₂_self hsub
  have hlift := mul_dvd_mul hgeom hsub
  rw [geom_sum₂_mul] at hlift
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (show ((p ^ 2 : ℕ) : ℤ) ∣ ((q : ℤ) ^ e) ^ p - (-1) ^ p by
      simpa [pow_two] using hlift)
  rw [(hp.odd_of_ne_two hp2).neg_one_pow] at hcast
  push_cast at hcast
  have hneg : (q : ZMod (p ^ 2)) ^ e = -1 := by
    rw [pow_right_comm, hqp] at hcast
    linear_combination hcast
  let t := orderOf (q : ZMod (p ^ 2))
  have ht : t ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hw'
  have hdouble : t ∣ 2 * e := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [mul_comm, pow_mul, hneg]; norm_num)
  have hne : ¬ t ∣ e := by
    intro h
    have hh := orderOf_dvd_iff_pow_eq_one.mp (show orderOf (q : ZMod (p ^ 2)) ∣ e from h)
    have hz : ((2 : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; linear_combination hneg - hh
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).1 hz)
    nlinarith
  have hte : Even t := by
    by_contra hc
    have hc' := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hc)
    exact hne (hc'.dvd_of_dvd_mul_left hdouble)
  obtain ⟨d, hd⟩ := hte
  have htd : t = 2 * d := by omega
  rw [htd] at hdouble ht hne
  have hde : d ∣ e := Nat.dvd_of_mul_dvd_mul_left (by decide) hdouble
  obtain ⟨k, hk⟩ := hde
  have hodd : Odd k := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨j, hj⟩
    exact hne ⟨j, by rw [hk, hj]; ring⟩
  have hdpos : 0 < d := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hk; omega
  refine ⟨d, ⟨k, hk⟩, by simpa [hk, hdpos.ne'] using hodd, ht, ?_⟩
  obtain ⟨j, hj⟩ := hodd
  have hperiod : (q : ZMod (p ^ 2)) ^ (2 * d) = 1 := htd ▸ pow_orderOf_eq_one _
  rw [show e = (2 * d) * j + d by rw [hk, hj]; ring, pow_add, pow_mul,
    hperiod, one_pow, one_mul] at hneg
  apply (ZMod.natCast_eq_zero_iff _ _).1
  push_cast
  rw [hneg, neg_add_cancel]
