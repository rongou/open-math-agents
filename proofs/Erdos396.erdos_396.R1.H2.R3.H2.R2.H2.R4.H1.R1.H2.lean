import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1

/-! A digit-sum proof that stripping trailing zeroes preserves the carry count. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1.H2 := by
  intro m p hm hp _ hcancel
  let : Fact p.Prime := ⟨hp⟩
  let e := padicValNat p m
  let u := m / p ^ e
  have hmul : p ^ e * u = m := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hm.ne' (by simpa [hz] using hmul.symm)
  have hg := padicValNat.eq_zero_of_not_dvd hcancel
  rw [padicValNat.div_of_dvd (Nat.gcd_dvd_left ..)] at hg
  have hle : e ≤ padicValNat p (m.gcd (Nat.centralBinom m)) := Nat.sub_eq_zero_iff_le.mp hg
  have hd := (padicValNat_dvd_iff_le (Nat.centralBinom_pos m).ne').mp
    (dvd_trans (pow_padicValNat_dvd (p := p) (n := m.gcd (Nat.centralBinom m)))
      (Nat.gcd_dvd_right ..))
  have digits (x : ℕ) (hx : 0 < x) :
      (p.digits (p ^ e * x)).sum = (p.digits x).sum := by
    simp [Nat.digits_base_pow_mul hp.one_lt hx]
  have ds : (p.digits m).sum = (p.digits u).sum := hmul ▸ digits u hu
  have dsum : (p.digits (m + m)).sum = (p.digits (u + u)).sum := by
    simpa only [Nat.mul_add, hmul] using digits (u + u) (by omega)
  have hshift : padicValNat p (Nat.centralBinom m) = padicValNat p (Nat.centralBinom u) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p - 1 by have := hp.one_lt; omega)
    simp only [Nat.centralBinom, two_mul, sub_one_mul_padicValNat_choose_eq_sub_sum_digits',
      ds, dsum]
  change e ≤ _
  apply (hle.trans hd).trans
  rw [hshift]
  apply le_of_eq
  simpa only [Nat.centralBinom, two_mul] using
    (padicValNat_choose' (p := p) (n := u) (k := u)
      (Nat.lt_succ_of_le (Nat.log_le_self p (u + u))))
