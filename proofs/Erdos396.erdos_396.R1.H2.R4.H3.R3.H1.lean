import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3.H1 := by
  intro L t hL hLt ht p hp hpL
  have hterm (i : ℕ) (hi : 0 < i) (hiL : i ≤ L) :
      (t - i).factorization p ≤ i.factorization p := by
    by_contra! h
    let q := p ^ (i.factorization p + 1)
    have hsub : q ∣ t - i :=
      (hp.pow_dvd_iff_le_factorization (by omega : t - i ≠ 0)).2 h
    have hqt : q ∣ t := by
      by_cases hpi : p ∣ i
      · have hple := (Nat.le_of_dvd hi hpi).trans hiL
        have hpow := (hp.pow_dvd_iff_le_factorization hi.ne').2 (le_refl (i.factorization p))
        apply Dvd.dvd.trans _ ht
        rw [two_mul]
        exact (mul_dvd_mul (hpow.trans (Nat.dvd_factorial hi hiL))
          (Nat.dvd_factorial hp.pos hple)).trans (Nat.factorial_mul_factorial_dvd_factorial_add L L)
      · have hz := Nat.factorization_eq_zero_of_not_dvd hpi
        simpa [q, hz] using (Nat.dvd_factorial hp.pos hpL).trans ht
    have hqi : q ∣ i := by
      simpa [show t - (t - i) = i by omega] using Nat.dvd_sub hqt hsub
    have := (hp.pow_dvd_iff_le_factorization hi.ne').1 hqi
    omega
  have hblock (k : ℕ) (hk : k ≤ L) :
      ((t - 1).descFactorial k).factorization p ≤ k.factorial.factorization p := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd : (t - 1).descFactorial k ≠ 0 := by
        rw [ne_eq, Nat.descFactorial_eq_zero_iff_lt]
        omega
      rw [Nat.descFactorial_succ, Nat.factorial_succ,
        Nat.factorization_mul (by omega) hd,
        Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
      change (t - 1 - k).factorization p + _ ≤ (k + 1).factorization p + _
      rw [show t - 1 - k = t - (k + 1) by omega]
      exact Nat.add_le_add (hterm _ (by omega) hk) (ih (by omega))
  have hc := Nat.succ_dvd_centralBinom (t - 1)
  rw [show t - 1 + 1 = t by omega] at hc
  exact (hblock L le_rfl).trans ((Nat.factorization_le_iff_dvd
    (Nat.factorial_ne_zero L) (Nat.centralBinom_ne_zero _)).2
    ((Nat.factorial_dvd_factorial (by omega : L ≤ 2 * L)).trans (ht.trans hc)) p)
