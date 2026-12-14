import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R2.H3.R3
-- Credit: @ProprietorIvan
-- H1 := ∀ k n p : ℕ, p.Prime → k < n → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1 →     ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R3.H1 := by
  intro k n p hp hkn hpk hdiv
  have := Fact.mk hp
  have key : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hb : i + 1 ≠ 0 := by omega
    have ha : n - i ≠ 0 := by omega
    have hlt : padicValNat p (i + 1) < k + 1 := by
      have h1 : p ^ padicValNat p (i + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      by_contra hcon
      rw [not_lt] at hcon
      have h2 : p ^ (k + 1) ≤ p ^ padicValNat p (i + 1) := Nat.pow_le_pow_right hp.pos hcon
      have h3 : k + 1 < p ^ (k + 1) :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le _)
      omega
    have hdvd_e : p ^ padicValNat p (i + 1) ∣ n - i := by
      have h1 : p ^ padicValNat p (i + 1) ∣ n + 1 := (pow_dvd_pow p hlt.le).trans hdiv
      have h2 := Nat.dvd_sub h1 (pow_padicValNat_dvd (p := p) (n := i + 1))
      rwa [show n + 1 - (i + 1) = n - i by omega] at h2
    have hndvd : ¬ p ^ (padicValNat p (i + 1) + 1) ∣ n - i := by
      intro h
      have h1 : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 := (pow_dvd_pow p hlt).trans hdiv
      have h2 := Nat.dvd_sub h1 h
      rw [show n + 1 - (n - i) = i + 1 by omega, padicValNat_dvd_iff_le hb] at h2
      omega
    rw [padicValNat_dvd_iff_le ha] at hdvd_e hndvd
    omega
  rw [Finset.sum_congr rfl key]
  have hfact : ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
        padicValNat.mul (by omega) (Nat.factorial_ne_zero m)]
      omega
  rw [hfact]
  have h := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
  calc padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
        Nat.le_mul_of_pos_left _ (by have := hp.two_le; omega)
    _ = k + 1 - (p.digits (k + 1)).sum := h
    _ ≤ k + 1 := Nat.sub_le _ _

