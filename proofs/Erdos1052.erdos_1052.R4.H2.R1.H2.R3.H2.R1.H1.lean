import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1

private lemma oddPowerFactor (q : ℕ) (hq : Odd q) (k : ℕ) :
    ∃ t : ℕ, 1 + q ^ (2 * k + 1) = (1 + q) * (2 * t + 1) := by
  obtain ⟨s, hs⟩ := hq
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + s * q ^ (2 * k + 1), ?_⟩
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    calc
      _ = (1 + q ^ (2 * k + 1)) + (1 + q) * (2 * s) * q ^ (2 * k + 1) := by
        rw [hs]
        ring
      _ = _ := by rw [ht]; ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1.H1 := by
  intro n q hn hq hodd he hoe
  obtain ⟨k, hk⟩ := hoe
  obtain ⟨t, ht⟩ := oddPowerFactor q hodd k
  rw [← hk] at ht
  have hquot : (1 + q ^ n.factorization q) / (1 + q) = 2 * t + 1 := by
    rw [ht, Nat.mul_div_cancel_left _ (by omega)]
  rw [hquot]
  have hq2 := (Nat.mem_primeFactors.mp hq).1.one_lt
  have hlt : q < q ^ n.factorization q := by
    simpa using (Nat.pow_lt_pow_right hq2 (show 1 < n.factorization q by omega))
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
    omega
  have hp := Nat.minFac_prime (show 2 * t + 1 ≠ 1 by omega)
  have hd := Nat.minFac_dvd (2 * t + 1)
  have hp2 : (2 * t + 1).minFac ≠ 2 := by
    intro h
    rw [h] at hd
    omega
  have hprod : (2 * t + 1).minFac ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ hq)
    rw [ht]
    exact dvd_mul_of_dvd_right hd _
  exact Nat.mem_primeFactors.mpr ⟨hp,
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left hprod,
    hn.2.ne'⟩
