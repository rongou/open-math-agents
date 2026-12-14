import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1

/-!
# Step `oeis-a014197.R1.H1.R1.H2.R1.H3`

When `8 ∣ x`, `5 ∣ x`, `11 ∣ x`, and `11² ∤ x`, taking `y = 10 * (x / 11)` gives
`φ(y) = 10 * φ(x / 11) = φ(x)` with `y ≠ x`.
-/

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H3 := by
  intro x hx hd h8 hP h5 h11 h121
  clear hd hP
  obtain ⟨w, rfl⟩ := h11
  have hw : 0 < w := by omega
  have h11w : ¬ 11 ∣ w := fun h => by
    obtain ⟨k, rfl⟩ := h
    exact h121 ⟨k, by ring⟩
  have h2w : 2 ∣ w := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 2 11)).mp
    (dvd_trans (by norm_num : 2 ∣ 8) h8)
  have h5w : 5 ∣ w := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 5 11)).mp h5
  refine ⟨10 * w, by omega, by omega, ?_⟩
  have hsub : (10 : ℕ).primeFactors ⊆ w.primeFactors := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ 2 * 5 := Nat.dvd_of_mem_primeFactors hp
    rcases hpp.dvd_mul.mp hpd with h | h
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h
      subst hp2
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2w, by omega⟩
    · have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_five).mp h
      subst hp5
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5w, by omega⟩
  rw [OMA.R_oeis_a014197_R1_H1_R1_H2_R1.tot_mul_sub 10 w (by norm_num) (by omega) hsub,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) h11w]
