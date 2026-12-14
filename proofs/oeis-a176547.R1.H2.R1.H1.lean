import OMAReductions.R_oeis_a176547_R1_H2_R1

private lemma two_pow_sub_one_dvd {d k : ℕ} : (2 ^ d - 1) ∣ (2 ^ (d * k) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ (d * k) := Nat.one_le_pow _ _ (by decide)
    have h3 : 1 ≤ 2 ^ d * 2 ^ (d * k) := Nat.mul_pos h1 h2
    have heq : 2 ^ (d * (k + 1)) - 1 = 2 ^ d * (2 ^ (d * k) - 1) + (2 ^ d - 1) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm (2 ^ (d * k)) (2 ^ d)]
      zify [h1, h2, h3]
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)

theorem OMA.solution : OMA.R_oeis_a176547_R1_H2_R1.H1 := by
  intro p hmod hnotp hmprime
  by_cases hp1 : p = 1
  · subst hp1
    exact Nat.not_prime_one (by simpa [mersenne] using hmprime)
  · have hp2 : 2 ≤ p := by omega
    let d := p.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ p := Nat.minFac_dvd p
    have hd2 : 2 ≤ d := hd_prime.two_le
    have hd_lt : d < p := by
      have hle : d ≤ p := Nat.le_of_dvd (by omega) hd_dvd
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exact (hnotp (heq ▸ hd_prime)).elim
    have hmdvd : mersenne d ∣ mersenne p := by
      obtain ⟨k, hk⟩ := hd_dvd
      unfold mersenne
      rw [hk]
      exact two_pow_sub_one_dvd
    have hgt1 : 1 < mersenne d := by
      unfold mersenne
      have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd2
      omega
    have hlt_mp : mersenne d < mersenne p := by
      unfold mersenne
      have : 2 ^ d < 2 ^ p := Nat.pow_lt_pow_right (by decide) hd_lt
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    rcases hmprime.eq_one_or_self_of_dvd (mersenne d) hmdvd with h1 | hself <;> omega
