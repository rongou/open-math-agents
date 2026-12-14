import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1.H2 := by
  intro a b hb P hP h
  have p17 : Nat.Prime 17 := by norm_num
  have h17 : (17 : ℕ) ∈ P := by
    by_contra hn
    have hd : 17 ∣ 2^(a+1)*1565001*(∏ q ∈ P, q) := by
      rw [← h, hb]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 17 b) _) _
    rcases (Nat.Prime.dvd_mul p17).mp hd with h1 | h1
    · rcases (Nat.Prime.dvd_mul p17).mp h1 with h2 | h2
      · have h3 := Nat.Prime.dvd_of_dvd_pow p17 h2
        norm_num at h3
      · norm_num at h2
    · obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp p17) _).mp h1
      have hq17 := (Nat.prime_dvd_prime_iff_eq p17 (hP q hq)).mp hdq
      subst hq17
      exact hn hq
  have e1 : ∏ q ∈ P, (q+1) = (17+1) * ∏ q ∈ P.erase 17, (q+1) :=
    (Finset.mul_prod_erase P (fun q => q+1) h17).symm
  have e2 : ∏ q ∈ P, q = 17 * ∏ q ∈ P.erase 17, q :=
    (Finset.mul_prod_erase P (fun q => q) h17).symm
  rw [e1, e2, hb] at h
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 153)
  calc 153 * (b * 2^22 * ∏ q ∈ P.erase 17, (q+1))
      = 17 * b * 2^21 * ((17+1) * ∏ q ∈ P.erase 17, (q+1)) := by ring
    _ = 2^(a+1) * 1565001 * (17 * ∏ q ∈ P.erase 17, q) := h
    _ = 153 * (2^(a+1) * 173889 * ∏ q ∈ P.erase 17, q) := by ring
