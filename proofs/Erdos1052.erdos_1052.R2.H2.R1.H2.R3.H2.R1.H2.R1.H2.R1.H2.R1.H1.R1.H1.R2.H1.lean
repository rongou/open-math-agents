import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro x B r m hx hm ho hB he hr
  have hpos : 0 < B := by
    by_contra! h
    simp [show B = 0 by omega] at he
  have chain (A : ℕ) (hBA : B ∣ A) (hAN : A ∣ x ^ m + 1)
      (hlt : A < x ^ m + 1) : B = A := by
    obtain ⟨s, hs⟩ := hBA
    obtain ⟨t, ht⟩ := hAN
    have prod : r = s * t := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [he, ht, hs, Nat.mul_assoc]
    rcases hr.eq_one_or_self_of_dvd s ⟨t, prod⟩ with h | h
    · simpa [h] using hs.symm
    · rw [h, he] at hs
      omega
  have mono : StrictMono (fun n : ℕ => x ^ n) := pow_right_strictMono₀ (by omega : 1 < x)
  have base : B = x + 1 := by
    apply chain _ hB
    · simpa using ho.nat_add_dvd_pow_add_pow x 1
    · have h := mono (show 1 < m by omega)
      simpa using h
  refine ⟨base, Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩⟩
  rintro d hd hdm ⟨k, hk⟩
  have oddprod : Odd (d * k) := hk ▸ ho
  obtain ⟨od, ok⟩ := Nat.odd_mul.mp oddprod
  have eq := chain (x ^ d + 1)
    (by rw [base]; simpa using od.nat_add_dvd_pow_add_pow x 1)
    (by rw [hk, pow_mul]; simpa using ok.nat_add_dvd_pow_add_pow (x ^ d) 1)
    (by simpa using mono hdm)
  have h := mono (show 1 < d by omega)
  simp only [pow_one] at h
  omega
