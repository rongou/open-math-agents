import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2_H2_R1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2_H2_R1.H2 := by
  intro F P Q hF0 hFdeg hP hQ hPdeg hQdeg hPF hQF
  refine ⟨le_trans (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hPF hF0) hFdeg, ?_⟩
  obtain ⟨R, hFPR⟩ := hPF
  have hP0 : P ≠ 0 := hP.ne_zero
  have hR0 : R ≠ 0 := by
    intro hR
    apply hF0
    rw [hFPR, hR, mul_zero]
  have hF_mul : F.totalDegree = P.totalDegree + R.totalDegree := by
    rw [hFPR, MvPolynomial.totalDegree_mul_of_isDomain hP0 hR0]
  have hR_le : R.totalDegree ≤ 1 := by omega
  have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ
  have hQR_or : Q ∣ P ∨ Q ∣ R := hQ_prime.dvd_or_dvd (hFPR ▸ hQF)
  rcases hQR_or with hQP | hQR
  · obtain ⟨U, hPQU⟩ := hQP
    rcases hP.isUnit_or_isUnit hPQU with hQ_unit | hU_unit
    · exact False.elim (hQ.not_isUnit hQ_unit)
    · obtain ⟨u, rfl⟩ := hU_unit
      exact ⟨u, hPQU.symm⟩
  · have hQ_le_R := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hQR hR0
    omega
