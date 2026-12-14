import OMAReductions.R_oeis_a397789_R1

namespace OMA.P_oeis_a397789_R1_H1

theorem main_proof : OMA.R_oeis_a397789_R1.H1 := by
  intro p₁ p₂ hp₁ hp₂ hlt hcons
  have hp1_le : 2 ≤ p₁ := hp₁.two_le
  by_cases hp1_2 : p₁ = 2
  · left
    refine ⟨hp1_2, ?_⟩
    subst hp1_2
    by_contra hne
    have hgt : 3 < p₂ := by omega
    exact hcons ⟨3, Nat.prime_three, by omega, hgt⟩
  · right
    have h1_odd : p₁ % 2 = 1 := by
      by_contra hev
      have hd : 2 ∣ p₁ := by omega
      rcases hp₁.eq_one_or_self_of_dvd 2 hd with h | h
      · omega
      · exact hp1_2 h.symm
    have h2_odd : p₂ % 2 = 1 := by
      by_contra hev
      have hd : 2 ∣ p₂ := by omega
      rcases hp₂.eq_one_or_self_of_dvd 2 hd with h | h
      · omega
      · omega
    refine ⟨h1_odd, (p₂ - p₁) / 2, by omega, by omega⟩

end OMA.P_oeis_a397789_R1_H1

theorem OMA.solution : OMA.R_oeis_a397789_R1.H1 :=
  OMA.P_oeis_a397789_R1_H1.main_proof
