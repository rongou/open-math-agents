import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1

-- After removing a prime power, record distinct digit boundaries across
-- which doubling the cofactor produces a carry.
def H1 : Prop :=
  ∀ L : ℕ, ∃ a : ℕ, ∀ i < L, ∀ p e m : ℕ, p.Prime → Odd p →
    a + 1 + i = p ^ e * m →
    ∃ S : Finset ℕ, e ≤ S.card ∧ ∀ j ∈ S, p ^ j ≤ 2 * (m % p ^ j)

-- Multiplication by a prime power shifts all the certified carries.
def H2 : Prop :=
  ∀ p e m : ℕ, p.Prime → ∀ S : Finset ℕ,
    (∀ j ∈ S, p ^ j ≤ 2 * (m % p ^ j)) →
    p ^ S.card ∣ (p ^ e * m).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2.H2 := by
  intro windows carries L
  obtain ⟨a, ha⟩ := windows L
  refine ⟨a, ?_⟩
  intro i hi d hd hdn
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p e hp hpe
  by_cases he : e = 0
  · simp [he]
  have hpd := (dvd_pow_self p he).trans hpe
  have hodd : Odd p := by
    rw [Nat.odd_iff] at hd ⊢
    by_contra h
    have ht : 2 ∣ p := by omega
    have := Nat.mod_eq_zero_of_dvd (ht.trans hpd)
    omega
  obtain ⟨m, hm⟩ := hpe.trans hdn
  obtain ⟨S, hcard, hS⟩ := ha i hi p e m hp hodd hm
  rw [hm]
  exact (pow_dvd_pow p hcard).trans (carries p e m hp S hS)

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1
