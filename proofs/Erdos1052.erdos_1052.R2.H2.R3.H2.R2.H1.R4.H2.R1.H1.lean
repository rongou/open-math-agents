import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R1.H1 := by
  intro c a S hc ha hS
  intro b u heq hval
  have hodd : ∀ p ∈ S, p.Prime ∧ Odd p := by
    intro p hp
    obtain ⟨hpp, hpd⟩ := hS p hp
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpd
      exact hpd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    exact ⟨hpp, hpp.odd_of_ne_two hp2⟩
  constructor
  · have hle : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp, hpo⟩ := hodd p hp
      have h2 : 2 ∣ 1 + p := by
        obtain ⟨k, hk⟩ := hpo
        exact ⟨k + 1, by omega⟩
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2
    omega
  · intro p hp
    obtain ⟨hpp, hpo⟩ := hodd p hp
    have hdvd : p ∣ u * ∏ q ∈ S, (1 + q) := by
      rw [heq]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
    rcases (Nat.Prime.prime hpp).dvd_or_dvd hdvd with h | h
    · exact Or.inl h
    · right
      obtain ⟨q, hq, hpq⟩ := ((Nat.Prime.prime hpp).dvd_finsetProd_iff _).mp h
      refine ⟨q, hq, ?_, ?_⟩
      · intro hqp
        rw [hqp] at hpq
        obtain ⟨k, hk⟩ := hpq
        have h2 := hpp.two_le
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · interval_cases k <;> omega
        · nlinarith
      · apply Nat.dvd_ordCompl_of_dvd_not_dvd hpq
        intro h2
        obtain ⟨k, hk⟩ := hpo
        omega
