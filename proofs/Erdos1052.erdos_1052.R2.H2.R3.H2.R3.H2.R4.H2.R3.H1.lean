import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R3.H1 := by
  intro c a S hc ha hS b u heq hval
  have hodd : ∀ p ∈ S, p ≠ 2 := by
    intro p hp h
    apply (hS p hp).2
    rw [h]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  refine ⟨?_, ?_⟩
  · have h1 : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro p hp
      have hpr := (hS p hp).1
      have hpo : Odd p := hpr.eq_two_or_odd'.resolve_left (hodd p hp)
      have h2 : 2 ∣ 1 + p := by
        rcases hpo with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 h2
    omega
  · intro p hp
    have hpr := (hS p hp).1
    have hdvd : p ∣ u * ∏ q ∈ S, (1 + q) := by
      rw [heq]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) _
    rcases (Nat.Prime.dvd_mul hpr).1 hdvd with h | h
    · exact Or.inl h
    · right
      obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finsetProd_iff _).1 h
      refine ⟨q, hq, ?_, ?_⟩
      · intro hqp
        rw [hqp, add_comm] at hpq
        have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 hpq
        exact hpr.not_dvd_one h1
      · have hcop : Nat.Coprime p (2 ^ (1 + q).factorization 2) := by
          apply Nat.Coprime.pow_right
          exact (Nat.coprime_primes hpr Nat.prime_two).2 (hodd p hp)
        have hpq' := hpq
        rw [← Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2] at hpq'
        exact hcop.dvd_of_dvd_mul_left hpq'
