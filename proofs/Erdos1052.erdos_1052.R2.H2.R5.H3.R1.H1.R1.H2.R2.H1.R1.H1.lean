import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R5.H3.R1.H1.R1.H2.R2.H1.R1.H1: each q in S with 3 dividing 1+q gives a factor 3 of the left side, and the right side has 3-adic valuation at most v_3(c)+1
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H1_R1.H1 := by
  intro c hc hsq a S
  intro b u ha hcard hsub hS heq h4
  have hc0 : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, F = S.filter (fun q => 3 ∣ 1 + q) := ⟨_, rfl⟩
  rw [← hF]
  have h1 : 3 ^ F.card ∣ ∏ q ∈ S, (1 + q) := by
    rw [← Finset.prod_const]
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ ?_) (Finset.prod_dvd_prod_of_subset _ _ _ (by rw [hF]; exact Finset.filter_subset _ S))
    intro q hq
    rw [hF] at hq
    exact (Finset.mem_filter.1 hq).2
  have h2 : 3 ^ F.card ∣ (2 * 2 ^ a) * (c * ∏ p ∈ S, p) := by
    have h3 : (2 * 2 ^ a) * (c * ∏ p ∈ S, p) = u * ∏ q ∈ S, (1 + q) := by
      rw [heq]
      show (2 * 2 ^ a) * (c * ∏ p ∈ S, p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p
      ring
    rw [h3]
    exact Dvd.dvd.mul_left h1 u
  have hcop : Nat.Coprime (3 ^ F.card) (2 * 2 ^ a) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · norm_num
    · exact Nat.Coprime.pow_right a (by norm_num)
  have h4' : 3 ^ F.card ∣ c * ∏ p ∈ S, p := hcop.dvd_of_dvd_mul_left h2
  have h5 : 3 ^ F.card ∣ c * 3 := by
    by_cases h3S : 3 ∈ S
    · have hsplit : 3 * ∏ p ∈ S.erase 3, p = ∏ p ∈ S, p := Finset.mul_prod_erase S (fun p => p) h3S
      have hcop2 : Nat.Coprime (3 ^ F.card) (∏ p ∈ S.erase 3, p) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.prod_right
        intro p hp
        have hp' := Finset.mem_erase.1 hp
        exact (Nat.coprime_primes Nat.prime_three (hS p hp'.2).1).2 (Ne.symm hp'.1)
      have h6 : 3 ^ F.card ∣ (c * 3) * ∏ p ∈ S.erase 3, p := by
        have h7 : (c * 3) * ∏ p ∈ S.erase 3, p = c * ∏ p ∈ S, p := by
          rw [← hsplit]
          ring
        rw [h7]
        exact h4'
      exact hcop2.dvd_of_dvd_mul_right h6
    · have hcop2 : Nat.Coprime (3 ^ F.card) (∏ p ∈ S, p) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.prod_right
        intro p hp
        exact (Nat.coprime_primes Nat.prime_three (hS p hp).1).2 (fun h => h3S (h ▸ hp))
      exact Dvd.dvd.mul_right (hcop2.dvd_of_dvd_mul_right h4') 3
  have h8 : F.card ≤ (c * 3).factorization 3 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (Nat.mul_ne_zero hc0 (by norm_num))).1 h5
  have h9 : (c * 3).factorization 3 = c.factorization 3 + 1 := by
    rw [Nat.factorization_mul hc0 (by norm_num), Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_three]
  omega
