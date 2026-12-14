import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Proof of `OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R2.H1`

Proves that for every unitary perfect number `n`, `1 + 2 ^ v₂(n)` divides `n / 2 ^ v₂(n)`,
and every prime factor of `1 + 2 ^ v₂(n)` is an odd prime factor of `n`.
-/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro n hn
  have hnpos : 0 < n := hn.2
  have ha_pos : 0 < n.factorization 2 := by
    by_contra h0
    have hlt : n.factorization 2 < 5 := by omega
    rcases small_two_exponent hn hlt with rfl | rfl | rfl
    · exact h0 (Nat.prime_two.factorization_pos_of_dvd (by norm_num) (by norm_num))
    · exact h0 (Nat.prime_two.factorization_pos_of_dvd (by norm_num) (by norm_num))
    · exact h0 (Nat.prime_two.factorization_pos_of_dvd (by norm_num) (by norm_num))
  have h2_mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact ha_pos.ne'
  have hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← sum_udiv_eq_prod hnpos.ne']
    exact (sum_udiv_of_isUnitaryPerfect hn).2
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2_mem] at hsum
  have hpow_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hdiv_mul : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      (2 * 2 ^ n.factorization 2) * (n / 2 ^ n.factorization 2) := by
    rw [hsum, Nat.mul_assoc, Nat.mul_div_cancel' hpow_dvd]
  have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ha_pos.ne'
    omega
  have hcop2 : Nat.Coprime (1 + 2 ^ n.factorization 2) 2 :=
    Nat.prime_two.coprime_iff_not_dvd.mpr hodd |>.symm
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 * 2 ^ n.factorization 2) :=
    hcop2.mul_right (hcop2.pow_right _)
  have hdvd_div : 1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 := by
    refine hcop.dvd_of_dvd_mul_left ?_
    exact ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), hdiv_mul.symm⟩
  refine ⟨hdvd_div, fun r hr hrdvd => ?_⟩
  have hr_ne2 : r ≠ 2 := by
    rintro rfl
    exact hodd hrdvd
  have hr_n : r ∣ n := dvd_trans (dvd_trans hrdvd hdvd_div) (Nat.div_dvd_of_dvd hpow_dvd)
  exact Finset.mem_erase.mpr ⟨hr_ne2, Nat.mem_primeFactors.mpr ⟨hr, hr_n, hnpos.ne'⟩⟩
