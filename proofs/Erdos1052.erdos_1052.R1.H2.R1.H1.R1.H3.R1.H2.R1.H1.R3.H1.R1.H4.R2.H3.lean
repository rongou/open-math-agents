import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R2.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R2.H3
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hv : padicValNat 2 (2 ^ k * m) = k := by
    rw [padicValNat.mul (pow_ne_zero _ two_ne_zero) hm.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
  refine ⟨m, hm, ?_, by rw [hv]⟩
  by_contra hlt
  push_neg at hlt
  have hm1 : m = 1 := by
    obtain ⟨r, hr⟩ := hm
    omega
  subst hm1
  rw [mul_one] at hn
  obtain ⟨hsum, hpos⟩ := hn
  have hsub : Erdos1052.properUnitaryDivisors (2 ^ k) ⊆ {1} := by
    intro d hd
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd
    obtain ⟨⟨_, hdlt⟩, hdvd, hcop⟩ := hd
    obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rw [Finset.mem_singleton]
    by_contra hj1
    have hj : j ≠ 0 := by
      rintro rfl
      exact hj1 (pow_zero 2)
    have hjk' : j ≠ k := by
      rintro rfl
      exact lt_irrefl _ hdlt
    rw [Nat.pow_div hjk (by norm_num)] at hcop
    have h1 : 2 ∣ 2 ^ j := dvd_pow_self 2 hj
    have h2 : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
    have h3 := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime.gcd_eq_one hcop] at h3
    omega
  have hle : (∑ i ∈ Erdos1052.properUnitaryDivisors (2 ^ k), i) ≤ ∑ i ∈ ({1} : Finset ℕ), i :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_singleton, hsum] at hle
  have hk : k = 0 := by
    by_contra hk
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  subst hk
  revert hsum
  decide
