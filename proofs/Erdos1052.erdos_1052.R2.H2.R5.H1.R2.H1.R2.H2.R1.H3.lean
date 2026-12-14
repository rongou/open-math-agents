import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2_H2_R1.H3 := by
  classical
  intro d e c B S hS hd hB h8
  by_cases hc : c = 0
  · subst hc; simp
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h8 (dvd_zero 8)
  have hsplit : (∏ r ∈ S, r) =
      (∏ r ∈ S.filter (fun r => r ∣ d), r) * (∏ r ∈ S.filter (fun r => ¬ r ∣ d), r) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun r => r ∣ d) (fun r => r)).symm
  have hcop : Nat.Coprime d (∏ r ∈ S.filter (fun r => ¬ r ∣ d), r) := by
    refine Nat.Coprime.prod_right fun r hr => ?_
    rw [Finset.mem_filter] at hr
    exact ((hS r hr.1).coprime_iff_not_dvd.mpr hr.2).symm
  have hd1 : d ∣ (2 ^ e * c) * ∏ r ∈ S.filter (fun r => r ∣ d), r := by
    rw [hsplit, ← mul_assoc] at hd
    exact hcop.dvd_of_dvd_mul_right hd
  have hsub : S.filter (fun r => r ∣ d) ⊆ Finset.Ico 1 (B + 1) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_Ico]
    exact ⟨(hS r hr.1).one_le, Nat.lt_succ_of_le (hB r hr.1 hr.2)⟩
  have hprod_dvd : (∏ r ∈ S.filter (fun r => r ∣ d), r) ∣ B.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial B]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hd2 : d ∣ 2 ^ e * (c * B.factorial) := by
    have := dvd_trans hd1 (mul_dvd_mul_left (2 ^ e * c) hprod_dvd)
    simpa [mul_assoc] using this
  have htarget0 : 4 * c * B.factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hc) (Nat.factorial_ne_zero B)
  have hsrc0 : 2 ^ e * (c * B.factorial) ≠ 0 :=
    mul_ne_zero (by positivity) (mul_ne_zero hc (Nat.factorial_ne_zero B))
  rw [← Nat.factorization_le_iff_dvd hd0 htarget0]
  intro p
  by_cases hp : p = 2
  · subst hp
    have hv : d.factorization 2 ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ d.factorization 2 := by omega
      have h23 : 2 ^ 3 ∣ d := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd0).mpr h3
      exact h8 (by simpa using h23)
    have h4 : (4 : ℕ).factorization 2 = 2 := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, Nat.Prime.factorization_pow Nat.prime_two]
      simp
    rw [Nat.factorization_mul (mul_ne_zero (by norm_num) hc) (Nat.factorial_ne_zero B),
      Nat.factorization_mul (by norm_num) hc]
    simp only [Finsupp.add_apply, h4]
    omega
  · have hle := (Nat.factorization_le_iff_dvd hd0 hsrc0).mpr hd2 p
    rw [Nat.factorization_mul (by positivity) (mul_ne_zero hc (Nat.factorial_ne_zero B)),
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_mul hc (Nat.factorial_ne_zero B)] at hle
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hp), zero_add] at hle
    rw [Nat.factorization_mul (mul_ne_zero (by norm_num) hc) (Nat.factorial_ne_zero B),
      Nat.factorization_mul (by norm_num) hc]
    simp only [Finsupp.add_apply]
    omega
