import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2
import Mathlib

namespace Erdos396SumValB

theorem core (k n p i : ℕ) (hp : p.Prime) (hpk : p ≤ k + 1) (hkn : k < n)
    (hdiv : (k + 1).factorial ^ 2 ∣ n + 1) (hi : i ≤ k) :
    (n - i).factorization p ≤ (i + 1).factorization p := by
  have hF0 : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hmV : (i + 1).factorization p ≤ ((k + 1).factorial).factorization p := by
    have h1 : p ^ (i + 1).factorization p ∣ (k + 1).factorial :=
      (Nat.ordProj_dvd (i + 1) p).trans (Nat.dvd_factorial (by omega) (by omega))
    exact (hp.pow_dvd_iff_le_factorization hF0).mp h1
  have hV1 : 1 ≤ ((k + 1).factorial).factorization p := by
    have h1 : p ^ 1 ∣ (k + 1).factorial := by
      rw [pow_one]
      exact Nat.dvd_factorial hp.pos hpk
    exact (hp.pow_dvd_iff_le_factorization hF0).mp h1
  have hpm : p ^ ((i + 1).factorization p + 1) ∣ n + 1 := by
    have h2 : p ^ ((i + 1).factorization p + 1) ∣ (p ^ ((k + 1).factorial).factorization p) ^ 2 := by
      rw [← pow_mul]
      exact pow_dvd_pow p (by omega)
    exact h2.trans ((pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ p) 2).trans hdiv)
  by_contra hcon
  push_neg at hcon
  have hni : n - i ≠ 0 := by omega
  have h3 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
    (hp.pow_dvd_iff_le_factorization hni).mpr hcon
  have h4 : p ^ ((i + 1).factorization p + 1) ∣ (n + 1) - (n - i) := Nat.dvd_sub hpm h3
  have h5 : (n + 1) - (n - i) = i + 1 := by omega
  rw [h5] at h4
  have h6 := (hp.pow_dvd_iff_le_factorization (by omega : i + 1 ≠ 0)).mp h4
  omega

theorem sum_le (k n p : ℕ) (hp : p.Prime) (hpk : p ≤ k + 1) (hkn : k < n)
    (hdiv : (k + 1).factorial ^ 2 ∣ n + 1) :
    ∑ i ∈ Finset.range (k + 1), (n - i).factorization p ≤ ((k + 1).factorial).factorization p := by
  have hfac : ((k + 1).factorial).factorization p =
      ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.factorization_prod]
    · simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    · intro i _
      omega
  rw [hfac]
  apply Finset.sum_le_sum
  intro i hi
  exact core k n p i hp hpk hkn hdiv (by have := Finset.mem_range.mp hi; omega)

end Erdos396SumValB

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2.H1
  intro k n p hkn hdiv hp hpk
  have hs := Erdos396SumValB.sum_le k n p hp hpk hkn hdiv
  have hV1 : 1 ≤ ((k + 1).factorial).factorization p := by
    have h1 : p ^ 1 ∣ (k + 1).factorial := by
      rw [pow_one]
      exact Nat.dvd_factorial hp.pos hpk
    exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp h1
  simp only [← Nat.factorization_def _ hp]
  refine ⟨?_, by omega⟩
  have h2 : p ^ (((k + 1).factorial).factorization p + 1) ∣
      (p ^ ((k + 1).factorial).factorization p) ^ 2 := by
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  exact h2.trans ((pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ p) 2).trans hdiv)
