import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R2
import Mathlib

/-! The successor of the exact power of two in a unitary perfect number divides its odd part. -/

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R2.H1 := by
  classical
  intro n hn
  obtain ⟨Q, hodd, -, hself, hbalance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2.odd_component_data hn
  have ha : n.factorization 2 ≠ 0 := by
    intro ha
    have hnodd : ¬ 2 ∣ n := fun h =>
      (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h).ne' ha
    simp only [ha, pow_zero, one_mul, if_pos] at hself hbalance
    have hcard : Q.card ≤ 1 := by
      by_contra! h
      have hpow : 2 ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq =>
          even_iff_two_dvd.mp (by simpa [add_comm] using ((hodd q hq).1.add_one))
      have hfour : 2 * 2 ∣ 2 * n := by
        rw [← hbalance, ← pow_two]
        exact (pow_dvd_pow 2 (show 2 ≤ Q.card by omega)).trans hpow
      exact hnodd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hfour)
    interval_cases h : Q.card
    · rw [Finset.card_eq_zero.mp h, Finset.prod_empty] at hbalance
      omega
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h
      rw [Finset.prod_singleton] at hself hbalance
      have hq := (hodd q (Finset.mem_singleton_self q)).2
      omega
  rw [if_neg ha] at hbalance
  have hseed : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hbalance]
    exact dvd_mul_right _ _
  have hseedOdd : Odd (1 + 2 ^ n.factorization 2) := by
    rw [add_comm]
    exact Even.add_one ((Nat.even_pow' ha).mpr even_two)
  have hcop := Nat.coprime_two_right.mpr hseedOdd
  have hdiv : n / 2 ^ n.factorization 2 = ∏ q ∈ Q, q :=
    Nat.div_eq_of_eq_mul_right (pow_pos (by decide) _) hself
  have htwo : 2 * n = 2 ^ (n.factorization 2 + 1) * (∏ q ∈ Q, q) := by
    rw [pow_succ', mul_assoc]
    exact congrArg (2 * ·) hself
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 := by
    rw [hdiv]
    rw [htwo] at hseed
    exact (hcop.pow_right _).dvd_of_dvd_mul_left hseed
  refine ⟨hdvd, ?_⟩
  intro r hr hrseed
  have hrn : r ∣ n :=
    hrseed.trans (hdvd.trans (Nat.div_dvd_of_dvd ⟨_, hself⟩))
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hseedOdd) (even_iff_two_dvd.mpr hrseed)
  exact Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩⟩
