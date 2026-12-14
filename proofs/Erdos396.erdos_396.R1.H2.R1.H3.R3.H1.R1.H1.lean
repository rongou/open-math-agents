import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1
open Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1.H1 := by
  classical
  intro m hm hcarry
  refine (factorization_prime_le_iff_dvd hm.ne' (centralBinom_ne_zero m)).mp fun p hp => ?_
  by_cases hdvd : p ∣ m
  · have hlog : log p (m + m) < log p (2 * m) + 1 := by
      rw [← two_mul]
      exact lt_succ_self _
    have hchoose := factorization_choose' (p := p) (n := m) (k := m)
      (b := log p (2 * m) + 1) hp hlog
    rw [centralBinom_eq_two_mul_choose, two_mul, hchoose]
    refine (hcarry p hp hdvd).trans (Finset.card_le_card fun j hj => ?_)
    rw [Finset.mem_filter] at hj ⊢
    rw [← two_mul]
    exact hj
  · rw [factorization_eq_zero_of_not_dvd hdvd]
    exact zero_le _
