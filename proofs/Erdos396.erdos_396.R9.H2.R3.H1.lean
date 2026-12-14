import OMAReductions.R_Erdos396_erdos_396_R9_H2_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R3.H1 := by
  intro p n hp _
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [Nat.centralBinom, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    congr 1
    ext j
    simp
    omega
