import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R1

/- References:
open-math-agents, unitary divisor product formula and simple prime exponents (2026).
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn z _ _ _ hUnique _ _ _ _ _ _ _ _ _ _ _ _ _ t u p k _ _ _ _ hz _ h11 _ _ _ _ _ hNoThree
  have hNonzero : n ≠ 0 := hn.2.ne'
  have hElevenPrime : Nat.Prime 11 := by norm_num
  have hElevenMem : 11 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hElevenPrime, h11, hNonzero⟩
  have hExponent : n.factorization 11 = 1 :=
    (simple_of_unique_repeated hNonzero hUnique).2 11 hElevenMem (by decide)
      (by rw [hz]; decide)
  have hFactor : 3 ∣ 1 + 11 ^ n.factorization 11 := by
    rw [hExponent]
    decide
  have hProduct := hFactor.trans
    (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hElevenMem)
  rw [prod_eq_two_mul hn] at hProduct
  exact (hNoThree (by omega)).elim
