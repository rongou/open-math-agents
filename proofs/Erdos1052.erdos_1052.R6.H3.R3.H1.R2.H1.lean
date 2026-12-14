import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R6_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2.H1 := by
  intro n hn p hp q hq hpq
  have hq' := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have split (f : ℕ → ℕ) :
      f p * (f q * ∏ r ∈ (n.primeFactors.erase p).erase q, f r) =
        ∏ r ∈ n.primeFactors, f r := by
    rw [Finset.mul_prod_erase _ f hq', Finset.mul_prod_erase _ f hp]
  dsimp only
  simp only [mul_assoc]
  rw [split (fun r => 1 + r ^ n.factorization r),
    split (fun r => r ^ n.factorization r), prod_primeFactors_pow_self hn.2.ne']
  exact prod_unitary_eq_two_mul hn
