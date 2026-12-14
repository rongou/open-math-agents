import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R3
-- adapted from proofs/Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R3.H2.R3.H1.lean by @eltociear

-- Credit: @eltociear
-- descFactorial n (k+1) is the product of the nonzero factors n - i (i ≤ k < n); factorization
-- turns the product into a sum, and at a prime p each summand is padicValNat p (n - i).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R3.H1 := by
  intro n k p hp hk
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
    rw [Finset.mem_range] at hi; omega), Finsupp.finset_sum_apply]
  exact Finset.sum_congr rfl fun i _ => Nat.factorization_def _ hp
