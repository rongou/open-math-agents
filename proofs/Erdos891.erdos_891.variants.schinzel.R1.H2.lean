import OMAReductions.R_Erdos891_erdos_891_variants_schinzel_R1

/-! Split each prime exponent into its quotient and remainder modulo three.
The remainder product is bounded uniformly in terms of the allowed primes. -/

open Finset

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_schinzel_R1.H2 := by
  intro S
  refine ⟨Iic (∏ p ∈ S, (max 1 p)^2), ?_⟩
  intro m hm hs
  let e := m.factorization
  refine ⟨∏ p ∈ S, p ^ (e p % 3), mem_Iic.2 ?_, ∏ p ∈ S, p ^ (e p / 3), ?_⟩
  · apply prod_le_prod'
    intro p _
    exact (Nat.pow_le_pow_left (le_max_right 1 p) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [← prod_pow, ← prod_mul_distrib]
    have hprod : (∏ p ∈ S, p ^ e p) = m := by
      rw [← Nat.prod_factorization_pow_eq_self hm.ne']
      exact (Finsupp.prod_of_support_subset _
        (by simpa [e, Nat.support_factorization] using hs) _ (fun _ _ => pow_zero _)).symm
    rw [← hprod]
    apply prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
