import OMAReductions.R_arxiv_1906_05798_R1

-- Step arxiv-1906.05798.R1.H1: hypothesis H1 of reduction arxiv-1906.05798.R1
-- Credit: @shanyao114

theorem OMA.solution : OMA.R_arxiv_1906_05798_R1.H1 := by
  rintro n _ hω ⟨_, a₁, a₂, ha₁, ha₂, hm, heq⟩
  obtain ⟨rfl, rfl⟩ : a₁ = 1 ∧ a₂ = 1 := by omega
  have h1 : 1 < n := ArithmeticFunction.cardDistinctFactors_pos.mp (by omega)
  have hle : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_properDivisors.mpr ⟨one_dvd n, h1⟩)
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
  omega
