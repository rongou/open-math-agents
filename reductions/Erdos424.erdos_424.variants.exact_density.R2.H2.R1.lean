import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R2

-- Reduction Erdos424.erdos_424.variants.exact_density.R2.H2.R1 of step Erdos424.erdos_424.variants.exact_density.R2.H2
-- Credit: @dreadloop

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R1

/-- Integer Cauchy condition on the counting function `c(n)/n`: for every `M > 0` there is
`N > 0` such that for all `n ≥ N`, `M * |c(N) * n - c(n) * N| ≤ N * n`. -/
def H1 : Prop :=
  ∀ M : ℕ, 0 < M → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    (M : ℤ) * |((Erdos424.generatedSet ∩ Set.Iio N).ncard : ℤ) * n -
      ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℤ) * N| ≤ (N : ℤ) * n

/-- Positive linear lower bound: there are `K > 0` and `N₁` with `n ≤ K * c(n)` for all
`n ≥ N₁`. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁, n ≤ K * (Erdos424.generatedSet ∩ Set.Iio n).ncard

theorem main : H1 → H2 → OMA.R_Erdos424_erdos_424_variants_exact_density_R2.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R1
