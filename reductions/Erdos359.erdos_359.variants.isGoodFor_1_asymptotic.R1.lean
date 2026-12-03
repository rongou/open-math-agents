import FormalConjectures.ErdosProblems.«359»

namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1

/--
Reduces Erdős Problem 359 (`isGoodFor_1_asymptotic`: `A k ~ k * log k / log(log k)` for the
MacMahon sequence `IsGoodFor A 1`) by unfolding `IsGoodFor A 1` into pure elementary `ℕ`
interval-sum non-representability and eliminating `Asymptotics.IsEquivalent` (`~[atTop]`) into
the cleared-denominator inequality `|A k * log(log k) - k * log k| * M ≤ k * log k`.
-/
def H1 : Prop :=
  (∀ A : ℕ → ℕ, A 0 = 1 → StrictMono A →
    (∀ j : ℕ, (∀ a b : ℕ, a ≤ b → b ≤ j → A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i) ∧
      ∀ m : ℕ, A j < m → m < A (j + 1) → ∃ a b : ℕ, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, A i) →
    ∀ M : ℕ, 1 ≤ M → ∃ K₀ : ℕ, ∀ k ≥ K₀,
      |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| * (M : ℝ) ≤
        (k : ℝ) * Real.log (k : ℝ)) →
  ∀ (A : ℕ → ℕ), Erdos359.IsGoodFor A 1 →
    Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ ↦ (A k : ℝ))
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))

def H2 : Prop :=
  ∀ A : ℕ → ℕ, A 0 = 1 → StrictMono A →
    (∀ j : ℕ, (∀ a b : ℕ, a ≤ b → b ≤ j → A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i) ∧
      ∀ m : ℕ, A j < m → m < A (j + 1) → ∃ a b : ℕ, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, A i) →
    ∀ M : ℕ, 1 ≤ M → ∃ K₀ : ℕ, ∀ k ≥ K₀,
      |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| * (M : ℝ) ≤
        (k : ℝ) * Real.log (k : ℝ)

theorem main : H1 → H2 → type_of% @Erdos359.erdos_359.variants.isGoodFor_1_asymptotic :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1
