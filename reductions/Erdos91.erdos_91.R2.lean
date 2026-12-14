import FormalConjectures.ErdosProblems.«91»

/-! A similarity-invariant reduction of Erdős Problem 91, complementary to the origin-anchored
`minimalDistinctDistances` reduction R1.  H1 is the geometric construction core: for large `n`,
build two optimal configurations distinguished by a dilation-invariant predicate.  H2 is the
invariance transfer: such a distinction rules out every dilation equivalence.  H3 is the final
logic/filter bridge from nonsimilar optimal pairs to failure of the unique-minimizer property. -/

namespace OMA.R_Erdos91_erdos_91_R2

open EuclideanGeometry Filter

/-- Construction core: there is a dilation-invariant predicate separating optimal `n`-point
configurations for every sufficiently large `n`. -/
def H1 : Prop :=
  ∃ P : Finset ℝ² → Prop,
    (∀ X Y : Finset ℝ², Erdos91.DilationEquivSimilar X Y → (P X ↔ P Y)) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A B : Finset ℝ²,
      Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧ P A ∧ ¬ P B

/-- Invariance transfer: a similarity-invariant distinction between optimal configurations
produces nonsimilar optimal pairs. -/
def H2 : Prop :=
  (∃ P : Finset ℝ² → Prop,
    (∀ X Y : Finset ℝ², Erdos91.DilationEquivSimilar X Y → (P X ↔ P Y)) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A B : Finset ℝ²,
      Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧ P A ∧ ¬ P B) →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A B : Finset ℝ²,
    Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧ ¬ Erdos91.DilationEquivSimilar A B

/-- Logic/filter bridge: eventual nonsimilar optimal pairs refute the unique-minimizer property. -/
def H3 : Prop :=
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A B : Finset ℝ²,
    Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧ ¬ Erdos91.DilationEquivSimilar A B) →
  ∀ᶠ n : ℕ in atTop, ¬ Erdos91.UniqueMinimizer n

theorem main : H1 → H2 → H3 → type_of% @Erdos91.erdos_91 := by
  intro h1 h2 h3
  exact h3 (h2 h1)

end OMA.R_Erdos91_erdos_91_R2
