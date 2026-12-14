import OMAStatements.S_oeis_a282173

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a282173.R1: Expansion of (Sum_(k>=0) x^(k(k+1)(2k+1)/6))⁶.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a282173_R1

open OMA.S_oeis_a282173

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, ∃ b : Fin 6 → ℕ, (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, ∃ (r : ℕ) (b : Fin r → ℕ), r ≤ 6 ∧ (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = n)

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  (∀ k : ℕ, 3 ≤ k → k ≠ 5 → ∀ n : ℕ, ∃ (r : ℕ) (b : Fin r → ℕ), r ≤ k + 2 ∧ (∀ i, IsPyramidal k (b i)) ∧ ∑ i, b i = n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282173.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a282173_R1
