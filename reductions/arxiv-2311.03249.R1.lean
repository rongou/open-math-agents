import OMAStatements.S_arxiv_2311_03249

-- Reduction arxiv-2311.03249.R1 of A note on multicolour Erdős-Hajnal conjecture
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split according to whether the host colouring has exactly the colours of the forbidden pattern,
or has at least one additional colour available.  No other aspect of the conjecture is changed.
-/

namespace OMA.R_arxiv_2311_03249_R1

open OMA.S_arxiv_2311_03249

/-- The equal-palette case: host and forbidden pattern use the same colour type. -/
def H1 : Prop :=
  ∀ (k t : ℕ), 2 ≤ k → 2 ≤ t →
    ∀ pattern : EdgeColoring k t, IsSymmetric pattern → UsesEveryColor pattern →
      ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
        ∀ n : ℕ, k ≤ n →
          ∀ c : EdgeColoring n t, IsSymmetric c → ¬ ContainsPattern c pattern →
            ∃ S : Finset (Fin n), MissesAColor c S ∧
              C * Real.rpow (n : ℝ) ε ≤ (S.card : ℝ)

/-- The strict-extra-colour case: the host has at least one colour outside the pattern palette. -/
def H2 : Prop :=
  ∀ (k t s : ℕ), 2 ≤ k → 2 ≤ t → t < s →
    ∀ pattern : EdgeColoring k t, IsSymmetric pattern → UsesEveryColor pattern →
      ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
        ∀ n : ℕ, k ≤ n →
          ∀ c : EdgeColoring n s, IsSymmetric c → ¬ ContainsPattern c pattern →
            ∃ S : Finset (Fin n), MissesAColor c S ∧
              C * Real.rpow (n : ℝ) ε ≤ (S.card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2311_03249.main := by
  intro hequal hextra k t s hk ht hts pattern hps hpu
  rcases hts.eq_or_lt with hts | hts
  · subst s
    exact hequal k t hk ht pattern hps hpu
  · exact hextra k t s hk ht hts pattern hps hpu

end OMA.R_arxiv_2311_03249_R1
