import Mathlib

/-!
# Markov property implies the transition-kernel form of the Markov process definition
Source: https://mathoverflow.net/questions/495734
The asker's lecture notes define a Markov process through one transition kernel P_{s,t} with
E[f(X_t) | F_s] = P_{s,t} f (X_s) for every f, whereas the Markov property only says
E[f(X_t) | F_s] = E[f(X_t) | X_s]. The worry is that the family of conditional expectations
indexed by (uncountably many) f may have no common kernel version.
Claim: if the state space E is standard Borel (for instance Polish), then the Markov property
(for all bounded measurable f) yields, for each s < t, ONE Markov kernel P from E to E such that
for every bounded measurable f, E[f(X_t) | F_s] = integral of f against P(X_s, .) almost surely.
The kernel is the regular conditional distribution of X_t given X_s.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_495734

theorem main : ∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → E), (∀ t, Measurable[ℱ t] (X t)) →
    (∀ s t : ℝ≥0, s < t → ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      μ[fun ω => f (X t ω) | ℱ s] =ᵐ[μ]
        μ[fun ω => f (X t ω) | MeasurableSpace.comap (X s) inferInstance]) →
    ∀ s t : ℝ≥0, s < t → ∃ P : Kernel E E, IsMarkovKernel P ∧
      ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        μ[fun ω => f (X t ω) | ℱ s] =ᵐ[μ] fun ω => ∫ y, f y ∂(P (X s ω)) := by
  sorry

end OMA.S_mo_495734
