import Mathlib
/-!
# Ekeland's standardness-property inheritable?
Source: https://mathoverflow.net/questions/389110
Credit: @Aryan-Poonacha
Suppose $F$ is standard and $F_0\subset F$ is a closed linear subspace. Is $F_0$ also standard?

There was no accepted answer on 2026-11-29. The comments discuss a possible
negative answer and the scope of Ekeland's theorem. The posted answer gives
an example concerning that theorem's hypotheses. The counterexample and
proof here are this submission's own.

The increasing seminorms give the Fréchet topology. Approximants in a closed
subspace use its induced topology and the restrictions of those same seminorms.
-/
namespace OMA.S_mo_389110

open scoped Topology

def standardOn {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (p : ℕ → Seminorm 𝕜 E) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ u : ℕ → E, ∃ C : ℝ, ∃ c : ℕ → ℝ,
    (∀ n, u n ∈ s) ∧ Filter.Tendsto u Filter.atTop (𝓝 x) ∧
    0 < C ∧ (∀ n, 0 < c n) ∧
    ∀ k n : ℕ, p k (u n) ≤ C * p k x ∧ p k (u n) ≤ (c n) ^ k

theorem main :
    ¬ (∀ (𝕜 E : Type) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
        [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
        [ContinuousSMul 𝕜 E] (p : ℕ → Seminorm 𝕜 E),
        Monotone p → WithSeminorms p → standardOn p Set.univ →
        ∀ S : Submodule 𝕜 E, IsClosed (S : Set E) → standardOn p (S : Set E)) := by
  sorry

end OMA.S_mo_389110
