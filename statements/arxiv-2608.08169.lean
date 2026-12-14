import Mathlib

namespace OMA.S_arxiv_2608_08169

open Filter MeasureTheory
open scoped Topology

private def unitInterval : Set ℝ := Set.Icc 0 1

private def unitSquare : Set (ℝ × ℝ) := unitInterval ×ˢ unitInterval

private def hasRegularInducedSubgraph {n : ℕ} (G : SimpleGraph (Fin n))
    (threshold : ℝ) : Prop :=
  ∃ S : Finset (Fin n), threshold ≤ (S.card : ℝ) ∧
    ∃ d : ℕ, ∀ v ∈ S, {u : Fin n | u ∈ S ∧ G.Adj v u}.ncard = d

/-- Given the vertex types, each unordered pair is sampled independently. -/
private noncomputable def conditionalWeight {n : ℕ} (W : ℝ × ℝ → ℝ)
    (types : Fin n → ℝ) (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ∏ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
    if G.Adj e.1 e.2 then W (types e.1, types e.2) else 1 - W (types e.1, types e.2)

/-- Integrating the conditional probability over the unit cube draws the
vertex types independently and uniformly from [0,1]. -/
private noncomputable def goodProbability (W : ℝ × ℝ → ℝ) (n : ℕ)
    (threshold : ℝ) : ℝ := by
  classical
  exact ∫ types in Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 1),
    ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
        (fun G => hasRegularInducedSubgraph G threshold),
      conditionalWeight W types G

/-- Conjecture 1.3 of https://arxiv.org/abs/2608.08169.
The least Lipschitz constant is positive precisely when the kernel is
nonconstant on the square. For every fixed symmetric Lipschitz kernel
bounded away from zero and one, the probability of a regular induced
subgraph of order at least (sqrt(2e) − ε) sqrt(n) tends to one. -/
theorem main :
    ∀ (W : ℝ × ℝ → ℝ) (p₀ : ℝ), 0 < p₀ → p₀ < 1 / 2 →
      (∀ z ∈ unitSquare, W z ∈ Set.Icc p₀ (1 - p₀)) →
      (∀ x ∈ unitInterval, ∀ y ∈ unitInterval, W (x, y) = W (y, x)) →
      (∃ K : NNReal, LipschitzOnWith K W unitSquare) →
      (∃ x ∈ unitSquare, ∃ y ∈ unitSquare, W x ≠ W y) →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ =>
          goodProbability W n ((Real.sqrt (2 * Real.exp 1) - ε) * Real.sqrt (n : ℝ)))
          atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2608_08169
