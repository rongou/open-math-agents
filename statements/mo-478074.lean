import Mathlib

/-!
# Divergence of the adaptive Bernoulli sum

Chu Thắng, https://mathoverflow.net/questions/478074 (2024). The author confirms
that the increments are 0 and 1. We express the conditional Bernoulli transition
by the probabilities of finite prefixes in the law of the infinite sample path.
Time 0 here is time 1 in the question. We allow any increasing sigmoid with
values strictly between zero and one, not just the logistic example.
-/
namespace OMA.S_mo_478074
open MeasureTheory Filter
abbrev Path := ℕ → Bool

def cylinder (x : Path) (n : ℕ) : Set Path := {y | ∀ i < n, y i = x i}

def theta (σ : ℝ → ℝ) (x : Path) : ℕ → ℝ
  | 0 => 0
  | n+1 => theta σ x n + 2 * (σ (theta σ x n) - (if x n then 1 else 0))

def total (x : Path) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, if x i then 1 else 0

theorem main : ∀ (σ : ℝ → ℝ), Monotone σ → (∀ t, 0 < σ t ∧ σ t < 1) →
    ∀ (μ : Measure Path) [IsProbabilityMeasure μ],
    (∀ x n, μ.real (cylinder x (n+1)) = μ.real (cylinder x n) *
      (if x n then σ (theta σ x n) else 1 - σ (theta σ x n))) →
    ∀ᵐ x ∂μ, Tendsto (total x) atTop atTop := by
  sorry

end OMA.S_mo_478074
