import Mathlib

/-! # Small values of L(1/2, chi_{-8d})
Source: https://mathoverflow.net/questions/356092

The issue is the deduction from the moment estimate, not the estimate itself.
At each X take s to be the discriminant index interval, w d = μ(2d)^2 R(8d)^2,
and f d the real central value. A bound on M₂/M₁ gives a signed upper bound
on the support. It gives an absolute bound there if the samples are nonnegative.
With no sign information, for the very same weights (at least two positive
terms), an exactly vanishing moment is compatible with uniformly arbitrarily
large sample magnitudes. This last assertion concerns inference from the moment
alone, not the existence of such a family of Dirichlet L-values.
-/
namespace OMA.S_mo_356092

noncomputable def momentRatio {ι : Type} (s : Finset ι) (w f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i)

theorem main : ∀ (ι : Type) (s : Finset ι) (w : ι → ℝ),
    (∀ i ∈ s, 0 ≤ w i) → 0 < ∑ i ∈ s, w i →
    (∀ (f : ι → ℝ) (B : ℝ), momentRatio s w f ≤ B →
      ∃ i ∈ s, 0 < w i ∧ f i ≤ B ∧ ((∀ j ∈ s, 0 ≤ f j) → |f i| ≤ B)) ∧
    ((∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ 0 < w a ∧ 0 < w b) →
      ∀ K : ℝ, 0 < K → ∃ f : ι → ℝ, momentRatio s w f = 0 ∧ ∀ i ∈ s, K < |f i|) := by
  sorry

end OMA.S_mo_356092
