import Mathlib

/-!
# The semiclassical Lieb–Thirring constant

Rupert L. Frank, David Gontier and Mathieu Lewin, *The periodic
Lieb-Thirring inequality*, Section 1, equation (1.7).
https://arxiv.org/abs/2010.02981

The phase-space integral defining the semiclassical constant evaluates
to a ratio of gamma functions. The positive part raised to exponent
zero is interpreted as the indicator of its strict positivity set,
as needed for the eigenvalue-counting endpoint.
-/

namespace OMA.S_arxiv_2010_02981

open MeasureTheory

noncomputable def negativeMoment (γ t : ℝ) : ℝ :=
  if t < 1 then (1 - t) ^ γ else 0

theorem main : ∀ (d : ℕ) (γ : ℝ), 0 < d → 0 ≤ γ →
    (d = 1 → 1 / 2 ≤ γ) → (d = 2 → 0 < γ) →
    ((2 * Real.pi) ^ d)⁻¹ *
        (∫ p : EuclideanSpace ℝ (Fin d), negativeMoment γ (‖p‖ ^ 2)) =
      Real.Gamma (γ + 1) /
        (2 ^ d * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (γ + (d : ℝ) / 2 + 1)) := by
  sorry

end OMA.S_arxiv_2010_02981
