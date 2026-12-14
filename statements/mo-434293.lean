import Mathlib

/-! # Fourier characterization of Gaussian weighted Sobolev space
https://mathoverflow.net/questions/434293

In dimension one use the locally absolutely continuous representative description
of the first-order Sobolev space. Test the proposed equivalence even on functions
that have an ordinary Lebesgue Fourier integral and are Gaussian square integrable.
-/
namespace OMA.S_mo_434293
open MeasureTheory ProbabilityTheory FourierTransform Set

noncomputable def W12 (f : ℝ → ℂ) : Prop :=
  MemLp f 2 (gaussianReal 0 1) ∧ ∃ u : ℝ → ℂ, f =ᵐ[volume] u ∧
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval u a b) ∧ MemLp (deriv u) 2 (gaussianReal 0 1)

theorem main : ∀ f : ℝ → ℂ, Integrable f → MemLp f 2 (gaussianReal 0 1) →
    (W12 f ↔ MemLp (fun ξ : ℝ => (1 + ξ ^ 2) * ‖𝓕 f ξ‖) 2 (gaussianReal 0 1)) := by sorry
end OMA.S_mo_434293
