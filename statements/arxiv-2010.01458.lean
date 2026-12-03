import Mathlib

/-!
# Fourier representation by translates of an activation function

Jinchao Xu, *The Finite Neuron Method and Convergence Analysis*, Section 3.1,
equations (3.14)–(3.16).
https://arxiv.org/abs/2010.01458

At a nonzero frequency where the activation's Fourier transform is nonzero,
a plane wave is a superposition of translates of the activation.
The real parameter ξ is the phase ω · x and hence ranges over all real values.
The Fourier transform uses the paper's factor 1 / (2π).
-/

namespace OMA.S_arxiv_2010_01458

open MeasureTheory

noncomputable def activationFourier (σ : ℝ → ℂ) (a : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I)

theorem main : ∀ (σ : ℝ → ℂ) (a ξ : ℝ), a ≠ 0 →
    activationFourier σ a ≠ 0 →
    Complex.exp ((ξ : ℂ) * Complex.I) =
      (2 * (Real.pi : ℂ) * activationFourier σ a)⁻¹ *
        ∫ b : ℝ, σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * b * Complex.I) := by
  sorry

end OMA.S_arxiv_2010_01458
