import Mathlib

/-!
# Exponential layer weight on the Bakhvalov fine mesh

Jin Zhang and Chunxiao Zhang, *Uniform convergence of finite element method on
Bakhvalov-type mesh for a 2-D singularly perturbed convection-diffusion problem
with exponential layers*, Section 2.2, Lemma 1, equation (12).
https://arxiv.org/abs/2304.11368

For either mesh axis, a fine-cell width to the power rho multiplied by the
layer exponential is bounded by a constant times (epsilon/N) to that power.
The bound is uniform in the diffusion parameter, mesh size, cell, position,
and exponent. Here N = 2m and beta is the directional convection lower bound.
-/

namespace OMA.S_arxiv_2304_11368

noncomputable def fineNode (σ ε β : ℝ) (m i : ℕ) : ℝ :=
  -(σ * ε / β) * Real.log (1 - (1 - ε) * i / m)

theorem main : ∀ (k : ℕ) (σ β : ℝ), (k : ℝ) + 1 ≤ σ → 0 < β →
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ε ≤ ((2 * m : ℕ) : ℝ)⁻¹ →
      ∀ (i : ℕ) (ρ x : ℝ), i + 2 ≤ m → 0 ≤ ρ → ρ ≤ σ →
        x ∈ Set.Icc (fineNode σ ε β m i) (fineNode σ ε β m (i + 1)) →
        (fineNode σ ε β m (i + 1) - fineNode σ ε β m i) ^ ρ *
          Real.exp (-β * x / ε) ≤ C * ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ := by
  sorry

end OMA.S_arxiv_2304_11368
