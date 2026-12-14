import Mathlib

namespace OMA.S_mo_456606

/-- Stratonovich-to-Itô Fokker-Planck adjoint equivalence:
For differentiable drift `μ₁`, twice-differentiable diffusion `σ₁`, and twice-differentiable
density `ρ` on `ℝ`, with the Itô-converted drift
`μ₂ x = μ₁ x + (1 / 2) * σ₁ x * deriv σ₁ x`,
the Itô Fokker-Planck operator equals the Stratonovich Fokker-Planck operator. -/
theorem main :
    ∀ (μ₁ σ₁ ρ : ℝ → ℝ)
      (_hμ₁ : Differentiable ℝ μ₁)
      (_hσ₁ : Differentiable ℝ σ₁)
      (_hσ₁' : Differentiable ℝ (deriv σ₁))
      (_hρ : Differentiable ℝ ρ)
      (_hρ' : Differentiable ℝ (deriv ρ)),
    let μ₂ : ℝ → ℝ := fun x => μ₁ x + (1 / 2 : ℝ) * σ₁ x * deriv σ₁ x
    ∀ x : ℝ,
      -deriv (fun y => μ₂ y * ρ y) x +
        (1 / 2 : ℝ) * deriv (deriv (fun y => σ₁ y ^ 2 * ρ y)) x =
      deriv (fun y => -μ₁ y * ρ y + (1 / 2 : ℝ) * σ₁ y * deriv (fun z => σ₁ z * ρ z) y) x := by
  sorry

end OMA.S_mo_456606
