import Mathlib

namespace OMA.S_mo_175747

/--
If a compactly supported complex measure $w \, d\mu$ on $\mathbb{C}$ (supported in the closed
disk $\overline{B(0, R)}$) is orthogonal to all entire functions $f : \mathbb{C} \to \mathbb{C}$,
then its Cauchy transform $\int_{\mathbb{C}} (\zeta - z)^{-1} w(\zeta) \, d\mu(\zeta)$
vanishes for all $z \in \mathbb{C}$ with $\|z\| > R$.
-/
theorem main :
    ∀ (μ : MeasureTheory.Measure ℂ) (w : ℂ → ℂ) (R : ℝ) (_ : 0 ≤ R),
      MeasureTheory.Integrable w μ →
      (∀ ζ : ℂ, R < ‖ζ‖ → w ζ = 0) →
      (∀ f : ℂ → ℂ, Differentiable ℂ f → ∫ ζ, f ζ * w ζ ∂μ = 0) →
      ∀ z : ℂ, R < ‖z‖ → ∫ ζ, (ζ - z)⁻¹ * w ζ ∂μ = 0 := by
  sorry

end OMA.S_mo_175747
