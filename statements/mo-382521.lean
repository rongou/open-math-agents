import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Domain issues regarding the Duhamel formula for the linear Schrödinger equation

Source: https://mathoverflow.net/questions/382521
Credit: @yhay81

The question considers the linear Schrödinger evolution equation
`i d/dt ψ(t) = H ψ(t)` for a self-adjoint (symmetric) operator `H` on a
complex Hilbert / inner product space, noting that self-adjointness yields
uniqueness of solutions (via conservation of the `L²` norm `‖ψ(t)‖ = ‖ψ(0)‖`).
We formalize both conservation of the norm `‖ψ(t)‖ = ‖ψ(0)‖` and uniqueness
of solutions to `d/dt ψ(t) = -i H ψ(t)` for any symmetric linear operator `H`
on a complex inner product space.
-/

namespace OMA.S_mo_382521

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (H : E →ₗ[ℂ] E),
      (∀ u v : E, inner ℂ (H u) v = inner ℂ u (H v)) →
      (∀ (ψ : ℝ → E),
        (∀ t : ℝ, HasDerivAt ψ (-Complex.I • H (ψ t)) t) →
        ∀ t : ℝ, ‖ψ t‖ = ‖ψ 0‖) ∧
      (∀ (ψ₁ ψ₂ : ℝ → E),
        (∀ t : ℝ, HasDerivAt ψ₁ (-Complex.I • H (ψ₁ t)) t) →
        (∀ t : ℝ, HasDerivAt ψ₂ (-Complex.I • H (ψ₂ t)) t) →
        ψ₁ 0 = ψ₂ 0 →
        ∀ t : ℝ, ψ₁ t = ψ₂ t) := by
  sorry

end OMA.S_mo_382521
