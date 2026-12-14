import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Definition of the Stratonovich integral in Hilbert spaces

Source: https://mathoverflow.net/questions/255272 (question body, setup of the pseudo-inverse
`Q⁻¹ := (Q|_{(ker Q)^⊥})⁻¹` for a bounded self-adjoint operator `Q` on a real Hilbert space `U`).
Credit: @yhay81

For a real Hilbert space `U` (`InnerProductSpace ℝ U`, `CompleteSpace U`) and a bounded linear
self-adjoint operator `Q : U →L[ℝ] U` (`∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y)`), we state
the foundational properties underlying the pseudo-inverse `(Q|_{(ker Q)^⊥})⁻¹`:
1. `(LinearMap.range Q.toLinearMap)ᗮ = LinearMap.ker Q.toLinearMap`.
2. `Q` maps `(LinearMap.ker Q.toLinearMap)ᗮ` into itself.
3. The restriction of `Q` to `(LinearMap.ker Q.toLinearMap)ᗮ` is injective.

Not stated here: the definition of the Stratonovich integral in Hilbert spaces or the Hilbert-space
stochastic calculus question itself.
-/

namespace OMA.S_mo_255272

theorem main :
    ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      (Q : U →L[ℝ] U),
      (∀ x y : U, inner ℝ (Q x) y = inner ℝ x (Q y)) →
      (LinearMap.range Q.toLinearMap)ᗮ = LinearMap.ker Q.toLinearMap ∧
      (∀ x ∈ (LinearMap.ker Q.toLinearMap)ᗮ, Q x ∈ (LinearMap.ker Q.toLinearMap)ᗮ) ∧
      Function.Injective (fun x : (LinearMap.ker Q.toLinearMap)ᗮ => Q x.1) := by
  sorry

end OMA.S_mo_255272
