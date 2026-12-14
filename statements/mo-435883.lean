import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Gauge invariance of Kato-Seiler-Simon operator norms for exact magnetic potentials

Source: https://mathoverflow.net/questions/435883
Credit: @yhay81

The question asks whether Kato-Seiler-Simon inequalities
`‖f(x) g(-i∇)‖_p ≤ (2π)^{-n/p} ‖f‖_p ‖g‖_p`
extend to magnetic momentum operators `-i∇ + A`.

For any exact (pure-gauge) magnetic potential `A = ∇φ` on `ℝ^n` (which includes all
continuous 1D potentials), the unitary gauge transformation `(U_φ u)(x) = e^{-i φ(x)} u(x)`
(1) preserves pointwise norms `‖e^{-i φ(x)} u(x)‖ = ‖u(x)‖`,
(2) intertwines `-i ∂_j` with `-i ∂_j + ∂_j φ`:
    `e^{-i φ(x)} (-i ∂_j (e^{i φ} u)(x)) = -i ∂_j u(x) + (∂_j φ)(x) u(x)`,
(3) commutes with multiplication by `f(x)`, and consequently for any unitary
    operator `U` commuting with `M_f`, the conjugated operator `M_f (U G U*)`
    has the exact same operator norm as `M_f G` (and the same vector norms
    `‖(M_f (U G U*)) (U v)‖ = ‖(M_f G) v‖`, preserving Schatten / Hilbert-Schmidt norms).
-/

namespace OMA.S_mo_435883

/-- Exact gauge conjugation of `-i ∂_j` to `-i ∂_j + ∂_j φ` on `ℝ^n` together with
unitary invariance of the operator norm and vector norms of `M_f (U G U⁻¹)` whenever
a unitary `U` commutes with `M_f`. -/
theorem main :
    (∀ (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (u : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (j : Fin n),
      DifferentiableAt ℝ (fun t => φ (Function.update x j t)) (x j) →
      DifferentiableAt ℝ (fun t => u (Function.update x j t)) (x j) →
      ‖Complex.exp (-Complex.I * (φ x : ℂ)) * u x‖ = ‖u x‖ ∧
      Complex.exp (-Complex.I * (φ x : ℂ)) *
        (-Complex.I * deriv (fun t => Complex.exp (Complex.I * (φ (Function.update x j t) : ℂ)) *
          u (Function.update x j t)) (x j)) =
        -Complex.I * deriv (fun t => u (Function.update x j t)) (x j) +
          (deriv (fun t => φ (Function.update x j t)) (x j) : ℂ) * u x) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      (U : H ≃ₗᵢ[ℂ] H) (M_f G : H →L[ℂ] H),
      M_f.comp U.toLinearIsometry.toContinuousLinearMap =
        U.toLinearIsometry.toContinuousLinearMap.comp M_f →
      ‖M_f.comp (U.toLinearIsometry.toContinuousLinearMap.comp
          (G.comp U.symm.toLinearIsometry.toContinuousLinearMap))‖ =
        ‖M_f.comp G‖ ∧
      ∀ v : H, ‖(M_f.comp (U.toLinearIsometry.toContinuousLinearMap.comp
          (G.comp U.symm.toLinearIsometry.toContinuousLinearMap))) (U v)‖ =
        ‖(M_f.comp G) v‖) := by
  sorry

end OMA.S_mo_435883
