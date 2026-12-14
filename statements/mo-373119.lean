import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exact Riemannian Itō isometry (`C = 1`) via orthonormal frame bundle development

Source: https://mathoverflow.net/questions/373119
Credit: @yhay81

On a stochastically complete Riemannian manifold `(M, g)`, the Itō stochastic line integral
`I_α` of a 1-form `α` along Riemannian Brownian motion `X_t` is defined via the
Eells-Elworthy-Malliavin stochastic development in the orthonormal frame bundle `O(M)` driven
by Euclidean Brownian motion `W_t`. At each time `t`, the lifted frame
`U_t : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] T_{X_t} M` is a linear isometry, and the horizontal
integrand has components `f_i(t) = α_{X_t}(U_t e_i)`.

We prove:
1. **Pointwise frame-bundle Parseval identity:** for any finite-dimensional real inner product
   space `E`, any orthonormal frame `U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E`, and any
   covector `α : E →L[ℝ] ℝ`,
   `∑ i : Fin n, (α (U (EuclideanSpace.single i 1))) ^ 2 = ‖α‖ ^ 2`.
2. **Integrated Itō-isometry energy equality (`C = 1`):** for any path-space measure
   `(Ω, μ)`, family of orthonormal frames `U ω t`, and 1-form evaluations `α ω t`, the
   Euclidean Itô energy of the horizontal lift equals the Riemannian energy identically:
   `∫ ω, (∫ t in (0 : ℝ)..1, ∑ i : Fin n, (α ω t (U ω t (EuclideanSpace.single i 1))) ^ 2) ∂μ = ∫ ω, (∫ t in (0 : ℝ)..1, ‖α ω t‖ ^ 2) ∂μ`.
-/

namespace OMA.S_mo_373119

/-- Frame-bundle Parseval identity `∑_i (α (U e_i))^2 = ‖α‖^2` and resulting exact (`C = 1`)
energy equality for the Riemannian Itō isometry under Eells-Elworthy-Malliavin development. -/
theorem main :
    (∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) (α : E →L[ℝ] ℝ),
      ∑ i : Fin n, (α (U (EuclideanSpace.single i (1 : ℝ)))) ^ 2 = ‖α‖ ^ 2) ∧
    (∀ (n : ℕ) (Ω E : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (U : Ω → ℝ → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E))
      (α : Ω → ℝ → (E →L[ℝ] ℝ)),
      ∫ ω, (∫ t in (0 : ℝ)..1,
        ∑ i : Fin n, (α ω t (U ω t (EuclideanSpace.single i (1 : ℝ)))) ^ 2) ∂μ =
      ∫ ω, (∫ t in (0 : ℝ)..1, ‖α ω t‖ ^ 2) ∂μ) := by
  sorry

end OMA.S_mo_373119
