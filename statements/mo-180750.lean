import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Basis independence of the sum of squared evaluations of an orthonormal basis

Source: https://mathoverflow.net/questions/180750 (question body and comments).

The question and comments note that for a finite-dimensional complex inner product space `V`
(specifically a finite-dimensional space of functions on `M`), for any linear evaluation
functional `φ : V →ₗ[ℂ] ℂ`, the sum `∑ i, ‖φ (u i)‖ ^ 2` over an orthonormal basis `u` of `V`
is independent of the choice of orthonormal basis (being the squared dual norm of `φ`).
Here `V` is a complex `InnerProductSpace`, `u, w : OrthonormalBasis (Fin d) ℂ V` are two
orthonormal bases, and `φ : V →ₗ[ℂ] ℂ` is any `ℂ`-linear functional.

Credit: @yhay81

Not stated: the literature naming conventions for the resulting `G`-invariant function
`v(x) = (1 / dim V) ∑ i, |u_i(x)|^2` on a Riemannian `G`-manifold `M`.
-/

namespace OMA.S_mo_180750

/-- For any two orthonormal bases `u, w` of a complex inner product space `V` and any `ℂ`-linear
functional `φ : V →ₗ[ℂ] ℂ`, the sum of squared norms `∑ i, ‖φ (u i)‖ ^ 2` is independent of the
choice of orthonormal basis. -/
theorem main :
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
      (u w : OrthonormalBasis (Fin d) ℂ V) (φ : V →ₗ[ℂ] ℂ),
      ∑ i : Fin d, ‖φ (u i)‖ ^ 2 = ∑ j : Fin d, ‖φ (w j)‖ ^ 2 := by
  sorry

end OMA.S_mo_180750
