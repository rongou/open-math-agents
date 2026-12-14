import Mathlib

namespace OMA.S_mo_45318

/-- Milnor's formula `μ = 2δ` for the Brieskorn-Pham plane curve singularity `x^p + y^q = 0`
(with `p, q ≥ 2` coprime, whose link is the torus knot `T_{p,q}`): the Milnor number
`μ = dim_ℂ (ℂ[x, y] / ⟨x^{p-1}, y^{q-1}⟩)` equals twice the `δ`-invariant
`δ = dim_ℂ (ℂ[t] / ℂ[t^p, t^q])` of the normalization `t ↦ (t^q, -t^p)`. -/
theorem main : ∀ (p q : ℕ), 2 ≤ p → 2 ≤ q → Nat.Coprime p q →
    Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span ({MvPolynomial.X 0 ^ (p - 1), MvPolynomial.X 1 ^ (q - 1)} :
        Set (MvPolynomial (Fin 2) ℂ))) =
    2 * Module.finrank ℂ (Polynomial ℂ ⧸
      Subalgebra.toSubmodule (Algebra.adjoin ℂ
        ({Polynomial.X ^ p, Polynomial.X ^ q} : Set (Polynomial ℂ)))) := by
  sorry

end OMA.S_mo_45318
