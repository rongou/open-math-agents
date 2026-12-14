import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.Polynomial.Basic

/-!
# Generating polynomial and symmetry of elementary symmetric polynomials

Source: https://mathoverflow.net/questions/223687 (question body).
The question expands Schubert polynomials in terms of elementary symmetric polynomials
`e_i^j` in `x_1, ..., x_j` and asks about the resulting expansion coefficients `a_u^v`.

Conventions: Over any commutative ring `R` and `n : ℕ`, `MvPolynomial.esymm (Fin n) R k`
is the `k`-th elementary symmetric polynomial in `n` variables `x_0, ..., x_{n-1}`. We
prove the generating-function identity
`∏ i : Fin n, (X + C (MvPolynomial.X i)) = ∑ k ∈ Finset.range (n + 1), C (esymm (Fin n) R k) * X ^ (n - k)`
in `Polynomial (MvPolynomial (Fin n) R)`, and that each `MvPolynomial.esymm (Fin n) R k`
is symmetric (`MvPolynomial.IsSymmetric`).

Credit: @yhay81

Not stated: Schubert polynomials, universal / quantum Schubert polynomials, and the
question's open inquiry about the coefficients `a_u^v`.
-/

namespace OMA.S_mo_223687

theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ),
      (∏ i : Fin n, (Polynomial.X + Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) R))) =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (MvPolynomial.esymm (Fin n) R k) * Polynomial.X ^ (n - k) ∧
      ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)),
        MvPolynomial.rename σ (MvPolynomial.esymm (Fin n) R k) =
          MvPolynomial.esymm (Fin n) R k := by
  sorry

end OMA.S_mo_223687
