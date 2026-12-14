import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Few questions about the algebraic cycles and the conjectures of Beilinson and Tate

Source: https://mathoverflow.net/questions/336174 (comment on the question by Matthias Wendt:
the Chow ring of the flag variety `GL_n / B` is presented as the quotient of the polynomial ring
in `n` variables by the ideal of nonconstant symmetric polynomials, yielding a graded free module
of rank `n!`).
Credit: @yhay81

We formalize the `n = 2` case over any commutative ring `R`: the coinvariant `R`-algebra
`MvPolynomial (Fin 2) R ⧸ Ideal.span {X 0 + X 1, X 0 * X 1}` (quotient by the elementary
symmetric polynomials in two variables) is isomorphic as an `R`-algebra to
`R[X] ⧸ Ideal.span {X ^ 2}` (which is free of rank `2! = 2` over `R`).

Not stated here: the general `n` rank `n!` theorem, the identification with `CH*(GL_n / B)`, or
the three Beilinson-Tate questions in the question body.
-/

open scoped Polynomial

namespace OMA.S_mo_336174

theorem main :
    ∀ (R : Type) [CommRing R],
      Nonempty
        ((MvPolynomial (Fin 2) R ⧸
            Ideal.span ({MvPolynomial.X 0 + MvPolynomial.X 1,
              MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) R)))
          ≃ₐ[R]
         (R[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set R[X]))) := by
  sorry

end OMA.S_mo_336174
