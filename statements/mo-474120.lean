import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# What do we know about efficiently finding a solution to a system of multivariate polynomials over finite fields?

Source: https://mathoverflow.net/questions/474120 (second comment on the question).
Credit: @yhay81

In the second comment on the question, the commenter notes that for a univariate polynomial
`f ∈ 𝔽_q[X]` over a finite field of order `q`, one can check whether `f` has a root in `𝔽_q`
by taking `gcd(f, X^q - X)`.

We state this root-detection criterion for any finite field `F` with `q = Fintype.card F`
and any nonzero polynomial `f : Polynomial F`: `f` has a root in `F` if and only if
`(EuclideanDomain.gcd f (Polynomial.X ^ q - Polynomial.X)).natDegree ≥ 1` (equivalently,
`¬ IsUnit (EuclideanDomain.gcd f (Polynomial.X ^ q - Polynomial.X))`).

Not stated here: complexity of deterministic or randomized search algorithms for
multivariate polynomial systems over finite fields.
-/

namespace OMA.S_mo_474120

open Polynomial

/-- Over any finite field `F` of size `q`, a nonzero polynomial `f : F[X]` has a root in `F`
iff `gcd(f, X^q - X)` has degree at least 1 (equivalently, is not a unit). -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (f : Polynomial F),
      f ≠ 0 →
      ((∃ a : F, f.eval a = 0) ↔
        1 ≤ (EuclideanDomain.gcd f (X ^ Fintype.card F - X)).natDegree) ∧
      ((∃ a : F, f.eval a = 0) ↔
        ¬ IsUnit (EuclideanDomain.gcd f (X ^ Fintype.card F - X))) := by
  sorry

end OMA.S_mo_474120
