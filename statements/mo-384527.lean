import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rational points of a polynomial system and its sum-of-squares hypersurface

Source: https://mathoverflow.net/questions/384527 (question body, second bullet).

The question states that for a polynomial system `P_1(z_1, ..., z_m) = ... = P_n(z_1, ..., z_m) = 0`,
its rational points are in bijection with (in fact equal to) the rational points of the single
equation `P_1^2(z_1, ..., z_m) + ... + P_n^2(z_1, ..., z_m) = 0`.
Here `P : Fin n → MvPolynomial (Fin m) ℚ` and rational points are `z : Fin m → ℚ`.

Credit: @yhay81

Not stated: the broad open-ended question asking whether arithmetic geometry can help exhibit
rational points on higher-dimensional varieties outside these tricks.
-/

namespace OMA.S_mo_384527

/-- The rational zero locus of a finite system of rational polynomials equals the rational zero
locus of the sum of their squares. -/
theorem main :
    ∀ {m n : ℕ} (P : Fin n → MvPolynomial (Fin m) ℚ),
      {z : Fin m → ℚ | ∀ i, MvPolynomial.eval z (P i) = 0} =
      {z : Fin m → ℚ | MvPolynomial.eval z (∑ i, (P i) ^ 2) = 0} := by
  sorry

end OMA.S_mo_384527
