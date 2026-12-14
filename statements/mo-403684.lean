import Mathlib

/-!
# Quadric cones with at least five variables are UFDs (Klein, Nagata)
Source: https://mathoverflow.net/questions/403684
The asker wants a reference for: if `Q` is a non-singular quadratic form over a field `k` of
characteristic different from 2 in `n ≥ 5` variables, then `k[X_1,...,X_n]/(Q)` is a UFD
(Klein, Nagata).  We prove it, with a complete argument, for every non-singular form that is
isotropic, written in the normal form `Q = X_0 X_1 + a_0 Y_0^2 + ... + a_{m-1} Y_{m-1}^2`
with all `a_j ≠ 0` (every non-singular isotropic form over a field of characteristic `≠ 2`
is equivalent to such a form; over an algebraically closed field every non-singular form is
isotropic).  The number of variables is `n = m + 2`, so `n ≥ 5` is `3 ≤ m`.
The statement: the quotient ring is a unique factorization monoid (it is automatically a domain).
-/

namespace OMA.S_mo_403684

open MvPolynomial

theorem main : ∀ (k : Type) [Field k], (2 : k) ≠ 0 → ∀ (m : ℕ), 3 ≤ m → ∀ (a : Fin m → k),
    (∀ j, a j ≠ 0) →
    IsDomain (MvPolynomial (Fin (m + 2)) k ⧸ Ideal.span
      {(X 0 * X 1 + ∑ j : Fin m, C (a j) * X j.succ.succ ^ 2 : MvPolynomial (Fin (m + 2)) k)}) ∧
    UniqueFactorizationMonoid (MvPolynomial (Fin (m + 2)) k ⧸ Ideal.span
      {(X 0 * X 1 + ∑ j : Fin m, C (a j) * X j.succ.succ ^ 2 : MvPolynomial (Fin (m + 2)) k)}) := by
  sorry

end OMA.S_mo_403684
