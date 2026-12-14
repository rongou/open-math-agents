import Mathlib

/-!
# Does a discriminant condition on $f(x,y)$ imply that $f$ is weighted homogeneous?

Source: https://mathoverflow.net/questions/431454
Credit: @myonlinecode1988

The source: let `f = ∑_{i=0}^n f_i y^i ∈ ℂ[x,y]` (with `f_i ∈ ℂ[x]`, `f_0, f_n ≠ 0`) and let
`Disc_y ∈ ℂ[x]` be the discriminant of `f` with respect to `y`. The author expects that `f` is
weighted homogeneous (with possibly negative weights) if and only if
(1) `f_0` is a non-zero monomial in `x`, (2) `f_n` is a non-zero monomial in `x`,
(3) `Disc_y` is a non-zero monomial in `x`, and asks: is the direction `⇐` (known to be) true?

This is an open yes/no QUESTION of the source (the author only reports an impression), stated here
in its affirmative polarity: a proof or a disproof of `main` both settle it. Only the direction
`⇐` that the source asks about is formalized.

Conventions.
* `f` is an element of `ℂ[x][y]`, i.e. `Polynomial (Polynomial ℂ)`: the outer variable is `y`,
  the coefficients `f_i = f.coeff i` lie in `ℂ[x]`, and `n = f.natDegree`, so that
  `f_n = f.leadingCoeff`. The hypotheses `f_0 ≠ 0`, `f_n ≠ 0` are contained in (1) and (2).
* `Disc_y` is Mathlib's `Polynomial.discr f ∈ ℂ[x]` (Sylvester-matrix discriminant, equal to
  `1` when `n ≤ 1`).
* A non-zero monomial in `x` is `c * x ^ k` with `c ≠ 0`, `k : ℕ`.
* Weighted homogeneous with possibly negative weights: there are integer weights `wx`, `wy`
  for `x`, `y`, not both zero (with both zero every polynomial would qualify), and a degree
  `d : ℤ` such that every monomial `x ^ i * y ^ j` occurring in `f` has `wx * i + wy * j = d`.
  (Rational or real weights give the same notion, the condition being linear over `ℚ`.)
-/

namespace OMA.S_mo_431454

open Polynomial

/-- `p ∈ ℂ[x]` is a non-zero monomial: `p = c * x ^ k` with `c ≠ 0`. -/
def IsNonzeroMonomial (p : Polynomial ℂ) : Prop :=
  ∃ (k : ℕ) (c : ℂ), c ≠ 0 ∧ p = Polynomial.monomial k c

/-- `f ∈ ℂ[x][y]` is weighted homogeneous for some integer weights `(wx, wy) ≠ (0, 0)`
(negative weights allowed): all monomials `x ^ i * y ^ j` of `f` have the same weighted degree
`wx * i + wy * j`. -/
def IsWeightedHomogeneous (f : Polynomial (Polynomial ℂ)) : Prop :=
  ∃ wx wy d : ℤ, (wx ≠ 0 ∨ wy ≠ 0) ∧
    ∀ i j : ℕ, (f.coeff j).coeff i ≠ 0 → wx * (i : ℤ) + wy * (j : ℤ) = d

theorem main :
    ∀ f : Polynomial (Polynomial ℂ),
      IsNonzeroMonomial (f.coeff 0) →
      IsNonzeroMonomial f.leadingCoeff →
      IsNonzeroMonomial f.discr →
      IsWeightedHomogeneous f := by
  sorry

end OMA.S_mo_431454
