import Mathlib

/-!
# Lifting a determinant map

Source: https://mathoverflow.net/questions/292690
Credit: @chalu72

The question (posed by Igor Rivin): suppose I give you a continuous function `f : ℝⁿ → ℝ`. Is it
true that there exists a (`C²`) function `g : ℝⁿ → ℝ` such that `det(Hess(g)) = f` (where `Hess`
is the Hessian)?

`main` is the affirmative answer for every `n ≥ 1` and every continuous `f`.

Reading of the source:
* `ℝⁿ` is `Fin n → ℝ` with `n ≥ 1`; for `n = 0` the determinant of the empty matrix is 1 and the
  question is void;
* the Hessian of `g` at `x` is the matrix of second partial derivatives, with entry `(i, j)` the
  derivative in the direction of the `j`-th basis vector of the `i`-th partial derivative of `g`;
  for a `C²` function it is symmetric;
* the equation holds at every point of `ℝⁿ`.

The page has no answer. The comments relate the question to the Monge-Ampère equation and say
that very little is known when `f` is not assumed positive.
-/

namespace OMA.S_mo_292690

/-- The Hessian matrix of `g` at `x`: the matrix of second partial derivatives. -/
noncomputable def hessian {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) x (Pi.single j 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ f : (Fin n → ℝ) → ℝ, Continuous f →
      ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 g ∧ ∀ x, (hessian g x).det = f x := by
  sorry

end OMA.S_mo_292690
