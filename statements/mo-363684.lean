import Mathlib

/-!
# A complex analytic interpretation of multiplicity on the special fiber of a flat family

Source: https://mathoverflow.net/questions/363684
Credit: @pankajarm

What is stated: a counterexample showing that the answer to the question
(does the degree m of pi restricted to a transversal holomorphic disk through a general
point p of Z always equal the multiplicity of Z?) is no in general.
Take X = {y^2 = t^2 x} in C^3 (coordinates x = X 0, y = X 1, t = X 2) with pi = t.
(1) The special fibre X_0 is cut out by the ideal (y^2 - t^2 x, t) = (y^2, t), and
(2) y is not in (y^2, t): so X_0 is the line Z = {y = t = 0} counted with multiplicity 2.
(3) The holomorphic disk gamma(s) = (1, s, s) lies in X, passes through the point
p = (1, 0, 0) of Z with velocity (0, 1, 1), which is not tangent to Z (transversal),
and pi(gamma(s)) = s, so m = 1, which differs from the multiplicity 2.
Reading choices: the multiplicity of Z is read as the length of the special fibre along
Z, here visible from the ideal (y^2, t) of X_0; X is irreducible and flat over the
t-line (t is a nonzerodivisor modulo the irreducible y^2 - t^2 x), and every point of
Z with x nonzero looks like p. X is not normal along Z (two smooth sheets
y = t sqrt(x), y = -t sqrt(x) meet there); for normal X the equality does hold, so
a counterexample must use a non-normal total space. Irreducibility and flatness are
not part of the Lean statement.
Asks left out: none beyond the yes/no question (the motivating example is not restated).
How it is settled: refuted by this explicit example, proved in the proof file.
-/

namespace OMA.S_mo_363684

open MvPolynomial

theorem main :
    let P : MvPolynomial (Fin 3) ℂ := X 1 ^ 2 - X 2 ^ 2 * X 0
    Ideal.span {P, X 2} = Ideal.span {X 1 ^ 2, X 2} ∧
    (X 1 : MvPolynomial (Fin 3) ℂ) ∉ Ideal.span {X 1 ^ 2, X 2} ∧
    ∃ γ : ℂ → (Fin 3 → ℂ), Differentiable ℂ γ ∧ γ 0 = ![1, 0, 0] ∧
      HasDerivAt γ ![0, 1, 1] 0 ∧
      (∀ s, eval (γ s) P = 0) ∧ (∀ s, γ s 2 = s) := by sorry

end OMA.S_mo_363684
