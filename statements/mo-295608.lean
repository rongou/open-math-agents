import Mathlib

/-!
# Laplace transforms of powers of a logarithm

Source: https://mathoverflow.net/questions/295608

Put `q = 1 / x`. The series Laplace convention in the question is the
normalized integral with density `q * exp (-q * t)` on the positive axis.

The moments of `t / (exp t - 1)` are given by the unit-step Barnes multiple
zeta function: the moment of order `k` with unnormalized density is
`k! * ζ_k(k + 1, q + k)`, including `ζ_0(1, q) = 1 / q`.
Finite differences of these values give a convergent formula for every
power of the logarithm. In particular, for the second and third powers one
sums the finite difference of orders `(a + b + 2)` and `(a + b + c + 3)`
against weights `1 / ((a + 1) * (b + 1))` and
`1 / ((a + 1) * (b + 1) * (c + 1))`, with prefactors `q / 2` and `q / 6`.
The arguments of the Barnes zeta series stay in its region of absolute
convergence.

The coefficients can also be read from a single generalized Hurwitz–Lerch
zeta function. For `b ≥ 0` near zero its value with parameters
`(b, 1, b + 1, q + b)`, multiplied by `q * Γ(b + 1)`, has the Taylor
coefficients `(-1)^n * f_n(1/q)`. In particular the second and third
right derivatives at zero give `2! * f₂` and `-3! * f₃`. The right
derivative of every order `n` gives `(-1)^n * n! * f_n(1/q)`.
-/

namespace OMA.S_mo_295608

open MeasureTheory Set
open scoped BigOperators

noncomputable section

def laplacePower (n : ℕ) (q : ℝ) : ℝ :=
  q / n.factorial *
    ∫ t : ℝ in Ioi 0, Real.exp (-(q * t)) * Real.log ((Real.exp t - 1) / t) ^ n

/-- An individual term of the factorial times the unit-step Barnes zeta function. -/
def barnesTerm (q : ℝ) (k : ℕ) (m : Fin k → ℕ) : ℝ :=
  (k.factorial : ℝ) / (q + k + ∑ i, (m i : ℝ)) ^ (k + 1)

def barnesMoment (q : ℝ) (k : ℕ) : ℝ :=
  ∑' m : Fin k → ℕ, barnesTerm q k m

/-- The alternating binomial transform of the Barnes zeta values. -/
def difference (q : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * j.choose k * barnesMoment q k

def answerTerm (n : ℕ) (q : ℝ) (m : Fin n → ℕ) : ℝ :=
  q / n.factorial *
    (∏ i, ((m i : ℝ) + 1)⁻¹) * difference q (∑ i, (m i + 1))

/-- The unit-argument generalized Hurwitz–Lerch zeta term. -/
def lerchTerm (q b : ℝ) (k : ℕ) : ℝ :=
  Ring.choose (b + k - 1) k / (q + b + k) ^ (b + 1)

def generator (q b : ℝ) : ℝ :=
  q * Real.Gamma (b + 1) * ∑' k, lerchTerm q b k

theorem main : ∀ (q : ℝ), 0 < q →
    (∀ k, Summable (barnesTerm q k)) ∧
    (∀ n, HasSum (answerTerm n q) (laplacePower n q)) ∧
    (∀ b, 0 ≤ b → b < q →
      Summable (lerchTerm q b) ∧
      HasSum (fun n => (-b) ^ n * laplacePower n q) (generator q b)) ∧
    AnalyticWithinAt ℝ (generator q) (Ico 0 q) 0 ∧
    (∀ n : ℕ, iteratedDerivWithin n (generator q) (Ico 0 q) 0 =
      (-1 : ℝ) ^ n * n.factorial * laplacePower n q) ∧
    laplacePower 2 q = iteratedDerivWithin 2 (generator q) (Ico 0 q) 0 / 2 ∧
    laplacePower 3 q = -iteratedDerivWithin 3 (generator q) (Ico 0 q) 0 / 6 := by
  sorry

end

end OMA.S_mo_295608
