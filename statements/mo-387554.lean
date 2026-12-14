import Mathlib

/-!
# Brent's logarithm formula outside Wane's square

Source: https://mathoverflow.net/questions/387554
Asker: Wane

This states the claim in the section titled *An empirical result*.
At every point outside the indicated square in the original domain of the
formula, the principal logarithm equals pi divided by the principal
arithmetic-geometric mean of the squared theta values at the reciprocal.

The domain comes from the sentence after the first displayed formula, which
requires complex z off the nonpositive real axis and with modulus greater
than one. The final note specifies the principal branch of the logarithm.
The four listed vertices define a closed square, and outside is interpreted
as its strict exterior. The theta definitions sum over all integers.
The fractional exponent in theta₂ uses the principal complex power of
the reciprocal in that domain, and theta₃ uses integer powers.

The question gives the arithmetic and geometric updates and refers to
https://mathoverflow.net/questions/386363 for the definition of AGP.
That definition specifies the principal square root at every step, with the
nonnegative imaginary root on the negative real axis. AGP is represented
by the common limit of the two sequences. The denominator is required
to be nonzero so that the displayed quotient is defined.

Not stated here: the request for the exact largest validity region, since the
post supplies only an exterior inclusion as a concrete proposed domain.
The real formula and comparisons with the optimal AGM are background.

Numerical controls used theta sums with index ranges [−32, 32] and
[−64, 64] and 30 principal-root iterations. Both truncations gave agreement
between the principal logarithm and pi divided by the arithmetic iterate to
within 10⁻¹⁴ at −1−2i, 2, 1.10001+0.1i, 1.1+1.60001i, and −2.10001+0.001i.
At −0.4+i and 0.4+i, both inside the square, the absolute discrepancies
were about 1.93 and 1.99.
-/

namespace OMA.S_mo_387554

open Filter

noncomputable def theta₂ (q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (((n : ℂ) + 1 / 2) ^ (2 : ℕ))

noncomputable def theta₃ (q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (n ^ (2 : ℕ))

noncomputable def agpIter (a b : ℂ) : ℕ → ℂ × ℂ
  | 0 => (a, b)
  | n + 1 =>
    let (x, y) := agpIter a b n
    ((x + y) / 2, Complex.sqrt (x * y))

def IsAGP (a b m : ℂ) : Prop :=
  Tendsto (agpIter a b) atTop (nhds (m, m))

def validitySquare : Set ℂ :=
  {z | -(21 : ℝ) / 10 ≤ z.re ∧ z.re ≤ 11 / 10 ∧
    -(8 : ℝ) / 5 ≤ z.im ∧ z.im ≤ 8 / 5}

theorem main : ∀ z : ℂ, z ∈ Complex.slitPlane → 1 < ‖z‖ → z ∉ validitySquare →
    ∃ m : ℂ, IsAGP (theta₂ (1 / z) ^ 2) (theta₃ (1 / z) ^ 2) m ∧
      m ≠ 0 ∧ Complex.log z = (Real.pi : ℂ) / m := by
  sorry

end OMA.S_mo_387554

