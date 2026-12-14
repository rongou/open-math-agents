import Mathlib

namespace OMA.S_mo_445309

open Polynomial

/-- The denominator coefficient polynomials in the squared modulus. -/
noncomputable def a : ℕ → Polynomial ℤ
  | 0 => -1
  | 1 => 0
  | n + 2 =>
      4 * X * (1 - X) * derivative (a (n + 1)) +
        (↑(4 * (n + 1) : ℕ) : Polynomial ℤ) * X * a (n + 1) -
        (↑((2 * n + 2) * (2 * n + 1) : ℕ) : Polynomial ℤ) * X * a n

/-- The numerator coefficient polynomials in the squared modulus. -/
noncomputable def b : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 1 + X
  | n + 2 =>
      4 * X * (1 - X) * derivative (b (n + 1)) +
        (1 + (↑(4 * n + 5 : ℕ) : Polynomial ℤ) * X) * b (n + 1) -
        (↑((2 * n + 3) * (2 * n + 2) : ℕ) : Polynomial ℤ) * X * b n

noncomputable def denominator (k : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun d =>
    if d % 2 = 0 then
      -(-1 : ℂ) ^ (d / 2) * (a (d / 2)).eval₂ (Int.castRingHom ℂ) (k ^ 2) /
        (d.factorial : ℂ)
    else 0

noncomputable def numerator (k : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun d =>
    if d % 2 = 1 then
      (-1 : ℂ) ^ (d / 2) * (b (d / 2)).eval₂ (Int.castRingHom ℂ) (k ^ 2) /
        (d.factorial : ℂ)
    else 0

/-- The normalized Weierstrass numerator and denominator as formal germs at zero. -/
def IsWeierstrassExpansion (k : ℂ) (A B : PowerSeries ℂ) : Prop :=
  let D := PowerSeries.derivative ℂ
  let m := PowerSeries.C (k ^ 2)
  ∃ sn : PowerSeries ℂ,
    PowerSeries.coeff 0 sn = 0 ∧ PowerSeries.coeff 1 sn = 1 ∧
    D (D sn) = -(1 + m) * sn + 2 * m * sn ^ 3 ∧
    PowerSeries.coeff 0 A = 1 ∧ PowerSeries.coeff 1 A = 0 ∧
    B = A * sn ∧ A * D (D A) - (D A) ^ 2 = -m * B ^ 2

/--
japjap asked for the general terms of both coefficient sequences in the
Weierstrass expansion of Jacobi sn. https://mathoverflow.net/questions/445309

The polynomials `a` and `b` are the recurrences in Somos's answer to the linked
cross-post, written with polynomial differentiation and evaluated at `k ^ 2`.
https://math.stackexchange.com/a/4684803

The displayed series for A and B fix the signs and factorials and give
A(0) = 1, A'(0) = 0, B(0) = 0, B'(0) = 1. We set a₀ = −1 and a₁ = 0
so that the same even coefficient formula encodes the constant and quadratic
terms of A. The symbol k is the elliptic modulus, as in the question. The
complex Taylor germs allow the limiting moduli as well.

The relation B = A * sn expresses the displayed quotient at zero. The
Jacobi differential equation and the initial data determine sn. For the
normalized Weierstrass denominator the second logarithmic derivative is
−k² sn². This follows from the theta representation of Jacobi's epsilon
function and its derivative, after choosing the exponential factor that
makes A''(0) = 0 as in the displayed series. Clearing the unit denominator
A² gives the last equation in `IsWeierstrassExpansion`. The equation and the
initial data determine A coefficient by coefficient.
https://dlmf.nist.gov/22.13
https://dlmf.nist.gov/22.16#E15
https://dlmf.nist.gov/22.16#E30

The recurrence polynomials reproduced the question's a₂, a₃ and b₀, b₁, b₂
symbolically. Numerical checks through degree 12 at k² = 0, 1/4, 1/2, 1, 2
and −1 compared both series with independent Taylor coefficients from the
Jacobi differential equation and the first-order system for A and A'/A.

Not stated here: the global meromorphic quotient identity quoted as background.
The question asks for the general coefficients at zero.
-/
theorem main : ∀ k : ℂ, IsWeierstrassExpansion k (denominator k) (numerator k) := by
  sorry

end OMA.S_mo_445309
