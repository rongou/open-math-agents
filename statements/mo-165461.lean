import Mathlib

/-!
# Limit of a hypergeometric integral

Source: https://mathoverflow.net/questions/165461
Credit: @bufoproover

Let n, N, and T be positive integers with N = choose(n, 2) and
3 ≤ n ≤ T ≤ N. Let F(u) = ₂F₁(−T, N + 1; N + 2 − T; u), the ordinary
Gauss hypergeometric function. Its series terminates and includes the
terms indexed by k = 0 through k = T.

For real z > 0, define P(z) to be z^(N + 1 − T) times the integral from 0
to 1 of
`(1 − t²)^(n − 2) / (1 − (1 − z)t)^(N + 1) * F(tz / (1 − (1 − z)t))`
with respect to t. Evaluate the limit of P(z) as z tends to zero. The
limit is taken from the right, where the defining real integral applies;
no value of P at zero is needed. Both integrals use Lebesgue measure.

The requested integral expression is the integral from 0 to 1 of
`u^(N − T) * (1 − u)^(T − 1) * F(u)` with respect to u, multiplied by the
coefficient of x^(T + 1 − n) in the real polynomial
`(1 + x)^(N + 3 − 2n) * (2 + x)^(n − 2)`. Coefficients are indexed by
degree, with the constant term at index zero.
-/

namespace OMA.S_mo_165461

noncomputable abbrev F (N T : ℕ) (u : ℝ) : ℝ :=
  ordinaryHypergeometric (-(T : ℝ)) ((N : ℝ) + 1) ((N : ℝ) + 2 - (T : ℝ)) u

noncomputable def P (n N T : ℕ) (z : ℝ) : ℝ :=
  z ^ (N + 1 - T) *
    (∫ (t : ℝ) in 0..1,
      (1 - t ^ 2) ^ (n - 2) / (1 - (1 - z) * t) ^ (N + 1) *
        F N T (t * z / (1 - (1 - z) * t)))

def Claim : Prop :=
    ∀ n N T : ℕ, N = n.choose 2 → 3 ≤ n → n ≤ T → T ≤ N →
      Filter.Tendsto (P n N T) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds
          ((((1 + Polynomial.X : Polynomial ℝ) ^ (N + 3 - 2 * n)) *
              (2 + Polynomial.X) ^ (n - 2)).coeff (T + 1 - n) *
            (∫ (u : ℝ) in 0..1, u ^ (N - T) * (1 - u) ^ (T - 1) * F N T u)))


theorem main : Claim := by
  sorry

end OMA.S_mo_165461
