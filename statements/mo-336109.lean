import Mathlib

namespace OMA.S_mo_336109

open scoped BigOperators RatFunc

/-- The divisor-sum Fourier series in equation (1) of Zudilin's paper.
The two arguments are the exponent on each divisor and the multiplier of the sum. -/
noncomputable def ramanujanSeries (exponent : ℕ) (multiplier : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    if n = 0 then 1 else multiplier * ∑ d ∈ n.divisors, (d : ℂ) ^ exponent

/-- Substitution of q² for q in a formal power series. -/
noncomputable def substituteSquare (series : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    if 2 ∣ n then PowerSeries.coeff (n / 2) series else 0

noncomputable def P₂ : LaurentSeries ℂ :=
  let P := ramanujanSeries 1 (-24)
  algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (P + 2 * substituteSquare P) / 3

noncomputable def Q₂ : LaurentSeries ℂ :=
  let Q := ramanujanSeries 3 240
  algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (Q + 4 * substituteSquare Q) / 5

noncomputable def R₂ : LaurentSeries ℂ :=
  let R := ramanujanSeries 5 (-504)
  algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (R + 8 * substituteSquare R) / 9

/--
LWW asks whether the three level-2 Fricke Fourier series are algebraically
independent over ℂ(q). https://mathoverflow.net/questions/336109

The question sets q = exp(π i τ) for τ in the upper half-plane. This parameter
ranges over the punctured unit disk. The opening display defines P₂, Q₂, R₂
using P, Q, R, which are the series in equation (1) of the cited paper.
https://www.math.ru.nl/~zudilin/PS/ramanujan03.pdf

The formal indeterminate is q, and RatFunc ℂ is ℂ(q) under its canonical
embedding in the Laurent series field. The Fourier series converge on the
unit disk since their divisor-sum coefficients grow at most polynomially.
Clearing rational denominators and using uniqueness of Taylor expansion
identifies identities of these functions with identities of their series.

Not stated here: Proposition 7 is mentioned by analogy at level 3. The
identities involving y₀, y₁, y₂ and Corollary 2 are background to the level-2
question, whose series are specified by the opening display.

An exact rational computation compared divisor sums with the expansion of
the corresponding Lambert series through q⁷. The coefficients from q⁰
through q³ were (1, −8, −40, −32), (1, 48, 624, 1344), and
(1, −56, −2296, −13664) for P₂, Q₂, and R₂, respectively.
-/
theorem main :
    AlgebraicIndependent (RatFunc ℂ) (![P₂, Q₂, R₂] : Fin 3 → LaurentSeries ℂ) := by
  sorry

end OMA.S_mo_336109
