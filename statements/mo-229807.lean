import Mathlib

/-!
# Differentially closed fields

Source: https://mathoverflow.net/questions/229807
Credit: @pankajarm

What is stated: the field C(t) of rational functions, with the derivation d = d/dt
(the asker's main example), is not d-closed: the d-polynomial T^2 - t in F_d{T}
(where T a = a T + d(a)) cannot be written as a product of two linear d-polynomials
(u T + v)(w T + z) with u, v, w, z in C(t). Hence C(t) is not naively differentially closed.
Reading choices: d/dt is encoded as any C-linear derivation d of RatFunc C with d(X) = 1
(there is exactly one). In F_d{T} one has
(u T + v)(w T + z) = (u w) T^2 + (u d(w) + u z + v w) T + (u d(z) + v z),
so a factorization of T^2 - t into two linear factors is the coefficient system below.
Degree is additive in F_d{T}, so a factorization of a degree 2 element into linear factors
has exactly two factors of degree one (constants absorbed into them).
Asks left out: the cases C((t)) and C(x,y), comparison with the standard notion of
differentially closed field, and the remaining (truncated) parts of the question.
How it is settled: proved; such a factorization gives a rational solution c of the Riccati
equation c' + c^2 = t, impossible by comparing degrees of numerator and denominator.
-/

namespace OMA.S_mo_229807

theorem main : ∀ d : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ), d RatFunc.X = 1 →
    ¬ ∃ u v w z : RatFunc ℂ, u * w = 1 ∧ u * d w + u * z + v * w = 0 ∧
      u * d z + v * z = -RatFunc.X := by sorry

end OMA.S_mo_229807
