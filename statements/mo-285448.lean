import Mathlib

/-!
# A power saving in the ternary Goldbach asymptotic

Source: https://mathoverflow.net/questions/285448
The two functions below are the ordered von Mangoldt sum and the standard
ternary singular series in Vinogradov's formula for odd integers.
-/

namespace OMA.S_mo_285448

open ArithmeticFunction

/-- Ordered positive triples whose sum is `N`, weighted by the von Mangoldt function. -/
noncomputable def weightedTriples (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a-1),
    vonMangoldt a * vonMangoldt b * vonMangoldt (N-a-b)

/-- Vinogradov's singular series, as a product of the local factors over all primes. -/
noncomputable def singularSeries (N : ℕ) : ℝ :=
  ∏' p : Nat.Primes, if (p : ℕ) ∣ N then 1 - 1 / ((p : ℕ) - 1 : ℝ)^2
    else 1 + 1 / ((p : ℕ) - 1 : ℝ)^3

/-- Does some fixed positive power saving hold as the odd integer `N` tends to infinity? -/
theorem main :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, Odd N →
        |weightedTriples N - singularSeries N * (N : ℝ)^2 / 2| ≤ C * (N : ℝ)^(2-δ) := by
  sorry

end OMA.S_mo_285448
