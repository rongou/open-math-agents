import Mathlib
/-! # Any ways to Simplify Daboussi's Argument for Prime Number Theorem?
https://mathoverflow.net/questions/219705

Index the nonzero terms of the restricted Möbius sum by their sets of prime factors.
For any finite set P of allowed primes (in particular the primes below y), this
is the exact value of the integral in the question. Squarefree integers supported
on P are the products indexed by S in P.powerset, with Möbius value (-1)^|S|;
all other terms vanish. -/
namespace OMA.S_mo_219705
open MeasureTheory
open scoped BigOperators
theorem main : ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    (∫ t : ℝ in Set.Ici 1, ∑ S ∈ P.powerset,
      (if ((∏ p ∈ S, p : ℕ) : ℝ) ≤ t then (-1 : ℝ)^S.card else 0) * t ^ (-2 : ℝ)) =
      ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by sorry
end OMA.S_mo_219705
