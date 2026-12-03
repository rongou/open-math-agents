import Mathlib

/-!
Source: https://mathoverflow.net/questions/436641
Credit: @futurum-dev

In Apostol's proof the imaginary part t is chosen using n. Can the cutoff for
the tail of the product of |1 - p^(-s)| be chosen independently of t?
The answer is yes for each fixed real part σ > 1. After omitting the first n
primes, the tail differs from 1 by less than ε for all t as soon as n ≥ N.
Mathlib numbers the primes starting at index zero.
-/

namespace OMA.S_mo_436641

theorem main : ∀ σ : ℝ, 1 < σ → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ,
      |(∏' k : ℕ, ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^
        (-((σ : ℂ) + t * Complex.I))‖) - 1| < ε := by
  sorry

end OMA.S_mo_436641
