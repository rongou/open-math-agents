import Mathlib

/-!
# Characterizing non-zero polynomials on semialgebraic sets: a kind of positivstellensatz generalization

Source: https://mathoverflow.net/questions/398021
Credit: @marcusbuffett

On a compact basic closed semialgebraic set, nonvanishing is equivalent to
strict positivity after multiplication by a polynomial sign separator.
The multiplier can be chosen to approximate the sign uniformly, including
when the sign differs among components. Positivity of the product can
then be tested with a positivity certificate valid for the set.
-/

open MvPolynomial

namespace OMA.S_mo_398021

theorem main : ∀ (n m : ℕ) (g : Fin m → MvPolynomial (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ),
    let S : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ eval x (g i)}
    IsCompact S →
    ((∀ x ∈ S, eval x p ≠ 0) ↔
      ∃ q : MvPolynomial (Fin n) ℝ, ∀ x ∈ S, 0 < eval x (p * q)) := by
  sorry

end OMA.S_mo_398021
