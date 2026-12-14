import Mathlib

/-!
# Degenerate monic integer cubics
Source: https://mathoverflow.net/questions/199185

The asker wants a classification of monic integer polynomials `f` having two nonzero roots
`α ≠ β` whose ratio is a root of unity (the characteristic polynomials of degenerate
linear recurrences), beyond the order-two list of Ribenboim.

Claim (order three, irreducible case): a monic cubic `f ∈ ℤ[X]`, irreducible over `ℚ`, has two
distinct complex roots whose ratio is a root of unity if and only if `f = X^3 + c` for some
integer `c` (so the degenerate irreducible cubics are exactly the pure cubics `X^3 + c`,
with `c` not plus or minus a perfect cube).
-/

open Polynomial

namespace OMA.S_mo_199185

theorem main : ∀ f : ℤ[X], f.Monic → f.natDegree = 3 →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    ((∃ α β : ℂ, α ≠ β ∧ aeval α f = 0 ∧ aeval β f = 0 ∧ IsOfFinOrder (α / β)) ↔
      ∃ c : ℤ, f = X ^ 3 + C c) := by
  sorry

end OMA.S_mo_199185
