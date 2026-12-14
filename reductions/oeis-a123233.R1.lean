import OMAStatements.S_oeis_a123233

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a123233.R1: sign changes of the Gram approximation error split into the two sides

A123233: `a n = prime(10^n) - round(R^{-1}(10^n))`, the error of the Riemann-Gram approximation of
the `10^n`-th prime. The entry conjectures that the sign changes infinitely often, stated as
`Set.Infinite {n | 0 < a n} ∧ Set.Infinite {n | a n < 0}`.

The two halves use different information:

* `H1` (positive side): infinitely many `n` with the prime larger than Gram's estimate. Its first
  instances are `n = 0` and `n = 6` (`1823`), and Gram's series is known to overshoot and undershoot
  in a way nobody has controlled.
* `H2` (negative side): infinitely many `n` with the prime smaller than the estimate; the entry notes
  negative terms look more frequent, but no proof follows from that.

`main` pairs the two halves of the conjunction.

-/

namespace OMA.R_oeis_a123233_R1

open OMA.S_oeis_a123233

/-- Infinitely many n with the prime above the Gram estimate. -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | 0 < a n}

/-- Infinitely many n with the prime below the Gram estimate. -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | a n < 0}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a123233.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a123233_R1
