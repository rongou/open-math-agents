import OMAReductions.R_oeis_a262922_R3
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H2.R2`

A finer reduction of the step `oeis-a262922.R3.H2` (even eventual period `T`).
It refines the period split of `oeis-a262922.R3.H2.R1` by isolating the small
even periods:

* `H1`: the full step at `T = 2`;
* `H2`: the full step at `T = 4`;
* `H3`: the remaining even case `T >= 6`.

The reduction is a case split on the eventual period.  (The all-false atom tail,
the other structural half, is eliminated in `R3.H2.R1`.)
-/

namespace OMA.R_oeis_a262922_R3_H2_R2

open OMA.S_oeis_a262922

/-- The full step at `T = 2`. -/
def H1 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    ¬ (∀ n ≥ N,
      ((sequence R u (n + 2)).gcd (n + 4) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 3)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 3) ≤ sequence R u (n + 1)))

/-- The full step at `T = 4`. -/
def H2 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    ¬ (∀ n ≥ N,
      ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨
          sequence R u (n + 9) ≤ sequence R u (n + 5)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 1)))

/-- The remaining even case `T >= 6`. -/
def H3 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 6 ≤ T → Even T →
    ¬ (∀ n ≥ N,
      ((sequence R u (n + T)).gcd (n + T + 2) ≠ 1 ∨
          sequence R u (n + T + 1 + T) ≤ sequence R u (n + T + 1)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 1 + T) ≤ sequence R u (n + 1)))

/-- **The reduction**: split the even period into `T = 2`, `T = 4` and `T >= 6`. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a262922_R3.H2 := by
  intro h1 h2 h3 R u T N hR hu hT heven hper
  by_cases hT2 : T = 2
  · subst hT2
    exact h1 R u N hR hu hper
  · by_cases hT4 : T = 4
    · subst hT4
      exact h2 R u N hR hu hper
    · have hT6 : 6 ≤ T := by
        obtain ⟨k, hk⟩ := heven
        omega
      exact h3 R u T N hR hu hT6 heven hper

end OMA.R_oeis_a262922_R3_H2_R2
