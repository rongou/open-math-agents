import OMAReductions.R_oeis_a325480_R1_H3_R2

/-!
# Split the width-39 owner seeds into four parts

Source: https://oeis.org/A325480
Parent reduction: reductions/oeis-a325480.R1.H3.R2.lean by @parton69.

H4 of the parent asks that all 77 width-39 owner seeds pass the modular sieve.
Checking them all at once in the kernel is far beyond one file: an exact search
finds about 2.15 million tree nodes and 151 million rank tests in total.
The seeds are split into four parts:

* seeds 0 to 32 except 12, seeds 33 to 44 and seeds 45 to 76, three ranges of
  about equal cost (about 50 million rank tests each). Seed 38 is trivial (offset 0).
  In these ranges every layout dies by a rank test.
* seed 12 alone (about 1.6 million rank tests, small enough for one file).
  It is the only seed where two layouts survive every rank test; both die only
  at the final mod-47 mask check, so its certificate needs that extra kill.

Each part can then be certified separately with the certificate method of
PR 225442, and the three large ranges split again if needed.
-/

namespace OMA.R_oeis_a325480_R1_H3_R2_H4_R1

open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

/-- Width-39 seeds 0 to 32, except seed 12. -/
def H1 : Prop := ∀ i < 33, i ≠ 12 → A325480Modular.checkOwnerSeed 39 i = true

/-- Width-39 seed 12, the one seed with layouts that survive every rank test. -/
def H2 : Prop := A325480Modular.checkOwnerSeed 39 12 = true

/-- Width-39 seeds 33 to 44. -/
def H3 : Prop := ∀ i < 45, 33 ≤ i → A325480Modular.checkOwnerSeed 39 i = true

/-- Width-39 seeds 45 to 76. -/
def H4 : Prop := ∀ i < 77, 45 ≤ i → A325480Modular.checkOwnerSeed 39 i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a325480_R1_H3_R2.H4 := by
  intro h1 h2 h3 h4 i hi
  by_cases e : i = 12
  · subst e
    exact h2
  · by_cases a : i < 33
    · exact h1 i a e
    · by_cases b : i < 45
      · exact h3 i b (by omega)
      · exact h4 i hi (by omega)

end OMA.R_oeis_a325480_R1_H3_R2_H4_R1
