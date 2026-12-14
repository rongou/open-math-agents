import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

/-!
# Split width-36 seeds 46 to 70 into 4 parts

Source: https://oeis.org/A325480
Parent reduction: reductions/oeis-a325480.R1.H3.R2.H3.R1.lean.

H4 of the parent asks that the width-36 owner seeds 46 to 70 pass the modular
sieve. The kernel check of these seeds (free prime order with class kills) costs about
470 model seconds in total. One file for all of them stays inside the time limit but
needs about 8.51 GB of memory (measured), since memory grows with the kernel work done in a file.
The seeds are split into 4 ranges of about 112 to 127 model seconds each, so each
range can be checked in a file of about 6.5 GB.
-/

namespace OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1

open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

/-- Width-36 seeds 46 to 50. -/
def H1 : Prop := ∀ i < 51, 46 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 51 to 55. -/
def H2 : Prop := ∀ i < 56, 51 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 56 to 60. -/
def H3 : Prop := ∀ i < 61, 56 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 61 to 70. -/
def H4 : Prop := ∀ i < 71, 61 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H4 := by
  intro h1 h2 h3 h4 i hi h0
  by_cases a : i < 51
  · exact h1 i a (by omega)
  · by_cases b : i < 56
    · exact h2 i b (by omega)
    · by_cases c : i < 61
      · exact h3 i c (by omega)
      · exact h4 i (by omega) (by omega)

end OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1
