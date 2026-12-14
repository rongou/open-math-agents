import OMAReductions.R_oeis_a325480_R1_H3_R2

/-!
# Split the width-28 and width-30 owner seeds into four ranges

Source: https://oeis.org/A325480
Parent reduction: reductions/oeis-a325480.R1.H3.R2.lean by @parton69.

H2 of the parent asks that all 55 width-28 owner seeds and all 59 width-30 owner
seeds pass the modular sieve. A certificate for the sieve in its own prime order
(the method of PR 225442: every branch of the search is closed by one pivot that
rejects all cofactors) has 353,805 tree nodes and 7.1 million rank tests for
width 28, and 836,211 nodes and 19.5 million rank tests for width 30, with no
surviving layout. One certificate digit per node already exceeds the size of one
proof file, and replaying it takes about 105 minutes. The four parts below have
about equal cost (354, 280, 273 and 283 thousand nodes).
-/

namespace OMA.R_oeis_a325480_R1_H3_R2_H2_R1

open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

/-- All width-28 seeds. -/
def H1 : Prop := ∀ i < 55, A325480Modular.checkOwnerSeed 28 i = true

/-- Width-30 seeds 0 to 21. -/
def H2 : Prop := ∀ i < 22, A325480Modular.checkOwnerSeed 30 i = true

/-- Width-30 seeds 22 to 36. -/
def H3 : Prop := ∀ i < 37, 22 ≤ i → A325480Modular.checkOwnerSeed 30 i = true

/-- Width-30 seeds 37 to 58. -/
def H4 : Prop := ∀ i < 59, 37 ≤ i → A325480Modular.checkOwnerSeed 30 i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a325480_R1_H3_R2.H2 := by
  intro h1 h2 h3 h4
  refine ⟨h1, fun i hi => ?_⟩
  by_cases a : i < 22
  · exact h2 i a
  · by_cases b : i < 37
    · exact h3 i b (by omega)
    · exact h4 i hi (by omega)

end OMA.R_oeis_a325480_R1_H3_R2_H2_R1
