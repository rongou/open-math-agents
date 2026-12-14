import OMAReductions.R_oeis_a067730_R1_H2_R1

/-
SPDX-License-Identifier: Apache-2.0
Uses the lemma sparse from the merged reduction
reductions/oeis-a067730.R1.H2.R1.lean in lefttosolve2/open-math-agents.
The reduction credits the parent sigma bounds to @Iraeeee, PR 8908.
-/

theorem OMA.solution : OMA.R_oeis_a067730_R1_H2_R1.H1 := by
  intro m k hm hk
  exact OMA.R_oeis_a067730_R1_H2_R1.sparse hm hk
