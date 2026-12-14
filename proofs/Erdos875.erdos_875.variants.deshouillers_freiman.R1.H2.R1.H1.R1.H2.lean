import OMAReductions.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2_R1_H1_R1
import Mathlib

-- Step H2 of reduction Erdos875.erdos_875.variants.deshouillers_freiman.R1.H2.R1.H1.R1 (Erdos Problem 875): the number of sums of r distinct elements.
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Claim: a set B of naturals has at least r (|B| - r) + 1 sums of r distinct elements.
-- Shorter version: reuse card_rSums_ge from the merged root reduction file (credit @schulzee).

namespace OMA.P_Erdos875_DF_RS

end OMA.P_Erdos875_DF_RS

theorem OMA.solution : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2_R1_H1_R1.H2 :=
  fun B r hr => OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1.card_rSums_ge B r hr
