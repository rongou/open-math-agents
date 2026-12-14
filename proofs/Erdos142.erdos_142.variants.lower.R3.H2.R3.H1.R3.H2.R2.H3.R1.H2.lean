import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1
import Mathlib

/-!
# Positive density

Step H2 of reduction R3.H2.R2.H1.R1.H1.R2.H3.R1 of Erdős 142 (reduction by @JordiPosthumus): for
q ≥ 2 and E ⊆ ZMod q with |E| > 0, the density |E| / q is positive. Immediate.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1.H2 := by
  intro q hq _ E h
  exact div_pos h (by exact_mod_cast (show 0 < q by omega))
