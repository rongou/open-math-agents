import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R1_H3_R1.H2 :=
  fun q hq _ E hE => div_pos hE (by exact_mod_cast (by omega))
