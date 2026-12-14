import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1.H2.R3.H1: a set in ZMod p without k-term progressions has at most 2 r_k(M) elements when p is at most 2M (lift to residues, then split the interval in two blocks); this is the lemma prove_H1 already proved inside the reduction file
-- Credit: @jacobtop-tcg
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1.H2.R3.lean

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3.prove_H1
