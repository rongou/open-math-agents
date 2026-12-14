import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H1_R1
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R1.H1.R1
-- Credit: @muhuuh

/-!
H1 assumes both sieves: every prime 7 <= q <= 13000 dividing a = padicValNat 2 n lies in
R13 = {11597, ..., 12979} (inherited from the parent), and some prime 7 <= q <= 2600 divides a.
Such a q is at most 2600, so it is not in R13 (all its elements exceed 11000), and the
13000-sieve says q does not divide a: a contradiction. So the hypotheses of H1 are
inconsistent and any bound A works.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, fun n _ _ _ _ _ _ hy _ _ _ _ _ _ _ hK _ => ?_⟩
  obtain ⟨q, hq, h7, hle, hd⟩ := hy
  exact absurd hd (hK q hq h7 (by omega) (by
    intro hm
    simp at hm
    omega))
