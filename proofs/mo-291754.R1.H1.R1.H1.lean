import OMAReductions.R_mo_291754_R1_H1_R1

-- Step mo-291754.R1.H1.R1.H1: the proposed radius is non-negative.

theorem OMA.solution : OMA.R_mo_291754_R1_H1_R1.H1 := by
  unfold OMA.R_mo_291754_R1_H1_R1.H1
  exact Real.sqrt_nonneg 74
