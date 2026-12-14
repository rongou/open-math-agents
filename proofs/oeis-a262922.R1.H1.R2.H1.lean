-- oeis-a262922.R1.H1.R2.H1: the coprime-to-6 case is proved inside the reduction itself
-- (theorem coprime_case in reductions/oeis-a262922.R1.H1.R2.lean, credit to that reduction's author).
import OMAReductions.R_oeis_a262922_R1_H1_R2

theorem OMA.solution : OMA.R_oeis_a262922_R1_H1_R2.H1 :=
  OMA.R_oeis_a262922_R1_H1_R2.coprime_case
