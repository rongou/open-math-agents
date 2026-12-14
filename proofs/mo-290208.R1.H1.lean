import OMAReductions.R_mo_290208_R1

-- Step mo-290208.R1.H1: hypothesis H1 of reduction mo-290208.R1
-- Credit: @MatEE404
-- H1 := the finite transition certificate for one through five labels.
-- Proof: the reduction file proves it as finite_certificate (kernel-checked enumeration).

theorem OMA.solution : OMA.R_mo_290208_R1.H1 := OMA.R_mo_290208_R1.finite_certificate
