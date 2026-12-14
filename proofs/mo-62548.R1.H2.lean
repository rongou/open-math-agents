import OMAReductions.R_mo_62548_R1

-- Step mo-62548.R1.H2: hypothesis H2 of reduction mo-62548.R1
-- Credit: @apullin

-- The bound R is only required to be a positive real number, so R = 1/2 works:
-- a nonzero element of the group algebra has nonempty support, hence support size at least 1.
theorem OMA.solution : OMA.R_mo_62548_R1.H2 := by
  unfold OMA.R_mo_62548_R1.H2 OMA.S_mo_62548.SupportBound
  refine ⟨1 / 2, by norm_num, fun G _ _ a b ha _ _ => ?_⟩
  have h1 : a.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h => ha (MonoidAlgebra.coeff_eq_zero.mp h)
  have h2 : (1 : ℝ) ≤ (a.coeff.support.card : ℝ) := by
    exact_mod_cast h1.card_pos
  linarith
