import OMAReductions.R_mo_446494_R1

open Polynomial

theorem OMA.solution : OMA.R_mo_446494_R1.H1 := by
  intro α P Q integral h
  choose w hw using integral
  have cube (i : Fin 4) :
      (α i ^ 3).coeff 1 = 3 * ((w i 0 : ℚ) ^ 2 * (w i 1 : ℚ)) := by
    rw [pow_succ, pow_two, mul_coeff_one, mul_coeff_zero, mul_coeff_one, hw i 0, hw i 1]
    ring
  have eq := congrArg (fun f : Polynomial ℚ => f.coeff 1) h
  change (∑ i : Fin 4, α i ^ 3).coeff 1 =
    (C (P : ℚ) * X + C (Q : ℚ)).coeff 1 at eq
  rw [finsetSum_coeff, coeff_add, coeff_mul_X _ 0, coeff_C_zero] at eq
  simp only [cube, coeff_C, one_ne_zero, if_false, add_zero, ← Finset.mul_sum] at eq
  refine ⟨∑ i : Fin 4, w i 0 ^ 2 * w i 1, ?_⟩
  exact_mod_cast eq.symm
