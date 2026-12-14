import OMAStatements.S_mo_199705
open NumberField OMA.S_mo_199705
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199705.main) := by
 intro h
 let K := CyclotomicField 3 ℚ
 haveI : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
 have d : Module.finrank ℚ K = 2 := IsCyclotomicExtension.finrank (n := 3) K (Polynomial.cyclotomic.irreducible_rat (by decide))
 have c : (discr K).natAbs = 3 := by
  rw [IsCyclotomicExtension.Rat.discr_prime (p := 3)]; decide
 obtain ⟨L, _, _, _, r, u⟩ := h K (by omega) 2 (by decide)
 have l := Module.finrank_mul_finrank ℚ K L
 rw [d, r] at l
 have b := abs_discr_ge (K := L) (by omega)
 unfold UnramifiedFinite at u
 rw [c, r] at u
 have i : |discr L| = 9 := by rw [← Int.natCast_natAbs, u]; decide
 rw [← l, i] at b
 have p : (9/4)^4 ≤ (3*Real.pi/4)^4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 4
 norm_num at b p
 linarith
