import OMAStatements.S_mo_294378

open OMA.S_mo_294378
theorem OMA.solution : type_of% @OMA.S_mo_294378.main := by
  intro a b
  constructor
  · constructor
    · grind
    · rintro ⟨ha,hb⟩
      obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (a*b/6) (n := 5) (by decide)
      have ht0 : t ≠ 0 := by
        intro h; subst t; simp at ht
        exact (mul_ne_zero ha hb) (by simpa using ht.symm)
      refine ⟨6*t^2/a, t, div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ht0)) ha,
        ht0, ?_, ?_⟩
      · field_simp
      · field_simp
        linear_combination 6*ht
  · rintro x₀ m c ⟨hm,hc,_,he⟩
    have hprod : (0 : ℂ) ≠ -(m : ℂ) * (-(m : ℂ) - 1) * c 0 := by
      symm
      apply mul_ne_zero _ hc
      apply mul_ne_zero
      · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
      · have hp : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        exact fun h => hp (by linear_combination -h)
    have ha : a ≠ 0 := by
      intro ha
      have h := he m
      grind [shiftCoeff]
    have hm2 : m = 2 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · have heq := he m
        grind [shiftCoeff]
      · have heq := he 2
        simp [shiftCoeff,show ¬m ≤ 2 by omega,show 2 ≠ 2*m+2 by omega,
          show 2 ≠ 2*m+3 by omega,ha,hc,hm.ne',eq_comm (a := (0 : ℂ))] at heq
    subst m
    have h0 := he 2
    have h1 := he 3
    norm_num [shiftCoeff,Finset.sum_range_succ] at h0 h1
    grind
