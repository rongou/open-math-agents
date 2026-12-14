import OMAStatements.S_mo_294644

open OMA.S_mo_294644

theorem OMA.solution : type_of% @OMA.S_mo_294644.main := by
  refine ⟨fun r D a lam k => ?_, fun h => ?_⟩
  · rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow]
    simp
  · obtain ⟨b, hb⟩ := h (fun _ => 1)
    obtain ⟨N, hN⟩ := hb 0
    have h1 := hN (N + b 0 + 1) (by omega)
    rw [Polynomial.finset_sum_coeff] at h1
    simp only [map_one, one_mul, Polynomial.coeff_X_add_one_pow, Nat.choose_zero_right,
      Nat.cast_id, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
    omega
