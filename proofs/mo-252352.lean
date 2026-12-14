import OMAStatements.S_mo_252352

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hd : (X ^ 2 : ℝ[X]).natDegree = 2 * 1 := by simp
  have hc : (X ^ 2 : ℝ[X]).comp (-X) = X ^ 2 := by simp
  have hr : (X ^ 2 : ℝ[X]).roots.card = (X ^ 2 : ℝ[X]).natDegree := by
    simp [roots_X_pow]
  obtain ⟨q, hq, -, hpq⟩ := h 1 (X ^ 2) one_pos hd hc hr
  have hq0 : q.natDegree ≠ 0 := by omega
  have hX : (-X : ℝ[X]).natDegree ≠ 0 := by simp
  have hlc := congrArg leadingCoeff hpq
  rw [leadingCoeff_mul, leadingCoeff_comp hX] at hlc
  simp [hq] at hlc
  nlinarith [sq_nonneg q.leadingCoeff]
