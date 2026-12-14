import OMAStatements.S_mo_361947

open OMA.S_mo_361947

-- Two circles, X = 0, c = 0 on the first and 1 on the second: the function 1 on the first circle
-- and 0 on the second is an eigenfunction for eigenvalue 0, so no positive principal eigenvalue exists.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361947.main) := fun h =>
  have s (a : Fin 2 → ℝ) : SmoothPeriodic fun i _ => a i := fun _ => ⟨contDiff_const, fun _ => rfl⟩
  let ⟨e, he, hp⟩ := h 2 _ _ (s 0) (s (↑)) (by simp) ⟨1, 0, by simp⟩
  not_le.2 he (hp.1.2 0 ⟨_, s (1 - ↑·), (by simpa using congrFun₂ · 0 0), fun i _ => by fin_cases i <;> simp [ellipticOperator]⟩)
