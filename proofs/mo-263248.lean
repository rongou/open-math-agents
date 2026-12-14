import OMAStatements.S_mo_263248

open OMA.S_mo_263248

private lemma jacobi_two_five : jacobiSym 2 5 = -1 := by
  rw [jacobiSym.at_two (by decide)]
  decide

private lemma jacobi_three_five : jacobiSym 3 5 = -1 := by
  have hmod : jacobiSym 3 5 = jacobiSym (-2) 5 := by
    rw [jacobiSym.mod_left 3 5, jacobiSym.mod_left (-2) 5]
    norm_num
  rw [hmod, show (-2 : ℤ) = (-1) * 2 from by norm_num, jacobiSym.mul_left,
      jacobiSym.at_neg_one (by decide), jacobi_two_five]
  decide

private lemma jacobi_four_five : jacobiSym 4 5 = 1 := by
  have h : (4 : ℤ) = 2 * 2 := by norm_num
  rw [h, jacobiSym.mul_left, jacobi_two_five]
  norm_num

private lemma lval_five : LValNegOne 5 = -2 / 5 := by
  have h5_mod : (5 % 4 = 1) = True := by decide
  simp only [LValNegOne, quadChar, h5_mod, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [jacobi_two_five, jacobi_three_five, jacobi_four_five]

private lemma lval_eight : LValNegOne 8 = -1 := by
  have h8_mod : (8 % 4 = 1) = False := by decide
  have h8_div : ((8 / 4) % 4 = 3) = False := by decide
  have h8_one : (8 / 8 : ℕ) = 1 := rfl
  simp only [LValNegOne, quadChar, h8_mod, h8_div, h8_one, ↓reduceIte, jacobiSym.one_right,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_263248.main := by
  intro p hp hdvd
  have hp_le : p - 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hp_cases : p = 2 ∨ p = 3 := by omega
  rcases hp_cases with rfl | rfl
  · refine ⟨8, ?_, ?_, ?_⟩
    · refine ⟨by decide, Or.inr ⟨by decide, ?_, Or.inl (by decide)⟩⟩
      exact (Nat.prime_iff.mp (by decide : Nat.Prime 2)).squarefree
    · rw [lval_eight]
      norm_num
    · rw [lval_eight]
      norm_num
  · refine ⟨5, ?_, ?_, ?_⟩
    · refine ⟨by decide, Or.inl ⟨by decide, ?_⟩⟩
      exact (Nat.prime_iff.mp (by decide : Nat.Prime 5)).squarefree
    · rw [lval_five]
      norm_num
    · rw [lval_five]
      norm_num
