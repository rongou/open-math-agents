import OMAStatements.S_mo_54588

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54588.main) := by
  intro h
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  obtain ⟨r, hr, hb⟩ := h 3 P (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [P])
    (by intro i; fin_cases i <;> simp [P, Fin.sum_univ_three])
    ⟨0, rfl, by intro i hi; fin_cases i <;> simp [P] at hi ⊢⟩
  have hmem : (-1 : ℂ) ∈ ((P.map Complex.ofReal).charpoly.roots).erase 1 := by
    rw [Multiset.mem_erase_of_ne (by norm_num), Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    simp [P, Matrix.charpoly, Matrix.det_fin_three]
  linarith [hb _ hmem, norm_neg (1 : ℂ), norm_one (α := ℂ)]
