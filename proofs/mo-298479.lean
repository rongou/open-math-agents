import OMAStatements.S_mo_298479

open OMA.S_mo_298479

/-- Enumerate the four ordered samples of two fair draws without appealing to probability bounds. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298479.main) := by
  intro claim
  have two (f : (Fin 2 → Fin 2) → ℝ) :
      ∑ x, f x = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp f, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]
  have one (f : (Fin 1 → Fin 2) → ℝ) :
      ∑ x, f x = f (fun _ => 0) + f (fun _ => 1) := by
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp f, Fin.sum_univ_two]
    rfl
  have singles : ∀ x : Fin 2 → Fin 2, K1 x = if x 0 = x 1 then 0 else 2 := by decide
  have counts : ∀ (y : Fin 1 → Fin 2) i, B y i = if y 0 = i then 1 else 0 := by decide
  have h := claim 2 2 (fun _ => 1 / 2) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_two]) (by decide)
  norm_num [expect, two, one, Fin.prod_univ_two, Fin.sum_univ_two, singles, counts,
    Function.update] at h
