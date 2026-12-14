import OMAStatements.S_mo_427762

open OMA.S_mo_427762

theorem OMA.solution : type_of% @OMA.S_mo_427762.main := by
  intro n C d _ h a old newA ho hn s t
  have hne (i : Fin n) : C + d i ≠ 0 := (h i).ne'
  apply mul_left_cancel₀ (show wt (fun i => C + d i) s t ≠ 0 by
    simp [wt, Finset.prod_ne_zero_iff, hne])
  rw [hn, ho, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_compl.mp hi
  simp only [Finset.mem_union, not_or] at hh
  simp only [wt, Finset.prod_insert hh.1, Finset.prod_insert hh.2]
  field_simp [hne i]
  ring
