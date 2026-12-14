import OMAStatements.S_mo_313840

open OMA.S_mo_313840

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313840.main) := by
  intro h
  obtain ⟨T, hT, u, P, V, h1, h2, h3, -⟩ :=
    h (fun _ => (1 : ℝ)) contDiff_const 1 1 0 one_pos one_pos
  have hX1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have e := (h1 1 hX1 0 hI0).2.2.2.2.1
  have a : derivWithin (u 1) (Set.Icc (0 : ℝ) T) 0 = 0 := by
    rw [derivWithin_congr (f := fun _ => (0 : ℝ)) (fun t ht => (h3 t ht).2.2.1)
      (h3 0 hI0).2.2.1]
    simp
  have b : derivWithin (fun y => P y 0) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    rw [derivWithin_congr (f := fun _ => (0 : ℝ)) (fun y hy => (h2 y hy).2)
      (h2 1 hX1).2]
    simp
  simp only at e
  rw [a, b] at e
  norm_num at e
