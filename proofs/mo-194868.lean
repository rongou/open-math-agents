import OMAStatements.S_mo_194868

open OMA.S_mo_194868

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194868.main) := by
  intro h
  let g : Game 8 := .read (.inl 0) (.read (.inr 0) (.stop .draw) (.stop .bob)) (.stop .alice)
  apply h 1 3 (by norm_num) (by norm_num) 8
  refine ⟨g, ?_, ?_⟩
  · intro x y
    have hwin (u v : Input 8) : win g u v = (u 0 || v 0) := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp [win, outcome, g, hu, hv]
    have hsub : (Finset.univ.filter
          (fun i => neighborWin g x y i ≠ win g x y)) ⊆
        ({Sum.inl 0, Sum.inr 0} : Finset (Fin 8 ⊕ Fin 8)) := by
      intro i hi
      have hne := (Finset.mem_filter.1 hi).2
      cases i with
      | inl i =>
        by_contra hn
        have hn' : i ≠ 0 := by simpa using hn
        exact hne (by simp [neighborWin, hwin, toggle, hn'.symm])
      | inr i =>
        by_contra hn
        have hn' : i ≠ 0 := by simpa using hn
        exact hne (by simp [neighborWin, hwin, toggle, hn'.symm])
    have hcard : crossing g x y ≤ 2 := by
      simpa [crossing] using Finset.card_le_card hsub
    have hp : (8 : ℝ) ^ (1 / ((3 : ℝ) * 1)) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    change (crossing g x y : ℝ) ≤ (8 : ℝ) ^ (1 / ((3 : ℝ) * 1))
    rw [hp]
    exact_mod_cast hcard
  · refine ⟨fun _ => false, fun _ => false, fun _ => true, fun _ => true, ?_, ?_, ?_⟩
    · decide
    · norm_num [distance]
    · norm_num [distance]
