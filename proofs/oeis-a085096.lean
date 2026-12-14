import OMAStatements.S_oeis_a085096

-- 11 × 1120 + 1 = 12321 is palindromic. The ten smaller coefficients fail.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085096.main) := by
  intro h
  obtain ⟨j, l, u, e⟩ := h.2 1120 (by decide) rfl
  change _ = _ at e
  interval_cases j <;> revert e <;> decide
