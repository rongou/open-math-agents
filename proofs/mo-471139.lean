import OMAStatements.S_mo_471139
open OMA.S_mo_471139

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471139.main) := by
  intro h
  have h₁ : countExcedance 1 = 1 := by decide +kernel
  have h₂ : countExcedance 2 = 3 := by decide +kernel
  have h₃ : countExcedance 3 = 1 := by decide +kernel
  have hleft : shifted 0 1 (block 1 1 0) = 1 := by
    change (countExcedance 3 : ℚ) = 1
    norm_num [h₃]
  have hright : proposal 1 1 0 0 1 = 7 := by
    norm_num [proposal, rowSum, coefficient, shifted, block, Finset.sum_range_succ,
      weight, h₁, h₂]
  have he := h 0 1 1 1 0 (by decide) (by decide)
  rw [hleft, hright] at he
  norm_num at he
