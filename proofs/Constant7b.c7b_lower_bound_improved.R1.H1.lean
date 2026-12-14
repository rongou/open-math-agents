import OMAReductions.R_Constant7b_c7b_lower_bound_improved_R1

-- Step Constant7b.c7b_lower_bound_improved.R1.H1: hypothesis H1 of reduction Constant7b.c7b_lower_bound_improved.R1
-- Credit: @circular-reference-101
-- H1 := (∃ μ : ℝ≥0, 2 < μ ∧ LiouvilleWith μ (Real.Gamma (1 / 4))) →   2 < Constant7b.C7b

open ENNReal NNReal in
theorem OMA.solution : OMA.R_Constant7b_c7b_lower_bound_improved_R1.H1 :=
  fun ⟨μ, hμ, hL⟩ => (by exact_mod_cast hμ : (2 : ℝ≥0∞) < μ).trans_le (le_sSup ⟨μ, hL, rfl⟩)
