import OMAStatements.S_mo_229786

open OMA.S_mo_229786 MeasureTheory
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_229786.main := by
  intro Ω m0 μ _ 𝓕 f hf n ε
  have hsub : Submartingale (f ⊔ (0 : ℕ → Ω → ℝ)) 𝓕 μ :=
    hf.submartingale.sup (martingale_zero _ _ _).submartingale
  have hnonneg : (0 : ℕ → Ω → ℝ) ≤ f ⊔ (0 : ℕ → Ω → ℝ) := le_sup_right
  refine le_trans ?_ (maximal_ineq hsub hnonneg (ε := ε) n)
  gcongr
  exact Finset.sup'_le _ _ fun k hk =>
    le_trans (le_sup_left (a := f k ω) (b := (0 : ℝ))) <|
      Finset.le_sup' (f := fun k => (f ⊔ (0 : ℕ → Ω → ℝ)) k ω) <|
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
