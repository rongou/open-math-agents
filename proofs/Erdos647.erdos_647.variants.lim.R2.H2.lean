import OMAReductions.R_Erdos647_erdos_647_variants_lim_R2

-- Step Erdos647.erdos_647.variants.lim.R2.H2: hypothesis H2 of reduction Erdos647.erdos_647.variants.lim.R2
-- Credit: @experimental-penguin
-- H2 := (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ ⨆ k : Fin n, σ 0 (k : ℕ) + (k : ℕ) - n) →   atTop.Tendsto (fun n ↦ ⨆ m : Fin n, σ 0 m + m - n) atTop

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R2.H2 := by
  intro h
  rw [Filter.tendsto_atTop_atTop]
  intro M
  exact h M
