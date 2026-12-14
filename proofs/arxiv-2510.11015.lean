import OMAStatements.S_arxiv_2510_11015

open Filter
open OMA.S_arxiv_2510_11015

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_11015.main := by
  intro n event time _ _ hTime initial j t
  have hle : ∀ k : ℕ, queueLength event none initial k ≤ queueLength event (some j) initial k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [queueLength]
      cases event k with
      | arrival => dsimp only; omega
      | completion i =>
        dsimp only
        simp only [reduceCtorEq, ↓reduceIte]
        split_ifs <;> omega
  exact hle (eventCount time hTime t)
