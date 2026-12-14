import OMAStatements.S_mo_427329

/- Crux: For every f : ℝ × ℝ → ℝ and every p : ℝ × ℝ,
   ContDiff ℝ (⊤ : WithTop ℕ∞) f implies AnalyticAt ℝ f p.
   The top regularity order of WithTop ℕ∞ is the analytic order. -/

theorem OMA.solution : type_of% @OMA.S_mo_427329.main := by
  intro f hf _ _ _ _ p
  exact hf.contDiffAt.analyticAt
