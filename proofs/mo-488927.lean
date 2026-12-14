import OMAStatements.S_mo_488927
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_488927.main := by
  intro c₁ c₂ r₁ r₂ h₁ h₂
  have hA : Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂) ↔ r₁ + r₂ ≤ dist c₁ c₂ :=
    disjoint_ball_ball_iff h₁ h₂
  have hB : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔
      dist c₁ c₂ ≤ r₁ + r₂ := by
    rw [← Set.not_disjoint_iff_nonempty_inter,
      disjoint_closedBall_closedBall_iff h₁.le h₂.le, not_lt]
  refine ⟨hA, hB, fun hd => ?_⟩
  rw [hB]
  have := hA.1 hd
  constructor
  · intro h; linarith
  · intro h; linarith
