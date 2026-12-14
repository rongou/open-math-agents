import OMAStatements.S_arxiv_2608_27055

-- Problem: Block reduction for the hold-out criterion
-- Upstream: formal-conjectures statements/arxiv-2608.27055.lean:0 (declaration OMA.S_arxiv_2608_27055.main)
-- Credit: @Faisven22

open scoped InnerProductSpace
open OMA.S_arxiv_2608_27055

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := by
  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  simp only [LinearMap.sub_apply]
  rw [norm_sub_sq_real (P x) y, norm_sub_sq_real (Q x) y, norm_sub_sq_real (P x) (Q x)]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  have h1 : ⟪P x, Q x⟫_ℝ = ‖Q x‖ ^ 2 := by
    rw [hP, hPQ, ← hQQ x, ← hQ, hQQ, real_inner_self_eq_norm_sq]
  have h2 : ⟪P x, P y⟫_ℝ = ⟪P x, y⟫_ℝ := by
    rw [← hP, hPP]
  have h3 : ⟪P x, Q y⟫_ℝ = ⟪Q x, y⟫_ℝ := by
    rw [hP, hPQ, ← hQ]
  have h4 : ⟪Q x, P y⟫_ℝ = ⟪Q x, y⟫_ℝ := by
    rw [← hP, hPQ]
  have h5 : ⟪Q x, Q y⟫_ℝ = ⟪Q x, y⟫_ℝ := by
    rw [← hQ, hQQ]
  rw [h1, h2, h3, h4, h5]
  ring
