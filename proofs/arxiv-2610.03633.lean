import OMAStatements.S_arxiv_2610_03633
import Mathlib

open scoped InnerProductSpace NNReal

private lemma bound {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {g : Y → Y} {μ : ℝ} (hm : 0 < μ) (h : ∀ y z, μ * ‖y-z‖^2 ≤ ⟪g y-g z,y-z⟫_ℝ) (y z : Y) : ‖y-z‖ ≤ ‖g y-g z‖ / μ := by
  apply (le_div_iff₀ hm).2
  by_cases he : ‖y-z‖ = 0
  · simp [he]
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he))
    calc
      _ = μ * ‖y-z‖^2 := by ring
      _ ≤ _ := h y z
      _ ≤ _ := real_inner_le_norm _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ g f x μ t C L hm ht h hl y v hy hv a b ha hb
  have e (u : Y) : g (v u) = -(t • u) := eq_neg_of_add_eq_zero_left (hv u)
  have A := bound hm h (v a) y
  have B := bound hm h (v a) (v b)
  have E : g (v a) - g (v b) = -(t • (a-b)) := by rw [e, e, smul_sub]; abel
  rw [e, hy, sub_zero, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at A
  rw [E, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at B
  refine ⟨A.trans (by gcongr), B.trans_eq (by ring), ?_⟩
  dsimp
  rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ t⁻¹ * ((L : ℝ) * ‖v a-v b‖) := by gcongr; exact hl.norm_sub_le _ _
    _ ≤ t⁻¹ * ((L : ℝ) * (t * ‖a-b‖ / μ)) := by gcongr
    _ = _ := by field_simp <;> ring
