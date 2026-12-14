import OMAStatements.S_mo_387402
import Mathlib
-- Credit: @pankajarm

open scoped InnerProductSpace

theorem OMA.x387402_core (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (df dg : E) (h : ‖df‖ ^ 2 = ⟪df, dg⟫_ℝ) :
    ‖df - (1 / 2 : ℝ) • dg‖ = (1 / 2 : ℝ) * ‖dg‖ ∧
        ‖df‖ ≤ ‖dg‖ ∧
        (‖df‖ = ‖dg‖ ↔ df = dg) ∧
        (dg = 0 → df = 0) := by
  have hcs : ⟪df, dg⟫_ℝ ≤ ‖df‖ * ‖dg‖ := real_inner_le_norm df dg
  have hle : ‖df‖ ≤ ‖dg‖ := by
    rcases (norm_nonneg df).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    · nlinarith
  refine ⟨?_, hle, ⟨fun heq => ?_, fun heq => by rw [heq]⟩, fun h0 => ?_⟩
  · have h1 : ‖df - (1 / 2 : ℝ) • dg‖ ^ 2 = ((1 / 2 : ℝ) * ‖dg‖) ^ 2 := by
      rw [@norm_sub_sq_real, inner_smul_right, norm_smul]
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      nlinarith
    have := norm_nonneg (df - (1 / 2 : ℝ) • dg)
    have := norm_nonneg dg
    nlinarith [sq_nonneg (‖df - (1 / 2 : ℝ) • dg‖ - (1 / 2 : ℝ) * ‖dg‖),
      sq_nonneg (‖df - (1 / 2 : ℝ) • dg‖ + (1 / 2 : ℝ) * ‖dg‖)]
  · have h1 : ‖df - dg‖ ^ 2 = 0 := by
      rw [@norm_sub_sq_real]; rw [← heq]; nlinarith
    have : ‖df - dg‖ = 0 := by
      have := norm_nonneg (df - dg); nlinarith [sq_nonneg ‖df - dg‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  · rw [h0, inner_zero_right] at h
    have : ‖df‖ = 0 := by nlinarith [norm_nonneg df]
    exact norm_eq_zero.mp this

theorem OMA.solution : type_of% @OMA.S_mo_387402.main := by
  intro E _ _ n df dg η
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · subst h; norm_num
    · subst h; simp
  · intro hn hη hpde
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hc : ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) ≠ 0 := by
      apply div_ne_zero <;> [linarith; (apply mul_ne_zero <;> [norm_num; linarith])]
    have h0 : ⟪df, df - (dg + η)⟫_ℝ = 0 := (mul_eq_zero.mp hpde).resolve_left hc
    rw [inner_sub_right, inner_add_right, hη, real_inner_self_eq_norm_sq] at h0
    have h : ‖df‖ ^ 2 = ⟪df, dg⟫_ℝ := by linarith
    exact ⟨h, OMA.x387402_core E df dg h⟩
