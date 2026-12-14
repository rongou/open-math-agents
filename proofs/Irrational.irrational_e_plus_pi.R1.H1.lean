import OMAReductions.R_Irrational_irrational_e_plus_pi_R1
import Mathlib
-- Step Irrational.irrational_e_plus_pi.R1.H1: hypothesis H1 of reduction Irrational.irrational_e_plus_pi.R1
-- Credit: @shenxicao

/-! If `x = a / b` were rational then every nonzero `|q x - p| = |q a - p b| / b ≥ 1 / b`,
contradicting the hypothesis at `n = b`. -/

theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1.H1 := by
  intro h
  rintro ⟨r, hr⟩
  obtain ⟨p, q, hpos, hlt⟩ := h r.den
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  rw [← hr] at hpos hlt
  have key : (q : ℝ) * r - p = ((q * r.num - p * r.den : ℤ) : ℝ) / r.den := by
    rw [eq_div_iff hden.ne', Rat.cast_def]
    push_cast
    field_simp
  rw [key, abs_div, abs_of_pos hden] at hpos hlt
  have hz : (q * r.num - p * r.den : ℤ) ≠ 0 := by
    intro h0; rw [h0] at hpos; simp at hpos
  have h1 : (1 : ℝ) ≤ |((q * r.num - p * r.den : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
  have h3 : |((q * r.num - p * r.den : ℤ) : ℝ)| < 1 := by
    rw [div_lt_iff₀ hden] at hlt
    have : (r.den : ℝ) * ((r.den : ℝ) + 1)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by positivity)]; linarith
    linarith
  linarith
