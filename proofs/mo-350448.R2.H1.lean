import OMAReductions.R_mo_350448_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_mo_350448_R2.H1 := by
  unfold OMA.R_mo_350448_R2.H1
  rintro ⟨a, b, ha, h⟩
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨1 / a, b + 2, by positivity, ?_, fun G _ _ => ?_⟩
  · rw [div_lt_iff₀ ha0]
    nlinarith [(Nat.one_le_cast.2 ha : (1:ℝ) ≤ a), (b.cast_nonneg : (0:ℝ) ≤ b)]
  · obtain ⟨h1, h2⟩ := h G
    have hN := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card G) : (0:ℝ) ≤ _)
    have hs : 0 < Real.sqrt (Fintype.card G : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
    have k1 := (pow_le_pow_iff_left₀ hs.le (by positivity : (0:ℝ) ≤ a * OMA.S_mo_350448.Sid G) two_ne_zero).1
      (by rw [hN, mul_pow]; exact_mod_cast h1)
    have k2 := (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ b * Real.sqrt (Fintype.card G)) two_ne_zero).1
      (by rw [mul_pow, hN]; exact_mod_cast h2)
    exact ⟨by rw [div_le_div_iff₀ ha0 hs]; linarith, by rw [div_le_iff₀ hs]; linarith⟩
