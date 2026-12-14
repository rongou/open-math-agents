import OMAReductions.R_Erdos102_erdos_102_variants_five_R2
import Mathlib

-- Step Erdos102.erdos_102.variants.five.R2.H1: hypothesis H1 of reduction Erdos102.erdos_102.variants.five.R2
-- Credit: @muhuuh
-- h is monotone in c: a c-admissible set is c'-admissible for c' ≤ c, so the infimum defining h(c', n) runs over
-- more sets. Pick k with 1/(k+1) < c; then 5 ≤ h(1/(k+1), n) ≤ h(c, n) eventually.

theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R2.H1 := by
  intro hcore c hc
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
  filter_upwards [hcore k] with n hn
  exact le_trans hn (le_iInf₂ fun P hP => iInf₂_le P ⟨hP.1,
    le_trans (mul_le_mul_of_nonneg_right hk.le (by norm_num)) hP.2⟩)
