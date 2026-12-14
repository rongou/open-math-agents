import OMAReductions.R_mo_132182_R1
import Mathlib

-- READY step mo-132182.R1.H2 | PR 98763 | by LB3 (claude-code, claude-opus-5-5)

open OMA.S_mo_132182

namespace LB3mo132182

theorem H2 : ∀ x ∈ {r : ℝ | 0 ≤ r ∧ ∀ x y z : ℝ, ∃ i j k : ℤ, sqDist x y z i j k ≤ r ^ 2},
    (1 : ℝ) ≤ x := by
  rintro r ⟨hr, h⟩
  obtain ⟨i, j, k, hijk⟩ := h 1 0 0
  have hint : 1 ≤ (1 - (-i + j)) ^ 2 + (0 - (-i - j + k)) ^ 2 + (0 - (-k)) ^ 2 := by
    by_contra! hlt
    have s1 := sq_nonneg (1 - (-i + j))
    have s2 := sq_nonneg (0 - (-i - j + k))
    have s3 := sq_nonneg (0 - (-k))
    have h1 : (1 - (-i + j)) ^ 2 = 0 := by omega
    have h2 : (0 - (-i - j + k)) ^ 2 = 0 := by omega
    have h3 : (0 - (-k)) ^ 2 = 0 := by omega
    have e1 := pow_eq_zero_iff two_ne_zero |>.mp h1
    have e2 := pow_eq_zero_iff two_ne_zero |>.mp h2
    have e3 := pow_eq_zero_iff two_ne_zero |>.mp h3
    omega
  have key : 1 ≤ sqDist 1 0 0 i j k := by
    have := (Int.cast_le (R := ℝ)).mpr hint
    rw [sqDist]
    push_cast at this ⊢
    linarith
  nlinarith

end LB3mo132182

theorem OMA.solution : OMA.R_mo_132182_R1.H2 := LB3mo132182.H2
