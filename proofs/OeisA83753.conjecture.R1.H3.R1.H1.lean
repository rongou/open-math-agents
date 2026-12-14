import OMAReductions.R_OeisA83753_conjecture_R1_H3_R1
import Mathlib

/-! Step `OeisA83753.conjecture.R1.H3.R1.H1`: for `x = 11 k` with `1 ≤ k ≤ 20` and
`e ∈ {5,6,7,8,9,11,13,17,19}`, `x ^ e` is not a decimal palindrome. A finite check over
180 cases (the digit-length parity hypothesis is not needed). -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H3_R1.H1 := by
  unfold OMA.R_OeisA83753_conjecture_R1_H3_R1.H1
  intro x e hx h11 hx220 he hlen
  have he' : e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13 ∨ e = 17 ∨ e = 19 := by
    rcases he with ⟨hp, h5, h19⟩ | h | h | h
    · interval_cases e <;> first | omega | exact absurd hp (by norm_num)
    · omega
    · omega
    · omega
  clear he hlen
  obtain ⟨k, rfl⟩ := h11
  have hk1 : 1 ≤ k := by omega
  have hk20 : k ≤ 20 := by omega
  clear hx hx220
  unfold OeisA83753.IsDecimalPalindrome
  rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    interval_cases k <;> decide
