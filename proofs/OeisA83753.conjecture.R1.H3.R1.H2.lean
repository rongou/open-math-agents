import OMAReductions.R_OeisA83753_conjecture_R1_H3_R1
import Mathlib

/-! Step `OeisA83753.conjecture.R1.H3.R1.H2`: for `x = 11 k` with `1 ≤ k ≤ 20` and prime
`e ∈ {23,29,31,37,41}`, `x ^ e` is not a decimal palindrome. A finite check over 100 cases
(the digit-length parity hypothesis is not needed). -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H3_R1.H2 := by
  unfold OMA.R_OeisA83753_conjecture_R1_H3_R1.H2
  intro x e hx h11 hx220 hp he19 he41 hlen
  have he' : e = 23 ∨ e = 29 ∨ e = 31 ∨ e = 37 ∨ e = 41 := by
    interval_cases e <;> first | omega | exact absurd hp (by norm_num)
  clear hp he19 he41 hlen
  obtain ⟨k, rfl⟩ := h11
  have hk1 : 1 ≤ k := by omega
  have hk20 : k ≤ 20 := by omega
  clear hx hx220
  unfold OeisA83753.IsDecimalPalindrome
  rcases he' with rfl | rfl | rfl | rfl | rfl <;>
    interval_cases k <;> decide
