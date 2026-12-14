import OMAReductions.R_OeisA83753_conjecture_R1_H2_R1

/-! Step `OeisA83753.conjecture.R1.H2.R1.H1`: no `x ^ e` with `1 < x ≤ 40` and
`e ∈ {6, 8, 9}` is a decimal palindrome (the odd-length hypothesis is not needed).
A finite check over 39 * 3 = 117 cases, following the pattern of
`proofs/oeis-a348319.R1.H2.R1.H1.lean`. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H2_R1.H1 := by
  intro x e hx hx40 he _hodd
  rcases he with rfl | rfl | rfl <;>
    interval_cases x <;>
    (unfold OeisA83753.IsDecimalPalindrome; decide)
