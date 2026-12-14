import OMAReductions.R_OeisA83753_conjecture_R1_H1_R1

/-! Step `OeisA83753.conjecture.R1.H1.R1.H2`: no `x ^ p` with `1 < x ≤ 15` and prime
`19 < p ≤ 41` is a decimal palindrome (the odd-length hypothesis is not needed).
A finite check over 14 * 5 = 70 cases, following the pattern of
`proofs/oeis-a348319.R1.H2.R1.H1.lean`. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H1_R1.H2 := by
  intro x p hx hx15 hp hp19 hp41 _hodd
  have hp' : p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 := by
    interval_cases p <;> first | exact absurd hp (by decide) | omega | decide
  rcases hp' with rfl | rfl | rfl | rfl | rfl <;>
    interval_cases x <;>
    (unfold OeisA83753.IsDecimalPalindrome; decide)
