import OMAReductions.R_oeis_a300708_R1

/-!
# oeis-a300708.R1.H1 - the finite range n <= 300
For each `n ≤ 300` some `y < 6`, `r < 5` (with `x = y + r²`) and `z < 12` work with
`w = √(n - x² - y² - z²)`; the bounded statement is decided by the kernel.
-/
theorem OMA.solution : OMA.R_oeis_a300708_R1.H1 := by
  have : ∀ n < 301, ∃ x < 18, ∃ y < 6, ∃ r < 5, x = y + r * r ∧ (IsSquare x ∨ IsSquare y) ∧ ∃ z < 12,
      x ^ 2 + y ^ 2 + z ^ 2 ≤ n ∧ (n - x ^ 2 - y ^ 2 - z ^ 2).sqrt ^ 2 = n - x ^ 2 - y ^ 2 - z ^ 2 ∧
      z ≤ (n - x ^ 2 - y ^ 2 - z ^ 2).sqrt := by
    decide +kernel
  intro n hn
  obtain ⟨x, -, y, -, r, -, rfl, hs, z, -, hl, hw, hz⟩ := this n (by omega)
  exact ⟨_, y, z, _, hz, by omega, hs, r, by push_cast; ring⟩
