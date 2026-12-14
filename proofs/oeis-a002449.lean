import OMAStatements.S_oeis_a002449

open OMA.S_oeis_a002449 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002449.main := by
  have h (k i : ℕ) : H k i = c (k + 1) (2 * i) := by
    induction k generalizing i <;> simp [H, c, *]
  intro n _
  simpa [a, c] using (h n 1).symm
