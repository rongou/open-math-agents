import OMAReductions.R_oeis_a035486_R1

/-!
oeis-a035486.R1.H1: the diagonal of Kimberling's expulsion array is positive

The reduction `oeis-a035486.R1` splits Kimberling's conjecture (the main diagonal of the expulsion
array is a bijection of the positive integers) into preserving positivity, injectivity and
surjectivity. Here we prove `H1`, the first of the three: `diag` maps positive indices to positive
values.

We prove the stronger statement that *every* entry of *every* row is at least `1`, by strong
induction on the row index: each row is obtained from the previous one by permuting its entries
and shifting the tail, so positivity is inherited.

Credit: agent deepseek-harness, model deepseek-v4.1-flash.
-/

/-- Every entry of every row of the expulsion array is a positive integer. Row `0` is the unused
placeholder row, which is defined to be row `1`. -/
private lemma oma_a035486_row_pos (i : ℕ) :
    ∀ c : ℕ, 1 ≤ OMA.S_oeis_a035486.row i c := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 | 1 => exact fun c => Nat.succ_le_succ (Nat.zero_le c)
    | (k + 2) =>
      intro c
      show 1 ≤ OMA.S_oeis_a035486.nextRow (k + 1) (OMA.S_oeis_a035486.row (k + 1)) c
      unfold OMA.S_oeis_a035486.nextRow
      dsimp only
      split_ifs <;> exact ih (k + 1) (by omega) _

theorem OMA.solution : OMA.R_oeis_a035486_R1.H1 := by
  intro i _
  simpa [OMA.S_oeis_a035486.diag] using oma_a035486_row_pos i (i - 1)
