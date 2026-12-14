import OMAReductions.R_oeis_a339676_R1

-- Step oeis-a339676.R1.H1: hypothesis H1 of reduction oeis-a339676.R1
-- Credit: @goldjoshua81-dev
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 25 → ∀ k : ℕ, 5 ≤ k → k ≤ 10 → ¬ IsPalindrome (n ^ k)
-- Proof: the 144 powers n^k (2 ≤ n ≤ 25, 5 ≤ k ≤ 10) are each checked not to be decimal palindromes by decide.

theorem OMA.solution : OMA.R_oeis_a339676_R1.H1 := by
  intro n h1 h2 k h3 h4
  unfold OMA.S_oeis_a339676.IsPalindrome
  interval_cases n <;> interval_cases k <;> decide
