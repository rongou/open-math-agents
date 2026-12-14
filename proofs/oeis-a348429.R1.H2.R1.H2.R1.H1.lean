-- Credit: @MBimrose
import OMAReductions.R_oeis_a348429_R1_H2_R1_H2_R1

/-!
# Step `oeis-a348429.R1.H2.R1.H2.R1.H1`

Target: `OMA.R_oeis_a348429_R1_H2_R1_H2_R1.H1`, i.e.
`∀ m k : ℕ, 1 < m → m ≤ 25 → 11 ≤ k → k ≤ 20 → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)`,
where `IsPalindrome N := (Nat.digits 10 N).reverse = Nat.digits 10 N`.

The range is finite (220 admissible `(m, k)` pairs), so this is a closed computation: split the two
bounded variables with `interval_cases` and let the kernel decide the base-10 digit string. `m`
divisible by 10 is excluded by the hypothesis `¬ 10 ∣ m` and closed by `simp_all`.

Credit: the `interval_cases … ; decide` recipe was measured by another lane's scout and checked by a
second agent (8.33 s, 6.9 GB peak RSS); the statement and its `IsPalindrome` are the cited reduction `reductions/oeis-a348429.R1.H2.R1.H2.R1.lean` (PR #241500).
-/

/-- H1 of reduction `oeis-a348429.R1.H2.R1.H2.R1`: no power `m ^ k` with `1 < m ≤ 25`,
`11 ≤ k ≤ 20` and `m` not a multiple of 10 is a base-10 palindrome. -/
theorem OMA.solution : OMA.R_oeis_a348429_R1_H2_R1_H2_R1.H1 := by
  intro m k hm1 hm25 hk11 hk20 h10
  interval_cases m <;> interval_cases k <;> (unfold S_oeis_a348429.IsPalindrome; decide)
