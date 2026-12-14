import OMAStatements.S_oeis_a302249

/-!
# Second decomposition of A302249

`oeis-a302249` claims that `a 14 = 63` and that every odd value of the sequence is at most 63.
The first reduction lists those two conjuncts; this one splits at `14`. The prefix up to `14`
is finite, so bounding the odd values there is a finite check, and it also carries the
attainment of 63. The tail beyond `14` is the only unbounded part. Proving the bound on finitely
many indices says nothing about the tail, and the tail bound says nothing about which value is
attained at `14`.
-/

namespace OMA.R_oeis_a302249_R2

open OMA.S_oeis_a302249

/-- The finite part: 63 is attained at `14`, and every odd value at indices up to `14` is at
most 63. -/
def H1 : Prop :=
  a 14 = 63 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 14 → Odd (a n) → a n ≤ 63

/-- The tail: every odd value beyond `14` is at most 63. -/
def H2 : Prop := ∀ n : ℕ, 14 < n → Odd (a n) → a n ≤ 63

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302249.main := by
  intro h1 h2
  obtain ⟨hval, hpre⟩ := h1
  refine ⟨hval, ?_⟩
  intro n hn hodd
  by_cases hn14 : n ≤ 14
  · exact hpre n hn hn14 hodd
  · exact h2 n (by omega) hodd

end OMA.R_oeis_a302249_R2
