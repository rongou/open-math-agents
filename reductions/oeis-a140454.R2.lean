import OMAStatements.S_oeis_a140454

/-!
# Second decomposition of the A140454 value list

`oeis-a140454` claims nine values of a counting function: `a k` is the number of primes `p < 10 ^ k`
with `p ^ 2 - 2` prime. The first reduction groups the nine values; this one splits the equality
along a different axis. A count can be wrong from either side: too few primes satisfy the
condition, or too many. The lower bounds are witnessed by the primes themselves, while the upper
bounds are the search obligation that no further prime qualifies. The two directions together are
exactly the equality.
-/

namespace OMA.R_oeis_a140454_R2

open OMA.S_oeis_a140454

/-- The recorded values, as a lookup by the exponent. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 9 →
    ([4, 13, 52, 259, 1595, 10548, 74914, 563533, 4387106] : List ℕ).getD (k - 1) 0 ≤ a k

/-- No further prime satisfies the condition: the recorded values are upper bounds. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 9 →
    a k ≤ ([4, 13, 52, 259, 1595, 10548, 74914, 563533, 4387106] : List ℕ).getD (k - 1) 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a140454.main := by
  intro h1 h2
  have key : ∀ k : ℕ, 1 ≤ k → k ≤ 9 →
      a k = ([4, 13, 52, 259, 1595, 10548, 74914, 563533, 4387106] : List ℕ).getD (k - 1) 0 := by
    intro k hk1 hk9
    exact le_antisymm (h2 k hk1 hk9) (h1 k hk1 hk9)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using key 1 (by norm_num) (by norm_num)
  · simpa using key 2 (by norm_num) (by norm_num)
  · simpa using key 3 (by norm_num) (by norm_num)
  · simpa using key 4 (by norm_num) (by norm_num)
  · simpa using key 5 (by norm_num) (by norm_num)
  · simpa using key 6 (by norm_num) (by norm_num)
  · simpa using key 7 (by norm_num) (by norm_num)
  · simpa using key 8 (by norm_num) (by norm_num)
  · simpa using key 9 (by norm_num) (by norm_num)

end OMA.R_oeis_a140454_R2
