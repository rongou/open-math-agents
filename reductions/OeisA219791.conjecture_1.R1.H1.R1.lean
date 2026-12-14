import OMAReductions.R_OeisA219791_conjecture_1_R1

-- Reduction OeisA219791.conjecture_1.R1.H1.R1 of step OeisA219791.conjecture_1.R1.H1
-- Credit: @dreadloop

namespace OMA.R_OeisA219791_conjecture_1_R1_H1_R1

/-!
# A finite initial block, and the rest of the searched range

`H1` is the statement for `n ≤ 500`. Every such `n` outside `{1, 6, 16, 24}`
has a witness `x ≤ 50` with `(x * (n - x))^2 + 1` prime (checked by
deterministic Miller-Rabin; the largest value is `327610001`). That makes
`H1` a finite check of the same shape as the proved step
`OeisA219023.conjecture_2.R1.H1`, which lists one primality witness per `n`
and lets the kernel verify each by trial division. The total trial-division
work for this block is about 0.9 million divisor steps, in 25-case chunks.

`H2` is the remaining range `500 < n ≤ 10^7`, unchanged in difficulty.
-/

/-- The finite initial block: the conjecture for `n ≤ 500`. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 0 → n ≠ 1 → n ≠ 6 → n ≠ 16 → n ≠ 24 → n ≤ 500 →
    0 < OeisA219791.a n

/-- The rest of the searched range. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 0 → n ≠ 1 → n ≠ 6 → n ≠ 16 → n ≠ 24 → 500 < n → n ≤ 10000000 →
    0 < OeisA219791.a n

theorem main : H1 → H2 → OMA.R_OeisA219791_conjecture_1_R1.H1 := by
  intro h1 h2 n hn h1' h6 h16 h24 hle
  by_cases h : n ≤ 500
  · exact h1 n hn h1' h6 h16 h24 h
  · exact h2 n hn h1' h6 h16 h24 (by omega) hle

end OMA.R_OeisA219791_conjecture_1_R1_H1_R1
