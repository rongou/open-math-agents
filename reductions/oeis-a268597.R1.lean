import OMAStatements.S_oeis_a268597

-- Reduction oeis-a268597.R1 of A268597: Smallest x such that x-1 mod phi(x) = n, or 0 if no such x exists.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a268597: remainders up to 200, and the open tail

`a n` is an infimum over positive `x`, so `0 < a n` says exactly that some `x > 0` has `(x - 1) mod φ(x) = n`.
This splits the target at `n = 200`.

* `H1` (finite, provable): every `n ≤ 200` is attained. The least witnesses are all `≤ 3002`, so each is a direct
  totient computation.
* `H2` (the open tail): every `n > 200` is attained. Each explicit family covers only shifted primes, e.g.
  `x = pq` gives `n = p + q - 2` and `x = 3p` gives `n = p + 1`. Attaining every `n` asks for primes in such forms
  for every `n`, which no method guarantees.

`main` turns existence into positivity of the infimum.
-/

namespace OMA.R_oeis_a268597_R1

/-- Every remainder `n ≤ 200` is attained. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 200 → ∃ x : ℕ, 0 < x ∧ (x - 1) % Nat.totient x = n

/-- Every remainder `n > 200` is attained. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → ∃ x : ℕ, 0 < x ∧ (x - 1) % Nat.totient x = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268597.main := by
  intro h1 h2 n
  have hex : ∃ x, OMA.S_oeis_a268597.SubOneModTotientEq n x := by
    by_cases hle : n ≤ 200
    · exact h1 n hle
    · exact h2 n (by omega)
  exact (Nat.sInf_mem hex).1

end OMA.R_oeis_a268597_R1
