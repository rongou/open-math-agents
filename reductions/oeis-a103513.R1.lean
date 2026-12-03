import OMAStatements.S_oeis_a103513

-- Reduction oeis-a103513.R1 of A103513: Primes of the form primorial(P(k))/2-2^n with minimal n, n>=0, k>=2.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a103513: the range k <= 11, and the open tail

The target asks, for every `k ≥ 2`, for some `n` with `p_k# / 2 - 2^n` prime. This splits it at `k = 11`.

* `H1` (finite, provable): `2 ≤ k ≤ 11`. Witnesses (`M = p_k# / 2`, `M - 2^n`): `3 - 1 = 2`, `15 - 2 = 13`,
  `105 - 2 = 103`, `1155 - 2 = 1153`, `15015 - 2 = 15013`, `255255 - 2 = 255253`, `4849845 - 2 = 4849843`,
  `111546435 - 2 = 111546433`, `3234846615 - 8 = 3234846607`, `100280245065 - 2 = 100280245063`. Each is
  certified prime by `norm_num`; the largest takes about 20 s.
* `H2` (the open tail): every `k > 11`. Small primes never obstruct, since `M - 2^n` is nonzero mod every odd
  `q ≤ p_k`. But no method produces a prime in the sparse set `{M - 2^n}` for every `k` (a de Polignac-type
  question).
-/

namespace OMA.R_oeis_a103513_R1

/-- Witnesses for `2 ≤ k ≤ 11`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 11 → ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n).Prime

/-- Witnesses for every `k > 11`. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 < k → ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103513.main := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 11
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a103513_R1
