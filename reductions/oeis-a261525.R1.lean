import OMAStatements.S_oeis_a261525

-- Reduction oeis-a261525.R1 of A261525: a(n) = smallest m such that A031131(m) = 2*n.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a261525: second-order prime gaps up to 44, and the open tail

The target says that every even `2n ≥ 4` is a gap `prime(m + 2) - prime(m)` between primes two apart. It splits at
`n = 22`.

* `H1` (finite, provable): every `2 ≤ n ≤ 22` has a witness. The first occurrences all involve primes below `4800`.
  The largest is `2n = 32` at `4751, 4759, 4783`, i.e. Lean index `m = 640`. A prime bitset checked against
  `Nat.minFac` gives the needed values of `Nat.nth Nat.Prime`.
* `H2` (the open tail): every `n > 22` has a witness. This is a Polignac-type statement. No unconditional result
  produces every even gap, even among consecutive primes.

`main` combines them by cases on `n`.
-/

namespace OMA.R_oeis_a261525_R1

/-- Second-order prime gaps `2n` for `2 ≤ n ≤ 22`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 22 →
    ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + 2 * n = Nat.nth Nat.Prime (m + 1)

/-- Second-order prime gaps `2n` for `n > 22`. -/
def H2 : Prop :=
  ∀ n : ℕ, 22 < n →
    ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + 2 * n = Nat.nth Nat.Prime (m + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261525.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 22
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a261525_R1
