import OMAStatements.S_oeis_a355896

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a355896.R1: the indices of the multiples of 3 in A354790 split into the two inclusions

A354790: `a(1) = 1` and each later term is the least unused squarefree number coprime to the
previous `floor(n/2)` terms. The entry conjectures that the multiples of 3 occur exactly at the
indices `9 * 2^k - 1` together with the initial `3` and `7`, stated as
`{n | 1 ≤ n ∧ 3 ∣ a n} = {3, 7} ∪ {n | ∃ k ≥ 1, n = 9 * 2^k - 1}`.

Here the two inclusions are both arithmetic but of different kinds:

* `H1` (no other multiple of 3): an index `n` with `3 ∣ a n` must be `3`, `7` or of the form
  `9 * 2^k - 1`. This needs the coprimality window to be analysed: a multiple of 3 is only admitted
  when the window no longer contains another multiple of 3, and the window length `floor(n/2)`
  doubles along the geometric progression.
* `H2` (all of them occur): every `9 * 2^k - 1` is such an index, together with `3` and `7`.
  This is the positive half — one has to show the greedy rule actually reaches the multiple of 3 at
  those indices instead of a smaller coprime squarefree number.

`main` is `Set.Subset.antisymm`.

-/

namespace OMA.R_oeis_a355896_R1

open OMA.S_oeis_a355896

/-- Every index whose term is divisible by 3 is 3, 7 or 9 * 2^k - 1. -/
def H1 : Prop :=
  {n : ℕ | 1 ≤ n ∧ 3 ∣ a n} ⊆ ({3, 7} : Set ℕ) ∪ {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ n = 9 * 2 ^ k - 1}

/-- At 3, at 7 and at every 9 * 2^k - 1 the term is divisible by 3. -/
def H2 : Prop :=
  (({3, 7} : Set ℕ) ∪ {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ n = 9 * 2 ^ k - 1}) ⊆ {n : ℕ | 1 ≤ n ∧ 3 ∣ a n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355896.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a355896_R1
