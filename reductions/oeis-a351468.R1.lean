import OMAStatements.S_oeis_a351468

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a351468.R1: Newey's permutation-containing sequences are optimal up to 7 and beaten from 10

A351468 concerns sequences over `1..n` that contain every permutation of `1..n` as a subsequence.
The entry states that Newey's length `n^2 - 2n + 4` is minimal for `n = 3..7` and that shorter
sequences exist from `n = 10` on.  These are the two conjuncts of `main`:

* `H1`: for `3 <= n <= 7` there is a sequence of length `n^2 - 2n + 4` and no sequence
  containing all permutations is shorter.
* `H2`: for `n >= 10` there is such a sequence of length below `n^2 - 2n + 4`.

`H1` is the optimality on the short range, `H2` the failure of optimality from `10` on.  The
empty range `8 <= n <= 9` is exactly where the entry makes no claim.
-/

namespace OMA.R_oeis_a351468_R1

open OMA.S_oeis_a351468

/-- Step H1: optimality for n = 3..7 with the matching lower bound -/
def H1 : Prop :=
  (∀ n : ℕ, 3 ≤ n → n ≤ 7 → (∃ s : List ℕ, Good n s ∧ s.length = n ^ 2 + 4 - 2 * n) ∧ ∀ s : List ℕ, Good n s → n ^ 2 + 4 - 2 * n ≤ s.length)

/-- Step H2: a shorter sequence for every n >= 10 -/
def H2 : Prop :=
  (∀ n : ℕ, 10 ≤ n → ∃ s : List ℕ, Good n s ∧ s.length < n ^ 2 + 4 - 2 * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351468.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a351468_R1
