import OMAStatements.S_oeis_a309229

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a309229.R1: Granvik's two conjectures on the column sums of A191898

A309229 is the array `T(n,k) = Sum_{i<=n} A191898(i,k)`.  Mats Granvik's two conjectures of
Apr 14 2021 are the two conjuncts of `main`:

* `H1`: for `n > 1`, the maximum and the minimum of the column `T(1,n), ..., T(n,n)` add up to
  `-A023900(n)`, and twice their mean is the same value.
* `H2`: for every `n >= 1`, the mean of the row `T(n,1), ..., T(n,n!)` is `1`.

`H1` is the chained identity `max + min = 2 * mean = -A023900(n)` in the column; `H2` is the mean
`1` of the row of length `n!`.  The sentence about the prime number theorem in the entry is the
proposer's motivation, not a hypothesis, so `H2` is stated without it.
-/

namespace OMA.R_oeis_a309229_R1

open OMA.S_oeis_a309229

/-- Step H1: the chained max + min = 2 mean = -A023900(n) in the column -/
def H1 : Prop :=
  (∀ n : ℕ, ∀ hn : 1 < n, ((Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n) + (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n) = -g n) ∧ 2 * ((∑ i ∈ Finset.Icc 1 n, T i n : ℚ) / n) = -g n)

/-- Step H2: the mean 1 of the row of length n! -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n.factorial, T n k : ℚ) / n.factorial = 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309229.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a309229_R1
