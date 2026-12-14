import OMAStatements.S_oeis_a132089

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a132089.R1: the first column and the matrix-power row sums of Losanitsch's triangle

A132089 is the matrix square of Losanitsch's triangle A034851.  The comment of the entry states two
conjectures, and the definitions of the file make the first of them a chain of three identities; these
are the three conjuncts of `main`:

* `H1`: `T n 0 = Sum_{j <= n} L n j` — the first column of the square is the row sum of Losanitsch's
  triangle.
* `H2`: `Sum_{j <= n} L n j = A005418 (n + 1)` — that row sum is the stated closed value.
* `H3`: `Lpow (m + 1) i 0 = Sum_{j <= i} Lpow m i j` — the first column of `L^(m+1)` is the row sum
  of `L^m`, the second conjecture.

`H1` and `H2` split the first conjecture into the matrix identity and the closed form of the row sum;
`H3` is the second conjecture, stated for the matrix powers themselves.  Nothing is weakened and no
range is shortened.
-/

namespace OMA.R_oeis_a132089_R1

open OMA.S_oeis_a132089

/-- Step H1: the first column of the square equals the row sum of Losanitsch's triangle -/
def H1 : Prop :=
  (∀ n : ℕ, T n 0 = ∑ j ∈ Finset.range (n + 1), L n j)

/-- Step H2: that row sum equals A005418 (n + 1) -/
def H2 : Prop :=
  (∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), L n j = A005418 (n + 1))

/-- Step H3: the first column of L^(m+1) equals the row sum of L^m -/
def H3 : Prop :=
  (∀ m i : ℕ, Lpow (m + 1) i 0 = ∑ j ∈ Finset.range (i + 1), Lpow m i j)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a132089.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a132089_R1
