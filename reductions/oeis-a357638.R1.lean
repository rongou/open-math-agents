import OMAStatements.S_oeis_a357638

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a357638.R1: four symmetries of the skew-alternating partition triangle

A357638 reads the partitions whose column heights form a palindromic skew-alternating Ferrers
diagram.  The four structural claims the entry records are the four conjuncts of `main`:

* `H1`: `T(n,j) = 0` outside the band `j <= n <= 4j`.
* `H2`: `T(j,j) = 1` and `T(3j,j) = 1` for every `j`.
* `H3`: `T(n,j) = T(4j - n,j)` for `n <= 4j`, the reflection inside the band.
* `H4`: the sum of column `j` over `n <= 3j` is the `j`-th coefficient of the Euler product
  `Prod_i factor i`, the Euler factors of A298311.

`H1` is the support, `H2` the two boundary ones, `H3` the symmetry they span and `H4` the column
sum with its Euler product.
-/

namespace OMA.R_oeis_a357638_R1

open Finset PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology Topology

open OMA.S_oeis_a357638

/-- Step H1: the support j <= n <= 4j -/
def H1 : Prop :=
  (∀ (j n : ℕ), (n<j ∨ 3*j<n) → T n j=0)

/-- Step H2: the two boundary entries T(j,j) and T(3j,j) equal 1 -/
def H2 : Prop :=
  (∀ j : ℕ, T j j=1 ∧ T (3*j) j=1)

/-- Step H3: the reflection T(n,j) = T(4j-n,j) -/
def H3 : Prop :=
  (∀ (j n : ℕ), n≤4*j → T n j=T (4*j-n) j)

/-- Step H4: the column sum as a coefficient of the Euler product -/
def H4 : Prop :=
  (∀ j : ℕ, ((∑ n ∈ range (3*j+1), T n j) : ℚ)=coeff j (∏' i : ℕ, factor i))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a357638.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a357638_R1
