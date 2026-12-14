import OMAStatements.S_oeis_a055615

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a055615.R1: a(n) = n mu(n), where mu is the Möbius function A008683.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a055615_R1

open OMA.S_oeis_a055615

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  Filter.Tendsto (fun b : ℝ => ∑' n : ℕ, (a n : ℝ) * b ^ (-(n : ℤ))) (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (-12 : ℝ))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  Filter.Tendsto (fun b : ℝ => ∑' n : ℕ, (a n : ℝ) * b ^ n) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (-12 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055615.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a055615_R1
