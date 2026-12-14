import OMAStatements.S_oeis_a025142

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a025142.R1: Fixed point of the square runlength transform, with a(1) = 1 (the runlength transform of a binary sequence is the sequence of the

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a025142_R1

open OMA.S_oeis_a025142

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  Filter.Tendsto (fun n : ℕ => (((Finset.Icc 1 n).filter (fun k => a k = 1)).card : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  Filter.Tendsto (fun n : ℕ => (((Finset.Icc 1 n).filter (fun k => a k = 2)).card : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a025142.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a025142_R1
