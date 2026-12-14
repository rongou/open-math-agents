import OMAStatements.S_oeis_a088144

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a088144.R1: Sum of primitive roots of n-th prime.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a088144_R1

open Filter Topology

open OMA.S_oeis_a088144

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  Tendsto (fun x : ℝ => (primeMoebiusCount 1 x : ℝ) / (x / Real.log x)) atTop (𝓝 (artinConstant / 2))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  Tendsto (fun x : ℝ => (primeMoebiusCount (-1) x : ℝ) / (x / Real.log x)) atTop (𝓝 (artinConstant / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088144.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a088144_R1
