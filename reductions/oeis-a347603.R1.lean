import OMAStatements.S_oeis_a347603

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a347603.R1: Numbers k such that tau(k) = 2tau(k-1) and sigma(k) = sigma(k-1), where tau(k) and sigma(k) are respectively the number and sum f

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a347603_R1

open OMA.S_oeis_a347603

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  Filter.Tendsto (fun N : ℕ => ((Set.ncard {k ∈ S | k ≤ N} : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  S.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347603.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a347603_R1
