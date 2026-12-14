import OMAStatements.S_oeis_a269737

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a269737.R1: Indices where A092243 strictly changes sign.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a269737_R1

open OMA.S_oeis_a269737

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | 1 ≤ n ∧ 0 < a092243 n}

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | 1 ≤ n ∧ a092243 n < 0}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269737.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a269737_R1
