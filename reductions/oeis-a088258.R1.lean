import OMAStatements.S_oeis_a088258

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a088258.R1: Factorials F which have at least one prime neighbor, i.e., F+1 or F-1 or both are primes.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a088258_R1

open OMA.S_oeis_a088258

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | (n.factorial + 1).Prime ∨ (n.factorial - 1).Prime}

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  Set.Finite {n : ℕ | (n.factorial + 1).Prime ∧ (n.factorial - 1).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088258.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a088258_R1
