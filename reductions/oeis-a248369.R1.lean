import OMAStatements.S_oeis_a248369

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a248369.R1: Least positive integer m such that prime(m+n) - prime(m) divides m.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a248369_R1

open OMA.S_oeis_a248369

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ prime (m + n) - prime m ∣ m)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → ((∃ m : ℕ, 0 < m ∧ m < n ^ 2 ∧ prime (m + n) - prime m ∣ m) ↔ n ∉ ({12, 19, 36, 38} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248369.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a248369_R1
