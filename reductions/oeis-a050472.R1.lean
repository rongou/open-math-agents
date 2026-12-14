import OMAStatements.S_oeis_a050472

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a050472.R1: Numbers m such that 2phi(m) = phi(m+1).

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a050472_R1

open OMA.S_oeis_a050472

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  {m | P m}.Infinite

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (Nat.nth P (n - 1) : ℝ) ≤ C * n ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a050472.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a050472_R1
