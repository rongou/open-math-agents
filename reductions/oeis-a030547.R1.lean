import OMAStatements.S_oeis_a030547

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a030547.R1: Number of terms (including the initial term) needed to reach a palindrome when the Reverse Then Add! map (x -> x + (x-with-digits-

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a030547_R1

open OMA.S_oeis_a030547

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n < 196 → reachesPalindrome n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  neverReachesPalindrome 196

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030547.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a030547_R1
