import OMAStatements.S_oeis_a057778

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a057778.R1: a(n) is the least odd k such that k2ⁿ + 1 is prime.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a057778_R1

open OMA.S_oeis_a057778

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → a n < 2 ^ n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) * Real.log n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a057778.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a057778_R1
