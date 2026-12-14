import OMAStatements.S_oeis_a023503

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a023503.R1: Greatest prime divisor of prime(n) - 1.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a023503_R1

open OMA.S_oeis_a023503

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧ IsGpf q (p - 1))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ({p : ℕ | p.Prime ∧ 3 ≤ p ∧ IsGpf 2 (p - 1)}.Finite ∧ {p : ℕ | p.Prime ∧ IsGpf 3 (p - 1)}.Infinite)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023503.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a023503_R1
