import OMAStatements.S_oeis_a073653

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a073653.R1: a(1)=3, a(2)=5; for n > 2, a(n) = smallest prime not included earlier such that a(n-2) + a(n-1) + a(n) is a prime.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a073653_R1

open Filter Topology

open OMA.S_oeis_a073653

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ p : ℕ, Nat.Prime p → Odd p → ∃ n : ℕ, a n = p)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => (a n : ℝ) / (Nat.nth Nat.Prime n : ℝ)) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073653.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a073653_R1
