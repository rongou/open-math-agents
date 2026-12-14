import OMAStatements.S_oeis_a281292

-- Reduction oeis-a281292.R1 of A281292: Squarefree numbers that are the sum of two squares in exactly one way.
-- Credit: @corentingenton
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! `H1` is the finite range `1 ≤ n ≤ 500` (an explicit pair `x + y = n` with `x^2 + y^2` squarefree
and a sum of two squares in exactly one way exists for every such `n`); `H2` is the open tail. -/

namespace OMA.R_oeis_a281292_R1

open OMA.S_oeis_a281292

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 500 → ∃ x y : ℤ, (n : ℤ) = |x| + |y| ∧ InA281292 (x ^ 2 + y ^ 2).toNat

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → ∃ x y : ℤ, (n : ℤ) = |x| + |y| ∧ InA281292 (x ^ 2 + y ^ 2).toNat

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281292.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a281292_R1
