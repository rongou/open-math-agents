import OMAStatements.S_oeis_a212211

-- Reduction oeis-a212211.R1 of A212211: π(x + y) ≤ π(x) + π(y) for 1 < y ≤ x (second Hardy–Littlewood conjecture).
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `30`. `H1` is the finite range, with a direct finite check over `1 < y ≤ x ≤ 30`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a212211_R1

open OMA.S_oeis_a212211

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ x y : ℕ, 1 < y → y ≤ x → x ≤ 30 → Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- The open tail. -/
def H2 : Prop := ∀ x y : ℕ, 1 < y → y ≤ x → 30 < x → Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212211.main := by
  intro h1 h2 x y hy hyx
  by_cases h : x ≤ 30
  · exact h1 x y hy hyx h
  · exact h2 x y hy hyx (by omega)

end OMA.R_oeis_a212211_R1
