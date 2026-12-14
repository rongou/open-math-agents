import Mathlib

/-! # A389638: Numbers k such that 2*k is a sum of four squares of primes
https://oeis.org/A389638
-/
namespace OMA.S_oeis_a389638

/-- Table of sums of two prime squares with each prime at most the square root of n. -/
def pairs (n : ℕ) : Finset ℕ :=
  let ps := (Finset.range (n.sqrt + 1)).filter Nat.Prime
  (ps ×ˢ ps).image (fun t => t.1 ^ 2 + t.2 ^ 2)

/-- A finite complementary-pair test for sequence membership. -/
def member (k : ℕ) : Bool :=
  let s := pairs (2*k)
  decide (∃ x ∈ s, x ≤ 2*k ∧ 2*k-x ∈ s)

theorem main : ∀ k : ℕ, member k = true ↔ ∃ a b c d : ℕ,
    a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ 2*k = a^2 + b^2 + c^2 + d^2 := by sorry
end OMA.S_oeis_a389638
