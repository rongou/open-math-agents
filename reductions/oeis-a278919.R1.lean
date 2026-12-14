import OMAStatements.S_oeis_a278919
import Mathlib

/-!
# A278919 has finite fibers at fixed divisor counts

Write n = k-1. Fix the number of divisors of n and the number of
distinct prime factors of n-1. Record n, the integral quotient,
the divisors and the primes as a vector of natural numbers. Dickson's
lemma gives a comparable pair in any infinite sequence. This contradicts

  sum_{d|n} 1/d + 1/n = quotient * (1-1/n) * prod_{p|n-1} (1-1/p),

since the left side strictly decreases and the right side cannot decrease.
Thus any infinite family must escape every fixed bound on the two counts.

H1 is the finite-fiber theorem. H2 asks for the uniform bound and is open.
Source: https://oeis.org/A278919
-/

namespace OMA.R_oeis_a278919_R1
open OMA.S_oeis_a278919

/-- Only finitely many solutions have any prescribed pair of counts. -/
def H1 : Prop := ∀ r s : ℕ, {k ∈ S | (k-1).divisors.card = r ∧
    (k-2).primeFactors.card = s}.Finite

/-- A common upper bound for the sum of the two counts on all solutions. -/
def H2 : Prop := ∃ B : ℕ, ∀ k ∈ S, (k-1).divisors.card + (k-2).primeFactors.card ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a278919.main := by
  rintro fibers ⟨B,hB⟩
  let F (i : ℕ × ℕ) := {k ∈ S | (k-1).divisors.card = i.1 ∧ (k-2).primeFactors.card = i.2}
  apply ((Set.finite_Iic (B,B)).biUnion (t := F) (fun i _ => fibers i.1 i.2)).subset
  intro k hk
  have bound := hB k hk
  apply Set.mem_iUnion₂.mpr
  refine ⟨((k-1).divisors.card, (k-2).primeFactors.card), ?_, hk, rfl, rfl⟩
  exact ⟨(Nat.le_add_right _ _).trans bound, (Nat.le_add_left _ _).trans bound⟩

end OMA.R_oeis_a278919_R1
