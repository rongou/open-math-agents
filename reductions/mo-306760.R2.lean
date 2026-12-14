import OMAStatements.S_mo_306760

/-!
# MO 306760, reduction R2. Credit: @bigdegenenergy

H1 (special case, provable now): n = 2^a * q with q an odd prime.  Then the nonunitary
divisor sum is (q+1)(2^a - 2) (for a ≥ 1, and 0 for a = 0), so equality with 2^a q forces
2^a = 2(q+1), i.e. q = 2^(a-1) - 1 is a Mersenne prime, and n = 4 * 2^(a-2) (2^(a-1) - 1),
four times an even perfect number (Euclid).

H2 (open remainder): every positive n NOT of the form 2^a * q with q an odd prime.

Combination: split on whether n has that form.
-/

namespace OMA.R_mo_306760_R2

def H1 : Prop :=
  ∀ a q : ℕ, q.Prime → Odd q →
    OMA.S_mo_306760.nonunitaryDivisorSum (2 ^ a * q) = 2 ^ a * q →
      ∃ k : ℕ, 2 ^ a * q = 4 * k ∧ Nat.Perfect k ∧ Even k

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (¬ ∃ a q : ℕ, q.Prime ∧ Odd q ∧ n = 2 ^ a * q) →
    OMA.S_mo_306760.nonunitaryDivisorSum n = n →
      ∃ k : ℕ, n = 4 * k ∧ Nat.Perfect k ∧ Even k

theorem main : H1 → H2 → type_of% @OMA.S_mo_306760.main := by
  intro h1 h2 n hn hs
  by_cases h : ∃ a q : ℕ, q.Prime ∧ Odd q ∧ n = 2 ^ a * q
  · obtain ⟨a, q, hq, hodd, rfl⟩ := h
    exact h1 a q hq hodd hs
  · exact h2 n hn h hs

end OMA.R_mo_306760_R2
