import OMAStatements.S_oeis_a166678

-- Reduction oeis-a166678.R1 of OEIS A166678.
-- Credit: @anywheredoor

namespace OMA.R_oeis_a166678_R1

open OMA.S_oeis_a166678 (P)

theorem integer_endpoint (m : ℕ) :
    ⌊(Real.sqrt (m : ℝ) + 1) ^ 2⌋₊ = m + 1 + Nat.sqrt (4 * m) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)
  have hs4 : Real.sqrt ((4 * m : ℕ) : ℝ) = 2 * Real.sqrt (m : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by norm_num]
  have hr : (Real.sqrt (m : ℝ) + 1) ^ 2 =
      Real.sqrt ((4 * m : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) := by
    rw [hs4]
    push_cast
    nlinarith only [hs]
  rw [hr, Nat.floor_add_natCast (Real.sqrt_nonneg _) (m + 1),
    Real.nat_floor_real_sqrt_eq_nat_sqrt, add_comm]

theorem count_iff_nth {m x n : ℕ} (hn : 1 ≤ n) :
    n ≤ Nat.primeCounting x - Nat.primeCounting m ↔
      Nat.nth Nat.Prime (Nat.primeCounting m + n - 1) ≤ x := by
  have h := Nat.lt_nth_iff_count_lt (p := Nat.Prime)
    Nat.infinite_setOfPred_prime (a := Nat.primeCounting m + n - 1) (b := x + 1)
  change _ < Nat.primeCounting x ↔ _ at h
  omega

/-- A finite prefix that admits explicit Lucas certificates. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 18 →
    n ≤ Nat.primeCounting (P n + 1 + Nat.sqrt (4 * P n)) - Nat.primeCounting (P n)

/-- The n-th prime strictly above the primorial lies below the integer endpoint. -/
def H2 : Prop :=
  ∀ n : ℕ, 18 < n →
    Nat.nth Nat.Prime (Nat.primeCounting (P n) + n - 1) ≤ P n + 1 + Nat.sqrt (4 * P n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a166678.main := by
  intro h1 h2 n hn
  rw [integer_endpoint]
  by_cases hSmall : n ≤ 18
  · exact h1 n hn hSmall
  · exact (count_iff_nth hn).2 (h2 n (by omega))

end OMA.R_oeis_a166678_R1
