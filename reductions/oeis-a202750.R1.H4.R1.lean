import OMAReductions.R_oeis_a202750_R1

-- Reduction oeis-a202750.R1.H4.R1 of step oeis-a202750.R1.H4 (rows x = 196, -324, 1296, 5776 of A202750)
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step is the conjunction of the local statements of four rows at the primes not dividing x. The rows need
-- different certificates (different pole curves on G = 0 for each x), so they are proved independently:
-- H1 is the row x = 196, H2 the row x = -324, H3 the row x = 1296, H4 the row x = 5776, each stated exactly as in
-- the step.

namespace OMA.R_oeis_a202750_R1_H4_R1

open OMA.S_oeis_a202750

/-- Row x = 196 at the primes not dividing x. -/
def H1 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 196 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((120 * k + 109 : ℕ) : ℤ) * row 196 k

/-- Row x = -324 at the primes not dividing x. -/
def H2 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -324 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((34 * k + 31 : ℕ) : ℤ) * row (-324) k

/-- Row x = 1296 at the primes not dividing x. -/
def H3 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 1296 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((130 * k + 121 : ℕ) : ℤ) * row 1296 k

/-- Row x = 5776 at the primes not dividing x. -/
def H4 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 5776 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((816 * k + 769 : ℕ) : ℤ) * row 5776 k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a202750_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a202750_R1.H4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a202750_R1_H4_R1
