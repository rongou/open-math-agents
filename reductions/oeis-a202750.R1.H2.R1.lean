import OMAReductions.R_oeis_a202750_R1

-- Reduction oeis-a202750.R1.H2.R1 of step oeis-a202750.R1.H2 (rows x = -64, 4, 36 of A202750)
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step is the conjunction of the local statements of three rows at the primes not dividing x. The rows need
-- different certificates (different pole curves on G = 0 for each x), so they are proved independently:
-- H1 is the row x = -64, H2 the row x = 4, H3 the row x = 36, each stated exactly as in the step.

namespace OMA.R_oeis_a202750_R1_H2_R1

open OMA.S_oeis_a202750

/-- Row x = -64 at the primes not dividing x. -/
def H1 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -64 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((8 * k + 7 : ℕ) : ℤ) * row (-64) k

/-- Row x = 4 at the primes not dividing x. -/
def H2 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 4 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((24 * k + 17 : ℕ) : ℤ) * row 4 k

/-- Row x = 36 at the primes not dividing x. -/
def H3 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 36 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((8 * k + 7 : ℕ) : ℤ) * row 36 k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a202750_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a202750_R1.H2
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a202750_R1_H2_R1
