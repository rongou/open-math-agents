import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R2_H1_R1

open Erdos142

-- Only the double-exponential interval lengths enter this combinatorial estimate.
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ Nat.Prime k →
    Summable (fun m : ℕ ↦ (8 : ℝ) ^ m *
      ((r k (2 ^ (2 ^ m + 1)) : ℝ) / 2 ^ (2 ^ m : ℕ)))

-- Splitting a dyadic interval into translates of two equal halves bounds its density.
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    Antitone (fun j : ℕ ↦ (r k (2 ^ (j + 1)) : ℝ) / 2 ^ j)

-- A block starting at index 2^m has length 2^m and quadratic weight at most 4^(m+1).
def H3 : Prop :=
  ∀ d : ℕ → ℝ, (∀ j, 0 ≤ d j) → Antitone d →
    Summable (fun m : ℕ ↦ (8 : ℝ) ^ m * d (2 ^ m)) →
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * d j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R2.H1 := by
  intro hSparse hDensity hBlock k hk hp
  have hs := hBlock _ (fun j ↦ by positivity) (hDensity k hk) (hSparse k hk hp)
  simpa only [mul_div_assoc] using hs

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R2_H1_R1
