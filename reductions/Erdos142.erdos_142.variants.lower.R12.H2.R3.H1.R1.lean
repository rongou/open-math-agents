import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1

open Erdos142 Real

-- The combinatorial input concerns only unweighted extremal cardinalities.
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ Nat.Prime k →
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * (r k (2 ^ (j + 1)) : ℝ) / 2 ^ j)

-- On each dyadic shell the increment is bounded by a constant times
-- the square of its index divided by its left endpoint.
def H2 : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ j n : ℕ, 2 ^ j ≤ n → n < 2 ^ (j + 1) →
    log ((n + 1 : ℕ) : ℝ) ^ 3 - log (n : ℝ) ^ 3 ≤
      D * (((j : ℝ) + 1) ^ 2 / 2 ^ j)

-- Count a finite set against a nonnegative shellwise majorant.
def H3 : Prop :=
  ∀ (k : ℕ) (A : Finset ℕ), (A : Set ℕ).IsAPOfLengthFree k →
    ∀ (w b : ℕ → ℝ), w 0 = 0 → (∀ j, 0 ≤ b j) →
    (∀ j n : ℕ, 2 ^ j ≤ n → n < 2 ^ (j + 1) → w n ≤ b j) →
    Summable (fun j ↦ b j * (r k (2 ^ (j + 1)) : ℝ)) →
    ∑ n ∈ A, w n ≤ ∑' j, b j * (r k (2 ^ (j + 1)) : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3.H1 := by
  intro hSeries hWeight hCount k hk hp
  obtain ⟨D, hD, hInc⟩ := hWeight
  let b (j : ℕ) : ℝ := D * (((j : ℝ) + 1) ^ 2 / 2 ^ j)
  have hs : Summable (fun j ↦ b j * (r k (2 ^ (j + 1)) : ℝ)) := by
    simpa [b, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (hSeries k hk hp).mul_left D
  refine ⟨_, fun A hA ↦ hCount k A hA _ b (by simp) (fun j ↦ ?_) hInc hs⟩
  dsimp [b]
  positivity

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1
