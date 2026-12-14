import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

/-! A uniform lower density beats the square-root loss after choosing the cutoff first. -/
-- Source: reductions/Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R3.lean

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3_H3_R1

open Finset
open scoped Classical

/-- A positive lower bound along arbitrarily large windows, uniform in the cutoff. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ D B₀ : ℕ, 0 < D ∧ ∀ B : ℕ, B₀ ≤ B → 2 * k + 2 ≤ B →
    let M := B.factorial ^ (k + 1)
    ∀ T₀ : ℕ, ∃ T : ℕ, T₀ ≤ T ∧
      T ≤ D * ((range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (M * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * (((((M * (t + 1) - 1) - i) / p) / p ^ r) % p))).card

/-- For a fixed multiplier the square-root loss is eventually negligible. -/
def H2 : Prop :=
  ∀ D k B M : ℕ, 0 < D → 2 * D * (k + 1) ≤ B →
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3.H3 := by
  intro density loss k hk
  obtain ⟨D, B₀, hD, hb⟩ := density k hk
  let B := max B₀ (max (2 * k + 2) (2 * D * (k + 1)))
  have hB : 2 * k + 2 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hlarge : 2 * D * (k + 1) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T₀, ht⟩ := loss D k B (B.factorial ^ (k + 1)) hD hlarge
  obtain ⟨T, hT, hc⟩ := hb B (le_max_left _ _) hB T₀
  refine ⟨B, T, hB, ?_⟩
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (ht T hT) hc)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3_H3_R1
