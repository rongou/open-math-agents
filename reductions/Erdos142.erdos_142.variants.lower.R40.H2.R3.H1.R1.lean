import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1

open Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R40 (card_le_r)

/-- Summability of the extremal four-term progression-free densities on dyadic scales. -/
def H1 : Prop :=
  Summable fun j : ℕ => (r 4 (2 ^ j) : ℝ) / (2 : ℝ) ^ j

/-- Dyadic counting criterion for convergence of a reciprocal series.
The counting bound is required only for finite subsets of the positive prefix. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (b : ℕ → ℕ),
    (∀ (j : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 (2 ^ j) →
      (S : Set ℕ) ⊆ A → S.card ≤ b j) →
    (Summable fun j : ℕ => (b j : ℝ) / (2 : ℝ) ^ j) →
    Summable (A.indicator (fun n : ℕ => (n : ℝ)⁻¹))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3.H1 := by
  intro hdensity hcount A hA
  apply hcount A (fun j => r 4 (2 ^ j)) _ hdensity
  intro j S hprefix hsub
  exact card_le_r hprefix (fun T hT hAP => hA T (hT.trans hsub) hAP)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1
