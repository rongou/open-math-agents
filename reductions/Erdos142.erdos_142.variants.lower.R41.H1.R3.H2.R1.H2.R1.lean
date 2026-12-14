import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H2_R1

open Real
open scoped Pointwise

/-- Interval modelling with a polynomial loss in the doubling constant.
Progressions in the model lift, possibly in reverse order. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ B : Finset ℕ, T ≤ B.card →
    ((B + B).card : ℝ) ≤ (B.card : ℝ) * log (B.card : ℝ) ^ 40 →
    ∃ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.range N ∧ B.card ≤ 2 * S.card ∧
      (N : ℝ) ≤ (S.card : ℝ) * log (S.card : ℝ) ^ 170 ∧
      ∀ k a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ S) →
        ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ B

/-- The quantitative ten-term progression problem in a bounded interval. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.range N → L ≤ S.card →
    (N : ℝ) ≤ (S.card : ℝ) * log (S.card : ℝ) ^ 170 →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1.H2 := by
  rintro ⟨T, model⟩ ⟨L, interval⟩
  refine ⟨max T (2 * L), fun B hB hSum => ?_⟩
  obtain ⟨N, S, hSN, hSize, hDensity, liftAP⟩ :=
    model B ((le_max_left _ _).trans hB) hSum
  have hLarge := (le_max_right T (2 * L)).trans hB
  obtain ⟨a, d, hd, hAP⟩ := interval N S hSN (by omega) hDensity
  exact liftAP 10 a d hd hAP

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H2_R1
