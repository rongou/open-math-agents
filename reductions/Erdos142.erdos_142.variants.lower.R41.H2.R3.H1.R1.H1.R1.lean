import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1_H1_R1

open Finset Real

/-- Excess second moment of occupancies on a family of affine progressions
of a common length. The pair indexing each progression gives its offset and stride. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 0 < N →
    ∀ A : Finset ℕ, A ⊆ Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
    D * N < (A.card : ℝ) * log (N : ℝ) ^ 3 →
    ∃ M : ℕ, 0 < M ∧ M < N ∧ log (N : ℝ) ^ 3 ≤ 2 * log (M : ℝ) ^ 3 ∧
      ∃ F : Finset (ℕ × ℕ), (∀ p ∈ F, 0 < p.2) ∧
        let c := fun p : ℕ × ℕ =>
          ((((Icc 1 M).filter fun i => p.1 + p.2 * i ∈ A).card : ℕ) : ℝ)
        (2 * ((A.card : ℝ) / N) * M) * (∑ p ∈ F, c p) < ∑ p ∈ F, (c p) ^ 2

/-- Size-biased averaging and affine pullback for progression-free sets. -/
def H2 : Prop :=
  ∀ (k M : ℕ) (A : Finset ℕ) (F : Finset (ℕ × ℕ)) (t : ℝ),
    0 < M → (A : Set ℕ).IsAPOfLengthFree k → (∀ p ∈ F, 0 < p.2) →
    let c := fun p : ℕ × ℕ =>
      ((((Icc 1 M).filter fun i => p.1 + p.2 * i ∈ A).card : ℕ) : ℝ)
    (t * M) * (∑ p ∈ F, c p) < ∑ p ∈ F, (c p) ^ 2 →
      ∃ B : Finset ℕ, B ⊆ Icc 1 M ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
        t ≤ (B.card : ℝ) / M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1.H1 := by
  intro hmom hpull k hk
  obtain ⟨D, hD, h⟩ := hmom k hk
  refine ⟨D, hD, ?_⟩
  intro N hN A hA hf hd
  obtain ⟨M, hM, hlt, hl, F, hF, hsum⟩ := h N hN A hA hf hd
  obtain ⟨B, hB, hb, ht⟩ := hpull k M A F _ hM hf hF hsum
  exact ⟨M, hM, hlt, B, hB, hb, ht, hl⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1_H1_R1
