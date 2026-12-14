import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2_H1_R1

open Real Filter

/-- A dense subset of a test interval contains a nonconstant progression. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ t : ℝ in atTop,
    ∃ M : ℕ, t ≤ M ∧ (M : ℝ) ≤ exp (t ^ b / 8) ∧
      ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M → (M : ℝ) ≤ 4 * t * B.card →
        ∃ x d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, x + i * d ∈ B

/-- Finite Varnavides averaging transfers a single test length to all intervals. -/
def H2 : Prop :=
  ∀ (k M : ℕ) (t : ℝ), 3 ≤ k → 2 ≤ t → t ≤ M →
    (∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M → (M : ℝ) ≤ 4 * t * B.card →
      ∃ x d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, x + i * d ∈ B) →
    ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ t * A.card →
      (N : ℝ) ^ 2 ≤ (M : ℝ) ^ 8 *
        (((A ×ˢ Finset.range (N+1)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2.H1 := by
  intro density average k hk
  obtain ⟨b, hb, hb', htest⟩ := density k hk
  refine ⟨b, hb, hb', ?_⟩
  filter_upwards [htest, eventually_ge_atTop (2 : ℝ)] with t ht ht2
  obtain ⟨M, htM, hM, hprogression⟩ := ht
  intro N A hA hsize
  apply (average k M t hk ht2 htM hprogression N A hA hsize).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    (M : ℝ) ^ 8 ≤ (exp (t ^ b / 8)) ^ 8 := by gcongr
    _ = exp (t ^ b) := by rw [← Real.exp_nat_mul]; congr 1; ring

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2_H1_R1
