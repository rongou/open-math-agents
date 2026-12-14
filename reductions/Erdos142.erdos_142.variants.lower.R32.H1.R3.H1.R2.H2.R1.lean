import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1

open Filter Real

/-- Quantitative density threshold for a long arithmetic progression. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → 5 ∣ k → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ) / exp (log (N : ℝ) ^ γ) < A.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- The strictly increasing endpoint pairs bound the number of triples. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (D : Finset ℕ), 0 ∉ D →
    2 * ((A ×ˢ D).filter fun p =>
      p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card ≤ A.card * (A.card - 1)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2.H2 := by
  intro hdensity hcount k hk hfive
  obtain ⟨γ, hγ, hevent⟩ := hdensity k hk hfive
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hevent] with N hN
  intro A hA hfree
  have hs := le_of_not_gt (fun h => hfree (hN A hA h))
  have hc := hcount A (Finset.Icc 1 N) (by simp)
  have hp : A.card * (A.card - 1) ≤ A.card * A.card :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hb := Finset.card_le_card hA
  have hn : A.card ≤ N := by simpa using hb
  have ht : ((A ×ˢ Finset.Icc 1 N).filter fun p =>
      p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card ≤ A.card * N :=
    le_trans (by omega : _ ≤ A.card * A.card) (Nat.mul_le_mul_left _ hn)
  calc
    _ ≤ (A.card : ℝ) * N := by exact_mod_cast ht
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      simpa only [div_mul_eq_mul_div, sq] using h

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1
