import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R1

open Filter Erdos142 R_Erdos142_erdos_142_variants_lower_R40

/-- The five-term case of the quasipolynomial progression bound. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ A) →
    (A.card : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ ε)

/-- Stretched exponential decay in the logarithm absorbs a cubic on geometric scales. -/
def H2 : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε → ∀ᶠ j : ℕ in atTop,
    Real.exp (-c * (Real.log ((4 : ℝ) ^ j)) ^ ε) * (j : ℝ) ^ 3 ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2.H1 := by
  rintro ⟨C, c, ε, hC, hc, hε, hbound⟩ hdecay
  refine ⟨C, hC, ?_⟩
  filter_upwards [hdecay c ε hc hε, eventually_ge_atTop 1] with j hj hjpos
  have hN : 2 ≤ 4 ^ j := by
    calc
      2 ≤ 4 ^ 1 := by decide
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hjpos
  obtain ⟨A, hsub, hfree, hcard⟩ := exists_maximizer (by decide : 1 < 5) (4 ^ j)
  have hA := hbound _ hN A hsub ((apFree_iff (by decide : 1 < 5)).mp hfree)
  push_cast at hA
  rw [hcard]
  calc
    _ ≤ (C * 4 ^ j * Real.exp (-c * (Real.log ((4 : ℝ) ^ j)) ^ ε)) * (j : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    _ = C * 4 ^ j * (Real.exp (-c * (Real.log ((4 : ℝ) ^ j)) ^ ε) * (j : ℝ) ^ 3) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hj (show 0 ≤ C * 4 ^ j by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R1
