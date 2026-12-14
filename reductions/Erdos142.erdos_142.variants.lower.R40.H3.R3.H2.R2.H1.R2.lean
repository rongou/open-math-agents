import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R2

open Filter Erdos142 R_Erdos142_erdos_142_variants_lower_R40

/-- The five-term quasipolynomial density estimate for subsets of an interval. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ A) →
      (A.card : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ ε)

/-- Stretched exponential decay absorbs any fixed polynomial on geometric scales. -/
def H2 : Prop :=
  ∀ b c ε : ℝ, 1 < b → 0 < c → 0 < ε → ∀ m : ℕ, ∀ᶠ j : ℕ in atTop,
    Real.exp (-c * (Real.log (b ^ j)) ^ ε) * (j : ℝ) ^ m ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2.H1 := by
  intro hd ha
  obtain ⟨C, c, ε, hC, hc, hε, h⟩ := hd
  refine ⟨C, hC, ?_⟩
  have ht : Tendsto (fun j : ℕ => (4 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually h, ha 4 c ε (by norm_num) hc hε 3] with j hj hs
  obtain ⟨A, hA, hf, he⟩ := exists_maximizer (by decide : 1 < 5) (4 ^ j)
  have hb := hj A hA ((apFree_iff (by decide : 1 < 5)).mp hf)
  push_cast at hb
  rw [he]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (show 0 ≤ (j : ℝ) ^ 3 by positivity)
    _ = C * 4 ^ j * (Real.exp (-c * (Real.log ((4 : ℝ) ^ j)) ^ ε) * (j : ℝ) ^ 3) := by ring
    _ ≤ C * 4 ^ j := by
      simpa using mul_le_mul_of_nonneg_left hs (show 0 ≤ C * 4 ^ j by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R2
