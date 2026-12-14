import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1

open Filter

/-- Quantitative progression forcing, parametrized by negative log density.
The interval length needed is at most exponential in a polynomial in t. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, ∀ t : ℝ, 1 ≤ t →
    ∀ N : ℕ, Real.exp ((B : ℝ) * (1 + t) ^ B) ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
        (N : ℝ) * Real.exp (-t) < S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- The double exponential scale eventually covers the forcing length
for every fixed polynomial degree at quadratic negative log density. -/
def H2 : Prop :=
  ∀ B : ℕ, ∀ᶠ m : ℕ in atTop,
    Real.exp ((B : ℝ) * (1 + (m : ℝ) ^ 2) ^ B) ≤ (4 : ℝ) ^ (2 ^ m : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2.H1 := by
  intro force scale k hk
  obtain ⟨B, hB⟩ := force k hk
  refine ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  filter_upwards [scale B, eventually_ge_atTop 1] with m hm hm₁
  intro S hS hfree
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have ht : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hN : Real.exp ((B : ℝ) * (1 + (m : ℝ) ^ 2) ^ B) ≤
      ((4 ^ (2 ^ m) : ℕ) : ℝ) := by simpa using hm
  apply le_of_not_gt
  intro hlarge
  apply hfree
  apply hB _ ht _ hN S hS
  norm_num at hlarge ⊢
  exact hlarge

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1
