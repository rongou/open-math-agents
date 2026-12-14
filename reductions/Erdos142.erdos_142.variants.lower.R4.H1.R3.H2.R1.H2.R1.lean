import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1_H2_R1

open Filter Real

/-- Quantitative extremal bound for a single nonconstant progression. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ M : ℕ in atTop, ∀ B : Finset ℕ,
    B ⊆ Finset.Icc 1 M → (M : ℝ) ≤ (log M) ^ 5 * B.card →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B

/-- Sampling a short affine interval and deleting one point per surviving
progression extracts a dense progression-free set if the global count is small. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ L : ℕ, ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ (log N) ^ 4 * A.card →
    (((Finset.Icc 1 N ×ˢ Finset.range (N + 1)).filter
      fun p : ℕ × ℕ => ∀ i < k, p.1 + i * p.2 ∈ A).card) ^ 2 < N ^ 3 →
    ∃ M ≥ L, ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧
      (M : ℝ) ≤ (log M) ^ 5 * B.card ∧
      ∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1.H2 := by
  intro extremal extract k hk
  obtain ⟨L, hL⟩ := eventually_atTop.mp (extremal k hk)
  filter_upwards [extract k hk L] with N hN
  intro A hA hdens
  by_contra! hfew
  obtain ⟨M, hM, B, hB, hd, hfree⟩ := hN A hA hdens hfew
  obtain ⟨a, d, hpos, hall⟩ := hL M hM B hB hd
  obtain ⟨i, hi, hout⟩ := hfree a d hpos
  exact hout (hall i hi)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1_H2_R1
