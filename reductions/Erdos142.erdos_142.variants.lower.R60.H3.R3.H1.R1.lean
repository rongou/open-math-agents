import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1

open Real

/-- The combinatorial input bounds the number of occupied sites in an initial interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.range N → (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) ≤ D * (N + 1 : ℝ) / log ((N : ℝ) + 2) ^ (1 + δ)

/-- Partial summation spends half the logarithmic saving. On the dyadic
interval of index j, the resulting contribution is of order j^(-1-δ/2). -/
def H2 : Prop :=
  ∀ δ D : ℝ, 0 < δ → 0 < D → ∃ C : ℝ, ∀ B : Finset ℕ,
    (∀ N : ℕ, ((B ∩ Finset.range N).card : ℝ) ≤
      D * (N + 1 : ℝ) / log ((N : ℝ) + 2) ^ (1 + δ)) →
    (∑ n ∈ B, (log ((n : ℝ) + 2) ^ (1 + δ / 2) -
      log ((n : ℝ) + 1) ^ (1 + δ / 2))) ≤ C

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3.H1 := by
  intro hcount hsum k hk hm
  obtain ⟨δ, D, hδ, hD, h⟩ := hcount k hk hm
  obtain ⟨C, hC⟩ := hsum δ D hδ hD
  refine ⟨δ / 2, C, half_pos hδ, ?_⟩
  intro B hB
  apply hC
  intro N
  apply h N _ Finset.inter_subset_right
  intro S hS
  apply hB S
  intro x hx
  exact (Finset.mem_inter.mp (hS hx)).1

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1
