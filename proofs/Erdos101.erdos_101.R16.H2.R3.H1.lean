import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R3.H1 := by
  classical
  intro S t ht sparse
  let N := fun b : ℝ² => S.filter (fun a => a ≠ b ∧
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let n : ℝ := S.card
  let heavy := fun b : ℝ² => t * n < ((N b).card : ℝ)
  change ((S.filter heavy).card : ℝ) ≤ t * n at sparse
  let box := fun b : ℝ² => ({b} : Finset ℝ²) ×ˢ N b ×ˢ S ×ˢ S
  apply le_trans (b := ((S.biUnion box).card : ℝ))
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    rintro ⟨b, a, c, d⟩ h
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp h
    simp only [Finset.mem_product] at hm
    exact Finset.mem_biUnion.mpr ⟨b, hm.1, Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hm.2.1, hp.1, hp.2.2.2.1⟩, Finset.mem_product.mpr hm.2.2⟩⟩⟩
  have hn : 0 ≤ n := Nat.cast_nonneg _
  calc
    _ ≤ ∑ b ∈ S, ((box b).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ b ∈ S, ((if heavy b then n else 0) + t*n) * (n*n) := by
      apply Finset.sum_le_sum
      intro b hb
      simp only [box, Finset.card_product, Finset.card_singleton, one_mul, Nat.cast_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hn hn)
      by_cases h : heavy b
      · rw [if_pos h]
        have hN : ((N b).card : ℝ) ≤ n := by
          exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
        linarith [mul_nonneg ht hn]
      · rw [if_neg h, zero_add]
        exact le_of_not_gt h
    _ = (((S.filter heavy).card : ℝ) * n + n * (t*n)) * (n*n) := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp [Finset.sum_ite, n]
    _ ≤ (2*t) * n^4 := by
      calc
        _ ≤ (t*n*n + n*(t*n)) * (n*n) := by gcongr
        _ = _ := by ring
