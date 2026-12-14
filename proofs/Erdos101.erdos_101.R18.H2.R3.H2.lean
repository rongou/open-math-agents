import OMAReductions.R_Erdos101_erdos_101_R18_H2_R3

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R3.H2 := by
  classical
  intro t ht S
  let A := fun b : ℝ² => S.filter (fun a => a ≠ b ∧
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let n : ℝ := S.card
  let high := fun b => t * n ≤ ((A b).card : ℝ)
  let B : Finset (Σ _ : ℝ², ℝ² × ℝ² × ℝ²) :=
    S.sigma (fun b => A b ×ˢ S ×ˢ S)
  apply le_trans (b := (B.card : ℝ))
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun q => ⟨q.2.1, q.1, q.2.2⟩)
    · rintro ⟨a,b,c,d⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h
      exact Finset.mem_sigma.mpr ⟨h.1.2.1, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨h.1.1, h.2.1, h.2.2.2.2.1⟩,
          Finset.mem_product.mpr h.1.2.2⟩⟩
    · rintro ⟨a,b,c,d⟩ _ ⟨a',b',c',d'⟩ _ h
      cases h
      rfl
  · change (B.card : ℝ) ≤ t * n ^ 4 + ((S.filter high).card : ℝ) * n ^ 3
    have hn : 0 ≤ n := Nat.cast_nonneg _
    calc
      (B.card : ℝ) = ∑ b ∈ S, ((A b).card : ℝ) * (n * n) := by
        simp [B, Finset.card_sigma, n]
      _ ≤ ∑ b ∈ S, (t * n ^ 3 + (if high b then n ^ 3 else 0)) := by
        apply Finset.sum_le_sum
        intro b _
        by_cases h : high b
        · rw [if_pos h]
          have hd : ((A b).card : ℝ) ≤ n := by
            exact Nat.cast_le.mpr (Finset.card_filter_le S _)
          have := mul_le_mul_of_nonneg_right hd (mul_nonneg hn hn)
          nlinarith [mul_nonneg ht.le (pow_nonneg hn 3)]
        · rw [if_neg h]
          have hd : ((A b).card : ℝ) ≤ t * n := (lt_of_not_ge h).le
          have := mul_le_mul_of_nonneg_right hd (mul_nonneg hn hn)
          linarith only [this]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [n]
        ring
