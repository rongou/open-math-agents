import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R3.H1 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

open EuclideanGeometry Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro T B L4 hL4
  calc _ ≤ ((B ×ˢ T).image fun e => line[ℝ, e.1, e.2]).card := card_le_card fun L hL => by
        obtain ⟨hL, a, ha, onL⟩ := mem_filter.mp hL
        have h := hL4 L hL
        dsimp only [linesWithPointsFor] at h
        obtain ⟨⟨p, hp, q, hq, pq, rfl⟩, -⟩ := h
        obtain ⟨x, hx, ne, hx'⟩ : ∃ x ∈ T, a ≠ x ∧ x ∈ line[ℝ, p, q] := by
          by_cases ap : a = p
          · exact ⟨q, hq, ap ▸ pq, right_mem_affineSpan_pair ..⟩
          · exact ⟨p, hp, ap, left_mem_affineSpan_pair ..⟩
        exact mem_image.2 ⟨(a, x), mem_product.2 ⟨ha, hx⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne onL hx' ne⟩
    _ ≤ _ := card_image_le.trans (card_product B T).le
