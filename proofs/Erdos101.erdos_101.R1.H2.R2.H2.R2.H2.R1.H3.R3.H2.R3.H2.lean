import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4.R1.H2
-- Shorter proof of the identical statement: port of the merged proof of Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R3.H3.R1.H2.R1.H2 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R3.H2 := by
  intro V X Y G hXY hG
  classical
  have key : ∀ L ∈ G, ∃ z ∈ X ×ˢ Y, line[ℝ, z.1, z.2] = L := by
    intro L hL
    obtain ⟨⟨⟨p, -, q, -, -, hL'⟩, -⟩, ⟨x, hx, hxL⟩, ⟨y, hy, hyL⟩⟩ := hG L hL
    subst hL'
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL
      (by rintro (h : x = y); subst h; exact Finset.disjoint_left.mp hXY hx hy)⟩
  choose! f hf hfL using key
  calc G.card = (G.image f).card :=
        (Finset.card_image_of_injOn (fun a ha b hb hab => by
          rw [← hfL a ha, ← hfL b hb]; exact congrArg (fun z => line[ℝ, z.1, z.2]) hab)).symm
    _ ≤ _ := Finset.card_le_card (by
      intro z hz
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨hf L hL, by rw [hfL L hL]; exact hL⟩)
