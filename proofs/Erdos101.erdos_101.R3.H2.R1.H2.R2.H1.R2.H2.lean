import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R2
-- Credit: @HomelessNoodles
-- H2 := ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),   (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →   (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

/-
Every line L of L4 is the affine span of two distinct points p, q of T. If L also contains a point
b of B, then one of p, q (call it t) differs from b, and the line through the two distinct points
b, t of L is L itself. So the lines counted on the left all lie in the image of B x T under
(b, t) mapsto the affine span of b and t, which has at most |B| |T| elements.
-/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2.H2 := by
  intro T B L4 hL4
  classical
  have key : L4.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆
      (B ×ˢ T).image (fun x => affineSpan ℝ ({x.1, x.2} : Set ℝ²)) := by
    intro L hL
    obtain ⟨hL4m, b, hb, hbL⟩ := Finset.mem_filter.mp hL
    have hmem := hL4 L hL4m
    simp only [linesWithPointsFor, Set.mem_ofPred_eq] at hmem
    obtain ⟨⟨p, hp, q, hq, hpq, hLeq⟩, -⟩ := hmem
    subst hLeq
    have hpL : p ∈ affineSpan ℝ ({p, q} : Set ℝ²) := left_mem_affineSpan_pair _ _ _
    by_cases hpb : p = b
    · aesop
    · refine Finset.mem_image.mpr ⟨(b, p), Finset.mem_product.mpr ⟨hb, hp⟩, ?_⟩
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hbL hpL (Ne.symm hpb)
  calc (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card
      ≤ ((B ×ˢ T).image (fun x => affineSpan ℝ ({x.1, x.2} : Set ℝ²))).card :=
        Finset.card_le_card key
    _ ≤ (B ×ˢ T).card := Finset.card_image_le
    _ = B.card * T.card := Finset.card_product _ _
