import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2
-- Credit: @josusanmartin
-- A point on the line through two points is an affine combination of them, which makes the two coordinate cross products equal.

open EuclideanGeometry

lemma oma_cross (a b c : ℝ²) (h : c ∈ line[ℝ, a, b]) :
    (c 1 - a 1) * (b 0 - a 0) = (b 1 - a 1) * (c 0 - a 0) := by
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp h
  have e : ∀ i, c i = (1 - r) * a i + r * b i := by
    intro i
    rw [← hr, AffineMap.lineMap_apply_module]
    simp
  rw [e 0, e 1]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2.H3 := by
  intro S T' h e he
  exact oma_cross _ _ _ (h e he)
