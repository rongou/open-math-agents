import OMAReductions.R_Erdos654_erdos_654_variants_general_position_R1

-- Step Erdos654.erdos_654.variants.general_position.R1.H2: hypothesis H2 of reduction Erdos654.erdos_654.variants.general_position.R1
-- Credit: @Value-DD
-- H2 := ∀ A : Finset ℝ², NonTrilinear (A : Set ℝ²) → ∀ y ∈ A, ∀ z ∈ A, y ≠ z → #(A.filter fun x => dist x y = dist x z) ≤ 2

theorem e654_collinear_perpBisector (y z : EuclideanSpace ℝ (Fin 2)) (hyz : y ≠ z) :
    Collinear ℝ (AffineSubspace.perpBisector y z : Set (EuclideanSpace ℝ (Fin 2))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  rw [collinear_iff_rank_le_one]
  have h1 : vectorSpan ℝ (AffineSubspace.perpBisector y z : Set (EuclideanSpace ℝ (Fin 2))) =
      (ℝ ∙ (z -ᵥ y))ᗮ := by
    rw [← AffineSubspace.direction_perpBisector]
    rfl
  rw [h1, ← Module.finrank_eq_rank, Submodule.finrank_orthogonal_span_singleton (n := 1)]
  · simp
  · exact vsub_ne_zero.mpr hyz.symm

theorem OMA.solution : OMA.R_Erdos654_erdos_654_variants_general_position_R1.H2 := by
  intro A hA y hy z hz hyz
  by_contra hlt
  rw [not_le, Finset.two_lt_card] at hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hlt
  simp at ha hb hc
  apply hA (Finset.mem_coe.mpr ha.1) (Finset.mem_coe.mpr hb.1) (Finset.mem_coe.mpr hc.1) hab hbc hac
  apply (e654_collinear_perpBisector y z hyz).subset
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl
  · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr ha.2
  · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hb.2
  · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hc.2

