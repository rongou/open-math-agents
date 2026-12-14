import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1

-- Credit: @zy32tang
/-
Transport a four-point line by mapping two of its generators. Its intersection
with the new point set is exactly the image of its old intersection. Recovering
the generators proves injectivity on lines, independently of the marking.
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1.H4 := by
  intro T U f P G sub inj inc rich keep marks
  have generators (M : AffineSubspace ℝ ℝ²) (hM : M ∈ G) :
      ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ line[ℝ,a,b] = M := by
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := (rich hM).1
    exact ⟨a, keep _ hM a ha (left_mem_affineSpan_pair ..),
      b, keep _ hM b hb (right_mem_affineSpan_pair ..), hab, rfl⟩
  have transport (M : AffineSubspace ℝ ℝ²) (hM : M ∈ G) :
      ∃ N ∈ linesWithPointsFor 4 (↑(U.image f) : Set ℝ²), ∀ x ∈ U, f x ∈ N ↔ x ∈ M := by
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := generators M hM
    let N := line[ℝ,f a,f b]
    have iffN := inc a ha b hb
    refine ⟨N, ⟨⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
      fun e => hab (inj ha hb e), rfl⟩, ?_⟩, iffN⟩
    have retained : (line[ℝ,a,b] : Set ℝ²) ∩ T ⊆ (U : Set ℝ²) :=
      fun x hx => keep _ hM x hx.2 hx.1
    have trace : (N : Set ℝ²) ∩ ↑(U.image f) = f '' ((line[ℝ,a,b] : Set ℝ²) ∩ T) := by
      ext y
      constructor
      · rintro ⟨hy, hyU⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyU
        exact ⟨x, ⟨(iffN x hx).mp hy, sub hx⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(iffN x (retained hx)).mpr hx.1, Finset.mem_image_of_mem f (retained hx)⟩
    rw [trace, (inj.mono retained).ncard_image]
    exact (rich hM).2
  choose! g hg using transport
  refine ⟨G.image g, Finset.card_image_of_injOn ?_, ?_, ?_⟩
  · intro M hM N hN e
    have shared (x : ℝ²) (hx : x ∈ U) (hxM : x ∈ M) : x ∈ N := by
      apply ((hg N hN).2 x hx).mp
      rw [← e]
      exact ((hg M hM).2 x hx).mpr hxM
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := generators M hM
    obtain ⟨c, _, d, _, _, rfl⟩ := generators N hN
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne
      (shared a ha (left_mem_affineSpan_pair ..))
      (shared b hb (right_mem_affineSpan_pair ..)) hab
  · intro N hN
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hN
    exact (hg M hM).1
  · intro N hN
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hN
    refine (marks M hM).trans (Finset.card_le_card_of_injOn f ?_ ?_)
    · intro x hx
      obtain ⟨hu, hL, hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem f hu, ((hg M hM).2 x hu).mpr hL, hp⟩
    · exact inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
