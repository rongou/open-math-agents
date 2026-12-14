import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1

-- Credit: @zy32tang
/-
Pull a putative collinear set back to the original finite configuration.
Two points determine a line there, and the incidence equivalence puts all
the preimages on it. The same reflection of incidence keeps two distinct
anchor lines distinct after mapping their endpoints.
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1.H2 := by
  intro U B f sub inj inc cap gen S A
  constructor
  · intro Y hY _ five col
    let X := (U : Set ℝ²) ∩ f ⁻¹' Y
    have xu : X ⊆ (U : Set ℝ²) := Set.inter_subset_left
    have image : f '' X = Y := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hY hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have size : X.ncard = 5 := by rw [← (inj.mono xu).ncard_image, image, five]
    have fin := U.finite_toSet.subset xu
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard fin).mp (by omega)
    have pair : f a ≠ f b := fun h => hab (inj ha.1 hb.1 h)
    have onLine : X ⊆ (line[ℝ,a,b] : Set ℝ²) := by
      intro x hx
      exact (inc a ha.1 b hb.1 x hx.1).mp
        (col.mem_affineSpan_of_mem_of_ne ha.2 hb.2 hx.2 pair)
    have straight : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
      rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_pair ℝ a b
    exact cap X xu fin size (straight.subset onLine)
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    rcases gen z hz with h | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, diff, h₁, h₂⟩
    · exact Or.inl (Finset.mem_image_of_mem f h)
    right
    have reflect := inc c (sub hc) d (sub hd)
    refine ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
      f c, Finset.mem_image_of_mem f hc, f d, Finset.mem_image_of_mem f hd,
      fun e => hab (inj (sub ha) (sub hb) e), fun e => hcd (inj (sub hc) (sub hd) e), ?_,
      (inc a (sub ha) b (sub hb) z hz).mpr h₁, (reflect z hz).mpr h₂⟩
    intro e
    have ac := (reflect a (sub ha)).mp (e ▸ left_mem_affineSpan_pair ℝ (f a) (f b))
    have bc := (reflect b (sub hb)).mp (e ▸ right_mem_affineSpan_pair ℝ (f a) (f b))
    exact diff (affineSpan_pair_eq_of_mem_of_mem_of_ne ac bc hab)
