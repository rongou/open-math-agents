import OMAReductions.R_Erdos101_erdos_101_R21_H2_R3_H1_R1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R3_H1_R1.H2 := by
  classical
  intro S a ha
  let pencil := {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}
  have hfin : pencil.Finite := by
    apply ((S ×ˢ S).image (fun e => line[ℝ, e.1, e.2])).finite_toSet.subset
    intro L hL
    obtain ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩ := hL.1
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun b => b ∈ L)).erase a
  change _ ≤ 3 * pencil.ncard
  rw [Set.ncard_eq_toFinset_card pencil hfin]
  calc
    _ ≤ (hfin.toFinset.biUnion others).card := by
      apply Finset.card_le_card
      intro b hb
      obtain ⟨hbS, hab, hline⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_biUnion.mpr ⟨line[ℝ, a, b],
        hfin.mem_toFinset.mpr ⟨hline, left_mem_affineSpan_pair ℝ a b⟩,
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_filter.mpr
          ⟨hbS, right_mem_affineSpan_pair ℝ a b⟩⟩⟩
    _ ≤ ∑ L ∈ hfin.toFinset, (others L).card := Finset.card_biUnion_le
    _ = ∑ _L ∈ hfin.toFinset, 3 := by
      apply Finset.sum_congr rfl
      intro L hL
      obtain ⟨hfour, haL⟩ := hfin.mem_toFinset.mp hL
      have hcoe : ((S.filter (fun b => b ∈ L) : Finset ℝ²) : Set ℝ²) =
          (L : Set ℝ²) ∩ (S : Set ℝ²) := by ext b; simp [and_comm]
      have hc := hfour.2
      change ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 at hc
      rw [← hcoe, Set.ncard_coe_finset] at hc
      simp [others, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, haL⟩), hc]
    _ = _ := by simp [Nat.mul_comm]
