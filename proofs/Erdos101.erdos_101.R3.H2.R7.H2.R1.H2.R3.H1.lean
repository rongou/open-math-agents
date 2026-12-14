import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

private lemma anchor_line_cap_two {T B : Finset ℝ²} (hBT : B ⊆ T)
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) {M : AffineSubspace ℝ ℝ²}
    (hM : M ∈ B.offDiag.image (fun ab => line[ℝ, ab.1, ab.2])) :
    ((T \ B).filter (fun p => p ∈ M)).card ≤ 2 := by
  obtain ⟨⟨a, b⟩, hab_od, hMeq⟩ := Finset.mem_image.mp hM
  dsimp only at hMeq
  subst hMeq
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hab_od
  by_contra hgt
  push Not at hgt
  let S5 : Finset ℝ² := insert a (insert b ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])))
  have ha_not : a ∉ (T \ B).filter (fun p => p ∈ line[ℝ, a, b]) := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 ha
  have hb_not : b ∉ (T \ B).filter (fun p => p ∈ line[ℝ, a, b]) := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hb
  have ha_not2 : a ∉ insert b ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hab, ha_not⟩
  have hcard : 5 ≤ S5.card := by
    rw [Finset.card_insert_of_notMem ha_not2, Finset.card_insert_of_notMem hb_not]
    omega
  obtain ⟨W, hWS5, hW5⟩ := Finset.exists_subset_card_eq hcard
  have hWsub : (W : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    have hxS5 := hWS5 hx
    simp only [S5, Finset.mem_insert, Finset.mem_filter, Finset.mem_sdiff] at hxS5
    rcases hxS5 with hxa | hxb | ⟨⟨hxT, _⟩, _⟩
    · rw [hxa]; exact hBT ha
    · rw [hxb]; exact hBT hb
    · exact hxT
  have hW_sub_L : (W : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := by
    intro x hx
    have hxS5 := hWS5 hx
    simp only [S5, Finset.mem_insert, Finset.mem_filter] at hxS5
    rcases hxS5 with hxa | hxb | ⟨_, hxL⟩
    · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
    · rw [hxb]; exact right_mem_affineSpan_pair ℝ a b
    · exact hxL
  have hLcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    refine ⟨r, ?_⟩
    rw [← hr, AffineMap.lineMap_apply]
  have hWcol : Collinear ℝ (W : Set ℝ²) := hLcol.subset hW_sub_L
  exact hnc (W : Set ℝ²) hWsub W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) hWcol

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3.H1 := by
  classical
  intro T B U cap sub hu A ha
  let pts (a b : ℝ²) := (T \ B).filter (fun p => p ∈ line[ℝ, a, b])
  let allTriples := (B ×ˢ (B ×ˢ B)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2)
  let lines (t : ℝ² × ℝ² × ℝ²) := ((pts t.1 t.2.1) ×ˢ (pts t.1 t.2.2)).image
    (fun pq => line[ℝ, pq.1, pq.2])
  have bound (a b : ℝ²) (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) :
      (pts a b).card ≤ 2 := anchor_line_cap_two sub cap
        (mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,hne⟩, rfl⟩)
  apply le_trans (Finset.card_le_card (t := allTriples.biUnion lines) ?_)
  · apply le_trans card_biUnion_le
    calc
      _ ≤ ∑ _t ∈ allTriples, 4 := by
        apply sum_le_sum
        intro t ht
        obtain ⟨hm, hab, hac⟩ := mem_filter.mp ht
        obtain ⟨ha, hb, hc⟩ := (by simpa only [mem_product] using hm :
          t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B)
        apply le_trans card_image_le
        rw [card_product]
        exact Nat.mul_le_mul (bound _ _ ha hb hab) (bound _ _ ha hc hac)
      _ ≤ 4 * B.card ^ 3 := by
        have h := card_le_card (filter_subset (fun t : ℝ² × ℝ² × ℝ² =>
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2) (B ×ˢ (B ×ˢ B)))
        change allTriples.card ≤ _ at h
        simp only [card_product] at h
        simp only [sum_const, smul_eq_mul]
        nlinarith
  · intro L hL
    obtain ⟨hA, p, hp, q, hq, hpq, hpL, hqL, a, haB, b, hbB, c, hcB,
      hab, hac, hpab, hqac⟩ := mem_filter.mp hL
    refine mem_biUnion.mpr ⟨(a,b,c), mem_filter.mpr ⟨?_, hab, hac⟩, ?_⟩
    · exact mem_product.mpr ⟨haB, mem_product.mpr ⟨hbB,hcB⟩⟩
    · refine mem_image.mpr ⟨(p,q), mem_product.mpr
        ⟨mem_filter.mpr ⟨hu hp,hpab⟩, mem_filter.mpr ⟨hu hq,hqac⟩⟩, ?_⟩
      obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := ha L hA
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
