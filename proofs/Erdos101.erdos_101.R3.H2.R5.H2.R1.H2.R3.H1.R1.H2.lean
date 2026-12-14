import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H1_R1

-- Step Erdos101.erdos_101.R3.H2.R5.H2.R1.H2.R3.H1.R1.H2:
-- hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R5.H2.R1.H2.R3.H1.R1.
-- Credit: the exceptional-point estimate is extracted from the merged proof of
-- Erdos101.erdos_101.R3.H2.R5.H2.R1.H2.R3.H1, itself copied from the accepted
-- proof of Erdos101.erdos_101.R3.H2.R5.H2.R1.H2.R1.H1 by @yongukpark;
-- extraction and repacking for this step by @markbentzjr.

open EuclideanGeometry Finset
open scoped Classical

namespace OMA.P_Erdos101_R3_H2_R5_H2_R1_H2_R3_H1_R1_H2

private noncomputable def exceptionalPoints (U B D : Finset ℝ²) : Finset ℝ² :=
  U.filter fun q => ∃ a ∈ B ∩ D, ∃ b ∈ B, a ≠ b ∧ q ∈ line[ℝ, a, b]

private theorem exceptional_card {U : Finset ℝ²} {P : Fin 4 → Finset ℝ²}
    (disjU : ∀ i, Disjoint U (P i))
    (cap : NonCollinearFor 5 ((U ∪ univ.biUnion P : Finset ℝ²) : Set ℝ²))
    (D : Finset ℝ²) (i : Fin 4) :
    (exceptionalPoints U (P i) D).card ≤ 2 * ((P i).card * ((P i) ∩ D).card) := by
  let pairs := (((P i) ∩ D) ×ˢ P i).filter (fun ab => ab.1 ≠ ab.2)
  let points (ab : ℝ² × ℝ²) := U.filter fun q => q ∈ line[ℝ, ab.1, ab.2]
  have sub : exceptionalPoints U (P i) D ⊆ pairs.biUnion points := by
    intro q hq
    obtain ⟨hqU, a, ha, b, hb, hne, hl⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hne⟩,
      mem_filter.mpr ⟨hqU, hl⟩⟩
  have hpair (ab) (h : ab ∈ pairs) : (points ab).card ≤ 2 := by
    obtain ⟨h, hne⟩ := mem_filter.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    exact OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1.anchor_line_meets_U_le_two
      disjU cap i (mem_inter.mp ha).1 hb hne
  have hc := (card_le_card sub).trans (card_biUnion_le_card_mul pairs points 2 hpair)
  have hp : pairs.card ≤ ((P i) ∩ D).card * (P i).card := by
    simpa only [card_product] using (card_le_card (filter_subset _ (((P i) ∩ D) ×ˢ P i)))
  exact hc.trans ((Nat.mul_le_mul_right 2 hp).trans_eq (by ac_rfl))

theorem extracted_exceptional_bound :
    OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H1_R1.H2 := by
  classical
  intro U P D disjU cap
  let B := univ.biUnion fun i => exceptionalPoints U (P i) D
  have hEB : {q ∈ U | ∃ i, ∃ a ∈ (P i ∩ D), ∃ b ∈ P i,
      a ≠ b ∧ q ∈ line[ℝ, a, b]} = B := by
    ext q
    constructor
    · intro hq
      obtain ⟨hqU, hex⟩ := mem_filter.mp hq
      obtain ⟨i, a, ha, b, hb, hne, hl⟩ := hex
      exact mem_biUnion.mpr ⟨i, mem_univ i,
        mem_filter.mpr ⟨hqU, a, ha, b, hb, hne, hl⟩⟩
    · intro hq
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hq
      obtain ⟨hqU, a, ha, b, hb, hne, hl⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hqU, i, a, ha, b, hb, hne, hl⟩
  rw [hEB]
  calc
    B.card ≤ ∑ i, (exceptionalPoints U (P i) D).card := card_biUnion_le
    _ ≤ ∑ i, 2 * ((P i).card * ((P i) ∩ D).card) :=
      sum_le_sum fun i _ => exceptional_card disjU cap D i
    _ = 2 * ∑ i, (P i).card * ((P i) ∩ D).card := (mul_sum ..).symm

end OMA.P_Erdos101_R3_H2_R5_H2_R1_H2_R3_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H1_R1.H2 :=
  OMA.P_Erdos101_R3_H2_R5_H2_R1_H2_R3_H1_R1_H2.extracted_exceptional_bound
