import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1

open Finset

/- Bracket each M*t by its two neighbours in A. The half-open interval
of indices contributed by that gap contains t. Overlaps only increase
the sum of the interval sizes, so no disjointness proof is needed. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1.H1 := by
  intro A S M T w hM hzero htop hS
  simp_rw [← Nat.card_Ioc]
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro t ht
  obtain ⟨ht₀, htT, gap⟩ := hS t ht
  have lo : (A.filter fun x => x < M * t).Nonempty :=
    ⟨0, mem_filter.mpr ⟨hzero, Nat.mul_pos hM ht₀⟩⟩
  have hi : (A.filter fun x => M * t ≤ x).Nonempty :=
    ⟨M * T, mem_filter.mpr ⟨htop, Nat.mul_le_mul_left M htT⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image _ id lo
  obtain ⟨b, hb, hmin⟩ := exists_min_image _ id hi
  obtain ⟨ha, hat⟩ := mem_filter.mp ha
  obtain ⟨hb, htb⟩ := mem_filter.mp hb
  refine mem_biUnion.mpr ⟨(a, b), mem_filter.mpr
    ⟨mem_product.mpr ⟨ha, hb⟩, hat.trans_le htb, ?_⟩, mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · intro c hc hac
    exact hmin c (mem_filter.mpr ⟨hc, le_of_not_gt fun h =>
      hac.not_ge (hmax c (mem_filter.mpr ⟨hc, h⟩))⟩)
  · exact (Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm]; exact gap a ha hat)
  · exact (Nat.le_div_iff_mul_le hM).mpr (by rw [mul_comm]; exact htb)
