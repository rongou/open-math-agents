import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1
open Finset

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R1.H1 (shorter proof of the merged step)

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro S A hA V
  let pts (L : AffineSubspace ℝ ℝ²) := S.filter (· ∈ L)
  have dir : ∀ L ∈ V, L.direction = ℝ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    intro L hL
    obtain ⟨ha, p, -, q, -, hp, hq, hne, h0⟩ := mem_filter.1 hL
    obtain ⟨a, -, b, -, z, -, -, -, -, rfl, -⟩ := hA L ha
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne, direction_affineSpan, vectorSpan_pair,
      show p -ᵥ q = (p 1 - q 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by
        ext i; fin_cases i <;> simp [h0]]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ fun h => hne (by
      ext i; fin_cases i; exacts [h0, sub_eq_zero.1 h])) _
  have disj : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := fun L hL M hM hne =>
    disjoint_left.2 fun z hzL hzM => hne (AffineSubspace.ext_of_direction_eq
      ((dir L hL).trans (dir M hM).symm) ⟨z, (mem_filter.1 hzL).2, (mem_filter.1 hzM).2⟩)
  refine ⟨?_, fun p hp => card_le_one_iff.2 fun hL hM => Classical.byContradiction fun hne =>
    disjoint_left.1 (disj (mem_filter.1 hL).1 (mem_filter.1 hM).1 hne)
      (mem_filter.2 ⟨hp, (mem_filter.1 hL).2⟩)
      (mem_filter.2 ⟨hp, (mem_filter.1 hM).2⟩)⟩
  calc 3 * V.card = ∑ _ ∈ V, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ L ∈ V, (pts L).card := sum_le_sum fun L hL => by
      obtain ⟨a, ha, b, hb, z, hz, hab, hza, hzb, rfl, hzL⟩ := hA L (mem_filter.1 hL).1
      have : ({a, b, z} : Finset ℝ²) ⊆ pts line[ℝ, a, b] := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [mem_filter.2 ⟨ha, left_mem_affineSpan_pair ..⟩,
          mem_filter.2 ⟨hb, right_mem_affineSpan_pair ..⟩, mem_filter.2 ⟨hz, hzL⟩]
      simpa [hab, hza.symm, hzb.symm] using card_le_card this
    _ = (V.biUnion pts).card := (card_biUnion disj).symm
    _ ≤ S.card := card_le_card fun z hz => by
      obtain ⟨L, -, h⟩ := mem_biUnion.1 hz
      exact (mem_filter.1 h).1
