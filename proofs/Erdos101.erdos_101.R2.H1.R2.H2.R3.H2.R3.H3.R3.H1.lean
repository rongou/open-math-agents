import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R2.H3.R3.H1
-- Credit: @dogaozden

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R3.H1 := by
  intro S _ A hA p hp
  have key : ∀ (p q : EuclideanSpace ℝ (Fin 2)), p ≠ q → ∀ (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      p ∈ L → q ∈ L → line[ℝ, p, q] = L := by
    intro p q hpq L hL hpL hqL
    simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_setOf_eq] at hL
    obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := hL
    have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_pair_le_of_mem_of_mem hpL hqL
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]
  have c4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have h := hA L hL
    simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_setOf_eq] at h
    rw [← h.2, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [and_comm]
  have hsub : (A.filter (fun L => p ∈ L)).biUnion (fun L => (S.filter (fun q => q ∈ L)).erase p) ⊆ S.erase p := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hx ⊢
    obtain ⟨L, -, h⟩ := hx
    exact ⟨h.1, h.2.1⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion (by
      intro L₁ h1 L₂ h2 hne
      show Disjoint ((S.filter (fun q => q ∈ L₁)).erase p) ((S.filter (fun q => q ∈ L₂)).erase p)
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_erase, Finset.mem_filter] at hx hy
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      exact hne ((key p x (Ne.symm hx.1) L₁ (hA L₁ h1.1) h1.2 hx.2.2).symm.trans
        (key p x (Ne.symm hx.1) L₂ (hA L₂ h2.1) h2.2 hy.2.2))),
    Finset.card_erase_of_mem hp] at hc
  have hs : ∑ L ∈ A.filter (fun L => p ∈ L), ((S.filter (fun q => q ∈ L)).erase p).card =
      ∑ _L ∈ A.filter (fun L => p ∈ L), 3 :=
    Finset.sum_congr rfl fun L hL => by
      rw [Finset.mem_filter] at hL
      rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hp, hL.2⟩), c4 L hL.1]
  rw [hs, Finset.sum_const, smul_eq_mul] at hc
  have := Finset.card_pos.mpr ⟨p, hp⟩
  omega
