import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1: two distinct points lie on at most one line, so the ordered pairs of distinct points of V on different lines are disjoint subsets of V.offDiag, and each line contributes at least 6
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  show ∀ (T V : Finset (EuclideanSpace ℝ (Fin 2))) (G' : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))), (∀ L ∈ G', L ∈ EuclideanGeometry.linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2)))) → (∀ L ∈ G', 3 ≤ (@Finset.filter _ (fun p => p ∈ L) (fun _ => Classical.propDecidable _) V).card) → 6 * G'.card ≤ V.card * (V.card - 1)
  intro T V G' hG h3
  classical
  have huniq : ∀ L ∈ G', ∀ a b : EuclideanSpace ℝ (Fin 2), a ∈ L → b ∈ L → a ≠ b →
      affineSpan ℝ {a, b} = L := by
    intro L hL a b ha hb hab
    obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hG L hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab
  have hsub : (G'.biUnion (fun L => (V.filter (fun p => p ∈ L)).offDiag)) ⊆ V.offDiag := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hxL
    exact Finset.mem_offDiag.mpr
      ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, h12⟩
  have hdisj : Set.PairwiseDisjoint (G' : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
      (fun L => (V.filter (fun p => p ∈ L)).offDiag) := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨a1, b1, hab⟩ := Finset.mem_offDiag.mp hx1
    obtain ⟨a2, b2, _⟩ := Finset.mem_offDiag.mp hx2
    have e1 := huniq L1 (Finset.mem_coe.mp hL1) x.1 x.2
      (Finset.mem_filter.mp a1).2 (Finset.mem_filter.mp b1).2 hab
    have e2 := huniq L2 (Finset.mem_coe.mp hL2) x.1 x.2
      (Finset.mem_filter.mp a2).2 (Finset.mem_filter.mp b2).2 hab
    exact hne (e1.symm.trans e2)
  have hcard : ∀ L ∈ G', 6 ≤ ((V.filter (fun p => p ∈ L)).offDiag).card := by
    intro L hL
    have h : 3 ≤ (V.filter (fun p => p ∈ L)).card := h3 L hL
    have hmul : 3 * (V.filter (fun p => p ∈ L)).card
        ≤ (V.filter (fun p => p ∈ L)).card * (V.filter (fun p => p ∈ L)).card :=
      Nat.mul_le_mul_right _ h
    have hoffL : ((V.filter (fun p => p ∈ L)).offDiag).card
        = (V.filter (fun p => p ∈ L)).card * (V.filter (fun p => p ∈ L)).card
          - (V.filter (fun p => p ∈ L)).card := Finset.offDiag_card _
    omega
  have hsum : 6 * G'.card
      ≤ Finset.sum G' (fun L => ((V.filter (fun p => p ∈ L)).offDiag).card) := by
    have hns := Finset.card_nsmul_le_sum G'
      (fun L => ((V.filter (fun p => p ∈ L)).offDiag).card) 6 hcard
    rw [smul_eq_mul, Nat.mul_comm] at hns
    exact hns
  have hbi : Finset.sum G' (fun L => ((V.filter (fun p => p ∈ L)).offDiag).card)
      = (G'.biUnion (fun L => (V.filter (fun p => p ∈ L)).offDiag)).card :=
    (Finset.card_biUnion hdisj).symm
  have hle : (G'.biUnion (fun L => (V.filter (fun p => p ∈ L)).offDiag)).card
      ≤ V.offDiag.card := Finset.card_le_card hsub
  have hoff : V.offDiag.card = V.card * V.card - V.card := Finset.offDiag_card _
  have hV : V.card * (V.card - 1) = V.card * V.card - V.card := Nat.mul_sub_one _ _
  have hfin : 6 * G'.card ≤ V.card * V.card - V.card :=
    le_trans hsum (le_trans (le_of_eq hbi) (le_trans hle (le_of_eq hoff)))
  rw [hV]
  exact hfin
