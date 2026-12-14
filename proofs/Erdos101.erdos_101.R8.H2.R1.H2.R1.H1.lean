import OMAReductions.R_Erdos101_erdos_101_R8_H2_R1_H2_R1

open Finset Fintype
-- Step Erdos101.erdos_101.R8.H2.R1.H2.R1.H1: pigeonhole on a four-point line. The traces of the
-- four pairwise disjoint parts P i on the line are disjoint, nonempty and contained in its four
-- points of Pstar, so their sizes sum to at most 4 with each at least 1. Hence each trace has
-- exactly one point, and the union of the traces, having four points, is the whole trace of Pstar.

namespace OMAStepE101Pigeon

theorem pigeon {α : Type*} [DecidableEq α] (Pstar : Finset α) (P : Fin 4 → Finset α)
    (q : α → Prop) [DecidablePred q] (hP : ∀ i, P i ⊆ Pstar)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (h4 : (Pstar.filter q).card = 4)
    (hne : ∀ i, ∃ p ∈ P i, q p) :
    (∀ i, ((P i).filter q).card = 1) ∧
      Pstar.filter q = univ.biUnion (fun i => (P i).filter q) := by
  have hdisj' : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      (fun i => (P i).filter q) := by
    intro i _ j _ hij
    exact disjoint_filter_filter (hdisj i j hij)
  have hsub : univ.biUnion (fun i => (P i).filter q) ⊆ Pstar.filter q := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨hxP, hxq⟩ := mem_filter.mp hxi
    exact mem_filter.mpr ⟨hP i hxP, hxq⟩
  have hcard := card_biUnion hdisj'
  have hpos : ∀ i, 1 ≤ ((P i).filter q).card := fun i => by
    obtain ⟨p, hp, hq⟩ := hne i
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hq⟩⟩
  have hle := card_le_card hsub
  rw [hcard, h4] at hle
  have heach : ∀ i, ((P i).filter q).card = 1 := by
    intro i
    have hsplit := add_sum_erase univ (fun j => ((P j).filter q).card)
      (mem_univ i)
    have hrest : (univ.erase i).card ≤
        ∑ j ∈ univ.erase i, ((P j).filter q).card := by
      calc (univ.erase i).card = ∑ j ∈ univ.erase i, 1 := by simp
        _ ≤ _ := sum_le_sum (fun j _ => hpos j)
    have hc3 : (univ.erase i).card = 3 := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    rw [hc3] at hrest
    have := hpos i
    omega
  refine ⟨heach, ?_⟩
  apply (eq_of_subset_of_card_le hsub _).symm
  rw [hcard, h4, sum_congr rfl (fun i _ => heach i)]
  simp

end OMAStepE101Pigeon

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R1_H2_R1.H1 := by
  intro Pstar P u hP hdisj h4 hne
  exact OMAStepE101Pigeon.pigeon Pstar P (fun p => u 0 * p 0 + u 1 * p 1 = 1) hP hdisj h4 hne
