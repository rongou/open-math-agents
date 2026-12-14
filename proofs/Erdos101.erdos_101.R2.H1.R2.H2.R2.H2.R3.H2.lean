import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R3.H2

Sum cardinalities of the pairwise disjoint subsets `W0, W1, W2, W3 ⊆ S` to obtain
`W0.card + W1.card + W2.card + W3.card ≤ S.card` and hence `4 * ρ ≤ 1`.

Credit: @DPS0340
-/


open EuclideanGeometry
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3.H2 := by
  intro ρ _ S W0 W1 W2 W3 hS1 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hW0c hW1c hW2c hW3c
  have h012 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨h02, h12⟩
  have h0123 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩
  have hunion_sub : W0 ∪ W1 ∪ W2 ∪ W3 ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hW0 hW1) hW2) hW3
  have hsum : W0.card + W1.card + W2.card + W3.card ≤ S.card := by
    calc W0.card + W1.card + W2.card + W3.card
        = (W0 ∪ W1).card + W2.card + W3.card := by rw [Finset.card_union_of_disjoint h01]
      _ = (W0 ∪ W1 ∪ W2).card + W3.card := by rw [Finset.card_union_of_disjoint h012]
      _ = (W0 ∪ W1 ∪ W2 ∪ W3).card := (Finset.card_union_of_disjoint h0123).symm
      _ ≤ S.card := Finset.card_le_card hunion_sub
  have hsumR : (W0.card : ℝ) + (W1.card : ℝ) + (W2.card : ℝ) + (W3.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hsum
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have h4ρ : 4 * ρ ≤ 1 := by nlinarith only [hW0c, hW1c, hW2c, hW3c, hsumR, hSpos]
  exact ⟨hsum, h4ρ⟩
