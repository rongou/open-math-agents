import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R2.H2

Cover `U = T \ B` by the anchor joins `line[ℝ, a, b]` (`a ≠ b ∈ B`), each carrying at most `2`
points of `U`, and restrict `NonCollinearFor 5` from `T` to `U ⊆ T`.

Credit: @DPS0340
-/


open EuclideanGeometry
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2.H2 := by
  intro T B hcap
  dsimp only
  intro hcap2 h4dist
  set U := T \ B
  let pairs := (B ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)
  have hcov : U ⊆ pairs.biUnion (fun ab => U.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])) := by
    intro p hp
    obtain ⟨a, ha, b, hb, _, _, _, _, hab, _, _, _, _, _, _, hpa, _⟩ := h4dist p hp
    exact Finset.mem_biUnion.mpr ⟨(a, b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩,
      Finset.mem_filter.mpr ⟨hp, hpa⟩⟩
  have hUcov : U.card ≤ 2 * B.card ^ 2 := by
    calc U.card
        ≤ (pairs.biUnion (fun ab => U.filter (fun p => p ∈ line[ℝ, ab.1, ab.2]))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ ab ∈ pairs, (U.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ pairs, 2 := Finset.sum_le_sum fun ab hab => by
          obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hab
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
          exact hcap2 ab.1 ha ab.2 hb hne
      _ = 2 * pairs.card := by simp [mul_comm]
      _ ≤ 2 * (B ×ˢ B).card := Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)
      _ = 2 * B.card ^ 2 := by rw [Finset.card_product, sq]
  have hUnc : NonCollinearFor 5 (U : Set ℝ²) := by
    intro S hSU hcard
    exact hcap S (hSU.trans (Finset.coe_subset.mpr Finset.sdiff_subset)) hcard
  exact ⟨hUcov, hUnc⟩
