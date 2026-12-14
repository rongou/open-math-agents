import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R3

/-! Count ordered pairs of distinct points by the line they determine.
Each four-point line has exactly twelve pairs in its fiber. -/

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R3.H3 := by
  classical
  intro S _ A rich
  let lineOf (pair : ℝ² × ℝ²) := line[ℝ, pair.1, pair.2]
  have twelve (L) (hL : L ∈ A) :
      (S.offDiag.filter (fun pair => lineOf pair = L)).card = 12 := by
    have four := (rich L hL).2
    have asSet : (↑(S.filter (fun p => p ∈ L)) : Set ℝ²) = (L : Set ℝ²) ∩ ↑S := by
      ext p
      simp [and_comm]
    rw [← asSet, Set.ncard_coe_finset] at four
    have fiber : S.offDiag.filter (fun pair => lineOf pair = L) =
        (S.filter (fun p => p ∈ L)).offDiag := by
      obtain ⟨x, _, y, _, _, rfl⟩ := (rich L hL).1
      ext ⟨p, q⟩
      simp only [mem_filter, mem_offDiag, lineOf]
      constructor
      · rintro ⟨⟨hp, hq, hne⟩, h⟩
        exact ⟨⟨hp, h ▸ left_mem_affineSpan_pair ℝ p q⟩,
          ⟨hq, h ▸ right_mem_affineSpan_pair ℝ p q⟩, hne⟩
      · rintro ⟨⟨hp, hpL⟩, ⟨hq, hqL⟩, hne⟩
        exact ⟨⟨hp, hq, hne⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hne⟩
    rw [fiber, offDiag_card, four]
  calc
    12 * A.card = ∑ L ∈ A, (S.offDiag.filter (fun pair => lineOf pair = L)).card := by
      rw [sum_congr rfl twelve]
      simp [Nat.mul_comm]
    _ = (S.offDiag.filter (fun pair => lineOf pair ∈ A)).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ S.offDiag.card := card_filter_le _ _
    _ = S.card * (S.card - 1) := by rw [offDiag_card, Nat.mul_sub, mul_one]
