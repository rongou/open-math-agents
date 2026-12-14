import OMAStatements.S_mo_67334

-- The finite facts are checked by `decide`. Lower bound: a point lies in at least two blocks
-- (one 5-point block meets only 4 of its 7 partners), so 5 |F| = ∑_p #(blocks through p) ≥ 16.

namespace OMA.P_mo_67334

open Finset

theorem two_blocks (F : Finset (Finset ℕ)) (hF : ∀ b ∈ F, b.card = 5 ∧ b ⊆ Icc 1 8)
    (hc : ∀ x ∈ Icc 1 8, ∀ y ∈ Icc 1 8, x ≠ y → ∃ b ∈ F, x ∈ b ∧ y ∈ b)
    (p : ℕ) (hp : p ∈ Icc 1 8) : 2 ≤ (F.filter fun b => p ∈ b).card := by
  by_contra h
  push Not at h
  have h1 : (F.filter fun b => p ∈ b).card ≤ 1 := by omega
  rw [card_le_one] at h1
  obtain ⟨y, hy, hyp⟩ : ∃ y ∈ Icc 1 8, y ≠ p := by
    rw [mem_Icc] at hp
    by_cases h8 : p = 8
    · exact ⟨1, by simp, by omega⟩
    · exact ⟨8, by simp, by omega⟩
  obtain ⟨b0, hb0, hpb0, -⟩ := hc p hp y hy hyp.symm
  have hsub : Icc 1 8 ⊆ b0 := by
    intro z hz
    by_cases hzp : z = p
    · rw [hzp]; exact hpb0
    · obtain ⟨b, hb, hpb, hzb⟩ := hc p hp z hz (Ne.symm hzp)
      have := h1 b (mem_filter.2 ⟨hb, hpb⟩) b0 (mem_filter.2 ⟨hb0, hpb0⟩)
      rw [← this]; exact hzb
  have := card_le_card hsub
  rw [(hF b0 hb0).1] at this
  simp at this

theorem lower (F : Finset (Finset ℕ)) (hF : ∀ b ∈ F, b.card = 5 ∧ b ⊆ Icc 1 8)
    (hc : ∀ x ∈ Icc 1 8, ∀ y ∈ Icc 1 8, x ≠ y → ∃ b ∈ F, x ∈ b ∧ y ∈ b) : 4 ≤ F.card := by
  have := le_sum_card_inter fun p hp => two_blocks F hF hc p hp
  rw [sum_congr rfl fun b hb => by rw [inter_eq_right.2 (hF b hb).2, (hF b hb).1], sum_const] at this
  simp at this
  omega

end OMA.P_mo_67334

open OMA.S_mo_67334 OMA.P_mo_67334 in
theorem OMA.solution : type_of% @OMA.S_mo_67334.main := by
  unfold CoversPairs V
  exact ⟨by decide, by decide, lower, by decide⟩
