import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R2
import Mathlib.Data.Finset.Interval

/-! Double-count the pairs of an index and a subset satisfying its membership constraints. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2.H1 := by
  classical
  intro α β U E x s h
  let good (e : β) (B : Finset α) := x e ∉ B ∧ s e ⊆ B
  let G (B : Finset α) := E.filter (fun e => good e B)
  obtain ⟨B, hB, hmax⟩ := U.powerset.exists_max_image (fun T => (G T).card)
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  refine ⟨B, Finset.mem_powerset.mp hB, G B, Finset.filter_subset _ _, ?_,
    fun e he => (Finset.mem_filter.mp he).2⟩
  have lower (e) (he : e ∈ E) :
      U.powerset.card ≤ 4096 * (U.powerset.filter (good e)).card := by
    obtain ⟨hx, hxs, hs, hn⟩ := h e he
    have hsub : s e ⊆ U.erase (x e) := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun eq => hxs (eq ▸ ha), hs ha⟩
    have hi : Finset.Icc (s e) (U.erase (x e)) ⊆ U.powerset.filter (good e) := by
      intro T hT
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hu.trans (Finset.erase_subset ..)),
        fun hxT => Finset.notMem_erase _ _ (hu hxT), hl⟩
    apply le_trans _ (Nat.mul_le_mul_left 4096 (Finset.card_le_card hi))
    rw [Finset.card_Icc_finset hsub, Finset.card_powerset]
    change 2 ^ U.card ≤ 2 ^ 12 * 2 ^ ((U.erase (x e)).card - (s e).card)
    rw [← pow_add, Finset.card_erase_of_mem hx]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have count : (∑ e ∈ E, (U.powerset.filter (good e)).card) =
      ∑ T ∈ U.powerset, (G T).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  have bound : U.powerset.card * E.card ≤ U.powerset.card * (4096 * (G B).card) := calc
    _ = ∑ _e ∈ E, U.powerset.card := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ E, 4096 * (U.powerset.filter (good e)).card := Finset.sum_le_sum lower
    _ = 4096 * ∑ T ∈ U.powerset, (G T).card := by rw [← Finset.mul_sum, count]
    _ ≤ 4096 * ∑ _T ∈ U.powerset, (G B).card :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum hmax)
    _ = _ := by simp [Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left bound (Finset.card_pos.mpr ⟨B, hB⟩)
