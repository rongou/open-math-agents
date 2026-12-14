import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Small-coefficient second-moment bound (`c ≤ 6`)

Take `K = 0` and `N = 5`. Whenever `T \ B` is nonempty, the anchor hypothesis forces `B` to be
nonempty, hence `r = (T \ B).card < T.card`. For each `v ∈ T \ B`, erasing `v` injects the good
triangles containing `v` into the 2-subsets of `(T \ B).erase v`, giving
`2 * d(v) ≤ (r - 1) * (r - 2) ≤ T.card ^ 2`, hence `4 * d(v) ^ 2 ≤ T.card ^ 4`. Summing over
`v ∈ T \ B` yields `4 * ∑ d(v) ^ 2 ≤ r * T.card ^ 4 < T.card ^ 5`, and `c ^ 2 ≤ 36 = 9 * 4`
completes the strict bound.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  intro c _ _ hc6
  refine ⟨0, 5, ?_⟩
  intro T B hT _ _ hBT _ _ W hW _ Δ
  by_cases hemp : T \ B = ∅
  · rw [hemp, Finset.sum_empty, mul_zero]
    have hpos : 0 < T.card ^ 5 := pow_pos (by omega) 5
    omega
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨_, a₀, ha₀, _⟩ := hW p₀ hp₀
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
    have hr_lt : (T \ B).card < T.card := by
      rw [Finset.card_sdiff_of_subset hBT]
      omega
    have hdeg : ∀ v ∈ T \ B, 4 * (Δ.filter (fun s => v ∈ s)).card ^ 2 ≤ T.card ^ 4 := by
      intro v hv
      have hcard_le : (Δ.filter (fun s => v ∈ s)).card ≤ (((T \ B).erase v).powersetCard 2).card := by
        refine Finset.card_le_card_of_injOn (fun s => s.erase v) ?_ ?_
        · intro s hs
          rw [Finset.mem_coe, Finset.mem_filter] at hs
          have hs3 : s ∈ (T \ B).powersetCard 3 := (Finset.mem_filter.mp hs.1).1
          obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs3
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          exact ⟨Finset.erase_subset_erase v hs_sub,
            by rw [Finset.card_erase_of_mem hs.2, hs_card]⟩
        · intro s₁ hs₁ s₂ hs₂ heq
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
          rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, heq]
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hv, Nat.choose_two_right] at hcard_le
      have h2d : 2 * (Δ.filter (fun s => v ∈ s)).card ≤ T.card ^ 2 := by
        calc 2 * (Δ.filter (fun s => v ∈ s)).card
            ≤ 2 * (((T \ B).card - 1) * ((T \ B).card - 1 - 1) / 2) :=
              Nat.mul_le_mul_left 2 hcard_le
          _ ≤ ((T \ B).card - 1) * ((T \ B).card - 1 - 1) := Nat.mul_div_le _ 2
          _ ≤ T.card * T.card := Nat.mul_le_mul (by omega) (by omega)
          _ = T.card ^ 2 := (sq T.card).symm
      calc 4 * (Δ.filter (fun s => v ∈ s)).card ^ 2
          = (2 * (Δ.filter (fun s => v ∈ s)).card) ^ 2 := by ring
        _ ≤ (T.card ^ 2) ^ 2 := Nat.pow_le_pow_left h2d 2
        _ = T.card ^ 4 := by ring
    have hsum : 4 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2 < T.card ^ 5 := by
      calc 4 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2
          = ∑ v ∈ T \ B, 4 * (Δ.filter (fun s => v ∈ s)).card ^ 2 := Finset.mul_sum ..
        _ ≤ ∑ _v ∈ T \ B, T.card ^ 4 := Finset.sum_le_sum hdeg
        _ = (T \ B).card * T.card ^ 4 := by rw [Finset.sum_const, smul_eq_mul]
        _ < T.card * T.card ^ 4 := Nat.mul_lt_mul_of_pos_right hr_lt (pow_pos (by omega) 4)
        _ = T.card ^ 5 := by ring
    have hc36 : c ^ 2 ≤ 36 := by nlinarith
    calc c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2
        ≤ 36 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2 := Nat.mul_le_mul_right _ hc36
      _ = 9 * (4 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2) := by ring
      _ < 9 * T.card ^ 5 := Nat.mul_lt_mul_of_pos_left hsum (by decide)
