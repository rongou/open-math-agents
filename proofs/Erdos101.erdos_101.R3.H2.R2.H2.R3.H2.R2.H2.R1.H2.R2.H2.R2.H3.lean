import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2

/-! Count low-degree incidences to bound the mass and size of the high-degree set. -/

-- Credit: @sashaMSU
-- The incidence decomposition is from @parker-spec's reduction.

open Finset EuclideanGeometry
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2.H3 := by
  classical
  intro δ hδ n S A hs htotal hcap hrich
  let deg (p : ℝ²) : ℝ := (A.filter fun L => p ∈ L).card
  let high := S.filter (fun p => 2 * δ * (n : ℝ) ≤ deg p)
  let low := S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ deg p)
  change 2 * δ * (n : ℝ) ≤ (high.card : ℝ) ∧
    2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ high, deg p
  have total : ∑ p ∈ S, deg p = 4 * (A.card : ℝ) := by
    dsimp only [deg]
    exact_mod_cast htotal
  have partition : (∑ p ∈ high, deg p) + (∑ p ∈ low, deg p) = ∑ p ∈ S, deg p :=
    sum_filter_add_sum_filter_not S (fun p => 2 * δ * (n : ℝ) ≤ deg p) deg
  have low_count : (low.card : ℝ) ≤ n := by
    exact_mod_cast (card_le_card (filter_subset _ S)).trans hs
  have low_sum : ∑ p ∈ low, deg p ≤ 2 * δ * (n : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _p ∈ low, 2 * δ * (n : ℝ) := sum_le_sum fun p hp =>
        le_of_lt (lt_of_not_ge (mem_filter.mp hp).2)
      _ = (low.card : ℝ) * (2 * δ * (n : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * δ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right low_count (by positivity)
      _ = _ := by ring
  have high_sum : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ high, deg p := by
    linarith only [partition, total, low_sum, hrich]
  refine ⟨?_, high_sum⟩
  by_cases hn : n = 0
  · simp [hn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (mul_le_mul_iff_right₀ hn_pos).mp
  calc
    (n : ℝ) * (2 * δ * n) = 2 * δ * (n : ℝ) ^ 2 := by ring
    _ ≤ ∑ p ∈ high, deg p := high_sum
    _ ≤ ∑ _p ∈ high, (n : ℝ) := by
      apply sum_le_sum
      intro p hp
      have h := (hcap p (mem_filter.mp hp).1).trans hs
      dsimp only [deg]
      exact_mod_cast h
    _ = (n : ℝ) * high.card := by simp [nsmul_eq_mul, mul_comm]
