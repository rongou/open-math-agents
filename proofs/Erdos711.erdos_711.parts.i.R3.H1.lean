import OMAReductions.R_Erdos711_erdos_711_parts_i_R3
import Mathlib

open Filter Asymptotics in
-- Diagonal bridge: let j(n) be the largest j <= n whose threshold N_j is at most n; error n = 1 / j(n).
theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3.H1 := by
  intro h
  classical
  have h' : ∀ j : ℕ, ∃ thr : ℕ, ¬ (1 ≤ j) ∨ ∀ n ≥ thr, ∀ m, ∃ L,
      Erdos711.HasDivisibleDistinctTuple n m L ∧ L ^ j ≤ n ^ (j + 1) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨thr, hN⟩ := h j hj
      exact ⟨thr, Or.inr hN⟩
    · exact ⟨0, Or.inl hj⟩
  choose thr hN using h'
  let g : ℕ → ℕ := fun n => Nat.findGreatest (fun j => 1 ≤ j ∧ thr j ≤ n) n
  refine ⟨fun n => 1 / (g n : ℝ), ?_, ?_⟩
  · rw [isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
    have hJR : (0 : ℝ) < J := lt_trans (by positivity) hJ
    have hJ0 : 0 < J := by exact_mod_cast hJR
    refine ⟨max (thr J) J, fun n hn => ?_⟩
    have hg : J ≤ g n := Nat.le_findGreatest (le_trans (le_max_right _ _) hn)
      ⟨hJ0, le_trans (le_max_left _ _) hn⟩
    have hgR : (J : ℝ) ≤ g n := by exact_mod_cast hg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc 1 / (g n : ℝ) ≤ 1 / J := one_div_le_one_div_of_le hJR hgR
      _ < ε := by
        rw [div_lt_iff₀ hJR]
        rw [div_lt_iff₀ hε] at hJ
        linarith [mul_comm ε (J : ℝ)]
  · filter_upwards [eventually_ge_atTop (max (thr 1) 1)] with n hn m
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hspec : 1 ≤ g n ∧ thr (g n) ≤ n :=
      Nat.findGreatest_spec (P := fun j => 1 ≤ j ∧ thr j ≤ n) (m := 1) hn1
        ⟨le_rfl, le_trans (le_max_left _ _) hn⟩
    obtain ⟨L, hP, hL⟩ := ((hN (g n)).resolve_left (not_not.mpr hspec.1)) n hspec.2 m
    refine ⟨L, hP, ?_⟩
    have hjR : (0 : ℝ) < (g n : ℝ) := by exact_mod_cast hspec.1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hLR : ((L : ℝ)) ^ (g n) ≤ (n : ℝ) ^ (g n + 1) := by exact_mod_cast hL
    show (L : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (g n : ℝ))
    have h1 : (L : ℝ) = ((L : ℝ) ^ (g n)) ^ (1 / (g n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hjR.ne',
        Real.rpow_one]
    have h2 : ((n : ℝ) ^ (g n + 1)) ^ (1 / (g n : ℝ)) = (n : ℝ) ^ (1 + 1 / (g n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      congr 1
      push_cast
      field_simp
    rw [h1, ← h2]
    exact Real.rpow_le_rpow (by positivity) hLR (by positivity)
