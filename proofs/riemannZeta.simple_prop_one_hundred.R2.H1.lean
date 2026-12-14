import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R2
import Mathlib

open ZetaZeros Filter Asymptotics Topology

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R2.H1 := by
  intro hcore
  refine ⟨fun T => if 0 < N riemannZeta T (2 * T) then
      max (1 - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0 else 0, ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
    have hj0 : (0:ℝ) < j := lt_trans (by positivity) hj
    have hj1 : 1 ≤ j := by
      have : 0 < j := by exact_mod_cast hj0
      omega
    have hjε : 1 / (j:ℝ) < ε := by
      rw [div_lt_iff₀ hj0]
      rw [div_lt_iff₀ hε] at hj
      linarith
    obtain ⟨T₀, hT₀⟩ := hcore j hj1
    refine ⟨T₀, fun T hT => ?_⟩
    have hb := hT₀ T hT
    rw [Real.dist_eq, sub_zero]
    try dsimp only
    split_ifs with hN
    · have hNR : (0:ℝ) < (N riemannZeta T (2 * T) : ℝ) := by exact_mod_cast hN
      have hbR : ((j:ℝ) - 1) * (N riemannZeta T (2 * T) : ℝ) ≤
          (j:ℝ) * (Ns riemannZeta T (2 * T) : ℝ) := by
        have h' : (((j - 1 : ℕ)) : ℝ) * (N riemannZeta T (2 * T) : ℝ) ≤
            (j:ℝ) * (Ns riemannZeta T (2 * T) : ℝ) := by exact_mod_cast hb
        rwa [Nat.cast_sub hj1, Nat.cast_one] at h'
      have hr : 1 - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) ≤ 1 / j := by
        have : 1 - 1 / (j:ℝ) ≤ (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) := by
          rw [le_div_iff₀ hNR]
          have e : (1 - 1 / (j:ℝ)) * (N riemannZeta T (2 * T) : ℝ) =
              (((j:ℝ) - 1) * (N riemannZeta T (2 * T) : ℝ)) / j := by
            field_simp
          rw [e, div_le_iff₀ hj0]
          linarith
        linarith
      rw [abs_of_nonneg (le_max_right _ _)]
      exact lt_of_le_of_lt (max_le hr (by positivity)) hjε
    · simpa using hε
  · intro T _
    try dsimp only
    split_ifs with hN
    · have hNR : (0:ℝ) < (N riemannZeta T (2 * T) : ℝ) := by exact_mod_cast hN
      have h1 : 1 - max (1 - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0 ≤
          (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) := by
        have := le_max_left (1 - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) 0
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hNR.le
      rwa [div_mul_cancel₀ _ hNR.ne'] at h2
    · push_neg at hN
      have : N riemannZeta T (2 * T) = 0 := by omega
      rw [this]
      simp
