import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1

-- Step Equidistribution.isEquidistributedModuloOne_three_halves_pow.R1.H1.R1.H1: hypothesis H1 of reduction Equidistribution.isEquidistributedModuloOne_three_halves_pow.R1.H1.R1
-- Credit: @ryanchard

open Filter
open scoped Topology

theorem OMA.solution :
    OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1.H1 := by
  intro H h hh h2 h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hkpos
  obtain ⟨N₀, hN₀⟩ := H h k hh h2 h3 hk1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  obtain ⟨hC, hS⟩ := hN₀ N (le_of_max_le_left hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  set C := ∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)
  set S := ∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)
  have hsum : (∑ m ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)))
      = (C : ℂ) + (S : ℂ) * Complex.I := by
    simp only [C, S, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))
        = ((2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [dist_zero_right, hsum, norm_div, Complex.norm_natCast,
    div_lt_iff₀ (by linarith)]
  calc ‖(C : ℂ) + (S : ℂ) * Complex.I‖ ≤ |C| + |S| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * N / k := by
        rw [le_div_iff₀ hkpos]; linarith
    _ < ε * N := by
        rw [div_lt_iff₀ hkpos]
        have : 2 < ε * k := by rwa [div_lt_iff₀ hε, mul_comm] at hk
        nlinarith
