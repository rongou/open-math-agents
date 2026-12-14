import OMAStatements.S_mo_110446

/- References:
Joris Bierkens, answer to Approximation of stochastic differential equations, 2013, https://mathoverflow.net/a/141627
John H. Hubbard and Beverly H. West, Ordinary Differential Equations: A Dynamical Systems Approach, Section 4.5, 1991, https://doi.org/10.1007/978-1-4612-4192-8
-/

-- Problem: mo-110446 (statement written in this run, statements/mo-110446.lean)
-- Credit: @julianibarz

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_110446.main := by
  intro K M ε T x₀ f g x y w hM hε hLip hf hg hx hy hgy hx_eq hy_eq t ht
  let d : ℝ := ε * M
  let A : ℝ → ℝ := fun s => (K : ℝ) * ‖x s - y s‖
  have hd : 0 ≤ d := mul_nonneg hε hM
  have hA : Continuous A := continuous_const.mul ((hx.sub hy).norm)
  have hA_nonneg (s : ℝ) : 0 ≤ A s := by
    dsimp [A]
    positivity
  have h_int_bound (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖x s - y s‖ ≤ (∫ r in 0..s, A r) + s * d := by
    have hfx : IntervalIntegrable (fun r => f (x r)) volume 0 s :=
      (hLip.continuous.comp hx).intervalIntegrable 0 s
    have hfgy : IntervalIntegrable (fun r => f (y r) * g (y r)) volume 0 s :=
      hgy.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
        exact Icc_subset_Icc_right hs.2)
    have hdiff : x s - y s = ∫ r in 0..s, f (x r) - f (y r) * g (y r) := by
      rw [hx_eq s hs, hy_eq s hs, intervalIntegral.integral_sub hfx hfgy]
      ring
    rw [hdiff]
    calc
      ‖∫ r in 0..s, f (x r) - f (y r) * g (y r)‖ ≤
          ∫ r in 0..s, ‖f (x r) - f (y r) * g (y r)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ r in 0..s, A r + d := by
        refine intervalIntegral.integral_mono_on hs.1 (hfx.sub hfgy).norm
          ((hA.add continuous_const).intervalIntegrable 0 s) ?_
        intro r _
        have hsplit : f (x r) - f (y r) * g (y r) =
            (f (x r) - f (y r)) + f (y r) * (1 - g (y r)) := by ring
        rw [hsplit]
        calc
          _ ≤ ‖f (x r) - f (y r)‖ + ‖f (y r) * (1 - g (y r))‖ := norm_add_le _ _
          _ ≤ A r + d := by
            rw [norm_mul]
            exact add_le_add (hLip.norm_sub_le _ _)
              (by simpa [d, mul_comm] using
                mul_le_mul (hf (y r)) (hg (y r)) (norm_nonneg _) hM)
      _ = (∫ r in 0..s, A r) + s * d := by
        rw [intervalIntegral.integral_add (hA.intervalIntegrable 0 s) intervalIntegrable_const]
        simp [intervalIntegral.integral_const, smul_eq_mul]
  -- On the interval ending at t, the accumulated perturbation is bounded by t * d.
  let F : ℝ → ℝ := fun s => (∫ r in 0..s, A r) + t * d
  have hF_deriv (s : ℝ) : HasDerivAt F (A s) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 s)
      hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
    simpa [F] using hi.add_const (t * d)
  have hF_major (s : ℝ) (hs : s ∈ Icc 0 t) : ‖x s - y s‖ ≤ F s := by
    simpa [F] using (h_int_bound s ⟨hs.1, hs.2.trans ht.2⟩).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hs.2 hd) _)
  have hF_nonneg (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ F s :=
    (norm_nonneg _).trans (hF_major s hs)
  have hF_le : ‖F t‖ ≤ gronwallBound (t * d) (K : ℝ) 0 (t - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le
      (fun s _ => (hF_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hF_deriv s).hasDerivWithinAt)
      ?_ ?_ t ⟨ht.1, le_rfl⟩
    · simp [F, Real.norm_of_nonneg (mul_nonneg ht.1 hd)]
    · intro s hs
      have hs' : s ∈ Icc 0 t := ⟨hs.1, hs.2.le⟩
      rw [Real.norm_of_nonneg (hA_nonneg s), Real.norm_of_nonneg (hF_nonneg s hs'), add_zero]
      exact mul_le_mul_of_nonneg_left (hF_major s hs') K.coe_nonneg
  calc
    ‖x t - y t‖ ≤ F t := hF_major t ⟨ht.1, le_rfl⟩
    _ = ‖F t‖ := (Real.norm_of_nonneg (hF_nonneg t ⟨ht.1, le_rfl⟩)).symm
    _ ≤ _ := hF_le
    _ = ε * t * M * Real.exp ((K : ℝ) * t) := by
      rw [gronwallBound_ε0, sub_zero]
      dsimp [d]
      ring
