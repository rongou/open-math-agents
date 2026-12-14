import OMAStatements.S_mo_36437

theorem OMA.solution : type_of% @OMA.S_mo_36437.main := by
  intro N hN
  have hN_pos : 0 < N := by linarith
  have hpoly_pos : ∀ x : ℝ, 0 < x → 0 < x ^ 3 - 3 * N ^ 2 * x ^ 2 + 3 * N ^ 4 * x := by
    intro x hx
    have hfact : x ^ 3 - 3 * N ^ 2 * x ^ 2 + 3 * N ^ 4 * x =
        x / 4 * ((2 * x - 3 * N ^ 2) ^ 2 + 3 * N ^ 4) := by ring
    rw [hfact]
    have h1 : 0 < x / 4 := by linarith
    have h2 : 0 < (2 * x - 3 * N ^ 2) ^ 2 + 3 * N ^ 4 := by positivity
    exact mul_pos h1 h2
  have hprof_N2 : OMA.S_mo_36437.profile N (N ^ 2) = N ^ 3 := by
    unfold OMA.S_mo_36437.profile
    have hval : (N ^ 2) ^ 3 - 3 * N ^ 2 * (N ^ 2) ^ 2 + 3 * N ^ 4 * N ^ 2 = (N ^ 3) ^ 2 := by ring
    rw [hval, Real.sqrt_sq (by positivity)]
  have hderiv : ∀ x : ℝ, 0 < x → x ≤ N ^ 2 →
      HasDerivAt (OMA.S_mo_36437.profile N) (OMA.S_mo_36437.profileDeriv N x) x := by
    intro x hx _
    have hp_ne : x ^ 3 - 3 * N ^ 2 * x ^ 2 + 3 * N ^ 4 * x ≠ 0 := ne_of_gt (hpoly_pos x hx)
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun t : ℝ => 3 * N ^ 2 * t ^ 2) (6 * N ^ 2 * x) x := by
      exact ((hasDerivAt_pow 2 x).const_mul (3 * N ^ 2)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => 3 * N ^ 4 * t) (3 * N ^ 4) x := by
      exact ((hasDerivAt_id x).const_mul (3 * N ^ 4)).congr_deriv (by ring)
    have hp : HasDerivAt (fun t : ℝ => t ^ 3 - 3 * N ^ 2 * t ^ 2 + 3 * N ^ 4 * t)
        (3 * (x - N ^ 2) ^ 2) x := by
      exact ((h1.sub h2).add h3).congr_deriv (by ring)
    have hsq := hp.sqrt hp_ne
    exact hsq.congr_deriv (by unfold OMA.S_mo_36437.profileDeriv OMA.S_mo_36437.profile; ring)
  have hderiv_N2 : OMA.S_mo_36437.profileDeriv N (N ^ 2) = 0 := by
    unfold OMA.S_mo_36437.profileDeriv
    simp
  refine ⟨hprof_N2, hderiv, hderiv_N2, ?_⟩
  intro ε hε hε_lt
  have hcont_prof : ContinuousOn (OMA.S_mo_36437.profile N) (Set.Icc ε (N ^ 2)) := by
    unfold OMA.S_mo_36437.profile
    fun_prop
  have hcont_deriv : ContinuousOn (OMA.S_mo_36437.profileDeriv N) (Set.Icc ε (N ^ 2)) := by
    unfold OMA.S_mo_36437.profileDeriv
    refine ContinuousOn.div ?_ ?_ ?_
    · fun_prop
    · exact continuousOn_const.mul hcont_prof
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hε hx.1
      have hprof_pos : 0 < OMA.S_mo_36437.profile N x :=
        Real.sqrt_pos.mpr (hpoly_pos x hx_pos)
      exact mul_ne_zero two_ne_zero (ne_of_gt hprof_pos)
  have hcont_lhs : ContinuousOn (fun x => Real.sqrt (1 + OMA.S_mo_36437.profileDeriv N x ^ 2))
      (Set.Icc ε (N ^ 2)) :=
    (continuousOn_const.add (hcont_deriv.pow 2)).sqrt
  have hcont_rhs : ContinuousOn (fun x => 1 + OMA.S_mo_36437.profileDeriv N x)
      (Set.Icc ε (N ^ 2)) :=
    continuousOn_const.add hcont_deriv
  have hint_lhs : IntervalIntegrable (fun x => Real.sqrt (1 + OMA.S_mo_36437.profileDeriv N x ^ 2))
      MeasureTheory.volume ε (N ^ 2) :=
    hcont_lhs.intervalIntegrable_of_Icc (le_of_lt hε_lt)
  have hint_rhs : IntervalIntegrable (fun x => 1 + OMA.S_mo_36437.profileDeriv N x)
      MeasureTheory.volume ε (N ^ 2) :=
    hcont_rhs.intervalIntegrable_of_Icc (le_of_lt hε_lt)
  have hmono : ∫ x in ε..(N ^ 2), Real.sqrt (1 + OMA.S_mo_36437.profileDeriv N x ^ 2) ≤
      ∫ x in ε..(N ^ 2), (1 + OMA.S_mo_36437.profileDeriv N x) := by
    refine intervalIntegral.integral_mono_on (le_of_lt hε_lt) hint_lhs hint_rhs ?_
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hε hx.1
    have hprof_pos : 0 < OMA.S_mo_36437.profile N x :=
      Real.sqrt_pos.mpr (hpoly_pos x hx_pos)
    have hd_nonneg : 0 ≤ OMA.S_mo_36437.profileDeriv N x := by
      unfold OMA.S_mo_36437.profileDeriv
      positivity
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  have hftc : ∫ x in ε..(N ^ 2), (1 + OMA.S_mo_36437.profileDeriv N x) =
      (N ^ 2 + OMA.S_mo_36437.profile N (N ^ 2)) - (ε + OMA.S_mo_36437.profile N ε) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => x + OMA.S_mo_36437.profile N x) ?_ hint_rhs
    intro x hx
    rw [Set.uIcc_of_le (le_of_lt hε_lt)] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hε hx.1
    exact (hasDerivAt_id x).add (hderiv x hx_pos hx.2)
  have hprof_ε_nonneg : 0 ≤ OMA.S_mo_36437.profile N ε := Real.sqrt_nonneg _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbound : 2 * ((N ^ 2 + N ^ 3) - (ε + OMA.S_mo_36437.profile N ε)) < Real.pi * N ^ 3 := by
    have hN3_gt : 2 * N ^ 2 < N ^ 3 := by nlinarith
    have hpiN3 : 3 * N ^ 3 < Real.pi * N ^ 3 := by
      exact mul_lt_mul_of_pos_right hpi (by positivity)
    linarith
  rw [hftc, hprof_N2] at hmono
  linarith
