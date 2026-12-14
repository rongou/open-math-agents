import OMAReductions.R_mo_267347_R1

-- Step mo-267347.R1.H3: hypothesis H3 of reduction mo-267347.R1
-- Credit: @MatEE404
-- H3 := small closed spherical caps about a point lie inside any open neighbourhood of it.
-- Proof: U contains a ball of radius e about y. Take b = min (pi/8) (e/2). For z in the cap,
-- |z - y|^2 = 2 - 2 <z, y> <= 2 - 2 cos b <= b^2 <= e^2/4 < e^2.

open OMA.S_mo_267347 (Space Sphere cap)
open Set Metric
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_mo_267347_R1.H3 := by
  intro n y U hU hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  have hpi := Real.pi_pos
  refine ⟨min (Real.pi / 8) (ε / 2), ⟨lt_min (by positivity) (by positivity), ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · intro z hz
    apply hball
    have hz' : Real.cos (min (Real.pi / 8) (ε / 2)) ≤ inner ℝ (z : Space n) (y : Space n) := hz
    have hzn : ‖(z : Space n)‖ = 1 := by simpa [mem_sphere, dist_zero_right] using z.property
    have hyn : ‖(y : Space n)‖ = 1 := by simpa [mem_sphere, dist_zero_right] using y.property
    have hcos := Real.one_sub_sq_div_two_le_cos (x := min (Real.pi / 8) (ε / 2))
    have hb0 : 0 ≤ min (Real.pi / 8) (ε / 2) := le_min (by positivity) (by positivity)
    have hb1 : min (Real.pi / 8) (ε / 2) ≤ ε / 2 := min_le_right _ _
    have hbsq : (min (Real.pi / 8) (ε / 2)) ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ hb0 hb1 2
    have hsq : ‖(z : Space n) - (y : Space n)‖ ^ 2 < ε ^ 2 := by
      rw [norm_sub_sq_real, hzn, hyn]
      nlinarith
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
