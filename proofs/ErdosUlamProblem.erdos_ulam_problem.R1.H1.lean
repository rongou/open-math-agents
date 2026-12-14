import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_R1

-- Credit: @longvvy

theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1.H1 := by
  intro k T hk hbox
  rw [Metric.dense_iff]
  intro x ε hε
  let s := Real.sqrt (k : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hδ : 0 < ε / 2 := by linarith
  have hη : 0 < ε / 2 / s := div_pos hδ hs
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (show x 0 - ε / 2 < x 0 by linarith)
  obtain ⟨b, hxb, hb⟩ := exists_rat_btwn (show x 0 < x 0 + ε / 2 by linarith)
  obtain ⟨c, hc, hcx⟩ := exists_rat_btwn
    (show x 1 / s - ε / 2 / s < x 1 / s by linarith)
  obtain ⟨d, hxd, hd⟩ := exists_rat_btwn
    (show x 1 / s < x 1 / s + ε / 2 / s by linarith)
  obtain ⟨p, hp, hap, hpb, hcp, hpd⟩ :=
    hbox a b c d (by exact_mod_cast hax.trans hxb) (by exact_mod_cast hcx.trans hxd)
  have hpa' : (a : ℝ) < p.1 := by exact_mod_cast hap
  have hpb' : (p.1 : ℝ) < b := by exact_mod_cast hpb
  have hpc' : (c : ℝ) < p.2 := by exact_mod_cast hcp
  have hpd' : (p.2 : ℝ) < d := by exact_mod_cast hpd
  have hyl : x 1 - ε / 2 < (p.2 : ℝ) * s := by
    have h := (lt_div_iff₀ hs).mp (show x 1 / s - (p.2 : ℝ) < ε / 2 / s by linarith)
    rwa [sub_mul, div_mul_cancel₀ _ hs.ne', sub_lt_comm] at h
  have hyu : (p.2 : ℝ) * s < x 1 + ε / 2 := by
    have h := (lt_div_iff₀ hs).mp (show (p.2 : ℝ) - x 1 / s < ε / 2 / s by linarith)
    rw [sub_mul, div_mul_cancel₀ _ hs.ne'] at h
    linarith
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ) * s]
  refine ⟨y, ?_, ⟨p, hp, rfl, rfl⟩⟩
  have hx0 : dist (y 0) (x 0) < ε / 2 := by
    change dist (p.1 : ℝ) (x 0) < ε / 2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hx1 : dist (y 1) (x 1) < ε / 2 := by
    change dist ((p.2 : ℝ) * s) (x 1) < ε / 2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  rw [Metric.mem_ball, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  apply (Real.sqrt_lt (by positivity) hε.le).2
  have h0 := mul_self_lt_mul_self dist_nonneg hx0
  have h1 := mul_self_lt_mul_self dist_nonneg hx1
  nlinarith
