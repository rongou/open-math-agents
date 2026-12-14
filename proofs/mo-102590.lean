import OMAStatements.S_mo_102590

-- Problem: Does a certain Theorem on Boltzmann Distributions exist? (mo-102590)
-- Statement repo: lefttosolve2/open-math-agents statements/mo-102590.lean (OMA.S_mo_102590.main)
-- Solver: 刘珅 (@id5463) | Agent: 反重力 | Model: gemini carbon

open Filter Topology Real OMA.S_mo_102590

theorem OMA.solution : type_of% @OMA.S_mo_102590.main := by
  intro c a L R z U hz _ hU _ hp ha htop hL hR hunif G t
  let d n := √(a n)
  let s n := t / d n
  let x n := z * exp (s n)
  have hd n : 0 < d n := sqrt_pos.2 (ha n)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp htop)
  have hx : Tendsto x atTop (𝓝 z) := by simpa [x] using (continuous_exp.tendsto 0).comp hs |>.const_mul z
  have hzU := mem_of_mem_nhds hU
  have hG : AnalyticAt ℝ G 0 := AnalyticAt.comp (g := L) (f := (z * exp ·))
    (by simpa using hL z hzU) (analyticAt_const.mul analyticAt_rexp)
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff.1 hG.eventually_analyticAt
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
  have hT := (Real.taylor_tendsto (convex_ball 0 δ) h0 (n := 2) fun u hu =>
    (hB hu).contDiffAt.contDiffWithinAt).mono_left (nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds 0 hδ)).ge
  have hQ0 := (hT.comp hs).const_mul (t ^ 2)
  rw [mul_zero] at hQ0
  have hQ : Tendsto (fun n => a n * G (s n) - a n * L z - t * d n * deriv G 0 -
      deriv (deriv G) 0 * t ^ 2 / 2) atTop (𝓝 0) := by
    refine hQ0.congr fun n => ?_
    simp [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0, iteratedDeriv_succ, Nat.factorial]
    have hG0 : G 0 = L z := by simp [G]
    rw [hG0]
    rcases eq_or_ne t 0 with rfl | ht; · simp [s, hG0]
    have hd2 : d n ^ 2 = a n := sq_sqrt (ha n).le
    dsimp [s]; field_simp [ht, (hd n).ne']; ring_nf; rw [hd2]; ring
  have hEx := hunif.tendsto_comp continuousWithinAt_const ((nhdsWithin_eq_nhds.2 hU).symm ▸ hx)
  have hEz := hunif.tendsto_at hzU
  have hRx := ((hR z hzU).continuousAt.tendsto.comp hx).sub_const (R z)
  have hM := (((hQ.add hRx).add hEx).sub hEz).add_const (deriv (deriv G) 0 * t ^ 2 / 2)
  simp only [Pi.zero_apply, sub_self, add_zero, zero_add] at hM
  have hL' : Tendsto (fun n => log (part c n (x n)) - log (part c n z) - t * d n * deriv G 0)
      atTop (𝓝 (deriv (deriv G) 0 * t ^ 2 / 2)) := hM.congr fun n => by dsimp [G, x]; ring
  refine ((continuous_exp.tendsto _).comp hL').congr fun n => ?_
  rw [Function.comp_apply, sub_eq_add_neg, exp_add, exp_sub,
    exp_log (hp n _ (mul_pos hz (exp_pos _))), exp_log (hp n z hz)]
  simp only [part, Finset.sum_div, Finset.sum_mul, s, mul_pow, ← exp_nat_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [show t * (((j.val + 1 : ℕ) : ℝ) / d n - d n * deriv G 0) =
      (j.val + 1 : ℕ) * (t / d n) + -(t * d n * deriv G 0) by ring, exp_add]; ring
