import OMAStatements.S_mo_425001

open OMA.S_mo_425001

namespace OMA.P_mo_425001

open Complex Polynomial

lemma f_an : AnalyticOnNhd ℂ (fun x : ℂ × (Fin 1 → ℂ) => Complex.exp (x.2 0 * x.1) - 1)
    (Metric.ball (0 : ℂ) 2 ×ˢ Set.univ) := by
  intro x _
  have h1 : AnalyticAt ℂ (fun x : ℂ × (Fin 1 → ℂ) => x.2 0) x := by
    have : (fun x : ℂ × (Fin 1 → ℂ) => x.2 0) =
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
          (ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ)) := by
      ext y; rfl
    rw [this]
    exact ContinuousLinearMap.analyticAt _ _
  have h2 : AnalyticAt ℂ (fun x : ℂ × (Fin 1 → ℂ) => x.1) x := analyticAt_fst
  exact ((h1.mul h2).cexp').sub analyticAt_const

end OMA.P_mo_425001

open Complex Polynomial Real in
theorem OMA.solution : type_of% @OMA.S_mo_425001.main := by
  intro H
  obtain ⟨m, c₁, c₂, Q, hc₁, hc₁₂, hdeg, hQ⟩ :=
    H (Metric.ball 0 2) (Metric.closedBall 0 1) 1 Metric.isOpen_ball Metric.isBounded_ball
      ((convex_ball (0 : ℂ) 2).isConnected (Metric.nonempty_ball.2 (by norm_num)))
      (isCompact_closedBall 0 1) (Metric.closedBall_subset_ball (by norm_num)) one_pos
      (fun x => Complex.exp (x.2 0 * x.1) - 1) OMA.P_mo_425001.f_an
  set N : ℕ := m + 1 with hN
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  have hNpos : (0 : ℝ) < N := by simp [hN]; positivity
  set p : Fin 1 → ℂ := fun _ => 2 * π * I * N with hp
  -- Q p ≠ 0
  have hz0 : ((1 : ℂ) / (2 * N)) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, norm_one, norm_mul,
      Complex.norm_natCast, Complex.norm_two, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ N := by simp [hN]
    linarith
  have hQne : Q p ≠ 0 := by
    intro h0
    have := (hQ _ hz0 p).2
    simp only at this
    rw [h0, eval_zero, norm_zero, mul_zero] at this
    have hv : p 0 * (1 / (2 * N)) = π * I := by
      simp only [hp]; field_simp
    rw [hv, exp_pi_mul_I] at this
    norm_num at this
  -- roots
  set Z : Finset ℂ := (Finset.range (N + 1)).image (fun k : ℕ => (k : ℂ) / N) with hZ
  have hZcard : Z.card = N + 1 := by
    rw [hZ, Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    simp only at hab
    exact_mod_cast (div_left_inj' hN0).1 hab
  have hsub : Z.val ⊆ (Q p).roots := by
    intro x hx
    rw [Finset.mem_val, hZ, Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Finset.mem_range] at hk
    rw [mem_roots hQne, IsRoot.def]
    have hU : ((k : ℂ) / N) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_natCast,
        Complex.norm_natCast, div_le_one hNpos]
      exact_mod_cast Nat.lt_succ_iff.mp hk
    have := (hQ _ hU p).1
    simp only at this
    have hv : p 0 * ((k : ℂ) / N) = k * (2 * π * I) := by
      simp only [hp]; field_simp
    rw [hv, exp_nat_mul_two_pi_mul_I, sub_self, norm_zero] at this
    have h2 : ‖(Q p).eval ((k : ℂ) / N)‖ ≤ 0 := by
      by_contra hc
      push_neg at hc
      have := mul_pos hc₁ hc
      linarith
    exact norm_le_zero_iff.mp h2
  have := card_le_degree_of_subset_roots hsub
  have := hdeg p
  omega
