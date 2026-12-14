import OMAStatements.S_mo_480599

-- Problem: Semiclassical limit of spectral gap of Schrödinger operators with nonsmooth potential
-- Upstream: formal-conjectures statements/mo-480599.lean:0 (declaration OMA.S_mo_480599.main)
-- Credit: @alan-phobos-claude (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_480599 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480599.main) := by
  classical
  intro hm
  let Ω := Metric.ball (0 : E 0) 1
  let V : E 0 → ℝ := fun x => ‖x‖ ^ 2
  have vanish (f : E 0 → ℝ) (hf : Test Ω f) : f = 0 := by
    have hc : IsCompact (tsupport f) := hf.2.1
    obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem (tsupport f)).mp hc.ne_univ
    have ha : AnalyticOnNhd ℝ f Set.univ := hf.1.analyticOnNhd
    have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) (notMem_tsupport_iff_eventuallyEq.mp hz)
    exact funext fun x => he (Set.mem_univ x)
  have hz (h : ℝ) : minmax Ω h V 1 = 0 := by
    calc
      minmax Ω h V 1 = sInf (∅ : Set ℝ) := by
        unfold minmax
        apply congrArg (sInf : Set ℝ → ℝ)
        apply Set.eq_empty_of_forall_notMem
        rintro v ⟨S, _, hd, ht, _⟩
        have hb : S = ⊥ := (Submodule.eq_bot_iff S).2 fun f hf => vanish f (ht f hf)
        subst hb
        simp at hd
      _ = 0 := Real.sInf_empty
  have hc : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : E 0) 1).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  have hquad (x : E 0) : (∑ i : Fin (0+1), (1 : ℝ) * (x i)^2) = V x := by
    simpa only [one_mul] using (EuclideanSpace.real_norm_sq_eq x).symm
  have H := hm 0 Ω (fun _ => 1) V Metric.isOpen_ball hc
    (Metric.mem_ball_self zero_lt_one) (fun _ => zero_lt_one)
    (by dsimp only [V]; fun_prop) (by simp [V])
    (fun x _ hx => pow_pos (norm_pos_iff.mpr hx) 2)
    (by simp only [hquad, sub_self, zero_div] <;> exact tendsto_const_nhds)
  have hbad : Tendsto (fun _ : ℝ => (0 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    simpa [hz] using H.1.fst_nhds
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (tendsto_nhds_unique tendsto_const_nhds hbad)
