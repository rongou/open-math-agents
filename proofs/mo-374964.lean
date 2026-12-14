import OMAStatements.S_mo_374964

-- Problem: Singularity of reproducing kernel for elliptic operator
-- Disproof: test functions are ContDiff ℝ ⊤ = analytic, so compactly supported ones vanish and G = 0 is a local kernel;
-- conjunct 3 would then make -fundamental a.e. equal to a smooth function near 0, impossible (log singularity).

open MeasureTheory Set Filter Topology

open OMA.S_mo_374964 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374964.main) := by
  intro h
  obtain ⟨-, -, h3, -⟩ := h
  have hzero : ∀ f : Plane → ℝ, ContDiff ℝ ⊤ f → tsupport f ⊆ disk → f = 0 := by
    intro f hf hs
    have hA : AnalyticOnNhd ℝ f Set.univ := hf.analyticOnNhd
    obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ Plane (1/2)
    have hout : z ∉ tsupport f := by
      intro hm
      have := hs hm
      simp only [disk, Metric.mem_ball, dist_zero_right] at this
      linarith
    have hev : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hout
    funext w
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hev (Set.mem_univ w)
  have hK : isLocalKernel (fun _ => 0) := by
    refine ⟨integrableOn_zero, fun f hf _ hs => ?_⟩
    have := hzero f hf hs
    subst this
    simp
  obtain ⟨H, hH, hae⟩ := h3 _ hK
  have hdisk : disk ∈ 𝓝 (0 : Plane) := Metric.ball_mem_nhds 0 (by norm_num)
  have hHc : ContinuousAt H 0 := hH.continuousOn.continuousAt hdisk
  obtain ⟨ρ0, hρ0, hρ0b⟩ := Metric.continuousAt_iff.1 hHc 1 one_pos
  obtain ⟨K, hK1, hKdef⟩ : ∃ K : ℝ, 1 ≤ K ∧ K = |H 0| + 1 :=
    ⟨_, by linarith [abs_nonneg (H 0)], rfl⟩
  obtain ⟨ρ, hρ, hρdef⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ = min (min ρ0 (1/4)) (Real.exp (-(20 * K + 20))) :=
    ⟨_, lt_min (lt_min hρ0 (by norm_num)) (Real.exp_pos _), rfl⟩
  have hρ1 : ρ ≤ ρ0 := hρdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1/4 := hρdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ Real.exp (-(20 * K + 20)) := hρdef ▸ min_le_right _ _
  have hneg : ∀ x ∈ Metric.ball (0:Plane) ρ, x ≠ 0 → fundamental x + H x < 0 := by
    intro x hx hx0
    have hxn : ‖x‖ < ρ := by simpa using hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hHx : H x ≤ K := by
      have h1 := hρ0b (x := x) (by rw [dist_zero_right]; exact hxn.trans_le hρ1)
      rw [Real.dist_eq] at h1
      have h2 := abs_sub_abs_le_abs_sub (H x) (H 0)
      have h3 := le_abs_self (H x)
      linarith
    have hx0c : |x 0| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le x 0
      simpa [Real.norm_eq_abs] using this
    have hlog : Real.log ‖x‖ < -(20 * K + 20) := by
      rw [Real.log_lt_iff_lt_exp hxpos]
      exact hxn.trans_le hρ3
    have h1 : 3/4 ≤ 1 + x 0 := by
      have := neg_abs_le (x 0)
      linarith
    have hpi : (0:ℝ) < 2 * Real.pi := by positivity
    have hpi4 := Real.pi_le_four
    have hf : fundamental x < -K := by
      unfold fundamental
      rw [div_lt_iff₀ hpi]
      nlinarith
    linarith
  have hball : Metric.ball (0:Plane) ρ ⊆ disk :=
    Metric.ball_subset_ball (by linarith)
  have hae2 : ∀ᵐ x ∂(volume.restrict (Metric.ball (0:Plane) ρ)),
      (fun _ => (0:ℝ)) x = fundamental x + H x :=
    ae_restrict_of_ae_restrict_of_subset hball hae
  have hae3 : ∀ᵐ x ∂(volume.restrict (Metric.ball (0:Plane) ρ)), x ∈ ({0} : Set Plane) := by
    filter_upwards [hae2, ae_restrict_mem measurableSet_ball] with x hx hxb
    by_contra hne
    have := hneg x hxb hne

    linarith
  have hpos : 0 < volume (Metric.ball (0:Plane) ρ) := Metric.measure_ball_pos volume 0 hρ
  rw [ae_restrict_iff' measurableSet_ball] at hae3
  have hle : volume (Metric.ball (0:Plane) ρ) ≤ volume ({0} : Set Plane) := by
    apply measure_mono_ae
    filter_upwards [hae3] with x hx
    exact fun hxs => hx hxs
  rw [measure_singleton] at hle
  exact absurd (hpos.trans_le hle) (lt_irrefl _)
