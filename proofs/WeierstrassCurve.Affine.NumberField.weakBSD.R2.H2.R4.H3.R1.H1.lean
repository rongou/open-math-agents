import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1

open Filter Topology Set

/-- The Laurent factorization recovers the order from the logarithmic derivative.
    Adapted from the private residue lemma of the merged R2 reduction by @ijohanne. -/
private lemma finiteOrderResidue {L : ℂ → ℂ} (hL : MeromorphicAt L 1) {m : ℤ}
    (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) :
    Tendsto (fun z : ℂ ↦ (z - 1) * logDeriv L z) (𝓝[≠] 1) (𝓝 (m : ℂ)) := by
  obtain ⟨g, hg, hg₀, hfac⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  have hlog : ContinuousAt (logDeriv g) 1 := hg.deriv.continuousAt.div hg.continuousAt hg₀
  have hc : ContinuousAt (fun z : ℂ ↦ (m : ℂ) + (z - 1) * logDeriv g z) 1 :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlog)
  have hlim : Tendsto (fun z : ℂ ↦ (m : ℂ) + (z - 1) * logDeriv g z)
      (𝓝[≠] 1) (𝓝 (m : ℂ)) := by
    simpa only [sub_self, zero_mul, add_zero] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
  apply hlim.congr'
  have hfac' : L =ᶠ[𝓝[≠] 1] fun z ↦ (z - 1)^m * g z := hfac
  filter_upwards [logDeriv_congr_nhdsNE hfac', self_mem_nhdsWithin,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg₀).filter_mono nhdsWithin_le_nhds] with z he hz ha hn
  have hbase : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hd : DifferentiableAt ℂ (fun u : ℂ ↦ u - 1) z := by fun_prop
  rw [he, logDeriv_mul (f := fun u : ℂ ↦ (u - 1)^m) (g := g) z (zpow_ne_zero _ hbase) hn
    (hd.zpow (Or.inl hbase)) ha.differentiableAt, logDeriv_fun_zpow hd m]
  rw [logDeriv_apply (fun u : ℂ ↦ u - 1), show deriv (fun u : ℂ ↦ u - 1) z = 1 by simp]
  field_simp [hbase] <;> ring

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1.H1 := by
  intro K _ _ _ E _ L hL m hm
  have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 1
      exact_mod_cast (ne_of_gt hx)
  have h := (finiteOrderResidue (hL.1 1) hm).comp ht
  have hr : Tendsto (fun x : ℝ ↦ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re)
      (𝓝[>] 1) (𝓝 (m : ℝ)) := by
    simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp h)
  exact (hr.eventually (Iio_mem_nhds (by linarith : (m : ℝ) < m + 1/2))).mono fun _ hx ↦ hx.le
