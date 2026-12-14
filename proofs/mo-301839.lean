import OMAStatements.S_mo_301839

open OMA.S_mo_301839

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_301839.main := by
  rintro ⟨U, a, b, hU, h0, ha, hb, hne, h⟩
  have hUn : U ∈ 𝓝 (0 : ℂ × ℂ) := hU.mem_nhds h0
  have haC : ContinuousAt a 0 := ha.continuousAt hUn
  have hbC : ContinuousAt b 0 := hb.continuousAt hUn
  have t1 : Tendsto (fun t : ℂ => ((t, 0) : ℂ × ℂ)) (𝓝 0) (𝓝 0) := by
    have := ((continuous_id.prodMk continuous_const :
      Continuous (fun t : ℂ => ((t, (0:ℂ)) : ℂ × ℂ))).tendsto 0)
    rw [show (0 : ℂ × ℂ) = ((0:ℂ), (0:ℂ)) from rfl]
    exact this
  have t2 : Tendsto (fun t : ℂ => ((0, t) : ℂ × ℂ)) (𝓝 0) (𝓝 0) := by
    have := ((continuous_const.prodMk continuous_id :
      Continuous (fun t : ℂ => (((0:ℂ), t) : ℂ × ℂ))).tendsto 0)
    rw [show (0 : ℂ × ℂ) = ((0:ℂ), (0:ℂ)) from rfl]
    exact this
  have hb0 : b 0 = 0 := by
    have hf : Tendsto (fun t : ℂ => b (t, 0)) (𝓝[≠] 0) (𝓝 (b 0)) :=
      (hbC.tendsto.comp t1).mono_left nhdsWithin_le_nhds
    have hev : (fun t : ℂ => b (t, 0)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
      filter_upwards [nhdsWithin_le_nhds (t1.eventually_mem hUn), self_mem_nhdsWithin]
        with t ht htne
      have hp : ((t, 0) : ℂ × ℂ) ≠ 0 := by
        intro hc
        exact htne (congrArg Prod.fst hc)
      have := h (t, 0) ht hp
      simp only [mul_zero] at this
      rcases mul_eq_zero.mp this.symm with h1 | h1
      · exact h1
      · exact absurd h1 htne
    exact tendsto_nhds_unique hf (tendsto_const_nhds.congr' hev.symm)
  have ha0 : a 0 = 0 := by
    have hf : Tendsto (fun t : ℂ => a (0, t)) (𝓝[≠] 0) (𝓝 (a 0)) :=
      (haC.tendsto.comp t2).mono_left nhdsWithin_le_nhds
    have hev : (fun t : ℂ => a (0, t)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
      filter_upwards [nhdsWithin_le_nhds (t2.eventually_mem hUn), self_mem_nhdsWithin]
        with t ht htne
      have hp : ((0, t) : ℂ × ℂ) ≠ 0 := by
        intro hc
        exact htne (congrArg Prod.snd hc)
      have := h (0, t) ht hp
      simp only [mul_zero] at this
      rcases mul_eq_zero.mp this with h1 | h1
      · exact h1
      · exact absurd h1 htne
    exact tendsto_nhds_unique hf (tendsto_const_nhds.congr' hev.symm)
  rcases hne with h1 | h1
  · exact h1 ha0
  · exact h1 hb0
