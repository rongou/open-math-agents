import OMAStatements.S_mo_80529

open OMA.S_mo_80529

namespace OMA.P_mo_80529

open Filter Set
open scoped Topology

lemma not_mero (c : ℂ) (hc : c ≠ 0) :
    ¬ MeromorphicAt (fun z : ℂ => c * Complex.exp z⁻¹) 0 := by
  rintro ⟨n, h⟩
  have hcont := h.continuousAt
  have h1 : Tendsto (fun t : ℝ => ((t : ℂ) - 0) ^ n • (c * Complex.exp (t : ℂ)⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 (((0 : ℂ) - 0) ^ n • (c * Complex.exp (0 : ℂ)⁻¹))) := by
    have hof : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have := (Complex.continuous_ofReal.tendsto (0 : ℝ))
      simp only [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp hof
  have h2 := h1.norm
  have h3 : Tendsto (fun t : ℝ => ‖c‖ * (Real.exp t⁻¹ / t⁻¹ ^ n)) (𝓝[>] (0 : ℝ)) atTop := by
    apply Tendsto.const_mul_atTop (norm_pos_iff.mpr hc)
    exact (Real.tendsto_exp_div_pow_atTop n).comp tendsto_inv_nhdsGT_zero
  have h4 : (fun t : ℝ => ‖c‖ * (Real.exp t⁻¹ / t⁻¹ ^ n)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => ‖((t : ℂ) - 0) ^ n • (c * Complex.exp (t : ℂ)⁻¹)‖) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [sub_zero, norm_smul, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht', ← Complex.ofReal_inv, Complex.ofReal_re, inv_pow,
      div_inv_eq_mul]
    ring
  exact not_tendsto_nhds_of_tendsto_atTop (h3.congr' h4) _ h2

end OMA.P_mo_80529

theorem OMA.solution : type_of% @OMA.S_mo_80529.main := by
  refine ⟨fun z => (1 : ℂ) * Complex.exp z⁻¹, fun z => (2 : ℂ) * Complex.exp z⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact analyticAt_const.mul ((analyticAt_inv hz).cexp)
    · exact analyticAt_const.mul ((analyticAt_inv hz).cexp)
    · exact mul_ne_zero one_ne_zero (Complex.exp_ne_zero _)
    · exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  · exact OMA.P_mo_80529.not_mero 1 one_ne_zero
  · exact OMA.P_mo_80529.not_mero 2 two_ne_zero
  · intro h
    obtain ⟨z, hz⟩ := h.exists
    have := Complex.exp_ne_zero z⁻¹
    have h' : (1 : ℂ) * Complex.exp z⁻¹ = 2 * Complex.exp z⁻¹ := hz
    apply this
    linear_combination -h'
  · intro n r _
    unfold moment
    have e : ∀ z, logDeriv (fun z => (1 : ℂ) * Complex.exp z⁻¹) z
        = logDeriv (fun z => (2 : ℂ) * Complex.exp z⁻¹) z := by
      intro z
      rw [logDeriv_const_mul z (1 : ℂ) one_ne_zero, logDeriv_const_mul z (2 : ℂ) two_ne_zero]
    simp only [e]
