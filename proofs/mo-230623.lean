import OMAStatements.S_mo_230623
open OMA.S_mo_230623 Complex Topology

noncomputable def coefficient (z : ℂ) : ℝ := (1 + normSq z)⁻¹

theorem OMA.solution : type_of% @OMA.S_mo_230623.main := by
  have hp z : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
  refine ⟨⟨coefficient, ContDiff.inv (by change ContDiff ℝ ⊤ (fun z : ℂ => 1 + (reCLM z * reCLM z + imCLM z * imCLM z)); fun_prop) fun z => (hp z).ne', fun z => inv_pos.2 (hp z)⟩, ?_⟩
  rintro ⟨U, f, hU, h0, hf, hpres⟩
  have h z (hz : z ∈ U) : ‖deriv f z‖ ^ 2 = coefficient z := by
    simpa [omega, Complex.mul_im, Complex.mul_re, Complex.normSq_apply, ← normSq_eq_norm_sq] using (hpres z hz 1 I).symm
  have he := Complex.eventually_eq_of_isLocalMax_norm (by
    filter_upwards [hU.mem_nhds h0] with z hz
    exact (hf.deriv hU z hz).differentiableAt (hU.mem_nhds hz)) (show IsLocalMax (norm ∘ deriv f) 0 by
    filter_upwards [hU.mem_nhds h0] with z hz
    have := h z hz
    have := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (normSq_nonneg z))
    have := (pow_eq_one_iff_of_nonneg (norm_nonneg (deriv f 0)) two_ne_zero).1 (by simpa [coefficient] using h 0 h0)
    simp only [coefficient, Function.comp] at *
    nlinarith [norm_nonneg (deriv f z)])
  obtain ⟨z, ⟨hz, hzU⟩, hz0⟩ := ((he.and (hU.mem_nhds h0)).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[≠] (0:ℂ))
  have := h z hzU
  rw [hz, h 0 h0] at this
  simp_all [coefficient]
