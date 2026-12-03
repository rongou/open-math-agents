import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ERH.extended_riemann_hypothesis.R2.H2.R2.H2.R1.H1`

We prove:
1. No primitive Dirichlet character exists mod `2`: every unit of `ZMod 2` equals `1`, so every
   character mod `2` equals `1` and has conductor `1 ≠ 2`.
2. For any primitive Dirichlet character `χ` mod `q`, `χ⁻¹` is primitive (`conductor_inv`) and
   `χ⁻¹.LFunction s = starRingEnd ℂ (χ.LFunction (starRingEnd ℂ s))` for all `s ≠ 1`, proved by
   analytic continuation on the preconnected open domain `{1}ᶜ` from the right half-plane
   `1 < s.re`, where both sides agree term-by-term as Dirichlet L-series.
-/

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro χ hχ
    have htriv : χ = 1 := by
      apply MulChar.ext
      intro a
      have ha : a = 1 := by
        apply Units.ext
        have hlt : a.val.val < 2 := a.val.isLt
        have h01 : a.val.val = 0 ∨ a.val.val = 1 := by omega
        rcases h01 with h0 | h1
        · have hv0 : a.val = 0 := Fin.ext h0
          have hmul := a.val_inv
          rw [hv0, zero_mul] at hmul
          exact absurd hmul zero_ne_one
        · exact Fin.ext h1
      rw [ha]
      simp
    rw [DirichletCharacter.isPrimitive_def, htriv, DirichletCharacter.conductor_one] at hχ
    omega
  · intro q _ χ hχ
    refine ⟨?_, ?_⟩
    · rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hχ
    · intro s hs
      have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
        rw [Complex.rank_real_complex]
        exact Cardinal.one_lt_two
      have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
        (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
      have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        norm_num
      have hf : AnalyticOnNhd ℂ (fun z : ℂ => χ⁻¹.LFunction z) ({1}ᶜ : Set ℂ) := by
        refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
        exact (DirichletCharacter.differentiableAt_LFunction χ⁻¹ z (Or.inl hz)).differentiableWithinAt
      have hg : AnalyticOnNhd ℂ ((starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ)) ({1}ᶜ : Set ℂ) := by
        refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
        refine (differentiableAt_conj_conj_iff.mpr ?_).differentiableWithinAt
        refine DirichletCharacter.differentiableAt_LFunction χ (starRingEnd ℂ z) (Or.inl ?_)
        intro h1
        have h1' : z = 1 := by simpa using congrArg (starRingEnd ℂ) h1
        exact hz h1'
      have hev : (fun z : ℂ => χ⁻¹.LFunction z) =ᶠ[nhds (2 : ℂ)]
          ((starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ)) := by
        have hU : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by norm_num : (1 : ℝ) < (2 : ℂ).re)
        filter_upwards [hU] with z hz
        have hz' : 1 < (starRingEnd ℂ z).re := by
          rw [Complex.conj_re]
          exact hz
        simp only [Function.comp_apply]
        rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz,
          DirichletCharacter.LFunction_eq_LSeries χ hz']
        rw [LSeries, LSeries, Complex.conj_tsum]
        refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · rw [LSeries.term_zero, LSeries.term_zero, map_zero]
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀]
          have hnum : starRingEnd ℂ (χ (n : ZMod q)) = χ⁻¹ (n : ZMod q) :=
            MulChar.star_apply' χ (n : ZMod q)
          have harg : (n : ℂ).arg ≠ Real.pi := by
            rw [Complex.natCast_arg]
            exact Real.pi_ne_zero.symm
          have hden : starRingEnd ℂ ((n : ℂ) ^ (starRingEnd ℂ z)) = (n : ℂ) ^ z := by
            have hcp := Complex.conj_cpow (n : ℂ) z harg
            rw [map_natCast] at hcp
            exact hcp.symm
          rw [hnum, hden]
      exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hpc h2mem hev hs
