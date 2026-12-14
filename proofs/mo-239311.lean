import OMAStatements.S_mo_239311

open OMA.S_mo_239311

theorem OMA.solution : type_of% @OMA.S_mo_239311.main := by
  intro a b ha hab
  have hb : 0 < b := ha.trans hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z₁ z₂ h
    have h2 : (b : ℂ) * z₁ = (b : ℂ) * z₂ := congrArg Prod.snd h
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    exact mul_left_cancel₀ hbC h2
  · intro z hz
    refine ⟨?_, ?_⟩
    · simp only [discMap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        Complex.norm_conj, hz, mul_one]
    · simp only [discMap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
        hz, mul_one]
  · intro u v
    simp only [omegaStd, omegaC, discMap, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    have h1 : ((a : ℂ) * u * ((a : ℂ) * starRingEnd ℂ v)).im = -(a ^ 2 * (starRingEnd ℂ u * v).im) := by
      have hconj : starRingEnd ℂ (starRingEnd ℂ u * v) = u * starRingEnd ℂ v := by
        simp [map_mul]
      have hre : (a : ℂ) * u * ((a : ℂ) * starRingEnd ℂ v) =
          ((a ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (starRingEnd ℂ u * v) := by
        rw [hconj, Complex.ofReal_pow]
        ring
      rw [hre, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im]
      ring
    have h2 : ((b : ℂ) * starRingEnd ℂ u * ((b : ℂ) * v)).im = b ^ 2 * (starRingEnd ℂ u * v).im := by
      have hre : (b : ℂ) * starRingEnd ℂ u * ((b : ℂ) * v) =
          ((b ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ u * v) := by
        rw [Complex.ofReal_pow]
        ring
      rw [hre, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1, h2]
    ring
  · nlinarith
