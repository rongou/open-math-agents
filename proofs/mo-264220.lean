import OMAStatements.S_mo_264220

theorem OMA.solution : type_of% @OMA.S_mo_264220.main := by
  intro Λ ω ⟨s₀, hs₀⟩
  constructor
  · intro hfe
    have h1 := hfe s₀
    have h2 := hfe (1 - starRingEnd ℂ s₀)
    have hinv : 1 - starRingEnd ℂ (1 - starRingEnd ℂ s₀) = s₀ := by
      simp
    rw [hinv] at h2
    rw [h2, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
    have hmul : (ω * starRingEnd ℂ ω) * Λ s₀ = 1 * Λ s₀ := by
      rw [one_mul, mul_assoc]
      exact h1.symm
    have hprod : ω * starRingEnd ℂ ω = 1 := mul_right_cancel₀ hs₀ hmul
    have hns : Complex.normSq ω = 1 := by
      have hc : (Complex.normSq ω : ℂ) = 1 := by
        rw [Complex.normSq_eq_conj_mul_self, mul_comm]
        exact hprod
      exact_mod_cast hc
    rw [Complex.norm_def, hns, Real.sqrt_one]
  · intro hfe
    have h1 := hfe s₀
    have h2 := hfe (1 - s₀)
    have hinv : 1 - (1 - s₀) = s₀ := by ring
    rw [hinv, h1, ← mul_assoc] at h2
    have hmul : (ω * ω) * Λ s₀ = 1 * Λ s₀ := by
      rw [one_mul]
      exact h2.symm
    have hsq : ω * ω = 1 := mul_right_cancel₀ hs₀ hmul
    have hfac : (ω - 1) * (ω + 1) = 0 := by
      have : (ω - 1) * (ω + 1) = ω * ω - 1 := by ring
      rw [this, hsq, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_neg_of_add_eq_zero_left h
