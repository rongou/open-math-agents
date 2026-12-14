import OMAStatements.S_mo_38422

open OMA.S_mo_38422

theorem OMA.solution : type_of% @OMA.S_mo_38422.main := by
  intro T _ a f g h x
  have hsig : ∀ (hfun : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) (n : ℤ),
      fourierBasis.repr hfun n = signal a hfun ((-n : ℤ) / T) := by
    intro hfun n
    rw [fourierBasis_repr, fourierCoeff_eq_intervalIntegral _ _ a]
    simp only [signal, Complex.real_smul, one_div, Complex.ofReal_inv, smul_eq_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [fourier_coe_apply]
    congr 2
    push_cast
    ring
  have hfg : f = g := by
    apply fourierBasis.repr.injective
    ext n
    rw [hsig f n, hsig g n]
    exact h (-n)
  rw [hfg]
