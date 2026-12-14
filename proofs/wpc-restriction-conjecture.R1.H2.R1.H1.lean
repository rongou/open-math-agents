import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1

open MeasureTheory
open scoped ENNReal

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable abbrev surface (n : ℕ) : Measure (E n) :=
  (volume : Measure (E n)).toSphere.map Subtype.val

private noncomputable def extOp {n : ℕ} (g : E n → ℂ) (x : E n) : ℂ :=
  ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂(surface n)

private lemma extOp_smul {n : ℕ} (c : ℂ) (g : E n → ℂ) :
    extOp (c • g) = c • extOp g := by
  funext x
  simp only [extOp, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    MeasureTheory.integral_const_mul]

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R1_H2_R1.H1 := by
  intro h n hn p hp
  obtain ⟨C, hC, hunit⟩ := h n hn p hp
  have hCpos : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  refine ⟨C, hCpos, fun g hg => ?_⟩
  change eLpNorm (extOp g) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal (C : ℝ) * eLpNorm g ⊤ (surface n)
  set s := eLpNorm g ⊤ (surface n) with hs
  have hfin : s ≠ ⊤ := hg.2.ne
  by_cases hz : s = 0
  · have hg0 : g =ᵐ[surface n] 0 :=
      (eLpNorm_eq_zero_iff hg.1 (by simp : (⊤ : ℝ≥0∞) ≠ 0)).mp (hs ▸ hz)
    have he : extOp g = 0 := by
      funext x
      change (∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
        ∂(surface n)) = 0
      rw [← integral_zero (μ := surface n) (G := ℂ)]
      apply integral_congr_ae
      filter_upwards [hg0] with w hw
      simp [hw]
    simp [hz, he]
  · let c : ℂ := (s.toReal : ℂ)
    have hc_norm : ‖c‖ₑ = s := by
      rw [← ofReal_norm, show c = (s.toReal : ℂ) by rfl, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    have hc : c ≠ 0 := fun hc => hz (by simpa [hc] using hc_norm.symm)
    let f : E n → ℂ := c⁻¹ • g
    have hfmeas : AEStronglyMeasurable f (surface n) := hg.1.const_smul _
    have hfnorm : eLpNorm f ⊤ (surface n) = 1 := by
      rw [show f = c⁻¹ • g by rfl, eLpNorm_const_smul, enorm_inv hc, hc_norm,
        ← hs, ENNReal.inv_mul_cancel hz hfin]
    have hfae : ∀ᵐ w ∂(surface n), ‖f w‖ ≤ 1 := by
      filter_upwards [enorm_ae_le_eLpNormEssSup f (surface n)] with w hw
      rw [← eLpNorm_exponent_top, hfnorm, ← ofReal_norm, ← ENNReal.ofReal_one] at hw
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hw
    have hgf : c • f = g := smul_inv_smul₀ hc g
    have hg_ext : extOp g = c • extOp f := by rw [← hgf, extOp_smul]
    rw [hg_ext, eLpNorm_const_smul, hc_norm, mul_comm]
    gcongr
    rw [ENNReal.ofReal_natCast]
    exact hunit f hfmeas hfae
