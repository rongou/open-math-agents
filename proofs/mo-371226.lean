import OMAStatements.S_mo_371226

open OMA.S_mo_371226

open MeasureTheory Set

namespace OMA.P_mo_371226

lemma integ (α r : ℝ) (hα : -1 < α) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ α * Real.exp (-(r * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hα one_pos hr
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

lemma gam (α r : ℝ) (hα : -1 < α) (hr : 0 < r) :
    ∫ t : ℝ in Ioi 0, t ^ α * Real.exp (-(r * t)) = (1 / r) ^ (α + 1) * Real.Gamma (α + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := α + 1) (r := r) (by linarith) hr
  rw [← h]
  simp only [add_sub_cancel_right]

end OMA.P_mo_371226

theorem OMA.solution : type_of% @OMA.S_mo_371226.main := by
  refine ⟨?_, ?_⟩
  · intro f hf C α b hC hα hbound z hz
    have hs : 0 < z.re - b := by linarith
    have hint := OMA.P_mo_371226.integ α (z.re - b) hα hs
    have hg : Integrable (fun t : ℝ => C * (t ^ α * Real.exp (-((z.re - b) * t))))
        (volume.restrict (Ioi 0)) := hint.const_mul C
    unfold laplace
    have key := norm_integral_le_of_norm_le hg (f := fun t : ℝ =>
      Complex.exp (-z * (t : ℂ)) * f t) ?_
    · refine key.trans (le_of_eq ?_)
      rw [integral_const_mul, OMA.P_mo_371226.gam α (z.re - b) hα hs]
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      have ht' : (0:ℝ) < t := ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -(z.re * t) := by simp
      rw [hre]
      have h1 := hbound t ht'
      calc Real.exp (-(z.re * t)) * ‖f t‖
          ≤ Real.exp (-(z.re * t)) * (C * (t ^ α * Real.exp (b * t))) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = C * (t ^ α * Real.exp (-((z.re - b) * t))) := by
            have : Real.exp (-((z.re - b) * t)) = Real.exp (-(z.re * t)) * Real.exp (b * t) := by
              rw [← Real.exp_add]; ring_nf
            rw [this]; ring
  · intro α b σ hα hbσ
    have hs : 0 < σ - b := by linarith
    unfold laplace
    rw [← OMA.P_mo_371226.gam α (σ - b) hα hs, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    simp only
    have : Real.exp (-((σ - b) * t)) = Real.exp (-(σ * t)) * Real.exp (b * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    push_cast
    rw [neg_mul]
    ring
