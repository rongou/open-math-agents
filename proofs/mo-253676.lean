import OMAStatements.S_mo_253676

namespace OMA.S_mo_253676_Proof

private lemma integral_exp_I_int_mul (k : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hne : Complex.I * (k : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact Int.cast_ne_zero.mpr hk
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (k : ℂ))
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (k : ℂ))) x :=
        h1.cexp
      simpa [mul_div_cancel_right₀ _ hne] using h2.div_const (Complex.I * (k : ℂ))
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp]
    simp

private lemma norm_pow_four_eq (z : ℂ) :
    ((‖z‖ ^ 4 : ℝ) : ℂ) = z * starRingEnd ℂ z * z * starRingEnd ℂ z := by
  have h1 : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc ((‖z‖ ^ 4 : ℝ) : ℂ)
      = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    _ = (z * starRingEnd ℂ z) * (z * starRingEnd ℂ z) := by rw [h1]
    _ = z * starRingEnd ℂ z * z * starRingEnd ℂ z := by ring

private lemma conj_exp_I_int_mul (b : ℤ) (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (b : ℂ) * (x : ℂ))) =
      Complex.exp (-(Complex.I * (b : ℂ) * (x : ℂ))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_assoc]

end OMA.S_mo_253676_Proof

theorem OMA.solution : type_of% @OMA.S_mo_253676.main := by
  intro S c
  have hintegrand : ∀ x : ℝ,
      ((‖∑ a ∈ S, c a * Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))‖ ^ 4 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S,
        (c a * starRingEnd ℂ (c b) * c d * starRingEnd ℂ (c e)) *
          Complex.exp (Complex.I * ((a - b + d - e : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [OMA.S_mo_253676_Proof.norm_pow_four_eq]
    simp only [map_sum, map_mul, OMA.S_mo_253676_Proof.conj_exp_I_int_mul]
    rw [mul_assoc, mul_assoc]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hexp :
        Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) *
        Complex.exp (-(Complex.I * (b : ℂ) * (x : ℂ))) *
        Complex.exp (Complex.I * (d : ℂ) * (x : ℂ)) *
        Complex.exp (-(Complex.I * (e : ℂ) * (x : ℂ))) =
        Complex.exp (Complex.I * ((a - b + d - e : ℤ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc c a * Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) *
          ((starRingEnd ℂ (c b) * Complex.exp (-(Complex.I * (b : ℂ) * (x : ℂ)))) *
          ((c d * Complex.exp (Complex.I * (d : ℂ) * (x : ℂ))) *
          (starRingEnd ℂ (c e) * Complex.exp (-(Complex.I * (e : ℂ) * (x : ℂ))))))
        = (c a * starRingEnd ℂ (c b) * c d * starRingEnd ℂ (c e)) *
          (Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) *
           Complex.exp (-(Complex.I * (b : ℂ) * (x : ℂ))) *
           Complex.exp (Complex.I * (d : ℂ) * (x : ℂ)) *
           Complex.exp (-(Complex.I * (e : ℂ) * (x : ℂ)))) := by ring
      _ = (c a * starRingEnd ℂ (c b) * c d * starRingEnd ℂ (c e)) *
          Complex.exp (Complex.I * ((a - b + d - e : ℤ) : ℂ) * (x : ℂ)) := by rw [hexp]
  simp_rw [hintegrand]
  have hcont_term : ∀ a b d e : ℤ,
      Continuous (fun x : ℝ => (c a * starRingEnd ℂ (c b) * c d * starRingEnd ℂ (c e)) *
        Complex.exp (Complex.I * ((a - b + d - e : ℤ) : ℂ) * (x : ℂ))) := fun a b d e =>
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_finsetSum (fun b _ =>
      (continuous_finset_sum _ fun d _ => continuous_finset_sum _ fun e _ =>
        hcont_term _ b d e).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_finsetSum (fun d _ =>
      (continuous_finset_sum _ fun e _ => hcont_term _ _ d e).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_finsetSum (fun e _ =>
      (hcont_term _ _ _ e).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul, OMA.S_mo_253676_Proof.integral_exp_I_int_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hiff : a - b + d - e = 0 ↔ a + d = b + e := by omega
    simp only [hiff]
    split_ifs <;> ring
  · intro a _
    exact (continuous_finset_sum _ fun b _ =>
      continuous_finset_sum _ fun d _ =>
        continuous_finset_sum _ fun e _ => hcont_term a b d e).intervalIntegrable _ _
