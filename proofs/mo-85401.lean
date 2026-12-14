import OMAStatements.S_mo_85401
import Mathlib

-- Problem: mo-85401
-- Upstream: https://mathoverflow.net/questions/85401
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux85401

open MeasureTheory

theorem fderiv_scal {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : Differentiable ℝ ψ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x => ψ (R⁻¹ • x)) x = R⁻¹ • fderiv ℝ ψ (R⁻¹ • x) := by
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ (R⁻¹ • x)) (R⁻¹ • x) := (hψ _).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => R⁻¹ • x)
      (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h3 := (h1.comp x h2).fderiv
  have e : (fun x => ψ (R⁻¹ • x)) = ψ ∘ (fun x : EuclideanSpace ℝ (Fin d) => R⁻¹ • x) := rfl
  rw [e, h3]
  ext v
  simp

end OMA.Aux85401

open MeasureTheory OMA.Aux85401 in
theorem OMA.solution : type_of% @OMA.S_mo_85401.main := by
  intro d hd
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨{x | 0 < x i0}, EuclideanSpace.single i1 1, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (by fun_prop)
  · intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i1) h
    simp at this
  · have : {l : ℝ | l • (EuclideanSpace.single i1 1 : EuclideanSpace ℝ (Fin d)) ∈
        {x : EuclideanSpace ℝ (Fin d) | 0 < x i0}} = ∅ := by
      ext l
      simp [h01.symm]
    rw [this]
    simp
  · rintro ⟨C, hC⟩
    let c : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 2
    let f : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    have hfd : Differentiable ℝ (f : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (f.contDiff (n := 1)).differentiable (by simp)
    set A : ℝ := ∫ x, f x ^ 2 with hA
    set B : ℝ := ∫ x, ‖fderiv ℝ f x‖ ^ 2 with hB
    have hApos : 0 < A := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := c) ?_ ?_ ?_ ?_
      · exact f.continuous.pow 2
      · exact f.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
      · intro x; positivity
      · have : f c = 1 := f.one_of_mem_closedBall (by simp [f])
        simp [this]
    set R : ℝ := |C * B| / A + 1 with hR
    have hR1 : 1 ≤ R := by
      have : 0 ≤ |C * B| / A := by positivity
      linarith
    have hRpos : 0 < R := by linarith
    have key := hC (fun x => f (R⁻¹ • x)) ?_ ?_ ?_
    · have e1 : (∫ x : EuclideanSpace ℝ (Fin d), (fun x => f (R⁻¹ • x)) x ^ 2)
          = |R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))| • A :=
        Measure.integral_comp_inv_smul volume (fun y => f y ^ 2) R
      have e2 : (∫ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fun x => f (R⁻¹ • x)) x‖ ^ 2)
          = |R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))| • ((R⁻¹) ^ 2 * B) := by
        have : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fun x => f (R⁻¹ • x)) x‖ ^ 2
            = (fun y => (R⁻¹) ^ 2 * ‖fderiv ℝ f y‖ ^ 2) (R⁻¹ • x) := by
          intro x
          rw [fderiv_scal _ hfd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        simp_rw [this]
        rw [Measure.integral_comp_inv_smul volume
          (fun y : EuclideanSpace ℝ (Fin d) => (R⁻¹) ^ 2 * ‖fderiv ℝ f y‖ ^ 2) R,
          integral_const_mul]
      rw [e1, e2] at key
      set k : ℝ := |R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))| with hk
      have hkpos : 0 < k := abs_pos.2 (pow_ne_zero _ hRpos.ne')
      simp only [smul_eq_mul] at key
      have h4 : A ≤ C * ((R⁻¹) ^ 2 * B) := by
        have : k * A ≤ k * (C * ((R⁻¹) ^ 2 * B)) := by linarith
        exact le_of_mul_le_mul_left this hkpos
      have h5 : R ^ 2 * A ≤ C * B := by
        have := mul_le_mul_of_nonneg_left h4 (sq_nonneg R)
        have e : R ^ 2 * (C * ((R⁻¹) ^ 2 * B)) = C * B := by
          field_simp
        linarith
      have h6 : R * A = |C * B| + A := by
        rw [hR]; field_simp
      have h7 : R * A ≤ R ^ 2 * A := by
        nlinarith [mul_nonneg (mul_nonneg hRpos.le (sub_nonneg.2 hR1)) hApos.le]
      have h8 := le_abs_self (C * B)
      linarith
    · exact f.contDiff.comp (by fun_prop)
    · exact f.hasCompactSupport.comp_smul (inv_ne_zero hRpos.ne')
    · have hcl : IsClosed {x : EuclideanSpace ℝ (Fin d) | R ≤ x i0} :=
        isClosed_le continuous_const (by fun_prop)
      have hsub : Function.support (fun x : EuclideanSpace ℝ (Fin d) => f (R⁻¹ • x))
          ⊆ {x : EuclideanSpace ℝ (Fin d) | R ≤ x i0} := by
        intro x hx
        have hx' : R⁻¹ • x ∈ Function.support f := hx
        rw [f.support_eq, Metric.mem_ball, dist_eq_norm] at hx'
        have h1 : ‖(R⁻¹ • x - c) i0‖ ≤ ‖R⁻¹ • x - c‖ := PiLp.norm_apply_le _ _
        have h2 : (R⁻¹ • x - c) i0 = R⁻¹ * x i0 - 2 := by simp [c]
        rw [h2, Real.norm_eq_abs] at h1
        have h3 : |R⁻¹ * x i0 - 2| < 1 := lt_of_le_of_lt h1 hx'
        have h4 := (abs_lt.1 h3).1
        have h5 : 1 < R⁻¹ * x i0 := by linarith
        have h6 : R * 1 < R * (R⁻¹ * x i0) := mul_lt_mul_of_pos_left h5 hRpos
        rw [← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul, mul_one] at h6
        exact h6.le
      intro x hx
      have := closure_minimal hsub hcl hx
      exact lt_of_lt_of_le hRpos this
