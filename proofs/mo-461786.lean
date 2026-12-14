import OMAStatements.S_mo_461786

-- Problem: Autocovariance of harmonic oscillator in fluid (Langevin Equation)
-- Upstream: formal-conjectures statements/mo-461786.lean:0 (declaration OMA.S_mo_461786.main)
-- Credit: @Youssef000299 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Matrix Matrix.Norms.Frobenius
open MeasureTheory OMA.S_mo_461786

private theorem prop_add (A : Mat) (a b : ℝ) :
    propagation A (a + b) = propagation A a * propagation A b := by
  unfold propagation
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left a).smul_right b)

private theorem prop_zero (A : Mat) : propagation A 0 = 1 := by
  simp [propagation]

private theorem prop_deriv (A : Mat) (t : ℝ) :
    HasDerivAt (propagation A) (propagation A t * A) t :=
  hasDerivAt_exp_smul_const A t

private theorem prop_deriv' (A : Mat) (t : ℝ) :
    HasDerivAt (propagation A) (A * propagation A t) t :=
  hasDerivAt_exp_smul_const' A t

private theorem prop_cont (A : Mat) : Continuous (propagation A) :=
  continuous_iff_continuousAt.2 fun t => (prop_deriv A t).continuousAt

private theorem integral_mul_right (f : ℝ → Mat) (hf : Continuous f) (c : Mat) (a b : ℝ) :
    (∫ u in a..b, f u * c) = (∫ u in a..b, f u) * c := by
  have := ((ContinuousLinearMap.mul ℝ Mat).flip c).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) a b)
  simpa using this

private theorem part1 (A B : Mat) (s t : ℝ) :
    crossNoise A B s t =
      (∫ u in (0 : ℝ)..s, propagation A u * B * propagation Aᵀ u) * propagation Aᵀ (t-s) := by
  let f : ℝ → Mat := fun u => propagation A u * B * propagation Aᵀ (u + (t - s))
  have hf : Continuous fun u => propagation A u * B * propagation Aᵀ u :=
    ((prop_cont A).mul continuous_const).mul (prop_cont Aᵀ)
  have h1 : crossNoise A B s t = ∫ u in (0 : ℝ)..s, f (s - u) := by
    unfold crossNoise
    apply intervalIntegral.integral_congr
    intro u _
    simp only [f]
    congr 2
    ring
  rw [h1, intervalIntegral.integral_comp_sub_left f s, sub_self, sub_zero,
    ← integral_mul_right _ hf]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [f, prop_add, mul_assoc]

private theorem lyapunov (m l k : ℝ) (hm : m ≠ 0) (hl : l ≠ 0) (hk : k ≠ 0) :
    driftMatrix m l k * equilibriumCov m l k + equilibriumCov m l k * (driftMatrix m l k)ᵀ =
      -noiseCov m := by
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [driftMatrix, equilibriumCov, noiseCov] <;>
    field_simp <;> ring

private theorem gramian (A B P : Mat) (h : A * P + P * Aᵀ = -B) (s : ℝ) :
    (∫ u in (0 : ℝ)..s, propagation A u * B * propagation Aᵀ u) =
      P - propagation A s * P * propagation Aᵀ s := by
  have hd (u : ℝ) : HasDerivAt (fun u => -(propagation A u * P * propagation Aᵀ u))
      (propagation A u * B * propagation Aᵀ u) u := by
    have := (((prop_deriv A u).mul_const P).mul (prop_deriv' Aᵀ u)).neg
    have hB : B = -(A * P + P * Aᵀ) := by rw [h, neg_neg]
    refine (this.congr_deriv ?_ :
      HasDerivAt (fun u => -(propagation A u * P * propagation Aᵀ u)) _ u)
    rw [hB]
    noncomm_ring
  have hc : Continuous fun u => propagation A u * B * propagation Aᵀ u :=
    ((prop_cont A).mul continuous_const).mul (prop_cont Aᵀ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable _ _)]
  simp [prop_zero]
  abel

private theorem part3 (r₁ r₂ : ℂ) :
    impulse r₁ r₂ 0 = 0 ∧ impulseVel r₁ r₂ 0 = 1 ∧
      ∀ t : ℂ, HasDerivAt (impulse r₁ r₂) (impulseVel r₁ r₂ t) t ∧
        HasDerivAt (impulseVel r₁ r₂)
          ((r₁+r₂)*impulseVel r₁ r₂ t-(r₁*r₂)*impulse r₁ r₂ t) t := by
  have he (r t : ℂ) : HasDerivAt (fun t => Complex.exp (r * t)) (r * Complex.exp (r * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).cexp
  by_cases h : r₁ = r₂
  · subst h
    have fi : impulse r₁ r₁ = fun t => t * Complex.exp (r₁ * t) := by
      funext t; simp [impulse]
    have fv : impulseVel r₁ r₁ = fun t => (1 + r₁ * t) * Complex.exp (r₁ * t) := by
      funext t; simp [impulseVel]
    refine ⟨by simp [fi], by simp [fv], fun t => ⟨?_, ?_⟩⟩
    · rw [fi, fv]
      exact ((hasDerivAt_id t).mul (he r₁ t)).congr_deriv (by simp; ring)
    · rw [fi, fv]
      exact (((hasDerivAt_id t).const_mul r₁).const_add 1 |>.mul (he r₁ t)).congr_deriv
        (by simp; ring)
  · have hd : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h
    have fi : impulse r₁ r₂ = fun t =>
        (Complex.exp (r₁ * t) - Complex.exp (r₂ * t)) / (r₁ - r₂) := by
      funext t; simp [impulse, h]
    have fv : impulseVel r₁ r₂ = fun t =>
        (r₁ * Complex.exp (r₁ * t) - r₂ * Complex.exp (r₂ * t)) / (r₁ - r₂) := by
      funext t; simp [impulseVel, h]
    refine ⟨by simp [fi], by simp [fv, hd], fun t => ⟨?_, ?_⟩⟩
    · rw [fi, fv]
      exact (((he r₁ t).sub (he r₂ t)).div_const _)
    · rw [fi, fv]
      exact ((((he r₁ t).const_mul r₁).sub ((he r₂ t).const_mul r₂)).div_const _).congr_deriv
        (by field_simp; ring)

theorem OMA.solution : type_of% @OMA.S_mo_461786.main := by
  refine ⟨part1, fun m l k hm hl hk => ?_, part3⟩
  intro A B P
  have hL := lyapunov m l k hm hl hk
  exact ⟨hL, fun s t => by rw [part1, gramian A B P hL]⟩
