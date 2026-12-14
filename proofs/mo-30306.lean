import OMAStatements.S_mo_30306
import Mathlib

-- Problem: mo-30306
-- Upstream: https://mathoverflow.net/questions/30306
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_30306

open OMA.S_mo_30306

lemma normSq_ne_zero {n : ℕ} {b : Fin n → ℝ} (hb : b ≠ 0) :
    normSq b ≠ 0 := by
  intro h
  apply hb
  funext i
  have h' : (∑ j : Fin n, b j * b j) = 0 := h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (b j))).mp h' i (Finset.mem_univ i)
  simpa using mul_self_eq_zero.mp hi

lemma dot_path {n : ℕ} (a b q : Fin n → ℝ) (t : ℝ) :
    dot a (fun i => q i + t * b i) = dot a q + t * dot a b := by
  simp only [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma dot_comm {n : ℕ} (a b : Fin n → ℝ) : dot a b = dot b a := by
  simp only [dot]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma phase_path {n : ℕ} (a b q : Fin n → ℝ) (hb : b ≠ 0) (t : ℝ) :
    chirpPhase a b (fun i => q i + t * b i) = chirpPhase a b q + t * dot a q + t ^ 2 * (dot a b / 2) := by
  have h := normSq_ne_zero hb
  unfold chirpPhase
  rw [dot_path, dot_path]
  change (dot a q + t * dot a b) * (dot b q + t * normSq b) / normSq b -
    dot a b * (dot b q + t * normSq b) ^ 2 / (2 * (normSq b) ^ 2) = _
  field_simp
  ring

lemma derivative_exp_quadratic (u v w : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (((u + t * v + t ^ 2 * w : ℝ) : ℂ) * Complex.I))
      (Complex.exp ((u : ℂ) * Complex.I) * ((v : ℂ) * Complex.I)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => u + t * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add u
  have hz : HasDerivAt (fun t : ℝ => t ^ 2 * w) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const w
  simpa using ((hd.add hz).ofReal_comp.mul_const Complex.I).cexp

lemma exp_cancel (u : ℝ) :
    Complex.exp ((-u : ℝ) * Complex.I) * Complex.exp ((u : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero]

lemma part1 (n : ℕ) (a b : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) (q : Fin n → ℝ)
    (hb : b ≠ 0)
    (hψ : DifferentiableAt ℝ (fun t : ℝ => ψ (fun i => q i + t * b i)) 0) :
    chirpUnitaryInv a b (chirpUnitary a b ψ) q = ψ q ∧
    chirpUnitary a b (chirpUnitaryInv a b ψ) q = ψ q ∧
    ‖chirpUnitary a b ψ q‖ = ‖ψ q‖ ∧
    phiOp a b ψ q = chirpUnitaryInv a b (dirMom b (chirpUnitary a b ψ)) q := by
  have hc := exp_cancel (chirpPhase a b q)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold chirpUnitaryInv chirpUnitary
    rw [← mul_assoc, hc, one_mul]
  · unfold chirpUnitaryInv chirpUnitary
    rw [← mul_assoc, mul_comm (Complex.exp ((chirpPhase a b q : ℂ) * Complex.I)), hc, one_mul]
  · simp [chirpUnitary, Complex.norm_exp_ofReal_mul_I]
  · have hd := derivative_exp_quadratic (chirpPhase a b q) (dot a q) (dot a b / 2)
    have hp := hd.mul hψ.hasDerivAt
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hp
    have hder : HasDerivAt (fun t : ℝ => chirpUnitary a b ψ (fun i => q i + t * b i))
        (Complex.exp ((chirpPhase a b q : ℂ) * Complex.I) * ((dot a q : ℂ) * Complex.I) *
          ψ q + Complex.exp ((chirpPhase a b q : ℂ) * Complex.I) *
            deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0) 0 := by
      have he : (fun t : ℝ => chirpUnitary a b ψ (fun i => q i + t * b i)) =
          (fun t : ℝ => Complex.exp (((chirpPhase a b q + t * dot a q +
            t ^ 2 * (dot a b / 2) : ℝ) : ℂ) * Complex.I)) *
            (fun t : ℝ => ψ (fun i => q i + t * b i)) := by
        funext t
        simp only [chirpUnitary, phase_path a b q hb, Pi.mul_apply]
      rw [he]
      exact hp
    unfold phiOp chirpUnitaryInv dirMom
    rw [hder.deriv]
    have hI := Complex.I_mul_I
    linear_combination
      (Complex.I * ((dot a q : ℂ) * Complex.I * ψ q +
        deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0)) * hc +
      ((dot a q : ℂ) * ψ q) * hI

lemma part2 (n : ℕ) (a b k q : Fin n → ℝ) (hb : b ≠ 0) :
    ‖eigenFn a b k q‖ = 1 ∧
    phiOp a b (eigenFn a b k) q = ((dot b k : ℝ) : ℂ) * eigenFn a b k q := by
  refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩
  have hd := derivative_exp_quadratic (dot k q - chirpPhase a b q) (dot k b - dot a q) (-(dot a b / 2))
  have hder : HasDerivAt (fun t : ℝ => eigenFn a b k (fun i => q i + t * b i))
      (eigenFn a b k q * (((dot k b - dot a q : ℝ) : ℂ) * Complex.I)) 0 := by
    have he : (fun t : ℝ => eigenFn a b k (fun i => q i + t * b i)) =
        (fun t : ℝ => Complex.exp (((dot k q - chirpPhase a b q +
          t * (dot k b - dot a q) + t ^ 2 * (-(dot a b / 2)) : ℝ) : ℂ) * Complex.I)) := by
      funext t
      unfold eigenFn
      rw [dot_path, phase_path a b q hb]
      congr 2
      push_cast
      ring
    rw [he]
    exact hd
  unfold phiOp dirMom
  rw [hder.deriv, dot_comm b k]
  push_cast
  linear_combination -((dot k b : ℂ) - (dot a q : ℂ)) * eigenFn a b k q * Complex.I_mul_I

lemma part3 (n : ℕ) (v : Fin n → ℝ) (x y : ℝ) (ψ₁ ψ₂ : (Fin n → ℝ) → ℂ) (k : Fin n → ℝ)
    (p₁ p₂ : ℝ → ℝ) :
    specProj v x (specProj v y ψ₁) k = specProj v (min x y) ψ₁ k ∧
    starRingEnd ℂ (ψ₁ k) * specProj v x ψ₂ k =
      starRingEnd ℂ (specProj v x ψ₁ k) * ψ₂ k ∧
    ‖Complex.exp (((p₁ (dot v k) : ℝ) : ℂ) * Complex.I) * ψ₁ k‖ = ‖ψ₁ k‖ ∧
    Complex.exp ((((p₁ (dot v k) + p₂ (dot v k)) : ℝ) : ℂ) * Complex.I) * ψ₁ k =
      Complex.exp (((p₁ (dot v k) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((p₂ (dot v k) : ℝ) : ℂ) * Complex.I) * ψ₁ k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hx : dot v k < x <;> by_cases hy : dot v k < y <;> simp [specProj, hx, hy]
  · by_cases hx : dot v k < x <;> simp [specProj, hx]
  · simp [Complex.norm_exp_ofReal_mul_I]
  · push_cast
    rw [add_mul, Complex.exp_add, mul_assoc]

open MeasureTheory in
lemma part4 (R : ℝ) (ψ₁ ψ₂ : ℝ → ℂ) (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂) :
    (∀ x : ℝ, HasDerivAt (spectralCDF R ψ₁ ψ₂) (starRingEnd ℂ (ψ₁ x) * ψ₂ x) x) ∧
    (∫ t in (-R)..R, ((t : ℝ) : ℂ) * (starRingEnd ℂ (ψ₁ t) * ψ₂ t)) =
      ((R : ℝ) : ℂ) * spectralCDF R ψ₁ ψ₂ R - ∫ x in (-R)..R, spectralCDF R ψ₁ ψ₂ x := by
  have hc : Continuous (fun t => starRingEnd ℂ (ψ₁ t) * ψ₂ t) := by fun_prop
  have hd (x : ℝ) : HasDerivAt (spectralCDF R ψ₁ ψ₂) (starRingEnd ℂ (ψ₁ x) * ψ₂ x) x := by
    apply intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ⟨hd, ?_⟩
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -R) (b := R) (u := fun t : ℝ => (t : ℂ)) (u' := fun _ => (1 : ℂ))
    (v := spectralCDF R ψ₁ ψ₂)
    (v' := fun t => starRingEnd ℂ (ψ₁ t) * ψ₂ t)
    (fun x _ => by simpa using (hasDerivAt_id x).ofReal_comp)
    (fun x _ => hd x) (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  simpa [spectralCDF] using h

end OMA.Aux_mo_30306

theorem OMA.solution : type_of% @OMA.S_mo_30306.main := by
  exact ⟨OMA.Aux_mo_30306.part1, OMA.Aux_mo_30306.part2,
    OMA.Aux_mo_30306.part3, OMA.Aux_mo_30306.part4⟩
