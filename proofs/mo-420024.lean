import OMAStatements.S_mo_420024
import Mathlib

open OMA.S_mo_420024

private lemma pd_eq {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} {g' : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin N)} (j : Fin N) (h : HasFDerivAt g g' y) :
    pd j g y = g' (EuclideanSpace.single j 1) := by
  unfold pd; rw [h.fderiv]

private lemma rw_fun {N : ℕ} (r γ : ℝ) (j : Fin N) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ r *
        ∑ i, ((if i = j then 1 else 0) + γ * (y i * y j / ‖y‖ ^ 2)) * pd i φ y) =
      fun y => (‖y‖ ^ 2) ^ (r / 2) * pd j φ y +
        γ * (y j * ((‖y‖ ^ 2) ^ (r / 2) * (‖y‖ ^ 2)⁻¹) * ∑ i, y i * pd i φ y) := by
  funext y
  have h : ‖y‖ ^ r = (‖y‖ ^ 2) ^ (r / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
  rw [h]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem OMA.solution : type_of% @OMA.S_mo_420024.main := by
  intro N γ hγ φ x hx hφ
  set r : ℝ := (N - 1 : ℝ) / (γ + 1) - N + 1 with hr
  have hD : ∀ i, HasFDerivAt (pd i φ) (fderiv ℝ (pd i φ) x) x := fun i => by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x := hφ.fderiv_right (by norm_num)
    have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x :=
      (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
    exact h2.hasFDerivAt
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hq0 : ‖x‖ ^ 2 ≠ 0 := by have := norm_ne_zero_iff.2 hx; positivity
  have hP := hq.rpow_const (p := r / 2) (Or.inl hq0)
  have hc : ∀ i : Fin N, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hS : HasFDerivAt (fun y => ∑ i, y i * pd i φ y)
      (∑ i, ((x i) • fderiv ℝ (pd i φ) x + pd i φ x • EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
    HasFDerivAt.fun_sum fun i _ => (hc i).mul (hD i)
  have hF : ∀ j, HasFDerivAt (fun y => (‖y‖ ^ 2) ^ (r / 2) * pd j φ y +
        γ * (y j * ((‖y‖ ^ 2) ^ (r / 2) * (‖y‖ ^ 2)⁻¹) * ∑ i, y i * pd i φ y)) _ x := fun j =>
    (hP.mul (hD j)).add (((hc j).mul (hP.mul ((hasDerivAt_inv hq0).comp_hasFDerivAt x hq))).mul hS |>.const_mul γ)
  simp_rw [rw_fun r γ _ φ]
  rw [Finset.sum_congr rfl fun j _ => pd_eq j (hF j)]
  simp [EuclideanSpace.inner_single_right]
  have hPr : ‖x‖ ^ r = (‖x‖ ^ 2) ^ (r / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
  have hsub : (‖x‖ ^ 2) ^ (r / 2 - 1) = (‖x‖ ^ 2) ^ (r / 2) * (‖x‖ ^ 2)⁻¹ := by
    rw [Real.rpow_sub_one hq0, div_eq_mul_inv]
  have hfd : ∀ i j, fderiv ℝ (pd i φ) x (EuclideanSpace.single j 1) = pd j (pd i φ) x :=
    fun _ _ => rfl
  have hsq : ∑ j, x j * x j = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun j _ => (sq _).symm
  have hH : ∑ i, ∑ j, x i * x j / ‖x‖ ^ 2 * pd i (pd j φ) x =
      (‖x‖ ^ 2)⁻¹ * ∑ i, x i * ∑ j, x j * pd i (pd j φ) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_eq_mul_inv]; ring
  simp only [hfd, hsub, hPr, hH, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  set q := ‖x‖ ^ 2 with hq_def
  set P := q ^ (r / 2)
  set S := ∑ i, x i * pd i φ x
  have hγ1 : γ + 1 ≠ 0 := fun h => hγ (by linarith)
  set T := ∑ j, x j * ∑ i, x i * pd j (pd i φ) x
  have h0 : ∑ j, P * pd j (pd j φ) x = P * ∑ j, pd j (pd j φ) x := (Finset.mul_sum _ _ _).symm
  have h1 : ∑ j, pd j φ x * (r / 2 * (P * q⁻¹) * (2 * x j)) = r * (P * q⁻¹) * S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, γ * (x j * (P * q⁻¹) * ((∑ i, x i * pd j (pd i φ) x) + pd j φ x)) =
      γ * (P * q⁻¹) * T + γ * (P * q⁻¹) * S := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ j, -(γ * (S * (x j * (P * ((q ^ 2)⁻¹ * (2 * x j)))))) =
      -(2 * γ * S * P * (q ^ 2)⁻¹) * ∑ j, x j * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : ∑ j, γ * (S * (x j * (q⁻¹ * (r / 2 * (P * q⁻¹) * (2 * x j))))) =
      γ * S * q⁻¹ * r * P * q⁻¹ * ∑ j, x j * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h5 : ∑ _j : Fin N, γ * (S * (P * q⁻¹)) = N * (γ * (S * (P * q⁻¹))) := by
    simp
  rw [h0, h1, h2, h3, h4, h5, hsq]
  have hq1 : q ≠ 0 := hq0
  field_simp
  rw [hr]
  field_simp
  ring
