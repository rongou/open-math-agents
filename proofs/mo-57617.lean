import OMAStatements.S_mo_57617
import Mathlib

namespace LabA

open OMA.S_mo_57617 MeasureTheory

/-- One factor of the eigenangle weight as a product of two complex differences. -/
theorem weight_factor (a b : ℝ) :
    ((2 - 2 * Real.cos (a - b) : ℝ) : ℂ) =
      (Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I)) *
        (Complex.exp (-((b : ℂ) * Complex.I)) - Complex.exp (-((a : ℂ) * Complex.I))) := by
  have h1 : Complex.exp ((b : ℂ) * Complex.I) * Complex.exp (-((b : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (-((a : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h3 : Complex.exp ((b : ℂ) * Complex.I) * Complex.exp (-((a : ℂ) * Complex.I))
      = Complex.exp (-((a : ℂ) - (b : ℂ)) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h4 : Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (-((b : ℂ) * Complex.I))
      = Complex.exp (((a : ℂ) - (b : ℂ)) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hc : (2 : ℂ) * Complex.cos ((a : ℂ) - (b : ℂ))
      = Complex.exp (((a : ℂ) - (b : ℂ)) * Complex.I)
        + Complex.exp (-((a : ℂ) - (b : ℂ)) * Complex.I) := by
    rw [Complex.cos]
    ring
  have hcast : ((2 - 2 * Real.cos (a - b) : ℝ) : ℂ)
      = 2 - 2 * Complex.cos ((a : ℂ) - (b : ℂ)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sub,
      Complex.ofReal_ofNat]
  rw [hcast]
  linear_combination (-1 : ℂ) * hc - h1 - h2 + h3 + h4

/-- The weight is a product of two complex Vandermonde determinants. -/
theorem weight_eq (n : ℕ) (x : Fin n → ℝ) :
    ((eigenangleWeight x : ℝ) : ℂ) =
      Matrix.det (Matrix.vandermonde (fun k => Complex.exp ((x k : ℂ) * Complex.I))) *
      Matrix.det (Matrix.vandermonde (fun k => Complex.exp (-((x k : ℂ) * Complex.I)))) := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
  unfold eigenangleWeight
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.prod_mul_distrib, Complex.ofReal_prod, Finset.filter_lt_eq_Ioi]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  exact weight_factor (x i) (x j)

/-- Leibniz expansion of a Vandermonde determinant. -/
theorem vdm_expand (n : ℕ) (v : Fin n → ℂ) :
    Matrix.det (Matrix.vandermonde v) =
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k, v k ^ ((σ k : Fin n) : ℕ) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]

/-- The one-variable complex factor. -/
noncomputable def hfun (t : ℝ) (a b : ℕ) (y : ℝ) : ℂ :=
  ((Real.exp (-t * y ^ 2) : ℝ) : ℂ) * Complex.exp ((y : ℂ) * Complex.I) ^ a *
    Complex.exp (-((y : ℂ) * Complex.I)) ^ b

/-- The integrand as a double sum over permutations of products of one-variable factors. -/
theorem integrand_expand (n : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    ((Real.exp (-t * squaredDistance x) * eigenangleWeight x : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ k, hfun t (σ k) (τ k) (x k) := by
  have hE : Real.exp (-t * squaredDistance x) = ∏ k, Real.exp (-t * (x k) ^ 2) := by
    unfold squaredDistance
    rw [Finset.mul_sum, Real.exp_sum]
  rw [Complex.ofReal_mul, weight_eq, vdm_expand, vdm_expand, hE, Complex.ofReal_prod,
    Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  unfold hfun
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- Fubini on the box for a product of one-variable functions. -/
theorem box_prod (n : ℕ) (g : Fin n → ℝ → ℂ) :
    ∫ x in angleBox n, ∏ k, g k (x k) =
      ∏ k, ∫ y in Set.Icc (-Real.pi) Real.pi, g k y := by
  unfold angleBox
  rw [volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun k => g k)

/-- The one-variable integral is real and equals the cosine integral. -/
theorem one_var (t : ℝ) (a b : ℕ) :
    ∫ y in Set.Icc (-Real.pi) Real.pi, hfun t a b y =
      ((∫ θ in (-Real.pi)..Real.pi,
        Real.exp (-t * θ ^ 2) * Real.cos (((a : ℝ) - b) * θ) : ℝ) : ℂ) := by
  have hpt : ∀ y : ℝ, hfun t a b y =
      ((Real.exp (-t * y ^ 2) * Real.cos (((a : ℝ) - b) * y) : ℝ) : ℂ) +
      ((Real.exp (-t * y ^ 2) * Real.sin (((a : ℝ) - b) * y) : ℝ) : ℂ) * Complex.I := by
    intro y
    unfold hfun
    have h1 : Complex.exp ((y : ℂ) * Complex.I) ^ a * Complex.exp (-((y : ℂ) * Complex.I)) ^ b
        = Complex.exp (((((a : ℝ) - b) * y : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_assoc, h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hodd : ∫ y in (-Real.pi)..Real.pi,
      Real.exp (-t * y ^ 2) * Real.sin (((a : ℝ) - b) * y) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (fun y : ℝ => Real.exp (-t * y ^ 2) * Real.sin (((a : ℝ) - b) * y))
    simp only [neg_neg, neg_sq, mul_neg, Real.sin_neg] at h
    rw [intervalIntegral.integral_neg] at h
    linarith
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hodd]
  · simp
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _

/-- Double Leibniz sum equals factorial times the determinant. -/
theorem perm_double_sum {R : Type*} [CommRing R] (n : ℕ) (C : Matrix (Fin n) (Fin n) R) :
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) * ∏ k, C (σ k) (τ k) =
      (n.factorial : R) * Matrix.det C := by
  have key : ∀ τ : Equiv.Perm (Fin n),
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) * ∏ k, C (σ k) (τ k)
      = Matrix.det C := by
    intro τ
    have h1 : Matrix.det (C.submatrix id τ) =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ k, C (σ k) (τ k) := by
      rw [Matrix.det_apply']
      simp only [Matrix.submatrix_apply, id_eq]
    have h2 : Matrix.det (C.submatrix id τ) = ((Equiv.Perm.sign τ : ℤ) : R) * Matrix.det C :=
      Matrix.det_permute' τ C
    have h3 : ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    calc ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) * ∏ k, C (σ k) (τ k)
        = ((Equiv.Perm.sign τ : ℤ) : R) *
            ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ k, C (σ k) (τ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          ring
      _ = ((Equiv.Perm.sign τ : ℤ) : R) * (((Equiv.Perm.sign τ : ℤ) : R) * Matrix.det C) := by
          rw [← h1, h2]
      _ = Matrix.det C := by rw [← mul_assoc, h3, one_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun τ _ => key τ)]
  simp [Finset.card_univ, Fintype.card_perm]

/-- The determinant commutes with the cast from real to complex numbers. -/
theorem det_cast (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.det (fun i j => ((M i j : ℝ) : ℂ)) = ((Matrix.det M : ℝ) : ℂ) :=
  (RingHom.map_det Complex.ofRealHom M).symm

/-- The unnormalised real Toeplitz matrix. -/
noncomputable def rmat (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ θ in (-Real.pi)..Real.pi,
    Real.exp (-t * θ ^ 2) * Real.cos (((i.val : ℝ) - j.val) * θ)

theorem term_integrable (n : ℕ) (t : ℝ) (c : ℂ) (a b : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => c * ∏ k, hfun t (a k) (b k) (x k))
      (volume.restrict (angleBox n)) := by
  have hc : Continuous (fun x : Fin n → ℝ => c * ∏ k, hfun t (a k) (b k) (x k)) := by
    unfold hfun
    fun_prop
  have hK : IsCompact (angleBox n) := isCompact_univ_pi (fun _ => isCompact_Icc)
  exact hc.continuousOn.integrableOn_compact hK

/-- The complex form of the box integral. -/
theorem box_integral_complex (n : ℕ) (t : ℝ) :
    ∫ x in angleBox n, ((Real.exp (-t * squaredDistance x) * eigenangleWeight x : ℝ) : ℂ) =
      (n.factorial : ℂ) * ((Matrix.det (rmat n t) : ℝ) : ℂ) := by
  have hint : ∀ σ τ : Equiv.Perm (Fin n), Integrable (fun x : Fin n → ℝ =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ k, hfun t (σ k) (τ k) (x k)) (volume.restrict (angleBox n)) :=
    fun σ τ => term_integrable n t _ _ _
  have hterm : ∀ σ τ : Equiv.Perm (Fin n),
      ∫ x in angleBox n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ k, hfun t (σ k) (τ k) (x k)
      = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ k, ((rmat n t (σ k) (τ k) : ℝ) : ℂ) := by
    intro σ τ
    rw [integral_const_mul, box_prod]
    congr 1
    refine Finset.prod_congr rfl (fun k _ => ?_)
    exact one_var t (σ k) (τ k)
  calc ∫ x in angleBox n, ((Real.exp (-t * squaredDistance x) * eigenangleWeight x : ℝ) : ℂ)
      = ∫ x in angleBox n, ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ k, hfun t (σ k) (τ k) (x k) := by
        simp_rw [integrand_expand]
    _ = ∑ σ : Equiv.Perm (Fin n), ∫ x in angleBox n, ∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ k, hfun t (σ k) (τ k) (x k) :=
        integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hint σ τ))
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ∫ x in angleBox n,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ k, hfun t (σ k) (τ k) (x k) :=
        Finset.sum_congr rfl (fun σ _ => integral_finsetSum _ (fun τ _ => hint σ τ))
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ k, ((rmat n t (σ k) (τ k) : ℝ) : ℂ) :=
        Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => hterm σ τ))
    _ = (n.factorial : ℂ) * Matrix.det (fun i j => ((rmat n t i j : ℝ) : ℂ)) :=
        perm_double_sum n (fun i j => ((rmat n t i j : ℝ) : ℂ))
    _ = (n.factorial : ℂ) * ((Matrix.det (rmat n t) : ℝ) : ℂ) := by
        rw [det_cast]

/-- The real form of the box integral. -/
theorem box_integral_real (n : ℕ) (t : ℝ) :
    ∫ x in angleBox n, Real.exp (-t * squaredDistance x) * eigenangleWeight x =
      (n.factorial : ℝ) * Matrix.det (rmat n t) := by
  have hC := box_integral_complex n t
  have hcast : ∫ x in angleBox n,
      ((Real.exp (-t * squaredDistance x) * eigenangleWeight x : ℝ) : ℂ)
      = ((∫ x in angleBox n,
          Real.exp (-t * squaredDistance x) * eigenangleWeight x : ℝ) : ℂ) :=
    integral_complex_ofReal
  rw [hcast] at hC
  exact_mod_cast hC

/-- The Heine identity: the first conjunct of the statement. -/
theorem heine : ∀ (n : ℕ) (t : ℝ),
    unitaryMean n (fun θ => Real.exp (-t * squaredDistance θ)) = toeplitzLaplace n t := by
  intro n t
  have hT : toeplitzLaplace n t = Matrix.det ((2 * Real.pi)⁻¹ • rmat n t) := by
    unfold toeplitzLaplace
    congr 1
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rfl
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  show (∫ θ in angleBox n, Real.exp (-t * squaredDistance θ) * eigenangleWeight θ) /
      ((2 * Real.pi) ^ n * (n.factorial : ℝ)) = toeplitzLaplace n t
  rw [box_integral_real, hT, Matrix.det_smul, Fintype.card_fin, inv_pow,
    mul_comm ((2 * Real.pi) ^ n) _, mul_div_mul_left _ _ hfac, div_eq_inv_mul]

end LabA

namespace LabB

open OMA.S_mo_57617 MeasureTheory

theorem part4 : ∀ k : ℕ,
    specialOrthogonalTwoMoment k = (Real.sqrt 2 * Real.pi) ^ k / (k + 1 : ℝ) := by
  intro k
  unfold specialOrthogonalTwoMoment
  have h : ∫ θ in (0 : ℝ)..Real.pi, (Real.sqrt 2 * θ) ^ k
      = (Real.sqrt 2) ^ k * (Real.pi ^ (k + 1) / (k + 1)) := by
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
  rw [h]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem part3 : specialUnitaryTwoMoment 1 = Real.pi / Real.sqrt 2 := by
  unfold specialUnitaryTwoMoment
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt
        (fun x : ℝ => Real.sqrt 2 * (x ^ 2 / 4 - x * Real.sin (2 * x) / 4 - Real.cos (2 * x) / 8))
        ((Real.sqrt 2 * x) ^ 1 * Real.sin x ^ 2) x := by
    intro x _
    have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hs : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * x) * 2) x := h2x.sin
    have hc : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * x) * 2) x := h2x.cos
    have hx : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h : HasDerivAt
        (fun x : ℝ => Real.sqrt 2 * (x ^ 2 / 4 - x * Real.sin (2 * x) / 4 - Real.cos (2 * x) / 8))
        (Real.sqrt 2 * ((2 * x) / 4 - (1 * Real.sin (2 * x) + x * (Real.cos (2 * x) * 2)) / 4
          - (-Real.sin (2 * x) * 2) / 8)) x :=
      (((hp.div_const 4).sub ((hx.mul hs).div_const 4)).sub (hc.div_const 8)).const_mul
        (Real.sqrt 2)
    convert h using 1
    rw [Real.cos_two_mul, Real.sin_sq]
    ring
  have hint : IntervalIntegrable (fun x : ℝ => (Real.sqrt 2 * x) ^ 1 * Real.sin x ^ 2)
      volume 0 Real.pi := by
    have hc : Continuous (fun x : ℝ => (Real.sqrt 2 * x) ^ 1 * Real.sin x ^ 2) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have key : Real.pi / Real.sqrt 2 = Real.sqrt 2 * Real.pi / 2 := by
    rw [div_eq_div_iff hs2 (by norm_num)]
    linear_combination (-Real.pi) * h2
  rw [key]
  simp only [Real.sin_two_pi, Real.cos_two_pi, mul_zero, Real.cos_zero, Real.sin_zero]
  field_simp
  ring

theorem continuous_sqDist (n : ℕ) :
    Continuous (fun θ : Fin n → ℝ => squaredDistance θ) := by
  unfold squaredDistance
  fun_prop

theorem continuous_weight (n : ℕ) :
    Continuous (fun θ : Fin n → ℝ => eigenangleWeight θ) := by
  unfold eigenangleWeight
  fun_prop

theorem isCompact_angleBox (n : ℕ) : IsCompact (angleBox n) := by
  unfold angleBox
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

theorem integrableOn_box {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict (angleBox n)) :=
  hf.continuousOn.integrableOn_compact (isCompact_angleBox n)

theorem hasDerivAt_boxIntegral (n m : ℕ) (t0 : ℝ) :
    HasDerivAt
      (fun t : ℝ => ∫ θ in angleBox n,
        (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ) * eigenangleWeight θ)
      (∫ θ in angleBox n,
        (-squaredDistance θ) ^ (m + 1) * Real.exp (-t0 * squaredDistance θ) * eigenangleWeight θ)
      t0 := by
  have hS := continuous_sqDist n
  have hW := continuous_weight n
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (angleBox n))
    (F := fun (t : ℝ) (θ : Fin n → ℝ) =>
      (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ) * eigenangleWeight θ)
    (F' := fun (t : ℝ) (θ : Fin n → ℝ) =>
      (-squaredDistance θ) ^ (m + 1) * Real.exp (-t * squaredDistance θ) * eigenangleWeight θ)
    (bound := fun θ : Fin n → ℝ =>
      |squaredDistance θ| ^ (m + 1) * Real.exp ((|t0| + 1) * |squaredDistance θ|)
        * |eigenangleWeight θ|)
    (x₀ := t0) (s := Metric.ball t0 1) (Metric.ball_mem_nhds t0 one_pos)
    (Filter.Eventually.of_forall (fun t => by
      have hc : Continuous (fun θ : Fin n → ℝ =>
          (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ) * eigenangleWeight θ) := by
        fun_prop
      exact hc.aestronglyMeasurable))
    (integrableOn_box (by fun_prop))
    (by
      have hc : Continuous (fun θ : Fin n → ℝ =>
          (-squaredDistance θ) ^ (m + 1) * Real.exp (-t0 * squaredDistance θ)
            * eigenangleWeight θ) := by
        fun_prop
      exact hc.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun a x hx => by
      have hx' : |x - t0| < 1 := by
        have := Metric.mem_ball.mp hx
        rwa [Real.dist_eq] at this
      have hx1 : |x| ≤ |t0| + 1 := by
        have := abs_sub_abs_le_abs_sub x t0
        linarith
      have hexp : -x * squaredDistance a ≤ (|t0| + 1) * |squaredDistance a| := by
        calc -x * squaredDistance a ≤ |(-x) * squaredDistance a| := le_abs_self _
          _ = |x| * |squaredDistance a| := by rw [abs_mul, abs_neg]
          _ ≤ (|t0| + 1) * |squaredDistance a| :=
            mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
      have hE : Real.exp (-x * squaredDistance a)
          ≤ Real.exp ((|t0| + 1) * |squaredDistance a|) := Real.exp_le_exp.mpr hexp
      show ‖(-squaredDistance a) ^ (m + 1) * Real.exp (-x * squaredDistance a)
          * eigenangleWeight a‖ ≤ |squaredDistance a| ^ (m + 1)
          * Real.exp ((|t0| + 1) * |squaredDistance a|) * |eigenangleWeight a|
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE (pow_nonneg (abs_nonneg _) _)) (abs_nonneg _)))
    (integrableOn_box (by fun_prop))
    (Filter.Eventually.of_forall (fun a x _ => by
      have h1 : HasDerivAt (fun t : ℝ => -t * squaredDistance a) (-squaredDistance a) x := by
        simpa using ((hasDerivAt_id x).neg).mul_const (squaredDistance a)
      have h3 : HasDerivAt
          (fun t : ℝ => (-squaredDistance a) ^ m * Real.exp (-t * squaredDistance a)
            * eigenangleWeight a)
          ((-squaredDistance a) ^ m * (Real.exp (-x * squaredDistance a) * (-squaredDistance a))
            * eigenangleWeight a) x :=
        ((h1.exp).const_mul ((-squaredDistance a) ^ m)).mul_const (eigenangleWeight a)
      have h4 : (-squaredDistance a) ^ m
          * (Real.exp (-x * squaredDistance a) * (-squaredDistance a)) * eigenangleWeight a
          = (-squaredDistance a) ^ (m + 1) * Real.exp (-x * squaredDistance a)
            * eigenangleWeight a := by
        ring
      exact h3.congr_deriv h4))
  exact hmain.2

theorem hasDerivAt_mean (n m : ℕ) (t0 : ℝ) :
    HasDerivAt
      (fun t : ℝ => unitaryMean n
        (fun θ => (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ)))
      (unitaryMean n
        (fun θ => (-squaredDistance θ) ^ (m + 1) * Real.exp (-t0 * squaredDistance θ))) t0 := by
  unfold unitaryMean
  exact (hasDerivAt_boxIntegral n m t0).div_const _

theorem deriv
    (h1 : ∀ (n : ℕ) (t : ℝ),
      unitaryMean n (fun θ => Real.exp (-t * squaredDistance θ)) = toeplitzLaplace n t)
    (n m : ℕ) (t : ℝ) :
    iteratedDeriv m (toeplitzLaplace n) t =
      unitaryMean n (fun θ => (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ)) := by
  have key : ∀ k : ℕ, iteratedDeriv k (toeplitzLaplace n) =
      fun t : ℝ => unitaryMean n
        (fun θ => (-squaredDistance θ) ^ k * Real.exp (-t * squaredDistance θ)) := by
    intro k
    induction k with
    | zero =>
      funext s
      rw [iteratedDeriv_zero, ← h1 n s]
      simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      exact (hasDerivAt_mean n k s).deriv
  rw [key m]

end LabB

namespace LabC

open OMA.S_mo_57617 MeasureTheory Set Filter Topology

noncomputable def phi (s t : ℝ) : ℝ := (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ)

noncomputable def kern (n m : ℕ) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  squaredDistance p.1 ^ m * eigenangleWeight p.1 * phi (squaredDistance p.1) p.2

noncomputable def kernInt (n m : ℕ) (x : Fin n → ℝ) : ℝ :=
  squaredDistance x ^ m * eigenangleWeight x *
    (2 * Real.sqrt Real.pi * Real.sqrt (squaredDistance x))

theorem continuous_S (n : ℕ) : Continuous (squaredDistance : (Fin n → ℝ) → ℝ) := by
  show Continuous (fun θ : Fin n → ℝ => ∑ i : Fin n, (θ i) ^ 2)
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)

theorem continuous_W (n : ℕ) : Continuous (eigenangleWeight : (Fin n → ℝ) → ℝ) := by
  show Continuous (fun θ : Fin n → ℝ => ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
    (2 - 2 * Real.cos (θ i - θ j)))
  exact continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ =>
    continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp ((continuous_apply i).sub (continuous_apply j))))))

theorem S_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ squaredDistance θ := by
  unfold squaredDistance
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem W_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ eigenangleWeight θ := by
  unfold eigenangleWeight
  refine Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => ?_))
  have := Real.cos_le_one (θ i - θ j)
  linarith

theorem isCompact_box (n : ℕ) : IsCompact (angleBox n) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem integrableOn_box {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (angleBox n) :=
  hf.continuousOn.integrableOn_compact (isCompact_box n)

theorem exp_le_one_aux {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : Real.exp (-t * s) ≤ 1 := by
  have h : -t * s ≤ 0 := by nlinarith [mul_nonneg ht hs]
  calc Real.exp (-t * s) ≤ Real.exp 0 := Real.exp_le_exp.mpr h
    _ = 1 := Real.exp_zero

theorem phi_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ phi s t := by
  unfold phi
  have h := exp_le_one_aux hs ht
  exact div_nonneg (by linarith) (Real.rpow_nonneg ht _)

theorem phi_le_small {s t : ℝ} (ht : 0 < t) : phi s t ≤ s * t ^ (-(1 / 2) : ℝ) := by
  unfold phi
  have hpos : (0 : ℝ) < t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  rw [div_le_iff₀ hpos]
  have h1 : t ^ (-(1 / 2) : ℝ) * t ^ (3 / 2 : ℝ) = t := by
    rw [← Real.rpow_add ht]
    norm_num
  have h2 := Real.add_one_le_exp (-t * s)
  calc 1 - Real.exp (-t * s) ≤ t * s := by linarith
    _ = s * t ^ (-(1 / 2) : ℝ) * t ^ (3 / 2 : ℝ) := by rw [mul_assoc, h1]; ring

theorem phi_le_large {s t : ℝ} (ht : 0 < t) : phi s t ≤ t ^ (-(3 / 2) : ℝ) := by
  unfold phi
  rw [Real.rpow_neg ht.le, div_eq_mul_inv]
  have hpos : (0 : ℝ) < (t ^ (3 / 2 : ℝ))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos ht _)
  have h2 : 0 < Real.exp (-t * s) := Real.exp_pos _
  nlinarith [mul_pos h2 hpos]

theorem phi_measurable (s : ℝ) : Measurable (phi s) := by
  show Measurable (fun t : ℝ => (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ))
  exact (measurable_const.sub ((measurable_id.neg.mul measurable_const).exp)).div
    (measurable_id.pow_const _)

theorem phi_integrableOn {s : ℝ} (hs : 0 ≤ s) : IntegrableOn (phi s) (Ioi 0) := by
  have h1 : IntegrableOn (phi s) (Ioc 0 1) := by
    have hg : IntegrableOn (fun t : ℝ => s * t ^ (-(1 / 2) : ℝ)) (Ioc 0 1) := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := -(1 / 2)) (by norm_num)).const_mul s
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h
    refine Integrable.mono' hg (phi_measurable s).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (fun t ht => ?_))
    rw [Real.norm_of_nonneg (phi_nonneg hs ht.1.le)]
    exact phi_le_small ht.1
  have h2 : IntegrableOn (phi s) (Ioi 1) := by
    have hg : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine Integrable.mono' hg (phi_measurable s).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun t ht => ?_))
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [Real.norm_of_nonneg (phi_nonneg hs ht0.le)]
    exact phi_le_large ht0
  have hU : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hU]
  exact h1.union h2

theorem phi_integral_pos {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), phi s t = 2 * Real.sqrt Real.pi * Real.sqrt s := by
  have hu : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * s)) (s * Real.exp (-t * s)) t := by
    intro t _
    have h : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * s))
        (-(Real.exp (-t * s) * (-1 * s))) t :=
      (((hasDerivAt_id' t).neg.mul_const s).exp).const_sub 1
    convert h using 1
    ring
  have hv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -2 * t ^ (-(1 / 2) : ℝ)) (t ^ (-(3 / 2) : ℝ)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h : HasDerivAt (fun y : ℝ => -2 * y ^ (-(1 / 2) : ℝ))
        (-2 * (-(1 / 2) * t ^ ((-(1 / 2) : ℝ) - 1))) t :=
      (Real.hasDerivAt_rpow_const (x := t) (p := -(1 / 2)) (Or.inl ht0.ne')).const_mul (-2)
    have e : t ^ (-(3 / 2) : ℝ) = -2 * (-(1 / 2) * t ^ ((-(1 / 2) : ℝ) - 1)) := by
      rw [show (-(1 / 2) : ℝ) - 1 = -(3 / 2) by norm_num]
      ring
    rw [e]
    exact h
  have huv' : IntegrableOn ((fun t : ℝ => 1 - Real.exp (-t * s)) *
      (fun t : ℝ => t ^ (-(3 / 2) : ℝ))) (Ioi 0) := by
    refine (phi_integrableOn hs.le).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := ht
    show (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ) =
      (1 - Real.exp (-t * s)) * t ^ (-(3 / 2) : ℝ)
    rw [Real.rpow_neg ht0.le, div_eq_mul_inv]
  have hu'v : IntegrableOn ((fun t : ℝ => s * Real.exp (-t * s)) *
      (fun t : ℝ => -2 * t ^ (-(1 / 2) : ℝ))) (Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ =>
        -2 * s * (x ^ (-(1 / 2) : ℝ) * Real.exp (-s * x ^ (1 : ℝ)))) (Ioi 0) :=
      Integrable.const_mul (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2))
        (b := s) (by norm_num) one_pos hs) (-2 * s)
    refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
    show -2 * s * (t ^ (-(1 / 2) : ℝ) * Real.exp (-s * t ^ (1 : ℝ))) =
      s * Real.exp (-t * s) * (-2 * t ^ (-(1 / 2) : ℝ))
    rw [Real.rpow_one, show -s * t = -t * s by ring]
    ring
  have h_zero : Tendsto ((fun t : ℝ => 1 - Real.exp (-t * s)) *
      (fun t : ℝ => -2 * t ^ (-(1 / 2) : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => -2 * s * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const (0 : ℝ) (1 / 2 : ℝ)
        (Or.inr (by norm_num))).tendsto).const_mul (-2 * s)
      rw [Real.zero_rpow (by norm_num), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have hr : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
      have hhalf : t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2) : ℝ) := by
        have h3 := Real.rpow_add ht0 1 (-(1 / 2))
        rw [Real.rpow_one] at h3
        rw [← h3]
        congr 1
        norm_num
      have h2 := Real.add_one_le_exp (-t * s)
      show -2 * s * t ^ (1 / 2 : ℝ) ≤
        (1 - Real.exp (-t * s)) * (-2 * t ^ (-(1 / 2) : ℝ))
      rw [hhalf]
      nlinarith [mul_le_mul_of_nonneg_right
        (show 1 - Real.exp (-t * s) ≤ t * s by linarith) hr.le]
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have hr : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
      have h2 := exp_le_one_aux hs.le ht0.le
      show (1 - Real.exp (-t * s)) * (-2 * t ^ (-(1 / 2) : ℝ)) ≤ 0
      nlinarith [mul_nonneg (show 0 ≤ 1 - Real.exp (-t * s) by linarith) hr.le]
  have h_infty : Tendsto ((fun t : ℝ => 1 - Real.exp (-t * s)) *
      (fun t : ℝ => -2 * t ^ (-(1 / 2) : ℝ))) atTop (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => -2 * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).const_mul (-2)
      rw [mul_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
      have hr : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
      have h2 : 0 < Real.exp (-t * s) := Real.exp_pos _
      show -2 * t ^ (-(1 / 2) : ℝ) ≤
        (1 - Real.exp (-t * s)) * (-2 * t ^ (-(1 / 2) : ℝ))
      nlinarith [mul_pos h2 hr]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
      have hr : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
      have h2 := exp_le_one_aux hs.le ht0.le
      show (1 - Real.exp (-t * s)) * (-2 * t ^ (-(1 / 2) : ℝ)) ≤ 0
      nlinarith [mul_nonneg (show 0 ≤ 1 - Real.exp (-t * s) by linarith) hr.le]
  have key : ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * s)) * t ^ (-(3 / 2) : ℝ) =
      0 - 0 - ∫ t in Ioi (0 : ℝ), s * Real.exp (-t * s) * (-2 * t ^ (-(1 / 2) : ℝ)) :=
    integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  have hG : ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(s * t)) =
      (1 / s) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hs
  have e1 : ∫ t in Ioi (0 : ℝ), phi s t =
      ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * s)) * t ^ (-(3 / 2) : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    show (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ) =
      (1 - Real.exp (-t * s)) * t ^ (-(3 / 2) : ℝ)
    rw [Real.rpow_neg ht0.le, div_eq_mul_inv]
  have e2 : ∫ t in Ioi (0 : ℝ), s * Real.exp (-t * s) * (-2 * t ^ (-(1 / 2) : ℝ)) =
      (-2 * s) * ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(s * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    show s * Real.exp (-t * s) * (-2 * t ^ (-(1 / 2) : ℝ)) =
      -2 * s * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(s * t)))
    rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2) by norm_num, show -(s * t) = -t * s by ring]
    ring
  rw [e1, key, e2, hG, Real.Gamma_one_half_eq]
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  have h3 : (1 / s) ^ (1 / 2 : ℝ) = (Real.sqrt s)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
  have h4 : s * (Real.sqrt s)⁻¹ = Real.sqrt s := by
    rw [mul_inv_eq_iff_eq_mul₀ hsp.ne']
    exact hss.symm
  rw [h3]
  linear_combination (2 * Real.sqrt Real.pi) * h4

theorem phi_integral {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Ioi (0 : ℝ), phi s t = 2 * Real.sqrt Real.pi * Real.sqrt s := by
  rcases hs.eq_or_lt with h | h
  · subst h
    simp [phi]
  · exact phi_integral_pos h

theorem kern_measurable (n m : ℕ) : Measurable (kern n m) := by
  have hS := (continuous_S n).measurable
  have hW := (continuous_W n).measurable
  show Measurable (fun p : (Fin n → ℝ) × ℝ =>
    squaredDistance p.1 ^ m * eigenangleWeight p.1 *
      ((1 - Real.exp (-p.2 * squaredDistance p.1)) / p.2 ^ (3 / 2 : ℝ)))
  exact (((hS.comp measurable_fst).pow_const m).mul (hW.comp measurable_fst)).mul
    ((measurable_const.sub ((measurable_snd.neg.mul (hS.comp measurable_fst)).exp)).div
      (measurable_snd.pow_const _))

theorem kern_slice_integrable (n m : ℕ) (x : Fin n → ℝ) :
    Integrable (fun t : ℝ => kern n m (x, t)) (volume.restrict (Ioi (0 : ℝ))) := by
  show Integrable (fun t : ℝ =>
    squaredDistance x ^ m * eigenangleWeight x * phi (squaredDistance x) t)
    (volume.restrict (Ioi (0 : ℝ)))
  exact Integrable.const_mul (phi_integrableOn (S_nonneg x)) _

theorem kern_slice_integral (n m : ℕ) (x : Fin n → ℝ) :
    ∫ t in Ioi (0 : ℝ), kern n m (x, t) = kernInt n m x := by
  show ∫ t in Ioi (0 : ℝ),
    squaredDistance x ^ m * eigenangleWeight x * phi (squaredDistance x) t = _
  rw [integral_const_mul, phi_integral (S_nonneg x)]
  rfl

theorem kern_slice_norm_integral (n m : ℕ) (x : Fin n → ℝ) :
    ∫ t in Ioi (0 : ℝ), ‖kern n m (x, t)‖ = kernInt n m x := by
  rw [← kern_slice_integral n m x]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := ht
  exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (S_nonneg x) m) (W_nonneg x))
    (phi_nonneg (S_nonneg x) ht0.le))

theorem kernInt_continuous (n m : ℕ) : Continuous (kernInt n m) := by
  show Continuous (fun x : Fin n → ℝ => squaredDistance x ^ m * eigenangleWeight x *
    (2 * Real.sqrt Real.pi * Real.sqrt (squaredDistance x)))
  exact (((continuous_S n).pow m).mul (continuous_W n)).mul
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_S n)))

theorem kern_integrable (n m : ℕ) :
    Integrable (kern n m)
      (((volume : Measure (Fin n → ℝ)).restrict (angleBox n)).prod
        ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff (kern_measurable n m).aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun x => kern_slice_integrable n m x), ?_⟩
  have h : (fun x : Fin n → ℝ => ∫ t in Ioi (0 : ℝ), ‖kern n m (x, t)‖) = kernInt n m :=
    funext (fun x => kern_slice_norm_integral n m x)
  rw [h]
  exact integrableOn_box (kernInt_continuous n m)

theorem odd_formula
    (hD : ∀ (n m : ℕ) (t : ℝ),
      iteratedDeriv m (toeplitzLaplace n) t =
        unitaryMean n (fun θ => (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ)))
    (n m : ℕ) (t : ℝ) :
    oddMomentIntegrand n m t =
      (∫ x in angleBox n, kern n m (x, t)) / ((2 * Real.pi) ^ n * (n.factorial : ℝ)) := by
  have hint : ∀ τ : ℝ, IntegrableOn (fun θ : Fin n → ℝ =>
      (-squaredDistance θ) ^ m * Real.exp (-τ * squaredDistance θ) * eigenangleWeight θ)
      (angleBox n) := by
    intro τ
    exact integrableOn_box ((((continuous_S n).neg.pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_S n)))).mul (continuous_W n))
  have key : (∫ x in angleBox n, kern n m (x, t)) =
      (-1 : ℝ) ^ m * ((∫ θ in angleBox n, (-squaredDistance θ) ^ m *
          Real.exp (-0 * squaredDistance θ) * eigenangleWeight θ) -
        (∫ θ in angleBox n, (-squaredDistance θ) ^ m *
          Real.exp (-t * squaredDistance θ) * eigenangleWeight θ)) / t ^ (3 / 2 : ℝ) := by
    rw [← integral_sub (hint 0) (hint t), mul_div_assoc, ← integral_div, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall (fun θ => ?_))
    show squaredDistance θ ^ m * eigenangleWeight θ *
        ((1 - Real.exp (-t * squaredDistance θ)) / t ^ (3 / 2 : ℝ)) =
      (-1 : ℝ) ^ m * (((-squaredDistance θ) ^ m * Real.exp (-0 * squaredDistance θ) *
          eigenangleWeight θ -
        (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ) * eigenangleWeight θ) /
          t ^ (3 / 2 : ℝ))
    have h1 : ((-1 : ℝ)) ^ m * (-1) ^ m = 1 := by
      rw [← mul_pow]
      norm_num
    have h0 : Real.exp (-0 * squaredDistance θ) = 1 := by simp
    rw [h0, neg_pow (squaredDistance θ) m]
    linear_combination (-(squaredDistance θ ^ m * eigenangleWeight θ *
      (1 - Real.exp (-t * squaredDistance θ)) / t ^ (3 / 2 : ℝ))) * h1
  simp only [oddMomentIntegrand, hD, unitaryMean]
  rw [key]
  ring

theorem part2
    (hD : ∀ (n m : ℕ) (t : ℝ),
      iteratedDeriv m (toeplitzLaplace n) t =
        unitaryMean n (fun θ => (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ))) :
    ∀ n m : ℕ, IntegrableOn (oddMomentIntegrand n m) (Set.Ioi 0) ∧
      unitaryMean n (fun θ => (Real.sqrt (squaredDistance θ)) ^ (2 * m + 1)) =
        (∫ t in Set.Ioi (0 : ℝ), oddMomentIntegrand n m t) / (2 * Real.sqrt Real.pi) := by
  intro n m
  have hodd : oddMomentIntegrand n m = fun t : ℝ =>
      (∫ x in angleBox n, kern n m (x, t)) / ((2 * Real.pi) ^ n * (n.factorial : ℝ)) :=
    funext (fun t => odd_formula hD n m t)
  have hfi := kern_integrable n m
  have hI1 : IntegrableOn (oddMomentIntegrand n m) (Ioi 0) := by
    rw [hodd]
    exact (hfi.integral_prod_right).div_const _
  refine ⟨hI1, ?_⟩
  have hswap : ∫ t in Ioi (0 : ℝ), ∫ x in angleBox n, kern n m (x, t) =
      ∫ x in angleBox n, ∫ t in Ioi (0 : ℝ), kern n m (x, t) :=
    (integral_integral_swap (f := fun (x : Fin n → ℝ) (t : ℝ) => kern n m (x, t)) hfi).symm
  have hpt : ∀ x : Fin n → ℝ, kernInt n m x =
      (2 * Real.sqrt Real.pi) *
        (Real.sqrt (squaredDistance x) ^ (2 * m + 1) * eigenangleWeight x) := by
    intro x
    have h : Real.sqrt (squaredDistance x) ^ (2 * m + 1) =
        squaredDistance x ^ m * Real.sqrt (squaredDistance x) := by
      rw [pow_succ, pow_mul, Real.sq_sqrt (S_nonneg x)]
    rw [h]
    unfold kernInt
    ring
  have hval : ∫ t in Ioi (0 : ℝ), oddMomentIntegrand n m t =
      (2 * Real.sqrt Real.pi *
        ∫ x in angleBox n, Real.sqrt (squaredDistance x) ^ (2 * m + 1) * eigenangleWeight x) /
        ((2 * Real.pi) ^ n * (n.factorial : ℝ)) := by
    calc ∫ t in Ioi (0 : ℝ), oddMomentIntegrand n m t
        = ∫ t in Ioi (0 : ℝ), (∫ x in angleBox n, kern n m (x, t)) /
            ((2 * Real.pi) ^ n * (n.factorial : ℝ)) := by rw [hodd]
      _ = (∫ t in Ioi (0 : ℝ), ∫ x in angleBox n, kern n m (x, t)) /
            ((2 * Real.pi) ^ n * (n.factorial : ℝ)) := integral_div _ _
      _ = (∫ x in angleBox n, ∫ t in Ioi (0 : ℝ), kern n m (x, t)) /
            ((2 * Real.pi) ^ n * (n.factorial : ℝ)) := by rw [hswap]
      _ = (∫ x in angleBox n, (2 * Real.sqrt Real.pi) *
            (Real.sqrt (squaredDistance x) ^ (2 * m + 1) * eigenangleWeight x)) /
            ((2 * Real.pi) ^ n * (n.factorial : ℝ)) := by
          simp only [kern_slice_integral, hpt]
      _ = _ := by rw [integral_const_mul]
  have hpi : (2 * Real.sqrt Real.pi) ≠ 0 := by positivity
  rw [hval, div_right_comm, mul_div_cancel_left₀ _ hpi]
  rfl

end LabC

namespace LabA
open OMA.S_mo_57617

/-- The four parts: the determinant identity, the odd moments obtained from the derivative formula,
and the two explicit one-variable integrals. -/
theorem result : type_of% @OMA.S_mo_57617.main :=
  ⟨heine, LabC.part2 (LabB.deriv heine), LabB.part3, LabB.part4⟩

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_57617.main := LabA.result
