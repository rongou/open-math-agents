import OMAStatements.S_mo_404550
import Mathlib

namespace LabS
open OMA.S_mo_404550 Matrix MeasureTheory ProbabilityTheory Filter

/-- The real Gram matrix of a sample. -/
noncomputable def G {m n : ℕ} (a : Fin n → ℝ) (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  X * Matrix.diagonal a * Xᵀ

/-- The determinant of the Gram matrix. -/
noncomputable def D {m n : ℕ} (a : Fin n → ℝ) (X : Matrix (Fin m) (Fin n) ℝ) : ℝ := (G a X).det

/-- The sum of the squares of all entries. -/
noncomputable def q {m n : ℕ} (X : Sample m n) : ℝ := ∑ i : Fin m, ∑ j : Fin n, X i j ^ 2

/-- The damping factor. -/
noncomputable def u {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ) (X : Sample m n) : ℝ :=
  (θ / b) ^ m * D a X * Real.exp (-θ * q X)

/-- The value of a polynomial at a sample. -/
noncomputable def ev {m n : ℕ} (X : Sample m n) (P : Poly m n) : ℝ :=
  MvPolynomial.eval (fun ij : Fin m × Fin n => X ij.1 ij.2) P

/-- The diagonal entry of the cofactor form. -/
noncomputable def cof {m n : ℕ} (a : Fin n → ℝ) (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (Xᵀ * (G a X).adjugate * X) i i

end LabS

namespace LabB
open OMA.S_mo_404550 Matrix MeasureTheory ProbabilityTheory Filter

/-- The tilted monomial is integrable for the standard normal law. -/
theorem integrable1 (k : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-c * x ^ 2)) (gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ => ‖id x‖ ^ k) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (k : ENNReal) (by simp)).integrable_norm_pow'
  refine h1.mono' ?_ ?_
  · exact (by fun_prop :
      Continuous (fun x : ℝ => x ^ k * Real.exp (-c * x ^ 2))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have h0 : 0 ≤ c * x ^ 2 := mul_nonneg hc (sq_nonneg x)
    have he : Real.exp (-c * x ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have he0 : 0 ≤ Real.exp (-c * x ^ 2) := (Real.exp_pos _).le
    rw [norm_mul, norm_pow, Real.norm_of_nonneg he0]
    simp only [id]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg x) k) he

/-- Lebesgue integral of an even monomial against a centred Gaussian weight. -/
theorem leb_even (j : ℕ) (b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, x ^ (2 * j) * Real.exp (-b * x ^ 2) =
      b ^ (-((j : ℝ) + 1 / 2)) *
        ((Nat.doubleFactorial (2 * j - 1) : ℝ) * √Real.pi / 2 ^ j) := by
  have h0 : ∫ x : ℝ, x ^ (2 * j) * Real.exp (-b * x ^ 2) =
      2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * j) * Real.exp (-b * x ^ 2) := by
    have h := integral_comp_abs (f := fun y : ℝ => y ^ (2 * j) * Real.exp (-b * y ^ 2))
    simpa only [pow_mul, sq_abs] using h
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * j) * Real.exp (-b * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((2 * j : ℕ) : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [Real.rpow_natCast, Real.rpow_two]
  have e1 : (((2 * j : ℕ) : ℝ) + 1) / 2 = (j : ℝ) + 1 / 2 := by
    push_cast
    ring
  have e2 : -(((2 * j : ℕ) : ℝ) + 1) / 2 = -((j : ℝ) + 1 / 2) := by
    push_cast
    ring
  rw [h0, h2, integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * j)]) hb, e1, e2, Real.Gamma_nat_add_half]
  ring

/-- Lebesgue integral of an odd monomial against a centred Gaussian weight. -/
theorem leb_odd (j : ℕ) (b : ℝ) :
    ∫ x : ℝ, x ^ (2 * j + 1) * Real.exp (-b * x ^ 2) = 0 := by
  have h : ∫ x : ℝ, (-x) ^ (2 * j + 1) * Real.exp (-b * (-x) ^ 2) =
      ∫ x : ℝ, x ^ (2 * j + 1) * Real.exp (-b * x ^ 2) :=
    integral_neg_eq_self (fun x : ℝ => x ^ (2 * j + 1) * Real.exp (-b * x ^ 2)) volume
  have h2 : ∀ x : ℝ, (-x) ^ (2 * j + 1) * Real.exp (-b * (-x) ^ 2) =
      -(x ^ (2 * j + 1) * Real.exp (-b * x ^ 2)) := by
    intro x
    rw [Odd.neg_pow ⟨j, rfl⟩, neg_sq]
    ring
  simp_rw [h2, integral_neg] at h
  linarith

theorem moment1 :
    ∀ (k : ℕ) (c : ℝ), 0 ≤ c →
      Integrable (fun x : ℝ => x ^ k * Real.exp (-c * x ^ 2)) (gaussianReal 0 1) ∧
        ∫ x, x ^ k * Real.exp (-c * x ^ 2) ∂(gaussianReal 0 1) =
          normalPower k * (1 + 2 * c) ^ (-(((k : ℝ) + 1) / 2)) := by
  intro k c hc
  refine ⟨integrable1 k c hc, ?_⟩
  have hb : (0 : ℝ) < c + 1 / 2 := by linarith
  have hs : (0 : ℝ) < 1 + 2 * c := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • (x ^ k * Real.exp (-c * x ^ 2)) =
      (√(2 * Real.pi))⁻¹ * (x ^ k * Real.exp (-(c + 1 / 2) * x ^ 2)) := by
    intro x
    have h3 : Real.exp (-(c + 1 / 2) * x ^ 2) =
        Real.exp (-x ^ 2 / 2) * Real.exp (-c * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [h3]
    ring
  simp_rw [h1, integral_const_mul]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hnp : normalPower (2 * j) = (Nat.doubleFactorial (2 * j - 1) : ℝ) := by
      rw [normalPower, if_pos (even_two_mul j)]
    have e3 : (((2 * j : ℕ) : ℝ) + 1) / 2 = (j : ℝ) + 1 / 2 := by
      push_cast
      ring
    have e4 : c + 1 / 2 = (1 + 2 * c) / 2 := by ring
    have e5 : (2 : ℝ) ^ (-((j : ℝ) + 1 / 2)) = (2 ^ j * √2)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast,
        ← Real.sqrt_eq_rpow]
    have ht : (√2 : ℝ) ≠ 0 := by positivity
    have hp : √Real.pi ≠ 0 := by positivity
    rw [leb_even j _ hb, hnp, e3, e4, Real.div_rpow hs.le (by norm_num), e5,
      Real.sqrt_mul (by norm_num)]
    field_simp
  · have hnp : normalPower (2 * j + 1) = 0 := by
      rw [normalPower, if_neg (Nat.not_even_two_mul_add_one j)]
    rw [leb_odd, hnp]
    simp

end LabB

namespace LabC
open OMA.S_mo_404550 Matrix MeasureTheory ProbabilityTheory Filter

/-- The integrand attached to one monomial is a product of functions of single entries. -/
theorem mono_pointwise (m n : ℕ) (f : Fin m × Fin n →₀ ℕ) (c : ℝ) (X : Sample m n) :
    (∏ ij : Fin m × Fin n, X ij.1 ij.2 ^ f ij) * Real.exp (-c * LabS.q X) =
      ∏ i : Fin m, ∏ j : Fin n, (X i j ^ f (i, j) * Real.exp (-c * X i j ^ 2)) := by
  unfold LabS.q
  rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- Integrability and value of the integral for one monomial. -/
theorem mono_integral
    (hB : ∀ (k : ℕ) (c : ℝ), 0 ≤ c →
          Integrable (fun x : ℝ => x ^ k * Real.exp (-c * x ^ 2)) (gaussianReal 0 1) ∧
            ∫ x, x ^ k * Real.exp (-c * x ^ 2) ∂(gaussianReal 0 1) =
              normalPower k * (1 + 2 * c) ^ (-(((k : ℝ) + 1) / 2)))
    (m n : ℕ) (f : Fin m × Fin n →₀ ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun X : Sample m n =>
        ∏ i : Fin m, ∏ j : Fin n, (X i j ^ f (i, j) * Real.exp (-c * X i j ^ 2)))
        (matrixGaussian m n) ∧
      ∫ X : Sample m n, ∏ i : Fin m, ∏ j : Fin n, (X i j ^ f (i, j) * Real.exp (-c * X i j ^ 2))
          ∂(matrixGaussian m n) =
        ∏ i : Fin m, ∏ j : Fin n,
          (normalPower (f (i, j)) * (1 + 2 * c) ^ (-((((f (i, j) : ℕ) : ℝ) + 1) / 2))) := by
  unfold matrixGaussian
  constructor
  · exact Integrable.fintype_prod
      (f := fun (i : Fin m) (r : Fin n → ℝ) =>
        ∏ j : Fin n, (r j ^ f (i, j) * Real.exp (-c * r j ^ 2)))
      (fun i => Integrable.fintype_prod
        (f := fun (j : Fin n) (x : ℝ) => x ^ f (i, j) * Real.exp (-c * x ^ 2))
        (fun j => (hB (f (i, j)) c hc).1))
  · rw [integral_fintype_prod_eq_prod
      (fun (i : Fin m) (r : Fin n → ℝ) => ∏ j : Fin n, (r j ^ f (i, j) * Real.exp (-c * r j ^ 2)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [integral_fintype_prod_eq_prod
      (fun (j : Fin n) (x : ℝ) => x ^ f (i, j) * Real.exp (-c * x ^ 2))]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (hB (f (i, j)) c hc).2

/-- The product of the one-dimensional values, collected. -/
theorem mono_value (m n : ℕ) (f : Fin m × Fin n →₀ ℕ) (d : ℕ)
    (hd : ∑ ij : Fin m × Fin n, f ij = d) (c : ℝ) (hc : 0 ≤ c) :
    ∏ i : Fin m, ∏ j : Fin n,
        (normalPower (f (i, j)) * (1 + 2 * c) ^ (-((((f (i, j) : ℕ) : ℝ) + 1) / 2))) =
      (∏ ij : Fin m × Fin n, normalPower (f ij)) *
        (1 + 2 * c) ^ (-((((m * n : ℕ) : ℝ) + (d : ℝ)) / 2)) := by
  have hpos : (0 : ℝ) < 1 + 2 * c := by linarith
  have h1 : ∏ i : Fin m, ∏ j : Fin n,
        (normalPower (f (i, j)) * (1 + 2 * c) ^ (-((((f (i, j) : ℕ) : ℝ) + 1) / 2))) =
      ∏ ij : Fin m × Fin n,
        (normalPower (f ij) * (1 + 2 * c) ^ (-((((f ij : ℕ) : ℝ) + 1) / 2))) := by
    rw [Fintype.prod_prod_type]
  have h2 : ∑ ij : Fin m × Fin n, (((f ij : ℕ) : ℝ) + 1) = (d : ℝ) + ((m * n : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, ← hd]
    simp
  have hs : ∑ ij : Fin m × Fin n, (-((((f ij : ℕ) : ℝ) + 1) / 2)) =
      -((((m * n : ℕ) : ℝ) + (d : ℝ)) / 2) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, h2]
    ring
  rw [h1, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hpos, hs]

theorem poly_moment
    (hB : ∀ (k : ℕ) (c : ℝ), 0 ≤ c →
          Integrable (fun x : ℝ => x ^ k * Real.exp (-c * x ^ 2)) (gaussianReal 0 1) ∧
            ∫ x, x ^ k * Real.exp (-c * x ^ 2) ∂(gaussianReal 0 1) =
              normalPower k * (1 + 2 * c) ^ (-(((k : ℝ) + 1) / 2))) :
    ∀ (m n : ℕ) (P : Poly m n) (d : ℕ), MvPolynomial.IsHomogeneous P d → ∀ c : ℝ, 0 ≤ c →
      Integrable (fun X : Sample m n => LabS.ev X P * Real.exp (-c * LabS.q X)) (matrixGaussian m n) ∧
        ∫ X : Sample m n, LabS.ev X P * Real.exp (-c * LabS.q X) ∂(matrixGaussian m n) =
          normalMoment P * (1 + 2 * c) ^ (-((((m * n : ℕ) : ℝ) + (d : ℝ)) / 2)) := by
  intro m n P d hP c hc
  have hfun : (fun X : Sample m n => LabS.ev X P * Real.exp (-c * LabS.q X)) =
      fun X : Sample m n => ∑ f ∈ P.support, P.coeff f *
        ∏ i : Fin m, ∏ j : Fin n, (X i j ^ f (i, j) * Real.exp (-c * X i j ^ 2)) := by
    funext X
    unfold LabS.ev
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_assoc, mono_pointwise]
  have hint : ∀ f ∈ P.support, Integrable (fun X : Sample m n => P.coeff f *
      ∏ i : Fin m, ∏ j : Fin n, (X i j ^ f (i, j) * Real.exp (-c * X i j ^ 2)))
      (matrixGaussian m n) :=
    fun f _ => ((mono_integral hB m n f c hc).1).const_mul _
  rw [hfun]
  constructor
  · exact integrable_finsetSum _ hint
  · rw [integral_finsetSum _ hint]
    unfold normalMoment
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hd : ∑ ij : Fin m × Fin n, f ij = d := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
      exact (hP.degree_eq_sum_deg_support hf).symm
    rw [integral_const_mul, (mono_integral hB m n f c hc).2, mono_value m n f d hd c hc, mul_assoc]

end LabC

namespace LabD
open OMA.S_mo_404550 Matrix MeasureTheory ProbabilityTheory Filter

/-- Evaluating the polynomial sample matrix entrywise at a real sample gives the sample. -/
theorem sample_map {m n : ℕ} (X : Sample m n) :
    (polynomialSample m n).map (MvPolynomial.eval (fun ij : Fin m × Fin n => X ij.1 ij.2)) =
      (Matrix.of X : Matrix (Fin m) (Fin n) ℝ) := by
  ext k l
  simp [polynomialSample]

/-- Evaluating the polynomial Gram matrix entrywise gives the real Gram matrix. -/
theorem gram_map {m n : ℕ} (a : Fin n → ℝ) (X : Sample m n) :
    (gram m a).map (MvPolynomial.eval (fun ij : Fin m × Fin n => X ij.1 ij.2)) =
      LabS.G a (Matrix.of X) := by
  have hd : (Matrix.diagonal (fun j : Fin n => (MvPolynomial.C (a j) : Poly m n))).map
      (MvPolynomial.eval (fun ij : Fin m × Fin n => X ij.1 ij.2)) = Matrix.diagonal a := by
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext j
    simp
  simp only [OMA.S_mo_404550.gram, LabS.G]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, sample_map, hd]

theorem ev_det :
    ∀ (m n : ℕ) (a : Fin n → ℝ) (X : Sample m n),
      LabS.ev X ((gram m a).det) = LabS.D a X := by
  intro m n a X
  show MvPolynomial.eval (fun ij : Fin m × Fin n => X ij.1 ij.2) ((gram m a).det) =
    (LabS.G a (Matrix.of X)).det
  rw [RingHom.map_det, RingHom.mapMatrix_apply, gram_map]

theorem ev_cof :
    ∀ (m n : ℕ) (a : Fin n → ℝ) (i : Fin n) (X : Sample m n),
      LabS.ev X (cofactorEntry m a i) = LabS.cof a X i := by
  intro m n a i X
  have hA : ((gram m a).adjugate).map
      (MvPolynomial.eval (fun ij : Fin m × Fin n => X ij.1 ij.2)) =
        (LabS.G a (Matrix.of X)).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, gram_map]
  have key : ((polynomialSample m n)ᵀ * (gram m a).adjugate * polynomialSample m n).map
      (MvPolynomial.eval (fun ij : Fin m × Fin n => X ij.1 ij.2)) =
        (Matrix.of X : Matrix (Fin m) (Fin n) ℝ)ᵀ * (LabS.G a (Matrix.of X)).adjugate *
          (Matrix.of X : Matrix (Fin m) (Fin n) ℝ) := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, sample_map, hA]
  exact congrFun (congrFun key i) i

/-- Every entry of the polynomial Gram matrix is homogeneous of degree two. -/
theorem gram_entry_hom {m n : ℕ} (a : Fin n → ℝ) (i j : Fin m) :
    MvPolynomial.IsHomogeneous (gram m a i j) 2 := by
  have h : gram m a i j = ∑ k : Fin n,
      (MvPolynomial.X (i, k) * MvPolynomial.C (a k)) * MvPolynomial.X (j, k) := by
    simp only [OMA.S_mo_404550.gram]
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal]
    rfl
  rw [h]
  apply MvPolynomial.IsHomogeneous.sum
  intro k _
  exact ((MvPolynomial.isHomogeneous_X ℝ (i, k)).mul
    (MvPolynomial.isHomogeneous_C (Fin m × Fin n) (a k))).mul (MvPolynomial.isHomogeneous_X ℝ (j, k))

/-- The determinant of a matrix whose row `i` consists of homogeneous polynomials of degree `d i`
is homogeneous of degree `∑ i, d i`. -/
theorem det_hom {σ : Type} {k : ℕ} (M : Matrix (Fin k) (Fin k) (MvPolynomial σ ℝ)) (d : Fin k → ℕ)
    (h : ∀ i j, MvPolynomial.IsHomogeneous (M i j) (d i)) :
    MvPolynomial.IsHomogeneous M.det (∑ i, d i) := by
  rw [Matrix.det_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro p _
  have h1 : MvPolynomial.IsHomogeneous (∏ i, M (p i) i) (∑ i, d (p i)) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ (fun i _ => h (p i) i)
  rw [Equiv.sum_comp p d] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hs | hs
  · rw [hs, one_smul]
    exact h1
  · rw [hs, Units.neg_smul, one_smul]
    exact h1.neg

theorem hom_det :
    ∀ (m n : ℕ) (a : Fin n → ℝ), MvPolynomial.IsHomogeneous ((gram m a).det) (2 * m) := by
  intro m n a
  have h := det_hom (gram m a) (fun _ => 2) (fun i j => gram_entry_hom a i j)
  have e : (∑ _i : Fin m, 2) = 2 * m := by
    simp [mul_comm]
  rw [e] at h
  exact h

/-- The row degrees of a Gram matrix with one row replaced by a unit row add up to `2 * m - 2`. -/
theorem deg_sum {m : ℕ} (k : Fin m) :
    (∑ r : Fin m, (if r = k then 0 else 2)) + 2 = 2 * m := by
  have h1 : (∑ r : Fin m, (if r = k then (2 : ℕ) else 0)) = 2 := by
    simp
  have h2 : (∑ r : Fin m, ((if r = k then (0 : ℕ) else 2) + (if r = k then (2 : ℕ) else 0))) =
      ∑ _r : Fin m, 2 := by
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> rfl
  rw [Finset.sum_add_distrib, h1] at h2
  rw [h2]
  simp [mul_comm]

/-- Every entry of the adjugate of the polynomial Gram matrix is homogeneous. -/
theorem adj_entry_hom {m n : ℕ} (a : Fin n → ℝ) (l k : Fin m) :
    MvPolynomial.IsHomogeneous ((gram m a).adjugate l k)
      (∑ r : Fin m, (if r = k then 0 else 2)) := by
  rw [Matrix.adjugate_apply]
  refine det_hom _ (fun r => if r = k then 0 else 2) ?_
  intro r c
  rw [Matrix.updateRow_apply]
  by_cases hr : r = k
  · rw [if_pos hr, if_pos hr]
    by_cases hc : c = l
    · rw [hc, Pi.single_eq_same]
      exact MvPolynomial.isHomogeneous_one _ _
    · rw [Pi.single_eq_of_ne hc]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [if_neg hr, if_neg hr]
    exact gram_entry_hom a r c

theorem hom_cof :
    ∀ (m n : ℕ) (a : Fin n → ℝ) (i : Fin n), MvPolynomial.IsHomogeneous (cofactorEntry m a i) (2 * m) := by
  intro m n a i
  have h : cofactorEntry m a i = ∑ k : Fin m,
      (∑ l : Fin m, MvPolynomial.X (l, i) * (gram m a).adjugate l k) * MvPolynomial.X (k, i) := by
    simp only [cofactorEntry, polynomialSample, Matrix.mul_apply, Matrix.transpose_apply]
  rw [h]
  apply MvPolynomial.IsHomogeneous.sum
  intro k _
  have h1 : MvPolynomial.IsHomogeneous
      (∑ l : Fin m, MvPolynomial.X (l, i) * (gram m a).adjugate l k)
      (1 + ∑ r : Fin m, (if r = k then 0 else 2)) := by
    apply MvPolynomial.IsHomogeneous.sum
    intro l _
    exact (MvPolynomial.isHomogeneous_X ℝ (l, i)).mul (adj_entry_hom a l k)
  have h2 := h1.mul (MvPolynomial.isHomogeneous_X ℝ (k, i))
  have e : 1 + (∑ r : Fin m, (if r = k then 0 else 2)) + 1 = 2 * m := by
    have := deg_sum k
    omega
  rw [e] at h2
  exact h2

end LabD

namespace LabF
open OMA.S_mo_404550 Matrix MeasureTheory ProbabilityTheory Filter

/-- For every sample the estimate is the cofactor form times the inverse of the determinant
(with the convention that the inverse of zero is zero). -/
theorem est_eq {m n : ℕ} (a : Fin n → ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    estimate (Matrix.diagonal a) M i i = (LabS.D a M)⁻¹ * LabS.cof a M i := by
  show (Mᵀ * (LabS.G a M)⁻¹ * M) i i = ((LabS.G a M).det)⁻¹ * (Mᵀ * (LabS.G a M).adjugate * M) i i
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]

/-- The Gram matrix is positive semidefinite. -/
theorem G_posSemidef {m n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (M : Matrix (Fin m) (Fin n) ℝ) : (LabS.G a M).PosSemidef := by
  have h1 : (Matrix.diagonal a).PosSemidef := Matrix.PosSemidef.diagonal (fun i => (ha i).le)
  have h2 := h1.mul_mul_conjTranspose_same M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h2
  exact h2

/-- The Gram matrix is symmetric. -/
theorem G_transpose {m n : ℕ} (a : Fin n → ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    (LabS.G a M)ᵀ = LabS.G a M := by
  unfold LabS.G
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Pointwise bounds for the diagonal entries of the estimate, matrix form. -/
theorem est_bounds_aux {m n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    0 ≤ estimate (Matrix.diagonal a) M i i ∧ estimate (Matrix.diagonal a) M i i ≤ 1 / a i := by
  by_cases h : IsUnit (LabS.G a M).det
  · obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin n) (Fin n) ℝ, E = Mᵀ * (LabS.G a M)⁻¹ * M := ⟨_, rfl⟩
    have hEe : estimate (Matrix.diagonal a) M = E := by rw [hE]; rfl
    have hsymm : Eᵀ = E := by
      rw [hE, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, G_transpose, Matrix.mul_assoc]
    have hG : M * Matrix.diagonal a * Mᵀ = LabS.G a M := rfl
    have hidem : E * Matrix.diagonal a * E = E := by
      calc E * Matrix.diagonal a * E
          = Mᵀ * (LabS.G a M)⁻¹ * (M * Matrix.diagonal a * Mᵀ) * (LabS.G a M)⁻¹ * M := by
            rw [hE]; simp only [Matrix.mul_assoc]
        _ = Mᵀ * ((LabS.G a M)⁻¹ * LabS.G a M) * (LabS.G a M)⁻¹ * M := by
            rw [hG]; simp only [Matrix.mul_assoc]
        _ = E := by rw [Matrix.nonsing_inv_mul _ h, Matrix.mul_one, hE]
    have hji : ∀ j, E j i = E i j := by
      intro j
      have h3 := congrFun (congrFun hsymm i) j
      rw [Matrix.transpose_apply] at h3
      exact h3
    have hsum : E i i = ∑ j, a j * (E i j) ^ 2 := by
      calc E i i = (E * Matrix.diagonal a * E) i i := by rw [hidem]
        _ = ∑ j, (E * Matrix.diagonal a) i j * E j i := Matrix.mul_apply
        _ = ∑ j, a j * (E i j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Matrix.mul_diagonal, hji j]
            ring
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ a j * (E i j) ^ 2 :=
      fun j _ => mul_nonneg (ha j).le (sq_nonneg _)
    have h0 : 0 ≤ E i i := by
      rw [hsum]
      exact Finset.sum_nonneg hterm
    have h1 : a i * (E i i) ^ 2 ≤ E i i := by
      have h4 := Finset.single_le_sum hterm (Finset.mem_univ i)
      rw [← hsum] at h4
      exact h4
    rw [hEe]
    refine ⟨h0, ?_⟩
    rw [le_div_iff₀ (ha i)]
    rcases h0.eq_or_lt with h5 | h5
    · rw [← h5]
      simp
    · by_contra hc
      have hc2 := not_le.mp hc
      nlinarith [mul_pos h5 (sub_pos.mpr hc2)]
  · have hz : estimate (Matrix.diagonal a) M = 0 := by
      show Mᵀ * (LabS.G a M)⁻¹ * M = 0
      rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero, Matrix.zero_mul]
    rw [hz]
    exact ⟨le_refl _, by simpa using (ha i).le⟩

/-- The trace of the Gram matrix is at most the bound times the sum of the squares. -/
theorem trace_G_le {m n : ℕ} (a : Fin n → ℝ) (b : ℝ) (hab : ∀ i, a i ≤ b)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (LabS.G a M).trace ≤ b * ∑ k : Fin m, ∑ j : Fin n, M k j ^ 2 := by
  unfold LabS.G Matrix.trace
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  calc M k j * a j * M k j = a j * M k j ^ 2 := by ring
    _ ≤ b * M k j ^ 2 := mul_le_mul_of_nonneg_right (hab j) (sq_nonneg _)

theorem D_nonneg :
    ∀ (m n : ℕ) (a : Fin n → ℝ), (∀ i, 0 < a i) → ∀ X : Sample m n, 0 ≤ LabS.D a X := by
  intro m n a ha X
  exact (G_posSemidef a ha X).det_nonneg

theorem u_le_one :
    ∀ (m n : ℕ), 0 < m → m ≤ n → ∀ (a : Fin n → ℝ) (θ b : ℝ), 0 < θ → (∀ i, 0 < a i ∧ a i ≤ b) →
      ∀ X : Sample m n, LabS.u a θ b X ≤ 1 := by
  intro m n hm hmn a θ b hθ hab X
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hb : 0 < b := lt_of_lt_of_le (hab ⟨0, hn⟩).1 (hab ⟨0, hn⟩).2
  have hc : 0 < θ / b := div_pos hθ hb
  have hpsd : (LabS.G a X).PosSemidef := G_posSemidef a (fun i => (hab i).1) X
  have hH : (LabS.G a X).IsHermitian := hpsd.1
  have hnn : ∀ k, 0 ≤ hH.eigenvalues k := fun k => hpsd.eigenvalues_nonneg k
  have hdet : LabS.D a X = ∏ k, hH.eigenvalues k := by
    unfold LabS.D
    rw [hH.det_eq_prod_eigenvalues]
    simp
  have htr : (LabS.G a X).trace = ∑ k, hH.eigenvalues k := by
    rw [hH.trace_eq_sum_eigenvalues]
    simp
  have htrq : (LabS.G a X).trace ≤ b * LabS.q X := trace_G_le a b (fun i => (hab i).2) X
  have hstep1 : Real.exp (-θ * LabS.q X) ≤ Real.exp (-(θ / b) * (LabS.G a X).trace) := by
    apply Real.exp_le_exp.mpr
    have h1 : (θ / b) * (LabS.G a X).trace ≤ (θ / b) * (b * LabS.q X) :=
      mul_le_mul_of_nonneg_left htrq hc.le
    have h2 : (θ / b) * (b * LabS.q X) = θ * LabS.q X := by
      field_simp
    linarith
  have hDnn : 0 ≤ LabS.D a X := hpsd.det_nonneg
  have e1 : (θ / b) ^ m * ∏ k, hH.eigenvalues k = ∏ k : Fin m, ((θ / b) * hH.eigenvalues k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e2 : Real.exp (-(θ / b) * ∑ k, hH.eigenvalues k)
      = ∏ k : Fin m, Real.exp (-((θ / b) * hH.eigenvalues k)) := by
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hprod : (θ / b) ^ m * LabS.D a X * Real.exp (-(θ / b) * (LabS.G a X).trace)
      = ∏ k : Fin m, ((θ / b) * hH.eigenvalues k * Real.exp (-((θ / b) * hH.eigenvalues k))) := by
    rw [hdet, htr, e1, e2, ← Finset.prod_mul_distrib]
  have hfac : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-t) ≤ 1 := by
    intro t _
    have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  unfold LabS.u
  calc (θ / b) ^ m * LabS.D a X * Real.exp (-θ * LabS.q X)
      ≤ (θ / b) ^ m * LabS.D a X * Real.exp (-(θ / b) * (LabS.G a X).trace) :=
        mul_le_mul_of_nonneg_left hstep1 (mul_nonneg (pow_nonneg hc.le _) hDnn)
    _ = ∏ k : Fin m, ((θ / b) * hH.eigenvalues k * Real.exp (-((θ / b) * hH.eigenvalues k))) :=
        hprod
    _ ≤ 1 := Finset.prod_le_one
        (fun k _ => mul_nonneg (mul_nonneg hc.le (hnn k)) (Real.exp_pos _).le)
        (fun k _ => hfac _ (mul_nonneg hc.le (hnn k)))

theorem est_bounds :
    ∀ (m n : ℕ) (a : Fin n → ℝ), (∀ i, 0 < a i) → ∀ (X : Sample m n) (i : Fin n),
      0 ≤ estimate (Matrix.diagonal a) X i i ∧ estimate (Matrix.diagonal a) X i i ≤ 1 / a i := by
  intro m n a ha X i
  exact est_bounds_aux a ha X i

theorem est_mul_D :
    ∀ (m n : ℕ) (a : Fin n → ℝ) (X : Sample m n) (i : Fin n), LabS.D a X ≠ 0 →
      LabS.cof a X i = estimate (Matrix.diagonal a) X i i * LabS.D a X := by
  intro m n a X i h
  rw [est_eq a X i, mul_comm, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem est_meas :
    ∀ (m n : ℕ) (a : Fin n → ℝ) (i : Fin n),
      Measurable (fun X : Sample m n => estimate (Matrix.diagonal a) X i i) := by
  intro m n a i
  have hid : Continuous (fun X : Sample m n => (X : Matrix (Fin m) (Fin n) ℝ)) := continuous_id
  have hG : Continuous (fun X : Sample m n => LabS.G a X) := by
    unfold LabS.G
    exact (hid.matrix_mul continuous_const).matrix_mul hid.matrix_transpose
  have hD : Continuous (fun X : Sample m n => LabS.D a X) := hG.matrix_det
  have hcof : Continuous (fun X : Sample m n => LabS.cof a X i) := by
    unfold LabS.cof
    exact ((hid.matrix_transpose.matrix_mul hG.matrix_adjugate).matrix_mul hid).matrix_elem i i
  have heq : (fun X : Sample m n => estimate (Matrix.diagonal a) X i i)
      = fun X : Sample m n => (LabS.D a X)⁻¹ * LabS.cof a X i := by
    funext X
    exact est_eq a X i
  rw [heq]
  exact hD.measurable.inv.mul hcof.measurable

end LabF

namespace LabE
open OMA.S_mo_404550 Matrix MeasureTheory ProbabilityTheory Filter

/-- Evaluation at a point with a first coordinate split off. -/
theorem eval_cons_eq {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) (y : ℝ) :
    MvPolynomial.eval (Fin.cons y s : Fin (n + 1) → ℝ) P =
      MvPolynomial.eval s (Polynomial.eval (MvPolynomial.C y) (MvPolynomial.finSuccEquiv ℝ n P)) := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map, ← Polynomial.eval₂_hom,
    MvPolynomial.eval_C]

/-- The zero set of a nonzero polynomial is null for a product of measures without atoms
(variables indexed by `Fin n`). -/
theorem zero_null_fin : ∀ (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)] (P : MvPolynomial (Fin n) ℝ), P ≠ 0 →
    Measure.pi μ {x : Fin n → ℝ | MvPolynomial.eval x P = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro μ _ _ P hP
    have hE : {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      apply hP
      rw [MvPolynomial.eq_C_of_isEmpty P] at hx ⊢
      rw [MvPolynomial.eval_C] at hx
      rw [hx, map_zero]
    rw [hE, measure_empty]
  | succ n ih =>
    intro μ _ _ P hP
    have hQ0 : MvPolynomial.finSuccEquiv ℝ n P ≠ 0 := by
      intro h
      exact hP ((MvPolynomial.finSuccEquiv ℝ n).injective (by rw [h, map_zero]))
    have hB : (μ 0) {y : ℝ | Polynomial.eval (MvPolynomial.C y)
        (MvPolynomial.finSuccEquiv ℝ n P) = 0} = 0 := by
      apply Set.Finite.measure_zero
      exact Set.Finite.preimage (Set.injOn_of_injective (MvPolynomial.C_injective (Fin n) ℝ))
        (Polynomial.finite_setOfPred_isRoot hQ0)
    have hSm : MeasurableSet {x : Fin (n + 1) → ℝ | MvPolynomial.eval x P = 0} :=
      (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).measurableSet
    have mp := MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove μ 0)
    rw [← mp.measure_preimage_equiv]
    apply Measure.measure_prod_null_of_ae_null (MeasurableEquiv.measurable _ hSm)
    filter_upwards [compl_mem_ae_iff.2 hB] with y hy
    have hslice : Prod.mk y ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹'
          {x : Fin (n + 1) → ℝ | MvPolynomial.eval x P = 0}) =
        {s : Fin n → ℝ | MvPolynomial.eval s (Polynomial.eval (MvPolynomial.C y)
          (MvPolynomial.finSuccEquiv ℝ n P)) = 0} := by
      ext s
      have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (y, s) =
          (Fin.cons y s : Fin (n + 1) → ℝ) := Fin.insertNth_zero' y s
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [h1, eval_cons_eq]
    change (Measure.pi fun j => μ (Fin.succAbove 0 j)) (Prod.mk y ⁻¹' _) = 0
    rw [hslice]
    exact ih _ _ hy

/-- The zero set of a nonzero polynomial is null for a product of measures without atoms. -/
theorem zero_null {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)] (P : MvPolynomial ι ℝ) (hP : P ≠ 0) :
    Measure.pi μ {x : ι → ℝ | MvPolynomial.eval x P = 0} = 0 := by
  classical
  have mp := measurePreserving_piCongrLeft (α := fun _ : ι => ℝ) μ (Fintype.equivFin ι).symm
  rw [← mp.measure_preimage_equiv]
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) (Fintype.equivFin ι).symm) ⁻¹'
      {x : ι → ℝ | MvPolynomial.eval x P = 0} =
      {g : Fin (Fintype.card ι) → ℝ |
        MvPolynomial.eval g (MvPolynomial.rename (Fintype.equivFin ι) P) = 0} := by
    ext g
    have h1 : (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) (Fintype.equivFin ι).symm) g =
        g ∘ (Fintype.equivFin ι) := by
      funext i
      have h2 := MeasurableEquiv.piCongrLeft_apply_apply (Fintype.equivFin ι).symm
        (β := fun _ : ι => ℝ) g (Fintype.equivFin ι i)
      simpa using h2
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.eval_rename, h1]
  rw [hpre]
  exact zero_null_fin _ _ _ (fun h => hP (MvPolynomial.rename_injective _
    (Fintype.equivFin ι).injective (by rw [h, map_zero])))

/-- The matrix Gaussian measure, read on the product index set, is a single product measure. -/
theorem map_uncurry (m n : ℕ) :
    Measure.map (fun (X : Sample m n) (ij : Fin m × Fin n) => X ij.1 ij.2) (matrixGaussian m n) =
      Measure.pi (fun _ : Fin m × Fin n => gaussianReal 0 1) := by
  have hc : Measurable (fun (X : Sample m n) (ij : Fin m × Fin n) => X ij.1 ij.2) :=
    measurable_pi_iff.2 fun ij => (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hc (MeasurableSet.univ_pi hs)]
  have hpre : (fun (X : Sample m n) (ij : Fin m × Fin n) => X ij.1 ij.2) ⁻¹' (Set.pi Set.univ s) =
      Set.pi Set.univ (fun i : Fin m => Set.pi Set.univ (fun j : Fin n => s (i, j))) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Prod.forall]
  rw [hpre, matrixGaussian, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- The Gram determinant as a polynomial in the entries. -/
noncomputable def Pd (m n : ℕ) (a : Fin n → ℝ) : MvPolynomial (Fin m × Fin n) ℝ :=
  ((Matrix.of fun (i : Fin m) (j : Fin n) =>
      (MvPolynomial.X (i, j) : MvPolynomial (Fin m × Fin n) ℝ)) *
    Matrix.diagonal (fun j : Fin n => (MvPolynomial.C (a j) : MvPolynomial (Fin m × Fin n) ℝ)) *
    (Matrix.of fun (i : Fin m) (j : Fin n) =>
      (MvPolynomial.X (i, j) : MvPolynomial (Fin m × Fin n) ℝ))ᵀ).det

theorem eval_Pd (m n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    MvPolynomial.eval (fun ij : Fin m × Fin n => X ij.1 ij.2) (Pd m n a) = LabS.D a X := by
  unfold Pd LabS.D LabS.G
  rw [RingHom.map_det]
  congr 1
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
    Matrix.diagonal_map (map_zero _)]
  have h1 : (Matrix.of fun (i : Fin m) (j : Fin n) =>
      (MvPolynomial.X (i, j) : MvPolynomial (Fin m × Fin n) ℝ)).map
      (MvPolynomial.eval (fun ij : Fin m × Fin n => X ij.1 ij.2)) = X := by
    ext i j
    simp
  rw [h1]
  simp

theorem exists_D_ne (m n : ℕ) (hmn : m ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ X : Matrix (Fin m) (Fin n) ℝ, LabS.D a X ≠ 0 := by
  refine ⟨Matrix.of fun i j => if Fin.castLE hmn i = j then 1 else 0, ?_⟩
  have hG : LabS.G a (Matrix.of fun (i : Fin m) (j : Fin n) =>
      if Fin.castLE hmn i = j then (1 : ℝ) else 0) =
      Matrix.diagonal (fun i : Fin m => a (Fin.castLE hmn i)) := by
    ext i k
    simp only [LabS.G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.castLE hmn i)]
    · by_cases h : i = k
      · subst h
        simp
      · have h' : Fin.castLE hmn k ≠ Fin.castLE hmn i :=
          fun e => h ((Fin.castLE_injective hmn e).symm)
        simp [h, h']
    · intro j _ hj
      have h3 : Fin.castLE hmn i ≠ j := fun e => hj e.symm
      simp [h3]
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold LabS.D
  rw [hG, Matrix.det_diagonal]
  exact (Finset.prod_pos fun i _ => ha _).ne'

theorem null :
    ∀ (m n : ℕ), 0 < m → m ≤ n → ∀ a : Fin n → ℝ, (∀ i, 0 < a i) →
      (matrixGaussian m n) {X : Sample m n | LabS.D a X = 0} = 0 := by
  intro m n _ hmn a ha
  have hc : Measurable (fun (X : Sample m n) (ij : Fin m × Fin n) => X ij.1 ij.2) :=
    measurable_pi_iff.2 fun ij => (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  have hP : Pd m n a ≠ 0 := by
    obtain ⟨X0, hX0⟩ := exists_D_ne m n hmn a ha
    intro h
    apply hX0
    rw [← eval_Pd, h, map_zero]
  have hSm : MeasurableSet {x : Fin m × Fin n → ℝ | MvPolynomial.eval x (Pd m n a) = 0} :=
    (isClosed_eq (MvPolynomial.continuous_eval (Pd m n a)) continuous_const).measurableSet
  have hset : {X : Sample m n | LabS.D a X = 0} =
      (fun (X : Sample m n) (ij : Fin m × Fin n) => X ij.1 ij.2) ⁻¹'
        {x : Fin m × Fin n → ℝ | MvPolynomial.eval x (Pd m n a) = 0} := by
    ext X
    have h := eval_Pd m n a X
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun hX => h.trans hX, fun hX => h.symm.trans hX⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [hset, ← Measure.map_apply hc hSm, map_uncurry]
  exact zero_null _ _ hP

end LabE

namespace LabG
open OMA.S_mo_404550 Matrix MeasureTheory ProbabilityTheory Filter

/-- The sign vector: minus one at the index `i`, plus one elsewhere. -/
noncomputable def sgn {n : ℕ} (i : Fin n) (l : Fin n) : ℝ := if l = i then -1 else 1

/-- The sample with column `i` negated. -/
noncomputable def flip {m n : ℕ} (i : Fin n) (X : Sample m n) : Sample m n :=
  fun k l => X k l * sgn i l

theorem flip_eq {m n : ℕ} (i : Fin n) (X : Matrix (Fin m) (Fin n) ℝ) :
    (flip i X : Matrix (Fin m) (Fin n) ℝ) = X * Matrix.diagonal (sgn i) := by
  ext k l
  rw [Matrix.mul_diagonal]
  rfl

theorem sgn_mul_sgn {n : ℕ} (i l : Fin n) : sgn i l * sgn i l = 1 := by
  unfold sgn
  split_ifs <;> norm_num

theorem flip_involutive {m n : ℕ} (i : Fin n) : Function.Involutive (flip (m := m) i) := by
  intro X
  funext k l
  show X k l * sgn i l * sgn i l = X k l
  rw [mul_assoc, sgn_mul_sgn, mul_one]

theorem mp_coord {n : ℕ} (i l : Fin n) :
    MeasurePreserving (fun x : ℝ => x * sgn i l) (gaussianReal 0 1) (gaussianReal 0 1) := by
  by_cases h : l = i
  · have e : (fun x : ℝ => x * sgn i l) = fun x => -x := by
      funext x
      simp [sgn, h]
    rw [e]
    refine ⟨measurable_neg, ?_⟩
    rw [gaussianReal_map_neg]
    simp
  · have e : (fun x : ℝ => x * sgn i l) = id := by
      funext x
      simp [sgn, h]
    rw [e]
    exact MeasurePreserving.id _

theorem mp_flip (m : ℕ) {n : ℕ} (i : Fin n) :
    MeasurePreserving (flip (m := m) i) (matrixGaussian m n) (matrixGaussian m n) := by
  unfold matrixGaussian
  exact measurePreserving_pi _ _ (fun _ => measurePreserving_pi _ _ (fun l => mp_coord i l))

theorem est_flip {m n : ℕ} (a : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    estimate (Matrix.diagonal a) (X * Matrix.diagonal (sgn i)) i j =
      - estimate (Matrix.diagonal a) X i j := by
  have hs : Matrix.diagonal (sgn i) * Matrix.diagonal a * Matrix.diagonal (sgn i) =
      Matrix.diagonal a := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext l
    rw [mul_comm (sgn i l) (a l), mul_assoc, sgn_mul_sgn, mul_one]
  have hG : (X * Matrix.diagonal (sgn i)) * Matrix.diagonal a * (X * Matrix.diagonal (sgn i))ᵀ =
      X * Matrix.diagonal a * Xᵀ := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    have e : X * Matrix.diagonal (sgn i) * Matrix.diagonal a * (Matrix.diagonal (sgn i) * Xᵀ) =
        X * (Matrix.diagonal (sgn i) * Matrix.diagonal a * Matrix.diagonal (sgn i)) * Xᵀ := by
      simp only [Matrix.mul_assoc]
    rw [e, hs]
  unfold estimate
  rw [hG, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have e2 : Matrix.diagonal (sgn i) * Xᵀ * (X * Matrix.diagonal a * Xᵀ)⁻¹ *
      (X * Matrix.diagonal (sgn i)) =
      Matrix.diagonal (sgn i) * (Xᵀ * (X * Matrix.diagonal a * Xᵀ)⁻¹ * X) *
        Matrix.diagonal (sgn i) := by
    simp only [Matrix.mul_assoc]
  rw [e2, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h1 : sgn i i = -1 := by simp [sgn]
  have h2 : sgn i j = 1 := by simp [sgn, hij.symm]
  rw [h1, h2]
  ring

theorem offdiag :
    ∀ (m n : ℕ) (a : Fin n → ℝ) (i j : Fin n), i ≠ j → meanEntry m a i j = 0 := by
  intro m n a i j hij
  have hmp : MeasurePreserving (flip (m := m) i) (matrixGaussian m n) (matrixGaussian m n) :=
    mp_flip m i
  have hemb : MeasurableEmbedding (flip (m := m) (n := n) i) :=
    (MeasurableEquiv.ofInvolutive _ (flip_involutive i) hmp.measurable).measurableEmbedding
  have h2 : ∀ X : Sample m n, estimate (Matrix.diagonal a) (flip i X) i j =
      - estimate (Matrix.diagonal a) X i j := by
    intro X
    exact (congrArg (fun Y : Matrix (Fin m) (Fin n) ℝ => estimate (Matrix.diagonal a) Y i j)
      (flip_eq i X)).trans (est_flip a i j hij X)
  have h3 : ∫ X : Sample m n, estimate (Matrix.diagonal a) X i j ∂matrixGaussian m n =
      - ∫ X : Sample m n, estimate (Matrix.diagonal a) X i j ∂matrixGaussian m n := by
    calc ∫ X : Sample m n, estimate (Matrix.diagonal a) X i j ∂matrixGaussian m n
        = ∫ X : Sample m n, estimate (Matrix.diagonal a) (flip i X) i j ∂matrixGaussian m n :=
          (hmp.integral_comp hemb
            (fun X : Sample m n => estimate (Matrix.diagonal a) X i j)).symm
      _ = ∫ X : Sample m n, - estimate (Matrix.diagonal a) X i j ∂matrixGaussian m n := by
          simp only [h2]
      _ = - ∫ X : Sample m n, estimate (Matrix.diagonal a) X i j ∂matrixGaussian m n :=
          integral_neg _
  unfold meanEntry
  linarith

end LabG

namespace LabA
open OMA.S_mo_404550 Matrix MeasureTheory ProbabilityTheory Filter

theorem prob (m n : ℕ) : IsProbabilityMeasure (matrixGaussian m n) := by
  unfold matrixGaussian
  exact Measure.pi.instIsProbabilityMeasure _

theorem alg_aux (N A S : ℝ) : N / (A * S) = A⁻¹ * (N * S⁻¹) := by
  rw [div_eq_mul_inv, mul_inv]
  ring

theorem binom1 (x : ℝ) (K : ℕ) :
    (1 - x) ^ (K + 1) =
      ∑ l ∈ Finset.range (K + 2), (-1 : ℝ) ^ l * ((K + 1).choose l : ℝ) * x ^ l := by
  have h := add_pow (-x) 1 (K + 1)
  have e : (1 - x) = -x + 1 := by ring
  rw [e, h]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [neg_pow, one_pow]
  ring

theorem binom2 (x : ℝ) (K : ℕ) :
    1 - (1 - x) ^ (K + 1) =
      ∑ l ∈ Finset.range (K + 1), (-1 : ℝ) ^ l * ((K + 1).choose (l + 1) : ℝ) * x ^ (l + 1) := by
  have h := binom1 x K
  rw [show K + 2 = (K + 1) + 1 from rfl, Finset.sum_range_succ'] at h
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  have key : ∑ l ∈ Finset.range (K + 1), (-1 : ℝ) ^ l * ((K + 1).choose (l + 1) : ℝ) * x ^ (l + 1) =
      -(∑ l ∈ Finset.range (K + 1), (-1 : ℝ) ^ (l + 1) * ((K + 1).choose (l + 1) : ℝ) * x ^ (l + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [h, key]
  ring

theorem tilted_eq {m n : ℕ}
    (hC : ∀ (P : Poly m n) (d : ℕ), MvPolynomial.IsHomogeneous P d → ∀ c : ℝ, 0 ≤ c →
          Integrable (fun X : Sample m n => LabS.ev X P * Real.exp (-c * LabS.q X)) (matrixGaussian m n) ∧
            ∫ X : Sample m n, LabS.ev X P * Real.exp (-c * LabS.q X) ∂(matrixGaussian m n) =
              normalMoment P * (1 + 2 * c) ^ (-((((m * n : ℕ) : ℝ) + (d : ℝ)) / 2)))
    (θ b : ℝ) (hθ : 0 < θ) (l : ℕ) (P : Poly m n)
    (hP : MvPolynomial.IsHomogeneous P (2 * m * l)) :
    tilted θ b l P =
      ∫ X : Sample m n, ((θ / b) ^ m) ^ l * (LabS.ev X P * Real.exp (-((l : ℝ) * θ) * LabS.q X))
        ∂(matrixGaussian m n) := by
  have hc : (0 : ℝ) ≤ (l : ℝ) * θ := mul_nonneg (Nat.cast_nonneg l) hθ.le
  have h := (hC P (2 * m * l) hP ((l : ℝ) * θ) hc).2
  rw [integral_const_mul, h]
  unfold tilted
  have hs : (0 : ℝ) ≤ 1 + 2 * (l : ℝ) * θ := by
    have h2 : (0 : ℝ) ≤ 2 * (l : ℝ) * θ :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg l)) hθ.le
    linarith
  have he : -((((m * n : ℕ) : ℝ) + ((2 * m * l : ℕ) : ℝ)) / 2) =
      -(((m * n : ℕ) : ℝ) / 2 + ((m * l : ℕ) : ℝ)) := by
    push_cast
    ring
  have hbase : (1 : ℝ) + 2 * ((l : ℝ) * θ) = 1 + 2 * (l : ℝ) * θ := by ring
  have hA : ((θ / b) ^ m) ^ l = (((b / θ) ^ m) ^ l)⁻¹ := by
    rw [← inv_pow, ← inv_pow, inv_div]
  rw [hbase, he, Real.rpow_neg hs, hA]
  exact alg_aux _ _ _

theorem u_pow {m n : ℕ} (a : Fin n → ℝ)
    (hD1 : ∀ X : Sample m n, LabS.ev X ((gram m a).det) = LabS.D a X)
    (θ b : ℝ) (l : ℕ) (X : Sample m n) :
    (LabS.u a θ b X) ^ l =
      ((θ / b) ^ m) ^ l *
        (LabS.ev X ((gram m a).det ^ l) * Real.exp (-((l : ℝ) * θ) * LabS.q X)) := by
  have h1 : LabS.ev X ((gram m a).det ^ l) = (LabS.D a X) ^ l := by
    have h3 := hD1 X
    unfold LabS.ev at h3 ⊢
    rw [map_pow, h3]
  have h2 : Real.exp (-((l : ℝ) * θ) * LabS.q X) = Real.exp (-θ * LabS.q X) ^ l := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h1, h2]
  unfold LabS.u
  ring

theorem eu_pow {m n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (hD1 : ∀ X : Sample m n, LabS.ev X ((gram m a).det) = LabS.D a X)
    (hD2 : ∀ X : Sample m n, LabS.ev X (cofactorEntry m a i) = LabS.cof a X i)
    (hF4 : ∀ X : Sample m n, LabS.D a X ≠ 0 →
          LabS.cof a X i = estimate (Matrix.diagonal a) X i i * LabS.D a X)
    (θ b : ℝ) (l : ℕ) (X : Sample m n) (hX : LabS.D a X ≠ 0) :
    estimate (Matrix.diagonal a) X i i * (LabS.u a θ b X) ^ (l + 1) =
      ((θ / b) ^ m) ^ (l + 1) *
        (LabS.ev X (cofactorEntry m a i * (gram m a).det ^ l) *
          Real.exp (-(((l + 1 : ℕ) : ℝ) * θ) * LabS.q X)) := by
  have h1 : LabS.ev X (cofactorEntry m a i * (gram m a).det ^ l) =
      LabS.cof a X i * (LabS.D a X) ^ l := by
    have h3 := hD1 X
    have h4 := hD2 X
    unfold LabS.ev at h3 h4 ⊢
    rw [map_mul, map_pow, h3, h4]
  have h2 : Real.exp (-(((l + 1 : ℕ) : ℝ) * θ) * LabS.q X) =
      Real.exp (-θ * LabS.q X) ^ (l + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h1, h2, hF4 X hX]
  unfold LabS.u
  ring

theorem tilted_u {m n : ℕ}
    (hC : ∀ (P : Poly m n) (d : ℕ), MvPolynomial.IsHomogeneous P d → ∀ c : ℝ, 0 ≤ c →
          Integrable (fun X : Sample m n => LabS.ev X P * Real.exp (-c * LabS.q X)) (matrixGaussian m n) ∧
            ∫ X : Sample m n, LabS.ev X P * Real.exp (-c * LabS.q X) ∂(matrixGaussian m n) =
              normalMoment P * (1 + 2 * c) ^ (-((((m * n : ℕ) : ℝ) + (d : ℝ)) / 2)))
    (a : Fin n → ℝ)
    (hD1 : ∀ X : Sample m n, LabS.ev X ((gram m a).det) = LabS.D a X)
    (hD3 : MvPolynomial.IsHomogeneous ((gram m a).det) (2 * m))
    (θ b : ℝ) (hθ : 0 < θ) (l : ℕ) :
    Integrable (fun X : Sample m n => (LabS.u a θ b X) ^ l) (matrixGaussian m n) ∧
      tilted θ b l ((gram m a).det ^ l) =
        ∫ X : Sample m n, (LabS.u a θ b X) ^ l ∂(matrixGaussian m n) := by
  have hP : MvPolynomial.IsHomogeneous ((gram m a).det ^ l) (2 * m * l) := hD3.pow l
  have hc : (0 : ℝ) ≤ (l : ℝ) * θ := mul_nonneg (Nat.cast_nonneg l) hθ.le
  have hfun : (fun X : Sample m n => (LabS.u a θ b X) ^ l) =
      fun X : Sample m n => ((θ / b) ^ m) ^ l *
        (LabS.ev X ((gram m a).det ^ l) * Real.exp (-((l : ℝ) * θ) * LabS.q X)) := by
    funext X
    exact u_pow a hD1 θ b l X
  rw [hfun]
  constructor
  · exact (hC _ _ hP ((l : ℝ) * θ) hc).1.const_mul _
  · exact tilted_eq hC θ b hθ l _ hP

theorem tilted_eu {m n : ℕ}
    (hC : ∀ (P : Poly m n) (d : ℕ), MvPolynomial.IsHomogeneous P d → ∀ c : ℝ, 0 ≤ c →
          Integrable (fun X : Sample m n => LabS.ev X P * Real.exp (-c * LabS.q X)) (matrixGaussian m n) ∧
            ∫ X : Sample m n, LabS.ev X P * Real.exp (-c * LabS.q X) ∂(matrixGaussian m n) =
              normalMoment P * (1 + 2 * c) ^ (-((((m * n : ℕ) : ℝ) + (d : ℝ)) / 2)))
    (a : Fin n → ℝ) (i : Fin n)
    (hD1 : ∀ X : Sample m n, LabS.ev X ((gram m a).det) = LabS.D a X)
    (hD2 : ∀ X : Sample m n, LabS.ev X (cofactorEntry m a i) = LabS.cof a X i)
    (hD3 : MvPolynomial.IsHomogeneous ((gram m a).det) (2 * m))
    (hD4 : MvPolynomial.IsHomogeneous (cofactorEntry m a i) (2 * m))
    (hF4 : ∀ X : Sample m n, LabS.D a X ≠ 0 →
          LabS.cof a X i = estimate (Matrix.diagonal a) X i i * LabS.D a X)
    (θ b : ℝ) (hθ : 0 < θ)
    (hae : ∀ᵐ X : Sample m n ∂(matrixGaussian m n), LabS.D a X ≠ 0) (l : ℕ) :
    Integrable (fun X : Sample m n =>
        estimate (Matrix.diagonal a) X i i * (LabS.u a θ b X) ^ (l + 1)) (matrixGaussian m n) ∧
      tilted θ b (l + 1) (cofactorEntry m a i * (gram m a).det ^ l) =
        ∫ X : Sample m n, estimate (Matrix.diagonal a) X i i * (LabS.u a θ b X) ^ (l + 1)
          ∂(matrixGaussian m n) := by
  have hP : MvPolynomial.IsHomogeneous (cofactorEntry m a i * (gram m a).det ^ l)
      (2 * m * (l + 1)) := by
    have h := hD4.mul (hD3.pow l)
    have e : 2 * m + 2 * m * l = 2 * m * (l + 1) := by ring
    rwa [e] at h
  have hc : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * θ := mul_nonneg (Nat.cast_nonneg (l + 1)) hθ.le
  have hEq : (fun X : Sample m n => ((θ / b) ^ m) ^ (l + 1) *
        (LabS.ev X (cofactorEntry m a i * (gram m a).det ^ l) *
          Real.exp (-(((l + 1 : ℕ) : ℝ) * θ) * LabS.q X))) =ᵐ[matrixGaussian m n]
      (fun X : Sample m n => estimate (Matrix.diagonal a) X i i * (LabS.u a θ b X) ^ (l + 1)) := by
    filter_upwards [hae] with X hX
    exact (eu_pow a i hD1 hD2 hF4 θ b l X hX).symm
  constructor
  · exact ((hC _ _ hP (((l + 1 : ℕ) : ℝ) * θ) hc).1.const_mul _).congr hEq
  · rw [tilted_eq hC θ b hθ (l + 1) _ hP]
    exact integral_congr_ae hEq

theorem errorFactor_eq {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ)
    (hu : ∀ l : ℕ, Integrable (fun X : Sample m n => (LabS.u a θ b X) ^ l) (matrixGaussian m n) ∧
        tilted θ b l ((gram m a).det ^ l) =
          ∫ X : Sample m n, (LabS.u a θ b X) ^ l ∂(matrixGaussian m n))
    (K : ℕ) :
    Integrable (fun X : Sample m n => (1 - LabS.u a θ b X) ^ (K + 1)) (matrixGaussian m n) ∧
      errorFactor m a θ b K =
        ∫ X : Sample m n, (1 - LabS.u a θ b X) ^ (K + 1) ∂(matrixGaussian m n) := by
  have hfun : (fun X : Sample m n => (1 - LabS.u a θ b X) ^ (K + 1)) =
      fun X : Sample m n => ∑ l ∈ Finset.range (K + 2),
        ((-1 : ℝ) ^ l * ((K + 1).choose l : ℝ)) * (LabS.u a θ b X) ^ l := by
    funext X
    exact binom1 _ _
  rw [hfun]
  constructor
  · exact integrable_finsetSum _ (fun l _ => (hu l).1.const_mul _)
  · unfold errorFactor
    rw [integral_finsetSum _ (fun l _ => (hu l).1.const_mul _)]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [integral_const_mul, (hu l).2]

theorem partialEntry_eq {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ) (i : Fin n)
    (he : ∀ l : ℕ, Integrable (fun X : Sample m n =>
          estimate (Matrix.diagonal a) X i i * (LabS.u a θ b X) ^ (l + 1)) (matrixGaussian m n) ∧
        tilted θ b (l + 1) (cofactorEntry m a i * (gram m a).det ^ l) =
          ∫ X : Sample m n, estimate (Matrix.diagonal a) X i i * (LabS.u a θ b X) ^ (l + 1)
            ∂(matrixGaussian m n))
    (K : ℕ) :
    Integrable (fun X : Sample m n =>
        estimate (Matrix.diagonal a) X i i * (1 - (1 - LabS.u a θ b X) ^ (K + 1)))
        (matrixGaussian m n) ∧
      partialEntry m a θ b i K =
        ∫ X : Sample m n, estimate (Matrix.diagonal a) X i i * (1 - (1 - LabS.u a θ b X) ^ (K + 1))
          ∂(matrixGaussian m n) := by
  have hfun : (fun X : Sample m n =>
        estimate (Matrix.diagonal a) X i i * (1 - (1 - LabS.u a θ b X) ^ (K + 1))) =
      fun X : Sample m n => ∑ l ∈ Finset.range (K + 1),
        ((-1 : ℝ) ^ l * ((K + 1).choose (l + 1) : ℝ)) *
          (estimate (Matrix.diagonal a) X i i * (LabS.u a θ b X) ^ (l + 1)) := by
    funext X
    rw [binom2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [hfun]
  constructor
  · exact integrable_finsetSum _ (fun l _ => (he l).1.const_mul _)
  · unfold partialEntry
    rw [integral_finsetSum _ (fun l _ => (he l).1.const_mul _)]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [integral_const_mul, (he l).2]

theorem final
    (hC : ∀ (m n : ℕ) (P : Poly m n) (d : ℕ), MvPolynomial.IsHomogeneous P d → ∀ c : ℝ, 0 ≤ c →
          Integrable (fun X : Sample m n => LabS.ev X P * Real.exp (-c * LabS.q X)) (matrixGaussian m n) ∧
            ∫ X : Sample m n, LabS.ev X P * Real.exp (-c * LabS.q X) ∂(matrixGaussian m n) =
              normalMoment P * (1 + 2 * c) ^ (-((((m * n : ℕ) : ℝ) + (d : ℝ)) / 2)))
    (hD1 : ∀ (m n : ℕ) (a : Fin n → ℝ) (X : Sample m n),
          LabS.ev X ((gram m a).det) = LabS.D a X)
    (hD2 : ∀ (m n : ℕ) (a : Fin n → ℝ) (i : Fin n) (X : Sample m n),
          LabS.ev X (cofactorEntry m a i) = LabS.cof a X i)
    (hD3 : ∀ (m n : ℕ) (a : Fin n → ℝ), MvPolynomial.IsHomogeneous ((gram m a).det) (2 * m))
    (hD4 : ∀ (m n : ℕ) (a : Fin n → ℝ) (i : Fin n), MvPolynomial.IsHomogeneous (cofactorEntry m a i) (2 * m))
    (hF1 : ∀ (m n : ℕ) (a : Fin n → ℝ), (∀ i, 0 < a i) → ∀ X : Sample m n, 0 ≤ LabS.D a X)
    (hF2 : ∀ (m n : ℕ), 0 < m → m ≤ n → ∀ (a : Fin n → ℝ) (θ b : ℝ), 0 < θ → (∀ i, 0 < a i ∧ a i ≤ b) →
          ∀ X : Sample m n, LabS.u a θ b X ≤ 1)
    (hF3 : ∀ (m n : ℕ) (a : Fin n → ℝ), (∀ i, 0 < a i) → ∀ (X : Sample m n) (i : Fin n),
          0 ≤ estimate (Matrix.diagonal a) X i i ∧ estimate (Matrix.diagonal a) X i i ≤ 1 / a i)
    (hF4 : ∀ (m n : ℕ) (a : Fin n → ℝ) (X : Sample m n) (i : Fin n), LabS.D a X ≠ 0 →
          LabS.cof a X i = estimate (Matrix.diagonal a) X i i * LabS.D a X)
    (hF5 : ∀ (m n : ℕ) (a : Fin n → ℝ) (i : Fin n),
          Measurable (fun X : Sample m n => estimate (Matrix.diagonal a) X i i))
    (hN : ∀ (m n : ℕ), 0 < m → m ≤ n → ∀ a : Fin n → ℝ, (∀ i, 0 < a i) →
          (matrixGaussian m n) {X : Sample m n | LabS.D a X = 0} = 0)
    (hG : ∀ (m n : ℕ) (a : Fin n → ℝ) (i j : Fin n), i ≠ j → meanEntry m a i j = 0) :
    type_of% @OMA.S_mo_404550.main := by
  intro m n hm hmn a θ b ht ha
  have hprob := prob m n
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hb : 0 < b := lt_of_lt_of_le (ha ⟨0, hn⟩).1 (ha ⟨0, hn⟩).2
  have hapos : ∀ i, 0 < a i := fun i => (ha i).1
  have hae : ∀ᵐ X : Sample m n ∂(matrixGaussian m n), LabS.D a X ≠ 0 := by
    rw [ae_iff]
    simpa using hN m n hm hmn a hapos
  have hu := fun l : ℕ => tilted_u (hC m n) a (hD1 m n a) (hD3 m n a) θ b ht l
  have hErr := fun K : ℕ => errorFactor_eq a θ b hu K
  have hcpos : 0 < (θ / b) ^ m := pow_pos (div_pos ht hb) m
  have hu0 : ∀ X : Sample m n, 0 ≤ LabS.u a θ b X := by
    intro X
    unfold LabS.u
    exact mul_nonneg (mul_nonneg hcpos.le (hF1 m n a hapos X)) (Real.exp_pos _).le
  have hu1 : ∀ X : Sample m n, LabS.u a θ b X ≤ 1 := hF2 m n hm hmn a θ b ht ha
  refine ⟨hG m n a, ?_, ?_⟩
  · intro i K
    have he := fun l : ℕ => tilted_eu (hC m n) a i (hD1 m n a) (hD2 m n a i) (hD3 m n a)
      (hD4 m n a i) (fun X => hF4 m n a X i) θ b ht hae l
    obtain ⟨hPint, hP⟩ := partialEntry_eq a θ b i he K
    obtain ⟨hEint, hE⟩ := hErr K
    have hmeas : Integrable (fun X : Sample m n => estimate (Matrix.diagonal a) X i i)
        (matrixGaussian m n) := by
      refine Integrable.of_bound (hF5 m n a i).aestronglyMeasurable (1 / a i)
        (ae_of_all _ fun X => ?_)
      have h := hF3 m n a hapos X i
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
    have hRint : Integrable (fun X : Sample m n =>
        estimate (Matrix.diagonal a) X i i * (1 - LabS.u a θ b X) ^ (K + 1))
        (matrixGaussian m n) := by
      refine (hmeas.sub hPint).congr (ae_of_all _ fun X => ?_)
      simp only [Pi.sub_apply]
      ring
    have hdiff : meanEntry m a i i - partialEntry m a θ b i K =
        ∫ X : Sample m n, estimate (Matrix.diagonal a) X i i * (1 - LabS.u a θ b X) ^ (K + 1)
          ∂(matrixGaussian m n) := by
      rw [hP]
      unfold meanEntry
      rw [← integral_sub hmeas hPint]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      simp only []
      ring
    have hlow : 0 ≤ ∫ X : Sample m n,
        estimate (Matrix.diagonal a) X i i * (1 - LabS.u a θ b X) ^ (K + 1)
          ∂(matrixGaussian m n) := by
      refine integral_nonneg (fun X => ?_)
      have h1 := (hF3 m n a hapos X i).1
      have h2 : 0 ≤ 1 - LabS.u a θ b X := by linarith [hu1 X]
      exact mul_nonneg h1 (pow_nonneg h2 _)
    have hup : ∫ X : Sample m n,
        estimate (Matrix.diagonal a) X i i * (1 - LabS.u a θ b X) ^ (K + 1)
          ∂(matrixGaussian m n) ≤ errorFactor m a θ b K / a i := by
      rw [hE, div_eq_inv_mul, ← integral_const_mul]
      refine integral_mono_ae hRint (hEint.const_mul _) (ae_of_all _ fun X => ?_)
      have h1 := (hF3 m n a hapos X i).2
      have h2 : 0 ≤ 1 - LabS.u a θ b X := by linarith [hu1 X]
      have h3 : estimate (Matrix.diagonal a) X i i ≤ (a i)⁻¹ := by rwa [one_div] at h1
      exact mul_le_mul_of_nonneg_right h3 (pow_nonneg h2 _)
    constructor
    · linarith
    · linarith
  · have hfun : errorFactor m a θ b = fun K : ℕ =>
        ∫ X : Sample m n, (1 - LabS.u a θ b X) ^ (K + 1) ∂(matrixGaussian m n) :=
      funext fun K => (hErr K).2
    rw [hfun]
    have hlim : Tendsto (fun K : ℕ =>
        ∫ X : Sample m n, (1 - LabS.u a θ b X) ^ (K + 1) ∂(matrixGaussian m n)) atTop
        (nhds (∫ _X : Sample m n, (0 : ℝ) ∂(matrixGaussian m n))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun K => (hErr K).1.aestronglyMeasurable) (integrable_const _) ?_ ?_
      · intro K
        refine ae_of_all _ fun X => ?_
        have h2 : 0 ≤ 1 - LabS.u a θ b X := by linarith [hu1 X]
        have h3 : 1 - LabS.u a θ b X ≤ 1 := by linarith [hu0 X]
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h2 _)]
        exact pow_le_one₀ h2 h3
      · filter_upwards [hae] with X hX
        have hD : 0 < LabS.D a X := lt_of_le_of_ne (hF1 m n a hapos X) (Ne.symm hX)
        have hpos : 0 < LabS.u a θ b X := by
          unfold LabS.u
          exact mul_pos (mul_pos hcpos hD) (Real.exp_pos _)
        have h2 : 0 ≤ 1 - LabS.u a θ b X := by linarith [hu1 X]
        have h3 : 1 - LabS.u a θ b X < 1 := by linarith
        exact (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one h2 h3)
    rw [integral_zero] at hlim
    exact hlim

end LabA

namespace LabA

/-- The statement: the Gaussian moment formulas, the polynomial identities, the pointwise bounds,
the null set and the sign flip put together. -/
theorem result : type_of% @OMA.S_mo_404550.main :=
  LabA.final (LabC.poly_moment LabB.moment1) LabD.ev_det LabD.ev_cof LabD.hom_det LabD.hom_cof
    LabF.D_nonneg LabF.u_le_one LabF.est_bounds LabF.est_mul_D LabF.est_meas LabE.null LabG.offdiag

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_404550.main := LabA.result
