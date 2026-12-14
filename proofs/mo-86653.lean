import OMAStatements.S_mo_86653

namespace OMA.P_mo_86653

open MeasureTheory WithLp Filter Topology Set Matrix
open scoped RealInnerProductSpace ENNReal NNReal Pointwise
open OMA.S_mo_86653

/-! ### Section 1: Rotations on `E3` and `S2` -/

private lemma q0 (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ϑ.1 * ϑ.1ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp ϑ.2.1

private lemma q1 (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ϑ.1ᵀ * ϑ.1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp ϑ.2.1

private lemma q2 (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : E3) :
    ⟪rotVec ϑ x, rotVec ϑ y⟫ = ⟪x, y⟫ := by
  have hO := q1 ϑ
  simp only [rotVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]

private lemma q3 (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : E3) :
    ‖rotVec ϑ x‖ = ‖x‖ := by
  have h := q2 ϑ x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private def q4 (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotVec ϑ
  invFun := rotVec ϑ⁻¹
  map_add' x y := by
    ext i
    simp [rotVec, Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [rotVec, Matrix.mulVec_smul]
  left_inv x := by
    have hO := q1 ϑ
    ext i
    change ((ϑ.1ᵀ).mulVec (ϑ.1.mulVec (ofLp x))) i = (ofLp x) i
    rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  right_inv x := by
    have hO := q0 ϑ
    ext i
    change (ϑ.1.mulVec ((ϑ.1ᵀ).mulVec (ofLp x))) i = (ofLp x) i
    rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  norm_map' := q3 ϑ

private def q5 (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : S2 ≃ₜ S2 where
  toFun u := ⟨rotVec ϑ u.1, by simp [q3, mem_sphere_zero_iff_norm.mp u.2]⟩
  invFun u := ⟨rotVec ϑ⁻¹ u.1, by simp [q3, mem_sphere_zero_iff_norm.mp u.2]⟩
  left_inv u := Subtype.ext ((q4 ϑ).left_inv u.1)
  right_inv u := Subtype.ext ((q4 ϑ).right_inv u.1)
  continuous_toFun :=
    ((q4 ϑ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((q4 ϑ).symm.continuous.comp continuous_subtype_val).subtype_mk _

private noncomputable def q6 (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos α, -Real.sin α, 0; Real.sin α, Real.cos α, 0; 0, 0, 1]

private noncomputable def q7 (α : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨q6 α, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [q6, Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.sin_sq_add_cos_sq α]
    · simp [q6, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq α]⟩

private lemma q8 (α : ℝ) (u : E3) :
    ofLp (rotVec (q7 α) u) 0 = ofLp u 0 * Real.cos α - ofLp u 1 * Real.sin α ∧
    ofLp (rotVec (q7 α) u) 1 = ofLp u 0 * Real.sin α + ofLp u 1 * Real.cos α ∧
    ofLp (rotVec (q7 α) u) 2 = ofLp u 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [rotVec, q7, q6, dotProduct, Fin.sum_univ_three] <;> ring

/-! ### Section 2: Normalized uniform measure `σ` on `S2` -/

private noncomputable abbrev σ₀ : Measure S2 := (volume : Measure E3).toSphere

private lemma σ₀_univ_pos : 0 < σ₀ Set.univ := by
  refine pos_iff_ne_zero.mpr fun h => ?_
  exact Measure.toSphere_ne_zero (μ := (volume : Measure E3)) (Measure.measure_univ_eq_zero.mp h)

private lemma σ₀_univ_lt_top : σ₀ Set.univ < ∞ :=
  measure_lt_top σ₀ Set.univ

private noncomputable def σ : Measure S2 := (σ₀ Set.univ)⁻¹ • σ₀

private instance : IsProbabilityMeasure σ := by
  constructor
  rw [σ, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (ne_of_gt σ₀_univ_pos) (ne_of_lt σ₀_univ_lt_top)]

private instance : σ.IsOpenPosMeasure := by
  constructor
  intro U hUo hU
  rw [σ, Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ne_of_lt σ₀_univ_lt_top))
    (hUo.measure_ne_zero σ₀ hU)

private lemma q9σ₀ (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (q5 ϑ).toMeasurableEquiv σ₀ σ₀ := by
  refine ⟨(q5 ϑ).toMeasurableEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (q5 ϑ).toMeasurableEquiv.measurable hs]
  have hpre : MeasurableSet ((q5 ϑ).toMeasurableEquiv ⁻¹' s) :=
    (q5 ϑ).toMeasurableEquiv.measurable hs
  rw [σ₀, Measure.toSphere_apply' _ hpre, Measure.toSphere_apply' _ hs]
  congr 1
  let e := (q4 ϑ).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (volume : Measure E3) volume :=
    (q4 ϑ).measurePreserving
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' ((q5 ϑ).toMeasurableEquiv ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, rotVec ϑ u.1, ⟨q5 ϑ u, hu, rfl⟩, ?_⟩
      change r • rotVec ϑ u.1 = q4 ϑ (r • u.1)
      rw [map_smul]; rfl
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, hxy⟩
      refine ⟨r, hr, (q5 ϑ).symm u, ⟨(q5 ϑ).symm u, by simpa using hu, rfl⟩, ?_⟩
      apply (q4 ϑ).injective
      change q4 ϑ (r • (q5 ϑ).symm u) = e x
      rw [map_smul, ← hxy]
      change r • rotVec ϑ (rotVec ϑ⁻¹ u.1) = r • u.1
      congr 1
      exact (q4 ϑ).right_inv u.1
  rw [hset]
  exact hmp.measure_preimage_equiv _

private lemma q9σ (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (q5 ϑ).toMeasurableEquiv σ σ := by
  refine ⟨(q5 ϑ).toMeasurableEquiv.measurable, ?_⟩
  rw [σ, Measure.map_smul, (q9σ₀ ϑ).map_eq]

private lemma q10σ₀_eq (f : S2 → ℝ) :
    ∫ u : S2, f u ∂σ₀ = (σ₀ Set.univ).toReal * ∫ u : S2, f u ∂σ := by
  rw [σ, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (ENNReal.toReal_pos (ne_of_gt σ₀_univ_pos) (ne_of_lt σ₀_univ_lt_top)).ne',
    one_mul]

/-! ### Section 3: Gaussian orthogonality of homogeneous harmonic polynomials -/

private lemma q11 {n : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous n) :
    ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i p = (n : ℝ) • p := by
  rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 3, d i = n := by
    have hdeg_eq := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg_eq
  have hterm : ∀ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial d (p.coeff d)) =
      (d i : ℝ) • MvPolynomial.monomial d (p.coeff d) := by
    intro i
    rw [MvPolynomial.pderiv_monomial]
    by_cases hdi : d i = 0
    · simp [hdi]
    · have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
        ext j
        by_cases hij : j = i
        · subst hij; simp; omega
        · simp [hij]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, add_comm (Finsupp.single i 1), hadd, one_mul]
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
  simp_rw [hterm, ← Finset.sum_smul]
  rw [← Nat.cast_sum, hdeg]

private lemma q12 {m : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous m) (r : ℝ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval (r • v) P = r ^ m * MvPolynomial.eval v P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 3, d i = m := by
    have hdeg_eq := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg_eq
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hdeg]
  ring

private lemma q13 (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (-t ^ 2 / 2)) := by
  have hbase : Integrable (fun t : ℝ => t ^ k * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    simpa [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  convert hbase using 1
  ext t
  congr 2
  ring

private lemma q14 (f : Polynomial ℝ) :
    Integrable (fun t : ℝ => f.eval t * Real.exp (-t ^ 2 / 2)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
      have : (fun t : ℝ => (p + q).eval t * Real.exp (-t ^ 2 / 2)) =
          (fun t : ℝ => p.eval t * Real.exp (-t ^ 2 / 2)) +
          (fun t : ℝ => q.eval t * Real.exp (-t ^ 2 / 2)) := by
        ext t; simp [Polynomial.eval_add, add_mul]
      rw [this]
      exact hp.add hq
  | monomial n a =>
      have : (fun t : ℝ => (Polynomial.monomial n a).eval t * Real.exp (-t ^ 2 / 2)) =
          fun t : ℝ => a * (t ^ n * Real.exp (-t ^ 2 / 2)) := by
        ext t; simp [Polynomial.eval_monomial]; ring
      rw [this]
      exact (q13 n).const_mul a

private lemma q15 (f : Polynomial ℝ) :
    ∫ t : ℝ, (Polynomial.derivative f).eval t * Real.exp (-t ^ 2 / 2) =
    ∫ t : ℝ, t * f.eval t * Real.exp (-t ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t => f.eval t * Real.exp (-t ^ 2 / 2)
  let g' : ℝ → ℝ := fun t =>
    (Polynomial.derivative f).eval t * Real.exp (-t ^ 2 / 2) - t * f.eval t * Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => f.eval s) ((Polynomial.derivative f).eval t) t :=
      f.hasDerivAt t
    have h2 : HasDerivAt (fun s => Real.exp (-s ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
      have hpow : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t :=
        ((hasDerivAt_pow 2 t).neg.div_const 2).congr_deriv (by ring)
      exact hpow.exp.congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g']
    ring
  have hint1 : Integrable (fun t : ℝ => (Polynomial.derivative f).eval t * Real.exp (-t ^ 2 / 2)) :=
    q14 (Polynomial.derivative f)
  have hint2 : Integrable (fun t : ℝ => t * f.eval t * Real.exp (-t ^ 2 / 2)) := by
    have hxf := q14 (Polynomial.X * f)
    convert hxf using 1
    ext t
    simp [Polynomial.eval_mul, Polynomial.eval_X]
  have hzero : ∫ t : ℝ, g' t = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hint1.sub hint2)
      (q14 f)
  rw [integral_sub hint1 hint2] at hzero
  linarith

private lemma q16 (P : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun x : Fin 3 → ℝ => MvPolynomial.eval x P * Real.exp (-(∑ i : Fin 3, (x i) ^ 2) / 2)) := by
  have hsum : ∀ x : Fin 3 → ℝ,
      Real.exp (-(∑ i : Fin 3, (x i) ^ 2) / 2) = ∏ i : Fin 3, Real.exp (-(x i) ^ 2 / 2) := by
    intro x
    rw [← Real.exp_sum]
    congr 1
    simp [Fin.sum_univ_three]
    ring
  simp_rw [hsum]
  rw [P.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine integrable_finsetSum _ fun d _ => ?_
  have hmon : (fun x : Fin 3 → ℝ =>
      MvPolynomial.eval x (MvPolynomial.monomial d (P.coeff d)) *
        ∏ i : Fin 3, Real.exp (-(x i) ^ 2 / 2)) =
      fun x : Fin 3 → ℝ =>
        P.coeff d * ∏ i : Fin 3, ((x i) ^ (d i) * Real.exp (-(x i) ^ 2 / 2)) := by
    ext x
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finset.prod_mul_distrib, mul_assoc]
  rw [hmon]
  exact (Integrable.fintype_prod fun i : Fin 3 =>
    q13 (d i)).const_mul (P.coeff d)

private lemma q17 (P : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    ∫ x : Fin 3 → ℝ, MvPolynomial.eval x (MvPolynomial.pderiv i P) *
      Real.exp (-(∑ j : Fin 3, (x j) ^ 2) / 2) =
    ∫ x : Fin 3 → ℝ, x i * MvPolynomial.eval x P *
      Real.exp (-(∑ j : Fin 3, (x j) ^ 2) / 2) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  rw [← hmp.integral_comp', ← hmp.integral_comp']
  have hsymm : ∀ p : ℝ × (Fin 2 → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm p =
        i.insertNth (α := fun _ => ℝ) p.1 p.2 := fun _ => rfl
  simp_rw [hsymm]
  have hIntL : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      MvPolynomial.eval (i.insertNth (α := fun _ => ℝ) p.1 p.2) (MvPolynomial.pderiv i P) *
        Real.exp (-(∑ j : Fin 3, (i.insertNth (α := fun _ => ℝ) p.1 p.2 j) ^ 2) / 2)) :=
    hmp.integrable_comp_of_integrable (q16 (MvPolynomial.pderiv i P))
  have hIntR : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      (i.insertNth (α := fun _ => ℝ) p.1 p.2 i) * MvPolynomial.eval (i.insertNth (α := fun _ => ℝ) p.1 p.2) P *
        Real.exp (-(∑ j : Fin 3, (i.insertNth (α := fun _ => ℝ) p.1 p.2 j) ^ 2) / 2)) := by
    have hXP := hmp.integrable_comp_of_integrable (q16 (MvPolynomial.X i * P))
    refine hXP.congr (ae_of_all _ fun p => ?_)
    change (MvPolynomial.eval (i.insertNth (α := fun _ => ℝ) p.1 p.2) (MvPolynomial.X i * P)) *
        Real.exp (-(∑ j : Fin 3, (i.insertNth (α := fun _ => ℝ) p.1 p.2 j) ^ 2) / 2) = _
    rw [map_mul, MvPolynomial.eval_X]
  have hvol : (volume : Measure (ℝ × (Fin 2 → ℝ))) = volume.prod volume := rfl
  rw [hvol, integral_prod_symm _ hIntL, integral_prod_symm _ hIntR]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  let φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (i.insertNth (α := fun _ => Polynomial ℝ) Polynomial.X (fun j => Polynomial.C (y j)))
  have heval : ∀ (Q : MvPolynomial (Fin 3) ℝ) (t : ℝ),
      (φ Q).eval t = MvPolynomial.eval (i.insertNth (α := fun _ => ℝ) t y) Q := by
    intro Q t
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
        simp only [map_mul, Polynomial.eval_mul, hp, φ, MvPolynomial.aeval_X, MvPolynomial.eval_X]
        congr 1
        by_cases hji : j = i
        · subst hji; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp
  have hderiv : ∀ Q : MvPolynomial (Fin 3) ℝ,
      Polynomial.derivative (φ Q) = φ (MvPolynomial.pderiv i Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
        simp only [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X,
          φ, MvPolynomial.aeval_X, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp [add_comm, mul_comm]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp [Fin.succAbove_ne, mul_comm]
  have hexp : ∀ t : ℝ, Real.exp (-(∑ j : Fin 3, (i.insertNth (α := fun _ => ℝ) t y j) ^ 2) / 2) =
      Real.exp (-t ^ 2 / 2) * Real.exp (-(∑ k : Fin 2, (y k) ^ 2) / 2) := by
    intro t
    rw [← Real.exp_add, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    congr 1
    ring
  simp_rw [hexp, ← heval, ← hderiv P, Fin.insertNth_apply_same, ← mul_assoc]
  rw [integral_mul_const, integral_mul_const]
  congr 1
  exact q15 (φ P)

private lemma q18 (P : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun x : E3 => MvPolynomial.eval (ofLp x) P * Real.exp (-‖x‖ ^ 2 / 2)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hnorm : ∀ x : E3, ‖x‖ ^ 2 = ∑ j : Fin 3, (ofLp x j) ^ 2 := by
    intro x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  exact hmp.integrable_comp_of_integrable (q16 P)

private lemma q19 (P : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    ∫ x : E3, MvPolynomial.eval (ofLp x) (MvPolynomial.pderiv i P) * Real.exp (-‖x‖ ^ 2 / 2) =
    ∫ x : E3, ofLp x i * MvPolynomial.eval (ofLp x) P * Real.exp (-‖x‖ ^ 2 / 2) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hnorm : ∀ x : E3, ‖x‖ ^ 2 = ∑ j : Fin 3, (ofLp x j) ^ 2 := by
    intro x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  have h1 := hmp.integral_comp' (g := fun x : Fin 3 → ℝ =>
    MvPolynomial.eval x (MvPolynomial.pderiv i P) * Real.exp (-(∑ j : Fin 3, (x j) ^ 2) / 2))
  have h2 := hmp.integral_comp' (g := fun x : Fin 3 → ℝ =>
    x i * MvPolynomial.eval x P * Real.exp (-(∑ j : Fin 3, (x j) ^ 2) / 2))
  exact h1.trans ((q17 P i).trans h2.symm)

private lemma q20 (m : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ (m + 2) * Real.exp (-r ^ 2 / 2) := by
  have hint : IntegrableOn (fun r : ℝ => r ^ (m + 2) * Real.exp (-r ^ 2 / 2)) (Ioi 0) :=
    (q13 (m + 2)).integrableOn
  refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint |>.mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.out.le _) (Real.exp_pos _).le
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun r : ℝ => r ^ (m + 2) * Real.exp (-r ^ 2 / 2)) := by
      intro r hr
      exact mul_ne_zero (pow_ne_zero _ hr.out.ne') (Real.exp_pos _).ne'
    rw [Set.inter_eq_right.mpr hsub]
    simp

private lemma q21 {m : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous m) :
    ∫ x : E3, MvPolynomial.eval (ofLp x) P * Real.exp (-‖x‖ ^ 2 / 2) =
      (∫ u : S2, MvPolynomial.eval (ofLp u.1) P ∂σ₀) *
        (∫ r in Ioi (0 : ℝ), r ^ (m + 2) * Real.exp (-r ^ 2 / 2)) := by
  have hEvalHom : ∀ (r : ℝ) (u : E3),
      MvPolynomial.eval (ofLp (r • u)) P = r ^ m * MvPolynomial.eval (ofLp u) P := by
    intro r u
    exact q12 hP r (ofLp u)
  have h1 : ∫ x : E3, MvPolynomial.eval (ofLp x) P * Real.exp (-‖x‖ ^ 2 / 2) =
      ∫ x : ({(0 : E3)}ᶜ : Set E3), MvPolynomial.eval (ofLp x.1) P * Real.exp (-‖x.1‖ ^ 2 / 2)
        ∂((volume : Measure E3).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl
      (fun x : E3 => MvPolynomial.eval (ofLp x) P * Real.exp (-‖x‖ ^ 2 / 2)),
      restrict_compl_singleton]
  rw [h1]
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp [E3]
  rw [hdim] at hmp
  let F : S2 × Ioi (0 : ℝ) → ℝ := fun p =>
    MvPolynomial.eval (ofLp p.1.1) P * (p.2.1 ^ m * Real.exp (-p.2.1 ^ 2 / 2))
  have hcomp : ∀ x : ({(0 : E3)}ᶜ : Set E3),
      MvPolynomial.eval (ofLp x.1) P * Real.exp (-‖x.1‖ ^ 2 / 2) =
      F (homeomorphUnitSphereProd E3 x) := by
    rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := hx
    have hnorm : ‖x‖ > 0 := norm_pos_iff.mpr hx0
    have hxs : x = ‖x‖ • (‖x‖⁻¹ • x) := by simp [smul_smul, hnorm.ne']
    have hfst : ((homeomorphUnitSphereProd E3 ⟨x, hx⟩).1 : E3) = ‖x‖⁻¹ • x := by
      simp [homeomorphUnitSphereProd_apply_fst_coe]
    have hsnd : ((homeomorphUnitSphereProd E3 ⟨x, hx⟩).2 : ℝ) = ‖x‖ := by
      simp [homeomorphUnitSphereProd_apply_snd_coe]
    dsimp only [F]
    rw [hfst, hsnd]
    conv_lhs => rw [hxs, hEvalHom]
    rw [← hxs]
    ring
  simp_rw [hcomp]
  rw [hmp.integral_comp (Homeomorph.measurableEmbedding _) F]
  dsimp only [F]
  rw [integral_prod_mul (f := fun u : S2 => MvPolynomial.eval (ofLp u.1) P)
    (g := fun r : Ioi (0 : ℝ) => r.1 ^ m * Real.exp (-r.1 ^ 2 / 2))]
  congr 1
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop),
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ 2) • (r ^ m * Real.exp (-r ^ 2 / 2)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]
  ring

private lemma q22 {n k : ℕ} {p q : MvPolynomial (Fin 3) ℝ}
    (hp : IsHarmonicHomogeneousPoly n p) (hq : IsHarmonicHomogeneousPoly k q) (hne : n ≠ k) :
    ∫ u : S2, MvPolynomial.eval (ofLp u.1) p * MvPolynomial.eval (ofLp u.1) q ∂σ = 0 := by
  have hsum_zero :
      ∑ i : Fin 3, ∫ x : E3,
        MvPolynomial.eval (ofLp x) (MvPolynomial.pderiv i (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p)) *
          Real.exp (-‖x‖ ^ 2 / 2) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => q18 _)]
    have hinner : ∀ x : E3,
        ∑ i : Fin 3, MvPolynomial.eval (ofLp x)
          (MvPolynomial.pderiv i (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p)) *
          Real.exp (-‖x‖ ^ 2 / 2) = 0 := by
      intro x
      rw [← Finset.sum_mul, ← map_sum]
      have hlap : ∑ i : Fin 3, MvPolynomial.pderiv i
          (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p) = 0 := by
        have hstep : ∀ i : Fin 3, MvPolynomial.pderiv i
            (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p) =
            p * MvPolynomial.pderiv i (MvPolynomial.pderiv i q) -
              q * MvPolynomial.pderiv i (MvPolynomial.pderiv i p) := by
          intro i
          simp only [map_sub, Derivation.leibniz, smul_eq_mul]
          ring
        simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2, hp.2, mul_zero, sub_self]
      rw [hlap, map_zero, zero_mul]
    simp_rw [hinner]
    simp
  have hsum_rhs :
      ∑ i : Fin 3, ∫ x : E3,
        MvPolynomial.eval (ofLp x) (MvPolynomial.pderiv i (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p)) *
          Real.exp (-‖x‖ ^ 2 / 2) =
      ((k : ℝ) - n) * ∫ x : E3, MvPolynomial.eval (ofLp x) (p * q) * Real.exp (-‖x‖ ^ 2 / 2) := by
    simp_rw [q19]
    rw [← integral_finsetSum _ (fun i _ => by
      have h := q18 (MvPolynomial.X i * (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p))
      simpa [map_mul, MvPolynomial.eval_X, mul_assoc] using h)]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have halg : ∑ i : Fin 3,
        ofLp x i * MvPolynomial.eval (ofLp x) (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p) =
        ((k : ℝ) - n) * MvPolynomial.eval (ofLp x) (p * q) := by
      have hrewrite : ∑ i : Fin 3,
          ofLp x i * MvPolynomial.eval (ofLp x) (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p) =
          MvPolynomial.eval (ofLp x) (p * (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i q) -
            q * (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i p)) := by
        simp only [map_sub, map_mul, map_sum, MvPolynomial.eval_X, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hrewrite, q11 hq.1, q11 hp.1]
      have hsmul : ∀ (c : ℝ) (Q : MvPolynomial (Fin 3) ℝ),
          MvPolynomial.eval (ofLp x) (c • Q) = c * MvPolynomial.eval (ofLp x) Q := by
        intro c Q
        rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
      simp only [map_sub, map_mul, hsmul]
      ring
    show ∑ i : Fin 3, ofLp x i * MvPolynomial.eval (ofLp x) (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p) *
        Real.exp (-‖x‖ ^ 2 / 2) =
      ((k : ℝ) - n) * (MvPolynomial.eval (ofLp x) (p * q) * Real.exp (-‖x‖ ^ 2 / 2))
    rw [← Finset.sum_mul, halg, mul_assoc]
  rw [hsum_rhs] at hsum_zero
  rw [q21 (hp.1.mul hq.1)] at hsum_zero
  have hkn : ((k : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have hrad : (∫ r in Ioi (0 : ℝ), r ^ (n + k + 2) * Real.exp (-r ^ 2 / 2)) ≠ 0 :=
    (q20 (n + k)).ne'
  have hsph0 : ∫ u : S2, MvPolynomial.eval (ofLp u.1) (p * q) ∂σ₀ = 0 := by
    rcases mul_eq_zero.mp hsum_zero with h | h
    · exact absurd h hkn
    · exact (mul_eq_zero.mp h).resolve_right hrad
  rw [q10σ₀_eq] at hsph0
  have hvol : (σ₀ Set.univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos (ne_of_gt σ₀_univ_pos) (ne_of_lt σ₀_univ_lt_top)).ne'
  have hsph := (mul_eq_zero.mp hsph0).resolve_left hvol
  simpa [map_mul] using hsph

/-! ### Rotation preserves `IsHarmonicHomogeneousPoly` -/

private noncomputable def q23 (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval (fun i : Fin 3 => ∑ j : Fin 3, MvPolynomial.C (ϑ.1 i j) * MvPolynomial.X j)

private lemma q24 (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p : MvPolynomial (Fin 3) ℝ) (x : E3) :
    MvPolynomial.eval (ofLp x) (q23 ϑ p) = MvPolynomial.eval (ofLp (rotVec ϑ x)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [q23]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, hp, MvPolynomial.eval_X]
      congr 1
      simp [q23, rotVec, Matrix.mulVec, dotProduct, map_sum]

private lemma q25 {n : ℕ} (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous n) :
    (q23 ϑ p).IsHomogeneous n := by
  have hlin : ∀ i : Fin 3,
      (∑ j : Fin 3, MvPolynomial.C (ϑ.1 i j) * MvPolynomial.X j : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := by
    intro i
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (ϑ.1 i j)).mul (MvPolynomial.isHomogeneous_X ℝ j)
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hdeg : ∑ i : Fin 3, d i = n := by
    have hdeg_eq := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg_eq
  rw [q23, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hprod : (∏ i : Fin 3, (∑ j : Fin 3, MvPolynomial.C (ϑ.1 i j) * MvPolynomial.X j) ^ d i).IsHomogeneous
      (∑ i : Fin 3, d i) := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin 3 => (∑ j : Fin 3, MvPolynomial.C (ϑ.1 i j) * MvPolynomial.X j) ^ d i)
      (fun i => d i) (fun i _ => by simpa using (hlin i).pow (d i))
  rw [hdeg] at hprod
  simpa [Algebra.smul_def] using (MvPolynomial.isHomogeneous_C (Fin 3) (p.coeff d)).mul hprod

private lemma q26 (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p : MvPolynomial (Fin 3) ℝ) (k : Fin 3) :
    MvPolynomial.pderiv k (q23 ϑ p) =
      ∑ i : Fin 3, MvPolynomial.C (ϑ.1 i k) * q23 ϑ (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [q23]
  | add p q hp hq =>
      simp only [map_add, hp, hq]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  | mul_X p m hp =>
      have hderiv_lin : MvPolynomial.pderiv k (q23 ϑ (MvPolynomial.X m)) =
          MvPolynomial.C (ϑ.1 m k) := by
        simp only [q23, MvPolynomial.aeval_X, map_sum]
        have : ∀ j : Fin 3, MvPolynomial.pderiv k (MvPolynomial.C (ϑ.1 m j) * MvPolynomial.X j) =
            if j = k then MvPolynomial.C (ϑ.1 m k) else 0 := by
          intro j
          rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        simp_rw [this]
        simp
      rw [map_mul, Derivation.leibniz, hp, hderiv_lin]
      simp only [smul_eq_mul, Derivation.leibniz, MvPolynomial.pderiv_X, map_add, map_mul]
      have hsum : ∑ i : Fin 3, MvPolynomial.C (ϑ.1 i k) *
          (q23 ϑ p * q23 ϑ (Pi.single (M := fun _ => MvPolynomial (Fin 3) ℝ) i 1 m) +
           q23 ϑ (MvPolynomial.X m) * q23 ϑ (MvPolynomial.pderiv i p)) =
          MvPolynomial.C (ϑ.1 m k) * q23 ϑ p +
          q23 ϑ (MvPolynomial.X m) * ∑ i : Fin 3, MvPolynomial.C (ϑ.1 i k) * q23 ϑ (MvPolynomial.pderiv i p) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single m]
          · simp
          · intro i _ him; simp [Pi.single_eq_of_ne (Ne.symm him)]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      rw [hsum]
      ring

private lemma q27 {n : ℕ}
    (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {p : MvPolynomial (Fin 3) ℝ}
    (hp : IsHarmonicHomogeneousPoly n p) :
    IsHarmonicHomogeneousPoly n (q23 ϑ p) := by
  refine ⟨q25 ϑ hp.1, ?_⟩
  have hO := q0 ϑ
  calc ∑ k : Fin 3, MvPolynomial.pderiv k (MvPolynomial.pderiv k (q23 ϑ p))
      = ∑ k : Fin 3, ∑ i : Fin 3, MvPolynomial.C (ϑ.1 i k) *
          (∑ j : Fin 3, MvPolynomial.C (ϑ.1 j k) * q23 ϑ (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [q26, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul, q26]
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          MvPolynomial.C (∑ k : Fin 3, ϑ.1 i k * ϑ.1 j k) *
            q23 ϑ (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, map_sum]
    _ = ∑ i : Fin 3, q23 ϑ (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdot : ∀ j : Fin 3, (∑ k : Fin 3, ϑ.1 i k * ϑ.1 j k) = if i = j then 1 else 0 := by
          intro j
          have hij := congrFun (congrFun hO i) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using hij
        simp_rw [hdot]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = q23 ϑ (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
        rw [map_sum]
    _ = 0 := by rw [hp.2, map_zero]

/-! ### Section 4: Explicit harmonic polynomials `q29 n` and `q30 n` -/

private noncomputable def q28 : ℕ → MvPolynomial (Fin 3) ℝ × MvPolynomial (Fin 3) ℝ
  | 0 => (1, 0)
  | n + 1 =>
      let (p, q) := q28 n
      (MvPolynomial.X 0 * p - MvPolynomial.X 1 * q,
       MvPolynomial.X 0 * q + MvPolynomial.X 1 * p)

private noncomputable def q29 (n : ℕ) : MvPolynomial (Fin 3) ℝ := (q28 n).1
private noncomputable def q30 (n : ℕ) : MvPolynomial (Fin 3) ℝ := (q28 n).2

private lemma q31 (n : ℕ) :
    q29 (n + 1) = MvPolynomial.X 0 * q29 n - MvPolynomial.X 1 * q30 n := rfl

private lemma q32 (n : ℕ) :
    q30 (n + 1) = MvPolynomial.X 0 * q30 n + MvPolynomial.X 1 * q29 n := rfl

private lemma q33 (n : ℕ) (v : Fin 3 → ℝ) :
    (⟨MvPolynomial.eval v (q29 n), MvPolynomial.eval v (q30 n)⟩ : ℂ) =
      ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) ^ n := by
  induction n with
  | zero =>
      apply Complex.ext <;> simp [q29, q30, q28]
  | succ n ih =>
      have hre : MvPolynomial.eval v (q29 n) = (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) ^ n).re := by
        simpa using congrArg Complex.re ih
      have him : MvPolynomial.eval v (q30 n) = (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) ^ n).im := by
        simpa using congrArg Complex.im ih
      rw [pow_succ', q31, q32]
      apply Complex.ext
      · simp [hre, him]
      · simp [hre, him]

private lemma q34 (n : ℕ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval v (q29 n) = (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) ^ n).re := by
  simpa using congrArg Complex.re (q33 n v)

private lemma q35 (n : ℕ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval v (q30 n) = (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) ^ n).im := by
  simpa using congrArg Complex.im (q33 n v)

private lemma q36 (n : ℕ) :
    (q29 n).IsHomogeneous n ∧ (q30 n).IsHomogeneous n := by
  induction n with
  | zero =>
      exact ⟨MvPolynomial.isHomogeneous_one _ _, MvPolynomial.isHomogeneous_zero _ _ _⟩
  | succ n ih =>
      have h1 : 1 + n = n + 1 := Nat.add_comm 1 n
      rw [q31, q32, ← h1]
      exact ⟨(MvPolynomial.isHomogeneous_X ℝ 0).mul ih.1 |>.sub
          ((MvPolynomial.isHomogeneous_X ℝ 1).mul ih.2),
        (MvPolynomial.isHomogeneous_X ℝ 0).mul ih.2 |>.add
          ((MvPolynomial.isHomogeneous_X ℝ 1).mul ih.1)⟩

private lemma q37 (n : ℕ) :
    (MvPolynomial.pderiv 0 (q29 (n + 1)) = ((n + 1 : ℕ) : ℝ) • q29 n) ∧
    (MvPolynomial.pderiv 1 (q29 (n + 1)) = -(((n + 1 : ℕ) : ℝ) • q30 n)) ∧
    (MvPolynomial.pderiv 0 (q30 (n + 1)) = ((n + 1 : ℕ) : ℝ) • q30 n) ∧
    (MvPolynomial.pderiv 1 (q30 (n + 1)) = ((n + 1 : ℕ) : ℝ) • q29 n) ∧
    (MvPolynomial.pderiv 2 (q29 n) = 0) ∧
    (MvPolynomial.pderiv 2 (q30 n) = 0) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [q29, q30, q28, MvPolynomial.pderiv_X]
  | succ n ih =>
      rcases ih with ⟨h0p, h1p, h0q, h1q, h2p, h2q⟩
      have h2p' : MvPolynomial.pderiv 2 (q29 (n + 1)) = 0 := by
        rw [q31]
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, h2p, h2q]
      have h2q' : MvPolynomial.pderiv 2 (q30 (n + 1)) = 0 := by
        rw [q32]
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, h2p, h2q]
      refine ⟨?_, ?_, ?_, ?_, h2p', h2q'⟩
      · rw [q31 (n + 1), map_sub, Derivation.leibniz, Derivation.leibniz,
          MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, h0p, h0q]
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          smul_eq_mul, mul_one, mul_zero, add_zero]
        rw [q31 n]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_one, map_natCast,
          Nat.cast_add, Nat.cast_one]
        ring
      · rw [q31 (n + 1), map_sub, Derivation.leibniz, Derivation.leibniz,
          MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, h1p, h1q]
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          smul_eq_mul, mul_one, mul_zero, add_zero]
        rw [q32 n]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_one, map_natCast,
          Nat.cast_add, Nat.cast_one]
        ring
      · rw [q32 (n + 1), map_add, Derivation.leibniz, Derivation.leibniz,
          MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, h0p, h0q]
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          smul_eq_mul, mul_one, mul_zero, add_zero]
        rw [q32 n]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_one, map_natCast,
          Nat.cast_add, Nat.cast_one]
        ring
      · rw [q32 (n + 1), map_add, Derivation.leibniz, Derivation.leibniz,
          MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, h1p, h1q]
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          smul_eq_mul, mul_one, mul_zero, add_zero]
        rw [q31 n]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_one, map_natCast,
          Nat.cast_add, Nat.cast_one]
        ring

private lemma q38 (n : ℕ) : IsHarmonicHomogeneousPoly n (q29 n) := by
  refine ⟨(q36 n).1, ?_⟩
  rw [Fin.sum_univ_three]
  match n with
  | 0 => simp [q29, q28]
  | 1 => simp [q29, q28, MvPolynomial.pderiv_X]
  | n + 2 =>
      have h1 := q37 (n + 1)
      have h0 := q37 n
      have h2 := (q37 (n + 2)).2.2.2.2.1
      rw [h1.1, h1.2.1, h2, map_neg, (MvPolynomial.pderiv 0).map_smul,
        (MvPolynomial.pderiv 1).map_smul, h0.1, h0.2.2.2.1, map_zero]
      simp

private lemma q39 (x : E3) :
    ‖(ofLp x 0 : ℂ) + Complex.I * (ofLp x 1 : ℂ)‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (ofLp x 2)]

private lemma q40 (n : ℕ) (u : S2) :
    |MvPolynomial.eval (ofLp u.1) (q29 n)| ≤ 1 := by
  rw [q34]
  calc |(((ofLp u.1 0 : ℂ) + Complex.I * (ofLp u.1 1 : ℂ)) ^ n).re|
      ≤ ‖((ofLp u.1 0 : ℂ) + Complex.I * (ofLp u.1 1 : ℂ)) ^ n‖ := Complex.abs_re_le_norm _
    _ = ‖(ofLp u.1 0 : ℂ) + Complex.I * (ofLp u.1 1 : ℂ)‖ ^ n := norm_pow _ _
    _ ≤ ‖u.1‖ ^ n := pow_le_pow_left₀ (norm_nonneg _) (q39 u.1) n
    _ = 1 := by simp [mem_sphere_zero_iff_norm.mp u.2]

private lemma q41 (n : ℕ) (u : S2) :
    |MvPolynomial.eval (ofLp u.1) (q30 n)| ≤ 1 := by
  rw [q35]
  calc |(((ofLp u.1 0 : ℂ) + Complex.I * (ofLp u.1 1 : ℂ)) ^ n).im|
      ≤ ‖((ofLp u.1 0 : ℂ) + Complex.I * (ofLp u.1 1 : ℂ)) ^ n‖ := Complex.abs_im_le_norm _
    _ = ‖(ofLp u.1 0 : ℂ) + Complex.I * (ofLp u.1 1 : ℂ)‖ ^ n := norm_pow _ _
    _ ≤ ‖u.1‖ ^ n := pow_le_pow_left₀ (norm_nonneg _) (q39 u.1) n
    _ = 1 := by simp [mem_sphere_zero_iff_norm.mp u.2]

private lemma q42 (n : ℕ) (α : ℝ) (u : E3) :
    MvPolynomial.eval (ofLp (rotVec (q7 α) u)) (q29 n) =
      MvPolynomial.eval (ofLp u) (q29 n) * Real.cos (n * α) -
      MvPolynomial.eval (ofLp u) (q30 n) * Real.sin (n * α) := by
  have hrot := q8 α u
  have hcz : ((ofLp (rotVec (q7 α) u) 0 : ℂ) + Complex.I * (ofLp (rotVec (q7 α) u) 1 : ℂ)) =
      Complex.exp ((α : ℂ) * Complex.I) * ((ofLp u 0 : ℂ) + Complex.I * (ofLp u 1 : ℂ)) := by
    rw [hrot.1, hrot.2.1, Complex.exp_mul_I]
    apply Complex.ext <;> simp <;> ring
  rw [q34, hcz, mul_pow, ← Complex.exp_nat_mul]
  have he : (n : ℂ) * ((α : ℂ) * Complex.I) = ((n * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, q34, q35]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma q43 {n : ℕ} (hn : 1 ≤ n) :
    ∫ u : S2, MvPolynomial.eval (ofLp u.1) (q29 n) ∂σ = 0 := by
  have h := q22 (q38 n)
    (q38 0) (by omega)
  simpa [q29, q28] using h

private lemma q44 {n : ℕ} (hn : 1 ≤ n) :
    ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 ∂σ = 0 := by
  let ϑ := q7 (Real.pi / n)
  have hmp := q9σ ϑ
  have hcomp := hmp.integral_comp' (g := fun u : S2 => (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3)
  have hneg : ∀ u : S2, MvPolynomial.eval (ofLp ((q5 ϑ).toMeasurableEquiv u).1) (q29 n) =
      -MvPolynomial.eval (ofLp u.1) (q29 n) := by
    intro u
    change MvPolynomial.eval (ofLp (rotVec (q7 (Real.pi / n)) u.1)) (q29 n) = _
    rw [q42, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    simp
  have heq : ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 ∂σ =
      -(∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 ∂σ) := by
    calc ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 ∂σ
        = ∫ u : S2, (MvPolynomial.eval (ofLp ((q5 ϑ).toMeasurableEquiv u).1) (q29 n)) ^ 3 ∂σ := hcomp.symm
      _ = ∫ u : S2, (-MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 ∂σ := by
          simp_rw [hneg]
      _ = -(∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 ∂σ) := by
          have hcube : ∀ t : ℝ, (-t) ^ 3 = -(t ^ 3) := fun t => by ring
          simp_rw [hcube]
          exact integral_neg _
  linarith

private lemma q45 {n : ℕ} (hn : 1 ≤ n) :
    ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 ∂σ =
    ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2 ∂σ := by
  let ϑ := q7 (Real.pi / (2 * n))
  have hmp := q9σ ϑ
  have hcomp := hmp.integral_comp' (g := fun u : S2 => (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2)
  rw [← hcomp]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change (MvPolynomial.eval (ofLp (rotVec (q7 (Real.pi / (2 * n))) u.1)) (q29 n)) ^ 2 = _
  rw [q42]
  have hmul : (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [hmul, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma q46 (P : MvPolynomial (Fin 3) ℝ) :
    Continuous (fun u : S2 => MvPolynomial.eval (ofLp u.1) P) := by
  have hev : Continuous (fun x : Fin 3 → ℝ => MvPolynomial.eval x P) :=
    MvPolynomial.continuous_eval P
  have hof : Continuous (fun x : E3 => ofLp x) :=
    continuous_pi fun i => (EuclideanSpace.proj i).continuous
  exact hev.comp (hof.comp continuous_subtype_val)

private lemma q47 (n : ℕ) :
    0 < ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 ∂σ := by
  have hcont : Continuous (fun u : S2 => (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2) :=
    (q46 (q29 n)).pow 2
  have hint : Integrable (fun u : S2 => (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2) σ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_pos_iff_support_of_nonneg (fun u => sq_nonneg _) hint]
  let e0 : S2 := ⟨toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩
  have he0 : MvPolynomial.eval (ofLp e0.1) (q29 n) = 1 := by
    rw [q34]
    simp [e0]
  have hopen : IsOpen (Function.support (fun u : S2 => (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2)) :=
    isOpen_ne_fun hcont continuous_const
  exact hopen.measure_pos σ ⟨e0, by simp [Function.mem_support, he0]⟩

/-! ### Section 5: The perturbed support function `q48`, convex body `q59`, and volume upper bound -/

private noncomputable def q48 (n : ℕ) (ε : ℝ) (x : E3) : ℝ :=
  if x = 0 then 0
  else ‖x‖ + ε * (‖x‖ ^ (n - 1))⁻¹ * MvPolynomial.eval (ofLp x) (q29 n)

private lemma q49 (n : ℕ) (ε : ℝ) : q48 n ε 0 = 0 := by simp [q48]

private lemma q50 (n : ℕ) (ε : ℝ) {x : E3} (hx : x ≠ 0) :
    q48 n ε x = ‖x‖ + ε * (‖x‖ ^ (n - 1))⁻¹ * MvPolynomial.eval (ofLp x) (q29 n) := by
  simp [q48, hx]

private lemma q51 (n : ℕ) (ε : ℝ) (u : S2) :
    q48 n ε u.1 = 1 + ε * MvPolynomial.eval (ofLp u.1) (q29 n) := by
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hne : u.1 ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  rw [q50 n ε hne, hu]
  simp

private lemma q52 {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : E3) :
    q48 n ε (t • x) = t * q48 n ε x := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [q48]
  · by_cases hx : x = 0
    · subst hx; simp [q48]
    · have htx : t • x ≠ 0 := smul_ne_zero htpos.ne' hx
      rw [q50 n ε htx, q50 n ε hx, norm_smul, Real.norm_of_nonneg htpos.le]
      have hhom := q12 (q36 n).1 t (ofLp x)
      change _ = t * (‖x‖ + ε * (‖x‖ ^ (n - 1))⁻¹ * MvPolynomial.eval (ofLp x) (q29 n))
      rw [show ofLp (t • x) = t • ofLp x from rfl, hhom, mul_pow, mul_inv]
      have hpow : (t ^ (n - 1))⁻¹ * t ^ n = t := by
        have hne : t ^ (n - 1) ≠ 0 := pow_ne_zero _ htpos.ne'
        have hsplit : t ^ n = t ^ (n - 1) * t := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hsplit, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      calc t * ‖x‖ + ε * ((t ^ (n - 1))⁻¹ * (‖x‖ ^ (n - 1))⁻¹) * (t ^ n * MvPolynomial.eval (ofLp x) (q29 n))
          = t * ‖x‖ + ε * (‖x‖ ^ (n - 1))⁻¹ * ((t ^ (n - 1))⁻¹ * t ^ n) * MvPolynomial.eval (ofLp x) (q29 n) := by ring
        _ = t * (‖x‖ + ε * (‖x‖ ^ (n - 1))⁻¹ * MvPolynomial.eval (ofLp x) (q29 n)) := by rw [hpow]; ring

private lemma q53 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (x : E3) :
    (1 - ε) * ‖x‖ ≤ q48 n ε x ∧ q48 n ε x ≤ (1 + ε) * ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp [q48]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : S2 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hpos.ne']⟩
    have hxs : x = ‖x‖ • u.1 := by simp [u, smul_smul, hpos.ne']
    have hH : q48 n ε x = ‖x‖ * (1 + ε * MvPolynomial.eval (ofLp u.1) (q29 n)) := by
      conv_lhs => rw [hxs]
      rw [q52 hn ε hpos.le, q51]
    have habs := abs_le.mp (q40 n u)
    have hlow : 1 - ε ≤ 1 + ε * MvPolynomial.eval (ofLp u.1) (q29 n) := by nlinarith
    have hhigh : 1 + ε * MvPolynomial.eval (ofLp u.1) (q29 n) ≤ 1 + ε := by nlinarith
    rw [hH]
    constructor <;> nlinarith

/-! #### 1st and 2nd derivatives along lines avoiding `0` -/

private lemma q54 (n : ℕ) (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (((a + (s : ℂ) * b) ^ n).re))
      (((n : ℂ) * (a + (t : ℂ) * b) ^ (n - 1) * b).re) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => a + (s : ℂ) * b) b t := by
    have := (h1.mul_const b).const_add a
    simpa using this
  have h3 : HasDerivAt (fun s : ℝ => (a + (s : ℂ) * b) ^ n)
      ((n : ℂ) * (a + (t : ℂ) * b) ^ (n - 1) * b) t :=
    h2.pow n
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3

private lemma q55 {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) {u w : E3}
    (hu : ‖u‖ = 1) (huw : ⟪w, u⟫ = 0) :
    let a : ℂ := (ofLp u 0 : ℂ) + Complex.I * (ofLp u 1 : ℂ)
    let b : ℂ := (ofLp w 0 : ℂ) + Complex.I * (ofLp w 1 : ℂ)
    let ψ : ℝ → ℝ := fun t => q48 n ε (u + t • w)
    let r : ℝ → ℝ := fun t => Real.sqrt (1 + t ^ 2 * ‖w‖ ^ 2)
    let ψ' : ℝ → ℝ := fun t =>
      t * ‖w‖ ^ 2 / r t +
        ε * (-((n - 1 : ℕ) : ℝ) * (r t ^ (n + 1))⁻¹ * (t * ‖w‖ ^ 2) *
              (((a + (t : ℂ) * b) ^ n).re) +
            (r t ^ (n - 1))⁻¹ * (((n : ℂ) * (a + (t : ℂ) * b) ^ (n - 1) * b).re))
    (∀ t : ℝ, HasDerivAt ψ (ψ' t) t) ∧
    HasDerivAt ψ'
      (‖w‖ ^ 2 + ε * (-((n - 1 : ℕ) : ℝ) * ‖w‖ ^ 2 * (a ^ n).re +
        ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b ^ 2).re)) 0 := by
  intro a b ψ r ψ'
  have hr_sq : ∀ t : ℝ, ‖u + t • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
    intro t
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, one_pow,
      inner_smul_right, real_inner_comm, huw, mul_zero, mul_zero, add_zero]
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t =>
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t, sq_nonneg ‖w‖])
  have hr_eq : ∀ t : ℝ, ‖u + t • w‖ = r t := fun t => by
    rw [← Real.sqrt_sq (norm_nonneg _), hr_sq t]
  have hne : ∀ t : ℝ, u + t • w ≠ 0 := fun t h => by
    have := hr_pos t
    rw [← hr_eq t, h, norm_zero] at this
    exact lt_irrefl _ this
  have hq_eq : ∀ t : ℝ, MvPolynomial.eval (ofLp (u + t • w)) (q29 n) =
      (((a + (t : ℂ) * b) ^ n).re) := fun t => by
    rw [q34]
    congr 2
    simp only [a, b, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hψ_eq : ∀ t : ℝ, ψ t = r t + ε * (r t ^ (n - 1))⁻¹ * (((a + (t : ℂ) * b) ^ n).re) := by
    intro t
    dsimp only [ψ]
    rw [q50 n ε (hne t), hr_eq t, hq_eq t]
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (t * ‖w‖ ^ 2 / r t) t := by
    intro t
    have hinner : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖w‖ ^ 2) (2 * t * ‖w‖ ^ 2) t := by
      have hsq := ((hasDerivAt_pow 2 t).mul_const (‖w‖ ^ 2)).const_add 1
      exact hsq.congr_deriv (by ring)
    have hsqpos : 1 + t ^ 2 * ‖w‖ ^ 2 ≠ 0 := by nlinarith [sq_nonneg t, sq_nonneg ‖w‖]
    refine (hinner.sqrt hsqpos).congr_deriv ?_
    have hr0 : r t ≠ 0 := (hr_pos t).ne'
    dsimp only [r] at hr0 ⊢
    field_simp [hr0]
  have hφ_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (r s ^ (n - 1))⁻¹)
      (-((n - 1 : ℕ) : ℝ) * (r t ^ (n + 1))⁻¹ * (t * ‖w‖ ^ 2)) t := by
    intro t
    have hpow : HasDerivAt (fun s : ℝ => r s ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * r t ^ (n - 2) * (t * ‖w‖ ^ 2 / r t)) t := by
      have hp : HasDerivAt (fun s : ℝ => r s ^ (n - 1))
          (((n - 1 : ℕ) : ℝ) * r t ^ (n - 1 - 1) * (t * ‖w‖ ^ 2 / r t)) t :=
        (hr_deriv t).pow (n - 1)
      have hsub : n - 1 - 1 = n - 2 := by omega
      exact hp.congr_deriv (by rw [hsub])
    have hinv := hpow.inv (pow_ne_zero _ (hr_pos t).ne')
    refine hinv.congr_deriv ?_
    have hr0 : r t ≠ 0 := (hr_pos t).ne'
    have h1 : r t ^ (n + 1) = r t ^ (n - 1) * r t ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have h2 : r t ^ (n - 1) = r t ^ (n - 2) * r t := by
      rw [← pow_succ]; congr 1; omega
    rw [h1, h2]
    field_simp [hr0]
  have hfirst : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have heq : ψ = fun s => r s + ε * ((r s ^ (n - 1))⁻¹ * (((a + (s : ℂ) * b) ^ n).re)) := by
      ext s; rw [hψ_eq s]; ring
    rw [heq]
    have hprod := (hφ_deriv t).mul (q54 n a b t)
    exact ((hr_deriv t).add (hprod.const_mul ε)).congr_deriv (by dsimp only [ψ'])
  refine ⟨hfirst, ?_⟩
  have hr0 : r 0 = 1 := by simp [r]
  have hd1 : HasDerivAt (fun t : ℝ => t * ‖w‖ ^ 2 / r t) (‖w‖ ^ 2) 0 := by
    have hnum : HasDerivAt (fun t : ℝ => t * ‖w‖ ^ 2) (‖w‖ ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (‖w‖ ^ 2)
    have hd := hnum.div (hr_deriv 0) (hr_pos 0).ne'
    exact hd.congr_deriv (by simp [hr0])
  have hd2 : HasDerivAt (fun t : ℝ =>
      -((n - 1 : ℕ) : ℝ) * (r t ^ (n + 1))⁻¹ * (t * ‖w‖ ^ 2) * (((a + (t : ℂ) * b) ^ n).re))
      (-((n - 1 : ℕ) : ℝ) * ‖w‖ ^ 2 * (a ^ n).re) 0 := by
    have hA : HasDerivAt (fun t : ℝ => (r t ^ (n + 1))⁻¹) (0 : ℝ) 0 := by
      have hp := ((hr_deriv 0).pow (n + 1)).inv (pow_ne_zero _ (hr_pos 0).ne')
      exact hp.congr_deriv (by simp [hr0])
    have hB : HasDerivAt (fun t : ℝ => t * ‖w‖ ^ 2) (‖w‖ ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (‖w‖ ^ 2)
    have hAB := (hA.const_mul (-((n - 1 : ℕ) : ℝ))).mul hB
    have hABC := hAB.mul (q54 n a b 0)
    exact hABC.congr_deriv (by simp [hr0])
  have hd3 : HasDerivAt (fun t : ℝ =>
      (r t ^ (n - 1))⁻¹ * (((n : ℂ) * (a + (t : ℂ) * b) ^ (n - 1) * b).re))
      (((n : ℂ) * ((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b ^ 2).re) 0 := by
    have hq2 : HasDerivAt (fun t : ℝ => (((n : ℂ) * (a + (t : ℂ) * b) ^ (n - 1) * b).re))
        (((n : ℂ) * ((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b ^ 2).re) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => a + (s : ℂ) * b) b 0 := by
        simpa using (h1.mul_const b).const_add a
      have h3 : HasDerivAt (fun s : ℝ => (a + (s : ℂ) * b) ^ (n - 1))
          (((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b) 0 := by
        have hp : HasDerivAt (fun s : ℝ => (a + (s : ℂ) * b) ^ (n - 1))
            (((n - 1 : ℕ) : ℂ) * (a + ((0 : ℝ) : ℂ) * b) ^ (n - 1 - 1) * b) 0 :=
          h2.pow (n - 1)
        have hsub : n - 1 - 1 = n - 2 := by omega
        exact hp.congr_deriv (by rw [hsub]; simp)
      have h4 := ((h3.const_mul (n : ℂ)).mul_const b)
      have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h4
      refine h5.congr_deriv ?_
      change (((n : ℂ) * (((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b) * b)).re = _
      congr 1
      ring
    have hprod := (hφ_deriv 0).mul hq2
    exact hprod.congr_deriv (by simp [hr0])
  exact (hd1.add ((hd2.add hd3).const_mul ε)).congr_deriv (by ring)

private lemma q56 {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) {z : E3} (hz : z ≠ 0) (v : E3) :
    let u : E3 := ‖z‖⁻¹ • z
    let α : ℝ := ⟪v, u⟫
    let w : E3 := v - α • u
    let a : ℂ := (ofLp u 0 : ℂ) + Complex.I * (ofLp u 1 : ℂ)
    let b : ℂ := (ofLp w 0 : ℂ) + Complex.I * (ofLp w 1 : ℂ)
    HasDerivAt (fun s : ℝ => q48 n ε (z + s • v))
      (α * (1 + ε * (a ^ n).re) + ε * (((n : ℂ) * a ^ (n - 1) * b).re)) 0 ∧
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => q48 n ε (z + t • v)) s)
      ((‖w‖ ^ 2 + ε * (-((n - 1 : ℕ) : ℝ) * ‖w‖ ^ 2 * (a ^ n).re +
        ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b ^ 2).re)) / ‖z‖) 0 := by
  intro u α w a b
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hzpos.ne']
  have huw : ⟪w, u⟫ = 0 := by
    simp only [w, α, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one, sub_self]
  have hreparam : ∀ s : ℝ, 0 < ‖z‖ + s * α →
      q48 n ε (z + s • v) = (‖z‖ + s * α) * q48 n ε (u + (s / (‖z‖ + s * α)) • w) := by
    intro s hs
    have hvec : z + s • v = (‖z‖ + s * α) • (u + (s / (‖z‖ + s * α)) • w) := by
      have hzu : ‖z‖ • u = z := by simp [u, smul_smul, hzpos.ne']
      have hv : v = α • u + w := by simp [w]
      have h1 : z + s • v = (‖z‖ + s * α) • u + s • w := by
        calc z + s • v = z + s • (α • u + w) := by rw [hv]
          _ = ‖z‖ • u + (s * α) • u + s • w := by
              conv_lhs => rw [← hzu]
              rw [smul_add, smul_smul s α u, add_assoc]
          _ = (‖z‖ + s * α) • u + s • w := by rw [add_smul]
      have h2 : (‖z‖ + s * α) • (u + (s / (‖z‖ + s * α)) • w) = (‖z‖ + s * α) • u + s • w := by
        calc (‖z‖ + s * α) • (u + (s / (‖z‖ + s * α)) • w)
            = (‖z‖ + s * α) • u + (‖z‖ + s * α) • ((s / (‖z‖ + s * α)) • w) := smul_add _ _ _
          _ = (‖z‖ + s * α) • u + ((‖z‖ + s * α) * (s / (‖z‖ + s * α))) • w := by
              rw [smul_smul (‖z‖ + s * α) (s / (‖z‖ + s * α)) w]
          _ = (‖z‖ + s * α) • u + s • w := by rw [mul_div_cancel₀ _ hs.ne']
      rw [h1, h2]
    rw [hvec, q52 hn ε hs.le]
  have hnbhd : {s : ℝ | 0 < ‖z‖ + s * α} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds
      (by simpa using hzpos)
  let ψ : ℝ → ℝ := fun t => q48 n ε (u + t • w)
  let r : ℝ → ℝ := fun t => Real.sqrt (1 + t ^ 2 * ‖w‖ ^ 2)
  let ψ' : ℝ → ℝ := fun t =>
    t * ‖w‖ ^ 2 / r t +
      ε * (-((n - 1 : ℕ) : ℝ) * (r t ^ (n + 1))⁻¹ * (t * ‖w‖ ^ 2) *
            (((a + (t : ℂ) * b) ^ n).re) +
          (r t ^ (n - 1))⁻¹ * (((n : ℂ) * (a + (t : ℂ) * b) ^ (n - 1) * b).re))
  have hψ := q55 hn ε hu huw
  have hρ_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => ‖z‖ + t * α) α s := fun s => by
    simpa using ((hasDerivAt_id s).mul_const α).const_add ‖z‖
  have hτ_deriv : ∀ s : ℝ, 0 < ‖z‖ + s * α →
      HasDerivAt (fun t : ℝ => t / (‖z‖ + t * α)) (‖z‖ / (‖z‖ + s * α) ^ 2) s := by
    intro s hs
    exact ((hasDerivAt_id s).div (hρ_deriv s) hs.ne').congr_deriv (by
      simp only [id_eq]; field_simp [hs.ne']; ring)
  have hF_deriv : ∀ s : ℝ, 0 < ‖z‖ + s * α →
      HasDerivAt (fun t : ℝ => q48 n ε (z + t • v))
        (α * ψ (s / (‖z‖ + s * α)) + (‖z‖ / (‖z‖ + s * α)) * ψ' (s / (‖z‖ + s * α))) s := by
    intro s hs
    have hopen : {t : ℝ | 0 < ‖z‖ + t * α} ∈ 𝓝 s :=
      (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds hs
    have hcomp : HasDerivAt (fun t : ℝ => ψ (t / (‖z‖ + t * α)))
        (ψ' (s / (‖z‖ + s * α)) * (‖z‖ / (‖z‖ + s * α) ^ 2)) s :=
      (hψ.1 _).comp s (hτ_deriv s hs)
    have hprod := (hρ_deriv s).mul hcomp
    have hprod' : HasDerivAt (fun t : ℝ => (‖z‖ + t * α) * ψ (t / (‖z‖ + t * α)))
        (α * ψ (s / (‖z‖ + s * α)) + (‖z‖ / (‖z‖ + s * α)) * ψ' (s / (‖z‖ + s * α))) s :=
      hprod.congr_deriv (by field_simp [hs.ne'])
    exact hprod'.congr_of_eventuallyEq (Filter.eventually_of_mem hopen fun t ht => hreparam t ht)
  have hψ0 : ψ 0 = 1 + ε * (a ^ n).re := by
    dsimp only [ψ]
    have hu' : u ∈ Metric.sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.mpr hu
    simpa [q34, a] using q51 n ε ⟨u, hu'⟩
  have hψ'0 : ψ' 0 = ε * (((n : ℂ) * a ^ (n - 1) * b).re) := by
    simp [ψ', r]
  constructor
  · have h0 := hF_deriv 0 (by simpa using hzpos)
    simpa [hψ0, hψ'0, div_self hzpos.ne'] using h0
  · have hderiv_eq : (fun s : ℝ => deriv (fun t : ℝ => q48 n ε (z + t • v)) s) =ᶠ[𝓝 0]
        (fun s : ℝ => α * ψ (s / (‖z‖ + s * α)) + (‖z‖ / (‖z‖ + s * α)) * ψ' (s / (‖z‖ + s * α))) :=
      Filter.eventually_of_mem hnbhd fun s hs => (hF_deriv s hs).deriv
    have hτ0 : (0 : ℝ) / (‖z‖ + 0 * α) = 0 := by simp
    have hA : HasDerivAt (fun s : ℝ => α * ψ (s / (‖z‖ + s * α)))
        (α * (ψ' 0 * (‖z‖ / ‖z‖ ^ 2))) 0 := by
      have hcomp := (hτ0.symm ▸ hψ.1 0 : HasDerivAt ψ (ψ' 0) (0 / (‖z‖ + 0 * α))).comp 0
        (hτ_deriv 0 (by simpa using hzpos))
      simpa using hcomp.const_mul α
    have hB1 : HasDerivAt (fun s : ℝ => ‖z‖ / (‖z‖ + s * α)) (-‖z‖ * α / ‖z‖ ^ 2) 0 := by
      have hinv := (hρ_deriv 0).inv (by simpa using hzpos.ne')
      exact (hinv.const_mul ‖z‖).congr_deriv (by simp; ring)
    have hB2 : HasDerivAt (fun s : ℝ => ψ' (s / (‖z‖ + s * α)))
        ((‖w‖ ^ 2 + ε * (-((n - 1 : ℕ) : ℝ) * ‖w‖ ^ 2 * (a ^ n).re +
          ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b ^ 2).re)) * (‖z‖ / ‖z‖ ^ 2)) 0 := by
      have hcomp := (hτ0.symm ▸ hψ.2 : HasDerivAt ψ' _ (0 / (‖z‖ + 0 * α))).comp 0
        (hτ_deriv 0 (by simpa using hzpos))
      exact hcomp.congr_deriv (by simp only [a, b, zero_mul, add_zero])
    have hB := hB1.mul hB2
    have htot := hA.add hB
    refine (htot.congr_of_eventuallyEq hderiv_eq).congr_deriv ?_
    simp only [zero_div, zero_mul, add_zero]
    field_simp [hzpos.ne']
    ring

private lemma q57 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / (n : ℝ) ^ 2) {z : E3} (hz : z ≠ 0) (v : E3) :
    0 ≤ deriv (fun s : ℝ => deriv (fun t : ℝ => q48 n ε (z + t • v)) s) 0 := by
  have hd := (q56 hn ε hz v).2.deriv
  rw [hd]
  set u : E3 := ‖z‖⁻¹ • z
  set α : ℝ := ⟪v, u⟫
  set w : E3 := v - α • u
  set a : ℂ := (ofLp u 0 : ℂ) + Complex.I * (ofLp u 1 : ℂ)
  set b : ℂ := (ofLp w 0 : ℂ) + Complex.I * (ofLp w 1 : ℂ)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hzpos.ne']
  have ha : ‖a‖ ≤ 1 := by simpa [hu] using q39 u
  have hb : ‖b‖ ≤ ‖w‖ := q39 w
  have hterm1 : |(a ^ n).re| ≤ 1 := by
    calc |(a ^ n).re| ≤ ‖a ^ n‖ := Complex.abs_re_le_norm _
      _ = ‖a‖ ^ n := norm_pow _ _
      _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg _) ha n
      _ = 1 := one_pow n
  have hterm2 : |((n : ℂ) * ((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b ^ 2).re| ≤
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ‖w‖ ^ 2 := by
    calc |((n : ℂ) * ((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b ^ 2).re|
        ≤ ‖(n : ℂ) * ((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b ^ 2‖ := Complex.abs_re_le_norm _
      _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ‖a‖ ^ (n - 2) * ‖b‖ ^ 2 := by
          simp [norm_pow]
      _ ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) * 1 * ‖w‖ ^ 2 := by
          have ha_pow : ‖a‖ ^ (n - 2) ≤ 1 := by
            simpa using pow_le_pow_left₀ (norm_nonneg _) ha (n - 2)
          have hb_sq : ‖b‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
          have hab_mul : ‖a‖ ^ (n - 2) * ‖b‖ ^ 2 ≤ 1 * ‖w‖ ^ 2 :=
            mul_le_mul ha_pow hb_sq (sq_nonneg _) zero_le_one
          have hnn : 0 ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by positivity
          calc (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ‖a‖ ^ (n - 2) * ‖b‖ ^ 2
              = ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * (‖a‖ ^ (n - 2) * ‖b‖ ^ 2) := by ring
            _ ≤ ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * (1 * ‖w‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hab_mul hnn
            _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * 1 * ‖w‖ ^ 2 := by ring
      _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ‖w‖ ^ 2 := by simp
  have hbound : -((n - 1 : ℕ) : ℝ) * ‖w‖ ^ 2 * (a ^ n).re +
      ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b ^ 2).re ≥
      -((n : ℝ) ^ 2) * ‖w‖ ^ 2 := by
    have h1 := (abs_le.mp hterm1).2
    have h2 := (abs_le.mp hterm2).1
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      simp [Nat.cast_sub this]
    have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hmul1 : ((n : ℝ) - 1) * ‖w‖ ^ 2 * (a ^ n).re ≤ ((n : ℝ) - 1) * ‖w‖ ^ 2 := by
      have hnn : 0 ≤ ((n : ℝ) - 1) * ‖w‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      nlinarith
    have hmul2 : -((n : ℝ) * ((n : ℝ) - 1) * ‖w‖ ^ 2) ≤
        ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * a ^ (n - 2) * b ^ 2).re := by
      have : -((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ‖w‖ ^ 2) = -((n : ℝ) * ((n : ℝ) - 1) * ‖w‖ ^ 2) := by
        rw [hn1]
      linarith
    have hsum_alg : -(((n : ℝ) - 1) * ‖w‖ ^ 2) + -((n : ℝ) * ((n : ℝ) - 1) * ‖w‖ ^ 2) =
        -((n : ℝ) ^ 2 - 1) * ‖w‖ ^ 2 := by ring
    rw [hn1]
    nlinarith [sq_nonneg ‖w‖]
  apply div_nonneg _ hzpos.le
  have hεn : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    exact (le_div_iff₀ hn2pos).mp hε
  nlinarith [sq_nonneg ‖w‖]

private lemma q58 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / (n : ℝ) ^ 2) (x y : E3) :
    q48 n ε (x + y) ≤ q48 n ε x + q48 n ε y := by
  have hε1 : ε ≤ 1 := by
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact hε.trans (div_le_one_of_le₀ hn2 (by positivity))
  by_cases hx : x = 0
  · subst hx; simp [q48]
  by_cases hy : y = 0
  · subst hy; simp [q48]
  by_cases hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ≠ 0
  · let γ : ℝ → ℝ := fun t => q48 n ε ((1 - t) • x + t • y)
    have hshift : ∀ t : ℝ, (1 - t) • x + t • y = x + t • (y - x) := fun t => by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hshift2 : ∀ t s : ℝ, (1 - (t + s)) • x + (t + s) • y =
        ((1 - t) • x + t • y) + s • (y - x) := fun t s => by
      rw [hshift (t + s), hshift t, add_smul, add_assoc]
    have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t := by
      intro t ht
      have h := (q56 hn ε (hseg t ht) (y - x)).1
      have hfun : (fun s => q48 n ε (((1 - t) • x + t • y) + s • (y - x))) = fun s => γ (t + s) := by
        ext s; simp [γ, hshift2]
      rw [hfun] at h
      have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
      have hsub0 : t - t = 0 := sub_self t
      have h' := HasDerivAt.comp t (hsub0.symm ▸ h) hsub
      have heq : ((fun s => γ (t + s)) ∘ fun s => s - t) = γ := by ext s; simp
      rw [heq] at h'
      exact h'.differentiableAt
    have hd2 : ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (deriv γ) t ∧ 0 ≤ deriv (deriv γ) t := by
      intro t ht
      have h := (q56 hn ε (hseg t ht) (y - x)).2
      have hderiv_shift : ∀ s : ℝ, deriv (fun u => q48 n ε (((1 - t) • x + t • y) + u • (y - x))) s =
          deriv γ (t + s) := by
        intro s
        have hfun : (fun u => q48 n ε (((1 - t) • x + t • y) + u • (y - x))) =
            fun u => γ (t + u) := by ext u; simp [γ, hshift2]
        rw [hfun, deriv_comp_const_add]
      simp_rw [hderiv_shift] at h
      have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
      have hsub0 : t - t = 0 := sub_self t
      have h' := HasDerivAt.comp t (hsub0.symm ▸ h) hsub
      have heq : ((fun s => deriv γ (t + s)) ∘ fun s => s - t) = deriv γ := by ext s; simp
      rw [heq] at h'
      refine ⟨h'.differentiableAt, ?_⟩
      have hval := q57 hn hε0 hε (hseg t ht) (y - x)
      simp_rw [hderiv_shift] at hval
      rw [h'.deriv, mul_one, ← h.deriv]
      exact hval
    have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) γ :=
      convexOn_of_deriv2_nonneg (convex_Icc 0 1)
        (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd1 t (interior_subset ht)).differentiableWithinAt)
        (fun t ht => (hd2 t (interior_subset ht)).1.differentiableWithinAt)
        (fun t ht => (hd2 t (interior_subset ht)).2)
    have hmid := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hhalf : γ (1 / 2) = (1 / 2 : ℝ) * q48 n ε (x + y) := by
      dsimp only [γ]
      have hvec : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) := by
        rw [smul_add]; norm_num
      rw [hvec, q52 hn ε (by norm_num)]
    have h0 : γ 0 = q48 n ε x := by simp [γ]
    have h1 : γ 1 = q48 n ε y := by simp [γ]
    rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 by norm_num, hhalf, h0, h1] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  · push Not at hseg
    rcases hseg with ⟨t, ⟨ht0, ht1⟩, hzero⟩
    have ht0' : 0 < t := by
      rcases eq_or_lt_of_le ht0 with rfl | h
      · simp at hzero; exact absurd hzero hx
      · exact h
    have ht1' : t < 1 := by
      rcases eq_or_lt_of_le ht1 with rfl | h
      · simp at hzero; exact absurd hzero hy
      · exact h
    have hy_eq : y = -(((1 - t) / t) • x) := by
      have h1 : t • y = -((1 - t) • x) := eq_neg_of_add_eq_zero_right hzero
      calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht0'.ne', one_smul]
        _ = t⁻¹ • (-((1 - t) • x)) := by rw [h1]
        _ = -(((1 - t) / t) • x) := by rw [smul_neg, smul_smul, div_eq_inv_mul]
    set c : ℝ := (1 - t) / t
    have hc : 0 < c := div_pos (sub_pos.mpr ht1') ht0'
    have hHx : 0 ≤ q48 n ε x := by nlinarith [(q53 hn hε0 x).1, norm_nonneg x]
    have hHy : 0 ≤ q48 n ε y := by nlinarith [(q53 hn hε0 y).1, norm_nonneg y]
    by_cases hc1 : c ≤ 1
    · have hxy : x + y = (1 - c) • x := by
        rw [hy_eq, sub_smul, one_smul]; abel
      rw [hxy, q52 hn ε (sub_nonneg.mpr hc1)]
      nlinarith
    · push Not at hc1
      have hxy : x + y = ((c - 1) / c) • y := by
        have hx_eq : x = -(c⁻¹ • y) := by
          rw [hy_eq, smul_neg, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, neg_neg]
        rw [hx_eq, sub_div, div_self hc.ne', sub_smul, one_smul, one_div]
        abel
      have hcoef : 0 ≤ (c - 1) / c := div_nonneg (by linarith) hc.le
      have hcoef1 : (c - 1) / c ≤ 1 := by
        rw [div_le_one hc]; linarith
      rw [hxy, q52 hn ε hcoef]
      nlinarith

/-! #### The convex body `q59 n ε` and its support function -/

private def q59 (n : ℕ) (ε : ℝ) : Set E3 :=
  {x : E3 | ∀ v : E3, ⟪x, v⟫ ≤ q48 n ε v}

private lemma q60 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) :
    Metric.closedBall (0 : E3) (1 - ε) ⊆ q59 n ε := by
  intro x hx v
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  calc ⟪x, v⟫ ≤ ‖x‖ * ‖v‖ := real_inner_le_norm x v
    _ ≤ (1 - ε) * ‖v‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg v)
    _ ≤ q48 n ε v := (q53 hn hε0 v).1

private lemma q61 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) :
    q59 n ε ⊆ Metric.closedBall (0 : E3) (1 + ε) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · subst hx0; simp; linarith
  · have h1 : ‖x‖ ^ 2 ≤ (1 + ε) * ‖x‖ := by
      calc ‖x‖ ^ 2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
        _ ≤ q48 n ε x := hx x
        _ ≤ (1 + ε) * ‖x‖ := (q53 hn hε0 x).2
    nlinarith [norm_pos_iff.mpr hx0]

private lemma q62 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsConvexBody (q59 n ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab v
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have h1 : a * ⟪x, v⟫ ≤ a * q48 n ε v := mul_le_mul_of_nonneg_left (hx v) ha
    have h2 : b * ⟪y, v⟫ ≤ b * q48 n ε v := mul_le_mul_of_nonneg_left (hy v) hb
    have h3 : a * q48 n ε v + b * q48 n ε v = q48 n ε v := by rw [← add_mul, hab, one_mul]
    linarith
  · have hclosed : IsClosed (q59 n ε) := by
      have heq : q59 n ε = ⋂ v : E3, {x : E3 | ⟪x, v⟫ ≤ q48 n ε v} := by ext x; simp [q59]
      rw [heq]
      exact isClosed_iInter fun v => isClosed_le (continuous_id.inner continuous_const) continuous_const
    exact (isCompact_closedBall (0 : E3) (1 + ε)).of_isClosed_subset hclosed
      (q61 hn hε0)
  · refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 - ε), ?_, Metric.isOpen_ball, ?_⟩⟩
    · exact Metric.ball_subset_closedBall.trans (q60 hn hε0)
    · simp; linarith

private lemma q63 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Metric.hausdorffDist (q59 n ε) unitBall ≤ ε := by
  refine Metric.hausdorffDist_le_of_mem_dist hε0 ?_ ?_
  · intro x hx
    have hxb : ‖x‖ ≤ 1 + ε := by
      simpa [Metric.mem_closedBall, dist_zero_right] using q61 hn hε0 hx
    by_cases hx1 : ‖x‖ ≤ 1
    · exact ⟨x, by simpa [unitBall, Metric.mem_closedBall, dist_zero_right] using hx1, by simpa⟩
    · push Not at hx1
      have hxpos : 0 < ‖x‖ := by linarith
      refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
      · simp [unitBall, Metric.mem_closedBall, dist_zero_right, norm_smul, hxpos.ne']
      · rw [dist_eq_norm]
        have hsub : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by
          rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hx1.le)]
        rw [sub_mul, one_mul, inv_mul_cancel₀ hxpos.ne']
        linarith
  · intro y hy
    have hy1 : ‖y‖ ≤ 1 := by simpa [unitBall, Metric.mem_closedBall, dist_zero_right] using hy
    refine ⟨(1 - ε) • y, q60 hn hε0 ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    · rw [dist_eq_norm]
      have hsub : y - (1 - ε) • y = ε • y := by rw [sub_smul, one_smul]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hε0]
      nlinarith

private lemma q64 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (n : ℝ) ^ 2) (u : S2) :
    supportFun (q59 n ε) u.1 = 1 + ε * MvPolynomial.eval (ofLp u.1) (q29 n) := by
  have hε1 : ε < 1 := by
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have : 1 / (n : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hune : u.1 ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  let a : ℂ := (ofLp u.1 0 : ℂ) + Complex.I * (ofLp u.1 1 : ℂ)
  let c : ℂ := (n : ℂ) * a ^ (n - 1)
  let x0 : E3 := (1 + ε * (1 - (n : ℝ)) * (a ^ n).re) • u.1 +
    ε • toLp 2 ![c.re, -c.im, 0]
  have hx0_inner : ∀ v : E3,
      ⟪x0, v⟫ = ⟪v, u.1⟫ * (1 + ε * (a ^ n).re) +
        ε * (c * (((ofLp (v - ⟪v, u.1⟫ • u.1) 0 : ℂ) +
          Complex.I * (ofLp (v - ⟪v, u.1⟫ • u.1) 1 : ℂ)))).re := by
    intro v
    have hca : (c * a).re = (n : ℝ) * (a ^ n).re := by
      have hpow : c * a = (n : ℂ) * a ^ n := by
        dsimp only [c]
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      simp
    have hcv : ⟪toLp 2 ![c.re, -c.im, 0], v⟫ =
        (c * ((ofLp v 0 : ℂ) + Complex.I * (ofLp v 1 : ℂ))).re := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three, Complex.mul_re]
      ring
    have hcw : (c * (((ofLp (v - ⟪v, u.1⟫ • u.1) 0 : ℂ) +
          Complex.I * (ofLp (v - ⟪v, u.1⟫ • u.1) 1 : ℂ)))).re =
        (c * ((ofLp v 0 : ℂ) + Complex.I * (ofLp v 1 : ℂ))).re - ⟪v, u.1⟫ * (c * a).re := by
      have hsplit : ((ofLp (v - ⟪v, u.1⟫ • u.1) 0 : ℂ) +
          Complex.I * (ofLp (v - ⟪v, u.1⟫ • u.1) 1 : ℂ)) =
          ((ofLp v 0 : ℂ) + Complex.I * (ofLp v 1 : ℂ)) - (⟪v, u.1⟫ : ℂ) * a := by
        simp only [a, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [hsplit, mul_sub, Complex.sub_re]
      congr 1
      have : c * ((⟪v, u.1⟫ : ℂ) * a) = (⟪v, u.1⟫ : ℂ) * (c * a) := by ring
      rw [this, Complex.re_ofReal_mul]
    rw [hcw, hca]
    simp only [x0, inner_add_left, inner_smul_left, RCLike.conj_to_real, hcv, real_inner_comm u.1 v]
    ring
  have hx0_u : ⟪x0, u.1⟫ = q48 n ε u.1 := by
    rw [hx0_inner u.1, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, sub_self]
    simp [q51, q34, a]
  have hx0_mem : x0 ∈ q59 n ε := by
    intro v
    have hderiv := (q56 hn ε hune (v - u.1)).1
    have hu_eq : ‖u.1‖⁻¹ • u.1 = u.1 := by simp [hu]
    rw [hu_eq] at hderiv
    have hderiv' : HasDerivAt (fun s : ℝ => q48 n ε (u.1 + s • (v - u.1))) ⟪x0, v - u.1⟫ 0 := by
      convert hderiv using 1
      exact hx0_inner (v - u.1)
    have hslope : ∀ s ∈ Ioo (0 : ℝ) 1,
        (q48 n ε (u.1 + s • (v - u.1)) - q48 n ε u.1) / s ≤ q48 n ε v - q48 n ε u.1 := by
      intro s ⟨hs0, hs1⟩
      have hvec : u.1 + s • (v - u.1) = (1 - s) • u.1 + s • v := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hle : q48 n ε (u.1 + s • (v - u.1)) ≤ (1 - s) * q48 n ε u.1 + s * q48 n ε v := by
        rw [hvec]
        calc q48 n ε ((1 - s) • u.1 + s • v)
            ≤ q48 n ε ((1 - s) • u.1) + q48 n ε (s • v) := q58 hn hε0 hε _ _
          _ = (1 - s) * q48 n ε u.1 + s * q48 n ε v := by
              rw [q52 hn ε (by linarith), q52 hn ε hs0.le]
      rw [div_le_iff₀ hs0]
      linarith
    have htend : Tendsto (fun s : ℝ => (q48 n ε (u.1 + s • (v - u.1)) - q48 n ε u.1) / s)
        (𝓝[>] 0) (𝓝 ⟪x0, v - u.1⟫) := by
      have h0 := hderiv'.tendsto_slope_zero_right
      refine h0.congr fun s => ?_
      simp [div_eq_inv_mul]
    have hle_lim : ⟪x0, v - u.1⟫ ≤ q48 n ε v - q48 n ε u.1 := by
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact hslope s hs
    rw [inner_sub_right, hx0_u] at hle_lim
    linarith
  rw [← q51 n ε u]
  apply le_antisymm
  · refine csSup_le ⟨⟪x0, u.1⟫, x0, hx0_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx u.1
  · rw [← hx0_u]
    refine le_csSup ?_ ⟨x0, hx0_mem, rfl⟩
    refine ⟨q48 n ε u.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx u.1

/-! #### Elementary trig inequalities and volume upper bound for `q59 n ε` -/

private lemma q65 (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith

private lemma q66 (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_le]
  have h1 := q65 x
  have h2 := Real.cos_le_one x
  constructor <;> linarith

private lemma q67 {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  let g : ℝ → ℝ := fun s => Real.sin s - s + s ^ 3 / 6
  let g' : ℝ → ℝ := fun s => Real.cos s - 1 + s ^ 2 / 2
  have hg' : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
    have h1 := Real.hasDerivAt_sin s
    have h2 := hasDerivAt_id s
    have h3 := (hasDerivAt_pow 3 s).div_const 6
    exact ((h1.sub h2).add h3).congr_deriv (by dsimp only [g']; ring)
  have hnonneg : ∀ s : ℝ, 0 ≤ g' s := fun s => by
    dsimp only [g']; linarith [q65 s]
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun s => (hg' s).differentiableAt)
    (fun s => by rw [(hg' s).deriv]; exact hnonneg s)
  have h0 : g 0 ≤ g t := hmono ht
  simp only [g, Real.sin_zero] at h0
  linarith

private lemma q68 (x : ℝ) : x ^ 2 - x ^ 4 / 6 ≤ x * Real.sin x := by
  by_cases hx : 0 ≤ x
  · nlinarith [q67 hx]
  · push Not at hx
    have h := q67 (t := -x) (by linarith)
    rw [Real.sin_neg] at h
    nlinarith

private lemma q69 (R : S2 → ℝ) (hRc : Continuous R) (hRpos : ∀ u : S2, 0 < R u) :
    (volume {x : E3 | ∃ hx : x ≠ 0,
      ‖x‖ ≤ R ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.mpr hx).ne']⟩}).toReal =
    (volume unitBall).toReal * ∫ u : S2, (R u) ^ 3 ∂σ := by
  let S : Set E3 := {x : E3 | ∃ hx : x ≠ 0,
    ‖x‖ ≤ R ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.mpr hx).ne']⟩}
  let T : Set (S2 × Ioi (0 : ℝ)) := {p | p.2.1 ≤ R p.1}
  have hTm : MeasurableSet T :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) (hRc.comp continuous_fst) |>.measurableSet
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp [E3]
  rw [hdim] at hmp
  have hpre : ((↑) '' (homeomorphUnitSphereProd E3 ⁻¹' T) : Set E3) = S := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
      refine ⟨hy, ?_⟩
      have hfst : ((homeomorphUnitSphereProd E3 ⟨y, hy⟩).1 : S2) =
          ⟨‖y‖⁻¹ • y, by simp [norm_smul, (norm_pos_iff.mpr hy).ne']⟩ :=
        Subtype.ext (by simp [homeomorphUnitSphereProd_apply_fst_coe])
      have hsnd : ((homeomorphUnitSphereProd E3 ⟨y, hy⟩).2 : ℝ) = ‖y‖ := by
        simp [homeomorphUnitSphereProd_apply_snd_coe]
      change ((homeomorphUnitSphereProd E3 ⟨y, hy⟩).2 : ℝ) ≤
        R ((homeomorphUnitSphereProd E3 ⟨y, hy⟩).1) at hmem
      rwa [hfst, hsnd] at hmem
    · rintro ⟨hx, hle⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have hfst : ((homeomorphUnitSphereProd E3 ⟨x, hx⟩).1 : S2) =
          ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.mpr hx).ne']⟩ :=
        Subtype.ext (by simp [homeomorphUnitSphereProd_apply_fst_coe])
      have hsnd : ((homeomorphUnitSphereProd E3 ⟨x, hx⟩).2 : ℝ) = ‖x‖ := by
        simp [homeomorphUnitSphereProd_apply_snd_coe]
      change ((homeomorphUnitSphereProd E3 ⟨x, hx⟩).2 : ℝ) ≤
        R ((homeomorphUnitSphereProd E3 ⟨x, hx⟩).1)
      rwa [hfst, hsnd]
  have hvolS : volume S = (σ₀.prod (Measure.volumeIoiPow 2)) T := by
    rw [← hpre, ← (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E3)).compl).comap_apply]
    exact hmp.measure_preimage_emb (Homeomorph.measurableEmbedding _) T
  have hprod : (σ₀.prod (Measure.volumeIoiPow 2)) T =
      ∫⁻ u : S2, ENNReal.ofReal ((R u) ^ 3 / 3) ∂σ₀ := by
    rw [Measure.prod_apply hTm]
    refine lintegral_congr fun u => ?_
    have hsec : Prod.mk u ⁻¹' T = Iic ⟨R u, mem_Ioi.mpr (hRpos u)⟩ := by
      ext r; exact Iff.rfl
    rw [hsec]
    have hdiff : Iic (⟨R u, mem_Ioi.mpr (hRpos u)⟩ : Ioi (0 : ℝ)) =
        Iio ⟨R u, mem_Ioi.mpr (hRpos u)⟩ ∪ {⟨R u, mem_Ioi.mpr (hRpos u)⟩} :=
      Iio_union_right.symm
    have hnull : Measure.volumeIoiPow 2 ({⟨R u, mem_Ioi.mpr (hRpos u)⟩} : Set (Ioi (0 : ℝ))) = 0 := by
      rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton _)]
      have h0 : (Measure.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) volume)
          ({⟨R u, mem_Ioi.mpr (hRpos u)⟩} : Set (Ioi (0 : ℝ))) = 0 := by
        rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply,
          image_singleton, Real.volume_singleton]
      exact setLIntegral_measure_zero _ _ h0
    have hle1 : Measure.volumeIoiPow 2 (Iic ⟨R u, mem_Ioi.mpr (hRpos u)⟩) ≤
        Measure.volumeIoiPow 2 (Iio ⟨R u, mem_Ioi.mpr (hRpos u)⟩) := by
      rw [hdiff]
      exact (measure_union_le _ _).trans (by simp [hnull])
    have hle2 : Measure.volumeIoiPow 2 (Iio ⟨R u, mem_Ioi.mpr (hRpos u)⟩) ≤
        Measure.volumeIoiPow 2 (Iic ⟨R u, mem_Ioi.mpr (hRpos u)⟩) :=
      measure_mono Iio_subset_Iic_self
    rw [le_antisymm hle1 hle2, Measure.volumeIoiPow_apply_Iio]
    norm_num
  have hint : Integrable (fun u : S2 => (R u) ^ 3 / 3) σ₀ :=
    ((hRc.pow 3).div_const 3).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnonneg : ∀ u : S2, 0 ≤ (R u) ^ 3 / 3 := fun u => by positivity [hRpos u]
  rw [hvolS, hprod, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg), integral_div, q10σ₀_eq]
  have hball : (σ₀ Set.univ).toReal / 3 = (volume unitBall).toReal := by
    have h1 : σ₀ Set.univ = 3 * volume (Metric.ball (0 : E3) 1) := by
      simp [σ₀, E3]
    have h2 : volume (Metric.ball (0 : E3) 1) = volume unitBall := by
      rw [unitBall, EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_closedBall_fin_three]
    rw [h1, h2, ENNReal.toReal_mul]
    norm_num
  rw [mul_div_right_comm, hball]

private lemma q70 {n : ℕ} (hn : 2 ≤ n) :
    (4 : ℝ) ≤ (n : ℝ) ^ 2 ∧
    (16 : ℝ) ≤ (n : ℝ) ^ 4 ∧
    (1 : ℝ) ≤ (n : ℝ) ^ 6 ∧
    (n : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ 4 ∧
    (n : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h4 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have : (2 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hnR 4
    norm_num at this; exact this
  have h6 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have : (1 : ℝ) ^ 6 ≤ (n : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
    simpa using this
  have h24 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
    have : (n : ℝ) ^ 2 * 1 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have h14 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h12 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith
  exact ⟨h2, h4, h6, by linarith, by linarith⟩

private lemma q71 {A B : ℝ} (hA : |A| ≤ 1 / 8) (hB0 : 0 ≤ B) :
    1 + A - (7 / 4 : ℝ) * B ≤ (1 + A - (5 / 8 : ℝ) * B) * (1 - B) := by
  have h1 := (abs_le.mp hA).2
  nlinarith

private lemma q72 {n : ℕ} (hn : 2 ≤ n) {x : E3} (hxne : x ≠ 0)
    (hxK : x ∈ q59 n (1 / (16 * (n : ℝ) ^ 4))) :
    let ε : ℝ := 1 / (16 * (n : ℝ) ^ 4)
    let u : S2 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.mpr hxne).ne']⟩
    ‖x‖ ≤ 1 + ε * MvPolynomial.eval (ofLp u.1) (q29 n) -
      (5 / 16 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2 := by
  intro ε u
  have hb := q70 hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_bound : ε ≤ 1 / 256 := by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [hb.2.1])
  set p : ℝ := MvPolynomial.eval (ofLp u.1) (q29 n)
  set q : ℝ := MvPolynomial.eval (ofLp u.1) (q30 n)
  have hp1 : |p| ≤ 1 := q40 n u
  have hq1 : |q| ≤ 1 := q41 n u
  have hq2 : q ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hq1).1, (abs_le.mp hq1).2]
  let α : ℝ := (n : ℝ) * ε * q
  let v : S2 := q5 (q7 α) u
  have hinner_uv : 1 - (n : ℝ) ^ 2 / 2 * ε ^ 2 * q ^ 2 ≤ ⟪u.1, v.1⟫ := by
    have hrot := q8 α u.1
    have hnorm : (ofLp u.1 0) ^ 2 + (ofLp u.1 1) ^ 2 + (ofLp u.1 2) ^ 2 = 1 := by
      have hu := mem_sphere_zero_iff_norm.mp u.2
      have hsq := EuclideanSpace.norm_sq_eq u.1
      rw [hu, one_pow, Fin.sum_univ_three] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      linarith
    have hdot : ⟪u.1, v.1⟫ = 1 - ((ofLp u.1 0) ^ 2 + (ofLp u.1 1) ^ 2) * (1 - Real.cos α) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three]
      change ofLp (rotVec (q7 α) u.1) 0 * ofLp u.1 0 +
        ofLp (rotVec (q7 α) u.1) 1 * ofLp u.1 1 +
        ofLp (rotVec (q7 α) u.1) 2 * ofLp u.1 2 = _
      rw [hrot.1, hrot.2.1, hrot.2.2]
      nlinarith
    have hcos := q65 α
    have hcos0 : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
    have hrho1 : (ofLp u.1 0) ^ 2 + (ofLp u.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ofLp u.1 2)]
    have h1 : ((ofLp u.1 0) ^ 2 + (ofLp u.1 1) ^ 2) * (1 - Real.cos α) ≤ α ^ 2 / 2 := by nlinarith
    have hα2 : α ^ 2 / 2 = (n : ℝ) ^ 2 / 2 * ε ^ 2 * q ^ 2 := by dsimp only [α]; ring
    linarith
  have hB_le : (n : ℝ) ^ 2 / 2 * ε ^ 2 * q ^ 2 ≤ 1 / 2 := by
    have h1 : (n : ℝ) ^ 2 * ε ^ 2 ≤ 1 / 256 := by
      dsimp only [ε]
      have : (n : ℝ) ^ 2 * (1 / (16 * (n : ℝ) ^ 4)) ^ 2 = 1 / (256 * (n : ℝ) ^ 6) := by
        field_simp; ring
      rw [this]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [hb.2.2.1])
    nlinarith
  have hxv : ‖x‖ * ⟪u.1, v.1⟫ ≤ 1 + ε * MvPolynomial.eval (ofLp v.1) (q29 n) := by
    have hxs : ‖x‖ • u.1 = x := by simp [u, smul_smul, (norm_pos_iff.mpr hxne).ne']
    have hsm : ‖x‖ * ⟪u.1, v.1⟫ = ⟪‖x‖ • u.1, v.1⟫ := (real_inner_smul_left u.1 v.1 ‖x‖).symm
    calc ‖x‖ * ⟪u.1, v.1⟫ = ⟪‖x‖ • u.1, v.1⟫ := hsm
      _ = ⟪x, v.1⟫ := by rw [hxs]
      _ ≤ q48 n ε v.1 := hxK v.1
      _ = 1 + ε * MvPolynomial.eval (ofLp v.1) (q29 n) := q51 n ε v
  have hpv : MvPolynomial.eval (ofLp v.1) (q29 n) ≤
      p - (n : ℝ) ^ 2 * ε * q ^ 2 + (n : ℝ) ^ 4 * ε ^ 2 / 2 * q ^ 2 +
        (n : ℝ) ^ 6 * ε ^ 3 / 6 * q ^ 2 := by
    have hrot : MvPolynomial.eval (ofLp v.1) (q29 n) =
        p * Real.cos ((n : ℝ) * α) - q * Real.sin ((n : ℝ) * α) :=
      q42 n α u.1
    rw [hrot]
    have hcos_term : p * Real.cos ((n : ℝ) * α) ≤ p + ((n : ℝ) * α) ^ 2 / 2 := by
      have h1 := q66 ((n : ℝ) * α)
      have h2 : |p * (Real.cos ((n : ℝ) * α) - 1)| ≤ ((n : ℝ) * α) ^ 2 / 2 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (Real.cos ((n : ℝ) * α) - 1)]
      linarith [(abs_le.mp h2).2]
    have hsin_term : (n : ℝ) ^ 2 * ε * q ^ 2 - (n : ℝ) ^ 6 * ε ^ 3 / 6 * q ^ 4 ≤
        q * Real.sin ((n : ℝ) * α) := by
      have hna : (n : ℝ) * α = (n : ℝ) ^ 2 * ε * q := by dsimp only [α]; ring
      have hms := q68 ((n : ℝ) * α)
      have hpos : (0 : ℝ) < (n : ℝ) ^ 2 * ε := by positivity
      have h1 : (n : ℝ) ^ 2 * ε * ((n : ℝ) ^ 2 * ε * q ^ 2 - (n : ℝ) ^ 6 * ε ^ 3 / 6 * q ^ 4) ≤
          (n : ℝ) ^ 2 * ε * (q * Real.sin ((n : ℝ) * α)) := by
        have hL : (n : ℝ) ^ 2 * ε * ((n : ℝ) ^ 2 * ε * q ^ 2 - (n : ℝ) ^ 6 * ε ^ 3 / 6 * q ^ 4) =
            ((n : ℝ) * α) ^ 2 - ((n : ℝ) * α) ^ 4 / 6 := by rw [hna]; ring
        have hR : (n : ℝ) ^ 2 * ε * (q * Real.sin ((n : ℝ) * α)) =
            ((n : ℝ) * α) * Real.sin ((n : ℝ) * α) := by rw [hna]; ring
        linarith
      exact le_of_mul_le_mul_left h1 hpos
    have hq4 : q ^ 4 ≤ q ^ 2 := by nlinarith [sq_nonneg q]
    have hq4_mul : (n : ℝ) ^ 6 * ε ^ 3 / 6 * q ^ 4 ≤ (n : ℝ) ^ 6 * ε ^ 3 / 6 * q ^ 2 :=
      mul_le_mul_of_nonneg_left hq4 (by positivity)
    have hna2 : ((n : ℝ) * α) ^ 2 / 2 = (n : ℝ) ^ 4 * ε ^ 2 / 2 * q ^ 2 := by
      dsimp only [α]; ring
    linarith
  have hε_err : (n : ℝ) ^ 4 * ε / 2 + (n : ℝ) ^ 6 * ε ^ 2 / 6 ≤ (1 / 8 : ℝ) * (n : ℝ) ^ 2 := by
    have h1 : (n : ℝ) ^ 4 * ε = 1 / 16 := by dsimp only [ε]; field_simp
    have h2 : (n : ℝ) ^ 6 * ε ^ 2 = 1 / (256 * (n : ℝ) ^ 2) := by
      dsimp only [ε]; field_simp; ring
    rw [h1, h2]
    have hinv : 1 / (256 * (n : ℝ) ^ 2) ≤ 1 / (256 * 4) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [hb.1])
    linarith [hb.1]
  have hnum : 1 + ε * MvPolynomial.eval (ofLp v.1) (q29 n) ≤
      1 + ε * p - (7 / 8 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * q ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hpv hε_pos.le
    have hmul_err : ((n : ℝ) ^ 4 * ε / 2 + (n : ℝ) ^ 6 * ε ^ 2 / 6) * (ε ^ 2 * q ^ 2) ≤
        ((1 / 8 : ℝ) * (n : ℝ) ^ 2) * (ε ^ 2 * q ^ 2) :=
      mul_le_mul_of_nonneg_right hε_err (mul_nonneg (sq_nonneg ε) (sq_nonneg q))
    have hrew : ε * (p - (n : ℝ) ^ 2 * ε * q ^ 2 + (n : ℝ) ^ 4 * ε ^ 2 / 2 * q ^ 2 +
        (n : ℝ) ^ 6 * ε ^ 3 / 6 * q ^ 2) =
        ε * p - (n : ℝ) ^ 2 * ε ^ 2 * q ^ 2 +
        ((n : ℝ) ^ 4 * ε / 2 + (n : ℝ) ^ 6 * ε ^ 2 / 6) * (ε ^ 2 * q ^ 2) := by ring
    linarith
  let A : ℝ := ε * p
  let B : ℝ := (n : ℝ) ^ 2 / 2 * ε ^ 2 * q ^ 2
  have hA : |A| ≤ 1 / 8 := by
    dsimp only [A]
    rw [abs_mul, abs_of_pos hε_pos]
    have : ε * |p| ≤ ε * 1 := mul_le_mul_of_nonneg_left hp1 hε_pos.le
    linarith
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hmul_le : 1 + A - (7 / 4 : ℝ) * B ≤ (1 + A - (5 / 8 : ℝ) * B) * (1 - B) :=
    q71 hA hB0
  have h1 : ‖x‖ * (1 - B) ≤ ‖x‖ * ⟪u.1, v.1⟫ :=
    mul_le_mul_of_nonneg_left hinner_uv (norm_nonneg x)
  have h2 : 1 + ε * p - (7 / 8 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * q ^ 2 = 1 + A - (7 / 4 : ℝ) * B := by
    dsimp only [A, B]; ring
  have hfinal : ‖x‖ * (1 - B) ≤ (1 + A - (5 / 8 : ℝ) * B) * (1 - B) :=
    h1.trans (hxv.trans (hnum.trans (h2.le.trans hmul_le)))
  have h1Bpos : 0 < 1 - B := by dsimp only [B]; linarith
  have hle_R : ‖x‖ ≤ 1 + A - (5 / 8 : ℝ) * B := le_of_mul_le_mul_right hfinal h1Bpos
  have hR_eq : 1 + A - (5 / 8 : ℝ) * B =
      1 + ε * p - (5 / 16 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * q ^ 2 := by dsimp only [A, B]; ring
  exact hR_eq ▸ hle_R

private lemma q73 : 0 < (volume unitBall).toReal := by
  rw [unitBall, EuclideanSpace.volume_closedBall_fin_three]
  norm_num
  rw [ENNReal.toReal_ofReal (by positivity)]
  positivity

private lemma q74 {n : ℕ} (hn : 2 ≤ n) :
    let ε : ℝ := 1 / (16 * (n : ℝ) ^ 4)
    (volume (q59 n ε)).toReal < (volume unitBall).toReal := by
  intro ε
  have hb := q70 hn
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_bound : ε ≤ 1 / 256 := by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [hb.2.1])
  have hnε_bound : (n : ℝ) ^ 2 * ε ^ 2 ≤ 1 / 256 := by
    dsimp only [ε]
    have : (n : ℝ) ^ 2 * (1 / (16 * (n : ℝ) ^ 4)) ^ 2 = 1 / (256 * (n : ℝ) ^ 6) := by
      field_simp; ring
    rw [this]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [hb.2.2.1])
  let R : S2 → ℝ := fun u =>
    1 + ε * MvPolynomial.eval (ofLp u.1) (q29 n) -
      (5 / 16 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2
  have hRc : Continuous R :=
    (continuous_const.add (continuous_const.mul (q46 (q29 n)))).sub
      (continuous_const.mul ((q46 (q30 n)).pow 2))
  have hRpos : ∀ u : S2, 0 < R u := by
    intro u
    have hp := (abs_le.mp (q40 n u)).1
    have hq := (abs_le.mp (q41 n u))
    have hq2 : (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2 ≤ 1 := by nlinarith
    dsimp only [R]
    nlinarith
  have hsub : q59 n ε \ {0} ⊆ {x : E3 | ∃ hx : x ≠ 0,
      ‖x‖ ≤ R ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.mpr hx).ne']⟩} := by
    rintro x ⟨hxK, hx0⟩
    exact ⟨hx0, q72 hn hx0 hxK⟩
  have hvol_le : (volume (q59 n ε)).toReal ≤ (volume unitBall).toReal * ∫ u : S2, (R u) ^ 3 ∂σ := by
    have hfin : volume {x : E3 | ∃ hx : x ≠ 0,
        ‖x‖ ≤ R ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.mpr hx).ne']⟩} < ∞ := by
      refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : E3) 2) ?_)
        (measure_closedBall_lt_top (x := (0 : E3)) (r := 2))
      rintro x ⟨hx, hle⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      let u : S2 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.mpr hx).ne']⟩
      have hp : MvPolynomial.eval (ofLp u.1) (q29 n) ≤ 1 := (abs_le.mp (q40 n u)).2
      have hRle : R u ≤ 2 := by
        dsimp only [R]
        have h1 : ε * MvPolynomial.eval (ofLp u.1) (q29 n) ≤ ε :=
          mul_le_of_le_one_right hε_pos.le hp
        have h2 : 0 ≤ (5 / 16 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 *
            (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2 := by positivity
        linarith
      exact hle.trans hRle
    have hK_eq : volume (q59 n ε) = volume (q59 n ε \ {0}) :=
      (measure_sdiff_null (measure_singleton (0 : E3))).symm
    rw [← q69 R hRc hRpos, hK_eq]
    exact ENNReal.toReal_mono hfin.ne (measure_mono hsub)
  have hcube_le : ∀ u : S2, (R u) ^ 3 ≤
      1 + 3 * ε * MvPolynomial.eval (ofLp u.1) (q29 n) +
      3 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 +
      ε ^ 3 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 -
      (25 / 32 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2 := by
    intro u
    set A : ℝ := ε * MvPolynomial.eval (ofLp u.1) (q29 n)
    set D : ℝ := (5 / 16 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2
    have hA : |A| ≤ 1 / 256 := by
      rw [abs_mul, abs_of_pos hε_pos]
      nlinarith [q40 n u]
    have hD0 : 0 ≤ D := by positivity
    have hD1 : D ≤ 1 / 256 := by
      have hq := q41 n u
      have hq2 : (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2 ≤ 1 := by
        nlinarith [(abs_le.mp hq).1, (abs_le.mp hq).2]
      dsimp only [D]
      nlinarith
    have hcoef : (5 / 2 : ℝ) ≤ 3 * (1 + A) ^ 2 - 3 * D * (1 + A) + D ^ 2 := by
      nlinarith [(abs_le.mp hA).1, (abs_le.mp hA).2, sq_nonneg D]
    have hexpand : (1 + A - D) ^ 3 =
        1 + 3 * A + 3 * A ^ 2 + A ^ 3 - D * (3 * (1 + A) ^ 2 - 3 * D * (1 + A) + D ^ 2) := by ring
    have hR_eq : R u = 1 + A - D := rfl
    rw [hR_eq, hexpand]
    have h1 : (5 / 2 : ℝ) * D ≤ D * (3 * (1 + A) ^ 2 - 3 * D * (1 + A) + D ^ 2) := by nlinarith
    have h2 : (5 / 2 : ℝ) * D =
        (25 / 32 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2 := by
      dsimp only [D]; ring
    have h3 : 1 + 3 * A + 3 * A ^ 2 + A ^ 3 =
        1 + 3 * ε * MvPolynomial.eval (ofLp u.1) (q29 n) +
        3 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 +
        ε ^ 3 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 := by dsimp only [A]; ring
    linarith
  have hint_c : ∀ (f : S2 → ℝ), Continuous f → Integrable f σ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc_p1 : Continuous (fun u : S2 => 3 * ε * MvPolynomial.eval (ofLp u.1) (q29 n)) :=
    (q46 (q29 n)).const_mul _
  have hc_p2 : Continuous (fun u : S2 => 3 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2) :=
    ((q46 (q29 n)).pow 2).const_mul _
  have hc_p3 : Continuous (fun u : S2 => ε ^ 3 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3) :=
    ((q46 (q29 n)).pow 3).const_mul _
  have hc_q2 : Continuous (fun u : S2 =>
      (25 / 32 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2) :=
    ((q46 (q30 n)).pow 2).const_mul _
  have hint_R : Integrable (fun u : S2 => (R u) ^ 3) σ := hint_c _ (hRc.pow 3)
  have hint_1 : Integrable (fun _ : S2 => (1 : ℝ)) σ := integrable_const 1
  have hint_p1 := hint_c _ hc_p1
  have hint_p2 := hint_c _ hc_p2
  have hint_p3 := hint_c _ hc_p3
  have hint_q2 := hint_c _ hc_q2
  have hint_s1 : Integrable (fun u : S2 => 1 + 3 * ε * MvPolynomial.eval (ofLp u.1) (q29 n)) σ :=
    hint_c _ (continuous_const.add hc_p1)
  have hint_s2 : Integrable (fun u : S2 => 1 + 3 * ε * MvPolynomial.eval (ofLp u.1) (q29 n) +
      3 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2) σ :=
    hint_c _ ((continuous_const.add hc_p1).add hc_p2)
  have hint_s3 : Integrable (fun u : S2 => 1 + 3 * ε * MvPolynomial.eval (ofLp u.1) (q29 n) +
      3 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 +
      ε ^ 3 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3) σ :=
    hint_c _ (((continuous_const.add hc_p1).add hc_p2).add hc_p3)
  have hint_rhs : Integrable (fun u : S2 => 1 + 3 * ε * MvPolynomial.eval (ofLp u.1) (q29 n) +
      3 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 +
      ε ^ 3 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 -
      (25 / 32 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2) σ :=
    hint_c _ ((((continuous_const.add hc_p1).add hc_p2).add hc_p3).sub hc_q2)
  have hint_le : ∫ u : S2, (R u) ^ 3 ∂σ ≤
      1 - (1 / 8 : ℝ) * ε ^ 2 * ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 ∂σ := by
    calc ∫ u : S2, (R u) ^ 3 ∂σ
        ≤ ∫ u : S2, (1 + 3 * ε * MvPolynomial.eval (ofLp u.1) (q29 n) +
            3 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 +
            ε ^ 3 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 -
            (25 / 32 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2) ∂σ :=
          integral_mono hint_R hint_rhs hcube_le
      _ = (∫ _ : S2, (1 : ℝ) ∂σ) +
          (∫ u : S2, 3 * ε * MvPolynomial.eval (ofLp u.1) (q29 n) ∂σ) +
          (∫ u : S2, 3 * ε ^ 2 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 ∂σ) +
          (∫ u : S2, ε ^ 3 * (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 3 ∂σ) -
          (∫ u : S2, (25 / 32 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 *
            (MvPolynomial.eval (ofLp u.1) (q30 n)) ^ 2 ∂σ) := by
          rw [integral_sub hint_s3 hint_q2, integral_add hint_s2 hint_p3,
            integral_add hint_s1 hint_p2, integral_add hint_1 hint_p1]
      _ = 1 + 0 + 3 * ε ^ 2 * ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 ∂σ + 0 -
          (25 / 32 : ℝ) * (n : ℝ) ^ 2 * ε ^ 2 *
            ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 ∂σ := by
          rw [integral_const, probReal_univ, one_smul,
            integral_const_mul, q43 (by omega), mul_zero,
            integral_const_mul,
            integral_const_mul, q44 (by omega), mul_zero,
            integral_const_mul, q45 (by omega)]
      _ ≤ 1 - (1 / 8 : ℝ) * ε ^ 2 * ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 ∂σ := by
          have hIpos := q47 n
          have hcoeff : (25 / 32 : ℝ) * (n : ℝ) ^ 2 - 3 ≥ 1 / 8 := by linarith [hb.1]
          have hmul : ((1 / 8 : ℝ)) * (ε ^ 2 * ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 ∂σ) ≤
              ((25 / 32 : ℝ) * (n : ℝ) ^ 2 - 3) * (ε ^ 2 * ∫ u : S2, (MvPolynomial.eval (ofLp u.1) (q29 n)) ^ 2 ∂σ) :=
            mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (sq_nonneg ε) hIpos.le)
          linarith
  have hlt1 : ∫ u : S2, (R u) ^ 3 ∂σ < 1 := by
    have hIpos := q47 n
    nlinarith [sq_pos_of_pos hε_pos]
  nlinarith [q73]

/-! ### Section 6: Construction of the counterexample measure `μ` and disproof -/

private noncomputable def εSeq (n : ℕ) : ℝ := 1 / (16 * (n : ℝ) ^ 4)

private noncomputable def δSeq (n : ℕ) : ℝ :=
  1 - f1 (q59 n (εSeq n)) / f1 unitBall

private lemma q75 : 0 < f1 unitBall :=
  Real.rpow_pos_of_pos q73 _

private lemma εSeq_lt_one {n : ℕ} (hn : 2 ≤ n) : εSeq n < 1 := by
  dsimp only [εSeq]
  rw [div_lt_one (by positivity [(q70 hn).2.1])]
  linarith [(q70 hn).2.1]

private lemma q76 {n : ℕ} (hn : 2 ≤ n) : 0 < f1 (q59 n (εSeq n)) := by
  have hε0 : 0 ≤ εSeq n := by dsimp only [εSeq]; positivity
  have hcb := q62 hn hε0 (εSeq_lt_one hn)
  have hvol_pos : 0 < volume (q59 n (εSeq n)) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hcb.2.2) (measure_mono interior_subset)
  have hvol_fin : volume (q59 n (εSeq n)) < ∞ := hcb.2.1.measure_lt_top
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_fin.ne) _

private lemma δSeq_pos {n : ℕ} (hn : 2 ≤ n) : 0 < δSeq n := by
  dsimp only [δSeq]
  rw [sub_pos, div_lt_one q75]
  have hlt := q74 hn
  have hε0 : 0 ≤ εSeq n := by dsimp only [εSeq]; positivity
  have hcb := q62 hn hε0 (εSeq_lt_one hn)
  have hpos_K : 0 < (volume (q59 n (εSeq n))).toReal :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (isOpen_interior.measure_pos volume hcb.2.2) (measure_mono interior_subset)).ne'
      hcb.2.1.measure_lt_top.ne
  exact Real.rpow_lt_rpow hpos_K.le hlt (by norm_num)

private noncomputable def q77 (n : ℕ) : ℝ :=
  if 2 ≤ n then min ((2 : ℝ)⁻¹ ^ n) (δSeq n / 2) else 0

private lemma q78 (n : ℕ) : 0 ≤ q77 n := by
  dsimp only [q77]
  split_ifs with h
  · exact le_min (by positivity) (by linarith [δSeq_pos h])
  · exact le_rfl

private lemma q79 {n : ℕ} (hn : 2 ≤ n) : 0 < q77 n := by
  simp only [q77, hn, ↓reduceIte]
  exact lt_min (by positivity) (by linarith [δSeq_pos hn])

private lemma q80 (n : ℕ) : q77 n ≤ (2 : ℝ)⁻¹ ^ n := by
  dsimp only [q77]
  split_ifs
  · exact min_le_left _ _
  · positivity

private lemma q81δ {n : ℕ} (hn : 2 ≤ n) : q77 n ≤ δSeq n / 2 := by
  simp only [q77, hn, ↓reduceIte]
  exact min_le_right _ _

private lemma q82 (u : S2) :
    Summable (fun n : ℕ => q77 n * MvPolynomial.eval (ofLp u.1) (q29 n)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (2 : ℝ)⁻¹ ^ n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (q78 n)]
  calc q77 n * |MvPolynomial.eval (ofLp u.1) (q29 n)|
      ≤ q77 n * 1 := mul_le_mul_of_nonneg_left (q40 n u) (q78 n)
    _ ≤ (2 : ℝ)⁻¹ ^ n := by rw [mul_one]; exact q80 n

private noncomputable def ρ (u : S2) : ℝ :=
  1 + ∑' n : ℕ, q77 n * MvPolynomial.eval (ofLp u.1) (q29 n)

private lemma ρ_bounds (u : S2) : 1 / 2 ≤ ρ u ∧ ρ u ≤ 3 / 2 := by
  have hsum_le : |∑' n : ℕ, q77 n * MvPolynomial.eval (ofLp u.1) (q29 n)| ≤ 1 / 2 := by
    let g : ℕ → ℝ := fun n => if 2 ≤ n then (2 : ℝ)⁻¹ ^ n else 0
    have hg_sum : HasSum g (1 / 2) := by
      have hgeom : HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) 2 := by
        have h := hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
        have hval : (1 - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
        rwa [hval] at h
      have hfin : HasSum (fun n : ℕ => if n < 2 then (2 : ℝ)⁻¹ ^ n else 0) (3 / 2) := by
        have h0 : HasSum (fun n : ℕ => if n < 2 then (2 : ℝ)⁻¹ ^ n else 0)
            (∑ n ∈ Finset.range 2, if n < 2 then (2 : ℝ)⁻¹ ^ n else 0) :=
          hasSum_sum_of_ne_finset_zero fun n hn => by
            simp only [Finset.mem_range] at hn
            simp [hn]
        have hsum2 : (∑ n ∈ Finset.range 2, if n < 2 then (2 : ℝ)⁻¹ ^ n else 0) = 3 / 2 := by
          norm_num [Finset.sum_range_succ]
        rwa [hsum2] at h0
      have hsub := hgeom.sub hfin
      have heq : (fun n => (2 : ℝ)⁻¹ ^ n - if n < 2 then (2 : ℝ)⁻¹ ^ n else 0) = g := by
        ext n
        dsimp only [g]
        by_cases h : n < 2
        · have h2 : ¬ (2 ≤ n) := by omega
          simp [h, h2]
        · have h2 : 2 ≤ n := by omega
          simp [h, h2]
      rw [heq] at hsub
      have h23 : (2 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
      rwa [h23] at hsub
    calc |∑' n : ℕ, q77 n * MvPolynomial.eval (ofLp u.1) (q29 n)|
        ≤ ∑' n : ℕ, ‖q77 n * MvPolynomial.eval (ofLp u.1) (q29 n)‖ :=
          norm_tsum_le_tsum_norm (q82 u).norm
      _ ≤ ∑' n : ℕ, g n := by
          refine Summable.tsum_le_tsum (fun n => ?_) (q82 u).norm hg_sum.summable
          dsimp only [g]
          by_cases hn : 2 ≤ n
          · simp only [hn, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg (q78 n)]
            calc q77 n * |MvPolynomial.eval (ofLp u.1) (q29 n)|
                ≤ q77 n * 1 := mul_le_mul_of_nonneg_left (q40 n u) (q78 n)
              _ ≤ (2 : ℝ)⁻¹ ^ n := by rw [mul_one]; exact q80 n
          · simp [q77, hn]
      _ = 1 / 2 := hg_sum.tsum_eq
  have := abs_le.mp hsum_le
  dsimp only [ρ]
  constructor <;> linarith

private lemma q83ρ : Continuous ρ := by
  refine continuous_const.add ?_
  refine continuous_tsum (fun n => continuous_const.mul (q46 (q29 n)))
    (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)) fun n u => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (q78 n)]
  calc q77 n * |MvPolynomial.eval (ofLp u.1) (q29 n)|
      ≤ q77 n * 1 := mul_le_mul_of_nonneg_left (q40 n u) (q78 n)
    _ ≤ (2 : ℝ)⁻¹ ^ n := by rw [mul_one]; exact q80 n

private noncomputable def μEx : Measure S2 :=
  σ.withDensity (fun u => ENNReal.ofReal (ρ u))

private lemma q84ρ {f : S2 → ℝ} (hf : Continuous f) :
    ∫ u : S2, f u * ρ u ∂σ =
      (∫ u : S2, f u ∂σ) + ∑' n : ℕ, q77 n * ∫ u : S2, f u * MvPolynomial.eval (ofLp u.1) (q29 n) ∂σ := by
  have hf_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : S2, |f u| ≤ M := by
    have hne : (Set.univ : Set S2).Nonempty := ⟨⟨toLp 2 ![1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]⟩, Set.mem_univ _⟩
    obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMaxOn hne hf.abs.continuousOn
    exact ⟨|f u0|, abs_nonneg _, fun u => hu0 (Set.mem_univ u)⟩
  rcases hf_bd with ⟨M, hM0, hM⟩
  have heq : (fun u : S2 => f u * ρ u) =
      fun u => f u + ∑' n : ℕ, f u * (q77 n * MvPolynomial.eval (ofLp u.1) (q29 n)) := by
    ext u
    dsimp only [ρ]
    rw [mul_add, mul_one, tsum_mul_left]
  have hint_tail : Integrable (fun u : S2 => ∑' n : ℕ, f u * (q77 n * MvPolynomial.eval (ofLp u.1) (q29 n))) σ := by
    have hc : Continuous (fun u : S2 => f u * (ρ u - 1)) :=
      hf.mul (q83ρ.sub continuous_const)
    refine (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).congr (ae_of_all _ fun u => ?_)
    dsimp only [ρ]
    rw [add_sub_cancel_left, tsum_mul_left]
  rw [heq, integral_add
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hint_tail]
  congr 1
  have htsum : ∫ u : S2, (∑' n : ℕ, f u * (q77 n * MvPolynomial.eval (ofLp u.1) (q29 n))) ∂σ =
      ∑' n : ℕ, ∫ u : S2, f u * (q77 n * MvPolynomial.eval (ofLp u.1) (q29 n)) ∂σ := by
    refine integral_tsum ?_ ?_
    · intro n
      exact (hf.mul (continuous_const.mul (q46 (q29 n)))).aestronglyMeasurable
    · refine ne_of_lt (lt_of_le_of_lt
        (ENNReal.tsum_le_tsum (g := fun n : ℕ => ∫⁻ _ : S2, ENNReal.ofReal (M * (2 : ℝ)⁻¹ ^ n) ∂σ)
          fun n => ?_) ?_)
      · refine lintegral_mono_ae (ae_of_all _ fun u => ?_)
        show ‖f u * (q77 n * MvPolynomial.eval (ofLp u.1) (q29 n))‖ₑ ≤
          ENNReal.ofReal (M * (2 : ℝ)⁻¹ ^ n)
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (q78 n)]
        have h1 : q77 n * |MvPolynomial.eval (ofLp u.1) (q29 n)| ≤ (2 : ℝ)⁻¹ ^ n := by
          calc q77 n * |MvPolynomial.eval (ofLp u.1) (q29 n)|
              ≤ q77 n * 1 := mul_le_mul_of_nonneg_left (q40 n u) (q78 n)
            _ ≤ (2 : ℝ)⁻¹ ^ n := by rw [mul_one]; exact q80 n
        exact mul_le_mul (hM u) h1 (mul_nonneg (q78 n) (abs_nonneg _)) hM0
      · simp_rw [lintegral_const, measure_univ, mul_one]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hM0 (by positivity))
          ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left M)]
        exact ENNReal.ofReal_lt_top
  rw [htsum]
  refine tsum_congr fun n => ?_
  have : (fun u : S2 => f u * (q77 n * MvPolynomial.eval (ofLp u.1) (q29 n))) =
      fun u => q77 n * (f u * MvPolynomial.eval (ofLp u.1) (q29 n)) := by ext u; ring
  rw [this, integral_const_mul]

private lemma q10μEx_eq {f : S2 → ℝ} (_hf : Continuous f) :
    ∫ u : S2, f u ∂μEx = ∫ u : S2, f u * ρ u ∂σ := by
  rw [μEx, integral_withDensity_eq_integral_toReal_smul (q83ρ.measurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by linarith [(ρ_bounds u).1]), smul_eq_mul, mul_comm]

private lemma q85μEx : IsProbabilityMeasure μEx := by
  constructor
  rw [μEx, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable ρ σ :=
    q83ρ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ᵐ[σ] ρ := ae_of_all _ fun u => show 0 ≤ ρ u by linarith [(ρ_bounds u).1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hone : ∫ u : S2, ρ u ∂σ = 1 := by
    have h := q84ρ (f := fun _ => (1 : ℝ)) continuous_const
    simp only [one_mul] at h
    rw [h, integral_const, probReal_univ, one_smul]
    have h0 : ∀ n : ℕ, q77 n * ∫ u : S2, MvPolynomial.eval (ofLp u.1) (q29 n) ∂σ = 0 := by
      intro n
      by_cases hn : 2 ≤ n
      · rw [q43 (by omega), mul_zero]
      · simp [q77, hn]
    simp [h0]
  rw [hone, ENNReal.ofReal_one]

private lemma q86μEx : (∫ u : S2, (u : E3) ∂μEx) = 0 := by
  have : IsProbabilityMeasure μEx := q85μEx
  ext i
  have hproj : (∫ u : S2, (u : E3) ∂μEx) i = ∫ u : S2, (EuclideanSpace.proj i) (u : E3) ∂μEx := by
    have hint : Integrable (fun u : S2 => (u : E3)) μEx :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint).symm
  change ofLp (∫ u : S2, (u : E3) ∂μEx) i = 0
  rw [show ofLp (∫ u : S2, (u : E3) ∂μEx) i = (∫ u : S2, (u : E3) ∂μEx) i from rfl, hproj]
  have hcont : Continuous (fun u : S2 => (EuclideanSpace.proj i) (u : E3)) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  rw [q10μEx_eq hcont, q84ρ hcont]
  have hXi : IsHarmonicHomogeneousPoly 1 (MvPolynomial.X i) := by
    refine ⟨MvPolynomial.isHomogeneous_X ℝ i, ?_⟩
    simp only [MvPolynomial.pderiv_X, Pi.single_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs <;> simp
  have h0 : ∫ u : S2, (EuclideanSpace.proj i) (u : E3) ∂σ = 0 := by
    have h := q22 hXi (q38 0) (by decide)
    simpa [q29, q28, EuclideanSpace.proj] using h
  have hterm : ∀ n : ℕ,
      q77 n * ∫ u : S2, (EuclideanSpace.proj i) (u : E3) * MvPolynomial.eval (ofLp u.1) (q29 n) ∂σ = 0 := by
    intro n
    by_cases hn : 2 ≤ n
    · have h := q22 hXi (q38 n) (by omega)
      have heq : (∫ u : S2, (EuclideanSpace.proj i) (u : E3) * MvPolynomial.eval (ofLp u.1) (q29 n) ∂σ) = 0 := by
        simpa [EuclideanSpace.proj] using h
      rw [heq, mul_zero]
    · simp [q77, hn]
  rw [h0, zero_add]
  simp_rw [hterm]
  simp

private lemma q87μEx :
    ∀ n : ℕ, 2 ≤ n →
      ∃ p : MvPolynomial (Fin 3) ℝ,
        IsHarmonicHomogeneousPoly n p ∧
        (∫ u : S2, MvPolynomial.eval (ofLp (u : E3)) p ∂μEx) ≠ 0 := by
  intro n hn
  refine ⟨q29 n, q38 n, ?_⟩
  rw [q10μEx_eq (q46 (q29 n)),
    q84ρ (q46 (q29 n)),
    q43 (by omega), zero_add]
  rw [tsum_eq_single n]
  · exact mul_ne_zero (q79 hn).ne' (by
      have hpos := q47 n
      simpa [sq] using hpos.ne')
  · intro k hkn
    rw [q22 (q38 n)
      (q38 k) hkn.symm, mul_zero]

private lemma q88 (u : E3) : supportFun unitBall u = ‖u‖ := by
  by_cases hu : u = 0
  · subst hu
    have himg : ((fun x : E3 => ⟪x, (0 : E3)⟫) '' unitBall) = {0} := by
      ext y
      simp only [Set.mem_image, inner_zero_right, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by simp [unitBall], h.symm⟩⟩
    rw [supportFun, himg, csSup_singleton, norm_zero]
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmem : ‖u‖⁻¹ • u ∈ unitBall := by
      simp [unitBall, Metric.mem_closedBall, dist_zero_right, norm_smul, hupos.ne']
    have hval : ⟪‖u‖⁻¹ • u, u⟫ = ‖u‖ := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hupos.ne', one_mul]
    apply le_antisymm
    · refine csSup_le ⟨‖u‖, ‖u‖⁻¹ • u, hmem, hval⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx1 : ‖x‖ ≤ 1 := by simpa [unitBall, Metric.mem_closedBall, dist_zero_right] using hx
      calc ⟪x, u⟫ ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg u)
        _ = ‖u‖ := one_mul _
    · refine le_csSup ?_ ⟨‖u‖⁻¹ • u, hmem, hval⟩
      refine ⟨‖u‖, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx1 : ‖x‖ ≤ 1 := by simpa [unitBall, Metric.mem_closedBall, dist_zero_right] using hx
      calc ⟪x, u⟫ ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg u)
        _ = ‖u‖ := one_mul _

private lemma q89μEx_unitBall : f2 μEx unitBall = 1 := by
  have : IsProbabilityMeasure μEx := q85μEx
  have hTheta : ∀ ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ, fTheta μEx ϑ unitBall = 1 := by
    intro ϑ
    dsimp only [fTheta]
    have h1 : ∀ u : S2, supportFun unitBall (rotVec ϑ u.1) = 1 := fun u => by
      rw [q88, q3, mem_sphere_zero_iff_norm.mp u.2]
    simp [h1]
  simp [f2, hTheta]

private lemma q89μEx_K_ge {n : ℕ} (hn : 2 ≤ n) :
    1 - δSeq n / 2 ≤ f2 μEx (q59 n (εSeq n)) := by
  have : IsProbabilityMeasure μEx := q85μEx
  have hb := q70 hn
  have hε0 : 0 ≤ εSeq n := by dsimp only [εSeq]; positivity
  have hε_sq : εSeq n ≤ 1 / (n : ℝ) ^ 2 := by
    dsimp only [εSeq]
    exact one_div_le_one_div_of_le (by positivity) hb.2.2.2.1
  have hε1 : εSeq n ≤ 1 := (εSeq_lt_one hn).le
  refine le_ciInf fun ϑ => ?_
  dsimp only [fTheta]
  have hsup : ∀ u : S2, supportFun (q59 n (εSeq n)) (rotVec ϑ u.1) =
      1 + εSeq n * MvPolynomial.eval (ofLp u.1) (q23 ϑ (q29 n)) := by
    intro u
    have h1 := q64 hn hε0 hε_sq (q5 ϑ u)
    change supportFun (q59 n (εSeq n)) (rotVec ϑ u.1) =
      1 + εSeq n * MvPolynomial.eval (ofLp (rotVec ϑ u.1)) (q29 n) at h1
    rw [h1, q24]
  simp_rw [hsup]
  have hcont_rot : Continuous (fun u : S2 => MvPolynomial.eval (ofLp u.1) (q23 ϑ (q29 n))) :=
    q46 _
  have hint_rot : Integrable (fun u : S2 => εSeq n * MvPolynomial.eval (ofLp u.1) (q23 ϑ (q29 n))) μEx :=
    (hcont_rot.const_mul (εSeq n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (integrable_const (1 : ℝ)) hint_rot,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    q10μEx_eq hcont_rot, q84ρ hcont_rot]
  have hrot_harm := q27 ϑ (q38 n)
  have h0 : ∫ u : S2, MvPolynomial.eval (ofLp u.1) (q23 ϑ (q29 n)) ∂σ = 0 := by
    have h := q22 hrot_harm (q38 0) (by omega)
    simpa [q29, q28] using h
  rw [h0, zero_add, tsum_eq_single n]
  · have hbound : -1 ≤ ∫ u : S2, MvPolynomial.eval (ofLp u.1) (q23 ϑ (q29 n)) *
        MvPolynomial.eval (ofLp u.1) (q29 n) ∂σ := by
      have hint : Integrable (fun u : S2 => MvPolynomial.eval (ofLp u.1) (q23 ϑ (q29 n)) *
          MvPolynomial.eval (ofLp u.1) (q29 n)) σ :=
        (hcont_rot.mul (q46 (q29 n))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hge : ∀ u : S2, -1 ≤ MvPolynomial.eval (ofLp u.1) (q23 ϑ (q29 n)) *
          MvPolynomial.eval (ofLp u.1) (q29 n) := by
        intro u
        rw [q24]
        have h1 : |MvPolynomial.eval (ofLp (rotVec ϑ u.1)) (q29 n)| ≤ 1 :=
          q40 n (q5 ϑ u)
        have h2 : |MvPolynomial.eval (ofLp u.1) (q29 n)| ≤ 1 := q40 n u
        have hmul : |MvPolynomial.eval (ofLp (rotVec ϑ u.1)) (q29 n) *
            MvPolynomial.eval (ofLp u.1) (q29 n)| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (MvPolynomial.eval (ofLp u.1) (q29 n))]
        exact (abs_le.mp hmul).1
      calc -1 = ∫ _ : S2, (-1 : ℝ) ∂σ := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ _ := integral_mono (integrable_const (-1)) hint hge
    have ha_le := q81δ hn
    have ha0 := q78 n
    have h1 : -q77 n ≤ q77 n * ∫ u : S2, MvPolynomial.eval (ofLp u.1) (q23 ϑ (q29 n)) *
        MvPolynomial.eval (ofLp u.1) (q29 n) ∂σ := by nlinarith
    have h2 : -(εSeq n * q77 n) ≤ εSeq n * (q77 n * ∫ u : S2, MvPolynomial.eval (ofLp u.1) (q23 ϑ (q29 n)) *
        MvPolynomial.eval (ofLp u.1) (q29 n) ∂σ) := by nlinarith
    have h3 : εSeq n * q77 n ≤ q77 n := by nlinarith
    linarith
  · intro k hkn
    rw [q22 hrot_harm (q38 k) hkn.symm, mul_zero]

private lemma q90 {n : ℕ} (hn : 2 ≤ n) :
    objective μEx (q59 n (εSeq n)) < objective μEx unitBall := by
  dsimp only [objective]
  rw [q89μEx_unitBall, div_one]
  have hf2_ge := q89μEx_K_ge hn
  have hδpos := δSeq_pos hn
  have hδ1 : δSeq n < 1 := by
    dsimp only [δSeq]
    have : 0 < f1 (q59 n (εSeq n)) / f1 unitBall := div_pos (q76 hn) q75
    linarith
  have hf2_gt : f1 (q59 n (εSeq n)) / f1 unitBall < f2 μEx (q59 n (εSeq n)) := by
    have hdef : f1 (q59 n (εSeq n)) / f1 unitBall = 1 - δSeq n := by dsimp only [δSeq]; ring
    linarith
  have hf2_pos : 0 < f2 μEx (q59 n (εSeq n)) := by
    have : 0 < f1 (q59 n (εSeq n)) / f1 unitBall := div_pos (q76 hn) q75
    linarith
  rw [div_lt_iff₀ hf2_pos]
  have := (div_lt_iff₀ q75).mp hf2_gt
  linarith

end OMA.P_mo_86653

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86653.main) := by
  intro hmain
  obtain ⟨ε, hεpos, hloc⟩ := hmain OMA.P_mo_86653.μEx
    OMA.P_mo_86653.q85μEx
    OMA.P_mo_86653.q86μEx
    OMA.P_mo_86653.q87μEx
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let n : ℕ := max 2 N
  have hn2 : 2 ≤ n := le_max_left 2 N
  have hεn_lt : OMA.P_mo_86653.εSeq n < ε := by
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_max_right 2 N
    have hgt : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN hnN
    have h16 : (n : ℝ) ≤ 16 * (n : ℝ) ^ 4 := (OMA.P_mo_86653.q70 hn2).2.2.2.2
    dsimp only [OMA.P_mo_86653.εSeq]
    rw [div_lt_iff₀ (by positivity)]
    have hmul : 1 < (n : ℝ) * ε := (div_lt_iff₀ hεpos).mp hgt
    nlinarith
  have hεn0 : 0 ≤ OMA.P_mo_86653.εSeq n := by dsimp only [OMA.P_mo_86653.εSeq]; positivity
  have hεn1 : OMA.P_mo_86653.εSeq n < 1 := OMA.P_mo_86653.εSeq_lt_one hn2
  have hcb := OMA.P_mo_86653.q62 hn2 hεn0 hεn1
  have hdist : Metric.hausdorffDist (OMA.P_mo_86653.q59 n (OMA.P_mo_86653.εSeq n))
      OMA.S_mo_86653.unitBall < ε :=
    lt_of_le_of_lt (OMA.P_mo_86653.q63 hn2 hεn0 hεn1) hεn_lt
  have hge := hloc _ hcb hdist
  have hlt := OMA.P_mo_86653.q90 hn2
  linarith

