import OMAStatements.S_mo_487762

open MeasureTheory Filter SchwartzMap FourierTransform
open scoped LineDeriv Laplacian SchwartzMap ComplexInnerProductSpace ContDiff Convolution

noncomputable section

namespace MO487762

abbrev V := EuclideanSpace ℝ (Fin 3)

private def q0 (j : Fin 3) : V := EuclideanSpace.single j (1 : ℝ)

private lemma q1 (x : V) (j : Fin 3) : inner ℝ x (q0 j) = x j := by
  simp [q0, PiLp.inner_apply]

private lemma q2 (x : V) : ‖x‖ ^ 2 = ∑ j : Fin 3, (x j) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x

private lemma q3 (f : 𝓢(V, ℂ)) (m₁ m₂ : V) :
    ∂_{m₁} (∂_{m₂} f) = ∂_{m₂} (∂_{m₁} f) := by
  apply (fourierEquiv ℂ 𝓢(V, ℂ)).injective
  have h1 : (inner ℝ · m₁).HasTemperateGrowth := by fun_prop
  have h2 : (inner ℝ · m₂).HasTemperateGrowth := by fun_prop
  ext x
  simp only [fourierEquiv_apply, fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply h1,
    smulLeftCLM_apply_apply h2, Complex.real_smul, smul_eq_mul]
  ring

private lemma q4 (f : 𝓢(V, ℂ)) :
    Δ f = ∑ j : Fin 3, ∂_{q0 j} (∂_{q0 j} f) := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
  congr 1
  ext j x
  simp [EuclideanSpace.basisFun_apply, q0]

private def q5 (u : Fin 3 → 𝓢(V, ℂ)) : Fin 3 → 𝓢(V, ℂ)
  | 0 => ∂_{q0 1} (u 2) - ∂_{q0 2} (u 1)
  | 1 => ∂_{q0 2} (u 0) - ∂_{q0 0} (u 2)
  | 2 => ∂_{q0 0} (u 1) - ∂_{q0 1} (u 0)

private def q6 (u : Fin 3 → 𝓢(V, ℂ)) : 𝓢(V, ℂ) := ∑ j : Fin 3, ∂_{q0 j} (u j)

private lemma q7 (u : Fin 3 → 𝓢(V, ℂ)) (m : Fin 3) :
    q5 (q5 u) m = ∂_{q0 m} (q6 u) - Δ (u m) := by
  rw [q4]
  have ladd : ∀ (a : V) (f g : 𝓢(V, ℂ)), ∂_{a} (f + g) = ∂_{a} f + ∂_{a} g :=
    fun a f g => LineDeriv.lineDerivOp_add a f g
  have lsub : ∀ (a : V) (f g : 𝓢(V, ℂ)), ∂_{a} (f - g) = ∂_{a} f - ∂_{a} g :=
    fun a f g => (LineDeriv.lineDerivOpCLM ℂ 𝓢(V, ℂ) a).map_sub f g
  fin_cases m
  · have h1 := q3 (u 1) (q0 1) (q0 0)
    have h2 := q3 (u 2) (q0 2) (q0 0)
    ext x
    simp only [q5, q6, Fin.sum_univ_three, Fin.isValue, Fin.reduceFinMk, ladd, lsub,
      add_apply, sub_apply]
    rw [h1, h2]
    ring
  · have h1 := q3 (u 2) (q0 2) (q0 1)
    have h2 := q3 (u 0) (q0 0) (q0 1)
    ext x
    simp only [q5, q6, Fin.sum_univ_three, Fin.isValue, Fin.reduceFinMk, ladd, lsub,
      add_apply, sub_apply]
    rw [h1, h2]
    ring
  · have h1 := q3 (u 0) (q0 0) (q0 2)
    have h2 := q3 (u 1) (q0 1) (q0 2)
    ext x
    simp only [q5, q6, Fin.sum_univ_three, Fin.isValue, Fin.reduceFinMk, ladd, lsub,
      add_apply, sub_apply]
    rw [h1, h2]
    ring

private def q8 : ContDiffBump (0 : V) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
private def q9 : ContDiffBump (0 : V) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma q10 {f : V → ℝ} (hf : f.HasTemperateGrowth)
    {c : ℝ} (hc : 0 < c) (hbd : ∀ x, c ≤ f x) :
    (fun x ↦ (f x)⁻¹).HasTemperateGrowth := by
  let t : Set ℝ := {y : ℝ | c / 2 < y}
  have ht : Set.range f ⊆ t := by
    rintro - ⟨x, rfl⟩
    change c / 2 < f x
    linarith [hbd x]
  have hunique : UniqueDiffOn ℝ t := (isOpen_lt' (c / 2)).uniqueDiffOn
  have hdiff : ContDiffOn ℝ ∞ (fun y : ℝ ↦ y ^ (-1 : ℝ)) t :=
    contDiffOn_fun_id.rpow_const_of_ne fun y hy => (lt_trans (half_pos hc) hy).ne'
  have hcomp : (fun x ↦ (f x) ^ (-1 : ℝ)).HasTemperateGrowth := by
    refine Function.HasTemperateGrowth.comp' ht hunique hdiff (fun N => ?_) hf
    refine ⟨0, ∑ k ∈ Finset.range (N + 1), ‖Polynomial.eval (-1 : ℝ) (descPochhammer ℝ k)‖ *
      (c / 2) ^ (-(k : ℝ) - 1), by positivity, fun n hn y hy => ?_⟩
    have hcat : ContDiffAt ℝ n (fun y : ℝ ↦ y ^ (-1 : ℝ)) y :=
      Real.contDiffAt_rpow_const <| Or.inl (lt_trans (half_pos hc) hy).ne'
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_eq_iteratedDeriv hunique hcat hy, iteratedDeriv_eq_iterate,
      Real.iter_deriv_rpow_const, norm_mul, pow_zero, mul_one]
    have hypos : 0 < y := lt_trans (half_pos hc) hy
    have hpow : ‖y ^ (-1 - (n : ℝ))‖ ≤ (c / 2) ^ (-(n : ℝ) - 1) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hypos.le _)]
      have hexp : (-1 - (n : ℝ)) = -(n : ℝ) - 1 := by ring
      rw [hexp, show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring, Real.rpow_neg hypos.le,
        Real.rpow_neg (half_pos hc).le]
      gcongr
      exact hy.le
    refine le_trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) ?_
    exact Finset.single_le_sum (f := fun k => ‖Polynomial.eval (-1 : ℝ) (descPochhammer ℝ k)‖ *
      (c / 2) ^ (-(k : ℝ) - 1)) (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  convert hcomp using 2 with x
  exact (Real.rpow_neg_one (f x)).symm

private def q11 (ε : ℝ) (ξ : V) : ℝ := q8 (ε⁻¹ • ξ)
private def q12 (ε : ℝ) (ξ : V) : ℝ := q9 (ε⁻¹ • ξ)
private def q13 (ε : ℝ) (ξ : V) : ℝ := ‖ξ‖ ^ 2 + (ε ^ 2 / 16) * q12 ε ξ
private def q14 (ε : ℝ) (ξ : V) : ℝ := (1 - q11 ε ξ) * (q13 ε ξ)⁻¹

private lemma q15 (b : ContDiffBump (0 : V)) {ε : ℝ} (hε : 0 < ε) :
    (fun ξ : V ↦ b (ε⁻¹ • ξ)).HasTemperateGrowth := by
  have hcs : HasCompactSupport (fun ξ : V ↦ b (ε⁻¹ • ξ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (ε * b.rOut)) ?_
    intro ξ hξ
    rw [Function.mem_support] at hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    apply hξ
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), le_inv_mul_iff₀ hε]
    linarith [mul_comm ε b.rOut]
  exact hcs.hasTemperateGrowth (b.contDiff.comp (contDiff_id.const_smul ε⁻¹))

private lemma q16 {ε : ℝ} (hε : 0 < ε) : (q11 ε).HasTemperateGrowth :=
  q15 q8 hε

private lemma q17 {ε : ℝ} (hε : 0 < ε) : (q12 ε).HasTemperateGrowth :=
  q15 q9 hε

private lemma q18 {ε : ℝ} (hε : 0 < ε) (ξ : V) : ε ^ 2 / 16 ≤ q13 ε ξ := by
  by_cases hnorm : ‖ξ‖ ≤ ε / 4
  · have hmem : ε⁻¹ • ξ ∈ Metric.closedBall (0 : V) q9.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      change ε⁻¹ * ‖ξ‖ ≤ 1 / 4
      rw [inv_mul_le_iff₀ hε]
      linarith
    have h1 : q12 ε ξ = 1 := q9.one_of_mem_closedBall hmem
    simp only [q13, h1, mul_one]
    linarith [sq_nonneg ‖ξ‖]
  · push Not at hnorm
    have hsq : ε ^ 2 / 16 ≤ ‖ξ‖ ^ 2 := by
      have : (ε / 4) ^ 2 ≤ ‖ξ‖ ^ 2 := by gcongr
      linarith
    have hbn : 0 ≤ (ε ^ 2 / 16) * q12 ε ξ := mul_nonneg (by positivity) q9.nonneg
    linarith [show q13 ε ξ = ‖ξ‖ ^ 2 + (ε ^ 2 / 16) * q12 ε ξ from rfl]

private lemma q19 {ε : ℝ} (hε : 0 < ε) : (q14 ε).HasTemperateGrowth := by
  have hc : (q11 ε).HasTemperateGrowth := q16 hε
  have hb : (q12 ε).HasTemperateGrowth := q17 hε
  have hh : (q13 ε).HasTemperateGrowth := by
    unfold q13
    fun_prop
  have hinv : (fun ξ ↦ (q13 ε ξ)⁻¹).HasTemperateGrowth :=
    q10 hh (by positivity) (q18 hε)
  unfold q14
  fun_prop

private lemma q20 {ε : ℝ} (hε : 0 < ε) (ξ : V) :
    ‖ξ‖ ^ 2 * q14 ε ξ = 1 - q11 ε ξ := by
  by_cases hnorm : ‖ξ‖ ≤ ε / 2
  · have hmem : ε⁻¹ • ξ ∈ Metric.closedBall (0 : V) q8.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      change ε⁻¹ * ‖ξ‖ ≤ 1 / 2
      rw [inv_mul_le_iff₀ hε]
      linarith
    have h1 : q11 ε ξ = 1 := q8.one_of_mem_closedBall hmem
    simp [q14, h1]
  · push Not at hnorm
    have hdist : q9.rOut ≤ dist (ε⁻¹ • ξ) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      change 1 / 2 ≤ ε⁻¹ * ‖ξ‖
      rw [le_inv_mul_iff₀ hε]
      linarith
    have hb0 : q12 ε ξ = 0 := q9.zero_of_le_dist hdist
    have hh : q13 ε ξ = ‖ξ‖ ^ 2 := by simp [q13, hb0]
    have hpos : 0 < ‖ξ‖ := lt_trans (half_pos hε) hnorm
    simp only [q14, hh]
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne'), mul_one]

private lemma q21 {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (ξ : V) :
    ∑ l : Fin 3, (ξ l * ξ j * q14 ε ξ) ^ 2 ≤ 1 := by
  have hsum : ∑ l : Fin 3, (ξ l * ξ j * q14 ε ξ) ^ 2 =
      (∑ l : Fin 3, (ξ l) ^ 2) * (ξ j) ^ 2 * (q14 ε ξ) ^ 2 := by
    simp only [mul_pow, ← Finset.sum_mul]
  rw [hsum, ← q2]
  have hxj : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [q2]
    exact Finset.single_le_sum (f := fun i => (ξ i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hle : ‖ξ‖ ^ 2 * (ξ j) ^ 2 * (q14 ε ξ) ^ 2 ≤ (‖ξ‖ ^ 2 * q14 ε ξ) ^ 2 := by
    calc ‖ξ‖ ^ 2 * (ξ j) ^ 2 * (q14 ε ξ) ^ 2
        ≤ ‖ξ‖ ^ 2 * ‖ξ‖ ^ 2 * (q14 ε ξ) ^ 2 := by gcongr
      _ = (‖ξ‖ ^ 2 * q14 ε ξ) ^ 2 := by ring
  refine le_trans hle ?_
  rw [q20 hε ξ]
  have h0 : 0 ≤ q11 ε ξ := q8.nonneg
  have h1 : q11 ε ξ ≤ 1 := q8.le_one
  nlinarith

private def q22 (ε : ℝ) (hε : 0 < ε) : V ≃L[ℝ] V where
  toFun x := ε • x
  invFun x := ε⁻¹ • x
  map_add' x y := smul_add ε x y
  map_smul' c x := smul_comm ε c x
  left_inv x := inv_smul_smul₀ hε.ne' x
  right_inv x := smul_inv_smul₀ hε.ne' x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def q23 : 𝓢(V, ℂ) :=
  q8.hasCompactSupport.comp_left Complex.ofReal_zero |>.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp q8.contDiff)

private def q24 : 𝓢(V, ℂ) := 𝓕⁻ q23

private def q25 (ε : ℝ) (hε : 0 < ε) : 𝓢(V, ℂ) :=
  ((ε ^ 3 : ℝ) : ℂ) • compCLMOfContinuousLinearEquiv ℂ (q22 ε hε) q24

private lemma q26 {ε : ℝ} (hε : 0 < ε) (ξ : V) :
    𝓕 (q25 ε hε) ξ = (q11 ε ξ : ℂ) := by
  rw [q25, fourier_smul, smul_apply, fourier_coe, Real.fourier_eq]
  have hcomp : ∀ x : V, compCLMOfContinuousLinearEquiv ℂ (q22 ε hε) q24 x = q24 (ε • x) :=
    fun x => rfl
  simp_rw [hcomp, Circle.smul_def]
  have hinner : ∀ x : V, -inner ℝ x ξ = -inner ℝ (ε • x) (ε⁻¹ • ξ) := fun x => by
    simp only [inner_smul_left, inner_smul_right, conj_trivial]
    rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  simp_rw [hinner]
  have hint := Measure.integral_comp_smul volume
    (fun y : V ↦ (𝐞 (-inner ℝ y (ε⁻¹ • ξ)) : ℂ) • q24 y) ε
  have hrk : Module.finrank ℝ V = 3 := finrank_euclideanSpace_fin
  rw [hrk, abs_of_pos (inv_pos.mpr (pow_pos hε 3))] at hint
  change ((ε ^ 3 : ℝ) : ℂ) * ∫ x : V, (𝐞 (-inner ℝ (ε • x) (ε⁻¹ • ξ)) : ℂ) • q24 (ε • x) =
    (q11 ε ξ : ℂ)
  rw [hint, Complex.real_smul]
  have hcancel : ((ε ^ 3 : ℝ) : ℂ) * ((ε ^ 3)⁻¹ : ℝ) = 1 := by
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hε.ne'))
  rw [← mul_assoc, hcancel, one_mul]
  have hfeq : ∫ y : V, (𝐞 (-inner ℝ y (ε⁻¹ • ξ)) : ℂ) • q24 y = 𝓕 q24 (ε⁻¹ • ξ) := by
    rw [fourier_coe, Real.fourier_eq]
    rfl
  rw [hfeq, q24, FourierTransform.fourier_fourierInv_eq]
  rfl

private lemma q27 {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (x : V) :
    ∂_{q0 j} (q25 ε hε) x = ((ε ^ 4 : ℝ) : ℂ) * ∂_{q0 j} q24 (ε • x) := by
  have heq : (q25 ε hε : V → ℂ) = fun y ↦ ((ε ^ 3 : ℝ) : ℂ) * q24 (ε • y) := by
    ext y
    simp [q25, q22]
  change fderiv ℝ (q25 ε hε : V → ℂ) x (q0 j) = _
  rw [heq]
  have hdiff : DifferentiableAt ℝ (fun y : V ↦ q24 (ε • y)) x :=
    (q24.differentiableAt).comp x ((differentiableAt_id).const_smul ε)
  rw [fderiv_const_mul hdiff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hcomp : fderiv ℝ (fun y : V ↦ q24 (ε • y)) x =
      (fderiv ℝ (q24 : V → ℂ) (ε • x)).comp (ε • ContinuousLinearMap.id ℝ V) := by
    have hsm : (fun y : V ↦ ε • y) = (ε • ContinuousLinearMap.id ℝ V) := rfl
    rw [← Function.comp_def (q24 : V → ℂ) (fun y : V ↦ ε • y), hsm]
    exact ((q24.differentiableAt).hasFDerivAt.comp x
      ((ε • ContinuousLinearMap.id ℝ V).hasFDerivAt)).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, Complex.real_smul]
  change ((ε ^ 3 : ℝ) : ℂ) * ((ε : ℂ) * ∂_{q0 j} q24 (ε • x)) = _
  push_cast
  ring

private lemma q28 {ε : ℝ} (hε : 0 < ε) (j : Fin 3) :
    ∫ x : V, ‖∂_{q0 j} (q25 ε hε) x‖ = ε * ∫ y : V, ‖∂_{q0 j} q24 y‖ := by
  simp_rw [q27 hε j, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hε.le 4),
    MeasureTheory.integral_const_mul]
  have hint := Measure.integral_comp_smul volume (fun y : V ↦ ‖∂_{q0 j} q24 y‖) ε
  have hrk : Module.finrank ℝ V = 3 := finrank_euclideanSpace_fin
  rw [hrk, abs_of_pos (inv_pos.mpr (pow_pos hε 3))] at hint
  rw [hint, smul_eq_mul, ← mul_assoc]
  congr 1
  field_simp [hε.ne']

private def q29 : 𝓢(V, ℝ) →L[ℝ] 𝓢(V, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM
private def q30 : 𝓢(V, ℂ) →L[ℝ] 𝓢(V, ℝ) := SchwartzMap.postcompCLM Complex.reCLM
private def q31 : 𝓢(V, ℂ) →L[ℝ] 𝓢(V, ℝ) := SchwartzMap.postcompCLM Complex.imCLM

private lemma q32 {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (f : 𝓢(V, F)) (m : V) :
    ∂_{m} (f.postcompCLM L) = (∂_{m} f).postcompCLM L := by
  ext x
  change fderiv ℝ (fun y ↦ L (f y)) x m = L (fderiv ℝ (f : V → F) x m)
  have hcomp : fderiv ℝ (fun y ↦ L (f y)) x = L.comp (fderiv ℝ (f : V → F) x) :=
    ((L.hasFDerivAt).comp x (f.differentiableAt.hasFDerivAt)).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]

private lemma q33 {f : V → V} (hf : AEStronglyMeasurable f volume)
    (j : Fin 3) : AEStronglyMeasurable (fun x ↦ f x j) volume :=
  ((EuclideanSpace.proj j : V →L[ℝ] ℝ).continuous).comp_aestronglyMeasurable hf

private lemma q34 {w : V → V} (hw : MemLp w 2 volume) (j : Fin 3) :
    MemLp (fun x ↦ w x j) 2 volume := by
  refine ⟨q33 hw.aestronglyMeasurable j, ?_⟩
  refine lt_of_le_of_lt (eLpNorm_mono_ae ?_) hw.eLpNorm_lt_top
  filter_upwards with x
  exact PiLp.norm_apply_le (w x) j

private lemma q35 {w : V → V} (hw : MemLp w 2 volume) (j : Fin 3) :
    MemLp (fun x ↦ (w x j : ℂ)) 2 volume := by
  refine ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable
    (q33 hw.aestronglyMeasurable j), ?_⟩
  refine lt_of_le_of_lt (eLpNorm_mono_ae ?_) hw.eLpNorm_lt_top
  filter_upwards with x
  simpa [Complex.norm_real] using PiLp.norm_apply_le (w x) j

private lemma q36 {v : V → V} (hv : MemLp v ⊤ volume) (j : Fin 3)
    {g : V → ℝ} (hg : Integrable g volume) :
    Integrable (fun x ↦ v x j * g x) volume := by
  have hlt : eLpNormEssSup v volume ≠ ⊤ := by
    have := hv.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at this
    exact this.ne
  let M : ℝ := (eLpNormEssSup v volume).toReal
  have hae : ∀ᵐ x ∂volume, ‖v x j‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := volume)] with x hx
    have hnx : ‖v x‖ ≤ M := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      rw [ENNReal.ofReal_toReal hlt, ofReal_norm]
      exact hx
    exact le_trans (PiLp.norm_apply_le (v x) j) hnx
  exact hg.bdd_mul (q33 hv.aestronglyMeasurable j) hae

private lemma q37 {v : V → V} (hv : MemLp v ⊤ volume) (j : Fin 3)
    {g : V → ℂ} (hg : Integrable g volume) :
    Integrable (fun x ↦ (v x j : ℂ) * g x) volume := by
  have hlt : eLpNormEssSup v volume ≠ ⊤ := by
    have := hv.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at this
    exact this.ne
  let M : ℝ := (eLpNormEssSup v volume).toReal
  have hae : ∀ᵐ x ∂volume, ‖(v x j : ℂ)‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := volume)] with x hx
    have hnx : ‖v x‖ ≤ M := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      rw [ENNReal.ofReal_toReal hlt, ofReal_norm]
      exact hx
    simpa [Complex.norm_real] using le_trans (PiLp.norm_apply_le (v x) j) hnx
  have haesm : AEStronglyMeasurable (fun x ↦ (v x j : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (q33 hv.aestronglyMeasurable j)
  exact hg.bdd_mul haesm hae

private lemma q38 {w : V → V} (hw : MemLp w 2 volume) (j : Fin 3)
    (g : 𝓢(V, ℂ)) :
    Integrable (fun x ↦ (w x j : ℂ) * g x) volume :=
  (q35 hw j).integrable_mul (g.memLp 2 volume)

private lemma q39 (r : ℝ) (z : ℂ) (a b : ℝ) (ha : z.re = a) (hb : z.im = b) :
    (r : ℂ) * z = ((r * a : ℝ) : ℂ) + Complex.I * ((r * b : ℝ) : ℂ) := by
  rw [← Complex.re_add_im z, ha, hb]
  push_cast
  ring

private lemma q40 (f : V → ℝ) : ∫ x, (f x : ℂ) = ((∫ x, f x : ℝ) : ℂ) :=
  integral_ofReal

private lemma q41 {v : V → V} (hv : MemLp v ⊤ volume)
    (hdiv : ∀ φ : 𝓢(V, ℝ), ∫ x, ∑ j : Fin 3, v x j * ∂_{q0 j} φ x = 0)
    (ψ : 𝓢(V, ℂ)) :
    ∫ x, ∑ j : Fin 3, (v x j : ℂ) * ∂_{q0 j} ψ x = 0 := by
  have hre : ∀ (j : Fin 3) (x : V), (∂_{q0 j} ψ x).re = ∂_{q0 j} (q30 ψ) x := fun j x =>
    congrArg (fun f : 𝓢(V, ℝ) => f x) (q32 Complex.reCLM ψ (q0 j)).symm
  have him : ∀ (j : Fin 3) (x : V), (∂_{q0 j} ψ x).im = ∂_{q0 j} (q31 ψ) x := fun j x =>
    congrArg (fun f : 𝓢(V, ℝ) => f x) (q32 Complex.imCLM ψ (q0 j)).symm
  have hsplit : ∀ x, ∑ j : Fin 3, (v x j : ℂ) * ∂_{q0 j} ψ x =
      ((v x 0 * ∂_{q0 0} (q30 ψ) x + v x 1 * ∂_{q0 1} (q30 ψ) x + v x 2 * ∂_{q0 2} (q30 ψ) x : ℝ) : ℂ) +
      Complex.I * ((v x 0 * ∂_{q0 0} (q31 ψ) x + v x 1 * ∂_{q0 1} (q31 ψ) x + v x 2 * ∂_{q0 2} (q31 ψ) x : ℝ) : ℂ) := by
    intro x
    rw [Fin.sum_univ_three]
    have h0 : ∂_{q0 0} ψ x = (∂_{q0 0} (q30 ψ) x : ℂ) + (∂_{q0 0} (q31 ψ) x : ℂ) * Complex.I := by
      rw [← hre 0 x, ← him 0 x]; exact (Complex.re_add_im _).symm
    have h1 : ∂_{q0 1} ψ x = (∂_{q0 1} (q30 ψ) x : ℂ) + (∂_{q0 1} (q31 ψ) x : ℂ) * Complex.I := by
      rw [← hre 1 x, ← him 1 x]; exact (Complex.re_add_im _).symm
    have h2 : ∂_{q0 2} ψ x = (∂_{q0 2} (q30 ψ) x : ℂ) + (∂_{q0 2} (q31 ψ) x : ℂ) * Complex.I := by
      rw [← hre 2 x, ← him 2 x]; exact (Complex.re_add_im _).symm
    simp only [Fin.isValue]
    rw [h0, h1, h2]
    push_cast
    ring
  simp_rw [hsplit]
  have hint1 : Integrable (fun x ↦ ((v x 0 * ∂_{q0 0} (q30 ψ) x + v x 1 * ∂_{q0 1} (q30 ψ) x +
      v x 2 * ∂_{q0 2} (q30 ψ) x : ℝ) : ℂ)) volume := by
    refine Integrable.ofReal ?_
    exact ((q36 hv 0 (∂_{q0 0} (q30 ψ)).integrable).add
      (q36 hv 1 (∂_{q0 1} (q30 ψ)).integrable)).add
      (q36 hv 2 (∂_{q0 2} (q30 ψ)).integrable)
  have hint2 : Integrable (fun x ↦ Complex.I * ((v x 0 * ∂_{q0 0} (q31 ψ) x + v x 1 * ∂_{q0 1} (q31 ψ) x +
      v x 2 * ∂_{q0 2} (q31 ψ) x : ℝ) : ℂ)) volume := by
    refine Integrable.const_mul (Integrable.ofReal ?_) _
    exact ((q36 hv 0 (∂_{q0 0} (q31 ψ)).integrable).add
      (q36 hv 1 (∂_{q0 1} (q31 ψ)).integrable)).add
      (q36 hv 2 (∂_{q0 2} (q31 ψ)).integrable)
  have hdiv3 : ∀ φ : 𝓢(V, ℝ),
      ∫ x, (v x 0 * ∂_{q0 0} φ x + v x 1 * ∂_{q0 1} φ x + v x 2 * ∂_{q0 2} φ x) = 0 := fun φ => by
    simpa [Fin.sum_univ_three] using hdiv φ
  rw [integral_add hint1 hint2, integral_const_mul, q40, q40,
    hdiv3 (q30 ψ), hdiv3 (q31 ψ)]
  simp

private lemma q42 {v w : V → V} (hv : MemLp v ⊤ volume) (hw : MemLp w 2 volume)
    (hcurl : ∀ Φ : Fin 3 → 𝓢(V, ℝ),
      ∫ x, (v x 0 * (∂_{q0 1} (Φ 2) x - ∂_{q0 2} (Φ 1) x) +
        v x 1 * (∂_{q0 2} (Φ 0) x - ∂_{q0 0} (Φ 2) x) +
        v x 2 * (∂_{q0 0} (Φ 1) x - ∂_{q0 1} (Φ 0) x)) =
      ∫ x, ∑ j : Fin 3, w x j * Φ j x)
    (Φ : Fin 3 → 𝓢(V, ℂ)) :
    ∫ x, ∑ j : Fin 3, (v x j : ℂ) * q5 Φ j x =
    ∫ x, ∑ j : Fin 3, (w x j : ℂ) * Φ j x := by
  let Φr : Fin 3 → 𝓢(V, ℝ) := fun j => q30 (Φ j)
  let Φi : Fin 3 → 𝓢(V, ℝ) := fun j => q31 (Φ j)
  have hre : ∀ (j : Fin 3) (m : V) (x : V), (∂_{m} (Φ j) x).re = ∂_{m} (Φr j) x := fun j m x =>
    congrArg (fun f : 𝓢(V, ℝ) => f x) (q32 Complex.reCLM (Φ j) m).symm
  have him : ∀ (j : Fin 3) (m : V) (x : V), (∂_{m} (Φ j) x).im = ∂_{m} (Φi j) x := fun j m x =>
    congrArg (fun f : 𝓢(V, ℝ) => f x) (q32 Complex.imCLM (Φ j) m).symm
  have hlhs : ∀ x, ∑ j : Fin 3, (v x j : ℂ) * q5 Φ j x =
      ((v x 0 * (∂_{q0 1} (Φr 2) x - ∂_{q0 2} (Φr 1) x) +
        v x 1 * (∂_{q0 2} (Φr 0) x - ∂_{q0 0} (Φr 2) x) +
        v x 2 * (∂_{q0 0} (Φr 1) x - ∂_{q0 1} (Φr 0) x) : ℝ) : ℂ) +
      Complex.I * ((v x 0 * (∂_{q0 1} (Φi 2) x - ∂_{q0 2} (Φi 1) x) +
        v x 1 * (∂_{q0 2} (Φi 0) x - ∂_{q0 0} (Φi 2) x) +
        v x 2 * (∂_{q0 0} (Φi 1) x - ∂_{q0 1} (Φi 0) x) : ℝ) : ℂ) := by
    intro x
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, q5, sub_apply]
    have hsplit : ∀ (j : Fin 3) (m : V),
        ∂_{m} (Φ j) x = (∂_{m} (Φr j) x : ℂ) + (∂_{m} (Φi j) x : ℂ) * Complex.I := by
      intro j m
      rw [← hre j m x, ← him j m x]
      exact (Complex.re_add_im (∂_{m} (Φ j) x)).symm
    rw [hsplit 2 (q0 1), hsplit 1 (q0 2), hsplit 0 (q0 2), hsplit 2 (q0 0), hsplit 1 (q0 0), hsplit 0 (q0 1)]
    push_cast
    ring
  have hrhs : ∀ x, ∑ j : Fin 3, (w x j : ℂ) * Φ j x =
      ((∑ j : Fin 3, w x j * Φr j x : ℝ) : ℂ) +
      Complex.I * ((∑ j : Fin 3, w x j * Φi j x : ℝ) : ℂ) := by
    intro x
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      q39 (w x j) (Φ j x) (Φr j x) (Φi j x) rfl rfl
  simp_rw [hlhs, hrhs]
  have hint_vr : Integrable (fun x ↦ ((v x 0 * (∂_{q0 1} (Φr 2) x - ∂_{q0 2} (Φr 1) x) +
      v x 1 * (∂_{q0 2} (Φr 0) x - ∂_{q0 0} (Φr 2) x) +
      v x 2 * (∂_{q0 0} (Φr 1) x - ∂_{q0 1} (Φr 0) x) : ℝ) : ℂ)) volume := by
    refine Integrable.ofReal ?_
    refine ((q36 hv 0 ((∂_{q0 1} (Φr 2) - ∂_{q0 2} (Φr 1)).integrable)).add
      (q36 hv 1 ((∂_{q0 2} (Φr 0) - ∂_{q0 0} (Φr 2)).integrable))).add
      (q36 hv 2 ((∂_{q0 0} (Φr 1) - ∂_{q0 1} (Φr 0)).integrable))
  have hint_vi : Integrable (fun x ↦ Complex.I * ((v x 0 * (∂_{q0 1} (Φi 2) x - ∂_{q0 2} (Φi 1) x) +
      v x 1 * (∂_{q0 2} (Φi 0) x - ∂_{q0 0} (Φi 2) x) +
      v x 2 * (∂_{q0 0} (Φi 1) x - ∂_{q0 1} (Φi 0) x) : ℝ) : ℂ)) volume := by
    refine Integrable.const_mul (Integrable.ofReal ?_) _
    refine ((q36 hv 0 ((∂_{q0 1} (Φi 2) - ∂_{q0 2} (Φi 1)).integrable)).add
      (q36 hv 1 ((∂_{q0 2} (Φi 0) - ∂_{q0 0} (Φi 2)).integrable))).add
      (q36 hv 2 ((∂_{q0 0} (Φi 1) - ∂_{q0 1} (Φi 0)).integrable))
  have hint_or : Integrable (fun x ↦ ((∑ j : Fin 3, w x j * Φr j x : ℝ) : ℂ)) volume :=
    (integrable_finsetSum Finset.univ fun j _ =>
      (q34 hw j).integrable_mul ((Φr j).memLp 2 volume)).ofReal
  have hint_oi : Integrable (fun x ↦ Complex.I * ((∑ j : Fin 3, w x j * Φi j x : ℝ) : ℂ)) volume :=
    ((integrable_finsetSum Finset.univ fun j _ =>
      (q34 hw j).integrable_mul ((Φi j).memLp 2 volume)).ofReal).const_mul _
  rw [integral_add hint_vr hint_vi, integral_add hint_or hint_oi,
    integral_const_mul, integral_const_mul,
    q40, q40, q40, q40,
    hcurl Φr, hcurl Φi]

private lemma q43 (w : 𝓢(V, ℂ)) (k : Fin 3) (ξ : V) :
    ∑ m : Fin 3, ‖𝓕 (q5 (fun m' => if m' = k then w else 0) m) ξ‖ ^ 2 ≤
    ∑ l : Fin 3, ‖𝓕 (∂_{q0 l} w) ξ‖ ^ 2 := by
  have hcurl_zero : ∀ l : Fin 3, ∂_{q0 l} (0 : 𝓢(V, ℂ)) = 0 := fun l => by ext x; simp
  have hsub_f : ∀ a b : 𝓢(V, ℂ), 𝓕 (a - b) ξ = 𝓕 a ξ - 𝓕 b ξ := fun a b => by
    change (fourierCLM ℂ 𝓢(V, ℂ)) (a - b) ξ = _
    rw [map_sub]
    rfl
  have h0_f : 𝓕 (0 : 𝓢(V, ℂ)) ξ = 0 := by simp
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases k <;>
    simp [q5, Fin.isValue, hcurl_zero, FourierTransform.fourier_neg] <;>
    linarith [sq_nonneg ‖𝓕 (∂_{q0 0} w) ξ‖, sq_nonneg ‖𝓕 (∂_{q0 1} w) ξ‖,
      sq_nonneg ‖𝓕 (∂_{q0 2} w) ξ‖]

private lemma q44 {v w : V → V} (hv : MemLp v ⊤ volume) (hw : MemLp w 2 volume)
    (hdiv : ∀ φ : 𝓢(V, ℝ), ∫ x, ∑ j : Fin 3, v x j * ∂_{q0 j} φ x = 0)
    (hcurl : ∀ Φ : Fin 3 → 𝓢(V, ℝ),
      ∫ x, (v x 0 * (∂_{q0 1} (Φ 2) x - ∂_{q0 2} (Φ 1) x) +
        v x 1 * (∂_{q0 2} (Φ 0) x - ∂_{q0 0} (Φ 2) x) +
        v x 2 * (∂_{q0 0} (Φ 1) x - ∂_{q0 1} (Φ 0) x)) =
      ∫ x, ∑ j : Fin 3, w x j * Φ j x)
    (j k : Fin 3) (φ : 𝓢(V, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ‖∫ x, (v x k : ℂ) *
      ∂_{q0 j} (fourierMultiplierCLM ℂ (fun ξ : V ↦ ((1 - q11 ε ξ : ℝ) : ℂ)) (q29 φ)) x‖ ≤
    ‖hw.toLp w‖ * ‖φ.toLp 2 volume‖ := by
  let φC : 𝓢(V, ℂ) := q29 φ
  have h1c : (fun ξ : V ↦ ((1 - q11 ε ξ : ℝ) : ℂ)).HasTemperateGrowth := by
    have := q16 hε
    fun_prop
  have hq : (fun ξ : V ↦ (q14 ε ξ : ℂ)).HasTemperateGrowth := by
    have := q19 hε
    fun_prop
  let φHigh : 𝓢(V, ℂ) := fourierMultiplierCLM ℂ (fun ξ : V ↦ ((1 - q11 ε ξ : ℝ) : ℂ)) φC
  let wEps : 𝓢(V, ℂ) :=
    ((2 * Real.pi) ^ 2 : ℂ)⁻¹ • fourierMultiplierCLM ℂ (fun ξ : V ↦ (q14 ε ξ : ℂ)) (∂_{q0 j} φC)
  have hlap : -Δ wEps = ∂_{q0 j} φHigh := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM]
    have hcomm : ∂_{q0 j} φHigh =
        fourierMultiplierCLM ℂ (fun ξ : V ↦ ((1 - q11 ε ξ : ℝ) : ℂ)) (∂_{q0 j} φC) := by
      apply (fourierEquiv ℂ 𝓢(V, ℂ)).injective
      have hiR : (inner ℝ · (q0 j)).HasTemperateGrowth := by fun_prop
      ext ξ
      simp only [fourierEquiv_apply, fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply hiR,
        Complex.real_smul, φHigh, fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        smulLeftCLM_apply_apply h1c]
      ring
    rw [hcomm]
    have hnsq : (fun ξ : V ↦ (‖ξ‖ ^ 2 : ℝ)).HasTemperateGrowth := by fun_prop
    rw [← fourierMultiplierCLM_ofReal ℂ hnsq]
    dsimp only [wEps]
    rw [map_smul, ← Complex.coe_smul (-(2 * Real.pi) ^ 2), smul_smul, ← neg_smul]
    have hmul : -(((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((2 * Real.pi : ℂ) ^ 2)⁻¹) = 1 := by
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [hmul, one_smul, fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hq]
    congr 2
    ext ξ
    change ((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((q14 ε ξ : ℝ) : ℂ) = ((1 - q11 ε ξ : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, q20 hε ξ]
  let u : Fin 3 → 𝓢(V, ℂ) := fun m => if m = k then wEps else 0
  have hlap0 : Δ (0 : 𝓢(V, ℂ)) = 0 := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM]
    simp
  have hid : ∫ x, (v x k : ℂ) * ∂_{q0 j} φHigh x =
      ∫ x, ∑ m : Fin 3, (w x m : ℂ) * q5 u m x := by
    have h1 : ∀ x, (v x k : ℂ) * ∂_{q0 j} φHigh x =
        ∑ m : Fin 3, (v x m : ℂ) * (q5 (q5 u) m x - ∂_{q0 m} (q6 u) x) := by
      intro x
      have hu : ∀ m : Fin 3, q5 (q5 u) m x - ∂_{q0 m} (q6 u) x = (-Δ (u m)) x := by
        intro m
        rw [q7 u m]
        simp [sub_apply, neg_apply]
      simp_rw [hu]
      rw [Finset.sum_eq_single k]
      · simp only [u, ↓reduceIte, neg_apply]
        rw [← neg_apply, hlap]
      · intro m _ hmk
        simp [u, hmk, hlap0]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    simp_rw [h1]
    have hsub : ∀ x, ∑ m : Fin 3, (v x m : ℂ) * (q5 (q5 u) m x - ∂_{q0 m} (q6 u) x) =
        (∑ m : Fin 3, (v x m : ℂ) * q5 (q5 u) m x) -
        (∑ m : Fin 3, (v x m : ℂ) * ∂_{q0 m} (q6 u) x) := by
      intro x
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    simp_rw [hsub]
    have hintA : Integrable (fun x ↦ ∑ m : Fin 3, (v x m : ℂ) * q5 (q5 u) m x) volume :=
      integrable_finsetSum Finset.univ fun m _ => q37 hv m (q5 (q5 u) m).integrable
    have hintB : Integrable (fun x ↦ ∑ m : Fin 3, (v x m : ℂ) * ∂_{q0 m} (q6 u) x) volume :=
      integrable_finsetSum Finset.univ fun m _ => q37 hv m (∂_{q0 m} (q6 u)).integrable
    rw [integral_sub hintA hintB, q41 hv hdiv (q6 u), sub_zero,
      q42 hv hw hcurl (q5 u)]
  rw [hid]
  have hint_sum : ∫ x, ∑ m : Fin 3, (w x m : ℂ) * q5 u m x =
      ∑ m : Fin 3, ∫ x, (w x m : ℂ) * q5 u m x :=
    integral_finsetSum Finset.univ fun m _ => q38 hw m (q5 u m)
  rw [hint_sum]
  let fw : Fin 3 → Lp ℂ 2 volume := fun m => (q35 hw m).toLp (fun x ↦ (w x m : ℂ))
  let gc : Fin 3 → Lp ℂ 2 volume := fun m => (q5 u m).toLp 2 volume
  have hterm : ∀ m : Fin 3, ‖∫ x, (w x m : ℂ) * q5 u m x‖ ≤ ‖fw m‖ * ‖gc m‖ := by
    intro m
    have hinn : inner ℂ (fw m) (gc m) = ∫ x, (w x m : ℂ) * q5 u m x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(q35 hw m).coeFn_toLp, (q5 u m).coeFn_toLp 2 volume] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [← hinn]
    exact norm_inner_le_norm (fw m) (gc m)
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun m _ => hterm m) ?_)
  have hcs : ∑ m : Fin 3, ‖fw m‖ * ‖gc m‖ ≤
      √(∑ m : Fin 3, ‖fw m‖ ^ 2) * √(∑ m : Fin 3, ‖gc m‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) (fun m => ‖fw m‖) (fun m => ‖gc m‖)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  refine le_trans hcs ?_
  have hw_norm : √(∑ m : Fin 3, ‖fw m‖ ^ 2) = ‖hw.toLp w‖ := by
    have hsq_sum : ∑ m : Fin 3, ‖fw m‖ ^ 2 = ‖hw.toLp w‖ ^ 2 := by
      have hm : ∀ m : Fin 3, ‖fw m‖ ^ 2 = ∫ x, (w x m) ^ 2 := by
        intro m
        rw [← Complex.ofReal_inj]
        push_cast
        have hinn : (‖fw m‖ : ℂ) ^ 2 = inner ℂ (fw m) (fw m) := by
          rw [inner_self_eq_norm_sq_to_K]
          simp
        rw [hinn, L2.inner_def]
        have heq : (fun x ↦ inner ℂ (fw m x) (fw m x)) =ᵐ[volume] fun x ↦ ((w x m ^ 2 : ℝ) : ℂ) := by
          filter_upwards [(q35 hw m).coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
        rw [integral_congr_ae heq, q40]
      simp_rw [hm]
      have hint_m : ∀ m ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun x ↦ (w x m) ^ 2) volume :=
        fun m _ => by
          convert (q34 hw m).integrable_mul (q34 hw m) using 1
          ext x
          simp [sq]
      rw [← integral_finsetSum Finset.univ hint_m]
      have htot : ‖hw.toLp w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hw.coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      rw [htot]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact (q2 (w x)).symm
    rw [hsq_sum, Real.sqrt_sq (norm_nonneg _)]
  have hc_norm : √(∑ m : Fin 3, ‖gc m‖ ^ 2) ≤ ‖φ.toLp 2 volume‖ := by
    have hφ_norm : ‖φC.toLp 2 volume‖ = ‖φ.toLp 2 volume‖ := by
      rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num),
        SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
      congr 2
      ext x
      simp [φC, q29]
    rw [← hφ_norm]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    have hplan : ∀ m : Fin 3, ‖gc m‖ ^ 2 = ∫ ξ, ‖𝓕 (q5 u m) ξ‖ ^ 2 := by
      intro m
      have h1 : ‖gc m‖ = ‖(𝓕 (q5 u m)).toLp 2 volume‖ :=
        (SchwartzMap.norm_fourier_toL2_eq (q5 u m)).symm
      rw [h1, SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
      have hpos : 0 ≤ ∫ ξ, ‖𝓕 (q5 u m) ξ‖ ^ (2 : ℝ) := by positivity
      simp only [ENNReal.toReal_ofNat]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos]
      norm_num
    simp_rw [hplan]
    have hint_c : ∀ m ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun ξ ↦ ‖𝓕 (q5 u m) ξ‖ ^ 2) volume := fun m _ => by
      convert ((𝓕 (q5 u m)).memLp 2 volume).norm.integrable_mul
        ((𝓕 (q5 u m)).memLp 2 volume).norm using 1
      ext ξ
      simp [sq]
    rw [← integral_finsetSum Finset.univ hint_c]
    have hpw : ∀ ξ : V, ∑ m : Fin 3, ‖𝓕 (q5 u m) ξ‖ ^ 2 ≤ ‖𝓕 φC ξ‖ ^ 2 := by
      intro ξ
      have hdl : ∀ l : Fin 3,
          𝓕 (∂_{q0 l} wEps) ξ = -((ξ l * ξ j * q14 ε ξ : ℝ) : ℂ) * 𝓕 φC ξ := by
        intro l
        have hi_l : (inner ℝ · (q0 l)).HasTemperateGrowth := by fun_prop
        have hi_j : (inner ℝ · (q0 j)).HasTemperateGrowth := by fun_prop
        rw [fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply hi_l]
        simp only [wEps, fourier_smul, smul_apply, fourierMultiplierCLM_apply,
          FourierTransform.fourier_fourierInv_eq, smulLeftCLM_apply_apply hq,
          fourier_lineDerivOp_eq, smulLeftCLM_apply_apply hi_j, Complex.real_smul]
        rw [q1, q1]
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) * ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
            (2 * Real.pi * Complex.I) = -1 := by
          rw [mul_right_comm]
          have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (2 * Real.pi * Complex.I) =
              -(2 * (Real.pi : ℂ)) ^ 2 := by
            linear_combination (4 * (Real.pi : ℂ) ^ 2) * Complex.I_sq
          rw [h2]
          field_simp [Real.pi_ne_zero]
        push_cast
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((ξ l : ℂ) * (((2 * Real.pi : ℂ) ^ 2)⁻¹ *
              ((q14 ε ξ : ℂ) * ((2 * Real.pi * Complex.I) * ((ξ j : ℂ) * 𝓕 φC ξ)))))
            = ((2 * (Real.pi : ℂ) * Complex.I) * ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
                (2 * Real.pi * Complex.I)) * ((ξ l : ℂ) * (ξ j : ℂ) * (q14 ε ξ : ℂ) * 𝓕 φC ξ) := by ring
          _ = -((ξ l : ℂ) * (ξ j : ℂ) * (q14 ε ξ : ℂ)) * 𝓕 φC ξ := by rw [hpi]; ring
      refine le_trans (q43 wEps k ξ) ?_
      simp_rw [hdl, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Finset.sum_mul]
      calc (∑ l : Fin 3, (ξ l * ξ j * q14 ε ξ) ^ 2) * ‖𝓕 φC ξ‖ ^ 2
          ≤ 1 * ‖𝓕 φC ξ‖ ^ 2 := by gcongr; exact q21 hε j ξ
        _ = ‖𝓕 φC ξ‖ ^ 2 := one_mul _
    have hint_φ : Integrable (fun ξ ↦ ‖𝓕 φC ξ‖ ^ 2) volume := by
      convert ((𝓕 φC).memLp 2 volume).norm.integrable_mul ((𝓕 φC).memLp 2 volume).norm using 1
      ext ξ
      simp [sq]
    refine le_trans (integral_mono (integrable_finsetSum Finset.univ hint_c) hint_φ hpw) ?_
    have h2 : ‖(𝓕 φC).toLp 2 volume‖ ^ 2 = ∫ ξ, ‖𝓕 φC ξ‖ ^ 2 := by
      rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
      have hpos : 0 ≤ ∫ ξ, ‖𝓕 φC ξ‖ ^ (2 : ℝ) := by positivity
      simp only [ENNReal.toReal_ofNat]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos]
      norm_num
    rw [← h2, SchwartzMap.norm_fourier_toL2_eq]
  rw [hw_norm]
  gcongr

private lemma q45 {v : V → V} (hv : MemLp v ⊤ volume)
    (j k : Fin 3) (φ : 𝓢(V, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ‖∫ x, (v x k : ℂ) *
      ∂_{q0 j} (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (q25 ε hε) (q29 φ)) x‖ ≤
    (eLpNormEssSup v volume).toReal * (∫ y : V, ‖∂_{q0 j} q24 y‖) * (∫ x : V, ‖φ x‖) * ε := by
  let φC : 𝓢(V, ℂ) := q29 φ
  let conv := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (q25 ε hε) φC
  let dconv := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (∂_{q0 j} (q25 ε hε)) φC
  have hd : ∂_{q0 j} conv = dconv := by
    apply (fourierEquiv ℂ 𝓢(V, ℂ)).injective
    have hi : (inner ℝ · (q0 j)).HasTemperateGrowth := by fun_prop
    ext ξ
    simp only [fourierEquiv_apply, fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply hi,
      Complex.real_smul, conv, dconv, SchwartzMap.fourier_convolution, pairing_apply_apply,
      ContinuousLinearMap.mul_apply']
    ring
  rw [hd]
  have hlt : eLpNormEssSup v volume ≠ ⊤ := by
    have := hv.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at this
    exact this.ne
  let M : ℝ := (eLpNormEssSup v volume).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hae : ∀ᵐ x ∂volume, ‖(v x k : ℂ) * dconv x‖ ≤ M * ‖dconv x‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := volume)] with x hx
    have hnx : ‖v x‖ ≤ M := by
      rw [← ENNReal.ofReal_le_ofReal_iff hM, ENNReal.ofReal_toReal hlt, ofReal_norm]
      exact hx
    rw [norm_mul, Complex.norm_real]
    gcongr
    exact le_trans (PiLp.norm_apply_le (v x) k) hnx
  refine le_trans (norm_integral_le_integral_norm _) ?_
  refine le_trans (integral_mono_ae (q37 hv k dconv.integrable).norm
    (dconv.integrable.norm.const_mul M) hae) ?_
  rw [MeasureTheory.integral_const_mul]
  have hdconv_le : ∫ x, ‖dconv x‖ ≤ (∫ x, ‖∂_{q0 j} (q25 ε hε) x‖) * (∫ x, ‖φ x‖) := by
    have hpw : ∀ x : V, ‖dconv x‖ ≤
        ((fun y : V ↦ ‖∂_{q0 j} (q25 ε hε) y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
          (fun y : V ↦ ‖φC y‖)) x := by
      intro x
      change ‖SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (∂_{q0 j} (q25 ε hε)) φC x‖ ≤ _
      rw [SchwartzMap.convolution_apply]
      change ‖∫ t, ∂_{q0 j} (q25 ε hε) t * φC (x - t)‖ ≤
        ∫ t, ‖∂_{q0 j} (q25 ε hε) t‖ * ‖φC (x - t)‖
      refine le_trans (norm_integral_le_integral_norm _) ?_
      simp_rw [norm_mul]
      exact le_rfl
    have hint1 : Integrable (fun y ↦ ‖∂_{q0 j} (q25 ε hε) y‖) volume :=
      (∂_{q0 j} (q25 ε hε)).integrable.norm
    have hint2 : Integrable (fun y ↦ ‖φC y‖) volume := φC.integrable.norm
    refine le_trans (integral_mono dconv.integrable.norm
      (hint1.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hint2) hpw) ?_
    rw [MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hint1 hint2]
    have hφn : ∫ x, ‖φC x‖ = ∫ x, ‖φ x‖ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [φC, q29, Complex.norm_real]
    rw [ContinuousLinearMap.mul_apply', hφn]
  refine le_trans (mul_le_mul_of_nonneg_left hdconv_le hM) ?_
  rw [q28 hε j]
  linarith [le_of_eq (by ring :
    M * (ε * (∫ y : V, ‖∂_{q0 j} q24 y‖) * ∫ x, ‖φ x‖) =
    M * (∫ y : V, ‖∂_{q0 j} q24 y‖) * (∫ x, ‖φ x‖) * ε)]

private lemma q46 {v w : V → V} (hv : MemLp v ⊤ volume) (hw : MemLp w 2 volume)
    (hdiv : ∀ φ : 𝓢(V, ℝ), ∫ x, ∑ j : Fin 3, v x j * ∂_{q0 j} φ x = 0)
    (hcurl : ∀ Φ : Fin 3 → 𝓢(V, ℝ),
      ∫ x, (v x 0 * (∂_{q0 1} (Φ 2) x - ∂_{q0 2} (Φ 1) x) +
        v x 1 * (∂_{q0 2} (Φ 0) x - ∂_{q0 0} (Φ 2) x) +
        v x 2 * (∂_{q0 0} (Φ 1) x - ∂_{q0 1} (Φ 0) x)) =
      ∫ x, ∑ j : Fin 3, w x j * Φ j x)
    (j k : Fin 3) (φ : 𝓢(V, ℝ)) :
    |∫ x, v x k * ∂_{q0 j} φ x| ≤ ‖hw.toLp w‖ * ‖φ.toLp 2 volume‖ := by
  let C : ℝ := (eLpNormEssSup v volume).toReal * (∫ y : V, ‖∂_{q0 j} q24 y‖) * (∫ x : V, ‖φ x‖)
  have hC : 0 ≤ C := by positivity
  have heps : ∀ ε : ℝ, 0 < ε →
      |∫ x, v x k * ∂_{q0 j} φ x| ≤ ‖hw.toLp w‖ * ‖φ.toLp 2 volume‖ + C * ε := by
    intro ε hε
    let φC : 𝓢(V, ℂ) := q29 φ
    let φHigh := fourierMultiplierCLM ℂ (fun ξ : V ↦ ((1 - q11 ε ξ : ℝ) : ℂ)) φC
    let φLow := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (q25 ε hε) φC
    have hsplit : φC = φHigh + φLow := by
      apply (fourierEquiv ℂ 𝓢(V, ℂ)).injective
      have h1c : (fun ξ : V ↦ ((1 - q11 ε ξ : ℝ) : ℂ)).HasTemperateGrowth := by
        have := q16 hε
        fun_prop
      rw [fourierEquiv_apply, fourierEquiv_apply, FourierTransform.fourier_add]
      ext ξ
      simp only [add_apply, φHigh, φLow,
        fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        smulLeftCLM_apply_apply h1c, SchwartzMap.fourier_convolution, pairing_apply_apply,
        ContinuousLinearMap.mul_apply', q26 hε ξ]
      push_cast
      ring
    have hd_split : ∂_{q0 j} φC = ∂_{q0 j} φHigh + ∂_{q0 j} φLow := by
      rw [hsplit, LineDeriv.lineDerivOp_add]
    have hreal : ((∫ x, v x k * ∂_{q0 j} φ x : ℝ) : ℂ) = ∫ x, (v x k : ℂ) * ∂_{q0 j} φC x := by
      rw [← q40]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hder : ∂_{q0 j} φC x = ((∂_{q0 j} φ x : ℝ) : ℂ) :=
        congrArg (fun f : 𝓢(V, ℂ) => f x) (q32 Complex.ofRealCLM φ (q0 j))
      dsimp only
      rw [hder, Complex.ofReal_mul]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hreal, hd_split]
    have hadd_f : ∀ x, (v x k : ℂ) * (∂_{q0 j} φHigh + ∂_{q0 j} φLow) x =
        (v x k : ℂ) * ∂_{q0 j} φHigh x + (v x k : ℂ) * ∂_{q0 j} φLow x := fun x => by
      simp [add_apply, mul_add]
    simp_rw [hadd_f]
    rw [integral_add (q37 hv k (∂_{q0 j} φHigh).integrable)
      (q37 hv k (∂_{q0 j} φLow).integrable)]
    refine le_trans (norm_add_le _ _) ?_
    exact add_le_add (q44 hv hw hdiv hcurl j k φ hε) (q45 hv j k φ hε)
  by_contra! hlt
  have hdiff : 0 < |∫ x, v x k * ∂_{q0 j} φ x| - ‖hw.toLp w‖ * ‖φ.toLp 2 volume‖ := by linarith
  by_cases hC0 : C = 0
  · linarith [heps 1 zero_lt_one, hC0]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    let ε := (|∫ x, v x k * ∂_{q0 j} φ x| - ‖hw.toLp w‖ * ‖φ.toLp 2 volume‖) / (2 * C)
    have hε : 0 < ε := by positivity
    have := heps ε hε
    have hCε : C * ε = (|∫ x, v x k * ∂_{q0 j} φ x| - ‖hw.toLp w‖ * ‖φ.toLp 2 volume‖) / 2 := by
      dsimp [ε]
      field_simp [hCpos.ne']
    linarith

theorem strong_result :
    ∀ (v : V → V),
      MemLp v ⊤ volume →
      (∀ φ : 𝓢(V, ℝ),
        ∫ x, ∑ j : Fin 3, v x j * ∂_{q0 j} φ x = 0) →
      (∃ w : V → V,
        MemLp w 2 volume ∧
        ∀ Φ : Fin 3 → 𝓢(V, ℝ),
          ∫ x,
            (v x 0 * (∂_{q0 1} (Φ 2) x - ∂_{q0 2} (Φ 1) x) +
            v x 1 * (∂_{q0 2} (Φ 0) x - ∂_{q0 0} (Φ 2) x) +
            v x 2 * (∂_{q0 0} (Φ 1) x - ∂_{q0 1} (Φ 0) x)) =
          ∫ x, ∑ j : Fin 3, w x j * Φ j x) →
      ∀ j k : Fin 3,
        ∃ g : V → ℝ,
          MemLp g 2 volume ∧
          ∀ φ : 𝓢(V, ℝ),
            ∫ x, g x * φ x = - ∫ x, v x k * ∂_{q0 j} φ x := by
  rintro v hv hdiv ⟨w, hw, hcurl⟩ j k
  let T : 𝓢(V, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ - ∫ x, v x k * ∂_{q0 j} φ x
      map_add' := fun φ₁ φ₂ ↦ by
        simp_rw [LineDeriv.lineDerivOp_add, add_apply, mul_add]
        rw [integral_add (q36 hv k (∂_{q0 j} φ₁).integrable)
          (q36 hv k (∂_{q0 j} φ₂).integrable)]
        ring
      map_smul' := fun c φ ↦ by
        simp only [LineDeriv.lineDerivOp_smul, smul_apply, smul_eq_mul, mul_left_comm (v _ k) c,
          integral_const_mul, RingHom.id_apply]
        ring }
  let eLp : 𝓢(V, ℝ) →ₗ[ℝ] Lp ℝ 2 volume := (SchwartzMap.toLpCLM ℝ ℝ 2 volume).toLinearMap
  have hdense : DenseRange eLp := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hbd : ∃ C : ℝ, ∀ φ : 𝓢(V, ℝ), ‖T φ‖ ≤ C * ‖eLp φ‖ := by
    refine ⟨‖hw.toLp w‖, fun φ => ?_⟩
    change ‖-∫ x, v x k * ∂_{q0 j} φ x‖ ≤ ‖hw.toLp w‖ * ‖φ.toLp 2 volume‖
    rw [Real.norm_eq_abs, abs_neg]
    exact q46 hv hw hdiv hcurl j k φ
  let Tbar : Lp ℝ 2 volume →L[ℝ] ℝ := T.extendOfNorm eLp
  let G : Lp ℝ 2 volume := (InnerProductSpace.toDual ℝ (Lp ℝ 2 volume)).symm Tbar
  refine ⟨(G : V → ℝ), Lp.memLp G, fun φ => ?_⟩
  have h1 : ∫ x, (G : V → ℝ) x * φ x = inner ℝ G (eLp φ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume] with x hx
    change (G : V → ℝ) x * φ x = inner ℝ (G x) ((φ.toLp 2 volume) x)
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1, InnerProductSpace.toDual_symm_apply]
  exact LinearMap.extendOfNorm_eq hdense hbd φ

end MO487762

theorem OMA.solution : type_of% @OMA.S_mo_487762.main := by
  intro v hv _hv0 hdiv hcurl j k
  exact MO487762.strong_result v hv hdiv hcurl j k

end
