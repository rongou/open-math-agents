import OMAStatements.S_mo_412556
import Mathlib.Probability.Distributions.Gaussian.Multivariate

-- Crux: For every finite type ι and all u v in EuclideanSpace ℝ ι satisfying
-- ‖u‖ = ‖v‖ = 1 and -1 < ⟪u, v⟫ < 1, if X has standard Gaussian law on
-- EuclideanSpace ℝ ι, then E[sgn(⟪u, X⟫) * sgn(⟪v, X⟫)] =
-- (2 / π) * arcsin(⟪u, v⟫), where sgn(x) = 1 for x ≥ 0 and -1 for x < 0.

namespace OMA
section GaussianRounding

open Set MeasureTheory ProbabilityTheory Real
private noncomputable def roundSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma measurable_roundSign : Measurable roundSign :=
  measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const

private lemma roundSign_cases (x : ℝ) : roundSign x = 1 ∨ roundSign x = -1 := by
  unfold roundSign
  split <;> simp

private lemma roundSign_mul_pos (r x : ℝ) (hr : 0 < r) : roundSign (r * x) = roundSign x := by
  simp [roundSign, mul_nonneg_iff_of_pos_left hr]

private lemma integral_round_angle (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ π) :
    (∫ a in Ioo (-π) π, roundSign (sin a) * roundSign (sin (a - θ))) = 2 * π - 4 * θ := by
  let f (a : ℝ) := roundSign (sin a) * roundSign (sin (a - θ))
  have hf : Measurable f := (measurable_roundSign.comp (by fun_prop)).mul
    (measurable_roundSign.comp (by fun_prop))
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    apply intervalIntegrable_iff.mpr
    apply IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top) hf.aestronglyMeasurable 1
    exact ae_of_all _ fun x => by
      rcases roundSign_cases (sin x) with h | h <;>
        rcases roundSign_cases (sin (x - θ)) with h' | h' <;> simp [f, h, h']
  have hc {a b k : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioo a b, f x = k) :
      (∫ x in a..b, f x) = (b - a) * k := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h
  have h₁ : (∫ a in -π..(θ - π), f a) = (θ - π - -π) * (-1) := by
    apply hc (by linarith)
    intro a ha
    have h : sin a < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ha.2]) ha.1
    have h' : 0 < sin (a - θ) := by
      rw [← Real.sin_add_two_pi]
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [ha.1, ha.2]
    simp [f, roundSign, h.not_ge, h'.le]
  have h₂ : (∫ a in (θ - π)..0, f a) = (0 - (θ - π)) * 1 := by
    apply hc (by linarith)
    intro a ha
    have h : sin a < 0 := Real.sin_neg_of_neg_of_neg_pi_lt ha.2 (by linarith [ha.1])
    have h' : sin (a - θ) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ha.2]) (by linarith [ha.1])
    simp [f, roundSign, h.not_ge, h'.not_ge]
  have h₃ : (∫ a in 0..θ, f a) = (θ - 0) * (-1) := by
    apply hc hθ₀
    intro a ha
    have h : 0 < sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans_le hθπ)
    have h' : sin (a - θ) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ha.2]) (by linarith [ha.1])
    simp [f, roundSign, h.le, h'.not_ge]
  have h₄ : (∫ a in θ..π, f a) = (π - θ) * 1 := by
    apply hc hθπ
    intro a ha
    have h : 0 < sin a := Real.sin_pos_of_pos_of_lt_pi (hθ₀.trans_lt ha.1) ha.2
    have h' : 0 < sin (a - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1]) (by linarith [ha.2])
    simp [f, roundSign, h.le, h'.le]
  change (∫ a in Ioo (-π) π, f a) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-π) (θ - π)) (hi (θ - π) 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 θ) (hi θ π), h₁, h₂, h₃, h₄]
  ring

private noncomputable def normalPair : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

private lemma integral_normalPair_polar (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (h : ∀ r a : ℝ, 0 < r → f (r * cos a, r * sin a) = g a) :
    (∫ p, f p ∂normalPair) = (2 * π)⁻¹ * ∫ a in Ioo (-π) π, g a := by
  let d (x : ℝ) := gaussianPDFReal 0 1 x
  let w (r : ℝ) : ℝ := (√(2 * π))⁻¹ ^ 2 * exp (-(r ^ 2) / 2)
  have hp (r a : ℝ) : d (r * cos a) * d (r * sin a) = w r := by
    dsimp [d, w, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_mul_mul_comm, ← sq, ← exp_add]
    congr 2
    calc
      -(r * cos a) ^ 2 / 2 + -(r * sin a) ^ 2 / 2 =
          -(r ^ 2) / 2 * (sin a ^ 2 + cos a ^ 2) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq, mul_one]
  have hc (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ)
      (hFG : ∀ r a : ℝ, 0 < r → F (r * cos a, r * sin a) = G a) :
      (∫ p, F p ∂normalPair) =
        (∫ r in Ioi 0, r * w r) * ∫ a in Ioo (-π) π, G a := by
    have hpdf : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
      gaussianReal_of_var_ne_zero 0 one_ne_zero
    simp only [normalPair, hpdf]
    rw [prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
      integral_withDensity_eq_integral_toReal_smul]
    · simp_rw [ENNReal.toReal_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
      change (∫ p : ℝ × ℝ, (d p.1 * d p.2) * F p) = _
      rw [← integral_comp_polarCoord_symm]
      change (∫ p in (Ioi (0 : ℝ) ×ˢ Ioo (-π) π),
        p.1 * ((d (p.1 * cos p.2) * d (p.1 * sin p.2)) *
          F (p.1 * cos p.2, p.1 * sin p.2))) = _
      calc
        _ = ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (p.1 * w p.1) * G p.2 := by
          apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
          intro p hp'
          dsimp only
          rw [hp, hFG _ _ hp'.1]
          exact (mul_assoc p.1 (w p.1) (G p.2)).symm
        _ = _ := by
          change (∫ p, (p.1 * w p.1) * G p.2 ∂
            ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi 0 ×ˢ Ioo (-π) π)) = _
          rw [← Measure.prod_restrict]
          exact integral_prod_mul (fun r : ℝ => r * w r) G
    · exact (measurable_gaussianPDF _ _).comp measurable_fst |>.mul
        ((measurable_gaussianPDF _ _).comp measurable_snd)
    · exact ae_of_all _ fun p => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top
  have hmass := hc (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
  have hlen : (∫ _ : ℝ in Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
      intervalIntegral.integral_const]
    simp
    ring
  haveI : IsProbabilityMeasure normalPair := by unfold normalPair; infer_instance
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, hlen] at hmass
  have hw : (∫ r in Ioi 0, r * w r) = (2 * π)⁻¹ := by
    field_simp
    linear_combination hmass.symm
  rw [hc f g h, hw]

private lemma integral_normalPair_sign (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ π) :
    (∫ p, roundSign p.2 * roundSign (cos θ * p.2 - sin θ * p.1) ∂normalPair) =
      2 / π * (π / 2 - θ) := by
  rw [integral_normalPair_polar _ (fun a => roundSign (sin a) * roundSign (sin (a - θ))),
    integral_round_angle θ hθ₀ hθπ]
  · field_simp
    <;> ring
  · intro r a hr
    have h : cos θ * (r * sin a) - sin θ * (r * cos a) = r * sin (a - θ) := by
      rw [sin_sub]
      ring
    rw [h, roundSign_mul_pos _ _ hr, roundSign_mul_pos _ _ hr]

open scoped RealInnerProductSpace

private lemma integral_gaussian_sign {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hl : -1 < ⟪u, v⟫) (hr : ⟪u, v⟫ < 1) :
    (∫ x, roundSign ⟪u, x⟫ * roundSign ⟪v, x⟫
      ∂(stdGaussian (EuclideanSpace ℝ ι))) = (2 / π) * arcsin ⟪u, v⟫ := by
  let E := EuclideanSpace ℝ ι
  let μ := stdGaussian E
  let θ := arccos ⟪u, v⟫
  have hθ₀ : 0 < θ := arccos_pos.mpr hr
  have hθπ : θ < π := arccos_lt_pi.mpr hl
  have hc : cos θ = ⟪u, v⟫ := cos_arccos hl.le hr.le
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  let w : E := (sin θ)⁻¹ • (cos θ • u - v)
  have huw : ⟪u, w⟫ = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hc]
  have hw : ‖w‖ = 1 := by
    have hnorm : ‖cos θ • u - v‖ = sin θ := by
      have hsq : ‖cos θ • u - v‖ ^ 2 = sin θ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, hu, hv, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_left, ← hc]
        nlinarith [sin_sq_add_cos_sq θ]
      nlinarith [norm_nonneg (cos θ • u - v)]
    simp [w, norm_smul, hnorm, Real.norm_eq_abs, abs_inv, abs_of_pos hs, hs.ne']
  have hv' : v = cos θ • u - sin θ • w := by
    simp [w, smul_smul, hs.ne']
  let L : E →L[ℝ] ℝ := innerSL ℝ u
  let K : E →L[ℝ] ℝ := innerSL ℝ w
  have hLw (z : E) (hz : ‖z‖ = 1) : μ.map (innerSL ℝ z) = gaussianReal 0 1 := by
    change (stdGaussian E).map (innerSL ℝ z) = _
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hz]
    norm_num
  have hi : IndepFun L K μ := by
    apply HasGaussianLaw.indepFun_of_covariance_eq_zero
    · change HasGaussianLaw (L.prod K) μ
      exact IsGaussian.hasGaussianLaw
    · change cov[fun x ↦ ⟪u, x⟫, fun x ↦ ⟪w, x⟫; μ] = 0
      rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
      exact huw
  have hmap : μ.map (fun x => (K x, L x)) = normalPair := by
    rw [hi.symm.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    exact congrArg₂ Measure.prod (hLw w hw) (hLw u hu)
  let F : ℝ × ℝ → ℝ := fun p =>
    roundSign p.2 * roundSign (cos θ * p.2 - sin θ * p.1)
  have hf : Measurable F := (measurable_roundSign.comp (by fun_prop)).mul
    (measurable_roundSign.comp (by fun_prop))
  change (∫ x, roundSign ⟪u, x⟫ * roundSign ⟪v, x⟫ ∂μ) = _
  calc
    _ = ∫ p, F p ∂normalPair := by
      rw [← hmap, integral_map (by fun_prop) hf.aestronglyMeasurable]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      have hV : ⟪v, x⟫ = cos θ * L x - sin θ * K x := by
        calc
          _ = ⟪cos θ • u - sin θ • w, x⟫ := congrArg (fun z : E => ⟪z, x⟫) hv'
          _ = _ := by simp [L, K, inner_sub_left, real_inner_smul_left]
      change roundSign ⟪u, x⟫ * roundSign ⟪v, x⟫ = F (K x, L x)
      rw [hV]
      rfl
    _ = _ := by
      rw [integral_normalPair_sign θ hθ₀.le hθπ.le, Real.arcsin_eq_pi_div_two_sub_arccos]

end GaussianRounding

open Matrix Set
open scoped BigOperators RealInnerProductSpace MatrixOrder
open OMA.S_mo_412556

private lemma psd_closed {ι : Type*} [Fintype ι] :
    IsClosed {C : Matrix ι ι ℝ | C.PosSemidef} := by
  classical
  have h : {C : Matrix ι ι ℝ | C.PosSemidef} =
      {C : Matrix ι ι ℝ | Cᴴ = C} ∩
        ⋂ x : ι → ℝ, {C : Matrix ι ι ℝ | 0 ≤ x ⬝ᵥ C.mulVec x} := by
    ext C
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [h]
  refine (isClosed_eq ?_ continuous_id).inter (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  · change Continuous (fun C : Matrix ι ι ℝ => Cᴴ)
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun C : Matrix ι ι ℝ => star (C j i))
    simp only [star_trivial]
    fun_prop
  · unfold dotProduct Matrix.mulVec
    fun_prop

private lemma ell_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : IsElliptope C) :
    ∃ u : ι → EuclideanSpace ℝ ι,
      (∀ i, ‖u i‖ = 1) ∧ ∀ i j, ⟪u i, u j⟫ = C i j := by
  have hsq := CFC.sqrt_mul_sqrt_self C hC.1.nonneg
  let B := CFC.sqrt C
  have hB : B.IsHermitian := (CFC.sqrt_nonneg C).posSemidef.isHermitian
  let u (i : ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 (B i)
  have h (i j : ι) : ⟪u i, u j⟫ = C i j := by
    rw [← hsq]
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    have hh := congr_fun (congr_fun hB.eq k) j
    change B j k = B k j at hh
    change B j k * star (B i k) = B i k * B k j
    rw [star_trivial, hh, mul_comm]
  refine ⟨u, ?_, h⟩
  intro i
  have hsq' : ‖u i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h, hC.2]
  nlinarith [norm_nonneg (u i)]

private lemma ell_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : IsElliptope C) (i j : ι) : |C i j| ≤ 1 := by
  obtain ⟨u, hu, h⟩ := ell_gram hC
  rw [← h i j]
  simpa only [hu, one_mul] using abs_real_inner_le_norm (u i) (u j)

private lemma ell_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ({C : Matrix ι ι ℝ | IsElliptope C} : Set _).Nonempty :=
  ⟨1, Matrix.PosSemidef.one, by simp⟩

private lemma ell_compact {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsCompact {C : Matrix ι ι ℝ | IsElliptope C} := by
  have eq : {C : Matrix ι ι ℝ | IsElliptope C} =
      {C : Matrix ι ι ℝ | C.PosSemidef} ∩ ⋂ i : ι, {C : Matrix ι ι ℝ | C i i = 1} := by
    ext C
    simp [IsElliptope]
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι => isCompact_Icc (α := ℝ)
      (a := -1) (b := 1))
  · rw [eq]
    exact psd_closed.inter (isClosed_iInter fun i =>
      isClosed_eq ((continuous_apply i).comp (continuous_apply i)) continuous_const)
  · intro C hC
    simp only [mem_pi, mem_univ, forall_const, mem_Icc]
    exact fun i j => abs_le.mp (ell_abs hC i j)

private lemma ell_max {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ∃ C : Matrix ι ι ℝ, IsElliptope C ∧ (C * M).trace = elliptopeRelax M ∧
      ∀ D : Matrix ι ι ℝ, IsElliptope D → (D * M).trace ≤ (C * M).trace := by
  have hc : Continuous (fun C : Matrix ι ι ℝ => (C * M).trace) := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]
    fun_prop
  obtain ⟨C, hC, h⟩ := ell_compact.exists_isMaxOn ell_nonempty hc.continuousOn
  have h' : ∀ D : Matrix ι ι ℝ, IsElliptope D → (D * M).trace ≤ (C * M).trace := h
  refine ⟨C, hC, ?_, h'⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨C, hC, rfl⟩, fun v ⟨D, hD, hv⟩ => hv ▸ h' D hD⟩

private lemma sign_max {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x y : Fin n → ℝ, IsSignVec x ∧ IsSignVec y ∧ x ⬝ᵥ A.mulVec y = bilinMax A ∧
      ∀ z w : Fin n → ℝ, IsSignVec z → IsSignVec w → z ⬝ᵥ A.mulVec w ≤ bilinMax A := by
  classical
  let s : Set ℝ := {v | ∃ x y : Fin n → ℝ, IsSignVec x ∧ IsSignVec y ∧ v = x ⬝ᵥ A.mulVec y}
  have hfin : s.Finite := by
    let p : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ ({1, -1} : Set ℝ)}
    have hp : p.Finite := Set.Finite.pi' fun _ : Fin n => (finite_singleton (-1 : ℝ)).insert 1
    have hs : s = (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 ⬝ᵥ A.mulVec z.2) '' (p ×ˢ p) := by
      ext v
      simp [s, p, IsSignVec, eq_comm, and_assoc]
    rw [hs]
    exact (hp.prod hp).image _
  have hn : s.Nonempty := ⟨_, fun _ => 1, fun _ => 1, by simp [IsSignVec], by simp [IsSignVec], rfl⟩
  obtain ⟨v, ⟨x, y, hx, hy, hv⟩, hmax⟩ := s.exists_max_image id hfin hn
  have he : bilinMax A = v := IsGreatest.csSup_eq ⟨⟨x, y, hx, hy, hv⟩, (fun w hw => hmax w hw)⟩
  exact ⟨x, y, hx, hy, hv.symm.trans he.symm, fun z w hz hw => he.symm ▸ hmax _ ⟨z, w, hz, hw, rfl⟩⟩

private lemma block_herm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (blockSym A).IsHermitian := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [blockSym, Matrix.conjTranspose_apply]

private lemma trace_block {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hC : C.IsHermitian) :
    (C * blockSym A).trace = ∑ i, ∑ j, A i j * C (.inl i) (.inr j) := by
  have h (i j) : C (.inr j) (.inl i) = C (.inl i) (.inr j) := by
    simpa using congr_fun (congr_fun hC.eq (.inl i)) (.inr j)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
    blockSym, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, h]
  rw [Finset.sum_comm (f := fun j i => C (.inl i) (.inr j) * (1 / 2 * A i j))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma trace_shift {n : ℕ} (M C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hC : IsElliptope C) (r : ℝ) :
    (C * (M + r • (1 : Matrix _ _ ℝ))).trace =
      (C * M).trace + (2 * (n : ℝ)) * r := by
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, mul_one, Matrix.trace_smul]
  simp [Matrix.trace, Matrix.diag, hC.2, Fintype.card_sum, Nat.cast_add]
  ring

set_option maxHeartbeats 600000 in
private lemma psd_shift {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) : ∃ r : ℝ, 0 ≤ r ∧ (M + r • (1 : Matrix ι ι ℝ)).PosSemidef := by
  classical
  let r := ∑ i, |hM.eigenvalues i|
  refine ⟨r, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  let U := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hM.eigenvectorUnitary
  have hd : M = U (Matrix.diagonal hM.eigenvalues) := by simpa [U] using hM.spectral_theorem
  have hdiag : Matrix.diagonal (fun _ : ι => r) = r • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hd' : U (Matrix.diagonal (fun _ : ι => r)) = r • (1 : Matrix ι ι ℝ) := by
    rw [hdiag, map_smul, map_one]
  have he : M + r • (1 : Matrix ι ι ℝ) = U (Matrix.diagonal fun i => hM.eigenvalues i + r) := by
    calc
      _ = U (Matrix.diagonal hM.eigenvalues) + U (Matrix.diagonal fun _ => r) :=
        congrArg₂ (· + ·) hd hd'.symm
      _ = _ := by rw [← map_add, ← Matrix.diagonal_add]
  rw [he]
  have h0 : (Matrix.diagonal fun i => hM.eigenvalues i + r).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    change 0 ≤ hM.eigenvalues i + r
    have h₁ : |hM.eigenvalues i| ≤ r :=
      Finset.single_le_sum (f := fun j => |hM.eigenvalues j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans h₁)
  dsimp [U]
  exact (Unitary.isUnit_coe (U := hM.eigenvectorUnitary)).posSemidef_star_right_conjugate_iff.mpr h0
private noncomputable def krivineScale : ℝ := Real.log (1 + √2)

private lemma krivineScale_pos : 0 < krivineScale := by
  unfold krivineScale
  apply Real.log_pos
  have : 0 < √(2 : ℝ) := by positivity
  linarith

private lemma sinh_krivineScale : Real.sinh krivineScale = 1 := by
  have hs : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < 1 + √(2 : ℝ) := by positivity
  have hi : (1 + √(2 : ℝ))⁻¹ = √(2 : ℝ) - 1 := by
    field_simp
    nlinarith
  rw [Real.sinh_eq, Real.exp_neg, krivineScale, Real.exp_log hp, hi]
  ring

private lemma krivineScale_lt : krivineScale < Real.pi / 2 := by
  have h := Real.self_lt_sinh_iff.mpr krivineScale_pos
  rw [sinh_krivineScale] at h
  linarith [Real.pi_gt_three]

private lemma krivine_transform {n : ℕ} {C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hC : IsElliptope C) :
    ∃ D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, IsElliptope D ∧
      ∀ i j : Fin n, D (.inl i) (.inr j) = Real.sin (krivineScale * C (.inl i) (.inr j)) := by
  let ι := Fin n ⊕ Fin n
  let ε (k : ℕ) : ι → ℝ := Sum.elim (fun _ => 1) (fun _ => (-1) ^ k)
  let P (k : ℕ) : Matrix ι ι ℝ := fun i j => C i j ^ k
  have hP (k : ℕ) : (P k).PosSemidef := by
    induction k with
    | zero =>
      have h := Matrix.posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ))
      convert h using 1
      ext i j
      simp [P, Matrix.vecMulVec_apply]
    | succ k hk =>
      have he : P (k + 1) = Matrix.hadamard (P k) C := by
        ext i j
        change C i j ^ (k + 1) = C i j ^ k * C i j
        exact pow_succ _ _
      rw [he]
      exact hk.hadamard hC.1
  let W (k : ℕ) : ℝ := krivineScale ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
  let B (k : ℕ) : Matrix ι ι ℝ := W k • (Matrix.hadamard
    (Matrix.vecMulVec (ε k) (ε k)) (P (2 * k + 1)))
  have hB (k : ℕ) : (B k).PosSemidef := by
    have hε : (Matrix.vecMulVec (ε k) (ε k)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (ε k)
    exact (hε.hadamard (hP _)).smul (by dsimp [W]; positivity [krivineScale_pos])
  let D : Matrix ι ι ℝ := fun i j => match i, j with
    | .inl _, .inl _ => Real.sinh (krivineScale * C i j)
    | .inr _, .inr _ => Real.sinh (krivineScale * C i j)
    | .inl _, .inr _ => Real.sin (krivineScale * C i j)
    | .inr _, .inl _ => Real.sin (krivineScale * C i j)
  have hneg (k : ℕ) : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hs (i j : ι) : HasSum (fun k => B k i j) (D i j) := by
    have hb (k : ℕ) :
        B k i j = (ε k i * ε k j) * (krivineScale * C i j) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ) := by
      change W k * ((ε k i * ε k j) * C i j ^ (2 * k + 1)) = _
      simp only [W, mul_pow]
      ring
    simp_rw [hb]
    rcases i with i | i <;> rcases j with j | j
    · simpa [D, ε] using Real.hasSum_sinh (krivineScale * C (.inl i) (.inl j))
    · simpa [D, ε] using Real.hasSum_sin (krivineScale * C (.inl i) (.inr j))
    · simpa [D, ε] using Real.hasSum_sin (krivineScale * C (.inr i) (.inl j))
    · simpa only [D, ε, Sum.elim_inr, hneg, one_mul] using
        Real.hasSum_sinh (krivineScale * C (.inr i) (.inr j))
  have ht : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, B k)
      Filter.atTop (nhds D) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [Matrix.sum_apply] using (hs i j).tendsto_sum_nat
  have hd : D.PosSemidef :=
    psd_closed.mem_of_tendsto ht (Filter.Eventually.of_forall fun N =>
      Matrix.posSemidef_sum _ fun k _ => hB k)
  refine ⟨D, ⟨hd, ?_⟩, fun i j => rfl⟩
  intro i
  cases i <;> simp [D, hC.2, sinh_krivineScale]


open MeasureTheory ProbabilityTheory Real

private lemma trace_krivine_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hmax : ∀ x y : Fin n → ℝ, IsSignVec x → IsSignVec y → x ⬝ᵥ A.mulVec y ≤ bilinMax A)
    {C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hC : IsElliptope C) :
    (C * blockSym A).trace ≤ krivineConst * bilinMax A := by
  obtain ⟨D, hD, hcross⟩ := krivine_transform hC
  obtain ⟨u, hu, hug⟩ := ell_gram hD
  let E := EuclideanSpace ℝ (Fin n ⊕ Fin n)
  let μ := stdGaussian E
  let s (i : Fin n ⊕ Fin n) (z : E) := roundSign ⟪u i, z⟫
  let q (i j : Fin n) (z : E) := A i j * (s (.inl i) z * s (.inr j) z)
  have hq (i j : Fin n) : Integrable (q i j) μ := by
    have h (k : Fin n ⊕ Fin n) : Measurable (s k) := measurable_roundSign.comp (by fun_prop)
    have hm : Measurable (q i j) := measurable_const.mul ((h _).mul (h _))
    apply Integrable.of_bound hm.aestronglyMeasurable |A i j|
    exact ae_of_all _ fun z => by
      rcases roundSign_cases ⟪u (.inl i), z⟫ with h₁ | h₁ <;>
        rcases roundSign_cases ⟪u (.inr j), z⟫ with h₂ | h₂ <;>
        simp [q, s, h₁, h₂, Real.norm_eq_abs]
  have hscale (i j : Fin n) :
      - (π / 2) < krivineScale * C (.inl i) (.inr j) ∧
      krivineScale * C (.inl i) (.inr j) < π / 2 := by
    have h := abs_le.mp (ell_abs hC (.inl i) (.inr j))
    constructor
    · calc
        -(π / 2) < -krivineScale := neg_lt_neg krivineScale_lt
        _ = krivineScale * (-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h.1 krivineScale_pos.le
    · calc
        _ ≤ krivineScale * 1 := mul_le_mul_of_nonneg_left h.2 krivineScale_pos.le
        _ = krivineScale := mul_one _
        _ < π / 2 := krivineScale_lt
  have hE (i j : Fin n) :
      (∫ z, q i j z ∂μ) = (2 * krivineScale / π) * (A i j * C (.inl i) (.inr j)) := by
    have hθ := hscale i j
    have hl : -1 < ⟪u (.inl i), u (.inr j)⟫ := by
      have hs : Real.sin (-(π / 2)) = -1 := by rw [Real.sin_neg, Real.sin_pi_div_two]
      rw [hug, hcross, ← hs]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl hθ.2.le hθ.1
    have hr : ⟪u (.inl i), u (.inr j)⟫ < 1 := by
      rw [hug, hcross, ← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hθ.1.le le_rfl hθ.2
    simp only [q, s, integral_const_mul]
    rw [integral_gaussian_sign _ _ (hu _) (hu _) hl hr, hug, hcross,
      Real.arcsin_sin hθ.1.le hθ.2.le]
    ring
  have hpoint (z : E) : (∑ i, ∑ j, q i j z) ≤ bilinMax A := by
    let x : Fin n → ℝ := fun i => s (.inl i) z
    let y : Fin n → ℝ := fun j => s (.inr j) z
    have h := hmax x y (fun i => roundSign_cases _) (fun j => roundSign_cases _)
    have he : x ⬝ᵥ A.mulVec y = ∑ i, ∑ j, q i j z := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, x, y, q]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    exact he ▸ h
  have hint : (∫ z, ∑ i, ∑ j, q i j z ∂μ) ≤ bilinMax A := by
    have h := integral_mono (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hq i j) (integrable_const (bilinMax A)) hpoint
    simpa only [integral_const, probReal_univ, one_smul] using h
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hq i j)] at hint
  simp_rw [integral_finsetSum _ (fun j _ => hq _ j), hE, ← Finset.mul_sum] at hint
  rw [trace_block A hC.1.isHermitian]
  have hpos : 0 < 2 * krivineScale / π := by positivity [krivineScale_pos, Real.pi_pos]
  apply (mul_le_mul_iff_right₀ hpos).mp
  have he : (2 * krivineScale / π) * krivineConst = 1 := by
    change (2 * krivineScale / π) * (π / (2 * krivineScale)) = 1
    field_simp [krivineScale_pos.ne', Real.pi_ne_zero]
  rwa [← mul_assoc, he, one_mul]

end OMA

open OMA.S_mo_412556

theorem OMA.solution : type_of% @OMA.S_mo_412556.main := by
  classical
  constructor
  · change 0 < Real.pi / (2 * OMA.krivineScale)
    positivity [OMA.krivineScale_pos, Real.pi_pos]
  intro n A
  obtain ⟨x, y, hx, hy, hxy, hmax⟩ := OMA.sign_max A
  obtain ⟨C, hC, hCe, hCmax⟩ := OMA.ell_max (blockSym A)
  have hM := OMA.block_herm A
  refine ⟨?_, ⟨x, y, hx, hy, hxy⟩, ⟨C, hC, hCe⟩, hM, ?_, ?_, ?_⟩
  · have hn : IsSignVec (-x) := by
      intro i
      rcases hx i with hi | hi <;> simp [hi]
    have h := hmax (-x) y hn hy
    rw [neg_dotProduct, hxy] at h
    linarith
  · let z := Sum.elim x y
    let D := Matrix.vecMulVec z z
    have hD : IsElliptope D := by
      refine ⟨?_, ?_⟩
      · simpa [D] using Matrix.posSemidef_vecMulVec_self_star z
      · intro i
        rcases i with i | i
        · rcases hx i with hi | hi <;> simp [D, z, Matrix.vecMulVec_apply, hi]
        · rcases hy i with hi | hi <;> simp [D, z, Matrix.vecMulVec_apply, hi]
    have he : (D * blockSym A).trace = x ⬝ᵥ A.mulVec y := by
      rw [OMA.trace_block A hD.1.isHermitian]
      simp only [D, z, Matrix.vecMulVec_apply, Sum.elim_inl, Sum.elim_inr,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [← hxy, ← he, ← hCe]
    exact hCmax D hD
  · rw [← hCe]
    exact OMA.trace_krivine_bound A hmax hC
  · obtain ⟨r, hr, hp⟩ := OMA.psd_shift hM
    refine ⟨r, hr, hp, fun D hD => OMA.trace_shift _ D hD r, ?_⟩
    obtain ⟨D, hD, hDe, hDmax⟩ := OMA.ell_max
      (blockSym A + r • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))
    have h₁ := hCmax D hD
    have h₂ := hDmax C hC
    rw [OMA.trace_shift _ C hC, OMA.trace_shift _ D hD] at h₂
    rw [OMA.trace_shift _ D hD] at hDe
    linarith
