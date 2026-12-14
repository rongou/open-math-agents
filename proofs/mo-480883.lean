import OMAStatements.S_mo_480883

/-!
At order (1/2), smooth cutoffs of the unit interval have bounded periodic energy by
Parseval and the scaling of their boundary layers. Their Fourier transforms converge
to the transform of the interval indicator, whose Euclidean energy diverges.
-/

open MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace OMA.S_mo_480883

private noncomputable def coord : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private lemma coord_apply (x : EuclideanSpace ℝ (Fin 1)) : coord x = x 0 := rfl

private noncomputable def phase (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(2 * Real.pi * t * x) : ℂ))

private lemma norm_phase (t x : ℝ) : ‖phase t x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private lemma continuous_phase (t : ℝ) : Continuous (phase t) := by
  unfold phase
  fun_prop

private noncomputable def hat (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x, phase t x * f x

private noncomputable def coeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) f k

-- adapted from `fourierHat_eq_fourierCoeffOn` in proofs/mo-235796.lean
private lemma coeff_eq (f : ℝ → ℂ) (k : ℤ) :
    coeff f (-k) = ∫ x in (0 : ℝ)..1, phase k x * f x := by
  rw [coeff, fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, neg_neg, smul_eq_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [fourier_coe_apply]
  simp only [phase]
  congr 2
  push_cast
  ring

private lemma hat_eq_inv (f : ℝ → ℂ) (t : ℝ) : hat f t = 𝓕⁻ f t := by
  rw [hat, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [phase, real_inner_comm, Real.inner_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma cube_support {f : ℝ → ℂ} (hs : tsupport f ⊆ Ioo (0 : ℝ) 1)
    (hc : ContDiff ℝ (⊤ : ℕ∞) f) :
    IsSmoothCompactSupportUnitCube (f ∘ coord) := by
  have hcomp : tsupport (f ∘ coord) ⊆ coord ⁻¹' Icc (0 : ℝ) 1 := by
    apply closure_minimal _ (isClosed_Icc.preimage coord.continuous)
    intro x hx
    exact Ioo_subset_Icc_self (hs (subset_closure hx))
  refine ⟨hc.comp coord.toContinuousLinearEquiv.contDiff, ?_, ?_⟩
  · exact ((coord.toHomeomorph.isCompact_preimage).2 isCompact_Icc).of_isClosed_subset
      isClosed_closure hcomp
  · have heq : tsupport (f ∘ coord) = coord ⁻¹' tsupport f := by
      change closure (coord ⁻¹' Function.support f) = coord ⁻¹' closure (Function.support f)
      exact (coord.toHomeomorph.preimage_closure _).symm
    rw [heq]
    intro x hx i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi, ← coord_apply] using hs (show coord x ∈ tsupport f from hx)

private lemma fourierHat_dim_one (f : ℝ → ℂ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    fourierHat (f ∘ coord) ξ = hat f (coord ξ) := by
  rw [fourierHat, hat, ← coord.measurePreserving.integral_comp
    coord.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Fin.sum_univ_one, Function.comp_apply, phase, coord_apply]
  congr 2
  push_cast
  ring

private lemma rn_dim_one (f : ℝ → ℂ) :
    sobolevRnSq (1 / 2) (f ∘ coord) = ∫ t : ℝ, (1 + ‖t‖) * ‖hat f t‖ ^ 2 := by
  rw [sobolevRnSq, ← coord.measurePreserving.integral_comp
    coord.toHomeomorph.measurableEmbedding]
  simp [fourierHat_dim_one]

private lemma coeff_dim_one (f : ℝ → ℂ) (τ : Fin 1 → ℤ) :
    fourierSeriesCoeff (f ∘ coord) τ = coeff f (-(τ 0)) := by
  rw [fourierSeriesCoeff, coeff_eq, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← coord.measurePreserving.setIntegral_preimage_emb
      coord.toHomeomorph.measurableEmbedding]
  have hs : {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Icc (0 : ℝ) 1} =
      coord ⁻¹' Icc (0 : ℝ) 1 := by
    ext x
    change (∀ i : Fin 1, x i ∈ Icc (0 : ℝ) 1) ↔ x 0 ∈ Icc (0 : ℝ) 1
    exact ⟨fun h => h 0, fun h i => by rwa [Subsingleton.elim i (0 : Fin 1)]⟩
  rw [hs]
  apply setIntegral_congr_fun (measurableSet_Icc.preimage coord.continuous.measurable)
  intro x _
  simp only [Fin.sum_univ_one, Function.comp_apply, phase, coord_apply]
  congr 2
  push_cast
  ring

private lemma tn_dim_one (f : ℝ → ℂ) :
    sobolevTnSq (1 / 2) (f ∘ coord) =
      ∑' k : ℤ, (1 + |(k : ℝ)|) * ‖coeff f k‖ ^ 2 := by
  let e : (Fin 1 → ℤ) ≃ ℤ := (Equiv.piUnique (fun _ : Fin 1 => ℤ)).trans (Equiv.neg ℤ)
  rw [← e.tsum_eq (fun k : ℤ => (1 + |(k : ℝ)|) * ‖coeff f k‖ ^ 2)]
  unfold sobolevTnSq
  congr 1
  ext τ
  have hn : ‖WithLp.toLp 2 (fun i : Fin 1 => (τ i : ℝ))‖ = |(τ 0 : ℝ)| := by
    rw [← coord.norm_map, coord_apply, Real.norm_eq_abs]
  simp [coeff_dim_one, hn, e]

private noncomputable def bump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def cap (ε : ℝ) (x : ℝ) : ℂ :=
  ((bump (x / ε) + bump ((x - 1) / ε) : ℝ) : ℂ)

private noncomputable def trim (ε : ℝ) : ℝ → ℂ :=
  (Ioo (0 : ℝ) 1).indicator (fun x => 1 - cap ε x)

private lemma cap_smooth (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cap ε) := by
  unfold cap
  exact Complex.ofRealCLM.contDiff.comp
    ((bump.contDiff.comp (by fun_prop)).add (bump.contDiff.comp (by fun_prop)))

private lemma bump_one {x : ℝ} (hx : |x| ≤ 1) : bump x = 1 := by
  apply bump.one_of_mem_closedBall
  simpa [bump, Metric.mem_closedBall, Real.dist_eq] using hx

private lemma bump_zero {x : ℝ} (hx : 2 ≤ |x|) : bump x = 0 := by
  apply bump.zero_of_le_dist
  simpa [bump, Real.dist_eq] using hx

private lemma cap_one_left {ε x : ℝ} (he : 0 < ε) (hs : ε < 1 / 4)
    (hx : 0 ≤ x) (hx' : x ≤ ε) : cap ε x = 1 := by
  unfold cap
  rw [bump_one, bump_zero]
  · norm_num
  · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le), ← neg_div,
      le_div_iff₀ he]
    linarith
  · rw [abs_of_nonneg (div_nonneg hx he.le), div_le_iff₀ he]
    simpa

private lemma cap_one_right {ε x : ℝ} (he : 0 < ε) (hs : ε < 1 / 4)
    (hx : 1 - ε ≤ x) (hx' : x ≤ 1) : cap ε x = 1 := by
  unfold cap
  rw [bump_zero, bump_one]
  · norm_num
  · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le), ← neg_div,
      div_le_iff₀ he]
    linarith
  · rw [abs_of_nonneg (div_nonneg (by linarith) he.le), le_div_iff₀ he]
    linarith

private lemma trim_properties {ε : ℝ} (he : 0 < ε) (hs : ε < 1 / 4) :
    ContDiff ℝ (⊤ : ℕ∞) (trim ε) ∧ HasCompactSupport (trim ε) ∧
      tsupport (trim ε) ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, trim ε x = 1 - cap ε x) := by
  have hsupport : Function.support (trim ε) ⊆ Icc ε (1 - ε) := by
    intro x hx
    change trim ε x ≠ 0 at hx
    have hxi : x ∈ Ioo (0 : ℝ) 1 := by
      by_contra h
      exact hx (indicator_of_notMem h _)
    rw [trim, indicator_of_mem hxi] at hx
    constructor
    · by_contra! h
      exact hx (by rw [cap_one_left he hs hxi.1.le h.le, sub_self])
    · by_contra! h
      exact hx (by rw [cap_one_right he hs h.le hxi.2.le, sub_self])
  have ht : tsupport (trim ε) ⊆ Icc ε (1 - ε) := closure_minimal hsupport isClosed_Icc
  have ht' : tsupport (trim ε) ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨he.trans_le (ht hx).1, (ht hx).2.trans_lt (by linarith)⟩
  refine ⟨?_, isCompact_Icc.of_isClosed_subset isClosed_closure ht, ht', ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · apply (contDiff_const.sub (cap_smooth ε)).contDiffAt.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    · apply (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
      have hx' : x ∈ (tsupport (trim ε))ᶜ := fun h => hx (ht' h)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      by_contra! h
      exact hy (subset_closure h)
  · intro x hx
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · exact indicator_of_mem h _
    · rw [trim, indicator_of_notMem h]
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · rw [cap_one_left he hs hx.1 (by linarith), sub_self]
      · have h1 : x = 1 := eq_of_le_of_not_lt hx.2 (fun h1 => h ⟨h0, h1⟩)
        rw [cap_one_right he hs (by linarith) hx.2, sub_self]

private lemma trim_norm_le_one {ε : ℝ} (he : 0 < ε) (hs : ε < 1 / 4)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ‖trim ε x‖ ≤ 1 := by
  rw [(trim_properties he hs).2.2.2 x hx, cap, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h₁ : 0 ≤ bump (x / ε) := bump.nonneg
  have h₂ : 0 ≤ bump ((x - 1) / ε) := bump.nonneg
  have h₃ : bump (x / ε) ≤ 1 := bump.le_one
  have h₄ : bump ((x - 1) / ε) ≤ 1 := bump.le_one
  constructor <;> linarith

-- adapted from `continuous_memLp_two_Ioc` in proofs/mo-201596.lean
private lemma continuous_memLp_unit {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

private lemma parseval {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun k : ℤ => ‖coeff f k‖ ^ 2) (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) := by
  simpa [coeff] using hasSum_sq_fourierCoeffOn zero_lt_one (continuous_memLp_unit hf)

private lemma coeff_derivative {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hb : f 1 = f 0) {k : ℤ} (hk : k ≠ 0) :
    coeff f' k = (2 * Real.pi * Complex.I * k) * coeff f k := by
  have H := fourierCoeffOn_of_hasDerivAt (f := f) zero_lt_one hk
    (fun x _ => hf x) (hf'.intervalIntegrable 0 1)
  have hne : (-2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hki : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hki
  simp only [hb, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero, Complex.ofReal_one, one_mul] at H
  change coeff f k = 1 / (-2 * Real.pi * Complex.I * k) * -coeff f' k at H
  rw [div_mul_eq_mul_div, one_mul, eq_div_iff hne] at H
  linear_combination H

private lemma coeff_trim_eq_neg {ε : ℝ} (he : 0 < ε) (hs : ε < 1 / 4)
    {k : ℤ} (hk : k ≠ 0) : coeff (trim ε) k = -coeff (cap ε) k := by
  have hconst := coeff_derivative
    (f := fun _ => (1 : ℂ)) (f' := fun _ => (0 : ℂ))
    (fun x => hasDerivAt_const x 1) continuous_const rfl hk
  have hzero : coeff (fun _ => (0 : ℂ)) k = 0 := by
    simp [coeff, fourierCoeffOn_eq_integral]
  rw [hzero] at hconst
  have hconst' := (mul_eq_zero.mp hconst.symm).resolve_left (by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hki : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hki)
  have hcoeff (f : ℝ → ℂ) : coeff f k =
      ∫ x in (0 : ℝ)..1, phase (-k : ℤ) x * f x := by
    simpa only [neg_neg] using coeff_eq f (-k)
  rw [hcoeff, ← zero_sub (coeff (cap ε) k), ← hconst', hcoeff, hcoeff]
  have h₁ : IntervalIntegrable (fun x => phase (-k : ℤ) x * (1 : ℂ)) volume 0 1 :=
    ((continuous_phase _).mul continuous_const).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun x => phase (-k : ℤ) x * cap ε x) volume 0 1 :=
    ((continuous_phase _).mul (cap_smooth ε).continuous).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub h₁ h₂]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [(trim_properties he hs).2.2.2 x hx, mul_sub]

private noncomputable def capDeriv (ε : ℝ) (x : ℝ) : ℂ :=
  (((deriv (bump : ℝ → ℝ) (x / ε) + deriv (bump : ℝ → ℝ) ((x - 1) / ε)) / ε : ℝ) : ℂ)

private lemma cap_hasDeriv (ε x : ℝ) : HasDerivAt (cap ε) (capDeriv ε x) x := by
  have hd (t : ℝ) : HasDerivAt (bump : ℝ → ℝ) (deriv (bump : ℝ → ℝ) t) t :=
    (bump.contDiff.differentiable (n := (1 : ℕ∞)) (by norm_num) t).hasDerivAt
  have ha : HasDerivAt (fun y : ℝ => y / ε) (1 / ε) x := (hasDerivAt_id x).div_const ε
  have hb : HasDerivAt (fun y : ℝ => (y - 1) / ε) (1 / ε) x :=
    ((hasDerivAt_id x).sub_const 1).div_const ε
  have h := ((hd _).comp x ha).add ((hd _).comp x hb)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h
  have hval : capDeriv ε x = Complex.ofRealCLM
      (deriv (bump : ℝ → ℝ) (x / ε) * (1 / ε) +
        deriv (bump : ℝ → ℝ) ((x - 1) / ε) * (1 / ε)) := by
    simp only [capDeriv, Complex.ofRealCLM_apply]
    exact congrArg Complex.ofReal (by ring)
  rw [hval]
  exact hc

private lemma bump_deriv_cont : Continuous (deriv (bump : ℝ → ℝ)) :=
  (bump.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl

private lemma capDeriv_cont (ε : ℝ) : Continuous (capDeriv ε) := by
  unfold capDeriv
  have h₁ : Continuous (fun x : ℝ => deriv (bump : ℝ → ℝ) (x / ε)) :=
    bump_deriv_cont.comp (by fun_prop)
  have h₂ : Continuous (fun x : ℝ => deriv (bump : ℝ → ℝ) ((x - 1) / ε)) :=
    bump_deriv_cont.comp (by fun_prop)
  exact Complex.continuous_ofReal.comp ((h₁.add h₂).div_const ε)

private lemma scaled_squares {u : ℝ → ℝ} (hu : Continuous u)
    (hi : Integrable (fun x => u x ^ 2)) {ε : ℝ} (he : 0 < ε) :
    (∫ x in (0 : ℝ)..1, (u (x / ε) + u ((x - 1) / ε)) ^ 2) ≤
      4 * ε * ∫ x : ℝ, u x ^ 2 := by
  let v : ℝ → ℝ := fun x => u (x / ε) ^ 2
  have hv : Integrable v := (integrable_comp_div_iff (fun x => u x ^ 2) he.ne').mpr hi
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight (-1 : ℝ)).toMeasurableEquiv
  have hme : MeasurePreserving e volume volume := measurePreserving_add_right volume (-1 : ℝ)
  have hv₂ : Integrable (fun x => v (e x)) :=
    (hme.integrable_comp hv.aestronglyMeasurable).mpr hv
  have hwhole : (∫ x, v x) = ε * ∫ x : ℝ, u x ^ 2 := by
    simpa [v, abs_of_pos he, smul_eq_mul] using
      Measure.integral_comp_div (fun x => u x ^ 2) ε
  have hv_le : (∫ x in Ioc (0 : ℝ) 1, v x) ≤ ε * ∫ x : ℝ, u x ^ 2 := by
    rw [← hwhole]
    exact setIntegral_le_integral hv (ae_of_all _ fun x => sq_nonneg _)
  have hv₂_le : (∫ x in Ioc (0 : ℝ) 1, v (e x)) ≤ ε * ∫ x : ℝ, u x ^ 2 := by
    rw [← hwhole, ← hme.integral_comp e.measurableEmbedding]
    exact setIntegral_le_integral hv₂ (ae_of_all _ fun x => sq_nonneg _)
  have huv : Continuous (fun x : ℝ => (u (x / ε) + u ((x - 1) / ε)) ^ 2) :=
    ((hu.comp (by fun_prop)).add (hu.comp (by fun_prop))).pow 2
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, 2 * (v x + v (e x)) := by
      refine intervalIntegral.integral_mono_on zero_le_one (huv.intervalIntegrable 0 1)
        (((hv.add hv₂).const_mul 2).intervalIntegrable) fun x _ => ?_
      have hex : e x = x - 1 := by change x + -1 = _; ring
      rw [hex]
      dsimp [v]
      nlinarith [sq_nonneg (u (x / ε) - u ((x - 1) / ε))]
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul,
        integral_add hv.integrableOn hv₂.integrableOn]
      linarith

private lemma bound_torus {f g g' : ℝ → ℂ} {ε : ℝ} (he : 0 < ε)
    (hf : Continuous f) (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ x, HasDerivAt g (g' x) x) (hb : g 1 = g 0)
    (hcoeff : ∀ k : ℤ, k ≠ 0 → coeff f k = -coeff g k) :
    (∑' k : ℤ, (1 + |(k : ℝ)|) * ‖coeff f k‖ ^ 2) ≤
      (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) + ε⁻¹ * (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) +
        ε * (∫ x in (0 : ℝ)..1, ‖g' x‖ ^ 2) := by
  have H := ((parseval hf).add ((parseval hg).mul_left ε⁻¹)).add
    ((parseval hg').mul_left ε)
  have hle (k : ℤ) : (1 + |(k : ℝ)|) * ‖coeff f k‖ ^ 2 ≤
      ‖coeff f k‖ ^ 2 + ε⁻¹ * ‖coeff g k‖ ^ 2 + ε * ‖coeff g' k‖ ^ 2 := by
    by_cases hk : k = 0
    · subst k
      simp only [Int.cast_zero, abs_zero, add_zero, one_mul]
      exact le_add_of_nonneg_right (by positivity) |>.trans
        (le_add_of_nonneg_right (by positivity))
    · have hder : ‖coeff g' k‖ = (2 * Real.pi * |(k : ℝ)|) * ‖coeff g k‖ := by
        rw [coeff_derivative hd hg' hb hk]
        simp [Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg Real.pi_pos.le, mul_assoc]
      have hx : |(k : ℝ)| ≤ ε⁻¹ + ε * |(k : ℝ)| ^ 2 := by
        apply (mul_le_mul_iff_right₀ he).mp
        rw [mul_add, mul_inv_cancel₀ he.ne']
        nlinarith [sq_nonneg (ε * |(k : ℝ)| - 1)]
      have hy : |(k : ℝ)| * ‖coeff g k‖ ≤ ‖coeff g' k‖ := by
        rw [hder]
        have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        calc
          _ = (1 * |(k : ℝ)|) * ‖coeff g k‖ := by ring
          _ ≤ _ := by gcongr
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |(k : ℝ)| * ‖coeff g k‖) hy 2
      have hterm := mul_le_mul_of_nonneg_right hx (sq_nonneg ‖coeff g k‖)
      have hterm' := mul_le_mul_of_nonneg_left hsq he.le
      rw [hcoeff k hk, norm_neg]
      rw [mul_pow] at hterm'
      linarith only [hterm, hterm']
  have hsum := H.summable.of_nonneg_of_le (fun k => by positivity) hle
  exact (hsum.tsum_le_tsum hle H.summable).trans_eq H.tsum_eq

private lemma periodic_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      (∑' k : ℤ, (1 + |(k : ℝ)|) * ‖coeff (trim ε) k‖ ^ 2) ≤ D := by
  let A : ℝ := ∫ x : ℝ, bump x ^ 2
  let B : ℝ := ∫ x : ℝ, deriv (bump : ℝ → ℝ) x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  refine ⟨1 + 4 * A + 4 * B, by positivity, fun ε he hs => ?_⟩
  obtain ⟨hf, _, _, _⟩ := trim_properties he hs
  have hw := bound_torus he hf.continuous (cap_smooth ε).continuous
    (capDeriv_cont ε) (cap_hasDeriv ε)
    ((cap_one_right he hs (by linarith) le_rfl).trans
      (cap_one_left he hs le_rfl he.le).symm)
    (fun k hk => coeff_trim_eq_neg he hs hk)
  have hfn : (∫ x in (0 : ℝ)..1, ‖trim ε x‖ ^ 2) ≤ 1 := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hf.continuous.norm.pow 2).intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1) fun x hx => ?_
        simpa only [one_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (trim_norm_le_one he hs hx) 2
      _ = 1 := by simp
  have hiA : Integrable (fun x => bump x ^ 2) := by
    apply (bump.continuous.pow 2).integrable_of_hasCompactSupport
    simp_rw [pow_two]
    exact bump.hasCompactSupport.mul_right
  have hiB : Integrable (fun x => deriv (bump : ℝ → ℝ) x ^ 2) := by
    apply (bump_deriv_cont.pow 2).integrable_of_hasCompactSupport
    simp_rw [pow_two]
    exact bump.hasCompactSupport.deriv.mul_right
  have hcap : (∫ x in (0 : ℝ)..1, ‖cap ε x‖ ^ 2) ≤ 4 * ε * A := by
    simpa only [cap, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      scaled_squares bump.continuous hiA he
  have hder : (∫ x in (0 : ℝ)..1, ‖capDeriv ε x‖ ^ 2) ≤ 4 * ε * B / ε ^ 2 := by
    simp only [capDeriv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [div_pow]
    rw [intervalIntegral.integral_div]
    exact div_le_div_of_nonneg_right (scaled_squares bump_deriv_cont hiB he) (by positivity)
  apply hw.trans
  calc
    _ ≤ 1 + ε⁻¹ * (4 * ε * A) + ε * (4 * ε * B / ε ^ 2) :=
      add_le_add (add_le_add hfn (mul_le_mul_of_nonneg_left hcap (by positivity)))
        (mul_le_mul_of_nonneg_left hder he.le)
    _ = _ := by field_simp

private noncomputable def limitHat (t : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, phase t x

private noncomputable def width (m : ℕ) : ℝ := 1 / ((m : ℝ) + 5)

private lemma width_pos (m : ℕ) : 0 < width m := by unfold width; positivity

private lemma width_lt (m : ℕ) : width m < 1 / 4 := by
  unfold width
  apply one_div_lt_one_div_of_lt (by norm_num)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  linarith

private lemma width_tendsto : Tendsto width atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 4).mpr
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  convert h using 1
  ext m
  unfold width
  push_cast
  ring

private lemma hat_on_unit (ε t : ℝ) :
    hat (trim ε) t = ∫ x in Ioo (0 : ℝ) 1, phase t x * trim ε x := by
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [trim, indicator_of_notMem hx, mul_zero])

private lemma hat_tendsto (t : ℝ) :
    Tendsto (fun m => hat (trim (width m)) t) atTop (𝓝 (limitHat t)) := by
  simp_rw [hat_on_unit, limitHat, intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun m => ((continuous_phase t).mul
      (trim_properties (width_pos m) (width_lt m)).1.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun m => ?_) (integrable_const 1) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa [norm_mul, norm_phase] using
      trim_norm_le_one (width_pos m) (width_lt m) (Ioo_subset_Icc_self hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hpos : 0 < min (x / 2) ((1 - x) / 2) := by
      have hx0 := hx.1
      have hx1 := hx.2
      positivity
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [width_tendsto.eventually (gt_mem_nhds hpos)] with m hm
    have he := width_pos m
    have hl : 2 ≤ |x / width m| := by
      rw [abs_of_nonneg (div_nonneg hx.1.le he.le), le_div_iff₀ he]
      linarith [lt_of_lt_of_le hm (min_le_left (x / 2) ((1 - x) / 2))]
    have hr : 2 ≤ |(x - 1) / width m| := by
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le) he.le),
        ← neg_div, le_div_iff₀ he]
      linarith [lt_of_lt_of_le hm (min_le_right (x / 2) ((1 - x) / 2))]
    rw [trim, indicator_of_mem hx, cap, bump_zero hl, bump_zero hr]
    simp

private lemma limitHat_norm_sq {t : ℝ} (ht : 0 < t) :
    ‖limitHat t‖ ^ 2 = Real.sin (Real.pi * t) ^ 2 / (Real.pi * t) ^ 2 := by
  let c : ℂ := Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)
  have hct : 0 < 2 * Real.pi * t := by positivity
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hct.ne')
  have hphase : phase t = fun x : ℝ => Complex.exp (c * x) := by
    ext x
    unfold phase c
    rw [Complex.ofReal_mul]
    ring_nf
  have hn : ‖c‖ = 2 * Real.pi * t := by
    simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos ht]
  rw [limitHat, hphase, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    norm_div, hn]
  change (‖Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) - 1‖ /
    (2 * Real.pi * t)) ^ 2 = _
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, div_pow, Real.norm_eq_abs, sq_abs]
  rw [show (2 * Real.pi * t) / 2 = Real.pi * t by ring]
  field_simp

private lemma sin_sq_cell (n : ℕ) :
    (∫ t in (n : ℝ)..(n : ℝ) + 1, Real.sin (Real.pi * t) ^ 2) = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x ^ 2) Real.pi_ne_zero,
    integral_sin_sq]
  have h₀ : Real.sin (Real.pi * (n : ℝ)) = 0 := by
    rw [mul_comm]
    exact Real.sin_nat_mul_pi n
  have h₁ : Real.sin (Real.pi * ((n : ℝ) + 1)) = 0 := by
    have h := Real.sin_nat_mul_pi (n + 1)
    push_cast at h
    rwa [mul_comm]
  rw [h₀, h₁, smul_eq_mul]
  field_simp
  ring

private lemma limit_not_integrable :
    ¬ Integrable (fun t : ℝ => (1 + ‖t‖) * ‖limitHat t‖ ^ 2) := by
  intro h
  let w : ℝ → ℝ := fun t => (1 + ‖t‖) * ‖limitHat t‖ ^ 2
  change Integrable w at h
  have hsum : Summable (fun n : ℕ => ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 1 : ℕ) : ℝ) + 1, w t) := by
    have h' := (h.hasSum_intervalIntegral 1).summable.comp_injective
      (f := fun k : ℤ => ∫ t in (1 : ℝ) + (k : ℝ)..(1 : ℝ) + (k : ℝ) + 1, w t)
      Int.ofNat_injective
    simpa [Function.comp_def, add_comm (1 : ℝ)] using h'
  have hlower (n : ℕ) : (2 * Real.pi ^ 2)⁻¹ * (1 / ((n : ℝ) + 2)) ≤
      ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 1 : ℕ) : ℝ) + 1, w t := by
    let K : ℝ := Real.pi ^ 2 * ((n : ℝ) + 2)
    have hK : 0 < K := by unfold K; positivity
    have hs := sin_sq_cell (n + 1)
    have hint : (∫ t in ((n + 1 : ℕ) : ℝ)..((n + 1 : ℕ) : ℝ) + 1,
        Real.sin (Real.pi * t) ^ 2 / K) =
          (2 * Real.pi ^ 2)⁻¹ * (1 / ((n : ℝ) + 2)) := by
      rw [intervalIntegral.integral_div, hs]
      unfold K
      field_simp
    rw [← hint]
    refine intervalIntegral.integral_mono_on (by linarith)
      (by
        exact (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).div_const
          K).intervalIntegrable _ _) h.intervalIntegrable (fun t ht => ?_)
    have ht0 : 0 < t := by
      have ht₁ := ht.1
      push_cast at ht₁
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have ht1 : t ≤ (n : ℝ) + 2 := by
      have ht₂ := ht.2
      push_cast at ht₂
      linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hdiv : Real.sin (Real.pi * t) ^ 2 / K ≤
        Real.sin (Real.pi * t) ^ 2 / (Real.pi ^ 2 * t) := by
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (by positivity) (mul_le_mul_of_nonneg_left ht1 (sq_nonneg _))
    apply hdiv.trans
    dsimp only [w]
    rw [limitHat_norm_sq ht0, Real.norm_eq_abs, abs_of_pos ht0]
    have heq : Real.sin (Real.pi * t) ^ 2 / (Real.pi ^ 2 * t) =
        t * (Real.sin (Real.pi * t) ^ 2 / (Real.pi * t) ^ 2) := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun n => by positivity) hlower hsum
  have hne : (2 * Real.pi ^ 2 : ℝ)⁻¹ ≠ 0 := by positivity
  have hh := (summable_mul_left_iff hne).mp hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 2).mp
  simpa using hh

private noncomputable def energy (F : ℝ → ℂ) (t : ℝ) : ℝ :=
  (1 + ‖t‖) * ‖F t‖ ^ 2

private lemma energy_nonneg (F : ℝ → ℂ) (t : ℝ) : 0 ≤ energy F t := by
  unfold energy
  positivity

private lemma energy_measurable {F : ℝ → ℂ} (hF : Measurable F) : Measurable (energy F) := by
  unfold energy
  fun_prop

private lemma schwartz_hat (m : ℕ) : ∃ F : SchwartzMap ℝ ℂ,
    (F : ℝ → ℂ) = hat (trim (width m)) := by
  obtain ⟨hd, hs, _, _⟩ := trim_properties (width_pos m) (width_lt m)
  refine ⟨𝓕⁻ (hs.toSchwartzMap hd), ?_⟩
  rw [SchwartzMap.fourierInv_coe]
  exact (funext (hat_eq_inv _)).symm

private lemma schwartz_energy_integrable (F : SchwartzMap ℝ ℂ) :
    Integrable (energy F) := by
  have h₀ : Integrable (fun t : ℝ => ‖F t‖) := by
    simpa using F.integrable_pow_mul volume 0
  have h₁ : Integrable (fun t : ℝ => ‖t‖ * ‖F t‖) := by
    simpa using F.integrable_pow_mul volume 1
  have hh := (h₀.add h₁).bdd_mul F.continuous.norm.aestronglyMeasurable
    (ae_of_all _ fun t => by simpa using F.norm_le_seminorm ℝ t)
  convert hh using 1
  ext t
  simp only [energy, Pi.add_apply]
  ring

private lemma uniform_integral_bound_impossible (B : ℝ) :
    ¬ ∀ m : ℕ, (∫ t : ℝ, (1 + ‖t‖) * ‖hat (trim (width m)) t‖ ^ 2) ≤ B := by
  intro hb
  let F : ℕ → ℝ → ℂ := fun m => hat (trim (width m))
  change ∀ m, (∫ t, energy (F m) t) ≤ B at hb
  have hm (m : ℕ) : Measurable (F m) := by
    obtain ⟨φ, hφ⟩ := schwartz_hat m
    change Measurable (hat (trim (width m)))
    rw [← hφ]
    exact φ.continuous.measurable
  have hi (m : ℕ) : Integrable (energy (F m)) := by
    obtain ⟨φ, hφ⟩ := schwartz_hat m
    change Integrable (energy (hat (trim (width m))))
    rw [← hφ]
    exact schwartz_energy_integrable φ
  have hlim : Measurable limitHat :=
    measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hat_tendsto)
  have hl (t : ℝ) : liminf (fun m => ENNReal.ofReal (energy (F m) t)) atTop =
      ENNReal.ofReal (energy limitHat t) := by
    apply Tendsto.liminf_eq
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    have h := tendsto_const_nhds.mul ((hat_tendsto t).norm.pow 2)
      (a := 1 + ‖t‖)
    exact h
  apply limit_not_integrable
  apply (lintegral_ofReal_ne_top_iff_integrable
    (energy_measurable hlim).aestronglyMeasurable (ae_of_all _ (energy_nonneg _))).mp
  apply ne_of_lt
  calc
    _ ≤ liminf (fun m => ∫⁻ t, ENNReal.ofReal (energy (F m) t)) atTop := by
      simp_rw [← hl]
      exact lintegral_liminf_le (fun m => (energy_measurable (hm m)).ennreal_ofReal)
    _ ≤ ENNReal.ofReal B := by
      apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      exact Eventually.of_forall fun m => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi m) (ae_of_all _ (energy_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (hb m)
    _ < ⊤ := ENNReal.ofReal_lt_top

end OMA.S_mo_480883

open OMA.S_mo_480883 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480883.main) := by
  intro h
  obtain ⟨c, C, hc, hC, h⟩ := h 1 (by norm_num) (1 / 2) (by norm_num)
  obtain ⟨D, hD, hbound⟩ := periodic_bound
  apply uniform_integral_bound_impossible (C * D)
  intro m
  have he := width_pos m
  have hs := width_lt m
  obtain ⟨hsmooth, _, hsupp, _⟩ := trim_properties he hs
  have hupper := (h _ (cube_support hsupp hsmooth)).2
  rw [rn_dim_one, tn_dim_one] at hupper
  exact hupper.trans (mul_le_mul_of_nonneg_left (hbound _ he hs) hC.le)
