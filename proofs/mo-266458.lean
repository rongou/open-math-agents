import OMAStatements.S_mo_266458
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/- Crux. For every n : ℕ and every pair H₀ H₁ of complete complex normed
spaces, take any differentiable W : ComplexSpace n → H₀ →L[ℂ] H₁, any c > 0,
R : ℝ with hR : 0 ≤ R, and m : ℕ. Assume for all z : ComplexSpace n that
  ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp ((2 * Real.pi * R) * ‖imagPart z‖).
Let D : 𝓢(RealSpace n, H₀) →L[ℂ] H₁ be any continuous linear map such that
for every φ : 𝓢(RealSpace n, H₀), D φ = ∫ ξ, W (realComplex ξ) ((𝓕⁻ φ) ξ).
Then for every z : ComplexSpace n and v : H₀,
  W z v = (cutoffDistribution R hR D).toLinearMap
    (fourierLaplaceTest ((2 * Real.pi : ℝ) • z) v).

Shift the Gaussian-regularized symbol by imagPart z. Its inverse Fourier
transform is the original kernel times a real exponential weight. Outside
a ball strictly larger than the support, the contour estimate makes even
this weighted kernel tend to zero in L¹. Fourier inversion on the shifted
slice and the limit of the regularized distribution pairing then agree. -/


open MeasureTheory Filter Set
open scoped BigOperators Topology

private theorem lineShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → E) (hf : Differentiable ℂ f) (b₀ b₁ : ℝ)
    (h₀ : Integrable fun t : ℝ => f ((t : ℂ) + (b₀ : ℂ) * Complex.I))
    (h₁ : Integrable fun t : ℝ => f ((t : ℂ) + (b₁ : ℂ) * Complex.I))
    (q : ℝ → ℝ) (hq : Tendsto q atTop (𝓝 0))
    (hbound : ∀ t : ℝ, ∀ y ∈ uIcc b₀ b₁,
      ‖f ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ q t ∧
      ‖f ((-t : ℝ) + (y : ℂ) * Complex.I)‖ ≤ q t) :
    (∫ t : ℝ, f ((t : ℂ) + (b₀ : ℂ) * Complex.I)) =
      ∫ t : ℝ, f ((t : ℂ) + (b₁ : ℂ) * Complex.I) := by
  let horiz (b T : ℝ) := ∫ t : ℝ in -T..T, f ((t : ℂ) + (b : ℂ) * Complex.I)
  let vert (T : ℝ) := ∫ y : ℝ in b₀..b₁, f ((T : ℂ) + (y : ℂ) * Complex.I)
  have hh₀ : Tendsto (horiz b₀) atTop (𝓝 (∫ t : ℝ, f ((t : ℂ) + (b₀ : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral h₀ tendsto_neg_atTop_atBot tendsto_id
  have hh₁ : Tendsto (horiz b₁) atTop (𝓝 (∫ t : ℝ, f ((t : ℂ) + (b₁ : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral h₁ tendsto_neg_atTop_atBot tendsto_id
  have hq' : Tendsto (fun t => q t * |b₁ - b₀|) atTop (𝓝 0) := by
    simpa only [zero_mul] using hq.mul tendsto_const_nhds
  have hv : Tendsto vert atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq'
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun t =>
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy =>
          (hbound t y (uIoc_subset_uIcc hy)).1)
  have hv' : Tendsto (fun t : ℝ => vert (-t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq'
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun t =>
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
          simpa only [Complex.ofReal_neg] using (hbound t y (uIoc_subset_uIcc hy)).2)
  have hrect (T : ℝ) :
      horiz b₀ T - horiz b₁ T + Complex.I • vert T - Complex.I • vert (-T) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((-(T : ℂ)) + (b₀ : ℂ) * Complex.I)
      ((T : ℂ) + (b₁ : ℂ) * Complex.I) hf.differentiableOn
    simpa [horiz, vert, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im] using h
  have heq (t : ℝ) : horiz b₀ t =
      horiz b₁ t - Complex.I • vert t + Complex.I • vert (-t) := by
    calc
      horiz b₀ t = horiz b₁ t - Complex.I • vert t + Complex.I • vert (-t) +
          (horiz b₀ t - horiz b₁ t + Complex.I • vert t - Complex.I • vert (-t)) := by abel
      _ = _ := by rw [hrect, add_zero]
  refine tendsto_nhds_unique hh₀ ?_
  rw [show horiz b₀ = _ from funext heq]
  simpa only [smul_zero, sub_zero, add_zero] using
    (hh₁.sub (hv.const_smul Complex.I)).add (hv'.const_smul Complex.I)

private def shiftedPoint {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℂ :=
  fun j => (x j : ℂ) + (y j : ℂ) * Complex.I

private theorem gaussianShift {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : (Fin n → ℂ) → E) (hf : Differentiable ℂ f)
    (a : ℝ) (ha : 0 < a)
    (hbound : ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ x y : Fin n → ℝ, (∀ j, |y j| ≤ B) →
        ‖f (shiftedPoint x y)‖ ≤ C * Real.exp (-a * ∑ j, x j ^ 2))
    (y₀ y₁ : Fin n → ℝ) :
    (∫ x : Fin n → ℝ, f (shiftedPoint x y₀)) = ∫ x : Fin n → ℝ, f (shiftedPoint x y₁) := by
  classical
  cases n with
  | zero =>
      congr 1
      ext x
      exact congrArg f (Subsingleton.elim _ _)
  | succ n =>
      let F (y : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) := f (shiftedPoint x y)
      have hF (y : Fin (n + 1) → ℝ) : Integrable (F y) := by
        obtain ⟨C, -, hC⟩ := hbound (∑ j, |y j|) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        have hg : Integrable (fun x : Fin (n + 1) → ℝ =>
            ∏ j, Real.exp (-a * x j ^ 2)) :=
          Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq ha)
        refine (hg.const_mul C).mono' (hf.continuous.comp ?_).aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        · unfold shiftedPoint
          fun_prop
        · rw [← Real.exp_sum, ← Finset.mul_sum]
          exact hC x y fun j => Finset.single_le_sum (fun k _ => abs_nonneg (y k)) (Finset.mem_univ j)
      have hstep (i : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (b : ℝ) :
          (∫ x, F y x) = ∫ x, F (Function.update y i b) x := by
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
        have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
        have hprod (Y : Fin (n + 1) → ℝ) :
            (∫ x, F Y x) = ∫ p : Fin n → ℝ, ∫ t : ℝ, F Y (e.symm (t,p)) := by
          rw [← he.integral_comp' (F Y)]
          exact integral_prod_symm _ ((he.integrable_comp_emb e.symm.measurableEmbedding).2 (hF Y))
        rw [hprod, hprod]
        apply integral_congr_ae
        refine ae_of_all _ fun p => ?_
        let g (z : ℂ) := f (i.insertNth z (fun j =>
          (p j : ℂ) + (y (i.succAbove j) : ℂ) * Complex.I))
        have hgi (s : ℝ) (t : ℝ) :
            g ((t : ℂ) + (s : ℂ) * Complex.I) = F (Function.update y i s) (e.symm (t,p)) := by
          apply congrArg f
          change i.insertNth _ _ = shiftedPoint (i.insertNth t p) (Function.update y i s)
          funext j
          refine i.succAboveCases ?_ (fun k => ?_) j
          · simp [shiftedPoint]
          · simp [shiftedPoint, Function.update_of_ne (i.succAbove_ne k)]
        have hgd : Differentiable ℂ g := by
          apply hf.comp
          rw [differentiable_pi]
          intro j
          refine i.succAboveCases ?_ (fun k => ?_) j
          · simp only [Fin.insertNth_apply_same]
            fun_prop
          · simp only [Fin.insertNth_apply_succAbove]
            exact differentiable_const _
        let B := |b| + ∑ j, |y j|
        have hB (j : Fin (n + 1)) : |y j| ≤ B := by
          have h := Finset.single_le_sum (fun k _ => abs_nonneg (y k)) (Finset.mem_univ j)
          dsimp [B]
          linarith [abs_nonneg b]
        have hbB : |b| ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        obtain ⟨C, hC, hest⟩ := hbound B ((abs_nonneg b).trans hbB)
        have hgBound (s : ℝ) (hs : s ∈ uIcc (y i) b) (t : ℝ) :
            ‖g ((t : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C * Real.exp (-a * t ^ 2) := by
          have hsB : |s| ≤ B := by
            rw [uIcc, mem_Icc] at hs
            rw [abs_le] at *
            have hy := abs_le.mp (hB i)
            exact ⟨le_trans (le_min hy.1 hbB.1) hs.1, le_trans hs.2 (max_le hy.2 hbB.2)⟩
          rw [hgi]
          refine (hest _ _ fun j => ?_).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ?_) hC.le)
          · by_cases hj : j = i
            · subst j
              simpa using hsB
            · rw [Function.update_of_ne hj]
              exact hB j
          · have ht : e.symm (t,p) i = t := by
              simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
            rw [Fin.sum_univ_succAbove _ i, ht]
            have hs : 0 ≤ ∑ j : Fin n, (e.symm (t,p) (i.succAbove j)) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith
        have hgInt (s : ℝ) (hs : s ∈ uIcc (y i) b) :
            Integrable (fun t : ℝ => g ((t : ℂ) + (s : ℂ) * Complex.I)) := by
          refine ((integrable_exp_neg_mul_sq ha).const_mul C).mono'
            (hgd.continuous.comp (by fun_prop)).aestronglyMeasurable
            (ae_of_all _ (hgBound s hs))
        have hq : Tendsto (fun t : ℝ => C * Real.exp (-a * t ^ 2)) atTop (𝓝 0) := by
          have hh : Tendsto (fun t : ℝ => a * t) atTop atTop :=
            (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
          have hh' : Tendsto (fun t : ℝ => a * t ^ 2) atTop atTop := by
            have hmul : Tendsto (fun t : ℝ => (a * t) * t) atTop atTop :=
              hh.atTop_mul_atTop₀ tendsto_id
            simpa only [pow_two, mul_assoc] using hmul
          have hexp : Tendsto (fun t : ℝ => Real.exp (-(a * t ^ 2))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh')
          simpa only [mul_zero, neg_mul] using hexp.const_mul C
        have h := lineShift g hgd (y i) b (hgInt _ left_mem_uIcc) (hgInt _ right_mem_uIcc)
          _ hq (fun t s hs => ⟨hgBound s hs t, by simpa only [neg_sq] using hgBound s hs (-t)⟩)
        simpa only [hgi, Function.update_eq_self] using h
      have hinv (s : Finset (Fin (n + 1))) :
          (∫ x, F y₀ x) = ∫ x, F (fun j => if j ∈ s then y₁ j else y₀ j) x := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [ih, hstep i _ (y₁ i)]
          have hupdate : Function.update (fun j => if j ∈ s then y₁ j else y₀ j) i (y₁ i) =
              (fun j => if j ∈ insert i s then y₁ j else y₀ j) := by
            funext j
            by_cases hj : j = i
            · subst j
              simp
            · simp [Function.update_of_ne hj, Finset.mem_insert, hj]
          rw [hupdate]
      simpa [F] using hinv Finset.univ


open OMA.S_mo_266458 MeasureTheory Filter Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace ComplexInnerProductSpace

private def realComplex {n : ℕ} (x : RealSpace n) : ComplexSpace n :=
  WithLp.toLp 2 (fun j => (x j : ℂ))

@[simp] private theorem realComplex_apply {n : ℕ} (x : RealSpace n) (j : Fin n) :
    realComplex x j = (x j : ℂ) := rfl

private theorem realComplex_norm {n : ℕ} (x : RealSpace n) : ‖realComplex x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [PiLp.norm_sq_eq_of_L2]

private theorem imagPart_norm_le {n : ℕ} (z : ComplexSpace n) : ‖imagPart z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro j _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  exact Complex.abs_im_le_norm (z j)

private noncomputable def pairCLM {n : ℕ} (z : ComplexSpace n) : RealSpace n →L[ℝ] ℂ :=
  ∑ j : Fin n, z j • (Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j))

private theorem pairCLM_apply {n : ℕ} (z : ComplexSpace n) (x : RealSpace n) :
    pairCLM z x = ∑ j : Fin n, (x j : ℂ) * z j := by
  simp [pairCLM, mul_comm]

private theorem pairCLM_norm {n : ℕ} (z : ComplexSpace n) : ‖pairCLM z‖ ≤ ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have h := norm_inner_le_norm (𝕜 := ℂ) (realComplex x) z
  rw [realComplex_norm, PiLp.inner_apply] at h
  rw [pairCLM_apply, mul_comm]
  simpa [RCLike.inner_apply, mul_comm] using h

private theorem pairCLM_im {n : ℕ} (z : ComplexSpace n) (x : RealSpace n) :
    (pairCLM z x).im = inner ℝ x (imagPart z) := by
  rw [pairCLM_apply, PiLp.inner_apply, Complex.im_sum]
  simp [imagPart, Complex.mul_im, RCLike.inner_apply, mul_comm]

private noncomputable def phaseCLM {n : ℕ} (z : ComplexSpace n) : RealSpace n →L[ℝ] ℂ :=
  (-Complex.I) • pairCLM z

private theorem phaseCLM_apply {n : ℕ} (z : ComplexSpace n) (x : RealSpace n) :
    phaseCLM z x = -Complex.I * ∑ j : Fin n, (x j : ℂ) * z j := by
  simp [phaseCLM, pairCLM_apply]

private theorem phaseCLM_norm {n : ℕ} (z : ComplexSpace n) : ‖phaseCLM z‖ ≤ ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa [phaseCLM, smul_eq_mul, norm_mul, mul_comm] using
    (pairCLM z).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right (pairCLM_norm z) (norm_nonneg x))

private theorem phaseCLM_re {n : ℕ} (z : ComplexSpace n) (x : RealSpace n) :
    (phaseCLM z x).re = inner ℝ x (imagPart z) := by
  have h := pairCLM_im z x
  simpa [phaseCLM, Complex.mul_re] using h

private theorem expLinear_iterated {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℂ) (k : ℕ) (x : V) (w : Fin k → V) :
    iteratedFDeriv ℝ k (fun v => Complex.exp (L v)) x w =
      Complex.exp (L x) * ∏ j, L (w j) := by
  have hs : ContDiff ℝ ∞ (fun v => Complex.exp (L v)) :=
    Complex.contDiff_exp.comp L.contDiff
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun v => Complex.exp (L v))) x :=
        (hs.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast ENat.coe_lt_top k)).differentiableAt
      rw [hd.iteratedFDeriv_succ_apply_left']
      simp_rw [ih]
      have h := (HasFDerivAt.mul_const'
        ((Complex.hasStrictFDerivAt_exp_real (L x)).hasFDerivAt.comp x L.hasFDerivAt)
        (∏ j, L (Fin.tail w j))).fderiv
      change (fderiv ℝ (fun y => (Complex.exp ∘ ⇑L) y * ∏ j, L (Fin.tail w j)) x) (w 0) = _
      rw [h, Fin.prod_univ_succ]
      simp [Fin.tail, smul_eq_mul]
      ring

private theorem expLinear_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℂ) (k : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ k (fun v => Complex.exp (L v)) x‖ ≤
      Real.exp (L x).re * ‖L‖ ^ k := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro w
  rw [expLinear_iterated, norm_mul, Complex.norm_exp]
  rw [mul_assoc, Complex.norm_prod]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [show ‖L‖ ^ k = ∏ _ : Fin k, ‖L‖ by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => L.le_opNorm (w i)


private theorem compactDerivativeBounds {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set V} (hK : IsCompact K)
    {f : V → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ A := by
  have h (k : ℕ) : ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ B :=
    let ⟨B, hB⟩ := hK.bddAbove_image (hf.continuous_iteratedFDeriv (m := k) (by exact_mod_cast (ENat.coe_lt_top k).le)).norm.continuousOn
    ⟨B, fun x hx => hB ⟨x, hx, rfl⟩⟩
  choose B hB using h
  refine ⟨1 + ∑ j ∈ Finset.range (m+1), |B j|, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · intro k hk x hx
    have hsum := Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    linarith [hB k x hx, le_abs_self (B k)]

private theorem smoothTransitionDerivativeBounds (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k ≤ m, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ k Real.smoothTransition x‖ ≤ A := by
  obtain ⟨A, hA, h⟩ := compactDerivativeBounds (K := Icc (0 : ℝ) 1) isCompact_Icc
    Real.smoothTransition.contDiff m
  refine ⟨A, hA, fun k hk x => ?_⟩
  have hc (c : ℝ) (hc : ‖c‖ ≤ A)
      (heq : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ => c)) :
      ‖iteratedFDeriv ℝ k Real.smoothTransition x‖ ≤ A := by
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
    cases k with
    | zero => simpa using hc
    | succ j => simpa [iteratedFDeriv_succ_const] using zero_le_one.trans hA
  by_cases h0 : x < 0
  · apply hc 0 (by simpa using zero_le_one.trans hA)
    filter_upwards [Iio_mem_nhds h0] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  by_cases h1 : 1 < x
  · apply hc 1 (by simpa using hA)
    filter_upwards [Ioi_mem_nhds h1] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  exact h k hk x ⟨le_of_not_gt h0, le_of_not_gt h1⟩

private noncomputable def ballCutoff {n : ℕ} (R s : ℝ) (x : RealSpace n) : ℝ :=
  Real.smoothTransition (2 - s ^ 2 * (‖x‖ ^ 2 - R ^ 2))

private theorem ballCutoff_smooth {n : ℕ} (R s : ℝ) : ContDiff ℝ ∞ (ballCutoff (n := n) R s) := by
  apply Real.smoothTransition.contDiff.comp
  have h : ContDiff ℝ ∞ (fun x : RealSpace n => ‖x‖ ^ 2 - R ^ 2) :=
    (contDiff_norm_sq ℝ).sub contDiff_const
  exact contDiff_const.sub (h.const_smul (s ^ 2))

private theorem ballCutoff_one_near {n : ℕ} (R s : ℝ) (x : RealSpace n)
    (hR : 0 ≤ R) (hx : x ∈ Metric.closedBall 0 R) :
    ballCutoff R s =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
  have hx' : ‖x‖ ≤ R := by simpa using hx
  let q (y : RealSpace n) := 2 - s ^ 2 * (‖y‖ ^ 2 - R ^ 2)
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hlt : 1 < q x := by
    have hh : 0 ≤ s ^ 2 * (R ^ 2 - ‖x‖ ^ 2) :=
      mul_nonneg (sq_nonneg s) (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hR).mpr hx'))
    dsimp [q]
    linarith
  filter_upwards [hq.continuousAt (Ioi_mem_nhds hlt)] with y hy
  exact Real.smoothTransition.one_of_one_le hy.le

private theorem ballCutoff_zero_near {n : ℕ} (R s : ℝ) (x : RealSpace n)
    (hR : 0 ≤ R) (hs : 0 < s) (hx : R + 2 / s < ‖x‖) :
    ballCutoff R s =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
  filter_upwards [(continuous_norm : Continuous fun x : RealSpace n => ‖x‖).continuousAt
    (Ioi_mem_nhds hx)] with y hy
  apply Real.smoothTransition.zero_of_nonpos
  have hyy : R + 2 / s < ‖y‖ := hy
  have hv : 0 < 2 / s := div_pos (by norm_num) hs
  have h : 2 < (‖y‖ - R) * s := (div_lt_iff₀ hs).mp (by linarith)
  have h' : 4 < ((‖y‖ - R) * s) ^ 2 := by nlinarith
  have hh : 0 ≤ 2 * s ^ 2 * R * (‖y‖ - R) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith only [h', hh]


private theorem ballCutoff_derivativeBound {n : ℕ} {K : Set (RealSpace n)} (hK : IsCompact K)
    (R : ℝ) (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ s ≥ 1, ∀ k ≤ m, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (ballCutoff R s) x‖ ≤ A * s ^ (2 * m) := by
  obtain ⟨D, hD, hNorm⟩ := compactDerivativeBounds hK (contDiff_norm_sq ℝ) m
  obtain ⟨B, hB, hOuter⟩ := smoothTransitionDerivativeBounds m
  refine ⟨(m.factorial : ℝ) * B * D ^ m, by positivity, ?_⟩
  intro s hs k hk x hx
  let arg (y : RealSpace n) := 2 - s ^ 2 * (‖y‖ ^ 2 - R ^ 2)
  have hArg : ContDiff ℝ ∞ arg := by
    exact contDiff_const.sub (((contDiff_norm_sq ℝ).sub contDiff_const :
      ContDiff ℝ ∞ (fun y : RealSpace n => ‖y‖ ^ 2 - R ^ 2 )).const_smul (s ^ 2))
  have hinner (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      ‖iteratedFDeriv ℝ j arg x‖ ≤ (D * s ^ 2) ^ j := by
    have hp : (1 : ℝ) ≤ D * s ^ 2 :=
      one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hs)
    have hEq : arg = (fun _ : RealSpace n => 2 + s ^ 2 * R ^ 2) +
        (fun y : RealSpace n => (-s ^ 2) • ‖y‖ ^ 2) := by
      funext y
      simp [arg, smul_eq_mul]
      ring
    have hSq : ContDiff ℝ (j : ℕ∞ω) (fun y : RealSpace n => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
    have hConst : ContDiff ℝ (j : ℕ∞ω) (fun _ : RealSpace n => 2 + s ^ 2 * R ^ 2) :=
      contDiff_const
    rw [hEq, iteratedFDeriv_add hConst (hSq.const_smul (-s ^ 2)), Pi.add_apply,
      iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, zero_add,
      iteratedFDeriv_const_smul_apply' hSq.contDiffAt, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg s)]
    calc
      _ ≤ s ^ 2 * D := mul_le_mul_of_nonneg_left (hNorm j (hjk.trans hk) x hx) (sq_nonneg s)
      _ = (D * s ^ 2) ^ 1 := by ring
      _ ≤ _ := pow_le_pow_right₀ hp hj
  have hc := norm_iteratedFDeriv_comp_le Real.smoothTransition.contDiff hArg
    (n := k) (by exact_mod_cast (ENat.coe_lt_top k).le) x
    (fun j hj => hOuter j (hj.trans hk) (arg x)) hinner
  change ‖iteratedFDeriv ℝ k (Real.smoothTransition ∘ arg) x‖ ≤ _
  refine hc.trans ?_
  calc
    _ ≤ (m.factorial : ℝ) * B * (D * s ^ 2) ^ m := by
      have hh := Nat.factorial_le hk
      have hp : (1 : ℝ) ≤ D * s ^ 2 :=
        one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hs)
      gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

private theorem exponentialTest_bound {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (z : ComplexSpace n) (v : H)
    (k : ℕ) (x : RealSpace n) :
    ‖iteratedFDeriv ℝ k (fourierLaplaceTest z v : RealSpace n → H) x‖ ≤
      Real.exp (inner ℝ x (imagPart z)) * ‖z‖ ^ k * ‖v‖ := by
  let L := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  have hL : ‖L‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    change ‖w • v‖ ≤ _
    rw [norm_smul, mul_comm]
  let f (x : RealSpace n) := Complex.exp (phaseCLM z x)
  have hf : ContDiff ℝ ∞ f := Complex.contDiff_exp.comp (phaseCLM z).contDiff
  have h := L.norm_iteratedFDeriv_comp_left (x := x) hf.contDiffAt
    (n := k) (by exact_mod_cast (ENat.coe_lt_top k).le)
  have heq : (fourierLaplaceTest z v : RealSpace n → H) = L ∘ f := by
    funext x
    change Complex.exp (-Complex.I * ∑ j : Fin n, (x j : ℂ) * z j) • v =
      Complex.exp (phaseCLM z x) • v
    rw [phaseCLM_apply]
  rw [heq]
  refine h.trans ?_
  have hd := expLinear_bound (phaseCLM z) k x
  change ‖iteratedFDeriv ℝ k f x‖ ≤ _ at hd
  rw [phaseCLM_re] at hd
  calc
    _ ≤ ‖v‖ * (Real.exp (inner ℝ x (imagPart z)) * ‖phaseCLM z‖ ^ k) := by gcongr
    _ ≤ ‖v‖ * (Real.exp (inner ℝ x (imagPart z)) * ‖z‖ ^ k) := by
      gcongr
      exact phaseCLM_norm z
    _ = _ := by ring

set_option maxHeartbeats 500000 in
private theorem distribution_growth {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    (R : ℝ) (hR : 0 ≤ R) (U : ComplexSpace n → (H₀ →L[ℂ] H₁))
    (u : CompactDistribution n H₀ H₁) (hu : u.supportedIn (Metric.closedBall 0 R))
    (hU : ∀ z v, U z v = u.toLinearMap (fourierLaplaceTest z v)) :
    ∃ c N : ℝ, 0 < c ∧ 0 < N ∧
      ∀ z : ComplexSpace n, ‖U z‖ ≤ c * (1 + ‖z‖) ^ N * Real.exp (R * ‖imagPart z‖) := by
  obtain ⟨K, m, C, hK, hC, hbounded⟩ := u.bounded
  obtain ⟨A, hA, hcut⟩ := ballCutoff_derivativeBound hK R m
  refine ⟨C * ((m : ℝ) + 1) * 2 ^ m * A * Real.exp 2, ((3 * m + 1 : ℕ) : ℝ),
    by positivity, by positivity, fun z => ?_⟩
  rw [Real.rpow_natCast]
  let s := 1 + ‖z‖
  have hs : 1 ≤ s := le_add_of_nonneg_right (norm_nonneg _)
  have hsp : 0 < s := zero_lt_one.trans_le hs
  have him : ‖imagPart z‖ ≤ s := (imagPart_norm_le z).trans (by dsimp [s]; linarith)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let f := fourierLaplaceTest z v
  have hf : ContDiff ℝ ∞ (f : RealSpace n → H₀) := f.property
  let ψ : smoothTests n H₀ := ⟨fun x => ballCutoff R s x • (f : RealSpace n → H₀) x,
    (ballCutoff_smooth R s).smul hf⟩
  have hvan : u.toLinearMap (f - ψ) = 0 := by
    apply hu
    intro x hx
    change x ∉ Metric.closedBall 0 R
    intro hxR
    have heq : ((f - ψ : smoothTests n H₀) : RealSpace n → H₀) =ᶠ[𝓝 x]
        (fun _ => 0) := by
      filter_upwards [ballCutoff_one_near R s x hR hxR] with y hy
      change (f : RealSpace n → H₀) y - ballCutoff R s y • (f : RealSpace n → H₀) y = 0
      rw [hy, one_smul, sub_self]
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hx
  have hval : u.toLinearMap f = u.toLinearMap ψ := sub_eq_zero.mp (by simpa only [map_sub] using hvan)
  rw [hU z v, hval]
  let D := A * s ^ (2 * m) * (Real.exp (R * ‖imagPart z‖) * Real.exp 2 * s ^ m * ‖v‖)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP (k : ℕ) (hk : k ≤ m) (x : RealSpace n) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ k (ψ : RealSpace n → H₀) x‖ ≤ (2 : ℝ) ^ m * D := by
    by_cases hxR : R + 2 / s < ‖x‖
    · have hzero : (ψ : RealSpace n → H₀) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [ballCutoff_zero_near R s x hR hsp hxR] with y hy
        change ballCutoff R s y • (f : RealSpace n → H₀) y = 0
        rw [hy, zero_smul]
      rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      positivity
    · have hin : inner ℝ x (imagPart z) ≤ R * ‖imagPart z‖ + 2 := by
        calc
          _ ≤ ‖x‖ * ‖imagPart z‖ := real_inner_le_norm _ _
          _ ≤ (R + 2 / s) * ‖imagPart z‖ :=
            mul_le_mul_of_nonneg_right (le_of_not_gt hxR) (norm_nonneg _)
          _ = R * ‖imagPart z‖ + 2 * (‖imagPart z‖ / s) := by ring
          _ ≤ _ := by linarith [(div_le_one hsp).mpr him]
      have hExp : Real.exp (inner ℝ x (imagPart z)) ≤
          Real.exp (R * ‖imagPart z‖) * Real.exp 2 := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hin
      have hDeriv (j : ℕ) (hj : j ≤ m) :
          ‖iteratedFDeriv ℝ j (f : RealSpace n → H₀) x‖ ≤
            Real.exp (R * ‖imagPart z‖) * Real.exp 2 * s ^ m * ‖v‖ := by
        apply (exponentialTest_bound z v j x).trans
        have hp : ‖z‖ ^ j ≤ s ^ m :=
          (pow_le_pow_left₀ (norm_nonneg _) (by dsimp [s]; linarith) _).trans
            (pow_le_pow_right₀ hs hj)
        gcongr
      have hψ := norm_iteratedFDeriv_smul_le (ballCutoff_smooth (n := n) R s) hf x
        (n := k) (by exact_mod_cast (ENat.coe_lt_top k).le)
      refine hψ.trans ?_
      calc
        _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * D := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          have hχ := hcut s hs j (hjk.trans hk) x hx
          have hφ := hDeriv (k - j) ((Nat.sub_le ..).trans hk)
          dsimp [D]
          rw [← mul_assoc]
          gcongr
        _ = (2 : ℝ) ^ k * D := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hD
  have hSemi (k : ℕ) (hk : k ≤ m) : derivativeSeminorm K k ψ ≤ (2 : ℝ) ^ m * D := by
    unfold derivativeSeminorm
    apply csSup_le (insert_nonempty _ _)
    rintro a (rfl | ⟨x, hx, rfl⟩)
    · positivity
    · exact hP k hk x hx
  refine (hbounded ψ).trans ?_
  calc
    _ ≤ C * ∑ k ∈ Finset.range (m + 1), ((2 : ℝ) ^ m * D) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
        hSemi k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) hC.le
    _ = (C * ((m : ℝ) + 1) * 2 ^ m * A * Real.exp 2) *
        (s ^ (2 * m) * s ^ m) * Real.exp (R * ‖imagPart z‖) * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, D]
      ring
    _ ≤ _ := by
      change _ ≤ _ * s ^ (3 * m + 1) * _ * _
      have hp : s ^ (2 * m) * s ^ m ≤ s ^ (3 * m + 1) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hs (by omega)
      gcongr



open OMA.S_mo_266458 MeasureTheory Filter Set
open scoped BigOperators Topology ContDiff SchwartzMap FourierTransform

private theorem polynomialTimesSchwartz {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (m : ℕ) (φ : 𝓢(RealSpace n, H)) :
    Integrable (fun x => (1 + ‖x‖) ^ m * ‖φ x‖) := by
  have h₀ := (φ.integrable (μ := volume)).norm
  have hm := φ.integrable_pow_mul volume m
  apply ((h₀.add hm).const_mul ((2 : ℝ) ^ m)).mono'
    ((continuous_const.add continuous_norm).pow _ |>.mul φ.continuous.norm).aestronglyMeasurable
  filter_upwards with x
  have h := add_pow_le (a := (1 : ℝ)) (b := ‖x‖) zero_le_one (norm_nonneg x) m
  change ‖(1 + ‖x‖) ^ m * ‖φ x‖‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rw [show ‖φ x‖ + ‖x‖ ^ m * ‖φ x‖ = (1 + ‖x‖ ^ m) * ‖φ x‖ by ring, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ 2 ^ (m - 1) * (1 + ‖x‖ ^ m) := by simpa using h
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1)) (by positivity)

private theorem symbolIntegrable {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    (V : RealSpace n → H₀ →L[ℂ] H₁) (hV : Continuous V)
    (c : ℝ) (hc : 0 ≤ c) (m : ℕ) (hb : ∀ x, ‖V x‖ ≤ c * (1 + ‖x‖) ^ m)
    (φ : 𝓢(RealSpace n, H₀)) : Integrable (fun x => V x (φ x)) := by
  apply ((polynomialTimesSchwartz m φ).const_mul c).mono'
    (hV.clm_apply φ.continuous).aestronglyMeasurable
  filter_upwards with x
  exact (V x).le_opNorm (φ x) |>.trans (by rw [← mul_assoc]; gcongr; exact hb x)

private noncomputable def symbolFunctional {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    (V : RealSpace n → H₀ →L[ℂ] H₁) (hV : Continuous V)
    (c : ℝ) (hc : 0 ≤ c) (m : ℕ) (hb : ∀ x, ‖V x‖ ≤ c * (1 + ‖x‖) ^ m) :
    𝓢(RealSpace n, H₀) →L[ℂ] H₁ := by
  apply SchwartzMap.mkCLMtoNormedSpace (fun φ => ∫ x, V x (φ x))
  · intro f g
    simp only [SchwartzMap.add_apply, map_add]
    exact integral_add (symbolIntegrable V hV c hc m hb f) (symbolIntegrable V hV c hc m hb g)
  · intro a f
    simp only [SchwartzMap.smul_apply, map_smul, RingHom.id_apply]
    exact integral_smul a _
  · let μ : Measure (RealSpace n) := volume
    obtain ⟨d, hd⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := μ)
    let s := Finset.Iic (m + d, 0)
    refine ⟨s, (c * 2 ^ (m + d)) * ∫ x : RealSpace n, (1 + ‖x‖) ^ (-(d : ℝ)), by positivity, ?_⟩
    intro f
    let P := s.sup (schwartzSeminormFamily ℂ (RealSpace n) H₀) f
    have hmajor : ∀ x : RealSpace n, ‖V x (f x)‖ ≤
        (c * 2 ^ (m + d) * P) * (1 + ‖x‖) ^ (-(d : ℝ)) := by
      intro x
      have hpow : 0 < 1 + ‖x‖ := by positivity
      have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
        (m := (m + d, 0)) (k := m + d) (n := 0) le_rfl le_rfl f x
      change (1 + ‖x‖) ^ (m + d) * ‖iteratedFDeriv ℝ 0 f x‖ ≤ 2 ^ (m + d) * P at h
      rw [norm_iteratedFDeriv_zero, pow_add] at h
      calc
        _ ≤ ‖V x‖ * ‖f x‖ := (V x).le_opNorm _
        _ ≤ c * (1 + ‖x‖) ^ m * ‖f x‖ := by gcongr; exact hb x
        _ ≤ _ := by
          rw [Real.rpow_neg hpow.le, Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          calc
            _ = c * (((1 + ‖x‖) ^ m * (1 + ‖x‖) ^ d) * ‖f x‖) := by ring
            _ ≤ _ := by rw [mul_assoc c]; exact mul_le_mul_of_nonneg_left h hc
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (symbolIntegrable V hV c hc m hb f).norm (hd.const_mul _) hmajor).trans ?_)
    rw [integral_const_mul]
    change (c * 2 ^ (m + d) * P) * _ ≤ (c * 2 ^ (m + d) * _) * P
    exact le_of_eq (by ring)

private noncomputable def inverseFunctional {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    (V : RealSpace n → H₀ →L[ℂ] H₁) (hV : Continuous V)
    (c : ℝ) (hc : 0 ≤ c) (m : ℕ) (hb : ∀ x, ‖V x‖ ≤ c * (1 + ‖x‖) ^ m) :
    𝓢(RealSpace n, H₀) →L[ℂ] H₁ :=
  (symbolFunctional V hV c hc m hb).comp (FourierTransform.fourierInvCLM ℂ _)

private theorem continuous_realComplex {n : ℕ} : Continuous (realComplex (n := n)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
  exact continuous_pi (fun i => Complex.continuous_ofReal.comp
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i))


private def shiftedEuclidean {n : ℕ} (x y : RealSpace n) : ComplexSpace n :=
  realComplex x + Complex.I • realComplex y

@[simp] private theorem shiftedEuclidean_apply {n : ℕ} (x y : RealSpace n) (j : Fin n) :
    shiftedEuclidean x y j = (x j : ℂ) + (y j : ℂ) * Complex.I := by
  change (x j : ℂ) + Complex.I * (y j : ℂ) = _
  rw [mul_comm Complex.I]

private theorem imagPart_shiftedEuclidean {n : ℕ} (x y : RealSpace n) :
    imagPart (shiftedEuclidean x y) = y := by
  ext j
  change (shiftedEuclidean x y j).im = y j
  simp [Complex.mul_im, Complex.add_im]

private theorem shiftedEuclidean_norm_le {n : ℕ} (x y : RealSpace n) :
    ‖shiftedEuclidean x y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa [shiftedEuclidean, norm_smul, realComplex_norm] using
    norm_add_le (realComplex x) (Complex.I • realComplex y)

private theorem gaussian_absorbs_poly (a : ℝ) (ha : 0 < a) (m : ℕ)
    (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-a * r ^ 2) ≤
      Real.exp ((m : ℝ) ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2) := by
  have he : (1 + r) ^ m ≤ Real.exp ((m : ℝ) * r) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp r) _
  calc
    _ ≤ Real.exp ((m : ℝ) * r) * Real.exp (-a * r ^ 2) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h : (m : ℝ) * r - (a / 2) * r ^ 2 ≤ (m : ℝ) ^ 2 / (2 * a) := by
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith [sq_nonneg (a * r - (m : ℝ))]
      linarith

private theorem volume_toEuclidean {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : RealSpace n → E) :
    (∫ x : Fin n → ℝ, f (WithLp.toLp 2 x)) = ∫ x, f x :=
  (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding f

private noncomputable def gaussianKernelIntegrand {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (W : ComplexSpace n → E) (t : ℝ)
    (p : RealSpace n) (z : ComplexSpace n) : E :=
  Complex.exp (-(t : ℂ) * ∑ j, z j ^ 2 - phaseCLM z p) • W z

private theorem gaussianKernelIntegrand_differentiable {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {W : ComplexSpace n → E}
    (hW : Differentiable ℂ W) (t : ℝ) (p : RealSpace n) :
    Differentiable ℂ (gaussianKernelIntegrand W t p) := by
  apply Differentiable.smul _ hW
  apply Complex.differentiable_exp.comp
  simp only [phaseCLM_apply]
  fun_prop

private theorem gaussianKernelIntegrand_bound {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {W : ComplexSpace n → E}
    (c L : ℝ) (hc : 0 ≤ c) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp (L * ‖imagPart z‖))
    (t : ℝ) (p x y : RealSpace n) :
    ‖gaussianKernelIntegrand W t p (shiftedEuclidean x y)‖ ≤
      c * (1 + ‖x‖ + ‖y‖) ^ m *
        Real.exp (-t * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 + (L * ‖y‖ - inner ℝ p y)) := by
  have hsq : (∑ j, shiftedEuclidean x y j ^ 2).re = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
    rw [Complex.re_sum, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [pow_two, Complex.mul_re, Complex.mul_im, Real.norm_eq_abs, abs_mul_abs_self]
  have hre : (-(t : ℂ) * ∑ j, shiftedEuclidean x y j ^ 2 -
      phaseCLM (shiftedEuclidean x y) p).re = -t * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - inner ℝ p y := by
    rw [Complex.sub_re, phaseCLM_re, imagPart_shiftedEuclidean, ← Complex.ofReal_neg,
      Complex.re_ofReal_mul, hsq]
    ring
  unfold gaussianKernelIntegrand
  rw [norm_smul, Complex.norm_exp, hre]
  apply (mul_le_mul_of_nonneg_left (hW _) (Real.exp_nonneg _)).trans
  rw [imagPart_shiftedEuclidean, ← mul_assoc, mul_comm (Real.exp _), mul_assoc,
    ← Real.exp_add]
  rw [show -t * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - inner ℝ p y + L * ‖y‖ =
    -t * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 + (L * ‖y‖ - inner ℝ p y) by ring]
  have h : 1 + ‖shiftedEuclidean x y‖ ≤ 1 + ‖x‖ + ‖y‖ := by
    linarith [shiftedEuclidean_norm_le x y]
  gcongr

private theorem gaussianKernelIntegrand_strip {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {W : ComplexSpace n → E}
    (c L : ℝ) (hc : 0 < c) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp (L * ‖imagPart z‖))
    (t : ℝ) (ht : 0 < t) (p : RealSpace n) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : RealSpace n, ‖y‖ ≤ B →
      ‖gaussianKernelIntegrand W t p (shiftedEuclidean x y)‖ ≤ C * Real.exp (-(t / 2) * ‖x‖ ^ 2) := by
  refine ⟨c * (1 + B) ^ m * Real.exp (t * B ^ 2 + (|L| + ‖p‖) * B) *
    Real.exp ((m : ℝ) ^ 2 / (2 * t)), by positivity, ?_⟩
  intro x y hy
  have hpoly : 1 + ‖x‖ + ‖y‖ ≤ (1 + B) * (1 + ‖x‖) := by
    nlinarith [mul_nonneg hB (norm_nonneg x)]
  have he : t * ‖y‖ ^ 2 + (L * ‖y‖ - inner ℝ p y) ≤ t * B ^ 2 + (|L| + ‖p‖) * B := by
    have h₁ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg y) hB).mpr hy) ht.le
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg y)
    have h₃ := neg_le_of_abs_le (abs_real_inner_le_norm p y)
    have h₄ := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ |L| + ‖p‖)
    linarith [show (|L| + ‖p‖) * ‖y‖ = |L| * ‖y‖ + ‖p‖ * ‖y‖ by ring]
  refine (gaussianKernelIntegrand_bound c L hc.le m hW t p x y).trans ?_
  calc
    _ ≤ c * ((1 + B) * (1 + ‖x‖)) ^ m *
        Real.exp (-t * ‖x‖ ^ 2 + (t * B ^ 2 + (|L| + ‖p‖) * B)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpoly _) hc.le
      · exact Real.exp_le_exp.mpr (by linarith)
      · positivity
      · positivity
    _ = (c * (1 + B) ^ m * Real.exp (t * B ^ 2 + (|L| + ‖p‖) * B)) *
        ((1 + ‖x‖) ^ m * Real.exp (-t * ‖x‖ ^ 2)) := by rw [mul_pow, Real.exp_add]; ring
    _ ≤ _ := by
      rw [mul_assoc (c * (1 + B) ^ m * Real.exp (t * B ^ 2 + (|L| + ‖p‖) * B))]
      exact mul_le_mul_of_nonneg_left (gaussian_absorbs_poly t ht m ‖x‖ (norm_nonneg _))
        (by positivity)

private theorem gaussianKernel_shift {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {W : ComplexSpace n → E} (hD : Differentiable ℂ W)
    (c L : ℝ) (hc : 0 < c) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp (L * ‖imagPart z‖))
    (t : ℝ) (ht : 0 < t) (p y : RealSpace n) :
    (∫ x, gaussianKernelIntegrand W t p (realComplex x)) =
      ∫ x, gaussianKernelIntegrand W t p (shiftedEuclidean x y) := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  let F := gaussianKernelIntegrand W t p ∘ e
  have hF : Differentiable ℂ F :=
    (gaussianKernelIntegrand_differentiable hD t p).comp e.differentiable
  have hs (x y : Fin n → ℝ) :
      e (shiftedPoint x y) = shiftedEuclidean (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
    ext j
    exact (shiftedEuclidean_apply _ _ _).symm
  have hbd (B : ℝ) (hB : 0 ≤ B) : ∃ C : ℝ, 0 < C ∧
      ∀ x y : Fin n → ℝ, (∀ j, |y j| ≤ B) →
        ‖F (shiftedPoint x y)‖ ≤ C * Real.exp (-(t / 2) * ∑ j, x j ^ 2) := by
    obtain ⟨C, hC, h⟩ := gaussianKernelIntegrand_strip c L hc m hW t ht p
      (Real.sqrt n * B) (by positivity)
    refine ⟨C, hC, fun x y hy => ?_⟩
    change ‖gaussianKernelIntegrand W t p (e (shiftedPoint x y))‖ ≤ _
    rw [hs]
    have hy' : ‖WithLp.toLp 2 y‖ ≤ Real.sqrt n * B := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
      calc
        _ ≤ ∑ _ : Fin n, B ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          simpa [Real.norm_eq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hy j)
        _ = _ := by simp
    convert h (WithLp.toLp 2 x) (WithLp.toLp 2 y) hy' using 3
    simp [PiLp.norm_sq_eq_of_L2]
  have h := gaussianShift F hF (t / 2) (by positivity) hbd 0 (WithLp.ofLp y)
  simp only [F, Function.comp_apply, hs] at h
  change (∫ x : Fin n → ℝ, gaussianKernelIntegrand W t p
      (shiftedEuclidean (WithLp.toLp 2 x) 0)) =
    ∫ x : Fin n → ℝ, gaussianKernelIntegrand W t p
      (shiftedEuclidean (WithLp.toLp 2 x) y) at h
  have hzero (x : RealSpace n) : shiftedEuclidean x 0 = realComplex x := by
    ext j
    simp
  simp_rw [hzero] at h
  exact (volume_toEuclidean (fun x => gaussianKernelIntegrand W t p (realComplex x))).symm.trans
    (h.trans (volume_toEuclidean (fun x => gaussianKernelIntegrand W t p (shiftedEuclidean x y))))

private theorem cutoff_mul_tsupport {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (R : ℝ) (hR : 0 ≤ R)
    (f : RealSpace n → H) :
    tsupport (fun x => ballCutoff R 1 x • f x) ⊆ Metric.closedBall 0 (R + 2) := by
  intro x hx
  by_contra h
  have hx' : R + 2 / (1 : ℝ) < ‖x‖ := by
    simpa [Metric.mem_closedBall, not_le] using h
  have hzero : (fun x => ballCutoff R 1 x • f x) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [ballCutoff_zero_near R 1 x hR zero_lt_one hx'] with y hy
    rw [hy, zero_smul]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hx

private noncomputable def cutoffToSchwartz {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (R : ℝ) (hR : 0 ≤ R) :
    smoothTests n H →ₗ[ℂ] 𝓢(RealSpace n, H) := by
  let f (φ : smoothTests n H) : RealSpace n → H :=
    fun x => ballCutoff R 1 x • (φ : RealSpace n → H) x
  have hs (φ : smoothTests n H) : HasCompactSupport (f φ) := by
    exact (isCompact_closedBall (0 : RealSpace n) (R + 2)).of_isClosed_subset
      isClosed_closure (cutoff_mul_tsupport R hR (φ : RealSpace n → H))
  let A (φ : smoothTests n H) := (hs φ).toSchwartzMap
    ((ballCutoff_smooth R 1).smul φ.property)
  refine ⟨⟨A, ?_⟩, ?_⟩
  · intro φ ψ
    ext x
    change ballCutoff R 1 x • ((φ : RealSpace n → H) x + (ψ : RealSpace n → H) x) = _
    exact smul_add ..
  · intro a φ
    ext x
    change ballCutoff R 1 x • (a • (φ : RealSpace n → H) x) =
      a • (ballCutoff R 1 x • (φ : RealSpace n → H) x)
    exact smul_comm _ _ _

@[simp] private theorem cutoffToSchwartz_apply {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (R : ℝ) (hR : 0 ≤ R)
    (φ : smoothTests n H) (x : RealSpace n) :
    cutoffToSchwartz R hR φ x = ballCutoff R 1 x • (φ : RealSpace n → H) x := rfl

private theorem derivativeSeminorm_nonneg {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] {K : Set (RealSpace n)} (hK : IsCompact K)
    (k : ℕ) (φ : smoothTests n H) :
    0 ≤ derivativeSeminorm K k φ := by
  apply le_csSup _ (by simp [derivativeSeminorm])
  have hf : ContDiff ℝ ∞ (φ : RealSpace n → H) := φ.property
  exact ((hK.image (hf.continuous_iteratedFDeriv
    (by exact_mod_cast (ENat.coe_lt_top k).le)).norm).bddAbove.insert _)

private theorem le_derivativeSeminorm {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] {K : Set (RealSpace n)} (hK : IsCompact K)
    (k : ℕ) (φ : smoothTests n H) {x : RealSpace n} (hx : x ∈ K) :
    ‖iteratedFDeriv ℝ k (φ : RealSpace n → H) x‖ ≤ derivativeSeminorm K k φ := by
  unfold derivativeSeminorm
  apply le_csSup
  swap
  · exact Or.inr ⟨x, hx, rfl⟩
  have hf : ContDiff ℝ ∞ (φ : RealSpace n → H) := φ.property
  exact ((hK.image (hf.continuous_iteratedFDeriv
    (by exact_mod_cast (ENat.coe_lt_top k).le)).norm).bddAbove.insert _)

private theorem cutoffSchwartz_bound {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (R : ℝ) (hR : 0 ≤ R) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k j : ℕ), k ≤ m → j ≤ m → ∀ φ : smoothTests n H,
      SchwartzMap.seminorm ℂ k j (cutoffToSchwartz R hR φ) ≤ C *
      ∑ i ∈ Finset.range (m + 1), derivativeSeminorm (Metric.closedBall 0 (R + 2)) i φ := by
  let K : Set (RealSpace n) := Metric.closedBall 0 (R + 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨A, hA, hχ⟩ := compactDerivativeBounds hK (ballCutoff_smooth R 1) m
  refine ⟨(R + 2) ^ m * A * 2 ^ m, by positivity, ?_⟩
  intro k j hk hj φ
  let S := ∑ i ∈ Finset.range (m + 1), derivativeSeminorm K i φ
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => derivativeSeminorm_nonneg hK i φ
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (by change 0 ≤ _ * S; positivity)
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun y => ballCutoff R 1 y • (φ : RealSpace n → H) y) x‖ ≤
    _ * S
  by_cases hx : x ∈ K
  · have hx' : ‖x‖ ≤ R + 2 := by simpa [K] using hx
    have hpow : ‖x‖ ^ k ≤ (R + 2) ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) hx' _).trans (pow_le_pow_right₀ (by linarith) hk)
    have hD (i : ℕ) (hi : i ≤ m) :
        ‖iteratedFDeriv ℝ i (φ : RealSpace n → H) x‖ ≤ S :=
      (le_derivativeSeminorm hK i φ hx).trans
        (Finset.single_le_sum (f := fun i => derivativeSeminorm K i φ)
          (fun t _ => derivativeSeminorm_nonneg hK t φ) (Finset.mem_range.mpr (by omega)))
    have hprod := norm_iteratedFDeriv_smul_le (ballCutoff_smooth (n := n) R 1)
      (φ.property : ContDiff ℝ ∞ (φ : RealSpace n → H)) x
      (n := j) (by exact_mod_cast (ENat.coe_lt_top j).le)
    have hle : ‖iteratedFDeriv ℝ j (fun y => ballCutoff R 1 y • (φ : RealSpace n → H) y) x‖ ≤
        A * 2 ^ m * S := by
      refine hprod.trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * S) := by
          apply Finset.sum_le_sum
          intro i hi
          have hii : i ≤ j := by simpa using hi
          rw [← mul_assoc]
          gcongr
          · exact hχ i (hii.trans hj) x hx
          · exact hD (j - i) (Nat.sub_le .. |>.trans hj)
        _ = (2 : ℝ) ^ j * (A * S) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
          norm_num
        _ ≤ A * 2 ^ m * S := by
          calc
            _ ≤ (2 : ℝ) ^ m * (A * S) := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
            _ = _ := by ring
    calc
      _ ≤ (R + 2) ^ m * (A * 2 ^ m * S) := mul_le_mul hpow hle (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have hx' : R + 2 / (1 : ℝ) < ‖x‖ := by simpa [K, Metric.mem_closedBall, not_le] using hx
    have he : (fun y => ballCutoff R 1 y • (φ : RealSpace n → H) y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [ballCutoff_zero_near R 1 x hR zero_lt_one hx'] with y hy
      rw [hy, zero_smul]
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    positivity

private noncomputable def cutoffDistribution {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] (R : ℝ) (hR : 0 ≤ R)
    (D : 𝓢(RealSpace n, H₀) →L[ℂ] H₁) : CompactDistribution n H₀ H₁ where
  toLinearMap := D.toLinearMap.comp (cutoffToSchwartz R hR)
  bounded := by
    let q := (normSeminorm ℂ H₁).comp D.toLinearMap
    have hq : Continuous q := D.continuous.norm
    obtain ⟨s, A, hA, hs⟩ := Seminorm.bound_of_continuous
      (schwartz_withSeminorms ℂ (RealSpace n) H₀) q hq
    let m := s.sup (fun k => max k.1 k.2)
    obtain ⟨C, hC, hbound⟩ := cutoffSchwartz_bound (H := H₀) R hR m
    refine ⟨Metric.closedBall 0 (R + 2), m, (A : ℝ) * C, isCompact_closedBall _ _,
      mul_pos (NNReal.coe_pos.mpr (pos_of_ne_zero hA)) hC, ?_⟩
    intro φ
    change ‖D (cutoffToSchwartz R hR φ)‖ ≤ _
    let S := ∑ i ∈ Finset.range (m + 1), derivativeSeminorm (Metric.closedBall 0 (R + 2)) i φ
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ =>
      derivativeSeminorm_nonneg (isCompact_closedBall _ _) i φ
    calc
      _ ≤ (A : ℝ) * s.sup (schwartzSeminormFamily ℂ (RealSpace n) H₀) (cutoffToSchwartz R hR φ) :=
        hs (cutoffToSchwartz R hR φ)
      _ ≤ A * (C * S) := by
        apply mul_le_mul_of_nonneg_left _ A.coe_nonneg
        apply Seminorm.finset_sup_apply_le (by positivity)
        intro k hk
        have hh : max k.1 k.2 ≤ m := Finset.le_sup (f := fun k : ℕ × ℕ => max k.1 k.2) hk
        exact hbound k.1 k.2 ((le_max_left ..).trans hh) ((le_max_right ..).trans hh) φ
      _ = _ := by change _ = (↑A * C) * S; ring

private theorem integrable_gaussian_euclidean {n : ℕ} (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : RealSpace n => Real.exp (-a * ‖x‖ ^ 2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  simp only [Function.comp_apply, PiLp.norm_sq_eq_of_L2]
  simp_rw [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (f := fun (_ : Fin n) (x : ℝ) => Real.exp (-a * x ^ 2))
    (fun _ => integrable_exp_neg_mul_sq ha)

private theorem integrable_gaussian_poly {n : ℕ} (a : ℝ) (ha : 0 < a) (m : ℕ) :
    Integrable (fun x : RealSpace n => (1 + ‖x‖) ^ m * Real.exp (-a * ‖x‖ ^ 2)) := by
  apply ((integrable_gaussian_euclidean (n := n) (a / 2) (by positivity)).const_mul
    (Real.exp ((m : ℝ) ^ 2 / (2 * a)))).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact gaussian_absorbs_poly a ha m ‖x‖ (norm_nonneg x)

private theorem integrable_shiftedKernel {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {W : ComplexSpace n → E}
    (hD : Differentiable ℂ W)
    (c L : ℝ) (hc : 0 < c) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp (L * ‖imagPart z‖))
    (t : ℝ) (ht : 0 < t) (p y : RealSpace n) :
    Integrable (fun x => gaussianKernelIntegrand W t p (shiftedEuclidean x y)) := by
  obtain ⟨C, _, hC⟩ := gaussianKernelIntegrand_strip c L hc m hW t ht p ‖y‖ (norm_nonneg _)
  apply ((integrable_gaussian_euclidean (n := n) (t / 2) (by positivity)).const_mul C).mono'
  · apply Continuous.aestronglyMeasurable
    apply (gaussianKernelIntegrand_differentiable hD t p).continuous.comp
    exact (continuous_realComplex (n := n)).add_const _
  · exact Eventually.of_forall fun x => hC x y le_rfl

private theorem kernel_offBall_bound {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {W : ComplexSpace n → E}
    (hD : Differentiable ℂ W)
    (c L : ℝ) (hc : 0 < c) (hL : 0 ≤ L) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp (L * ‖imagPart z‖))
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ (1 : ℝ), ∀ δ : ℝ, 0 < δ → ∀ p : RealSpace n, L + δ ≤ ‖p‖ →
      ‖∫ x, gaussianKernelIntegrand W (s ^ 2)⁻¹ p (realComplex x)‖ ≤
        C * s ^ (m + n) * Real.exp (-δ * s) := by
  let I := ∫ x : RealSpace n, (1 + ‖x‖) ^ m * Real.exp (-‖x‖ ^ 2)
  refine ⟨c * 2 ^ m * Real.exp 1 * I, by dsimp [I]; positivity, ?_⟩
  intro s hs δ hδ p hp
  have hs₀ : 0 < s := by linarith
  have hp₀ : 0 < ‖p‖ := by linarith
  let y := (s / ‖p‖) • p
  have hy : ‖y‖ = s := by
    simp [y, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs₀ hp₀), hp₀.ne', hs₀.le]
  have hinner : inner ℝ p y = s * ‖p‖ := by
    rw [show y = (s / ‖p‖) • p by rfl, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  let t := (s ^ 2)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  let F (x : RealSpace n) := gaussianKernelIntegrand W t p (shiftedEuclidean x y)
  have hS : (∫ x, F x) = s ^ n • ∫ x, F (s • x) := by
    have h := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => F (s • x)) hs₀.le
    simpa [smul_smul, hs₀.ne', finrank_euclideanSpace] using h
  rw [gaussianKernel_shift hD c L hc m hW t ht p y]
  change ‖∫ x, F x‖ ≤ _
  rw [hS, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hF : Integrable F := integrable_shiftedKernel hD c L hc m hW t ht p y
  have hM (x : RealSpace n) :
      ‖F (s • x)‖ ≤
        (c * (2 * s) ^ m * Real.exp (1 - δ * s)) *
          ((1 + ‖x‖) ^ m * Real.exp (-‖x‖ ^ 2)) := by
    have hpol : 1 + ‖s • x‖ + ‖y‖ ≤ 2 * s * (1 + ‖x‖) := by
      rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos hs₀]
      nlinarith [mul_nonneg hs₀.le (norm_nonneg x)]
    have h₁ : t * ‖y‖ ^ 2 = 1 := by
      dsimp [t]
      rw [hy, inv_mul_cancel₀ (by positivity)]
    have h₂ : t * ‖s • x‖ ^ 2 = ‖x‖ ^ 2 := by
      dsimp [t]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₀, mul_pow, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    dsimp [F]
    refine (gaussianKernelIntegrand_bound c L hc.le m hW t p (s • x) y).trans ?_
    rw [hy] at hpol
    rw [neg_mul, h₁, h₂, hy, hinner]
    calc
      _ ≤ c * (2 * s * (1 + ‖x‖)) ^ m * Real.exp (1 - δ * s + -‖x‖ ^ 2) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpol _) hc.le
        · apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg hs₀.le (sub_nonneg.mpr hp)]
        · positivity
        · positivity
      _ = _ := by rw [mul_pow, Real.exp_add]; ring
  have hI : Integrable (fun x : RealSpace n => (1 + ‖x‖) ^ m * Real.exp (-‖x‖ ^ 2)) := by
    simpa using integrable_gaussian_poly (n := n) 1 zero_lt_one m
  have hF' : Integrable (fun x => F (s • x)) := hF.comp_smul hs₀.ne'
  have hh := (norm_integral_le_integral_norm (fun x => F (s • x))).trans
    (integral_mono hF'.norm (hI.const_mul _) hM)
  rw [integral_const_mul] at hh
  calc
    _ ≤ s ^ n * ((c * (2 * s) ^ m * Real.exp (1 - δ * s)) * I) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [mul_pow, sub_eq_add_neg 1, Real.exp_add, pow_add]; ring

private noncomputable def gaussianKernel {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : ComplexSpace n → E) (t : ℝ) (x : RealSpace n) : E :=
  ∫ ξ, gaussianKernelIntegrand W t ((2 * Real.pi) • x) (realComplex ξ)

private theorem phaseCLM_real {n : ℕ} (x ξ : RealSpace n) :
    phaseCLM (realComplex ξ) ((2 * Real.pi) • x) =
      -(↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) := by
  rw [phaseCLM_apply, PiLp.inner_apply, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [realComplex_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    RCLike.inner_apply, conj_trivial, ← Finset.mul_sum]
  push_cast
  congr 1
  calc
    _ = (-Complex.I * (Real.pi : ℂ) * 2) * ∑ j, (ξ j : ℂ) * (x j : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by ring

private theorem gaussianKernelIntegrand_real {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : ComplexSpace n → E) (t : ℝ) (p ξ : RealSpace n) :
    gaussianKernelIntegrand W t ((2 * Real.pi) • p) (realComplex ξ) =
      Complex.exp ((2 * Real.pi * inner ℝ p ξ : ℝ) * Complex.I) •
        ((Real.exp (-t * ‖ξ‖ ^ 2) : ℂ) • W (realComplex ξ)) := by
  have h : (∑ j, realComplex ξ j ^ 2) = (↑(‖ξ‖ ^ 2) : ℂ) := by
    simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [gaussianKernelIntegrand, h, phaseCLM_real, sub_neg_eq_add, Complex.exp_add, mul_comm, mul_smul]
  push_cast
  rfl

private theorem regularizedPairing {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    {W : ComplexSpace n → H₀ →L[ℂ] H₁} (hD : Differentiable ℂ W)
    (c L : ℝ) (hc : 0 < c) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp (L * ‖imagPart z‖))
    (t : ℝ) (ht : 0 < t) (φ : 𝓢(RealSpace n, H₀)) :
    (∫ x, gaussianKernel W t x (φ x)) =
      ∫ ξ, (Real.exp (-t * ‖ξ‖ ^ 2) : ℂ) • W (realComplex ξ) ((𝓕⁻ φ) ξ) := by
  let V (ξ : RealSpace n) := (Real.exp (-t * ‖ξ‖ ^ 2) : ℂ) • W (realComplex ξ)
  have hVcont : Continuous V :=
    (Complex.continuous_ofReal.comp (by fun_prop)).smul (hD.continuous.comp continuous_realComplex)
  have hzero (ξ : RealSpace n) : shiftedEuclidean ξ 0 = realComplex ξ := by
    ext j
    simp
  have hV : Integrable V := by
    have h := integrable_shiftedKernel hD c L hc m hW t ht ((2 * Real.pi) • (0 : RealSpace n)) 0
    simp_rw [hzero, gaussianKernelIntegrand_real, inner_zero_left, mul_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_smul] at h
    exact h
  let F (x ξ : RealSpace n) := Complex.exp ((2 * Real.pi * inner ℝ x ξ : ℝ) * Complex.I) •
    V ξ (φ x)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (φ.integrable.norm.mul_prod hV.norm).mono'
    · apply Continuous.aestronglyMeasurable
      exact (Complex.continuous_exp.comp (by fun_prop)).smul
        ((hVcont.comp continuous_snd).clm_apply (φ.continuous.comp continuous_fst))
    · filter_upwards with x
      have hphase : ‖Complex.exp ((2 * Real.pi * inner ℝ x.1 x.2 : ℝ) * Complex.I)‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re]
      change ‖F x.1 x.2‖ ≤ _
      rw [show F x.1 x.2 = _ by rfl, norm_smul, hphase, one_mul, mul_comm]
      exact (V x.2).le_opNorm (φ x.1)
  calc
    _ = ∫ x, ∫ ξ, F x ξ := by
      congr with x
      have h₀ : (fun ξ => gaussianKernelIntegrand W t ((2 * Real.pi) • x) (realComplex ξ)) =
          (fun ξ => gaussianKernelIntegrand W t ((2 * Real.pi) • x) (shiftedEuclidean ξ 0)) := by
        funext ξ
        congr 1
        ext j
        simp
      have hInt : Integrable (fun ξ =>
          gaussianKernelIntegrand W t ((2 * Real.pi) • x) (realComplex ξ)) := by
        rw [h₀]
        exact integrable_shiftedKernel hD c L hc m hW t ht _ _
      rw [gaussianKernel, ContinuousLinearMap.integral_apply hInt]
      simp only [gaussianKernelIntegrand_real, V, F, ContinuousLinearMap.smul_apply]
    _ = ∫ ξ, ∫ x, F x ξ := integral_integral_swap hF
    _ = _ := by
      congr with ξ
      change (∫ x, F x ξ) = V ξ ((𝓕⁻ φ) ξ)
      have h := congrFun (SchwartzMap.fourierInv_coe φ) ξ
      change (𝓕⁻ φ) ξ = 𝓕⁻ (φ : RealSpace n → H₀) ξ at h
      rw [h, Real.fourierInv_eq', ← (V ξ).integral_comp_comm]
      · simp only [F, map_smul]
      · apply φ.integrable.norm.mono' (by fun_prop)
        filter_upwards with x
        rw [norm_smul, Complex.norm_exp]
        simp [Complex.mul_re]

private theorem regularizedPairing_limit {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    {W : ComplexSpace n → H₀ →L[ℂ] H₁} (hD : Differentiable ℂ W)
    (c L : ℝ) (hc : 0 < c) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp (L * ‖imagPart z‖))
    (φ : 𝓢(RealSpace n, H₀)) :
    Tendsto (fun s : ℝ => ∫ x, gaussianKernel W (s ^ 2)⁻¹ x (φ x)) atTop
      (𝓝 (∫ ξ, W (realComplex ξ) ((𝓕⁻ φ) ξ))) := by
  let f (ξ : RealSpace n) := W (realComplex ξ) ((𝓕⁻ φ) ξ)
  have hV : Continuous (W ∘ realComplex) := hD.continuous.comp continuous_realComplex
  have hB : ∀ ξ, ‖W (realComplex ξ)‖ ≤ c * (1 + ‖ξ‖) ^ m := by
    intro ξ
    have h : imagPart (realComplex ξ) = 0 := by ext j; simp [imagPart]
    simpa [h, realComplex_norm] using hW (realComplex ξ)
  have hf : Integrable f := symbolIntegrable (W ∘ realComplex) hV c hc.le m hB (𝓕⁻ φ)
  apply Tendsto.congr' (f₁ := fun s : ℝ => ∫ ξ, (Real.exp (-(s ^ 2)⁻¹ * ‖ξ‖ ^ 2) : ℂ) • f ξ)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact (regularizedPairing hD c L hc m hW _ (by positivity) φ).symm
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖f ξ‖) ?_ ?_ hf.norm ?_
  · refine Eventually.of_forall fun s => ?_
    have ht : Continuous (fun ξ : RealSpace n => Real.exp (-(s ^ 2)⁻¹ * ‖ξ‖ ^ 2)) := by fun_prop
    exact ((Complex.continuous_ofReal.comp ht).smul
      (hV.clm_apply (𝓕⁻ φ).continuous)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun ξ => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))
  · refine Eventually.of_forall fun ξ => ?_
    have h : Tendsto (fun s : ℝ => (s ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
    have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((h.neg.mul_const (‖ξ‖ ^ 2)).rexp)
    simpa using h'.smul (tendsto_const_nhds (x := f ξ))

private theorem pairing_vanishes_offBall {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    {W : ComplexSpace n → H₀ →L[ℂ] H₁} (hD : Differentiable ℂ W)
    (c R : ℝ) (hc : 0 < c) (hR : 0 ≤ R) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp ((2 * Real.pi * R) * ‖imagPart z‖))
    (φ : 𝓢(RealSpace n, H₀)) (hφ : HasCompactSupport (φ : RealSpace n → H₀))
    (hoff : tsupport (φ : RealSpace n → H₀) ⊆ (Metric.closedBall 0 R)ᶜ) :
    (∫ ξ, W (realComplex ξ) ((𝓕⁻ φ) ξ)) = 0 := by
  by_cases he : (tsupport (φ : RealSpace n → H₀)).Nonempty
  swap
  · have hzero : φ = 0 := by
      ext x
      by_contra hx
      exact he ⟨x, subset_tsupport φ hx⟩
    simp [hzero]
  obtain ⟨x₀, hx₀, hmin⟩ := hφ.exists_isMinOn he continuous_norm.continuousOn
  have hmin' (x : RealSpace n) (hx : x ∈ tsupport (φ : RealSpace n → H₀)) : ‖x₀‖ ≤ ‖x‖ :=
    hmin hx
  have hx₀' : R < ‖x₀‖ := by simpa [Metric.mem_closedBall, not_le] using hoff hx₀
  let b := 2 * Real.pi
  let δ := b * (‖x₀‖ - R)
  have hb : 0 < b := by dsimp [b]; positivity
  have hδ : 0 < δ := mul_pos hb (sub_pos.mpr hx₀')
  obtain ⟨C, hC, hK⟩ := kernel_offBall_bound hD c (b * R) hc
    (mul_nonneg hb.le hR) m hW
  let q (s : ℝ) := C * s ^ (m + n) * Real.exp (-δ * s)
  have hq : Tendsto q atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m + n : ℕ) : ℝ) δ hδ
    have h' : Tendsto (fun s : ℝ => s ^ (m + n) * Real.exp (-δ * s)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using h
    simpa [q, mul_assoc] using h'.const_mul C
  have hlim := regularizedPairing_limit hD c (b * R) hc m hW φ
  have hlim₀ : Tendsto (fun s : ℝ => ∫ x, gaussianKernel W (s ^ 2)⁻¹ x (φ x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => q s * ∫ x : RealSpace n, ‖φ x‖) ?_
      (by simpa using hq.mul_const (∫ x : RealSpace n, ‖φ x‖))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    refine (norm_integral_le_of_norm_le (φ.integrable.norm.const_mul (q s)) ?_).trans_eq
      (integral_const_mul ..)
    refine Eventually.of_forall fun x => ?_
    by_cases hx : φ x = 0
    · simp only [hx, map_zero, norm_zero, mul_zero, le_refl]
    have hlarge : b * R + δ ≤ ‖b • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
      dsimp [δ]
      linarith [mul_le_mul_of_nonneg_left (hmin' x (subset_tsupport φ hx)) hb.le]
    exact (gaussianKernel W (s ^ 2)⁻¹ x).le_opNorm (φ x) |>.trans
      (mul_le_mul_of_nonneg_right (hK s hs δ hδ (b • x) hlarge) (norm_nonneg _))
  exact tendsto_nhds_unique hlim hlim₀

private theorem cutoffDistribution_support {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    {W : ComplexSpace n → H₀ →L[ℂ] H₁} (hD : Differentiable ℂ W)
    (c R : ℝ) (hc : 0 < c) (hR : 0 ≤ R) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp ((2 * Real.pi * R) * ‖imagPart z‖))
    (D : 𝓢(RealSpace n, H₀) →L[ℂ] H₁)
    (hDef : ∀ φ : 𝓢(RealSpace n, H₀), D φ = ∫ ξ, W (realComplex ξ) ((𝓕⁻ φ) ξ)) :
    (cutoffDistribution R hR D).supportedIn (Metric.closedBall 0 R) := by
  intro φ hφ
  change D (cutoffToSchwartz R hR φ) = 0
  rw [hDef]
  have hfun : (cutoffToSchwartz R hR φ : RealSpace n → H₀) =
      (fun x => ballCutoff R 1 x • (φ : RealSpace n → H₀) x) := rfl
  apply pairing_vanishes_offBall hD c R hc hR m hW
  · rw [hfun]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (cutoff_mul_tsupport R hR _)
  · rw [hfun]
    exact (tsupport_smul_subset_right (f := ballCutoff R 1) (g := (φ : RealSpace n → H₀))).trans hφ

private theorem phaseCLM_shifted {n : ℕ} (p ξ η : RealSpace n) :
    phaseCLM (shiftedEuclidean ξ η) p =
      phaseCLM (realComplex ξ) p + (inner ℝ p η : ℂ) := by
  simp only [phaseCLM_apply, shiftedEuclidean_apply, realComplex_apply, mul_add, Finset.sum_add_distrib]
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = -((p j : ℂ) * (η j : ℂ)) * (Complex.I * Complex.I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

private noncomputable def shiftedSymbol {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : ComplexSpace n → E) (t : ℝ) (η ξ : RealSpace n) : E :=
  Complex.exp (-(t : ℂ) * ∑ j, shiftedEuclidean ξ η j ^ 2) • W (shiftedEuclidean ξ η)

private theorem shiftedSymbol_integrable {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {W : ComplexSpace n → E}
    (hD : Differentiable ℂ W) (c L : ℝ) (hc : 0 < c) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp (L * ‖imagPart z‖))
    (t : ℝ) (ht : 0 < t) (η : RealSpace n) :
    Integrable (shiftedSymbol W t η) := by
  have h := integrable_shiftedKernel hD c L hc m hW t ht (0 : RealSpace n) η
  unfold shiftedSymbol
  simpa only [gaussianKernelIntegrand, map_zero, sub_zero, neg_mul] using h

private theorem shiftedSymbol_continuous {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {W : ComplexSpace n → E}
    (hD : Differentiable ℂ W) (t : ℝ) (η : RealSpace n) : Continuous (shiftedSymbol W t η) := by
  have h : Continuous (fun x => shiftedEuclidean x η) := continuous_realComplex.add_const _
  apply Continuous.smul _ (hD.continuous.comp h)
  apply Complex.continuous_exp.comp
  simp_rw [shiftedEuclidean_apply]
  fun_prop

private theorem shiftedSymbol_fourierInv {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {W : ComplexSpace n → E}
    (hD : Differentiable ℂ W) (c L : ℝ) (hc : 0 < c) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp (L * ‖imagPart z‖))
    (t : ℝ) (ht : 0 < t) (η p : RealSpace n) :
    𝓕⁻ (shiftedSymbol W t η) p =
      (Real.exp (inner ℝ ((2 * Real.pi) • p) η) : ℂ) • gaussianKernel W t p := by
  rw [Real.fourierInv_eq', gaussianKernel, gaussianKernel_shift hD c L hc m hW t ht _ η,
    ← integral_smul]
  congr with ξ
  rw [shiftedSymbol, gaussianKernelIntegrand, phaseCLM_shifted, phaseCLM_real]
  simp only [Complex.ofReal_exp, smul_smul, ← Complex.exp_add]
  rw [real_inner_comm ξ p]
  congr 2
  ring

private theorem integrable_exp_neg_euclidean {n : ℕ} (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : RealSpace n => Real.exp (-a * ‖x‖)) := by
  let b := a / (n + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : Integrable (fun x : ℝ => Real.exp (-b * |x|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · apply (integrableOn_exp_mul_Iic hb 0).congr_fun _ measurableSet_Iic
      intro x hx
      change Real.exp (b * x) = Real.exp (-b * |x|)
      rw [abs_of_nonpos (mem_Iic.mp hx)]
      congr 1
      ring
    · apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).congr_fun _ measurableSet_Ioi
      intro x hx
      change Real.exp (-b * x) = Real.exp (-b * |x|)
      rw [abs_of_pos (mem_Ioi.mp hx)]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  apply (Integrable.fintype_prod (f := fun (_ : Fin n) (x : ℝ) => Real.exp (-b * |x|))
    (fun _ => hb₁)).mono' (by fun_prop)
  filter_upwards with x
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum,
    ← Finset.mul_sum, Real.exp_le_exp]
  have hsum : (∑ i, |x i|) ≤ (n : ℝ) * ‖WithLp.toLp 2 x‖ := by
    calc
      _ ≤ ∑ _ : Fin n, ‖WithLp.toLp 2 x‖ := Finset.sum_le_sum fun j _ => by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) j
      _ = _ := by simp
  have hba : b * (n : ℝ) ≤ a := by
    dsimp [b]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h₀ := mul_le_mul_of_nonneg_left hsum hb.le
  have h₁ := mul_le_mul_of_nonneg_right hba (norm_nonneg (WithLp.toLp 2 x))
  nlinarith

private theorem gaussianKernel_weighted_tail {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {W : ComplexSpace n → E}
    (hD : Differentiable ℂ W) (c R : ℝ) (hc : 0 < c) (hR : 0 ≤ R) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp ((2 * Real.pi * R) * ‖imagPart z‖))
    (η : RealSpace n) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ → ℝ, Tendsto q atTop (𝓝 0) ∧ (∀ s ≥ 1, 0 ≤ q s) ∧
      ∀ᶠ s : ℝ in atTop, ∀ p : RealSpace n, R + ε ≤ ‖p‖ →
        ‖(Real.exp (inner ℝ ((2 * Real.pi) • p) η) : ℂ) • gaussianKernel W (s ^ 2)⁻¹ p‖ ≤
          q s * Real.exp (-(2 * Real.pi) * ‖p‖) := by
  let b := 2 * Real.pi
  let L := b * R
  let δ := b * ε
  let A := ‖η‖ + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hδ : 0 < δ := mul_pos hb hε
  obtain ⟨C, hC, hK⟩ := kernel_offBall_bound hD c L hc (mul_nonneg hb.le hR) m hW
  let q (s : ℝ) := (C * Real.exp (A * (L + δ))) * s ^ (m + n) * Real.exp (-δ * s)
  refine ⟨q, ?_, fun s hs => by dsimp [q]; positivity, ?_⟩
  · have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m + n : ℕ) : ℝ) δ hδ
    have h' : Tendsto (fun s : ℝ => s ^ (m + n) * Real.exp (-δ * s)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using h
    simpa [q, mul_assoc] using h'.const_mul (C * Real.exp (A * (L + δ)))
  filter_upwards [eventually_ge_atTop A] with s hs p hp
  have hs₁ : 1 ≤ s := by dsimp [A] at hs; linarith [norm_nonneg η]
  have hp' : L + δ ≤ ‖b • p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    dsimp [L, δ]
    nlinarith [mul_le_mul_of_nonneg_left hp hb.le]
  have hK' := hK s hs₁ (‖b • p‖ - L) (by linarith) (b • p) (by linarith)
  have he : inner ℝ (b • p) η - (‖b • p‖ - L) * s ≤
      A * (L + δ) - δ * s - b * ‖p‖ := by
    have hinner := real_inner_le_norm (b • p) η
    have hn : ‖b • p‖ = b * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    have hpos := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hs)
    dsimp [A] at hpos ⊢
    nlinarith
  change ‖(Real.exp (inner ℝ (b • p) η) : ℂ) • gaussianKernel W (s ^ 2)⁻¹ p‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hK' (Real.exp_nonneg _)).trans ?_
  calc
    _ = (C * s ^ (m + n)) * Real.exp (inner ℝ (b • p) η - (‖b • p‖ - L) * s) := by
      simp only [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ (C * s ^ (m + n)) * Real.exp (A * (L + δ) - δ * s - b * ‖p‖) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = _ := by dsimp [q, b]; simp only [sub_eq_add_neg, Real.exp_add]; ring

private theorem cutoff_one_on_larger_ball {n : ℕ} (R : ℝ) (hR : 0 ≤ R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : RealSpace n, ‖x‖ ≤ R + ε → ballCutoff R 1 x = 1 := by
  let S := Real.sqrt (R ^ 2 + 1)
  have hS : S ^ 2 = R ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hRS : R < S := by
    by_contra! h
    have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) hR).mpr h
    linarith
  refine ⟨S - R, sub_pos.mpr hRS, fun x hx => ?_⟩
  apply Real.smoothTransition.one_of_one_le
  have hh : ‖x‖ ^ 2 ≤ S ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr (by linarith)
  norm_num
  linarith

private theorem shiftedEuclidean_decompose {n : ℕ} (z : ComplexSpace n) :
    shiftedEuclidean (WithLp.toLp 2 fun j => (z j).re) (imagPart z) = z := by
  ext j
  rw [shiftedEuclidean_apply]
  exact Complex.re_add_im (z j)

private theorem cutoffDistribution_recovers {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    {W : ComplexSpace n → H₀ →L[ℂ] H₁} (hD : Differentiable ℂ W)
    (c R : ℝ) (hc : 0 < c) (hR : 0 ≤ R) (m : ℕ)
    (hW : ∀ z, ‖W z‖ ≤ c * (1 + ‖z‖) ^ m * Real.exp ((2 * Real.pi * R) * ‖imagPart z‖))
    (D : 𝓢(RealSpace n, H₀) →L[ℂ] H₁)
    (hDef : ∀ φ : 𝓢(RealSpace n, H₀), D φ = ∫ ξ, W (realComplex ξ) ((𝓕⁻ φ) ξ))
    (z : ComplexSpace n) (v : H₀) :
    W z v = (cutoffDistribution R hR D).toLinearMap
      (fourierLaplaceTest ((2 * Real.pi : ℝ) • z) v) := by
  let b := 2 * Real.pi
  let L := b * R
  have hb : 0 < b := by dsimp [b]; positivity
  let η := imagPart z
  let w : RealSpace n := WithLp.toLp 2 fun j => (z j).re
  have hz : shiftedEuclidean w η = z := shiftedEuclidean_decompose z
  let θ := fourierLaplaceTest (b • z) v
  let φ := cutoffToSchwartz R hR θ
  change W z v = D φ
  let G (s : ℝ) := shiftedSymbol W (s ^ 2)⁻¹ η
  let F (s : ℝ) := fun p : RealSpace n => (Real.exp (inner ℝ (b • p) η) : ℂ) •
    gaussianKernel W (s ^ 2)⁻¹ p
  let e (p : RealSpace n) := Complex.exp (phaseCLM (realComplex w) (b • p))
  have he (p : RealSpace n) : ‖e p‖ = 1 := by
    dsimp [e, b]
    rw [phaseCLM_real, Complex.norm_exp]
    simp [Complex.mul_re]
  have hθ (p : RealSpace n) : (θ : RealSpace n → H₀) p =
      e p • ((Real.exp (inner ℝ (b • p) η) : ℂ) • v) := by
    change Complex.exp (-Complex.I * ∑ j, (p j : ℂ) * (b • z) j) • v = _
    have hscale : (-Complex.I * ∑ j, (p j : ℂ) * (b • z) j) = phaseCLM z (b • p) := by
      rw [phaseCLM_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [hscale, ← hz, phaseCLM_shifted, Complex.exp_add, mul_smul, Complex.ofReal_exp]
  obtain ⟨ε, hε, hχ⟩ := cutoff_one_on_larger_ball (n := n) R hR
  obtain ⟨q, hq, hq₀, htail⟩ := gaussianKernel_weighted_tail hD c R hc hR m hW η ε hε
  -- The exponential weight converts the kernel to the inverse transform on the shifted slice.
  have hF (s : ℝ) (hs : 1 ≤ s) : 𝓕⁻ (G s) = F s := by
    funext p
    exact shiftedSymbol_fourierInv hD c L hc m hW _ (by positivity) η p
  have hG (s : ℝ) (hs : 1 ≤ s) : Integrable (G s) :=
    shiftedSymbol_integrable hD c L hc m hW _ (by positivity) η
  have hcont (s : ℝ) (hs : 1 ≤ s) : Continuous (F s) := by
    rw [← hF s hs]
    rw [show 𝓕⁻ (G s) = (fun p => 𝓕 (G s) (-p)) from
      funext (Real.fourierInv_eq_fourier_neg (G s))]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hG s hs)).comp continuous_neg
  have hmajor := integrable_exp_neg_euclidean (n := n) b hb
  have hFi : ∀ᶠ s : ℝ in atTop, Integrable (F s) := by
    filter_upwards [htail, eventually_ge_atTop (1 : ℝ)] with s ht hs
    let K : Set (RealSpace n) := Metric.closedBall 0 (R + ε)
    rw [← integrableOn_univ, ← union_compl_self K, integrableOn_union]
    refine ⟨(hcont s hs).continuousOn.integrableOn_compact (isCompact_closedBall _ _), ?_⟩
    apply (hmajor.const_mul (q s)).integrableOn.mono' (hcont s hs).aestronglyMeasurable
    have hK : MeasurableSet K := measurableSet_closedBall
    apply (ae_restrict_iff' hK.compl).mpr
    exact Eventually.of_forall fun p hp => ht p (by
      have hh : ¬ ‖p‖ ≤ R + ε := by simpa [K, Metric.mem_closedBall] using hp
      exact (not_le.mp hh).le)
  have heCont : Continuous e := by
    have hbCont : Continuous (fun p : RealSpace n => b • p) := continuous_id.const_smul b
    exact Complex.continuous_exp.comp ((phaseCLM (realComplex w)).continuous.comp hbCont)
  have hIntegrand (s : ℝ) (hi : Integrable (F s)) :
      Integrable (fun p => e p • F s p) :=
    hi.bdd_smul 1 heCont.aestronglyMeasurable (Eventually.of_forall fun p => (he p).le)
  let M (s : ℝ) := ∫ p, e p • F s p v
  -- Invert the shifted symbol at the real part of the original frequency.
  have hM : M =ᶠ[atTop] fun s => G s w v := by
    filter_upwards [hFi, eventually_ge_atTop (1 : ℝ)] with s hi hs
    have hGi : Integrable (𝓕⁻ (G s)) := by rw [hF s hs]; exact hi
    have hGf : Integrable (𝓕 (G s)) := by
      have h := (Measure.measurePreserving_neg (volume : Measure (RealSpace n))).integrable_comp_of_integrable hGi
      simpa only [Function.comp_def, Real.fourierInv_eq_fourier_neg, neg_neg] using h
    have hInv : 𝓕 (F s) w = G s w := by
      rw [← hF s hs]
      exact (hG s hs).fourier_fourierInv_eq hGf
        (shiftedSymbol_continuous hD (s ^ 2)⁻¹ η).continuousAt
    rw [← hInv, Real.fourier_eq']
    have heq (p : RealSpace n) :
        Complex.exp ((↑(-2 * Real.pi * inner ℝ p w) : ℂ) * Complex.I) = e p := by
      dsimp [e, b]
      rw [phaseCLM_real]
      push_cast
      ring_nf
    simp_rw [heq]
    rw [ContinuousLinearMap.integral_apply (hIntegrand s hi)]
    rfl
  have hMlim : Tendsto M atTop (𝓝 (W z v)) := by
    apply Tendsto.congr' hM.symm
    have h : Tendsto (fun s : ℝ => (s ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
    have h₀ : Continuous (fun t : ℝ => shiftedSymbol W t η w v) := by
      simp only [shiftedSymbol, ContinuousLinearMap.smul_apply]
      fun_prop
    simpa [G, shiftedSymbol, hz, Function.comp_def] using h₀.continuousAt.tendsto.comp h
  have hlim := regularizedPairing_limit hD c L hc m hW φ
  rw [← hDef] at hlim
  -- The cutoff changes the integral only where the weighted tail estimate applies.
  have hdiff : Tendsto (fun s : ℝ => M s - (∫ p, gaussianKernel W (s ^ 2)⁻¹ p (φ p)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => q s * (‖v‖ * ∫ p : RealSpace n, Real.exp (-b * ‖p‖))) ?_
      (by simpa using hq.mul_const (‖v‖ * ∫ p : RealSpace n, Real.exp (-b * ‖p‖)))
    filter_upwards [hFi, htail, eventually_ge_atTop (1 : ℝ)] with s hi ht hs
    have hA : Integrable (fun p => e p • F s p v) :=
      (ContinuousLinearMap.apply ℂ H₁ v).integrable_comp (hIntegrand s hi)
    have hEq (p : RealSpace n) :
        gaussianKernel W (s ^ 2)⁻¹ p (φ p) = ballCutoff R 1 p • (e p • F s p v) := by
      rw [show φ p = _ from cutoffToSchwartz_apply R hR θ p, hθ,
        LinearMapClass.map_smul_of_tower, map_smul, map_smul]
      rfl
    have hχ₀ (p : RealSpace n) : 0 ≤ ballCutoff R 1 p := Real.smoothTransition.nonneg _
    have hχ₁ (p : RealSpace n) : ballCutoff R 1 p ≤ 1 := Real.smoothTransition.le_one _
    have hB : Integrable (fun p => gaussianKernel W (s ^ 2)⁻¹ p (φ p)) := by
      simp_rw [hEq]
      exact Integrable.bdd_smul (𝕜 := ℝ) (φ := ballCutoff R 1) hA 1
        (ballCutoff_smooth R 1).continuous.aestronglyMeasurable
        (Eventually.of_forall fun p => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hχ₀ p)] using hχ₁ p)
    rw [show M s = _ by rfl, ← integral_sub hA hB]
    refine (norm_integral_le_of_norm_le (hmajor.const_mul (q s * ‖v‖)) ?_).trans_eq ?_
    · apply Eventually.of_forall
      intro p
      change ‖e p • F s p v - gaussianKernel W (s ^ 2)⁻¹ p (φ p)‖ ≤ _
      have hSub : e p • F s p v - ballCutoff R 1 p • (e p • F s p v) =
          (1 - ballCutoff R 1 p) • (e p • F s p v) := by rw [sub_smul, one_smul]
      rw [hEq, hSub]
      by_cases hp : ‖p‖ ≤ R + ε
      · rw [hχ p hp, sub_self, zero_smul, norm_zero]
        have := hq₀ s hs
        positivity
      · rw [norm_smul, norm_smul, he, one_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ₁ p))]
        calc
          _ ≤ ‖F s p v‖ := mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχ₀ p])
          _ ≤ ‖F s p‖ * ‖v‖ := (F s p).le_opNorm v
          _ ≤ (q s * Real.exp (-b * ‖p‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ht p (le_of_not_ge hp)) (norm_nonneg _)
          _ = _ := by ring
    · rw [integral_const_mul]
      ring
  exact sub_eq_zero.mp (tendsto_nhds_unique (hMlim.sub hlim) hdiff)

theorem OMA.solution : type_of% @OMA.S_mo_266458.main := by
  intro n H₀ H₁ _ _ _ _ _ _ R hR U hU
  constructor
  · rintro ⟨u, hu, heq⟩
    exact distribution_growth R hR U u hu heq
  · rintro ⟨c, N, hc, hN, hUbound⟩
    let b := 2 * Real.pi
    have hb : 0 < b := by dsimp [b]; positivity
    let m := ⌈N⌉₊
    let C := c * (1 + b) ^ m
    have hC : 0 < C := by dsimp [C]; positivity
    let W (z : ComplexSpace n) := U (b • z)
    have hD : Differentiable ℂ W := by
      have hdiff : Differentiable ℂ U := fun z =>
        (hU z (mem_univ z)).differentiableAt
      let S := (b : ℂ) • ContinuousLinearMap.id ℂ (ComplexSpace n)
      change Differentiable ℂ (fun z => U (b • z))
      simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact hdiff.comp S.differentiable
    have hImag (z : ComplexSpace n) : imagPart (b • z) = b • imagPart z := by
      ext j
      change (((b : ℝ) • z j) : ℂ).im = b * (z j).im
      simp [Complex.real_smul, Complex.mul_im]
    have hW (z : ComplexSpace n) :
        ‖W z‖ ≤ C * (1 + ‖z‖) ^ m * Real.exp ((2 * Real.pi * R) * ‖imagPart z‖) := by
      have hn (x : ComplexSpace n) : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      have hpow := Real.rpow_le_rpow_of_exponent_le (hn (b • z)) (Nat.le_ceil N)
      rw [Real.rpow_natCast] at hpow
      have hz : 1 + ‖b • z‖ ≤ (1 + b) * (1 + ‖z‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
        nlinarith [norm_nonneg z]
      have hpower := hpow.trans (pow_le_pow_left₀ (by positivity) hz m)
      rw [mul_pow] at hpower
      have hExp : Real.exp (R * ‖imagPart (b • z)‖) =
          Real.exp ((2 * Real.pi * R) * ‖imagPart z‖) := by
        rw [hImag, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
        change Real.exp (R * (b * ‖imagPart z‖)) = Real.exp (b * R * ‖imagPart z‖)
        congr 1
        ring
      refine (hUbound (b • z)).trans ?_
      rw [hExp]
      dsimp only [C]
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpower hc.le)
        (Real.exp_nonneg ((2 * Real.pi * R) * ‖imagPart z‖)))
    have hWB (ξ : RealSpace n) : ‖W (realComplex ξ)‖ ≤ C * (1 + ‖ξ‖) ^ m := by
      have hi : imagPart (realComplex ξ) = 0 := by ext j; simp [imagPart]
      simpa [hi, realComplex_norm] using hW (realComplex ξ)
    let D := inverseFunctional (W ∘ realComplex) (hD.continuous.comp continuous_realComplex)
      C hC.le m hWB
    have hDef (φ : 𝓢(RealSpace n, H₀)) :
        D φ = ∫ ξ, W (realComplex ξ) ((𝓕⁻ φ) ξ) := by
      rfl
    refine ⟨cutoffDistribution R hR D, cutoffDistribution_support hD C R hC hR m hW D hDef, ?_⟩
    intro ζ v
    have he : b • (b⁻¹ • ζ) = ζ := by rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    have h := cutoffDistribution_recovers hD C R hC hR m hW D hDef (b⁻¹ • ζ) v
    simpa only [W, ← show b = 2 * Real.pi by rfl, he] using h
