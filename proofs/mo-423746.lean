import OMAStatements.S_mo_423746

/-
Crux.

For every d : ℕ, every M : Type* with TopologicalSpace, T2Space,
SecondCountableTopology, CompactSpace, ChartedSpace (Model d), IsManifold
(𝓘(ℝ, Model d)) ∞, MeasurableSpace and BorelSpace instances, every finite
measure μ on M, every g : SmoothMetric d M with IsRiemannianVolume g μ,
every p : M × M, every z : Model d × Model d, every r R : ℝ with 0 < r < R
and closedBall z R contained in the target of the product extended chart at p,
every m : ℕ, and every θ : ℝ with 0 < θ < 1, there exist k : ℕ and C : ℝ
with m ≤ k and 0 < C such that the following holds.

For every smooth F : C(M × M, ℝ), every T : ComplexL2 μ →L[ℂ] ComplexL2 μ
with HasIntegralKernel μ T F, and every H : ℝ satisfying
  ∀ w ∈ closedBall z R, ‖iteratedFDeriv ℝ k (kernelChart p F) w‖ ≤ H,
we have
  ∀ w ∈ closedBall z r, ‖iteratedFDeriv ℝ m (kernelChart p F) w‖ ≤
    C * ‖T‖ ^ θ * (max ‖T‖ H) ^ (1 - θ).

Normalize the Taylor coefficients in their finite-dimensional space.
A ball where the Taylor polynomial has fixed sign gives a lower bound
through two indicator functions and the chart volume densities.
Taylor's theorem and the choice (k-m)/(k+d) ≥ θ give the estimate.
-/

open MeasureTheory OMA.S_mo_423746
open scoped Manifold ContDiff ENNReal InnerProductSpace Topology
open Filter Set

noncomputable section

local instance {A : Type*} [CStarAlgebra A] :
    ContinuousFunctionalCalculus ℂ A IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus

section Spectral

local instance (priority := 2000) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : Algebra ℝ (E →L[ℂ] E) :=
  Algebra.complexToReal

local instance (priority := 2000) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : SMul ℝ (E →L[ℂ] E) :=
  (Algebra.complexToReal (A := E →L[ℂ] E)).toSMul

private def realCfc {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (f : ℝ → ℝ) (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) : ComplexL2 μ →L[ℂ] ComplexL2 μ :=
  letI : ContinuousFunctionalCalculus ℝ (ComplexL2 μ →L[ℂ] ComplexL2 μ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  cfc f A

private theorem rpow_mul_cutoff {t ε s : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (hs : 0 < s)
    (hs₂ : s ≤ 2) :
    0 ≤ t ^ s - t * (max t ε) ^ (s - 2) * t ∧
      t ^ s - t * (max t ε) ^ (s - 2) * t ≤ ε ^ s := by
  have combine {x : ℝ} (hx : 0 ≤ x) :
      x * x ^ (s - 2) * x = x ^ s := by
    rcases hx.eq_or_lt with rfl | hx
    · simp [Real.zero_rpow hs.ne']
    rw [mul_comm x (x ^ (s - 2)), mul_assoc, ← sq, ← Real.rpow_two,
      ← Real.rpow_add hx]
    ring_nf
  rcases le_total ε t with h | h
  · rw [max_eq_left h, combine ht, sub_self]
    exact ⟨le_rfl, Real.rpow_nonneg hε.le _⟩
  rw [max_eq_right h]
  have hb : t * ε ^ (s - 2) * t ≤ t ^ s := by
    have hq : 0 ≤ 2 - s := sub_nonneg.mpr hs₂
    have hpow := Real.rpow_le_rpow ht h hq
    have hp := Real.rpow_pos_of_pos hε (2 - s)
    rw [show s - 2 = -(2 - s) by ring, Real.rpow_neg hε.le]
    calc
      t * (ε ^ (2 - s))⁻¹ * t = (t ^ (2 : ℝ)) / ε ^ (2 - s) := by
        rw [Real.rpow_two]
        ring
      _ ≤ t ^ s := (div_le_iff₀ hp).mpr (by
        calc
          t ^ (2 : ℝ) = t ^ s * t ^ (2 - s) := by
            rw [← Real.rpow_add_of_nonneg ht hs.le hq, show s + (2 - s) = 2 by ring]
          _ ≤ t ^ s * ε ^ (2 - s) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht _))
  exact ⟨sub_nonneg.mpr hb,
    (sub_le_self _ (mul_nonneg (mul_nonneg ht (Real.rpow_nonneg hε.le _)) ht)).trans
      (Real.rpow_le_rpow ht h hs.le)⟩

private def cutoff {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) (s ε : ℝ) :
    ComplexL2 μ →L[ℂ] ComplexL2 μ :=
  realCfc (fun t : ℝ ↦ (max t ε) ^ (s - 2)) A

private theorem cutoff_norm {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) {s ε : ℝ} (hs : s ≤ 2) (hε : 0 < ε) :
    ‖cutoff A s ε‖ ≤ ε ^ (s - 2) := by
  letI : ContinuousFunctionalCalculus ℝ (ComplexL2 μ →L[ℂ] ComplexL2 μ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  letI : IsometricContinuousFunctionalCalculus ℝ (ComplexL2 μ →L[ℂ] ComplexL2 μ) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
  unfold cutoff realCfc
  apply norm_cfc_le (Real.rpow_nonneg hε.le _)
  intro t _
  have h := hε.le.trans (le_max_right t ε)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h _)]
  exact Real.rpow_le_rpow_of_nonpos hε (le_max_right t ε) (sub_nonpos.mpr hs)

private theorem cutoff_error {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) (hA : 0 ≤ A) {s ε : ℝ}
    (hs : 0 < s) (hs₂ : s ≤ 2) (hε : 0 < ε) :
    ‖realCfc (fun t : ℝ ↦ t ^ s) A - A * cutoff A s ε * A‖ ≤ ε ^ s := by
  letI : ContinuousFunctionalCalculus ℝ (ComplexL2 μ →L[ℂ] ComplexL2 μ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  letI : IsometricContinuousFunctionalCalculus ℝ (ComplexL2 μ →L[ℂ] ComplexL2 μ) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
  have ha := hA.isSelfAdjoint
  let b : ℝ → ℝ := fun t ↦ (max t ε) ^ (s - 2)
  have hb : Continuous b := continuous_iff_continuousAt.mpr fun t ↦
    have hc : Continuous (fun u : ℝ ↦ max u ε) := continuous_id.max continuous_const
    (Real.continuousAt_rpow_const (max t ε) (s - 2) (.inl (ne_of_gt
      (hε.trans_le (le_max_right t ε))))).comp_of_eq hc.continuousAt rfl
  have hf := Real.continuous_rpow_const hs.le
  have hi : Continuous (fun t : ℝ ↦ t) := continuous_id
  change ‖cfc (fun t : ℝ ↦ t ^ s) A - A * cfc b A * A‖ ≤ ε ^ s
  have hprod : cfc (fun t : ℝ ↦ t * b t * t) A = A * cfc b A * A := by
    rw [cfc_mul (fun t ↦ t * b t) (fun t ↦ t) A (hi.mul hb).continuousOn hi.continuousOn,
      cfc_mul (fun t ↦ t) b A hi.continuousOn hb.continuousOn, cfc_id' ℝ A ha]
  rw [← hprod, ← cfc_sub (fun t ↦ t ^ s) (fun t ↦ t * b t * t) A
    hf.continuousOn ((hi.mul hb).mul hi).continuousOn]
  apply norm_cfc_le (Real.rpow_nonneg hε.le _)
  intro t ht
  have hnonneg := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) A ha).mp hA t ht
  obtain ⟨he, he'⟩ := rpow_mul_cutoff hnonneg hε hs hs₂
  rwa [Real.norm_of_nonneg he]

private theorem functionalRoot_eq_cfc {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) (hA : 0 ≤ A) (n : ℕ) :
    functionalRoot A n = realCfc (fun t : ℝ ↦ t ^ (1 / (n : ℝ))) A := by
  unfold realCfc
  symm
  exact cfc_real_eq_complex _ hA.isSelfAdjoint

private def conjLp {M : Type*} [MeasurableSpace M] (μ : Measure M) :
    ComplexL2 μ →L[ℝ] ComplexL2 μ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 μ

private theorem coe_conjLp {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (f : ComplexL2 μ) : (conjLp μ f : M → ℂ) =ᵐ[μ] fun x ↦ star (f x) :=
  ContinuousLinearMap.coeFn_compLpL _ _

private def realOperators {M : Type*} [MeasurableSpace M] (μ : Measure M) :
    StarSubalgebra ℝ (ComplexL2 μ →L[ℂ] ComplexL2 μ) where
  carrier := {T | (∀ f, conjLp μ f = f → conjLp μ (T f) = T f) ∧
    (∀ f, conjLp μ f = f → conjLp μ ((star T) f) = (star T) f)}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  one_mem' := ⟨fun _ h ↦ h, fun _ h ↦ by simpa using h⟩
  add_mem' := by
    rintro S T ⟨hS, hSa⟩ ⟨hT, hTa⟩
    exact ⟨fun f hf ↦ by simp [hS f hf, hT f hf],
      fun f hf ↦ by simp [hSa f hf, hTa f hf]⟩
  mul_mem' := by
    rintro S T ⟨hS, hSa⟩ ⟨hT, hTa⟩
    exact ⟨fun f hf ↦ hS _ (hT f hf),
      fun f hf ↦ by
        rw [star_mul]
        exact hTa _ (hSa f hf)⟩
  algebraMap_mem' := by
    intro r
    constructor
    · intro f hf
      change conjLp μ (r • f) = r • f
      rw [map_smul, hf]
    · intro f hf
      rw [← algebraMap_star_comm, star_trivial]
      change conjLp μ (r • f) = r • f
      rw [map_smul, hf]
  star_mem' := by
    rintro T ⟨hT, hTa⟩
    exact ⟨hTa, by simpa using hT⟩

private theorem realOperators_closed {M : Type*} [MeasurableSpace M] (μ : Measure M) :
    IsClosed (realOperators μ : Set (ComplexL2 μ →L[ℂ] ComplexL2 μ)) := by
  change IsClosed ({T : ComplexL2 μ →L[ℂ] ComplexL2 μ | (∀ f, conjLp μ f = f → conjLp μ (T f) = T f) ∧
    (∀ f, conjLp μ f = f → conjLp μ ((star T) f) = (star T) f)} : Set _)
  have h : ∀ f : ComplexL2 μ,
      IsClosed {T : ComplexL2 μ →L[ℂ] ComplexL2 μ | conjLp μ (T f) = T f} := by
    intro f
    exact isClosed_eq ((conjLp μ).continuous.comp (ContinuousLinearMap.apply ℂ _ f).continuous)
      (ContinuousLinearMap.apply ℂ _ f).continuous
  rw [show ({T : ComplexL2 μ →L[ℂ] ComplexL2 μ | (∀ f, conjLp μ f = f → conjLp μ (T f) = T f) ∧
    (∀ f, conjLp μ f = f → conjLp μ ((star T) f) = (star T) f)} : Set _) =
    (⋂ f, ⋂ (_ : conjLp μ f = f), {T | conjLp μ (T f) = T f}) ∩
      (⋂ f, ⋂ (_ : conjLp μ f = f), star ⁻¹' {T | conjLp μ (T f) = T f}) by
        ext; simp]
  exact (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦ h f).inter
    (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦ (h f).preimage continuous_star)

private theorem conj_integral_real {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (F : M → ℝ) (f : ComplexL2 μ) (hf : conjLp μ f = f) :
    star (∫ y, (F y : ℂ) * f y ∂μ) = ∫ y, (F y : ℂ) * f y ∂μ := by
  have hre := coe_conjLp f
  rw [hf] at hre
  change Complex.conjCLE (∫ y, (F y : ℂ) * f y ∂μ) = _
  rw [← Complex.conjCLE.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards [hre] with y hy
  change star ((F y : ℂ) * f y) = _
  rw [star_mul, ← hy]
  change f y * (starRingEnd ℂ) (F y : ℂ) = _
  rw [Complex.conj_ofReal, mul_comm]

private theorem kernel_mem_realOperators {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {K : M × M → ℝ} {A : ComplexL2 μ →L[ℂ] ComplexL2 μ}
    (hAk : HasIntegralKernel μ A K) (hA : IsSelfAdjoint A) :
    A ∈ realOperators μ := by
  have h : ∀ f, conjLp μ f = f → conjLp μ (A f) = A f := by
    intro f hf
    apply Lp.ext
    filter_upwards [coe_conjLp (A f), hAk f] with x hx hx'
    rw [hx, hx']
    exact conj_integral_real (fun y ↦ K (x, y)) f hf
  exact ⟨h, by simpa only [hA.star_eq] using h⟩

section KernelRows

variable {M : Type*} [TopologicalSpace M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]

private def row (K : C(M × M, ℝ)) (x : M) : ComplexL2 μ :=
  ContinuousMap.toLp 2 μ ℂ
    ⟨fun y ↦ (K (x, y) : ℂ), Complex.continuous_ofReal.comp
      (K.continuous.comp (continuous_const.prodMk continuous_id))⟩

private theorem row_ae (K : C(M × M, ℝ)) (x : M) :
    (row μ K x : M → ℂ) =ᵐ[μ] fun y ↦ (K (x, y) : ℂ) :=
  ContinuousMap.coeFn_toLp μ _

private theorem row_continuous (K : C(M × M, ℝ)) : Continuous (row μ K) :=
  (ContinuousMap.toLp 2 μ ℂ).continuous.comp <|
    ContinuousMap.continuous_of_continuous_uncurry _
      (Complex.continuous_ofReal.comp K.continuous)

private theorem row_fixed (K : C(M × M, ℝ)) (x : M) :
    conjLp μ (row μ K x) = row μ K x := by
  apply Lp.ext
  filter_upwards [coe_conjLp (row μ K x), row_ae μ K x] with y hy hy'
  rw [hy, hy']
  exact Complex.conj_ofReal _

private theorem inner_row (K : C(M × M, ℝ)) (x : M) (f : ComplexL2 μ) :
    ⟪row μ K x, f⟫_ℂ = ∫ y, (K (x, y) : ℂ) * f y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [row_ae μ K x] with y hy
  rw [hy, RCLike.inner_apply]
  simp [mul_comm]

private def sandwichKernel (K : C(M × M, ℝ)) (B : ComplexL2 μ →L[ℂ] ComplexL2 μ) :
    C(M × M, ℝ) :=
  ⟨fun p ↦ (⟪row μ K p.1, B (row μ K p.2)⟫_ℂ).re,
    Complex.continuous_re.comp (((row_continuous μ K).comp continuous_fst).inner
      (B.continuous.comp ((row_continuous μ K).comp continuous_snd)))⟩

private theorem sandwichKernel_cast (K : C(M × M, ℝ)) {B : ComplexL2 μ →L[ℂ] ComplexL2 μ}
    (hB : B ∈ realOperators μ) (x y : M) :
    (sandwichKernel μ K B (x, y) : ℂ) = ⟪row μ K x, B (row μ K y)⟫_ℂ := by
  change ((⟪row μ K x, B (row μ K y)⟫_ℂ).re : ℂ) = _
  apply Complex.conj_eq_iff_re.mp
  rw [inner_row]
  exact conj_integral_real _ _ (hB.1 _ (row_fixed μ K y))

private theorem hasIntegralKernel_sandwich (K : C(M × M, ℝ))
    {A B : ComplexL2 μ →L[ℂ] ComplexL2 μ} (hA : IsSelfAdjoint A)
    (hAk : HasIntegralKernel μ A K) (hB : B ∈ realOperators μ) :
    HasIntegralKernel μ (A * B * A) (sandwichKernel μ K B) := by
  intro f
  filter_upwards [hAk (B (A f))] with x hx
  change A (B (A f)) x = _ at hx ⊢
  rw [hx, ← inner_row μ K, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint A,
    hA.star_eq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hAk (ContinuousLinearMap.adjoint B (row μ K x))] with y hy
  rw [hy, ← inner_row μ K, RCLike.inner_apply, sandwichKernel_cast μ K hB,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  simp [mul_comm]

end KernelRows
section KernelLimits

variable {M : Type*} [TopologicalSpace M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]

private def kernelEval (K : C(M × M, ℝ)) (f : ComplexL2 μ) : C(M, ℂ) :=
  ⟨fun x ↦ ⟪row μ K x, f⟫_ℂ, (row_continuous μ K).inner continuous_const⟩

private theorem row_sub (K L : C(M × M, ℝ)) (x : M) :
    row μ (K - L) x = row μ K x - row μ L x := by
  apply Lp.ext
  filter_upwards [row_ae μ (K - L) x, row_ae μ K x, row_ae μ L x,
    Lp.coeFn_sub (row μ K x) (row μ L x)] with y hy hK hL hsub
  rw [hy, hsub]
  change ((K - L) (x, y) : ℂ) = row μ K x y - row μ L x y
  rw [hK, hL]
  simp

private theorem kernelEval_sub (K L : C(M × M, ℝ)) (f : ComplexL2 μ) :
    kernelEval μ (K - L) f = kernelEval μ K f - kernelEval μ L f := by
  ext x
  change ⟪row μ (K - L) x, f⟫_ℂ = ⟪row μ K x, f⟫_ℂ - ⟪row μ L x, f⟫_ℂ
  rw [row_sub, inner_sub_left]

private theorem kernelEval_norm_le (K : C(M × M, ℝ)) (f : ComplexL2 μ) :
    ‖kernelEval μ K f‖ ≤ (‖(ContinuousMap.toLp 2 μ ℂ : C(M, ℂ) →L[ℂ] ComplexL2 μ)‖ *
      ‖K‖) * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖⟪row μ K x, f⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold row
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (ContinuousMap.norm_le _ (norm_nonneg K)).mpr
  intro y
  change ‖(K (x, y) : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact ContinuousMap.norm_coe_le_norm _ _

private theorem hasIntegralKernel_iff (A : ComplexL2 μ →L[ℂ] ComplexL2 μ)
    (K : C(M × M, ℝ)) :
    HasIntegralKernel μ A K ↔ ∀ f, A f = ContinuousMap.toLp 2 μ ℂ (kernelEval μ K f) := by
  constructor
  · intro h f
    apply Lp.ext
    filter_upwards [h f, ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (kernelEval μ K f)] with x hx hx'
    change A f x = (ContinuousMap.toLp 2 μ ℂ (kernelEval μ K f)) x
    rw [hx, hx']
    exact (inner_row μ K x f).symm
  · intro h f
    rw [h f]
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (kernelEval μ K f)] with x hx
    change (ContinuousMap.toLp 2 μ ℂ (kernelEval μ K f)) x = _
    rw [hx]
    exact inner_row μ K x f

private theorem hasIntegralKernel_limit
    (A : ℕ → ComplexL2 μ →L[ℂ] ComplexL2 μ) (K : ℕ → C(M × M, ℝ))
    (S : ComplexL2 μ →L[ℂ] ComplexL2 μ) (L : C(M × M, ℝ))
    (hA : Tendsto A atTop (𝓝 S)) (hL : Tendsto K atTop (𝓝 L))
    (hK : ∀ j, HasIntegralKernel μ (A j) (K j)) :
    HasIntegralKernel μ S L := by
  apply (hasIntegralKernel_iff μ S L).mpr
  intro f
  have ha := ((ContinuousLinearMap.apply ℂ (ComplexL2 μ) f).continuous.tendsto S).comp hA
  have hl : Tendsto (fun j ↦ kernelEval μ (K j) f) atTop (𝓝 (kernelEval μ L f)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hd := tendsto_iff_norm_sub_tendsto_zero.mp hL
    have hu := (hd.const_mul ‖(ContinuousMap.toLp 2 μ ℂ : C(M, ℂ) →L[ℂ] ComplexL2 μ)‖).mul_const ‖f‖
    rw [mul_zero, zero_mul] at hu
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hu
    rw [← kernelEval_sub]
    exact kernelEval_norm_le μ (K j - L) f
  have hl' := ((ContinuousMap.toLp 2 μ ℂ).continuous.tendsto _).comp hl
  exact tendsto_nhds_unique ha (hl'.congr' (Eventually.of_forall fun j ↦
    ((hasIntegralKernel_iff μ (A j) (K j)).mp (hK j) f).symm))

end KernelLimits

private def cutoffSeq {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) (s : ℝ) (j : ℕ) :
    ComplexL2 μ →L[ℂ] ComplexL2 μ :=
  cutoff A s ((1 / 2 : ℝ) ^ j)

private theorem cutoffSeq_mem {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {A : ComplexL2 μ →L[ℂ] ComplexL2 μ} (hA : A ∈ realOperators μ)
    (s : ℝ) (j : ℕ) : cutoffSeq A s j ∈ realOperators μ := by
  letI : ContinuousFunctionalCalculus ℝ (ComplexL2 μ →L[ℂ] ComplexL2 μ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  unfold cutoffSeq cutoff realCfc
  apply StarSubalgebra.topologicalClosure_minimal _ (realOperators_closed μ)
    (cfc_mem_elemental _ _)
  exact StarAlgebra.adjoin_le (by simpa using hA)

private theorem cutoffSeq_growth {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) {s : ℝ} (hs : 0 ≤ s) (hs₂ : s ≤ 2)
    (j : ℕ) : ‖cutoffSeq A s j‖ ≤ (4 : ℝ) ^ j := by
  have hε : 0 < (1 / 2 : ℝ) ^ j := pow_pos (by norm_num) _
  have hε₁ : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine (cutoff_norm A hs₂ hε).trans ?_
  calc
    ((1 / 2 : ℝ) ^ j) ^ (s - 2) ≤ ((1 / 2 : ℝ) ^ j) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith)
    _ = (4 : ℝ) ^ j := by
      rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
        mul_comm, Real.rpow_mul_natCast (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      norm_num [Real.rpow_neg, Real.rpow_two]

private theorem cutoffSeq_error {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) (hA : 0 ≤ A) {s : ℝ}
    (hs : 0 < s) (hs₂ : s ≤ 2) (j : ℕ) :
    ‖realCfc (fun t : ℝ ↦ t ^ s) A - A * cutoffSeq A s j * A‖ ≤
      ((1 / 2 : ℝ) ^ s) ^ j := by
  have hb : 0 ≤ (1 / 2 : ℝ) := by norm_num
  simpa only [cutoffSeq, ← Real.rpow_mul_natCast hb, mul_comm s (j : ℝ), Real.rpow_natCast_mul hb] using
    cutoff_error A hA hs hs₂ (pow_pos (by norm_num : 0 < (1 / 2 : ℝ)) j)

private theorem cutoffSeq_tendsto {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) (hA : 0 ≤ A) {s : ℝ}
    (hs : 0 < s) (hs₂ : s ≤ 2) :
    Tendsto (fun j ↦ A * cutoffSeq A s j * A) atTop
      (𝓝 (realCfc (fun t : ℝ ↦ t ^ s) A)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) s)
      (Real.rpow_lt_one (by norm_num) (by norm_num) hs))
  rw [norm_sub_rev]
  exact cutoffSeq_error A hA hs hs₂ j

private theorem cutoffSeq_step {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) (hA : 0 ≤ A) {s : ℝ}
    (hs : 0 < s) (hs₂ : s ≤ 2) (j : ℕ) :
    ‖A * cutoffSeq A s (j + 1) * A - A * cutoffSeq A s j * A‖ ≤
      2 * ((1 / 2 : ℝ) ^ s) ^ j := by
  let q := (1 / 2 : ℝ) ^ s
  let S := realCfc (fun t : ℝ ↦ t ^ s) A
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq' : q ≤ 1 := (Real.rpow_lt_one (by norm_num) (by norm_num) hs).le
  calc
    _ ≤ ‖A * cutoffSeq A s (j + 1) * A - S‖ + ‖S - A * cutoffSeq A s j * A‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ q ^ (j + 1) + q ^ j := by
      rw [norm_sub_rev (A * cutoffSeq A s (j + 1) * A)]
      exact add_le_add (cutoffSeq_error A hA hs hs₂ _) (cutoffSeq_error A hA hs hs₂ _)
    _ ≤ 2 * q ^ j := by
      rw [pow_succ, two_mul]
      exact add_le_add_left (mul_le_of_le_one_right (pow_nonneg hq _) hq') _

end Spectral

section ContinuousFamily

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] [CompactSpace Y]

private def continuousFamilyOn (U : Set E) (f : E × Y → F)
    (hf : ContinuousOn f (U ×ˢ (Set.univ : Set Y))) (x : E) : C(Y, F) := by
  classical
  exact if hx : x ∈ U then
    ⟨fun y ↦ f (x, y), continuousOn_univ.mp (hf.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ ⟨hx, mem_univ _⟩))⟩
  else 0

private theorem continuousFamilyOn_apply {U : Set E} {f : E × Y → F}
    (hf : ContinuousOn f (U ×ˢ (Set.univ : Set Y))) {x : E} (hx : x ∈ U) (y : Y) :
    continuousFamilyOn U f hf x y = f (x, y) := by simp [continuousFamilyOn, hx]

private theorem continuousFamilyOn_continuous {U : Set E} {f : E × Y → F}
    (hf : ContinuousOn f (U ×ˢ (Set.univ : Set Y))) :
    ContinuousOn (continuousFamilyOn U f hf) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc := continuousOn_univ.mp (hf.comp (s := (Set.univ : Set (U × Y)))
    (continuous_subtype_val.prodMap continuous_id).continuousOn
    (fun (p : U × Y) _ ↦ ⟨p.1.property, mem_univ _⟩))
  convert hc using 1
  ext p
  exact continuousFamilyOn_apply hf p.1.property p.2

private def familyDerivativeAt (G : C(Y, E →L[ℝ] F)) : E →L[ℝ] C(Y, F) := by
  let L : E →ₗ[ℝ] C(Y, F) :=
    { toFun := fun v ↦ ⟨fun y ↦ G y v, G.continuous.clm_apply continuous_const⟩
      map_add' := by intro v w; ext y; simp
      map_smul' := by intro c v; ext y; simp }
  refine L.mkContinuous ‖G‖ (fun v ↦ (ContinuousMap.norm_le (L v)
    (mul_nonneg (norm_nonneg G) (norm_nonneg v))).mpr fun y ↦ ?_)
  change ‖G y v‖ ≤ _
  exact ((G y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (G.norm_coe_le_norm y) (norm_nonneg v))

private theorem familyDerivativeAt_apply (G : C(Y, E →L[ℝ] F)) (v : E) (y : Y) :
    familyDerivativeAt G v y = G y v := rfl

private def familyDerivative : C(Y, E →L[ℝ] F) →L[ℝ] (E →L[ℝ] C(Y, F)) := by
  let L : C(Y, E →L[ℝ] F) →ₗ[ℝ] (E →L[ℝ] C(Y, F)) :=
    { toFun := familyDerivativeAt
      map_add' := by intro G H; ext v y; simp [familyDerivativeAt_apply]
      map_smul' := by intro c G; ext v y; simp [familyDerivativeAt_apply] }
  have hb (G : C(Y, E →L[ℝ] F)) : ‖L G‖ ≤ 1 * ‖G‖ := by
    rw [one_mul]
    change ‖familyDerivativeAt G‖ ≤ ‖G‖
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) (fun v ↦
      (ContinuousMap.norm_le (familyDerivativeAt G v)
        (mul_nonneg (norm_nonneg G) (norm_nonneg v))).mpr fun y ↦ ?_)
    rw [familyDerivativeAt_apply]
    exact ((G y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (G.norm_coe_le_norm y) (norm_nonneg v))
  exact ⟨L, AddMonoidHomClass.continuous_of_bound L 1 hb⟩

private theorem familyDerivative_apply (G : C(Y, E →L[ℝ] F)) (v : E) (y : Y) :
    familyDerivative G v y = G y v := rfl

private theorem continuousFamilyOn_hasFDerivAt {U : Set E} (hU : IsOpen U)
    {f : E × Y → F} {f' : E × Y → E →L[ℝ] F}
    (hf : ContinuousOn f (U ×ˢ (Set.univ : Set Y)))
    (hf' : ContinuousOn f' (U ×ˢ (Set.univ : Set Y)))
    (hd : ∀ x ∈ U, ∀ y : Y, HasFDerivAt (fun a ↦ f (a, y)) (f' (x, y)) x)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (continuousFamilyOn U f hf)
      (familyDerivative (continuousFamilyOn U f' hf' x)) x := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have hc := (continuousFamilyOn_continuous hf' x hx).continuousAt (hU.mem_nhds hx)
  have hev : ∀ᶠ a in 𝓝 x, ‖continuousFamilyOn U f' hf' a -
      continuousFamilyOn U f' hf' x‖ < ε := by
    filter_upwards [hc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hε))] with a ha
    have hb : dist (continuousFamilyOn U f' hf' a) (continuousFamilyOn U f' hf' x) < ε :=
      Metric.mem_ball.mp ha
    rwa [dist_eq_norm] at hb
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hev)
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with a ha
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun y ↦ ?_
  have hx' : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  have hbound : ∀ z ∈ Metric.ball x δ,
      ‖f' (z, y) - f' (x, y)‖ ≤ ε := by
    intro z hz
    have hb := (hB hz).2
    calc
      _ ≤ ‖continuousFamilyOn U f' hf' z - continuousFamilyOn U f' hf' x‖ := by
        simpa [continuousFamilyOn_apply hf' (hB hz).1, continuousFamilyOn_apply hf' hx]
          using (continuousFamilyOn U f' hf' z - continuousFamilyOn U f' hf' x).norm_coe_le_norm y
      _ ≤ ε := hb.le
  simpa only [ContinuousMap.sub_apply, continuousFamilyOn_apply hf (hB ha).1,
    continuousFamilyOn_apply hf hx, familyDerivative_apply, continuousFamilyOn_apply hf' hx]
    using (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz ↦ (hd z (hB hz).1 y).hasFDerivWithinAt) hbound hx' ha

end ContinuousFamily

section SmoothFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (Model d) M] [IsManifold (𝓘(ℝ, Model d)) ∞ M]

private theorem partialFDeriv_contMDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E × M → F}
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, F)) ∞ f
      (U ×ˢ (Set.univ : Set M))) :
    ContMDiffOn ((𝓘(ℝ, E)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun p : E × M ↦ fderiv ℝ (fun a ↦ f (a, p.2)) p.1)
      (U ×ˢ (Set.univ : Set M)) := by
  let I := (𝓘(ℝ, E)).prod (𝓘(ℝ, Model d))
  intro p hp
  have hopen : IsOpen (U ×ˢ (Set.univ : Set M)) := hU.prod isOpen_univ
  have hp' := (hf p hp).contMDiffAt (hopen.mem_nhds hp)
  let G (p : E × M) (a : E) := f (a, p.2)
  have hG : ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞
      (Function.uncurry G) (p, p.1) := by
    apply hp'.comp
    exact contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst)
  have h := hG.mfderiv G Prod.fst
    (contMDiffAt_fst (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, Model d))) (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  simpa only [G, mfderiv_eq_fderiv, inTangentCoordinates_model_space] using h.contMDiffWithinAt

private theorem continuousFamilyOn_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E × M → F}
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, F)) ∞ f
      (U ×ˢ (Set.univ : Set M))) :
    ContDiffOn ℝ ∞ (continuousFamilyOn U f hf.continuousOn) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero => exact contDiffOn_zero.mpr (continuousFamilyOn_continuous hf.continuousOn)
  | succ n ih =>
    let f' : E × M → E →L[ℝ] F := fun p ↦ fderiv ℝ (fun a ↦ f (a, p.2)) p.1
    have hf' := partialFDeriv_contMDiffOn hU hf
    have hd (x : E) (hx : x ∈ U) (y : M) :
        HasFDerivAt (fun a ↦ f (a, y)) (f' (x, y)) x := by
      have ha := (hf (x, y) ⟨hx, mem_univ _⟩).contMDiffAt ((hU.prod isOpen_univ).mem_nhds
        (show (x, y) ∈ U ×ˢ (Set.univ : Set M) from ⟨hx, mem_univ _⟩))
      exact (contMDiffAt_iff_contDiffAt.mp
        (ha.comp x (contMDiffAt_id.prodMk contMDiffAt_const))).differentiableAt (by simp) |>.hasFDerivAt
    have hd' (x : E) (hx : x ∈ U) :=
      continuousFamilyOn_hasFDerivAt hU hf.continuousOn hf'.continuousOn hd hx
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx ↦ (hd' x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hq := (familyDerivative (E := E) (F := F) (Y := M)).contDiff.comp_contDiffOn
      (ih (F := E →L[ℝ] F) hf')
    exact hq.congr (fun x hx ↦ (hd' x hx).fderiv)

end SmoothFamily

section SmoothKernel

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Model d) M]
  [IsManifold (𝓘(ℝ, Model d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasure μ]

private theorem row_smooth (K : C(M × M, ℝ))
    (hK : ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ K) :
    ContMDiff (𝓘(ℝ, Model d)) (𝓘(ℝ, ComplexL2 μ)) ∞ (row μ K) := by
  intro x
  let I := 𝓘(ℝ, Model d)
  let e := extChartAt I x
  let f : Model d × M → ℂ := fun p ↦ (K (e.symm p.1, p.2) : ℂ)
  have hf : ContMDiffOn (I.prod I) (𝓘(ℝ, ℂ)) ∞ f (e.target ×ˢ (Set.univ : Set M)) := by
    refine Complex.ofRealCLM.contMDiff.comp_contMDiffOn (hK.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (I := I) (x := x) (n := ∞)).comp
        contMDiffOn_fst (fun _ hp ↦ hp.1) |>.prodMk contMDiffOn_snd))
  have h := continuousFamilyOn_smooth (isOpen_extChartAt_target x) hf
  let J : C(M, ℂ) →L[ℝ] ComplexL2 μ :=
    (ContinuousMap.toLp 2 μ ℂ : C(M, ℂ) →L[ℂ] ComplexL2 μ).restrictScalars ℝ
  have hc := J.contDiff.comp_contDiffOn h
  have hs := extChartAt_source_mem_nhds (I := I) x
  have he := (contMDiffOn_extChartAt (I := I) (x := x) (n := ∞)).contMDiffAt
    (by simpa only [← extChartAt_source I] using hs)
  have hx : e x ∈ e.target := e.map_source (mem_extChartAt_source x)
  refine ((hc.contDiffAt ((isOpen_extChartAt_target x).mem_nhds hx)).comp_contMDiffAt he
    ).congr_of_eventuallyEq ?_
  filter_upwards [hs] with z hz
  change ContinuousMap.toLp 2 μ ℂ _ =
    ContinuousMap.toLp 2 μ ℂ (continuousFamilyOn e.target f hf.continuousOn (e z))
  congr 1
  ext y
  rw [continuousFamilyOn_apply hf.continuousOn (e.map_source hz)]
  change (K (z, y) : ℂ) = (K (e.symm (e z), y) : ℂ)
  rw [e.left_inv hz]

local instance : InnerProductSpace ℝ (ComplexL2 μ) := InnerProductSpace.complexToReal

private def evalReal : ComplexL2 μ →L[ℝ]
    (ComplexL2 μ →L[ℂ] ComplexL2 μ) →L[ℝ] ComplexL2 μ :=
  (ContinuousLinearMap.apply ℂ (ComplexL2 μ)).bilinearRestrictScalars ℝ

private def kernelCLM (K : C(M × M, ℝ)) (p : M × M) :
    (ComplexL2 μ →L[ℂ] ComplexL2 μ) →L[ℝ] ℝ :=
  (innerSL ℝ (row μ K p.1)).comp (evalReal μ (row μ K p.2))

private theorem kernelCLM_apply (K : C(M × M, ℝ)) (p : M × M)
    (B : ComplexL2 μ →L[ℂ] ComplexL2 μ) :
    kernelCLM μ K p B = sandwichKernel μ K B p := rfl

private theorem kernelCLM_smooth (K : C(M × M, ℝ))
    (hK : ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ K) :
    ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d)))
      (𝓘(ℝ, (ComplexL2 μ →L[ℂ] ComplexL2 μ) →L[ℝ] ℝ)) ∞ (kernelCLM μ K) := by
  have hr := row_smooth μ K hK
  let i : ComplexL2 μ →L[ℝ] ComplexL2 μ →L[ℝ] ℝ := innerSL ℝ
  have hx : ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ComplexL2 μ)) ∞
      (fun p : M × M ↦ row μ K p.1) := hr.comp contMDiff_fst
  have hy : ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ComplexL2 μ)) ∞
      (fun p : M × M ↦ row μ K p.2) := hr.comp contMDiff_snd
  have he : ContMDiff (𝓘(ℝ, ComplexL2 μ))
      (𝓘(ℝ, (ComplexL2 μ →L[ℂ] ComplexL2 μ) →L[ℝ] ComplexL2 μ)) ∞ (evalReal μ) :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := ComplexL2 μ)
      (F := (ComplexL2 μ →L[ℂ] ComplexL2 μ) →L[ℝ] ComplexL2 μ) (n := ∞) (evalReal μ)
  exact (i.contMDiff.comp hx).clm_comp (he.comp hy)

end SmoothKernel

private theorem contDiffOn_tsum_local {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U)
    (f : ℕ → E → F) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U)
    (v : ℕ → ℕ → ℝ) (hv : ∀ m, Summable (v m))
    (hb : ∀ m j x, x ∈ U → ‖iteratedFDeriv ℝ m (f j) x‖ ≤ v m j) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑' j, f j x) U := by
  let P (x : E) : FormalMultilinearSeries ℝ E F :=
    fun m ↦ ∑' j, iteratedFDeriv ℝ m (f j) x
  have hF (j : ℕ) : HasFTaylorSeriesUpToOn ∞ (f j) (ftaylorSeries ℝ (f j)) U := by
    apply ((hf j).ftaylorSeriesWithin hU.uniqueDiffOn).congr_series
    intro m _ x hx
    exact iteratedFDerivWithin_of_isOpen m hU hx
  have hs (m : ℕ) (x : E) (hx : x ∈ U) :
      Summable (fun j ↦ iteratedFDeriv ℝ m (f j) x) :=
    .of_norm_bounded (hv m) (fun j ↦ hb m j x hx)
  apply HasFTaylorSeriesUpToOn.contDiffOn (f' := P)
  constructor
  · intro x hx
    let c := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv
    change c (∑' j, iteratedFDeriv ℝ 0 (f j) x) = _
    rw [c.map_tsum]
    simp [c, ftaylorSeries, iteratedFDeriv_zero_eq_comp]
  · intro m _ x hx
    let c := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) ↦ E) F).toContinuousLinearEquiv
    change HasFDerivWithinAt
      (fun y ↦ ∑' j, iteratedFDeriv ℝ m (f j) y)
      (c (∑' j, iteratedFDeriv ℝ (m + 1) (f j) x)) U x
    rw [c.map_tsum]
    refine (hasFDerivAt_tsum_of_isPreconnected (hv (m + 1)) hU hc
      (f' := fun j y ↦ c (iteratedFDeriv ℝ (m + 1) (f j) y))
      (fun j y hy ↦ ?_) (fun j y hy ↦ ?_) hx (hs m x hx) hx).hasFDerivWithinAt
    · exact ((hF j).fderivWithin m (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top m)) y hy).hasFDerivAt (hU.mem_nhds hy)
    · exact (ContinuousMultilinearMap.curryLeft_norm _).trans_le (hb _ _ _ hy)
  · intro m _
    exact (tendstoUniformlyOn_tsum (hv m) (hb m)).continuousOn
      (Eventually.of_forall (fun s : Finset ℕ ↦ continuousOn_finset_sum s fun j _ ↦
        (hF j).cont m (by exact WithTop.coe_le_coe.mpr le_top))).frequently

section ChartEstimates

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Model d) M]
  [IsManifold (𝓘(ℝ, Model d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasure μ]

private def kernelChart {F : Type*} (p : M × M) (f : M × M → F) :
    Model d × Model d → F :=
  f ∘ (extChartAt ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) p).symm

private theorem kernelChart_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : M × M) {f : M × M → F}
    (hf : ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, F)) ∞ f) :
    ContDiffOn ℝ ∞ (kernelChart p f)
      (extChartAt ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) p).target :=
  contMDiffOn_iff_contDiffOn.mp ((hf.contMDiffOn (s := Set.univ)).comp
    (contMDiffOn_extChartAt_symm p) (mapsTo_univ _ _))


end ChartEstimates

section ChartVolume

open Bundle


variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model d) M]
  [IsManifold (𝓘(ℝ, Model d)) ∞ M]

private def metricMatrix (g : SmoothMetric d M) (x : M) (z : Model d) :
    Matrix (Fin d) (Fin d) ℝ :=
  let e := extChartAt (𝓘(ℝ, Model d)) x
  let D := mfderiv (𝓘(ℝ, Model d)) (𝓘(ℝ, Model d)) e.symm z
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  fun i j ↦ g.inner (e.symm z) (D (b i)) (D (b j))

private theorem metricMatrix_continuous (g : SmoothMetric d M) (x : M) :
    ContinuousOn (metricMatrix g x) (extChartAt (𝓘(ℝ, Model d)) x).target := by
  let I := 𝓘(ℝ, Model d)
  let e := extChartAt I x
  let v (b z : Model d) := mfderiv I I e.symm z b
  have hbase : ContinuousOn e.symm e.target := continuousOn_extChartAt_symm x
  have hv (b : Model d) : ContinuousOn (fun z ↦
      (⟨e.symm z, v b z⟩ : TangentBundle I M)) e.target := by
    let s : Model d → TangentBundle I (Model d) := fun z ↦ ⟨z, b⟩
    have hs : Continuous s := by
      change Continuous ((tangentBundleModelSpaceHomeomorph I).symm ∘
        (fun z : Model d ↦ (z, b)))
      exact (tangentBundleModelSpaceHomeomorph I).symm.continuous.comp (continuous_id.prodMk continuous_const)
    have hU : IsOpen e.target := isOpen_extChartAt_target x
    have hT := (contMDiffOn_extChartAt_symm (I := I) (x := x) (n := ∞)
      ).continuousOn_tangentMapWithin (by simp) (hU.uniqueMDiffOn)
    refine (hT.comp hs.continuousOn (fun z hz ↦ hz)).congr ?_
    intro z hz
    change (⟨e.symm z, v b z⟩ : TangentBundle I M) =
      ⟨e.symm z, mfderivWithin I I e.symm e.target z b⟩
    rw [mfderivWithin_eq_mfderiv (hU.uniqueMDiffOn z hz) ((contMDiffOn_extChartAt_symm (I := I) (x := x) (n := ∞) z hz).contMDiffAt (hU.mem_nhds hz) |>.mdifferentiableAt (by simp))]
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  intro z hz
  have hm := g.contMDiff.continuous.continuousAt.comp_continuousWithinAt (hbase z hz)
  have hh := ContinuousWithinAt.clm_bundle_apply₂ (F₁ := Model d) (F₂ := Model d)
    (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hm (hv (b i) z hz) (hv (b j) z hz)
  rw [FiberBundle.continuousWithinAt_totalSpace] at hh
  exact hh.2

private theorem metricMatrix_posDef (g : SmoothMetric d M) (x : M) {z : Model d}
    (hz : z ∈ (extChartAt (𝓘(ℝ, Model d)) x).target) :
    (metricMatrix g x z).PosDef := by
  let I := 𝓘(ℝ, Model d)
  let e := extChartAt I x
  let D : Model d →L[ℝ] TangentSpace I (e.symm z) := mfderiv I I e.symm z
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hD : (mfderiv I I e.symm z).IsInvertible := by
    have hv := isInvertible_mfderivWithin_extChartAt_symm (I := I) hz
    have hrange : range I = (Set.univ : Set (Model d)) := by simp [I]
    rw [hrange, mfderivWithin_univ] at hv
    exact hv
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    change g.inner (e.symm z) (D (b j)) (D (b i)) = g.inner (e.symm z) (D (b i)) (D (b j))
    exact g.symm _ _ _
  · intro u hu
    let v := b.equivFun.symm u
    have hv : v ≠ 0 := fun h ↦ hu (b.equivFun.symm.injective (h.trans (map_zero _).symm))
    have hs : (∑ i, u i • b i) = v := by
      simpa [v] using b.sum_repr v
    have h'D : Function.Injective D := by
      intro a c hac
      have h : mfderiv I I e.symm z a = mfderiv I I e.symm z c := hac
      exact ((hD.inverse_apply_eq).mpr h.symm).symm.trans ((hD.inverse_apply_eq).mpr rfl)
    have hpos := g.pos (e.symm z) (D v) (fun h ↦ hv (h'D (h.trans (map_zero D).symm)))
    suffices dotProduct (star u) (Matrix.mulVec (metricMatrix g x z) u) = g.inner (e.symm z) (D v) (D v) by
      rw [this]
      exact hpos
    let G := g.inner (e.symm z)
    change dotProduct (star u) (Matrix.mulVec (fun i j ↦ G (D (b i)) (D (b j))) u) =
      G (D v) (D v)
    have hd : D v = ∑ i, u i • D (b i) := by
      rw [← hs, map_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ map_smul D (u i) (b i))
    rw [hd]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, map_sum, map_smul,
      sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [show G (D (b j)) (D (b i)) = G (D (b i)) (D (b j)) from g.symm _ _ _]
    ring

private theorem chartDensity_lower (g : SmoothMetric d M) (x : M)
    (S : Set (Model d)) (hS : IsCompact S)
    (hsub : S ⊆ (extChartAt (𝓘(ℝ, Model d)) x).target) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ S, ENNReal.ofReal c ≤ chartVolumeDensity g x z := by
  let f : Model d → ℝ := fun z ↦ Real.sqrt (metricMatrix g x z).det
  have hf : ContinuousOn f S :=
    (Real.continuous_sqrt.comp_continuousOn
      (continuous_id.matrix_det.comp_continuousOn (metricMatrix_continuous g x))).mono hsub
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, by simp⟩
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hf
  refine ⟨f z, Real.sqrt_pos.mpr (metricMatrix_posDef g x (hsub hz)).det_pos, ?_⟩
  exact fun w hw ↦ ENNReal.ofReal_le_ofReal (hmin hw)

variable [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]

private theorem chart_measure_lower (g : SmoothMetric d M) (hμ : IsRiemannianVolume g μ) (x : M)
    (S : Set (Model d)) (hS : IsCompact S)
    (hsub : S ⊆ (extChartAt (𝓘(ℝ, Model d)) x).target) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : Model d, ∀ t > (0 : ℝ), Metric.ball a t ⊆ S →
      c * t ^ d ≤ μ.real ((extChartAt (𝓘(ℝ, Model d)) x).source ∩
        (extChartAt (𝓘(ℝ, Model d)) x) ⁻¹' Metric.ball a t) := by
  obtain ⟨c, hc, hb⟩ := chartDensity_lower g x S hS hsub
  let e := extChartAt (𝓘(ℝ, Model d)) x
  let V : ℝ := (volume : Measure (Model d)).real (Metric.ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    measure_ball_lt_top.ne
  refine ⟨c * V, mul_pos hc hV, fun a t ht hball ↦ ?_⟩
  let B := Metric.ball a t
  let U := e.source ∩ e ⁻¹' B
  have hm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have he : AEMeasurable e (μ.restrict e.source) :=
    (continuousOn_extChartAt x).aemeasurable (isOpen_extChartAt_source x).measurableSet
  have hmeas : μ U = ((volume.restrict e.target).withDensity (chartVolumeDensity g x)) B := by
    rw [← hμ x, Measure.map_apply_of_aemeasurable he hm, Measure.restrict_apply' (isOpen_extChartAt_source x).measurableSet, inter_comm]
  have hbvol : volume B = ENNReal.ofReal (t ^ d) * volume (Metric.ball (0 : Model d) 1) := by
    simpa using Measure.addHaar_ball_of_pos volume a ht
  have hb' : ENNReal.ofReal c * volume B ≤ μ U := by
    rw [hmeas, withDensity_apply _ hm, Measure.restrict_restrict hm,
      inter_eq_left.mpr (hball.trans hsub), ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hm] with z hz
    exact hb z (hball hz)
  have hfin : μ U ≠ (⊤ : ℝ≥0∞) := measure_ne_top μ U
  have hle := ENNReal.toReal_mono hfin hb'
  rw [hbvol, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _)] at hle
  change c * V * t ^ d ≤ (μ U).toReal
  simpa only [V, measureReal_def, mul_assoc, mul_comm, mul_left_comm] using hle

end ChartVolume

section OperatorPair


variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

private theorem kernel_rectangle (F : C(M × M, ℝ)) (T : ComplexL2 μ →L[ℂ] ComplexL2 μ)
    (hT : HasIntegralKernel μ T F)
    {U V : Set M} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hu : 0 < μ.real U) (hv : 0 < μ.real V)
    {σ bnd : ℝ} (hσ : ‖σ‖ = 1) (hbnd : ∀ x ∈ U, ∀ y ∈ V, bnd ≤ σ * F (x, y)) :
    bnd * (Real.sqrt (μ.real U) * Real.sqrt (μ.real V)) ≤ ‖T‖ := by
  let u : ComplexL2 μ := indicatorConstLp 2 hU (measure_ne_top μ U) (1 : ℂ)
  let v : ComplexL2 μ := indicatorConstLp 2 hV (measure_ne_top μ V) (1 : ℂ)
  have hformula (x : M) :
      (∫ y, (F (x, y) : ℂ) * v y ∂μ) = ((∫ y in V, F (x, y) ∂μ) : ℂ) := by
    calc
      _ = ∫ y, V.indicator (fun z ↦ (F (x, z) : ℂ)) y ∂μ := by
        apply integral_congr_ae
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hV)
          (hμs := measure_ne_top μ V) (c := (1 : ℂ))] with y hy
        rw [show v y = _ from hy]
        by_cases hyV : y ∈ V <;> simp [hyV]
      _ = _ := by rw [integral_indicator hV, integral_complex_ofReal]
  have hfi (x : M) : IntegrableOn (fun y ↦ F (x, y)) V μ :=
    ((F.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hi : IntegrableOn (fun x ↦ T v x) U μ :=
    integrableOn_Lp_of_measure_ne_top (T v) (by norm_num) (measure_ne_top μ U)
  have hi' : IntegrableOn (fun x ↦ (T v x).re) U μ := hi.re
  have hlow : bnd * μ.real V * μ.real U ≤ σ * (⟪u, T v⟫_ℂ).re := by
    rw [show ⟪u, T v⟫_ℂ = ∫ x in U, T v x ∂μ from
      L2.inner_indicatorConstLp_one hU (measure_ne_top μ U) (T v),
      show (∫ x in U, T v x ∂μ).re = ∫ x in U, (T v x).re ∂μ from
        (integral_re hi).symm, ← integral_const_mul]
    calc
      _ = ∫ _ in U, bnd * μ.real V ∂μ := by simp [integral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by
        apply setIntegral_mono_on_ae (integrableOn_const (measure_ne_top μ U)) (hi'.const_mul σ) hU
        filter_upwards [hT v] with x hx hxU
        change (T v) x = _ at hx
        rw [hx, hformula, integral_complex_ofReal, Complex.ofReal_re, ← integral_const_mul]
        calc
          _ = ∫ _ in V, bnd ∂μ := by simp [integral_const, smul_eq_mul, mul_comm]
          _ ≤ _ := setIntegral_mono_on (integrableOn_const (measure_ne_top μ V))
            ((hfi x).const_mul σ) hV (hbnd x hxU)
  have hu' : ‖u‖ = Real.sqrt (μ.real U) := by
    rw [Real.sqrt_eq_rpow]
    simp [u, norm_indicatorConstLp]
  have hv' : ‖v‖ = Real.sqrt (μ.real V) := by
    rw [Real.sqrt_eq_rpow]
    simp [v, norm_indicatorConstLp]
  have hup : σ * (⟪u, T v⟫_ℂ).re ≤ ‖T‖ * (Real.sqrt (μ.real U) * Real.sqrt (μ.real V)) := by
    calc
      _ ≤ ‖σ * (⟪u, T v⟫_ℂ).re‖ := le_abs_self _
      _ ≤ ‖⟪u, T v⟫_ℂ‖ := by rw [norm_mul, hσ, one_mul]; exact Complex.abs_re_le_norm _
      _ ≤ ‖u‖ * ‖T v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
      _ = _ := by rw [hu', hv']; ring
  have hpos := mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    _ = bnd * μ.real V * μ.real U := by
      calc
        _ = bnd * (Real.sqrt (μ.real V)) ^ 2 * (Real.sqrt (μ.real U)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hv.le, Real.sq_sqrt hu.le]
    _ ≤ _ := hlow.trans hup

end OperatorPair

section TaylorLine


variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem taylor_segment {U : Set P} (hU : IsOpen U)
    {f : P → ℝ} (hf : ContDiffOn ℝ ∞ f U) (w v : P) {t : ℝ} (ht : 0 < t)
    (hv : ‖v‖ ≤ 1) (hseg : ∀ s ∈ Icc 0 t, w + s • v ∈ U)
    (n : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hb : ∀ s ∈ Icc 0 t, ‖iteratedFDeriv ℝ (n + 1) f (w + s • v)‖ ≤ H) :
    ‖f (w + t • v) - ∑ i : Fin (n + 1),
      ((Nat.factorial i.val : ℝ)⁻¹ * t ^ i.val) *
        iteratedFDeriv ℝ i.val f w (fun _ ↦ v)‖ ≤ H * t ^ (n + 1) := by
  let g : ℝ →L[ℝ] P := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let U' := (fun a : P ↦ w + a) ⁻¹' U
  let f' : P → ℝ := fun a ↦ f (w + a)
  let q := f' ∘ g
  have hi (i : ℕ) : (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
    WithTop.coe_le_coe.mpr (le_top (a := (i : ℕ∞)))
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have hqU : IsOpen (g ⁻¹' U') := hU'.preimage g.continuous
  have hf' : ContDiffOn ℝ ∞ f' U' := hf.comp
    (contDiff_const.add contDiff_id).contDiffOn (fun _ h ↦ h)
  have hq : ContDiffOn ℝ ∞ q (g ⁻¹' U') := hf'.comp g.contDiff.contDiffOn (fun _ h ↦ h)
  have hI : Icc 0 t ⊆ g ⁻¹' U' := fun s hs ↦ hseg s hs
  have hd (i : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) :
      iteratedDerivWithin i q (Icc 0 t) s =
        iteratedFDeriv ℝ i f (w + s • v) (fun _ ↦ v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
        ((hq.contDiffAt (hqU.mem_nhds (hI hs))).of_le (hi i)) hs,
      iteratedDeriv_eq_iteratedFDeriv]
    have hd := g.iteratedFDerivWithin_comp_right hf' hU'.uniqueDiffOn
      hqU.uniqueDiffOn (hI hs) (i := i) (hi i)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hqU.uniqueDiffOn
        ((hq.contDiffAt (hqU.mem_nhds (hI hs))).of_le (hi i)) (hI hs),
      iteratedFDerivWithin_eq_iteratedFDeriv hU'.uniqueDiffOn
        ((hf'.contDiffAt (hU'.mem_nhds (hI hs))).of_le (hi i)) (hI hs)] at hd
    rw [hd, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      show iteratedFDeriv ℝ i f' (g s) = iteratedFDeriv ℝ i f (w + g s) from
        iteratedFDeriv_comp_add_left i w (g s)]
    simp [g]
  have hbound (s : ℝ) (hs : s ∈ Icc 0 t) : ‖iteratedDerivWithin (n + 1) q (Icc 0 t) s‖ ≤ H := by
    rw [hd _ _ hs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hv)) |>.trans (hb s hs)
  have h := taylor_mean_remainder_bound ht.le
    ((hq.mono hI).of_le (hi (n + 1)))
    (right_mem_Icc.mpr ht.le) hbound
  rw [taylor_within_apply] at h
  simp_rw [hd _ 0 (left_mem_Icc.mpr ht.le), zero_smul, add_zero, sub_zero,
    smul_eq_mul, ← Fin.sum_univ_eq_sum_range] at h
  apply h.trans
  exact div_le_self (mul_nonneg hH (pow_nonneg ht.le _))
    (by exact_mod_cast Nat.factorial_pos n)

end TaylorLine

section JetSymmetry


variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} (hU : IsOpen U) {f : P → ℝ} (hf : ContDiffOn ℝ ∞ f U)

private theorem infty_add_nat_le (n : ℕ) : (∞ : ℕ∞ω) + n ≤ (∞ : ℕ∞ω) := by
  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : ℕ∞ω)
  rw [← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr le_top

include hU hf in
private theorem iterated_swap_first {x : P} (hx : x ∈ U) (n : ℕ)
    (v : Fin (n + 2) → P) :
    iteratedFDeriv ℝ (n + 2) f x (v ∘ Equiv.swap 0 (Fin.succ 0)) =
      iteratedFDeriv ℝ (n + 2) f x v := by
  let G := iteratedFDeriv ℝ n f
  have hG : ContDiffAt ℝ ∞ G x :=
    (hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := (∞ : ℕ∞ω)) (infty_add_nat_le n)
  let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ P) ℝ).symm
  have hdiff : fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) x =
      L.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ G) x) := by
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact ContinuousLinearEquiv.comp_fderiv (𝕜 := ℝ)
      (E := P →L[ℝ] P [×n]→L[ℝ] ℝ) (F := P [×(n + 1)]→L[ℝ] ℝ)
      (G := P) L.toContinuousLinearEquiv (f := fderiv ℝ G) (x := x)
  have hformula (a : Fin (n + 2) → P) :
      iteratedFDeriv ℝ (n + 2) f x a =
        fderiv ℝ (fderiv ℝ G) x (a 0) (a (Fin.succ 0)) (Fin.tail (Fin.tail a)) := by
    rw [iteratedFDeriv_succ_apply_left, hdiff]
    rfl
  simp only [hformula, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have he : Fin.tail (Fin.tail (v ∘ Equiv.swap 0 (Fin.succ 0))) =
      Fin.tail (Fin.tail v) := by
    ext j
    simp only [Fin.tail_def, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp)
      (fun h ↦ Fin.succ_ne_zero j (Fin.succ_inj.mp h))]
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp only [minSmoothness, if_pos (show IsRCLikeNormedField ℝ from inferInstance)]
    exact WithTop.coe_le_coe.mpr le_top
  rw [he, hG.isSymmSndFDerivAt h2 (v (Fin.succ 0)) (v 0)]

include hU hf in
private theorem iterated_perm {n : ℕ} {x : P} (hx : x ∈ U)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → P) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    have hfix (e : Equiv.Perm (Fin (n + 1))) (he : e 0 = 0) (a : Fin (n + 1) → P) :
        iteratedFDeriv ℝ (n + 1) f x (a ∘ e) = iteratedFDeriv ℝ (n + 1) f x a := by
      obtain ⟨⟨j, τ⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective e
      simp only [Equiv.Perm.decomposeFin_symm_apply_zero] at he
      subst j
      have htail : Fin.tail (a ∘ (Equiv.Perm.decomposeFin.symm (0, τ))) = Fin.tail a ∘ τ := by
        ext i
        simp [Fin.tail_def]
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
        ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := (∞ : ℕ∞ω))
          (infty_add_nat_le n)).differentiableAt (by simp)
      rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left', htail,
        Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_zero]
      have hh : (fun y ↦ iteratedFDeriv ℝ n f y (Fin.tail a ∘ τ)) =ᶠ[𝓝 x]
          (fun y ↦ iteratedFDeriv ℝ n f y (Fin.tail a)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy τ (Fin.tail a)
      rw [hh.fderiv_eq]
    cases n with
    | zero =>
      apply hfix σ (Fin.eq_zero _) v
    | succ n =>
      let a := Equiv.swap 0 (Fin.succ 0 : Fin (n + 2))
      let b := Equiv.swap 0 (σ 0)
      have hb (v : Fin (n + 2) → P) :
          iteratedFDeriv ℝ (n + 2) f x (v ∘ b) = iteratedFDeriv ℝ (n + 2) f x v := by
        cases hs : σ 0 using Fin.cases with
        | zero => simp [b, hs]
        | succ j =>
          let e : Equiv.Perm (Fin (n + 2)) :=
            Equiv.Perm.decomposeFin.symm (0, Equiv.swap 0 j)
          have he : e 0 = 0 := by simp [e]
          have he' : e (Fin.succ 0) = σ 0 := by
            simp [e, hs, Equiv.Perm.decomposeFin_symm_apply_succ]
          have hmul : e * a * e⁻¹ = b := by
            dsimp [a, b]
            rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right, he]
            change Equiv.swap 0 (e (Fin.succ 0)) = _
            rw [he']
          rw [← hmul]
          change iteratedFDeriv ℝ (n + 2) f x (((v ∘ e) ∘ a) ∘ (e⁻¹ : Equiv.Perm _)) = _
          rw [hfix e⁻¹ (by simpa using (e.symm_apply_eq.mpr he.symm)) _,
            iterated_swap_first hU hf hx, hfix e he v]
      have hzero : (b * σ) 0 = 0 := by
        change b (σ 0) = 0
        exact Equiv.swap_apply_right _ _
      have hσ : b * (b * σ) = σ := by
        rw [← mul_assoc, show b * b = 1 by simp [b], one_mul]
      calc
        _ = iteratedFDeriv ℝ (n + 2) f x ((v ∘ b) ∘ ((b * σ : Equiv.Perm (Fin (n + 2))))) := by
          change _ = iteratedFDeriv ℝ (n + 2) f x (v ∘ ((b * (b * σ) : Equiv.Perm (Fin (n + 2)))))
          rw [hσ]
        _ = _ := (hfix (b * σ) hzero (v ∘ b)).trans (hb v)

end JetSymmetry

section TaylorJets


variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem multilinear_finiteDimensional [FiniteDimensional ℝ P] (i : ℕ) :
    FiniteDimensional ℝ (P [×i]→L[ℝ] ℝ) := by
  let b := Module.finBasis ℝ P
  let L : (P [×i]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin i → Fin (Module.finrank ℝ P)) → ℝ) :=
    { toFun := fun c v ↦ c (fun j ↦ b (v j))
      map_add' := by intro c d; rfl
      map_smul' := by intro a c; rfl }
  apply FiniteDimensional.of_injective L
  intro c d h
  exact ContinuousMultilinearMap.toMultilinearMap_injective (Module.Basis.ext_multilinear
    (fun _ ↦ b) (fun v ↦ congrFun h v))

private def symmetricJets (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (k : ℕ) :
    Submodule ℝ (∀ i : Fin k, P [×i.val]→L[ℝ] ℝ) where
  carrier := {c | ∀ i (σ : Equiv.Perm (Fin i.val)) v, c i (v ∘ σ) = c i v}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i σ v
    change a i (v ∘ σ) + b i (v ∘ σ) = a i v + b i v
    rw [ha i σ v, hb i σ v]
  smul_mem' := by
    intro t a ha i σ v
    change t * a i (v ∘ σ) = t * a i v
    rw [ha i σ v]

private def jetEval {k : ℕ} (c : symmetricJets P k) (v : P) : ℝ :=
  ∑ i, c.val i (fun _ ↦ v)

private theorem jetEval_continuous (k : ℕ) :
    Continuous (fun p : symmetricJets P k × P ↦ jetEval p.1 p.2) := by
  unfold jetEval
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).eval
    (continuous_pi (fun _ ↦ continuous_snd))

private theorem jetEval_nonzero {k : ℕ} {c : symmetricJets P k} (hc : c ≠ 0) :
    ∃ v ∈ Metric.ball (0 : P) 1, jetEval c v ≠ 0 := by
  classical
  by_contra! h
  let p : FormalMultilinearSeries ℝ P ℝ := fun i ↦ if hi : i < k then c.val ⟨i, hi⟩ else 0
  have hp₀ (i : ℕ) (hi : k ≤ i) : p i = 0 := dif_neg (not_lt.mpr hi)
  have hp := (p.hasFiniteFPowerSeriesOnBall_of_finite hp₀).toHasFPowerSeriesOnBall
  have hsum (v : P) : p.sum v = jetEval c v := by
    rw [FormalMultilinearSeries.sum, tsum_eq_sum (s := Finset.range k)
      (fun i hi ↦ by rw [hp₀ i (Nat.le_of_not_gt (fun h ↦ hi (Finset.mem_range.mpr h)))]; rfl)]
    unfold jetEval
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ ↦ by simp [p, i.isLt])
  have hh : p.sum =ᶠ[𝓝 (0 : P)] (0 : P → ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : P) zero_lt_one] with v hv
    rw [hsum, h v hv]
    rfl
  apply hc
  apply Subtype.ext
  funext i
  ext v
  have hz := (hh.iteratedFDeriv ℝ i.val).self_of_nhds
  have hd := congrArg (fun d : P [×i.val]→L[ℝ] ℝ ↦ d v) hz
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace] at hd
  have hi (σ : Equiv.Perm (Fin i.val)) :
      p i.val (fun j ↦ v (σ j)) = c.val i v := by
    rw [show p i.val = c.val i by simp [p, i.isLt]]
    exact c.property i σ v
  have hd' : (Fintype.card (Equiv.Perm (Fin i.val)) : ℝ) * c.val i v = 0 := by
    change _ = iteratedFDeriv ℝ i.val (fun _ : P ↦ (0 : ℝ)) 0 v at hd
    simpa only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, iteratedFDeriv_fun_zero, Pi.zero_apply, zero_apply] using hd
  exact (mul_eq_zero.mp hd').resolve_left (by exact_mod_cast Fintype.card_pos.ne')

private theorem jetEval_scale {k : ℕ} (a : ℝ) (c : symmetricJets P k) (v : P) :
    jetEval (a • c) v = a * jetEval c v := by
  simp only [jetEval, Finset.mul_sum]
  rfl

/- A uniform sign ball follows from compactness of the unit sphere of Taylor coefficients. -/
private theorem jet_ball [FiniteDimensional ℝ P] (k : ℕ) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧
      ∀ c : symmetricJets P k, c ≠ 0 →
        ∃ v : P, ∃ σ : ℝ, ‖σ‖ = 1 ∧ Metric.ball v δ ⊆ Metric.ball 0 1 ∧
          ∀ u ∈ Metric.ball v δ, b * ‖c‖ ≤ σ * jetEval c u := by
  classical
  letI (i : Fin k) : FiniteDimensional ℝ (P [×i.val]→L[ℝ] ℝ) :=
    multilinear_finiteDimensional i.val
  let S := Metric.sphere (0 : symmetricJets P k) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have local_ball (c : S) : ∃ v : P, ∃ σ δ b : ℝ, ‖σ‖ = 1 ∧ 0 < δ ∧ 0 < b ∧
      Metric.ball v δ ⊆ Metric.ball 0 1 ∧
      ∀ c' ∈ Metric.ball c.val δ, ∀ u ∈ Metric.ball v δ, b ≤ σ * jetEval c' u := by
    have hc : ‖c.val.val‖ = 1 := by
      have hp : c.val ∈ Metric.sphere (0 : symmetricJets P k) 1 := c.property
      rw [Metric.mem_sphere] at hp
      change dist c.val.val (0 : ∀ i : Fin k, P [×i.val]→L[ℝ] ℝ) = 1 at hp
      simpa only [dist_zero_right] using hp
    obtain ⟨v, hv, hv'⟩ := jetEval_nonzero (show c.val ≠ 0 from fun h ↦ by simpa [h] using hc)
    let σ : ℝ := if 0 < jetEval c.val v then 1 else -1
    have hσ : ‖σ‖ = 1 := by dsimp [σ]; split <;> norm_num
    have hpos : 0 < σ * jetEval c.val v := by
      dsimp [σ]
      split
      · rename_i h
        simpa using h
      · rename_i h
        simp only [neg_one_mul, neg_pos]
        exact lt_of_le_of_ne (le_of_not_gt h) hv' 
    let b := σ * jetEval c.val v / 2
    have hb : 0 < b := by dsimp [b]; positivity
    let A := (fun p : symmetricJets P k × P ↦ σ * jetEval p.1 p.2) ⁻¹' Ioi b ∩
      Prod.snd ⁻¹' Metric.ball (0 : P) 1
    have hA : IsOpen A := ((isOpen_Ioi.preimage (continuous_const.mul (jetEval_continuous k))).inter
      (Metric.isOpen_ball.preimage continuous_snd))
    have hp : (c.val, v) ∈ A := ⟨by change b < σ * jetEval c.val v; dsimp [b]; linarith, hv⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds hp)
    have hB {a : symmetricJets P k} {u : P} (ha : a ∈ Metric.ball c.val δ)
        (hu : u ∈ Metric.ball v δ) : (a, u) ∈ A :=
      hsub (Metric.mem_ball.mpr (max_lt_iff.mpr ⟨ha, hu⟩))
    exact ⟨v, σ, δ, b, hσ, hδ, hb, fun u hu ↦ (hB (Metric.mem_ball_self hδ) hu).2,
      fun a ha u hu ↦ (show b < σ * jetEval a u from (hB ha hu).1).le⟩
  choose v σ δ b hσ hδ hb hin hlocal using local_ball
  obtain ⟨s, hs⟩ := hS.elim_nhds_subcover'
    (fun c hc ↦ Metric.ball c (δ ⟨c, hc⟩)) (fun c hc ↦ Metric.ball_mem_nhds _ (hδ ⟨c, hc⟩))
  have hmin (s : Finset S) :
      ∃ δ₀ b₀ : ℝ, 0 < δ₀ ∧ 0 < b₀ ∧ ∀ a ∈ s, δ₀ ≤ δ a ∧ b₀ ≤ b a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 1, zero_lt_one, zero_lt_one, by simp⟩
    | insert a s ha ih =>
      obtain ⟨δ₀, b₀, hδ₀, hb₀, hle⟩ := ih
      refine ⟨min (δ a) δ₀, min (b a) b₀, lt_min (hδ a) hδ₀, lt_min (hb a) hb₀, ?_⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ⟨min_le_left _ _, min_le_left _ _⟩
      · exact ⟨(min_le_right _ _).trans (hle _ hc).1, (min_le_right _ _).trans (hle _ hc).2⟩
  obtain ⟨δ₀, b₀, hδ₀, hb₀, hmins⟩ := hmin s
  refine ⟨δ₀, b₀, hδ₀, hb₀, fun c hc ↦ ?_⟩
  let a : symmetricJets P k := ‖c.val‖⁻¹ • c
  have hcn : 0 < ‖c.val‖ := norm_pos_iff.mpr (fun h ↦ hc (Subtype.ext h))
  have ha : a ∈ S := by
    rw [Metric.mem_sphere]
    change dist (‖c.val‖⁻¹ • c.val) (0 : ∀ i : Fin k, P [×i.val]→L[ℝ] ℝ) = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hcn.le),
      inv_mul_cancel₀ hcn.ne']
  obtain ⟨j, hj, haj⟩ := mem_iUnion₂.mp (hs ha)
  refine ⟨v j, σ j, hσ j, (Metric.ball_subset_ball (hmins j hj).1).trans (hin j), ?_⟩
  intro u hu
  have hh := (hmins j hj).2.trans
    (hlocal j a haj u (Metric.ball_subset_ball (hmins j hj).1 hu))
  have hfinal := mul_le_mul_of_nonneg_right hh hcn.le
  rw [show a = ‖c.val‖⁻¹ • c from rfl, jetEval_scale] at hfinal
  calc
    _ ≤ _ := hfinal
    _ = σ j * jetEval c u := by
      rw [mul_comm ‖c.val‖⁻¹, mul_assoc, mul_assoc, inv_mul_cancel₀ hcn.ne', mul_one]

end TaylorJets

private theorem balance_scale (m d k : ℕ) (hmk : m < k) {θ τ C₀ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hθk : θ ≤ ((k : ℝ) - m) / (k + d))
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b D : ℝ, 0 ≤ a → a ≤ b →
      (∀ t : ℝ, 0 < t → t ≤ τ → D ≤ C₀ * (a / t ^ (d + m) + b * t ^ (k - m))) →
        D ≤ C * a ^ θ * b ^ (1 - θ) := by
  refine ⟨C₀ * ((τ ^ (d + m))⁻¹ + 1), by positivity, fun a b D ha hab hD ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · simp only [Real.zero_rpow hθ.ne', mul_zero, zero_mul]
    by_contra! h
    by_cases hb : b = 0
    · have hh : D ≤ 0 := by simpa [hb] using hD τ hτ le_rfl
      exact hh.not_gt h
    let t := min τ (D / (2 * C₀ * b))
    have hb' : 0 < b := lt_of_le_of_ne hab (Ne.symm hb)
    have ht : 0 < t := lt_min hτ (by positivity)
    have htτ : t ≤ τ := min_le_left _ _
    have hpow : t ^ (k - m) ≤ t := by
      calc
        _ ≤ t ^ 1 := pow_le_pow_of_le_one ht.le (htτ.trans hτ₁)
          (Nat.succ_le_iff.mpr (Nat.sub_pos_of_lt hmk))
        _ = _ := pow_one t
    have ht' : t * (2 * C₀ * b) ≤ D :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hbound := hD t ht htτ
    simp only [zero_div, zero_add] at hbound
    have hD' := hbound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hb'.le) hC₀.le)
    linarith
  have hb := ha.trans_le hab
  let u := a / b
  let s : ℝ := (k + d : ℕ)
  let q := u ^ (1 / s)
  have hs : 0 < s := by
    dsimp [s]
    exact_mod_cast (show 0 < k + d by omega)
  have hu : 0 < u := div_pos ha hb
  have hu₁ : u ≤ 1 := (div_le_one hb).mpr hab
  have hq : 0 < q := Real.rpow_pos_of_pos hu _
  have hq₁ : q ≤ 1 := Real.rpow_le_one hu.le hu₁ (by positivity)
  let t := τ * q
  have ht : 0 < t := mul_pos hτ hq
  have htτ : t ≤ τ := mul_le_of_le_one_right hτ.le hq₁
  have hqs : q ^ (k + d) = u := by
    rw [← Real.rpow_natCast, show (↑(k + d) : ℝ) = s from rfl, show q = u ^ (1 / s) from rfl, ← Real.rpow_mul hu.le,
      one_div_mul_cancel hs.ne', Real.rpow_one]
  have hqβ : q ^ (k - m) ≤ u ^ θ := by
    rw [← Real.rpow_natCast, show q = u ^ (1 / s) from rfl, ← Real.rpow_mul hu.le]
    apply Real.rpow_le_rpow_of_exponent_ge' hu.le hu₁ hθ.le
    simpa [s, Nat.cast_sub hmk.le, one_div, div_eq_mul_inv, mul_comm] using hθk
  have hqa : a = b * q ^ (k - m) * q ^ (d + m) := by
    rw [mul_assoc, ← pow_add, show k - m + (d + m) = k + d by omega, hqs]
    exact (mul_div_cancel₀ a hb.ne').symm
  have hp : b * u ^ θ = a ^ θ * b ^ (1 - θ) := by
    rw [show u = a / b from rfl, Real.div_rpow ha.le hb.le]
    rw [show 1 - θ = 1 + -θ by ring, Real.rpow_add hb, Real.rpow_one, Real.rpow_neg hb.le]
    ring
  have hterm : a / t ^ (d + m) = (τ ^ (d + m))⁻¹ * (b * q ^ (k - m)) := by
    rw [show t = τ * q from rfl, mul_pow, hqa]
    field_simp
    <;> ring
  have hpow : τ ^ (k - m) ≤ 1 := pow_le_one₀ hτ.le hτ₁
  have htterm : b * t ^ (k - m) ≤ b * q ^ (k - m) := by
    rw [show t = τ * q from rfl, mul_pow]
    gcongr
    exact mul_le_of_le_one_left (pow_nonneg hq.le _) hpow
  calc
    D ≤ C₀ * (a / t ^ (d + m) + b * t ^ (k - m)) := hD t ht htτ
    _ ≤ C₀ * (((τ ^ (d + m))⁻¹ + 1) * (b * q ^ (k - m))) := by
      rw [hterm, add_mul, one_mul]
      gcongr
    _ ≤ C₀ * (((τ ^ (d + m))⁻¹ + 1) * (b * u ^ θ)) := by gcongr
    _ = _ := by rw [hp]; ring


private theorem interpolationOrder (m d : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ k : ℕ, m < k ∧ θ ≤ ((k : ℝ) - m) / (k + d) := by
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ₁
  obtain ⟨l, hl⟩ := exists_nat_gt ((θ * d + m) / (1 - θ))
  refine ⟨max l (m + 1), lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _), ?_⟩
  have hlk : (l : ℝ) ≤ (↑(max l (m + 1)) : ℝ) := by exact_mod_cast le_max_left l (m + 1)
  have hk : (m : ℝ) < (↑(max l (m + 1)) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right l (m + 1)))
  have hk₀ : 0 ≤ (↑(max l (m + 1)) : ℝ) := Nat.cast_nonneg _
  have hm₀ : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hd₀ : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  apply (le_div_iff₀ (by linarith)).mpr
  have h := (div_lt_iff₀ hpos).mp (hl.trans_le hlk)
  linarith


section ChartBall

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (Model d) M] [IsManifold (𝓘(ℝ, Model d)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]

set_option maxHeartbeats 2000000 in
private theorem kernel_chart_ball (g : SmoothMetric d M) (hμ : IsRiemannianVolume g μ)
    (p : M × M) (z : Model d × Model d) (R : ℝ)
    (hR : Metric.closedBall z R ⊆
      (extChartAt ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) p).target) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : Model d × Model d, ∀ t > (0 : ℝ),
      Metric.ball a t ⊆ Metric.closedBall z R →
      ∀ (F : C(M × M, ℝ)) (T : ComplexL2 μ →L[ℂ] ComplexL2 μ),
        HasIntegralKernel μ T F →
      ∀ σ b : ℝ, ‖σ‖ = 1 → 0 ≤ b →
      (∀ w ∈ Metric.ball a t, b ≤ σ * kernelChart p (⇑F) w) →
        b * (c * t ^ d) ≤ ‖T‖ := by
  let I := 𝓘(ℝ, Model d)
  let e₁ := extChartAt I p.1
  let e₂ := extChartAt I p.2
  have hpair : Metric.closedBall z.1 R ×ˢ Metric.closedBall z.2 R ⊆ e₁.target ×ˢ e₂.target := by
    have h := hR
    rw [extChartAt_prod, PartialEquiv.prod_target, ← closedBall_prod_same z.1 z.2] at h
    exact h
  by_cases hz : 0 ≤ R
  · have hzne : (Metric.closedBall z.1 R ×ˢ Metric.closedBall z.2 R).Nonempty :=
      ⟨z, Metric.mem_closedBall_self hz, Metric.mem_closedBall_self hz⟩
    obtain ⟨hR₁, hR₂⟩ := (Set.prod_subset_prod_iff' hzne).mp hpair
    obtain ⟨c₁, hc₁, hv₁⟩ := chart_measure_lower μ g hμ p.1 _
      (isCompact_closedBall z.1 R) hR₁
    obtain ⟨c₂, hc₂, hv₂⟩ := chart_measure_lower μ g hμ p.2 _
      (isCompact_closedBall z.2 R) hR₂
    let c := min c₁ c₂
    have hc : 0 < c := lt_min hc₁ hc₂
    refine ⟨c, hc, fun a t ht htR F T hT σ b hσ hb hbnd ↦ ?_⟩
    let U := e₁.source ∩ e₁ ⁻¹' Metric.ball a.1 t
    let V := e₂.source ∩ e₂ ⁻¹' Metric.ball a.2 t
    have hproj : Metric.ball a.1 t ×ˢ Metric.ball a.2 t ⊆
        Metric.closedBall z.1 R ×ˢ Metric.closedBall z.2 R := by
      rwa [ball_prod_same, closedBall_prod_same]
    have hane : (Metric.ball a.1 t ×ˢ Metric.ball a.2 t).Nonempty :=
      ⟨a, Metric.mem_ball_self ht, Metric.mem_ball_self ht⟩
    obtain ⟨hU, hV⟩ := (Set.prod_subset_prod_iff' hane).mp hproj
    have hu : c * t ^ d ≤ μ.real U :=
      (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (pow_nonneg ht.le d)).trans
        (hv₁ a.1 t ht hU)
    have hv : c * t ^ d ≤ μ.real V :=
      (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (pow_nonneg ht.le d)).trans
        (hv₂ a.2 t ht hV)
    have hm₁ : MeasurableSet U := ((continuousOn_extChartAt (I := I) p.1).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) p.1) Metric.isOpen_ball).measurableSet
    have hm₂ : MeasurableSet V := ((continuousOn_extChartAt (I := I) p.2).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) p.2) Metric.isOpen_ball).measurableSet
    have hvol : 0 < c * t ^ d := mul_pos hc (pow_pos ht _)
    have hpoint (x : M) (hx : x ∈ U) (y : M) (hy : y ∈ V) : b ≤ σ * F (x, y) := by
      have h := hbnd (e₁ x, e₂ y) (by rw [← ball_prod_same]; exact ⟨hx.2, hy.2⟩)
      simp only [kernelChart, Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe_symm,
        PartialEquiv.prod_coe, Prod.map_apply] at h
      change b ≤ σ * F (e₁.symm (e₁ x), e₂.symm (e₂ y)) at h
      simpa only [e₁.left_inv hx.1, e₂.left_inv hy.1] using h
    have hrect := kernel_rectangle F T hT hm₁ hm₂ (hvol.trans_le hu) (hvol.trans_le hv) hσ hpoint
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hb) hrect
    calc
      _ = Real.sqrt (c * t ^ d) * Real.sqrt (c * t ^ d) := (Real.mul_self_sqrt hvol.le).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · refine ⟨1, zero_lt_one, fun a t ht hsub ↦ ?_⟩
    have h : dist a z ≤ R := hsub (Metric.mem_ball_self ht)
    exact (hz (dist_nonneg.trans h)).elim

end ChartBall


section ChartEstimates

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Model d) M]
  [IsManifold (𝓘(ℝ, Model d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasure μ]

private theorem chartInterpolation
    (g : SmoothMetric d M) (hμ : IsRiemannianVolume g μ) (p : M × M)
    (z : Model d × Model d) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : Metric.closedBall z R ⊆
      (extChartAt ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) p).target)
    (m : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ k : ℕ, m ≤ k ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (F : C(M × M, ℝ)) (T : ComplexL2 μ →L[ℂ] ComplexL2 μ),
        ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ F →
        HasIntegralKernel μ T F →
        ∀ H : ℝ, (∀ w ∈ Metric.closedBall z R,
            ‖iteratedFDeriv ℝ k (kernelChart p (⇑F)) w‖ ≤ H) →
          ∀ w ∈ Metric.closedBall z r, ‖iteratedFDeriv ℝ m (kernelChart p (⇑F)) w‖ ≤
            C * ‖T‖ ^ θ * (max ‖T‖ H) ^ (1 - θ) := by
  obtain ⟨_ | k, hmk, hθk⟩ := interpolationOrder m d hθ hθ₁
  · omega
  refine ⟨k + 1, hmk.le, ?_⟩
  let P := Model d × Model d
  let I := (𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))
  let U := (extChartAt I p).target
  let τ := min 1 (R - r)
  have hτ : 0 < τ := lt_min zero_lt_one (sub_pos.mpr hrR)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  obtain ⟨c, hc, hball⟩ := kernel_chart_ball μ g hμ p z R hR
  obtain ⟨δ, b, hδ, hb, hjet⟩ := jet_ball (P := P) (k + 1)
  let W := c * δ ^ d
  have hW : 0 < W := mul_pos hc (pow_pos hδ _)
  let C₀ := (Nat.factorial m : ℝ) / b * max W⁻¹ 1
  have hC₀ : 0 < C₀ := mul_pos (div_pos (by positivity) hb)
    (zero_lt_one.trans_le (le_max_right _ _))
  obtain ⟨C, hC, hscale⟩ := balance_scale m d (k + 1) hmk hθ hθ₁ hθk hτ hτ₁ hC₀
  refine ⟨C, hC, fun F T hF hT H hH w hw ↦ ?_⟩
  let f := kernelChart (d := d) p (⇑F)
  let B := max ‖T‖ H
  have hB : 0 ≤ B := (norm_nonneg T).trans (le_max_left _ _)
  have hU : IsOpen U := isOpen_extChartAt_target (I := I) p
  have hf : ContDiffOn ℝ ∞ f U := kernelChart_smooth p hF
  have hwU : w ∈ U := hR (Metric.closedBall_subset_closedBall hrR.le hw)
  apply hscale ‖T‖ B ‖iteratedFDeriv ℝ m f w‖ (norm_nonneg _) (le_max_left _ _)
  intro t ht htτ
  have htr : t ≤ R - r := htτ.trans (min_le_right _ _)
  let J : symmetricJets P (k + 1) :=
    ⟨fun i ↦ ((Nat.factorial i.val : ℝ)⁻¹ * t ^ i.val) • iteratedFDeriv ℝ i.val f w,
      fun i σ v ↦ by
        change (((Nat.factorial i.val : ℝ)⁻¹ * t ^ i.val) •
          iteratedFDeriv ℝ i.val f w) (v ∘ σ) =
          (((Nat.factorial i.val : ℝ)⁻¹ * t ^ i.val) • iteratedFDeriv ℝ i.val f w) v
        simp only [smul_apply, iterated_perm hU hf hwU]⟩
  have hD : (t ^ m / (Nat.factorial m : ℝ)) * ‖iteratedFDeriv ℝ m f w‖ ≤ ‖J‖ := by
    have h := norm_le_pi_norm J.val ⟨m, hmk⟩
    change ‖((Nat.factorial m : ℝ)⁻¹ * t ^ m) • iteratedFDeriv ℝ m f w‖ ≤ ‖J‖ at h
    have hs : 0 ≤ (Nat.factorial m : ℝ)⁻¹ * t ^ m :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg ht.le m)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, div_eq_inv_mul] using h
  have hseg (u : P) (hu : ‖u‖ ≤ 1) (s : ℝ) (hs : s ∈ Icc 0 t) :
      w + s • u ∈ Metric.closedBall z R := by
    change dist (w + s • u) z ≤ R
    calc
      _ ≤ dist (w + s • u) w + dist w z := dist_triangle _ _ _
      _ = s * ‖u‖ + dist w z := by
        rw [dist_eq_norm (w + s • u) w, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hs.1]
      _ ≤ t + r := add_le_add ((mul_le_of_le_one_right hs.1 hu).trans hs.2) hw
      _ ≤ R := by linarith
  have hrem (u : P) (hu : ‖u‖ ≤ 1) : ‖f (w + t • u) - jetEval J u‖ ≤ B * t ^ (k + 1) := by
    have h := taylor_segment hU hf w u ht hu (fun s hs ↦ hR (hseg u hu s hs))
      k B hB (fun s hs ↦ (hH _ (hseg u hu s hs)).trans (le_max_right _ _))
    simpa [jetEval, J, smul_apply, smul_eq_mul] using h
  -- Test the operator on the chart rectangle where the Taylor polynomial has fixed sign.
  have hJ : b * ‖J‖ ≤ ‖T‖ / (W * t ^ d) + B * t ^ (k + 1) := by
    by_cases hsmall : b * ‖J‖ ≤ B * t ^ (k + 1)
    · exact hsmall.trans (le_add_of_nonneg_left (div_nonneg (norm_nonneg _) (by positivity)))
    · have hval : 0 < b * ‖J‖ - B * t ^ (k + 1) := sub_pos.mpr (lt_of_not_ge hsmall)
      have hne : J ≠ 0 := by
        intro h
        apply hsmall
        simpa [h] using mul_nonneg hB (pow_nonneg ht.le (k + 1))
      obtain ⟨v, σ, hσ, hv, hV⟩ := hjet J hne
      let a := w + t • v
      have hrescale {y : P} (hy : y ∈ Metric.ball a (δ * t)) :
          ∃ u ∈ Metric.ball v δ, y = w + t • u := by
        let u := t⁻¹ • (y - w)
        have heq : w + t • u = y := by
          rw [show u = t⁻¹ • (y - w) from rfl, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
          abel
        refine ⟨u, ?_, heq.symm⟩
        have hdist : dist y a = t * dist u v := by
          rw [← heq, show a = w + t • v from rfl, dist_eq_norm, dist_eq_norm,
            add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        have hh : dist y a < δ * t := hy
        rw [hdist, mul_comm δ t] at hh
        exact (mul_lt_mul_iff_right₀ ht).mp hh
      have hsub : Metric.ball a (δ * t) ⊆ Metric.closedBall z R := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := hrescale hy
        refine hseg u ?_ t (right_mem_Icc.mpr ht.le)
        have h := hv hu
        exact (show ‖u‖ < 1 from by simpa [Metric.mem_ball, dist_zero_right] using h).le
      have hpoint (y : P) (hy : y ∈ Metric.ball a (δ * t)) :
          b * ‖J‖ - B * t ^ (k + 1) ≤ σ * f y := by
        obtain ⟨u, hu, rfl⟩ := hrescale hy
        have hu' : ‖u‖ ≤ 1 :=
          (show ‖u‖ < 1 from by simpa [Metric.mem_ball, dist_zero_right] using hv hu).le
        have he : σ * (jetEval J u - f (w + t • u)) ≤ B * t ^ (k + 1) := calc
          _ ≤ ‖σ * (jetEval J u - f (w + t • u))‖ := le_abs_self _
          _ = ‖f (w + t • u) - jetEval J u‖ := by rw [norm_mul, hσ, one_mul, norm_sub_rev]
          _ ≤ _ := hrem u hu'
        linarith [hV u hu]
      have h := hball a (δ * t) (mul_pos hδ ht) hsub F T hT σ _ hσ hval.le hpoint
      have hWt : c * (δ * t) ^ d = W * t ^ d := by
        simp only [W, mul_pow, mul_assoc]
      rw [hWt] at h
      have hh := (le_div_iff₀ (mul_pos hW (pow_pos ht d))).mpr h
      linarith
  have hmul : b * (t ^ m / (Nat.factorial m : ℝ) * ‖iteratedFDeriv ℝ m f w‖) ≤
      ‖T‖ / (W * t ^ d) + B * t ^ (k + 1) :=
    (mul_le_mul_of_nonneg_left hD hb.le).trans hJ
  have ht' : 0 < t ^ m := pow_pos ht _
  have hfact : 0 < (Nat.factorial m : ℝ) := by positivity
  have h₁ : ‖iteratedFDeriv ℝ m f w‖ ≤
      ((Nat.factorial m : ℝ) / b) * (W⁻¹ * (‖T‖ / t ^ (d + m)) + B * t ^ (k + 1 - m)) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < b * (t ^ m / (Nat.factorial m : ℝ)) by positivity)
    calc
      _ = b * (t ^ m / (Nat.factorial m : ℝ) * ‖iteratedFDeriv ℝ m f w‖) := by ring
      _ ≤ _ := hmul
      _ = _ := by
        have hpow : t ^ (k + 1) = t ^ (k + 1 - m) * t ^ m := by
          rw [← pow_add, show k + 1 - m + m = k + 1 by omega]
        rw [hpow, pow_add t d m]
        field_simp
        <;> ring
  refine h₁.trans ?_
  unfold C₀
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hfact.le hb.le)
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (div_nonneg (norm_nonneg _) (pow_nonneg ht.le _))) ?_
  calc
    _ = 1 * (B * t ^ (k + 1 - m)) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg hB (pow_nonneg ht.le _))

private theorem kernelChart_derivatives (K : C(M × M, ℝ))
    (hK : ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ K)
    (p : M × M) (D : Set (Model d × Model d)) (hD : IsCompact D)
    (hsub : D ⊆ (extChartAt ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) p).target)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ComplexL2 μ →L[ℂ] ComplexL2 μ) w, w ∈ D →
      ‖iteratedFDeriv ℝ m (kernelChart p (⇑(sandwichKernel μ K B))) w‖ ≤ C * ‖B‖ := by
  let G := kernelChart (d := d) p (kernelCLM μ K)
  have hG : ContDiffOn ℝ ∞ G
      (extChartAt ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) p).target :=
    kernelChart_smooth (d := d) p (kernelCLM_smooth μ K hK)
  have hU := isOpen_extChartAt_target (I := (𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) p
  have hcd : ∀ w ∈ (extChartAt ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) p).target,
      ContDiffAt ℝ ∞ G w := fun w hw ↦ (hG w hw).contDiffAt (hU.mem_nhds hw)
  have hc : ContinuousOn (iteratedFDeriv ℝ m G)
      (extChartAt ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) p).target :=
    fun w hw ↦ ((hcd w hw).continuousAt_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))).continuousWithinAt
  obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn (hc.mono hsub)
  refine ⟨max 0 C, le_max_left _ _, fun B w hw ↦ ?_⟩
  change ‖iteratedFDeriv ℝ m (fun x ↦ G x B) w‖ ≤ _
  rw [mul_comm (max 0 C)]
  exact (norm_iteratedFDeriv_clm_apply_const (hcd w (hsub hw)) (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))).trans
    (mul_le_mul_of_nonneg_left ((hC w hw).trans (le_max_right _ _)) (norm_nonneg _))

private theorem sandwichKernel_smooth (K : C(M × M, ℝ))
    (hK : ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ K)
    (B : ComplexL2 μ →L[ℂ] ComplexL2 μ) :
    ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞
      (sandwichKernel μ K B) := by
  change ContMDiff _ _ _ (fun p ↦ kernelCLM μ K p B)
  exact (kernelCLM_smooth μ K hK).clm_apply contMDiff_const

end ChartEstimates

private theorem geometric_interpolation {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ q ^ θ * (4 : ℝ) ^ (1 - θ) < 1 := by
  let a := -Real.log q
  let b := Real.log 4
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq hq₁)
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hab : 0 < a + b := add_pos ha hb
  let θ := (a / 2 + b) / (a + b)
  have hθ : 0 < θ := div_pos (by linarith) hab
  have hθ₁ : θ < 1 := (div_lt_one hab).mpr (by linarith)
  refine ⟨θ, hθ, hθ₁, ?_⟩
  rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos (by norm_num : 0 < (4 : ℝ)),
    ← Real.exp_add]
  apply Real.exp_lt_one_iff.mpr
  rw [show Real.log q = -a by simp [a]]
  change -a * θ + b * (1 - θ) < 0
  have hmul : θ * (a + b) = a / 2 + b := div_mul_cancel₀ _ hab.ne'
  nlinarith

section Assemble

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Model d) M]
  [IsManifold (𝓘(ℝ, Model d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasure μ]

private theorem smooth_kernel_series
    (F : ℕ → C(M × M, ℝ))
    (hF : ∀ j, ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ (F j))
    (h : ∀ p : M × M, ∃ r : ℝ, 0 < r ∧
      let e := extChartAt ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) p
      Metric.ball (e p) r ⊆ e.target ∧ ∀ m : ℕ, ∃ v : ℕ → ℝ, Summable v ∧
        ∀ j w, w ∈ Metric.ball (e p) r →
          ‖iteratedFDeriv ℝ m (kernelChart p (⇑(F j))) w‖ ≤ v j) :
    ∃ L : C(M × M, ℝ),
      ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ L ∧
      HasSum F L := by
  let L₀ : M × M → ℝ := fun p ↦ ∑' j, F j p
  have hL : ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ L₀ := by
    intro p
    let I := (𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))
    let e := extChartAt I p
    obtain ⟨r, hr, ht, hb⟩ := h p
    choose v hv hbound using hb
    have hp : e p ∈ Metric.ball (e p) r := Metric.mem_ball_self hr
    have hlocal := contDiffOn_tsum_local Metric.isOpen_ball
      (convex_ball (e p) r).isPreconnected
      (fun j ↦ kernelChart p (⇑(F j))) (fun j ↦ (kernelChart_smooth p (hF j)).mono ht)
      v hv hbound
    have hs := (isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source (I := I) p)
    have he := (contMDiffOn_extChartAt (I := I) (x := p) (n := ∞)).contMDiffAt (by simpa only [← extChartAt_source I] using hs)
    refine ((hlocal.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).comp_contMDiffAt he).congr_of_eventuallyEq ?_
    filter_upwards [hs] with q hq
    change (∑' j, F j q) = ∑' j, F j (e.symm (e q))
    rw [e.left_inv hq]
  let L : C(M × M, ℝ) := ⟨L₀, hL.continuous⟩
  refine ⟨L, hL, ?_⟩
  change Tendsto (fun s : Finset ℕ ↦ ∑ j ∈ s, F j) atTop (𝓝 L)
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  apply tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
  intro u hu p
  let I := (𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))
  let e := extChartAt I p
  obtain ⟨r, hr, _, hb⟩ := h p
  obtain ⟨v, hv, hv₀⟩ := hb 0
  have hU : e.source ∩ e ⁻¹' Metric.ball (e p) r ∈ 𝓝 p := by
    refine inter_mem (extChartAt_source_mem_nhds p) ?_
    exact ((continuousOn_extChartAt p p (mem_extChartAt_source p)).continuousAt
      (extChartAt_source_mem_nhds p)).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  refine ⟨_, hU, ?_⟩
  have hnorm : ∀ j w, w ∈ Metric.ball (e p) r → ‖kernelChart p (⇑(F j)) w‖ ≤ v j := by
    intro j w hw
    simpa only [norm_iteratedFDeriv_zero] using hv₀ j w hw
  filter_upwards [tendstoUniformlyOn_tsum hv hnorm u hu] with s hs q hq
  have hsz := hs (e q) hq.2
  change ((∑' j, F j (e.symm (e q))), (∑ j ∈ s, F j (e.symm (e q)))) ∈ u at hsz
  rw [e.left_inv hq.1] at hsz
  simpa [L, L₀] using hsz

end Assemble

theorem OMA.solution : type_of% @OMA.S_mo_423746.main := by
  intro d M _ _ _ _ _ _ _ _ g μ _ hμ K hK hsymm hnonneg A hAk hA n hn
  let s : ℝ := 1 / (n : ℝ)
  have hs : 0 < s := one_div_pos.mpr (by exact_mod_cast hn)
  have hs₂ : s ≤ 2 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact (one_div_le_one_div_of_le zero_lt_one hn').trans (by norm_num)
  let q := (1 / 2 : ℝ) ^ s
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  obtain ⟨θ, hθ, hθ₁, hrate⟩ := geometric_interpolation hq hq₁
  let K₀ : C(M × M, ℝ) := ⟨K, hK.continuous⟩
  let B := cutoffSeq A s
  let D (j : ℕ) := B (j + 1) - B j
  let S (j : ℕ) := A * B j * A
  let P (j : ℕ) := sandwichKernel μ K₀ (B j)
  let F (j : ℕ) := sandwichKernel μ K₀ (D j)
  have hB (j : ℕ) : B j ∈ realOperators μ :=
    cutoffSeq_mem (kernel_mem_realOperators hAk hA.isSelfAdjoint) s j
  have hP (j : ℕ) : HasIntegralKernel μ (S j) (P j) :=
    hasIntegralKernel_sandwich μ K₀ hA.isSelfAdjoint hAk (hB j)
  have hFk (j : ℕ) : HasIntegralKernel μ (A * D j * A) (F j) :=
    hasIntegralKernel_sandwich μ K₀ hA.isSelfAdjoint hAk (sub_mem (hB _) (hB _))
  have hF (j : ℕ) : ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ (F j) :=
    sandwichKernel_smooth μ K₀ hK _
  have hD (j : ℕ) : ‖D j‖ ≤ 5 * (4 : ℝ) ^ j := by
    refine (norm_sub_le _ _).trans ((add_le_add
      (cutoffSeq_growth A hs.le hs₂ (j + 1)) (cutoffSeq_growth A hs.le hs₂ j)).trans ?_)
    rw [pow_succ]
    ring_nf
    rfl
  have hT (j : ℕ) : ‖A * D j * A‖ ≤ 2 * q ^ j := by
    simpa only [D, B, mul_sub, sub_mul] using cutoffSeq_step A hA hs hs₂ j
  obtain ⟨L₁, hL₁, hsum⟩ := smooth_kernel_series F hF (by
    intro p
    let I := (𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))
    let e := extChartAt I p
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_extChartAt_target (I := I) p).mem_nhds (mem_extChartAt_target (I := I) p))
    let r := R / 4
    have hr : 0 < r := by dsimp [r]; positivity
    have hrR : r < R / 2 := by dsimp [r]; linarith
    have hbig : Metric.closedBall (e p) (R / 2) ⊆ e.target :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hsmall : Metric.ball (e p) r ⊆ e.target :=
      Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hrR.le).trans hbig)
    refine ⟨r, hr, hsmall, ?_⟩
    intro m
    obtain ⟨k, _, C, hC, hI⟩ := chartInterpolation μ g hμ p (e p) hr hrR hbig m hθ hθ₁
    obtain ⟨U, hU, hUb⟩ := kernelChart_derivatives μ K₀ hK p
      (Metric.closedBall (e p) (R / 2)) (isCompact_closedBall _ _) hbig k
    let V := max 2 (5 * U)
    have hV : 0 ≤ V := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
    let rate := q ^ θ * (4 : ℝ) ^ (1 - θ)
    have hrates : ‖rate‖ < 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hq.le _)
        (Real.rpow_nonneg (by norm_num) _))]
      exact hrate
    refine ⟨fun j ↦ (C * (2 : ℝ) ^ θ * V ^ (1 - θ)) * rate ^ j,
      (summable_geometric_of_norm_lt_one hrates).mul_left _, ?_⟩
    intro j w hw
    have hH : ∀ x ∈ Metric.closedBall (e p) (R / 2),
        ‖iteratedFDeriv ℝ k (kernelChart p (⇑(F j))) x‖ ≤ V * (4 : ℝ) ^ j := by
      intro x hx
      refine (hUb (D j) x hx).trans ?_
      calc
        U * ‖D j‖ ≤ U * (5 * (4 : ℝ) ^ j) := mul_le_mul_of_nonneg_left (hD j) hU
        _ = 5 * U * (4 : ℝ) ^ j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hmax : max ‖A * D j * A‖ (V * (4 : ℝ) ^ j) ≤ V * (4 : ℝ) ^ j := by
      apply max_le _ le_rfl
      refine (hT j).trans ?_
      exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hq.le (hq₁.le.trans (by norm_num)) _)
        (pow_nonneg hq.le _) hV
    refine (hI (F j) (A * D j * A) (hF j) (hFk j) _ hH w
      (Metric.ball_subset_closedBall hw)).trans ?_
    calc
      _ ≤ C * (2 * q ^ j) ^ θ * (V * (4 : ℝ) ^ j) ^ (1 - θ) := by
        gcongr
        exact hT j
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hq.le _),
          Real.mul_rpow hV (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _),
          ← Real.rpow_natCast_mul hq.le, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4),
          mul_comm (j : ℝ) θ, mul_comm (j : ℝ) (1 - θ),
          Real.rpow_mul_natCast hq.le, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)]
        dsimp [rate]
        rw [mul_pow]
        ring)
  let L := P 0 + L₁
  have hdiff (j : ℕ) : F j = P (j + 1) - P j := by
    ext p
    change kernelCLM μ K₀ p (D j) = kernelCLM μ K₀ p (B (j + 1)) - kernelCLM μ K₀ p (B j)
    exact map_sub _ _ _
  have hp : Tendsto P atTop (𝓝 L) := by
    have hts := (hsum.comp tendsto_finset_range).const_add (P 0)
    apply hts.congr'
    exact Eventually.of_forall fun j ↦ by
      change P 0 + ∑ i ∈ Finset.range j, F i = P j
      simp_rw [hdiff]
      rw [Finset.sum_range_sub, add_sub_cancel]
  refine ⟨L, (sandwichKernel_smooth μ K₀ hK (B 0)).add hL₁, ?_⟩
  rw [functionalRoot_eq_cfc A hA]
  exact hasIntegralKernel_limit μ S P _ L (cutoffSeq_tendsto A hA hs hs₂) hp hP
