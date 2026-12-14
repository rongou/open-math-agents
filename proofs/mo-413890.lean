import OMAStatements.S_mo_413890

/-!
A compact truncation converges in all Schwartz seminorms. This converts the
input function into ordinary bounded-region observations even when it grows
too quickly for an absolute Fourier integral. Normalized bumps and Lebesgue
differentiation recover a regular transform almost everywhere.

On a bounded frequency window an integrable density factors as a product of
two L² functions, giving the weighted estimate. Conversely Hahn–Banach
extends the functional on the weighted probes, and Hilbert space duality
gives an L² representing vector. Its product with the weight is integrable.
The recovered values identify the local representatives on overlapping balls.
-/
noncomputable section
open scoped SchwartzMap FourierTransform ENNReal Topology InnerProductSpace ComplexConjugate
open Set Metric Function Distribution FourierTransform MeasureTheory Filter

namespace OMA.S_mo_413890

theorem scale_le (n j : ℕ) : ‖scale n j‖ ≤ 1 := by
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans
    (by rw [mul_one]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]))

theorem scale_norm {n j : ℕ} (z : Space n) : ‖scale n j z‖ = ‖z‖ / ((j:ℝ)+1) := by
  simp [scale, norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < (j:ℝ)+1 by positivity),div_eq_mul_inv,mul_comm]

theorem cutoff_smooth {n : ℕ} (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (frequencyCutoff (n:=n) j) :=
  (baseWindow n).contDiff.comp (scale n j).contDiff

theorem cutoff_compact {n : ℕ} (j : ℕ) : HasCompactSupport (frequencyCutoff (n:=n) j) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) (2*((j:ℝ)+1)))
  intro z hz
  have h : scale n j z ∈ Function.support (baseWindow n) := hz
  rw [(baseWindow n).support_eq] at h
  change dist (scale n j z) 0 < 2 at h
  rw [dist_zero_right,scale_norm] at h
  simpa only [mem_closedBall,dist_zero_right] using ((div_lt_iff₀ (by positivity : 0 < (j:ℝ)+1)).mp h).le

theorem cutoff_one {n j : ℕ} {z : Space n} (h : ‖z‖ ≤ (j:ℝ)+1) : frequencyCutoff j z = 1 := by
  apply (baseWindow n).one_of_mem_closedBall
  change dist (scale n j z) 0 ≤ 1
  rw [dist_zero_right,scale_norm,div_le_one (by positivity)]
  exact h

theorem cutTest_apply {n : ℕ} (j : ℕ) (v : 𝓢(Space n, ℂ)) (z : Space n) :
    cutTest j v z = frequencyCutoff j z • v z :=
  SchwartzMap.smulLeftCLM_apply_apply ((cutoff_compact j).hasTemperateGrowth (cutoff_smooth j)) v z

theorem cutTest_compact {n : ℕ} (j : ℕ) (v : 𝓢(Space n, ℂ)) : HasCompactSupport (cutTest j v) := by
  change HasCompactSupport ((SchwartzMap.smulLeftCLM ℂ (frequencyCutoff j)) v)
  rw [SchwartzMap.smulLeftCLM_apply ((cutoff_compact j).hasTemperateGrowth (cutoff_smooth j))]
  exact (cutoff_compact j).smul_right

def derivativeBound (n i : ℕ) : ℝ :=
  SchwartzMap.seminorm ℝ 0 i ((baseWindow n).hasCompactSupport.toSchwartzMap (baseWindow n).contDiff)

theorem cutoff_derivative {n : ℕ} (j i : ℕ) (z : Space n) :
    ‖iteratedFDeriv ℝ i (frequencyCutoff j) z‖ ≤ derivativeBound n i := by
  change ‖iteratedFDeriv ℝ i ((baseWindow n) ∘ (scale n j)) z‖ ≤ _
  rw [(scale n j).iteratedFDeriv_comp_right ((baseWindow n).contDiff (n:=⊤)) z (by exact_mod_cast le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hprod : (∏ _ : Fin i, ‖scale n j‖) ≤ 1 := by simpa using pow_le_one₀ (norm_nonneg _) (scale_le n j) (n:=i)
  refine (mul_le_of_le_one_right (norm_nonneg _) hprod).trans ?_
  exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
    ((baseWindow n).hasCompactSupport.toSchwartzMap (baseWindow n).contDiff) i _

theorem tail_seminorm {n : ℕ} (k i : ℕ) (v : 𝓢(Space n, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, SchwartzMap.seminorm ℝ k i (cutTest j v - v) ≤ M/((j:ℝ)+1) := by
  let A (l : ℕ) := (i.choose l : ℝ) * derivativeBound n l
  let S (l : ℕ) := SchwartzMap.seminorm ℝ (k+1) (i-l) v
  let M := (∑ l ∈ Finset.range (i+1), A l * S l) + SchwartzMap.seminorm ℝ (k+1) i v
  have hD (l : ℕ) : 0 ≤ derivativeBound n l := apply_nonneg _ _
  have hA (l : ℕ) : 0 ≤ A l := mul_nonneg (Nat.cast_nonneg _) (hD l)
  have hM : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA l) (apply_nonneg _ _)) (apply_nonneg _ v)
  refine ⟨M,hM,fun j ↦ SchwartzMap.seminorm_le_bound ℝ _ _ _ (div_nonneg hM (by positivity)) ?_⟩
  intro z
  let R := (j:ℝ)+1
  have hR : 0 < R := by dsimp [R]; positivity
  by_cases hz : ‖z‖ < R
  · have he : (⇑(cutTest j v - v)) =ᶠ[𝓝 z] (fun _ ↦ (0:ℂ)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      change cutTest j v y - v y = 0
      rw [cutTest_apply,cutoff_one (le_of_lt hy),one_smul,sub_self]
    rw [(he.iteratedFDeriv (𝕜:=ℝ) i).eq_of_nhds]
    simpa using div_nonneg hM hR.le
  have hrz := le_of_not_gt hz
  have hprod : ‖iteratedFDeriv ℝ i (cutTest j v) z‖ ≤
      ∑ l ∈ Finset.range (i+1), A l * ‖iteratedFDeriv ℝ (i-l) v z‖ := by
    have eq : ⇑(cutTest j v) = fun y ↦ frequencyCutoff j y • v y := funext (cutTest_apply j v)
    rw [eq]
    refine (norm_iteratedFDeriv_smul_le (cutoff_smooth j) (v.smooth ⊤) z (show (i : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from mod_cast le_top)).trans ?_
    apply Finset.sum_le_sum
    intro l _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cutoff_derivative j l z)
      (Nat.cast_nonneg _)) (norm_nonneg _)
  have hv (l : ℕ) : (‖z‖^k * R) * ‖iteratedFDeriv ℝ l v z‖ ≤ SchwartzMap.seminorm ℝ (k+1) l v := by
    have aux := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrz (pow_nonneg (norm_nonneg z) k))
      (norm_nonneg (iteratedFDeriv ℝ l v z))
    exact aux.trans (by simpa only [pow_succ] using SchwartzMap.le_seminorm ℝ (k+1) l v z)
  have hd : ‖iteratedFDeriv ℝ i (cutTest j v - v) z‖ ≤
      ‖iteratedFDeriv ℝ i (cutTest j v) z‖ + ‖iteratedFDeriv ℝ i v z‖ := by
    change ‖iteratedFDeriv ℝ i ((⇑(cutTest j v)) - (⇑v)) z‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((cutTest j v).smooth i).contDiffAt (v.smooth i).contDiffAt]
    exact norm_sub_le _ _
  apply (le_div_iff₀ hR).2
  calc
    _ = (‖z‖^k * R) * ‖iteratedFDeriv ℝ i (cutTest j v - v) z‖ := by ring
    _ ≤ (‖z‖^k * R) * ((∑ l ∈ Finset.range (i+1), A l * ‖iteratedFDeriv ℝ (i-l) v z‖) +
        ‖iteratedFDeriv ℝ i v z‖) := mul_le_mul_of_nonneg_left (hd.trans (add_le_add hprod le_rfl)) (by positivity)
    _ ≤ _ := by
      rw [mul_add,Finset.mul_sum]
      apply add_le_add _ (hv i)
      apply Finset.sum_le_sum
      intro l _
      calc
        _ = A l * ((‖z‖^k * R) * ‖iteratedFDeriv ℝ (i-l) v z‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hv (i-l)) (hA l)

theorem cutoff_tendsto {n : ℕ} (v : 𝓢(Space n, ℂ)) : Tendsto (fun j ↦ cutTest j v) atTop (𝓝 v) := by
  apply ((schwartz_withSeminorms ℝ (Space n) ℂ).tendsto_nhds_atTop _ _).2
  rintro ⟨k,i⟩ ε hε
  obtain ⟨M,_,h⟩ := tail_seminorm k i v
  obtain ⟨N,hN⟩ := exists_nat_gt (M/ε)
  refine ⟨N,fun j hj ↦ (h j).trans_lt ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < (j:ℝ)+1)).2
  have s := (div_lt_iff₀ hε).1 hN
  have hj' : (N:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  nlinarith [mul_le_mul_of_nonneg_right hj' hε.le]

theorem integral_limit {n : ℕ} {F : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (rep : ∀ v : 𝓢(Space n, ℂ), HasCompactSupport v → F v = ∫ ξ, f ξ * v ξ)
    (v : 𝓢(Space n, ℂ)) :
    Tendsto (fun j : ℕ ↦ ∫ ξ, f ξ * (frequencyCutoff j ξ • v ξ)) atTop (𝓝 (F v)) := by
  have eq (j : ℕ) : F (cutTest j v) = ∫ ξ, f ξ * (frequencyCutoff j ξ • v ξ) := by
    rw [rep (cutTest j v) (cutTest_compact j v)]
    simp only [cutTest_apply]
  have ht : Tendsto (fun j ↦ F (cutTest j v)) atTop (𝓝 (F v)) := F.continuous.continuousAt.tendsto.comp (cutoff_tendsto v)
  exact ht.congr' (Eventually.of_forall eq)

theorem window_compact {n : ℕ} (j : ℕ) (y : Space n) :
    HasCompactSupport (windowValue j y) := by
  have h := ((narrow n j).hasCompactSupport_normed (μ := volume)).comp_homeomorph (Homeomorph.subLeft y)
  exact h.comp_left (g := Complex.ofReal) (by simp)

theorem window_smooth {n : ℕ} (j : ℕ) (y : Space n) :
    ContDiff ℝ (⊤ : ℕ∞) (windowValue j y) :=
  Complex.ofRealCLM.contDiff.comp ((narrow n j).contDiff_normed.comp (contDiff_const.sub contDiff_id))

theorem reading_tendsto {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (hf : represents T f) (v : 𝓢(Space n, ℂ)) :
    Tendsto (reading f v) atTop (𝓝 ((𝓕 T) v)) := by
  rw [TemperedDistribution.fourier_apply]
  unfold reading
  exact integral_limit hf (𝓕 v)

theorem sample_eq {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (hf : represents T f) (j : ℕ) (y : Space n) :
    sample f j y = (𝓕 T) (window j y) :=
  (reading_tendsto hf _).limUnder_eq

theorem recovers {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f g : Space n → ℂ}
    (hf : represents T f) (hg : LocallyIntegrable g volume) (hr : represents (𝓕 T) g) :
    ∀ᵐ y ∂volume, Tendsto (fun j ↦ sample f j y) atTop (𝓝 (g y)) := by
  have hsmall : Tendsto (fun j ↦ (narrow n j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ j in atTop, (narrow n j).rOut ≤ 2 * (narrow n j).rIn :=
    Eventually.of_forall (fun j ↦ by dsimp [narrow]; linarith)
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hsmall hratio hg] with y hy
  apply hy.congr'
  filter_upwards with j
  rw [sample_eq hf, hr (window j y) (window_compact j y), convolution_eq_swap]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    change ((narrow n j).normed volume (y-z)) • g z = g z * (((narrow n j).normed volume (y-z) : ℝ) : ℂ)
    rw [Complex.real_smul, mul_comm])

theorem data_criterion {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (hf : represents T f) :
    (∃ g, LocallyIntegrable g volume ∧ represents (𝓕 T) g) ↔
      LocallyIntegrable (recovered f) volume ∧
      ∀ v : 𝓢(Space n, ℂ), HasCompactSupport v →
        Tendsto (reading f v) atTop (𝓝 (∫ x, recovered f x * v x)) := by
  constructor
  · rintro ⟨g, hg, hr⟩
    have eq : recovered f =ᵐ[volume] g :=
      (recovers hf hg hr).mono fun _ hx ↦ hx.limUnder_eq
    refine ⟨hg.congr eq.symm, ?_⟩
    intro v hv
    have ht := reading_tendsto hf v
    rw [hr v hv] at ht
    convert ht using 2
    exact integral_congr_ae (eq.mono fun x h ↦ congrArg (· * v x) h)
  · rintro ⟨hg, h⟩
    exact ⟨recovered f, hg, fun v hv ↦ tendsto_nhds_unique (reading_tendsto hf v) (h v hv)⟩

/-- A quadratic bound on the observations produces an actual vector representing them. -/
theorem hilbert_factor {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : V →ₗ[ℂ] H) (B : V →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖B v‖ ≤ C * ‖A v‖) :
    ∃ u : H, ∀ v, B v = inner ℂ u (A v) := by
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have right (x : LinearMap.range A) : A (s x) = x := by
    exact congrArg Subtype.val (DFunLike.congr_fun hs x)
  let L := B.comp s
  have bound (x : LinearMap.range A) : ‖L x‖ ≤ C * ‖x‖ := by
    simpa [L, right x] using h (s x)
  let Lc := L.mkContinuous C bound
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq (LinearMap.range A) Lc
  refine ⟨(InnerProductSpace.toDual ℂ H).symm G, ?_⟩
  intro v
  rw [InnerProductSpace.toDual_symm_apply]
  have e : B (v - s (A.rangeRestrict v)) = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa [map_sub,right] using h (v - s (A.rangeRestrict v))
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (hG (A.rangeRestrict v)).symm

abbrev Hilb (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))

/-- Multiplication of a Schwartz probe by an L² weight. -/
def weighted {n : ℕ} (b : Hilb n) : 𝓢(Space n, ℂ) →ₗ[ℂ] Hilb n :=
  (((ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 ⊤ 2 b).comp
    (SchwartzMap.toLpCLM ℂ ℂ ⊤ volume)).toLinearMap

theorem coe_weighted {n : ℕ} (b : Hilb n) (v : 𝓢(Space n, ℂ)) :
    weighted b v =ᵐ[volume] fun x ↦ b x * v x := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) b (v.toLp ⊤ volume)
  filter_upwards [h,v.coeFn_toLp ⊤ volume] with x hx hv
  simpa [weighted,hv] using hx

theorem inner_weighted {n : ℕ} (a b : Hilb n) (v : 𝓢(Space n, ℂ)) :
    inner ℂ a (weighted b v) = ∫ x, inner ℂ (a x) (b x) * v x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_weighted b v] with x hx
  simp only [hx,RCLike.inner_apply']; ring

theorem weight_norm {n : ℕ} (q : Space n → ℂ) (x : Space n) :
    ‖rootWeight q x‖ = Real.sqrt ‖q x‖ := by simp [rootWeight]

theorem root_mem {n : ℕ} {q : Space n → ℂ} (hq : Integrable q volume) :
    MemLp (rootWeight q) 2 volume := by
  have hm : AEStronglyMeasurable (rootWeight q) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hq.aestronglyMeasurable.norm)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  simpa only [weight_norm, Real.sq_sqrt (norm_nonneg _)] using hq.norm

theorem square_factors {n : ℕ} {q : Space n → ℂ} (hq : Integrable q volume) :
    ∃ a : Hilb n, ∀ᵐ x ∂volume, q x = inner ℂ (a x) (((root_mem hq).toLp (rootWeight q)) x) := by
  let b := rootWeight q
  let u := fun x ↦ conj (q x / b x)
  have hb := root_mem hq
  have huMeas : AEStronglyMeasurable u volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable ((hq.aestronglyMeasurable.aemeasurable.div hb.1.aemeasurable).aestronglyMeasurable)
  have huNorm (x) : ‖u x‖ = ‖b x‖ := by
    change ‖conj (q x / rootWeight q x)‖ = ‖rootWeight q x‖
    rw [RCLike.norm_conj, norm_div,weight_norm]
    by_cases hx : q x = 0
    · simp [hx]
    · apply (div_eq_iff (Real.sqrt_pos.2 (norm_pos_iff.mpr hx)).ne').2
      rw [← sq,Real.sq_sqrt (norm_nonneg _)]
  have hu : MemLp u 2 volume := hb.norm.mono' huMeas (ae_of_all _ (fun x ↦ (huNorm x).le))
  refine ⟨hu.toLp u, ?_⟩
  filter_upwards [hu.coeFn_toLp,hb.coeFn_toLp] with x hx hy
  rw [hx,hy,RCLike.inner_apply']
  change q x = conj (conj (q x / b x)) * b x
  rw [starRingEnd_self_apply]
  by_cases hz : q x = 0
  · simp [hz]
  · apply (div_mul_cancel₀ _ ?_).symm
    exact norm_ne_zero_iff.mp (by rw [show ‖b x‖ = Real.sqrt ‖q x‖ from weight_norm q x]; positivity)

theorem unchanged {n R : ℕ} (v : 𝓢(Space n, ℂ))
    (h : ∀ x, v x ≠ 0 → ‖x‖ ≤ (R:ℝ)+1) : cutTest R v = v := by
  ext x
  rw [cutTest_apply]
  by_cases hx : v x = 0
  · simp [hx]
  · rw [cutoff_one (h x hx), one_smul]

theorem unchanged_window {n R : ℕ} (y : Space n) (hy : ‖y‖ < (R:ℝ)+1) :
    ∀ᶠ j in atTop, cutTest R (window j y) = window j y := by
  have hsmall : Tendsto (fun j ↦ (narrow n j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hsmall.eventually_lt_const (sub_pos.mpr hy)] with j hj
  apply unchanged
  intro z hz
  have hv : (narrow n j).normed volume (y-z) ≠ 0 := by
    intro h
    apply hz
    change (((narrow n j).normed volume (y-z) : ℝ) : ℂ) = 0
    simp [h]
  have hb : y-z ∈ support ((narrow n j).normed volume) := hv
  rw [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at hb
  have hn := norm_sub_le y (y-z)
  have id : y-(y-z) = z := by abel
  rw [id] at hn
  linarith

theorem local_recovery {n R : ℕ} {T : 𝓢'(Space n, ℂ)} {f q : Space n → ℂ}
    (hf : represents T f) (hq : Integrable q volume)
    (hs : ∀ v : 𝓢(Space n, ℂ), (𝓕 T) (cutTest R v) = ∫ x, q x * v x) :
    ∀ᵐ y ∂volume, ‖y‖ < (R:ℝ)+1 → recovered f y = q y := by
  have hsmall : Tendsto (fun j ↦ (narrow n j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ j in atTop, (narrow n j).rOut ≤ 2 * (narrow n j).rIn :=
    Eventually.of_forall (fun j ↦ by dsimp [narrow]; linarith)
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    hsmall hratio hq.locallyIntegrable] with y hy
  intro hyR
  apply Tendsto.limUnder_eq
  apply hy.congr'
  filter_upwards [unchanged_window y hyR] with j hj
  rw [sample_eq hf, ← hj, hs, convolution_eq_swap]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    change ((narrow n j).normed volume (y-z)) • q z = q z * (((narrow n j).normed volume (y-z) : ℝ) : ℂ)
    rw [Complex.real_smul,mul_comm])

theorem assemble {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (hf : represents T f)
    (pieces : ∀ R : ℕ, ∃ q : Space n → ℂ, Integrable q volume ∧
      ∀ v : 𝓢(Space n, ℂ), (𝓕 T) (cutTest R v) = ∫ x, q x * v x) :
    LocallyIntegrable (recovered f) volume ∧ represents (𝓕 T) (recovered f) := by
  choose q hq h using pieces
  have eqR (R : ℕ) := local_recovery hf (hq R) (h R)
  constructor
  · intro x
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    let U := ball (0 : Space n) ((R:ℝ)+1)
    refine ⟨U, isOpen_ball.mem_nhds ?_, (hq R).integrableOn.congr ?_⟩
    · change dist x 0 < (R:ℝ)+1
      rw [dist_zero_right]; linarith
    · apply (ae_restrict_iff' measurableSet_ball).2
      filter_upwards [eqR R] with y hy
      intro hyU
      exact (hy (by simpa [U,mem_ball,dist_zero_right] using hyU)).symm
  · intro v hv
    obtain ⟨R0,hR0⟩ := hv.isBounded.subset_ball (0 : Space n)
    obtain ⟨R,hR⟩ := exists_nat_gt R0
    have inside (x : Space n) (hx : v x ≠ 0) : ‖x‖ < (R:ℝ)+1 := by
      have hz := hR0 (subset_tsupport _ hx)
      rw [mem_ball,dist_zero_right] at hz
      linarith
    have hvR := unchanged (R:=R) v (fun x hx ↦ (inside x hx).le)
    rw [← hvR, h R, hvR]
    apply integral_congr_ae
    filter_upwards [eqR R] with x hx
    by_cases hz : v x = 0
    · simp [hz]
    · rw [hx (inside x hz)]

theorem observation_eq {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (hf : represents T f) (R : ℕ) (v : 𝓢(Space n, ℂ)) :
    observation f R v = (𝓕 T) (cutTest R v) := (reading_tendsto hf _).limUnder_eq

theorem norm_weighted {n : ℕ} {b : Space n → ℂ} (hb : MemLp b 2 volume)
    (v : 𝓢(Space n, ℂ)) : ‖weighted (hb.toLp b) v‖ = energy b v := by
  rw [Lp.norm_def,energy]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [coe_weighted (hb.toLp b) v,hb.coeFn_toLp] with x hx hbx
  rw [hx,hbx]

theorem band_integrable {n : ℕ} {g : Space n → ℂ} (hg : LocallyIntegrable g volume) (R : ℕ) :
    Integrable (band R g) volume :=
  hg.integrable_smul_left_of_hasCompactSupport (cutoff_smooth R).continuous (cutoff_compact R)

theorem necessary {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f g : Space n → ℂ}
    (hf : represents T f) (hg : LocallyIntegrable g volume) (hr : represents (𝓕 T) g) (R : ℕ) :
    passesBound f R (rootWeight (band R g)) := by
  let q := band R g
  have hq : Integrable q volume := band_integrable hg R
  have hb := root_mem hq
  let b := hb.toLp (rootWeight q)
  obtain ⟨a, hab⟩ := square_factors hq
  refine ⟨‖a‖,norm_nonneg _,?_⟩
  intro v
  have he : observation f R v = inner ℂ a (weighted b v) := by
    rw [observation_eq hf,hr _ (cutTest_compact R v),inner_weighted]
    apply integral_congr_ae
    filter_upwards [hab] with x hx
    rw [← hx,cutTest_apply]
    change g x * (frequencyCutoff R x • v x) = (frequencyCutoff R x • g x) * v x
    simp only [Complex.real_smul];ring
  rw [he,← norm_weighted hb]
  exact norm_inner_le_norm _ _

def linearCut {n : ℕ} (R : ℕ) : 𝓢(Space n, ℂ) →ₗ[ℂ] 𝓢(Space n, ℂ) where
  toFun := cutTest R
  map_add' u v := by ext x; simp [cutTest_apply,smul_add]
  map_smul' c v := by ext x; simp [cutTest_apply]; ring

theorem sufficient {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (hf : represents T f)
    (h : ∀ R : ℕ, ∃ b : Space n → ℂ, MemLp b 2 volume ∧ passesBound f R b) :
    LocallyIntegrable (recovered f) volume ∧ represents (𝓕 T) (recovered f) := by
  apply assemble hf
  intro R
  obtain ⟨b,hb,C,_,hC⟩ := h R
  let B : 𝓢(Space n, ℂ) →ₗ[ℂ] ℂ :=
    (𝓕 T).toLinearMap.comp (linearCut R)
  have bound (v : 𝓢(Space n, ℂ)) : ‖B v‖ ≤ C * ‖weighted (hb.toLp b) v‖ := by
    rw [norm_weighted]
    change ‖(𝓕 T) (cutTest R v)‖ ≤ C * energy b v
    simpa only [observation_eq hf] using hC v
  obtain ⟨a,ha⟩ := hilbert_factor _ B bound
  refine ⟨fun x ↦ inner ℂ (a x) ((hb.toLp b) x), L2.integrable_inner a (hb.toLp b), ?_⟩
  intro v
  exact (ha v).trans (inner_weighted a (hb.toLp b) v)

theorem classify {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ} (hf : represents T f) :
    let regular := ∃ g, LocallyIntegrable g volume ∧ represents (𝓕 T) g
    (regular ↔ ∀ R : ℕ, ∃ b : Space n → ℂ, MemLp b 2 volume ∧ passesBound f R b) ∧
    (regular ↔ LocallyIntegrable (recovered f) volume ∧
      ∀ R : ℕ, passesBound f R (rootWeight (band R (recovered f)))) := by
  dsimp only
  constructor
  · constructor
    · rintro ⟨g,hg,hr⟩ R
      exact ⟨_,root_mem (band_integrable hg R),necessary hf hg hr R⟩
    · intro h
      exact ⟨_,sufficient hf h⟩
  · constructor
    · intro h
      obtain ⟨hg,ht⟩ := (data_criterion hf).mp h
      exact ⟨hg,fun R ↦ necessary hf hg
        (fun v hv ↦ tendsto_nhds_unique (reading_tendsto hf v) (ht v hv)) R⟩
    · rintro ⟨hg,ht⟩
      exact ⟨_,sufficient hf (fun R ↦ ⟨_,root_mem (band_integrable hg R),ht R⟩)⟩

end OMA.S_mo_413890

open OMA.S_mo_413890 in
theorem OMA.solution : type_of% @OMA.S_mo_413890.main := by
  intro n T f _ hf
  obtain ⟨a,b⟩ := classify hf
  refine ⟨a,b,?_⟩
  intro g hg hr
  filter_upwards [recovers hf hg hr] with y hy
  exact ⟨hy,hy.limUnder_eq⟩
