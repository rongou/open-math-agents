import OMAStatements.S_mo_364269

/- Crux. For every finite-dimensional real inner product space E and every bounded
open U ⊆ E, let μ be volume restricted to U. For every Hilbert basis b indexed by ℕ
of real L²(μ), every sequence φ of real functions on E, and every real sequence λ,
assume that for each j, φ j represents b j almost everywhere for μ, is C² on U,
is continuous on the closure of U, and vanishes on the frontier of U. Assume also
that for every j, λ j > 0 and −Δ(φ j)(x) = λ j * φ j x for every x ∈ U.
Then for every real t > 0 and every G ∈ L²(μ) with G ≥ 0 almost everywhere for μ,
the unique W ∈ L²(μ) with 〈b j, W〉 = 〈b j, G〉 / (t + λ j) for all j is
nonnegative almost everywhere for μ. -/

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff BigOperators

namespace DirichletComparison

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : Set E} {f q : E → ℝ}

private noncomputable abbrev lap (f : E → ℝ) : E → ℝ := Laplacian.laplacian f

private theorem mul_cd {n : WithTop ℕ∞} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    (hq : ContDiff ℝ n q) (hs : tsupport q ⊆ U) :
    ContDiff ℝ n (fun x => f x * q x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hf.contDiffAt (hU.mem_nhds hx)).mul hq.contDiffAt
  · have hx' : x ∉ tsupport q := fun hm => hx (hs hm)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hx'] with y hy
    have hz : q y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [hz]

private theorem int_parts {μ : Measure E} [μ.IsAddHaarMeasure] (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hq : ContDiff ℝ 1 q)
    (hc : HasCompactSupport q) (hs : tsupport q ⊆ U) (v : E) :
    (∫ x, f x * fderiv ℝ q x v ∂μ) = -∫ x, fderiv ℝ f x v * q x ∂μ := by
  let q' := fun x => fderiv ℝ q x v
  let f' := fun x => fderiv ℝ f x v
  have hq' : Continuous q' := (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hq's : tsupport q' ⊆ tsupport q := tsupport_fderiv_apply_subset ℝ v
  have hf' : ContinuousOn f' U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have h₁ : Integrable (fun x => f x * q' x) μ :=
    (mul_cd hU (hf.of_le (by decide : (0 : WithTop ℕ∞) ≤ 1)) (contDiff_zero.mpr hq') (hq's.trans hs)).continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  have h₂ : Integrable (fun x => f' x * q x) μ :=
    (mul_cd hU (contDiffOn_zero.mpr hf') (hq.of_le (by decide : (0 : WithTop ℕ∞) ≤ 1)) hs).continuous.integrable_of_hasCompactSupport hc.mul_left
  have h₃ : Integrable (fun x => f x * q x) μ :=
    (mul_cd hU hf hq hs).continuous.integrable_of_hasCompactSupport hc.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₂ h₁ h₃
    (fun x hx => (hf.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt one_ne_zero)
    (fun x _ => hq.differentiable one_ne_zero x)

private theorem dir_cd (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (v : E) :
    ContDiffOn ℝ 1 (fun x => fderiv ℝ f x v) U :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hU (by decide))

private theorem lap_eq (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) :
    lap f x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (stdOrthonormalBasis ℝ E i))
      x (stdOrthonormalBasis ℝ E i) := by
  unfold lap
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i hi
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd := ((hf.fderiv_of_isOpen hU (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffAt
    (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [show fderiv ℝ (fun y => fderiv ℝ f y (stdOrthonormalBasis ℝ E i)) x = _ from
    ((ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ E i)).hasFDerivAt.comp x
      hd.hasFDerivAt).fderiv]
  rfl

private theorem lap_on (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    laplacianWithin f U x = lap f x := by
  unfold lap
  rw [laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ hU.uniqueDiffOn hx,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDerivWithin_of_isOpen 2 hU hx]

private theorem cont_lap (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (lap f) U := by
  refine (continuousOn_finset_sum _ (fun i _ => ?_)).congr (fun x hx => lap_eq hU hf hx)
  exact ((dir_cd hU hf (stdOrthonormalBasis ℝ E i)).continuousOn_fderiv_of_isOpen hU
    le_rfl).clm_apply continuousOn_const

private theorem support_lap : tsupport (lap q) ⊆ tsupport q := by
  intro x hx
  contrapose! hx
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hx] with y hy
  have he : q =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
  simpa [lap] using (laplacian_congr_nhds he).self_of_nhds

private theorem green_energy {μ : Measure E} [μ.IsAddHaarMeasure] (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hq : ContDiff ℝ 1 q)
    (hc : HasCompactSupport q) (hs : tsupport q ⊆ U) :
    (∫ x, lap f x * q x ∂μ) =
      -∑ i, ∫ x, fderiv ℝ f x (stdOrthonormalBasis ℝ E i) *
        fderiv ℝ q x (stdOrthonormalBasis ℝ E i) ∂μ := by
  let v := stdOrthonormalBasis ℝ E
  have hh (i : _) : Integrable
      (fun x => fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) * q x) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ hc.mul_left
    exact (mul_cd hU (contDiffOn_zero.mpr (((dir_cd hU hf (v i)).continuousOn_fderiv_of_isOpen hU
      le_rfl).clm_apply continuousOn_const)) (contDiff_zero.mpr hq.continuous) hs).continuous
  calc
    _ = ∫ x, ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) * q x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ U
      · rw [lap_eq hU hf hx, Finset.sum_mul]
      · have hz : q x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
        simp [hz]
    _ = _ := by
      rw [integral_finset_sum _ (fun i _ => hh i), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      linarith [int_parts hU (dir_cd hU hf (v i)) hq hc hs (v i) (μ := μ)]

private theorem green {μ : Measure E} [μ.IsAddHaarMeasure] (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hq : ContDiff ℝ 2 q)
    (hc : HasCompactSupport q) (hs : tsupport q ⊆ U) :
    (∫ x, lap f x * q x ∂μ) = ∫ x, f x * lap q x ∂μ := by
  rw [green_energy hU hf (hq.of_le (by decide)) hc hs, ← Finset.sum_neg_distrib]
  have hh (i : _) : Integrable (fun x => f x *
      fderiv ℝ (fun y => fderiv ℝ q y (stdOrthonormalBasis ℝ E i)) x
        (stdOrthonormalBasis ℝ E i)) μ := by
    let v := stdOrthonormalBasis ℝ E i
    have hd : ContDiff ℝ 1 (fun y => fderiv ℝ q y v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hq.fderiv_right (by decide))
    have hd' : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ q y v) x v) :=
      (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsup := (tsupport_fderiv_apply_subset ℝ (f := fun y => fderiv ℝ q y v) v).trans
      ((tsupport_fderiv_apply_subset ℝ (f := q) v).trans hs)
    exact (mul_cd hU (contDiffOn_zero.mpr hf.continuousOn) (contDiff_zero.mpr hd') hsup).continuous.integrable_of_hasCompactSupport
      (((hc.fderiv_apply ℝ v).fderiv_apply ℝ v).mul_left)
  let v := stdOrthonormalBasis ℝ E
  have he : (∫ x, f x * lap q x ∂μ) =
      ∫ x, ∑ i, f x * fderiv ℝ (fun y => fderiv ℝ q y (v i)) x (v i) ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    rw [lap_eq isOpen_univ hq.contDiffOn (mem_univ x), Finset.mul_sum]
  rw [he, integral_finset_sum _ (fun i _ => hh i)]
  apply Finset.sum_congr rfl
  intro i hi
  let v := stdOrthonormalBasis ℝ E i
  have hd : ContDiff ℝ 1 (fun y => fderiv ℝ q y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hq.fderiv_right (by decide))
  exact (int_parts hU (hf.of_le (by decide)) hd (hc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hs) v).symm

end Calculus

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def resolvent (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (hev : ∀ j, 0 < ev j) (G : H) (t : ℝ) (ht : 0 < t) : H :=
  b.repr.symm ⟨fun j => (b.repr G) j / (t + ev j), by
    apply (lp.memℓp (t⁻¹ • b.repr G)).norm.mono
    intro j
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_div, norm_mul]
    have htadd : 0 ≤ t + ev j := by linarith [hev j]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.le), Real.norm_of_nonneg htadd,
      mul_comm t⁻¹, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ht (by linarith [hev j])⟩

private theorem resolvent_coord (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (hev : ∀ j, 0 < ev j) (G : H) (t : ℝ) (ht : 0 < t) (j : ℕ) :
    (b.repr (resolvent b ev hev G t ht)) j = (b.repr G) j / (t + ev j) := by
  unfold resolvent
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem inner_expand (b : HilbertBasis ℕ ℝ H) (X Y : H) :
    ⟪X, Y⟫_ℝ = ∑' j, (b.repr X) j * (b.repr Y) j := by
  rw [← b.repr.inner_map_map X Y, lp.inner_eq_tsum]
  simp only [Real.inner_apply]

set_option maxHeartbeats 800000 in
private theorem spectral_sign (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (hev : ∀ j, 0 < ev j) (U G Q D : H) (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (hg : ∀ j, (b.repr G) j = (ev j) ^ s * (b.repr U) j)
    (hd : ∀ j, (b.repr D) j = -(ev j) * (b.repr Q) j)
    (hGQ : ⟪G, Q⟫_ℝ = 0)
    (hRQ : ∀ t (ht : 0 < t), 0 ≤ ⟪resolvent b ev hev G t ht, Q⟫_ℝ) :
    0 ≤ ⟪U, D⟫_ℝ := by
  let p := 1 - s
  have hp : p ∈ Ioo 0 1 := ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  obtain ⟨ν, hν⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hp
  let η := ν.restrict (Ioi 0)
  let F := fun j t => Real.rpowIntegrand₀₁ p t (ev j) * ((b.repr G) j * (b.repr Q) j)
  have hFi (j : ℕ) : Integrable (F j) η := ((hν _ (hev j).le).1).mul_const _
  have hpow (j : ℕ) : (ev j) ^ p * ((b.repr G) j * (b.repr Q) j) =
      -((b.repr U) j * (b.repr D) j) := by
    have hp' : (ev j) ^ p * (ev j) ^ s = ev j := by
      rw [← Real.rpow_add (hev j), show p + s = 1 by dsimp [p]; ring, Real.rpow_one]
    rw [hg j, hd j]
    calc
      _ = ((ev j) ^ p * (ev j) ^ s) * ((b.repr U) j * (b.repr Q) j) := by ring
      _ = _ := by rw [hp']; ring
  have hIF (j : ℕ) : ∫ t, F j t ∂η = -((b.repr U) j * (b.repr D) j) := by
    simp only [F, integral_mul_const]
    rw [← (hν _ (hev j).le).2, hpow]
  have hFn (j : ℕ) : ∫ t, ‖F j t‖ ∂η = ‖(b.repr U) j * (b.repr D) j‖ := by
    calc
      _ = ∫ t, Real.rpowIntegrand₀₁ p t (ev j) * ‖(b.repr G) j * (b.repr Q) j‖ ∂η := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := ν)] with t ht
        simp [F, norm_mul, Real.norm_of_nonneg
          (Real.rpowIntegrand₀₁_nonneg hp.1 (le_of_lt ht) (hev j).le)]
      _ = _ := by
        rw [integral_mul_const, ← (hν _ (hev j).le).2,
          ← Real.norm_of_nonneg (Real.rpow_nonneg (hev j).le p), ← norm_mul, hpow, norm_neg]
  have hsum : Summable (fun j => ‖(b.repr U) j * (b.repr D) j‖) := by
    have h : Summable (fun j => (b.repr U) j * (b.repr D) j) := by
      simpa only [Real.inner_apply] using lp.summable_inner (𝕜 := ℝ) (b.repr U) (b.repr D)
    exact h.norm
  have hfin : (∑' j, ∫⁻ t, ‖F j t‖ₑ ∂η) ≠ ⊤ := by
    have hterm (j : ℕ) : (∫⁻ t, ‖F j t‖ₑ ∂η) =
        ENNReal.ofReal ‖(b.repr U) j * (b.repr D) j‖ := by
      rw [← hFn j, integral_norm_eq_lintegral_enorm (hFi j).aestronglyMeasurable,
        ENNReal.ofReal_toReal (hFi j).hasFiniteIntegral.ne]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum]
    exact ENNReal.ofReal_ne_top
  have hpoint (t : ℝ) (ht : 0 < t) : (∑' j, F j t) =
      -(t ^ (p - 1) * t) * ⟪resolvent b ev hev G t ht, Q⟫_ℝ := by
    let A := fun j => (b.repr G) j * (b.repr Q) j
    let B := fun j => (b.repr (resolvent b ev hev G t ht)) j * (b.repr Q) j
    have hA : Summable A := by
      simpa only [A, Real.inner_apply] using lp.summable_inner (𝕜 := ℝ) (b.repr G) (b.repr Q)
    have hB : Summable B := by
      simpa only [B, Real.inner_apply] using
        lp.summable_inner (𝕜 := ℝ) (b.repr (resolvent b ev hev G t ht)) (b.repr Q)
    have he (j : ℕ) : F j t = t ^ (p - 1) * A j - (t ^ (p - 1) * t) * B j := by
      simp only [F, A, B, resolvent_coord, Real.rpowIntegrand₀₁_eq_pow_div hp ht.le (hev j).le]
      have hn : t + ev j ≠ 0 := by linarith [hev j]
      field_simp [hn] <;> ring
    simp_rw [he]
    rw [(hA.mul_left _).tsum_sub (hB.mul_left _), tsum_mul_left, tsum_mul_left,
      ← inner_expand b G Q, ← inner_expand b (resolvent b ev hev G t ht) Q, hGQ]
    ring
  have hn : (∫ t, ∑' j, F j t ∂η) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := ν)] with t ht
    rw [hpoint t ht]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg ht.le _) ht.le)) (hRQ t ht)
  rw [integral_tsum (fun j => (hFi j).aestronglyMeasurable) hfin] at hn
  simp_rw [hIF] at hn
  rwa [tsum_neg, ← inner_expand b U D, neg_nonpos] at hn

end Spectral

section Tests

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V K : Set E} {p : E → ℝ}

private noncomputable def cutoff (V : Set E) (p : E → ℝ) : E → ℝ :=
  V.indicator (fun x => expNegInvGlue (p x))

private theorem cutoff_nonneg (V : Set E) (p : E → ℝ) (x : E) : 0 ≤ cutoff V p x := by
  by_cases hx : x ∈ V
  · simpa [cutoff, hx] using expNegInvGlue.nonneg (p x)
  · simp [cutoff, hx]

private theorem glue_le_one (r : ℝ) : expNegInvGlue r ≤ 1 := by
  by_cases hr : r ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hr]
    norm_num
  · rw [expNegInvGlue, if_neg hr, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by have := inv_pos.mpr (lt_of_not_ge hr); linarith)

private theorem cutoff_le_one (V : Set E) (p : E → ℝ) (x : E) : cutoff V p x ≤ 1 := by
  by_cases hx : x ∈ V
  · simpa [cutoff, hx] using glue_le_one (p x)
  · simp [cutoff, hx]

private theorem cutoff_supp (hK : IsClosed K) (hp : ∀ x ∈ V, 0 < p x → x ∈ K) :
    tsupport (cutoff V p) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_cases h : x ∈ V
  · refine hp x h (lt_of_not_ge (fun hn => hx ?_))
    simp [cutoff, h, expNegInvGlue.zero_of_nonpos hn]
  · exact False.elim (hx (by simp [cutoff, h]))

private theorem cutoff_cd (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V)
    (hp : ∀ x ∈ V, 0 < p x → x ∈ K) (hd : ContDiffOn ℝ 2 p V) :
    ContDiff ℝ 2 (cutoff V p) := by
  have hg : ContDiff ℝ 2 expNegInvGlue := expNegInvGlue.contDiff (n := 2)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ V
  · refine (hg.contDiffAt.comp x (hd.contDiffAt (hV.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hx] with y hy
    simp [cutoff, hy, Function.comp_def]
  · have hn : x ∉ tsupport (cutoff V p) := fun h => hx (hKV (cutoff_supp hK hp h))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)

private theorem cutoff_deriv (hV : IsOpen V) (hd : ContDiffOn ℝ 2 p V)
    {x : E} (hx : x ∈ V) (v : E) :
    fderiv ℝ (cutoff V p) x v = deriv expNegInvGlue (p x) * fderiv ℝ p x v := by
  have hg : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff (n := 1)
  have hp := (hd.contDiffAt (hV.mem_nhds hx)).differentiableAt (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have he : cutoff V p =ᶠ[𝓝 x] (fun y => expNegInvGlue (p y)) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    simp [cutoff, hy]
  rw [he.fderiv_eq]
  exact congrArg (fun L : E →L[ℝ] ℝ => L v)
    (((hg.differentiable one_ne_zero (p x)).hasDerivAt.comp_hasFDerivAt x hp.hasFDerivAt).fderiv)

end Tests

section Positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [m.IsAddHaarMeasure] {V : Set E}

private theorem lp_pair {μ : Measure E} {X Y : Lp ℝ 2 μ} {x y : E → ℝ}
    (hx : (X : E → ℝ) =ᵐ[μ] x) (hy : (Y : E → ℝ) =ᵐ[μ] y) :
    ⟪X, Y⟫_ℝ = ∫ z, x z * y z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, hy] with z hz hz'
  simp [Real.inner_apply, hz, hz', mul_comm]

private theorem restrict_pair {X Y : Lp ℝ 2 (m.restrict V)} {x y : E → ℝ}
    (hx : (X : E → ℝ) =ᵐ[m.restrict V] x) (hy : (Y : E → ℝ) =ᵐ[m.restrict V] y)
    (hs : tsupport y ⊆ V) :
    ⟪X, Y⟫_ℝ = ∫ z, x z * y z ∂m := by
  rw [lp_pair hx hy]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), mul_zero]

set_option maxHeartbeats 800000 in
private theorem weak_resolvent_pos (hV : IsOpen V) (hK : IsCompact (closure V))
    [IsFiniteMeasure (m.restrict V)]
    (W G : Lp ℝ 2 (m.restrict V)) (t : ℝ) (ht : 0 < t) (hG : ∀ᵐ x ∂m.restrict V, 0 ≤ G x)
    (wn : ℕ → E → ℝ) (Wn An : ℕ → Lp ℝ 2 (m.restrict V))
    (hWn : Tendsto Wn atTop (𝓝 W)) (hAn : Tendsto An atTop (𝓝 (G - t • W)))
    (hwn : ∀ n, (Wn n : E → ℝ) =ᵐ[m.restrict V] wn n)
    (han : ∀ n, (An n : E → ℝ) =ᵐ[m.restrict V] (fun x => -lap (wn n) x))
    (hcd : ∀ n, ContDiffOn ℝ 2 (wn n) V) (hct : ∀ n, ContinuousOn (wn n) (closure V))
    (hzero : ∀ n x, x ∈ frontier V → wn n x = 0) :
    ∀ᵐ x ∂m.restrict V, 0 ≤ W x := by
  let μ := m.restrict V
  let A := G - t • W
  have hAi : Integrable (fun x => A x) μ :=
    ((Lp.memLp A).mono_exponent (by norm_num : (1 : ENNReal) ≤ 2)).integrable le_rfl
  obtain ⟨ns, hns, hl⟩ := (tendstoInMeasure_of_tendsto_Lp hWn).exists_seq_tendsto_ae
  let eps := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  let p := fun n x => -wn (ns n) x - eps n
  let q := fun n => cutoff V (p n)
  let K := fun n => closure V ∩ wn (ns n) ⁻¹' Iic (-eps n)
  have hclosed (n : ℕ) : IsClosed (K n) :=
    (hct _).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hKV (n : ℕ) : K n ⊆ V := by
    intro x hx
    by_contra hn
    have hb : x ∈ frontier V := by simpa [frontier, hV.interior_eq] using And.intro hx.1 hn
    have hle : wn (ns n) x ≤ -eps n := hx.2
    linarith [hzero (ns n) x hb, heps n]
  have hp (n : ℕ) : ContDiffOn ℝ 2 (p n) V := (hcd _).neg.sub contDiffOn_const
  have hpos (n : ℕ) : ∀ x ∈ V, 0 < p n x → x ∈ K n := by
    intro x hx hh
    refine ⟨subset_closure hx, ?_⟩
    change wn (ns n) x ≤ -eps n
    dsimp [p] at hh
    linarith
  have hq (n : ℕ) : ContDiff ℝ 2 (q n) :=
    cutoff_cd hV (hclosed n) (hKV n) (hpos n) (hp n)
  have hqs (n : ℕ) : tsupport (q n) ⊆ V := (cutoff_supp (hclosed n) (hpos n)).trans (hKV n)
  have hqc (n : ℕ) : HasCompactSupport (q n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hqs n).trans subset_closure)
  have hqm (n : ℕ) : MemLp (q n) 2 μ :=
    (memLp_const (1 : ℝ)).mono' (hq n).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (cutoff_nonneg V (p n) x)]
        exact cutoff_le_one V (p n) x)
  let Q := fun n => (hqm n).toLp (q n)
  let C := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp (fun _ => 1)
  have hnorm (n : ℕ) : ‖Q n‖ ≤ ‖C‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hqm n).coeFn_toLp,
      (memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp] with x hx hx'
    rw [hx, hx', Real.norm_of_nonneg (cutoff_nonneg V (p n) x), norm_one]
    exact cutoff_le_one V (p n) x
  have hpair (n : ℕ) : ⟪An (ns n), Q n⟫_ℝ ≤ 0 := by
    rw [restrict_pair (han _) (hqm n).coeFn_toLp (hqs n)]
    simp_rw [neg_mul, integral_neg]
    rw [green_energy hV (hcd _) ((hq n).of_le (by decide)) (hqc n) (hqs n), neg_neg]
    refine Finset.sum_nonpos (fun i _ => integral_nonpos_of_ae ?_)
    filter_upwards with x
    let v := stdOrthonormalBasis ℝ E i
    by_cases hx : x ∈ V
    · rw [cutoff_deriv hV (hp n) hx v]
      have hd := ((hcd (ns n)).contDiffAt (hV.mem_nhds hx)).differentiableAt
        (by decide : (2 : WithTop ℕ∞) ≠ 0)
      have hdp : fderiv ℝ (p n) x v = -fderiv ℝ (wn (ns n)) x v := by
        have hd' := hd.hasFDerivAt.neg.sub (hasFDerivAt_const (eps n) x)
        exact congrArg (fun L : E →L[ℝ] ℝ => L v) (by simpa [p] using hd'.fderiv)
      rw [hdp]
      let a := deriv expNegInvGlue (p n x)
      let d := fderiv ℝ (wn (ns n)) x v
      change d * (a * -d) ≤ 0
      rw [show d * (a * -d) = -(a * d ^ 2) by ring]
      exact neg_nonpos.mpr (mul_nonneg expNegInvGlue.monotone.deriv_nonneg (sq_nonneg d))
    · have he : q n =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hs => hx (hqs n hs))
      change _ * fderiv ℝ (q n) x v ≤ 0
      simp [he.fderiv_eq]
  have hupper (n : ℕ) : (∫ x, A x * q n x ∂μ) ≤ ‖An (ns n) - A‖ * ‖C‖ := by
    rw [← lp_pair (EventuallyEq.rfl) (hqm n).coeFn_toLp]
    have he := real_inner_le_norm (A - An (ns n)) (Q n)
    rw [inner_sub_left, norm_sub_rev] at he
    have hle := mul_le_mul_of_nonneg_left (hnorm n) (norm_nonneg (An (ns n) - A))
    linarith [hpair n]
  have hlim : Tendsto (fun n => ∫ x, A x * q n x ∂μ) atTop
      (𝓝 (∫ x, A x * expNegInvGlue (-W x) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖A x‖)
    · exact fun n => (Lp.memLp A).aestronglyMeasurable.mul (hq n).continuous.aestronglyMeasurable
    · exact hAi.norm
    · intro n
      exact Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (cutoff_nonneg V (p n) x)]
        exact mul_le_of_le_one_right (norm_nonneg _) (cutoff_le_one V (p n) x)
    · filter_upwards [hl, ae_all_iff.mpr hwn, ae_restrict_mem hV.measurableSet (μ := m)] with x hx hw hxV
      have hw' : Tendsto (fun n => wn (ns n) x) atTop (𝓝 (W x)) := by
        simpa only [hw] using hx
      have ht' : Tendsto (fun n => p n x) atTop (𝓝 (-W x)) := by
        simpa [p, eps] using hw'.neg.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [q, cutoff, hxV] using
        (expNegInvGlue.contDiff (n := 1)).continuous.continuousAt.tendsto.comp ht' |>.const_mul (A x)
  have hzlim : Tendsto (fun n => ‖An (ns n) - A‖ * ‖C‖) atTop (𝓝 0) := by
    have ha := hAn.comp hns.tendsto_atTop
    change Tendsto (fun n => An (ns n)) atTop (𝓝 A) at ha
    simpa using (ha.sub_const A).norm.mul_const ‖C‖
  have hle := le_of_tendsto_of_tendsto' hlim hzlim hupper
  have hA : ∀ᵐ x ∂μ, A x = G x - t * W x := by
    filter_upwards [Lp.coeFn_sub G (t • W), Lp.coeFn_smul t W] with x hx hy
    change ((G - t • W : Lp ℝ 2 μ) : E → ℝ) x = _
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy] using hx
  have hn : 0 ≤ᵐ[μ] (fun x => A x * expNegInvGlue (-W x)) := by
    filter_upwards [hA, hG] with x hx hg
    change 0 ≤ A x * expNegInvGlue (-W x)
    by_cases hw : 0 ≤ W x
    · rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]
    · rw [hx]
      exact mul_nonneg (by nlinarith) (expNegInvGlue.nonneg _)
  have hm : Integrable (fun x => A x * expNegInvGlue (-W x)) μ := by
    apply Integrable.mono' hAi.norm
    · exact (Lp.memLp A).aestronglyMeasurable.mul
        ((expNegInvGlue.contDiff (n := 1)).continuous.comp_aestronglyMeasurable (Lp.memLp W).aestronglyMeasurable.neg)
    · filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (expNegInvGlue.nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (glue_le_one _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hm).mp
    (le_antisymm hle (integral_nonneg_of_ae hn))
  filter_upwards [hz, hA, hG] with x hx ha hg
  by_contra! hneg
  have hpos' := expNegInvGlue.pos_of_pos (neg_pos.mpr hneg)
  have hapos : 0 < A x := by rw [ha]; nlinarith
  exact (mul_pos hapos hpos').ne' hx

private theorem lp_sum_repr {μ : Measure E} (S : Finset ℕ)
    (b : ℕ → Lp ℝ 2 μ) (φ : ℕ → E → ℝ)
    (hb : ∀ j, (b j : E → ℝ) =ᵐ[μ] φ j) (r : ℕ → ℝ) :
    ((∑ j ∈ S, r j • b j : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x => ∑ j ∈ S, r j * φ j x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (r j • b j) (∑ k ∈ S, r k • b k),
      Lp.coeFn_smul (r j) (b j), hb j, ih] with x h₁ h₂ h₃ h₄
    change _ = (↑(r j • b j) : E → ℝ) x + (↑(∑ k ∈ S, r k • b k) : E → ℝ) x at h₁
    rw [h₁, h₂, h₄]
    simp [Pi.smul_apply, smul_eq_mul, h₃]

private theorem lap_sum (hV : IsOpen V) (φ : ℕ → E → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ 2 (φ j) V) (S : Finset ℕ) (r : ℕ → ℝ) {x : E} (hx : x ∈ V) :
    lap (fun y => ∑ j ∈ S, r j * φ j y) x = ∑ j ∈ S, r j * lap (φ j) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lap]
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    have hjd := ((hφ j).contDiffAt (hV.mem_nhds hx))
    have hjd' : ContDiffAt ℝ 2 (r j • φ j) x := by
      change ContDiffAt ℝ 2 (fun y => r j • φ j y) x
      exact hjd.const_smul (r j)
    have hS : ContDiffOn ℝ 2 (fun y => ∑ k ∈ S, r k * φ k y) V :=
      ContDiffOn.sum fun k _ => (hφ k).const_smul (r k)
    change lap ((r j • φ j) + fun y => ∑ k ∈ S, r k * φ k y) x = _
    exact ((hjd'.laplacian_add_nhds (hS.contDiffAt (hV.mem_nhds hx))).self_of_nhds).trans
      (congrArg₂ (· + ·) (laplacian_smul (r j) hjd) ih)

private theorem dirichlet_resolvent_pos (hV : IsOpen V) (hK : IsCompact (closure V))
    [IsFiniteMeasure (m.restrict V)] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (m.restrict V)))
    (ev : ℕ → ℝ) (hev : ∀ j, 0 < ev j)
    (φ : ℕ → E → ℝ) (hφ : ∀ j, (b j : E → ℝ) =ᵐ[m.restrict V] φ j)
    (hcd : ∀ j, ContDiffOn ℝ 2 (φ j) V) (hct : ∀ j, ContinuousOn (φ j) (closure V))
    (hz : ∀ j x, x ∈ frontier V → φ j x = 0)
    (heq : ∀ j x, x ∈ V → -lap (φ j) x = ev j * φ j x)
    (G : Lp ℝ 2 (m.restrict V)) (hG : ∀ᵐ x ∂m.restrict V, 0 ≤ G x) (t : ℝ) (ht : 0 < t) :
    ∀ᵐ x ∂m.restrict V, 0 ≤ resolvent b ev hev G t ht x := by
  let W := resolvent b ev hev G t ht
  let A := G - t • W
  let Wn := fun n => ∑ j ∈ Finset.range n, (b.repr W) j • b j
  let An := fun n => ∑ j ∈ Finset.range n, (b.repr A) j • b j
  let wn := fun n x => ∑ j ∈ Finset.range n, (b.repr W) j * φ j x
  have ha (j : ℕ) : (b.repr A) j = ev j * (b.repr W) j := by
    dsimp only [A]
    rw [map_sub, map_smul]
    change (b.repr G) j - t * (b.repr W) j = ev j * (b.repr W) j
    simp only [W, resolvent_coord]
    have hn : t + ev j ≠ 0 := by linarith [hev j]
    field_simp [hn] <;> ring
  refine weak_resolvent_pos hV hK W G t ht hG wn Wn An
    (b.hasSum_repr W).tendsto_sum_nat (b.hasSum_repr A).tendsto_sum_nat
    (fun n => lp_sum_repr _ b φ hφ _) ?_ ?_ ?_ ?_
  · intro n
    filter_upwards [lp_sum_repr (Finset.range n) b φ hφ (fun j => (b.repr A) j),
      ae_restrict_mem hV.measurableSet (μ := m)] with x hx hxV
    rw [hx]
    change _ = -lap (fun y => ∑ j ∈ Finset.range n, (b.repr W) j * φ j y) x
    rw [lap_sum hV φ hcd _ _ hxV, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ha, ← mul_neg, heq j x hxV]
    ring
  · intro n
    exact ContDiffOn.sum (fun j _ => (hcd j).const_smul ((b.repr W) j))
  · intro n
    exact continuousOn_finset_sum _ (fun j _ => continuousOn_const.mul (hct j))
  · intro n x hx
    simp [wn, hz _ x hx]

end Positivity

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [m.IsAddHaarMeasure] {V : Set E} {u : E → ℝ}

private theorem truncate_comparison (hV : IsOpen V) (hu : ContDiffOn ℝ 2 u V)
    (r : ℝ) {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V)
    (hpos : ∀ x ∈ V, r < u x → x ∈ K) {c : E} (hc : c ∉ V)
    (hweak : ∀ q : E → ℝ, ContDiff ℝ 2 q → HasCompactSupport q → tsupport q ⊆ V →
      (∀ x, 0 ≤ q x) → 0 ≤ ∫ x, u x * lap q x ∂m) :
    ∀ x ∈ V, u x ≤ r := by
  let p := fun x => u x - r
  let q := cutoff V p
  have hp : ∀ x ∈ V, 0 < p x → x ∈ K := fun x hx hp => hpos x hx (sub_pos.mp hp)
  have hd : ContDiffOn ℝ 2 p V := hu.sub contDiffOn_const
  have hq : ContDiff ℝ 2 q := cutoff_cd hV hK.isClosed hKV hp hd
  have hqs : tsupport q ⊆ V := (cutoff_supp hK.isClosed hp).trans hKV
  have hqc : HasCompactSupport q := hK.of_isClosed_subset (isClosed_tsupport _) (cutoff_supp hK.isClosed hp)
  let v := stdOrthonormalBasis ℝ E
  let F := fun i x => fderiv ℝ u x (v i) * fderiv ℝ q x (v i)
  have hder {x : E} (hx : x ∈ V) (e : E) :
      fderiv ℝ q x e = deriv expNegInvGlue (p x) * fderiv ℝ u x e := by
    rw [cutoff_deriv hV hd hx e]
    have hu' := (hu.contDiffAt (hV.mem_nhds hx)).differentiableAt
      (by decide : (2 : WithTop ℕ∞) ≠ 0)
    rw [show fderiv ℝ p x = fderiv ℝ u x by
      change fderiv ℝ (u - fun _ => r) x = _
      simpa only [sub_zero] using (hu'.hasFDerivAt.sub (hasFDerivAt_const r x)).fderiv]
  have hder0 {x : E} (hx : x ∉ V) : fderiv ℝ q x = 0 := by
    simpa using (notMem_tsupport_iff_eventuallyEq.mp (fun hs => hx (hqs hs))).fderiv_eq (𝕜 := ℝ)
  have hF (i : _) (x : E) : 0 ≤ F i x := by
    dsimp [F]
    by_cases hx : x ∈ V
    · rw [hder hx]
      nlinarith [mul_nonneg (expNegInvGlue.monotone.deriv_nonneg (x := p x))
        (sq_nonneg (fderiv ℝ u x (v i)))]
    · simp [hder0 hx]
  have hsum := hweak q hq hqc hqs (cutoff_nonneg V p)
  rw [← green hV hu hq hqc hqs, green_energy hV hu (hq.of_le (by decide)) hqc hqs] at hsum
  have hzero (i : _) (x : E) : F i x = 0 := by
    have hcF : Continuous (F i) :=
      (mul_cd hV (contDiffOn_zero.mpr ((hu.continuousOn_fderiv_of_isOpen hV
        (by decide)).clm_apply continuousOn_const))
        (contDiff_zero.mpr ((hq.continuous_fderiv (by decide)).clm_apply continuous_const))
        ((tsupport_fderiv_apply_subset ℝ (v i)).trans hqs)).continuous
    have hiF : Integrable (F i) m :=
      hcF.integrable_of_hasCompactSupport (hqc.fderiv_apply ℝ (v i)).mul_left
    have hn : ∀ j, 0 ≤ ∫ y, F j y ∂m := fun j => integral_nonneg (hF j)
    have hle : (∫ y, F i y ∂m) ≤ ∑ j, ∫ y, F j y ∂m :=
      Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    have hi0 : (∫ y, F i y ∂m) = 0 := by
      exact le_antisymm (hle.trans (neg_nonneg.mp hsum)) (hn i)
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (hF i)) hiF).mp hi0
    exact congrFun ((Continuous.ae_eq_iff_eq m hcF continuous_const).mp hae) x
  have hq0 (x : E) : fderiv ℝ q x = 0 := by
    by_cases hx : x ∈ V
    · apply ContinuousLinearMap.coe_injective
      change (fderiv ℝ q x : E →ₗ[ℝ] ℝ) = 0
      apply v.toBasis.ext
      intro i
      change fderiv ℝ q x (v i) = 0
      rcases mul_eq_zero.mp (hzero i x) with h | h
      · rw [hder hx, h, mul_zero]
      · exact h
    · exact hder0 hx
  have hconst : ∀ x, q x = q c := fun x =>
    is_const_of_fderiv_eq_zero (hq.differentiable (by decide)) hq0 x c
  intro x hx
  by_contra! h
  have hqx : 0 < q x := by simpa [q, cutoff, hx] using expNegInvGlue.pos_of_pos (sub_pos.mpr h)
  have hqc' : q c = 0 := by simp [q, cutoff, hc]
  exact hqx.ne' ((hconst x).trans hqc')

end Comparison

end DirichletComparison

open DirichletComparison

theorem OMA.solution : type_of% @OMA.S_mo_364269.main := by
  intro d Ω c hd hΩ hbounded hball
  dsimp only
  intro φ ev b hφ hb hφe s a u g hs hs' ha hud huc hu hg hun huz hgn hgs hspec hbound
  let E := OMA.S_mo_364269.Point d
  let μ := (volume : Measure E).restrict Ω
  let V := Ω \ Metric.closedBall c 1
  have hV : IsOpen V := hΩ.sdiff Metric.isClosed_closedBall
  have hVΩ : V ⊆ Ω := fun _ hx => hx.1
  have hVB : V ⊆ Ω \ Metric.ball c 1 := fun _ hx =>
    ⟨hx.1, fun hh => hx.2 (Metric.ball_subset_closedBall hh)⟩
  have hKΩ := hbounded.isCompact_closure
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict Ω) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hKΩ.measure_lt_top⟩
  let U := hu.toLp u
  let G := hg.toLp g
  have hba (j : ℕ) : (b j : E → ℝ) =ᵐ[μ] φ j := by
    rw [← hb j]
    exact (hφ j).coeFn_toLp
  have hev (j : ℕ) : 0 < ev j := (hφe j).1
  have hcd (j : ℕ) : ContDiffOn ℝ 2 (φ j) Ω := (hφe j).2.2.1
  have hct (j : ℕ) : ContinuousOn (φ j) (closure Ω) := (hφe j).2.1
  have hz (j : ℕ) : ∀ x ∈ frontier Ω, φ j x = 0 := (hφe j).2.2.2.1
  have heq (j : ℕ) (x : E) (hx : x ∈ Ω) : -lap (φ j) x = ev j * φ j x := by
    rw [← lap_on hΩ hx]
    exact (hφe j).2.2.2.2 x hx
  have hGpos : ∀ᵐ x ∂μ, 0 ≤ G x := by
    filter_upwards [hg.coeFn_toLp, ae_restrict_mem hΩ.measurableSet (μ := volume)] with x hx hxΩ
    rw [hx]
    exact hgn x hxΩ
  have hGcoeff (j : ℕ) : (b.repr G) j = (ev j) ^ s * (b.repr U) j := by
    rw [HilbertBasis.repr_apply_apply, real_inner_comm G (b j), lp_pair hg.coeFn_toLp (hba j),
      HilbertBasis.repr_apply_apply, real_inner_comm U (b j), lp_pair hu.coeFn_toLp (hba j)]
    exact hspec j
  have hweak (q : E → ℝ) (hq : ContDiff ℝ 2 q) (hqc : HasCompactSupport q)
      (hqs : tsupport q ⊆ V) (hqn : ∀ x, 0 ≤ q x) :
      0 ≤ ∫ x, u x * lap q x := by
    have hQ : MemLp q 2 μ :=
      (hq.continuous.memLp_of_hasCompactSupport (μ := volume) hqc).mono_measure Measure.restrict_le_self
    have hds : tsupport (lap q) ⊆ Ω := support_lap.trans (hqs.trans hVΩ)
    have hdc : HasCompactSupport (lap q) := hqc.of_isClosed_subset (isClosed_tsupport _) support_lap
    have hD : MemLp (lap q) 2 μ :=
      ((continuousOn_univ.mp (cont_lap isOpen_univ hq.contDiffOn)).memLp_of_hasCompactSupport
        (μ := volume) hdc).mono_measure Measure.restrict_le_self
    let Q := hQ.toLp q
    let D := hD.toLp (lap q)
    have hDcoeff (j : ℕ) : (b.repr D) j = -(ev j) * (b.repr Q) j := by
      rw [HilbertBasis.repr_apply_apply, restrict_pair (hba j) hD.coeFn_toLp hds,
        HilbertBasis.repr_apply_apply, restrict_pair (hba j) hQ.coeFn_toLp (hqs.trans hVΩ),
        ← green hΩ (hcd j) hq hqc (hqs.trans hVΩ), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ Ω
      · have he := heq j x hx
        nlinarith only [congrArg (fun z : ℝ => z * q x) he]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hVΩ (hqs h)))]
        simp
    have hGQ : ⟪G, Q⟫_ℝ = 0 := by
      rw [lp_pair hg.coeFn_toLp hQ.coeFn_toLp]
      apply integral_eq_zero_of_ae
      filter_upwards with x
      by_cases hx : x ∈ V
      · simp [hgs x (hVB hx)]
      · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hqs h))]
    have hRQ (t : ℝ) (ht : 0 < t) : 0 ≤ ⟪resolvent b ev hev G t ht, Q⟫_ℝ := by
      rw [lp_pair EventuallyEq.rfl hQ.coeFn_toLp]
      apply integral_nonneg_of_ae
      filter_upwards [dirichlet_resolvent_pos hΩ hKΩ b ev hev φ hba hcd hct hz heq G hGpos t ht]
        with x hx
      exact mul_nonneg hx (hqn x)
    rw [← restrict_pair hu.coeFn_toLp hD.coeFn_toLp hds]
    exact spectral_sign b ev hev U G Q D s hs hs' hGcoeff hDcoeff hGQ hRQ
  intro x hx
  by_cases hxB : x ∈ Metric.closedBall c 1
  · exact hbound x (by rw [← Metric.closedBall_sdiff_ball]; exact ⟨hxB, hx.2⟩)
  · have hxV : x ∈ V := ⟨hx.1, hxB⟩
    by_contra! hux
    let r := (a + u x) / 2
    have har : a < r := by dsimp [r]; linarith
    have hrx : r < u x := by dsimp [r]; linarith
    let K := (closure Ω ∩ (Metric.ball c 1)ᶜ) ∩ u ⁻¹' Ici r
    have hKC : IsCompact K := by
      apply hKΩ.of_isClosed_subset
      · exact (huc.mono inter_subset_left).preimage_isClosed_of_isClosed
          (isClosed_closure.inter Metric.isOpen_ball.isClosed_compl) isClosed_Ici
      · exact fun y hy => hy.1.1
    have hKV : K ⊆ V := by
      intro y hy
      have hyu : r ≤ u y := hy.2
      have hyΩ : y ∈ Ω := by
        by_contra hn
        have hyf : y ∈ frontier Ω := by
          rw [frontier, hΩ.interior_eq]
          exact ⟨hy.1.1, hn⟩
        linarith [huz y hyf]
      refine ⟨hyΩ, ?_⟩
      intro hyB
      have hys : y ∈ Metric.sphere c 1 := by
        rw [← Metric.closedBall_sdiff_ball]
        exact ⟨hyB, hy.1.2⟩
      linarith [hbound y hys]
    have hpos (y : E) (hy : y ∈ V) (huy : r < u y) : y ∈ K :=
      ⟨⟨subset_closure hy.1, (hVB hy).2⟩, huy.le⟩
    have hc : c ∉ V := fun hh => hh.2 (Metric.mem_closedBall_self (by norm_num))
    exact hrx.not_ge (truncate_comparison hV (hud.mono hVΩ) r hKC hKV hpos hc hweak x hxV)
