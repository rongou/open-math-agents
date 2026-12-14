import OMAStatements.S_mo_476117

open Filter Set
open scoped Topology Interval

namespace OMA.S_mo_476117

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma group_norm {U : ℝ → H →L[ℂ] H} (hU : IsUnitaryGroup U) (t : ℝ) :
    ‖U t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [hU.isometry, one_mul]

omit [CompleteSpace H] in
private lemma orbit_shift {U V : ℝ → H →L[ℂ] H} (hU : IsUnitaryGroup U)
    (hV : IsUnitaryGroup V) (A : H →L[ℂ] H) (s t : ℝ) :
    U (s + t) * A * V (-(s + t)) = U s * (U t * A * V (-t)) * V (-s) := by
  rw [show -(s + t) = -t + -s by ring, hU.add, hV.add]
  simp only [mul_assoc]

private lemma averages {U V : ℝ → H →L[ℂ] H} (hU : IsUnitaryGroup U)
    (hV : IsUnitaryGroup V) (h : Continuous (fun t => U t * V (-t))) (δ : ℝ) :
    HasDerivAt (fun t => U t * (δ⁻¹ • ∫ s in (0 : ℝ)..δ, U s * V (-s)) * V (-t))
      (δ⁻¹ • (U δ * V (-δ) - 1)) 0 := by
  let f : ℝ → H →L[ℂ] H := fun t => U t * V (-t)
  have hf : Continuous f := h
  let P : ℝ → H →L[ℂ] H := fun z => ∫ s in (0 : ℝ)..z, f s
  have hP (z : ℝ) : HasDerivAt P (f z) z :=
    (hf.integral_hasStrictDerivAt 0 z).hasDerivAt
  have hshift : HasDerivAt (fun t : ℝ => t + δ) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const δ
  have hd : HasDerivAt (fun t : ℝ => P (t + δ)) (f δ) 0 := by
    simpa [Function.comp_def] using (hP (0 + δ)).scomp 0 hshift
  have hdiff := (hd.sub (hP 0)).const_smul δ⁻¹
  have heq (t : ℝ) :
      U t * (δ⁻¹ • ∫ s in (0 : ℝ)..δ, f s) * V (-t) =
        δ⁻¹ • (P (t + δ) - P t) := by
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    let L : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) := ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) (U t) (V (-t))
    change L (∫ s in (0 : ℝ)..δ, f s) = P (t + δ) - P t
    rw [← L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 δ)]
    have hfun (s : ℝ) : L (f s) = f (t + s) := by
      change U t * (U s * V (-s)) * V (-t) = U (t + s) * V (-(t + s))
      simpa only [mul_one] using (orbit_shift hU hV (1 : H →L[ℂ] H) t s).symm
    simp_rw [hfun]
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    apply eq_sub_of_add_eq'
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 t) (hf.intervalIntegrable t (t + δ))
  rw [show (fun t => U t * (δ⁻¹ • ∫ s in (0 : ℝ)..δ, f s) * V (-t)) =
    (fun t => δ⁻¹ • (P (t + δ) - P t)) from funext heq]
  have hzero : f 0 = 1 := by simp [f, hU.zero, hV.zero]
  rw [← hzero]
  exact hdiff

private lemma average_close {f : ℝ → H →L[ℂ] H} (hf : Continuous f) (hf0 : f 0 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ‖δ⁻¹ • (∫ t in (0 : ℝ)..δ, f t) - 1‖ < ε := by
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.1 hf.continuousAt (ε / 2) (half_pos hε)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  refine ⟨δ, hδ, ?_⟩
  have hb (t : ℝ) (ht : t ∈ Ι (0 : ℝ) δ) : ‖f t - 1‖ ≤ ε / 2 := by
    rw [uIoc_of_le hδ.le] at ht
    have ht' : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      exact ht.2.trans_lt (half_lt_self hr)
    simpa only [dist_eq_norm, hf0] using (hnear ht').le
  have heq :
      δ⁻¹ • (∫ t in (0 : ℝ)..δ, f t - 1) =
        δ⁻¹ • (∫ t in (0 : ℝ)..δ, f t) - 1 := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 δ)
      (continuous_const.intervalIntegrable 0 δ), smul_sub, intervalIntegral.integral_const,
      sub_zero, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  rw [← heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
  calc
    _ ≤ δ⁻¹ * ((ε / 2) * |δ - 0|) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const hb)
        (inv_nonneg.mpr hδ.le)
    _ = ε / 2 := by rw [sub_zero, abs_of_nonneg hδ.le]; field_simp
    _ < ε := half_lt_self hε

omit [CompleteSpace H] in
private lemma graph_transport {U V : ℝ → H →L[ℂ] H} (hU : IsUnitaryGroup U)
    (hV : IsUnitaryGroup V) {A B : H →L[ℂ] H} (hA : IsUnit A)
    (hd : HasDerivAt (fun t => U t * A * V (-t)) B 0) (x y : H) :
    HasDerivAt (fun t => V t x) y 0 ↔
      HasDerivAt (fun t => U t (A x)) (A y + B x) 0 := by
  let F : ℝ → H →L[ℂ] H := fun t => U t * A * V (-t)
  change HasDerivAt F B 0 at hd
  have hF0 : F 0 = A := by simp [F, hU.zero, hV.zero]
  have hFv (t : ℝ) : F t (V t x) = U t (A x) := by
    have hcancel : V (-t) * V t = 1 := by
      rw [← hV.add, neg_add_cancel, hV.zero]
    change (U t * A * V (-t) * V t) x = _
    rw [mul_assoc (U t * A), hcancel, mul_one]
    rfl
  let E : ℝ → H := fun t => (F t - A) (V t x)
  have hE : HasDerivAt E (B x) 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have hVs : Tendsto (fun t => V t x) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
      have h0 := (hV.strong x).continuousAt (x := (0 : ℝ))
      simpa [hV.zero] using h0.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    have hFs := hasDerivAt_iff_tendsto_slope_zero.mp hd
    simp only [zero_add, hF0] at hFs
    have heval : Continuous (fun p : (H →L[ℂ] H) × H => p.1 p.2) := by fun_prop
    have hlim := heval.continuousAt.tendsto.comp (hFs.prodMk_nhds hVs)
    have hE0 : E 0 = 0 := by simp [E, hF0]
    simpa [Function.comp_def, E, hF0, hE0] using hlim
  have hEq (t : ℝ) : A (V t x) + E t = U t (A x) := by
    rw [← hFv t]
    change A (V t x) + (F t (V t x) - A (V t x)) = F t (V t x)
    abel
  constructor
  · intro hy
    have hy' := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hy
    change HasDerivAt (fun t => A (V t x)) (A y) 0 at hy'
    convert hy'.add hE using 1
    funext t
    exact (hEq t).symm
  · intro hu
    obtain ⟨a, rfl⟩ := hA
    have he (t : ℝ) : U t ((a : H →L[ℂ] H) x) - E t = (a : H →L[ℂ] H) (V t x) := by
      rw [← hEq, add_sub_cancel_right]
    have hv : HasDerivAt (fun t => (a : H →L[ℂ] H) (V t x)) ((a : H →L[ℂ] H) y) 0 := by
      convert hu.sub hE using 1
      · funext t
        exact (he t).symm
      · exact (add_sub_cancel_right _ _).symm
    have hv' := ((↑a⁻¹ : H →L[ℂ] H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
    have hinv (z : H) : (↑a⁻¹ : H →L[ℂ] H) ((a : H →L[ℂ] H) z) = z := by
      change ((↑a⁻¹ : H →L[ℂ] H) * (a : H →L[ℂ] H)) z = z
      simp
    change HasDerivAt (fun t => (↑a⁻¹ : H →L[ℂ] H) ((a : H →L[ℂ] H) (V t x)))
      ((↑a⁻¹ : H →L[ℂ] H) ((a : H →L[ℂ] H) y)) 0 at hv'
    simpa only [hinv] using hv'

private lemma continuity_of_averages {U V : ℝ → H →L[ℂ] H} (hU : IsUnitaryGroup U)
    (hV : IsUnitaryGroup V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ A B : H →L[ℂ] H, IsUnit A ∧ ‖A - 1‖ < ε ∧
      HasDerivAt (fun t => U t * A * V (-t)) B 0) :
    Continuous (fun t => U t * V (-t)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨A, B, _, hA, hd⟩ := h (ε / 3) (by positivity)
  let F : ℝ → H →L[ℂ] H := fun t => U t * A * V (-t)
  have hF : ContinuousAt F s := by
    have hs : ContinuousAt (fun t : ℝ => t - s) s := by fun_prop
    have h0 : ContinuousAt (fun t : ℝ => F (t - s)) s := by
      have hAt : ContinuousAt F ((fun t : ℝ => t - s) s) := by
        simpa only [sub_self] using hd.continuousAt
      exact hAt.comp (f := fun t : ℝ => t - s) hs
    have hprod : ContinuousAt (fun t : ℝ => U s * F (t - s) * V (-s)) s :=
      (continuousAt_const.mul h0).mul continuousAt_const
    have hh (t : ℝ) : F t = U s * F (t - s) * V (-s) := by
      have hsum : s + (t - s) = t := by ring
      simpa only [F, hsum] using orbit_shift hU hV A s (t - s)
    simpa only [← hh] using hprod
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hF (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hbound (r : ℝ) : dist (U r * V (-r)) (F r) ≤ ‖A - 1‖ := by
    rw [dist_eq_norm, norm_sub_rev]
    change ‖U r * A * V (-r) - U r * V (-r)‖ ≤ _
    rw [show U r * A * V (-r) - U r * V (-r) = U r * (A - 1) * V (-r) by noncomm_ring]
    calc
      _ ≤ ‖U r * (A - 1)‖ * ‖V (-r)‖ := norm_mul_le _ _
      _ ≤ (‖U r‖ * ‖A - 1‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) (group_norm hV _) (norm_nonneg _) (by positivity)
      _ ≤ ‖A - 1‖ := by
        rw [mul_one]
        exact mul_le_of_le_one_left (norm_nonneg _) (group_norm hU _)
  have htri := dist_triangle (U t * V (-t)) (F t) (U s * V (-s))
  have htri' := dist_triangle (F t) (F s) (U s * V (-s))
  have hs := hbound s
  rw [dist_comm] at hs
  linarith only [htri, htri', hbound t, hs, hdist ht, hA]

end OMA.S_mo_476117

open OMA.S_mo_476117

theorem OMA.solution : type_of% @OMA.S_mo_476117.main := by
  intro H _ _ _ U V hU hV
  constructor
  · intro h ε hε
    have hc : Continuous (fun t => U t * V (-t)) := by
      simpa only [Function.comp_def, neg_neg] using h.comp continuous_neg
    have hz : U 0 * V (-0) = 1 := by simp [hU.zero, hV.zero]
    obtain ⟨δ, hδ, hclose⟩ := average_close hc hz (lt_min hε zero_lt_one)
    let A := δ⁻¹ • (∫ s in (0 : ℝ)..δ, U s * V (-s))
    let B := δ⁻¹ • (U δ * V (-δ) - 1)
    have hA : IsUnit A := by
      have hn : ‖1 - A‖ < 1 := by
        rw [norm_sub_rev]
        exact hclose.trans_le (min_le_right ε 1)
      exact sub_sub_self 1 A ▸ (Units.oneSub (1 - A) hn).isUnit
    have hd : HasDerivAt (fun t => U t * A * V (-t)) B 0 := averages hU hV hc δ
    exact ⟨A, B, hA, hclose.trans_le (min_le_left ε 1), hd, graph_transport hU hV hA hd⟩
  · intro h
    have hc := continuity_of_averages hU hV (fun ε hε => by
      obtain ⟨A, B, hA, he, hd, _⟩ := h ε hε
      exact ⟨A, B, hA, he, hd⟩)
    simpa only [Function.comp_def, neg_neg] using hc.comp continuous_neg
