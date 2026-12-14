import OMAStatements.S_mo_115802

/- The crux is to split the inverse square-root multiplier at a positive heat-kernel cutoff.

   ∀ {N : ℕ} {m : ℝ} (hm : m ≠ 0)
     (v w : Space N →ᵇ ℝ) (U : TemperedDistribution (Space N) ℂ)
     (hv : Represents U v)
     (hw : Represents (massiveOperator m U) (fun x => w x + v x))
     {ε : ℝ} (hε : 0 < ε),
     ∃ (T : (Space N →ᵇ ℝ) →L[ℝ] (Space N →ᵇ ℝ))
       (A : Space N → (Space N →ᵇ ℝ)),
       ‖T‖ ≤ ε ∧ AnalyticAt ℝ A 0 ∧
         ∀ h : Space N, orbit v h = A h + T (orbit w h)

   The short-time kernel gives T and the translates of the long-time convolution give A.
-/

open OMA.S_mo_115802 MeasureTheory Set Filter Metric BoundedContinuousFunction
open scoped Topology NNReal ENNReal ContDiff BigOperators FourierTransform Convolution

private noncomputable def orbit {N : ℕ} (v : Space N →ᵇ ℝ)
    (h : Space N) : Space N →ᵇ ℝ :=
  v.compContinuous ⟨fun x => x + h, continuous_id.add continuous_const⟩

private theorem orbit_zero {N : ℕ} (v : Space N →ᵇ ℝ) : orbit v 0 = v := by
  ext x
  change v (x + 0) = v x
  rw [add_zero]

private theorem orbit_continuousAt {N : ℕ} {v : Space N →ᵇ ℝ}
    (hv : IsHolderContinuous (⇑v)) : ContinuousAt (orbit v) 0 := by
  obtain ⟨α, L, hα, _, hL, h⟩ := hv
  have hb (x : Space N) : ‖orbit v x - orbit v 0‖ ≤ L * ‖x‖ ^ α := by
    apply (norm_le (by positivity)).2
    intro y
    rw [BoundedContinuousFunction.sub_apply, orbit_zero]
    change ‖v (y+x) - v y‖ ≤ L * ‖x‖ ^ α
    simpa only [add_sub_cancel_left] using h (y+x) y
  have hlim : Tendsto (fun x : Space N => L * ‖x‖ ^ α) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : Space N => L * ‖x‖ ^ α) :=
      continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr hα.le))
    have ht := hc.continuousAt (x := (0 : Space N))
    rw [ContinuousAt] at ht
    simpa only [norm_zero, Real.zero_rpow hα.ne', mul_zero] using ht
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hb hlim

private theorem regularOfOrbit {N : ℕ} {v : Space N →ᵇ ℝ}
    (ha : AnalyticAt ℝ (orbit v) 0) :
    ContDiff ℝ ⊤ (⇑v) ∧
      ∀ j : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ j (⇑v) x‖ ≤ B := by
  let ev (x : Space N) := BoundedContinuousFunction.evalCLM ℝ x (β := ℝ)
  have he (x : Space N) : ev x ∘ orbit v = fun h => v (x + h) := rfl
  constructor
  · apply AnalyticOnNhd.contDiff
    intro x _
    have hx : AnalyticAt ℝ (fun h => v (x + h)) 0 := by
      rw [← he]
      exact ((ev x).analyticAt (orbit v 0)).comp ha
    have hk : AnalyticAt ℝ (fun y : Space N => y - x) x :=
      analyticAt_id.sub analyticAt_const
    have h : AnalyticAt ℝ ((fun h => v (x + h)) ∘ fun y => y - x) x := by
      apply AnalyticAt.comp _ hk
      simpa only [sub_self] using hx
    simpa [Function.comp_def, add_comm x] using h
  · intro j
    refine ⟨‖iteratedFDeriv ℝ j (orbit v) 0‖, fun x => ?_⟩
    have hn : ‖ev x‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun w => by
          change ‖w x‖ ≤ 1 * ‖w‖
          simpa only [one_mul] using w.norm_coe_le_norm x)
    have h := (ev x).norm_iteratedFDeriv_comp_left
      (ha.contDiffAt (n := ⊤)) (by simp : (j : ℕ∞ω) ≤ ⊤)
    rw [he, iteratedFDeriv_comp_add_left, add_zero] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg _))

private theorem analyticOfSmallPerturbation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {W A : E → F} {G : F → F} {T : F →L[ℝ] F}
    (hW : ContinuousAt W 0) (hA : AnalyticAt ℝ A 0)
    (hG : AnalyticAt ℝ G (W 0)) (hsmall : ‖T‖ * ‖fderiv ℝ G (W 0)‖ < 1)
    (heq : ∀ h, W h = A h + T (G (W h))) :
    AnalyticAt ℝ W 0 := by
  let Q : F → F := fun w => w - T (G w)
  have hQ : AnalyticAt ℝ Q (W 0) :=
    analyticAt_id.sub ((T.analyticAt (G (W 0))).comp hG)
  have hD : HasFDerivAt Q (1 - T.comp (fderiv ℝ G (W 0))) (W 0) :=
    (hasFDerivAt_id (W 0)).sub (T.hasFDerivAt.comp _ hG.differentiableAt.hasFDerivAt)
  obtain ⟨d, hd⟩ := isUnit_one_sub_of_norm_lt_one
    ((ContinuousLinearMap.opNorm_comp_le T _).trans_lt hsmall)
  let e : F ≃L[ℝ] F := ContinuousLinearEquiv.unitsEquiv ℝ F d
  have hDe : HasFDerivAt Q (e : F →L[ℝ] F) (W 0) := by
    convert hD using 1
    exact hd
  have hs := hQ.hasStrictFDerivAt.congr_fderiv hDe.fderiv
  let P := hs.toOpenPartialHomeomorph Q
  have hP : AnalyticAt ℝ P.symm (Q (W 0)) :=
    P.analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source hQ hDe.fderiv
  have hQA (h : E) : Q (W h) = A h := sub_eq_iff_eq_add.mpr (heq h)
  have hPA : AnalyticAt ℝ (P.symm ∘ A) 0 := by
    apply AnalyticAt.comp _ hA
    rwa [← hQA 0]
  apply hPA.congr
  have hnear := hW.eventually hs.eventually_left_inverse
  filter_upwards [hnear] with h hh
  change P.symm (Q (W h)) = W h at hh
  change P.symm (A h) = W h
  rw [← hQA]
  exact hh

private theorem decayFDeriv {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : Space N → F} (hv : Differentiable ℝ v)
    {B : ℝ} (hB : 0 ≤ B)
    (hLip : ∀ x y, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ B * ‖x - y‖)
    (hdecay : ExponentialDecay v) : ExponentialDecay (fderiv ℝ v) := by
  obtain ⟨c, K, R, hc, hK, hR, h⟩ := hdecay
  refine ⟨c / 2, K * Real.exp c + K + B, R + 1, by positivity, by positivity,
    by positivity, ?_⟩
  intro x hx
  let t := Real.exp (-(c / 2) * ‖x‖)
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  let z := x + t • y
  have hzx : ‖z - x‖ = t := by simp [z, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hy]
  have hxz : ‖x - z‖ = t := by rw [norm_sub_rev, hzx]
  have hnormz : ‖x‖ ≤ ‖z‖ + t := by
    simpa [hxz] using norm_add_le z (x - z)
  have hzR : R ≤ ‖z‖ := by linarith
  have hzexp : Real.exp (-c * ‖z‖) ≤ Real.exp c * (t * t) := by
    unfold t
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hxexp : Real.exp (-c * ‖x‖) = t * t := by
    unfold t
    rw [← Real.exp_add]
    congr 1
    ring
  have hrem := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => hv w) (fun w hw => (hLip w x).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hw) hB))
    (mem_closedBall_self ht.le) (mem_closedBall_iff_norm.mpr hzx.le)
  have hybound : t * ‖fderiv ℝ v x y‖ ≤
      (K * Real.exp c + K + B) * (t * t) := by
    have hlin : ‖fderiv ℝ v x (z - x)‖ = t * ‖fderiv ℝ v x y‖ := by
      simp [z, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    calc
      t * ‖fderiv ℝ v x y‖ = ‖fderiv ℝ v x (z - x)‖ := hlin.symm
      _ ≤ ‖v z - v x‖ + ‖v z - v x - fderiv ℝ v x (z - x)‖ := by
        simpa using norm_sub_le (v z - v x) (v z - v x - fderiv ℝ v x (z - x))
      _ ≤ ‖v z‖ + ‖v x‖ + (B * t) * t := add_le_add (norm_sub_le _ _) (by simpa [hzx] using hrem)
      _ ≤ _ := by
        have hx' := h x (by linarith)
        have hz' := (h z hzR).trans (mul_le_mul_of_nonneg_left hzexp hK.le)
        rw [hxexp] at hx'
        calc
          _ ≤ K * (Real.exp c * (t * t)) + K * (t * t) + (B * t) * t :=
            add_le_add_left (add_le_add hz' hx') _
          _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left ht).mp (by linear_combination hybound)

private theorem allDecay {N : ℕ} {u : Space N → ℝ}
    (hu : ContDiff ℝ ⊤ u)
    (hb : ∀ j : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ B)
    (hdecay : ExponentialDecay u) (j : ℕ) :
    ExponentialDecay (iteratedFDeriv ℝ j u) := by
  induction j with
  | zero => simpa [ExponentialDecay, norm_iteratedFDeriv_zero] using hdecay
  | succ j ih =>
    let v := iteratedFDeriv ℝ j u
    have hv : ContDiff ℝ ⊤ v := hu.iteratedFDeriv_right (by simp)
    obtain ⟨B, hbound⟩ := hb (j + 2)
    have hB : 0 ≤ B := (norm_nonneg _).trans (hbound 0)
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ (j + 1) u) :=
      hu.differentiable_iteratedFDeriv (by simp)
    have hLip (x y : Space N) : ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ B * ‖x - y‖ := by
      let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Space N) ℝ).symm
      have he (z : Space N) : iteratedFDeriv ℝ (j + 1) u z = e (fderiv ℝ v z) :=
        congrFun iteratedFDeriv_succ_eq_comp_left z
      have hnorm : ‖fderiv ℝ v x - fderiv ℝ v y‖ =
          ‖iteratedFDeriv ℝ (j + 1) u x - iteratedFDeriv ℝ (j + 1) u y‖ := by
        rw [he x, he y, ← e.map_sub, e.norm_map]
      rw [hnorm]
      apply convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ => hdiff z) _ (mem_univ y) (mem_univ x)
      intro z _
      simpa only [norm_fderiv_iteratedFDeriv] using hbound z
    simpa only [ExponentialDecay, ← norm_fderiv_iteratedFDeriv] using
      decayFDeriv (hv.differentiable (by simp)) hB hLip ih

private theorem localSeriesBound {g : ℝ → ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x) :
    ∃ (r C : ℝ≥0), 0 < r ∧ ∀ y ∈ ball x (r : ℝ),
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall g p y r ∧
        ∀ j, ‖p j‖₊ * r ^ j ≤ C := by
  obtain ⟨p, R, hp⟩ := hg
  obtain ⟨ρ, hρ, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let r := ρ / 2
  have hr : 0 < r := div_pos (ENNReal.coe_pos.mp hρ) (by norm_num)
  have hrR : (↑(r + r) : ℝ≥0∞) < R := by
    convert hρR using 1
    rw [show r + r = ρ by dsimp [r]; ring]
  have hrp : (↑(r + r) : ℝ≥0∞) < p.radius := hrR.trans_le hp.r_le
  let M (j : ℕ) := ∑' s : Σ l : ℕ, {s : Finset (Fin (j + l)) // s.card = l},
    ‖p (j + s.1)‖₊ * r ^ s.1
  have hs : Summable (fun j => M j * r ^ j) := by
    simpa only [M, ← NNReal.tsum_mul_right] using
      (NNReal.summable_sigma.1 (p.changeOriginSeries_summable_aux₁ hrp)).2
  refine ⟨r, ∑' j, M j * r ^ j, hr, ?_⟩
  intro y hy
  have hz : ‖y - x‖₊ < r := by
    exact_mod_cast (show ‖y - x‖ < (r : ℝ) by simpa [dist_eq_norm] using hy)
  have hzR : (↑‖y - x‖₊ : ℝ≥0∞) < R :=
    (ENNReal.coe_lt_coe.mpr hz).trans ((ENNReal.coe_le_coe.mpr (show r ≤ r + r from le_add_of_nonneg_right bot_le)).trans_lt hrR)
  let q := p.changeOrigin (y - x)
  have hq : HasFPowerSeriesOnBall g q y (R - ‖y - x‖₊) := by
    simpa [q, add_comm x] using hp.changeOrigin hzR
  have small : (r : ℝ≥0∞) ≤ R - ‖y - x‖₊ := by
    rw [ENNReal.le_sub_iff_add_le_left ENNReal.coe_ne_top]
    exact (add_le_add_left (ENNReal.coe_le_coe.mpr hz.le) _).trans
      (by simpa using hrR.le)
    exact hzR.le
  refine ⟨q, hq.mono (ENNReal.coe_pos.mpr hr) small, fun j => ?_⟩
  have hM : ‖q j‖₊ ≤ M j := by
    refine (p.nnnorm_changeOrigin_le j (hzR.trans_le hp.r_le)).trans ?_
    apply Summable.tsum_le_tsum
    · intro s
      gcongr
    · exact p.changeOriginSeries_summable_aux₂ (hzR.trans_le hp.r_le) j
    · exact p.changeOriginSeries_summable_aux₂ (by
        exact (show (r : ℝ≥0∞) ≤ ↑(r + r) by exact_mod_cast le_add_of_nonneg_right (bot_le : 0 ≤ r)).trans_lt hrp) j
  exact (mul_le_mul_of_nonneg_right hM bot_le).trans (hs.le_tsum j (fun _ _ => bot_le))

private theorem compactSeriesBound {g : ℝ → ℝ} (hg : ∀ x, AnalyticAt ℝ g x)
    (M : ℝ) :
    ∃ (r C : ℝ≥0), 0 < r ∧ ∀ y ∈ Icc (-M) M,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall g p y r ∧
        ∀ j, ‖p j‖₊ * r ^ j ≤ C := by
  choose r C hr h using (fun x => localSeriesBound (hg x))
  obtain ⟨s, hs⟩ := (isCompact_Icc (a := -M) (b := M)).elim_finite_subcover
    (fun x : ℝ => ball x (r x : ℝ)) (fun _ => isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y, mem_ball_self (by exact_mod_cast hr y)⟩)
  let δ : ℝ≥0 := (1 + ∑ x ∈ s, (r x)⁻¹)⁻¹
  have hsumpos : 0 < 1 + ∑ x ∈ s, (r x)⁻¹ := zero_lt_one.trans_le (le_add_of_nonneg_right bot_le)
  have hδ : 0 < δ := inv_pos.mpr hsumpos
  refine ⟨δ, ∑ x ∈ s, C x, hδ, ?_⟩
  intro y hy
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hs hy)
  obtain ⟨p, hp, hCp⟩ := h x y hyx
  have hδr : δ ≤ r x := by
    have ht : (r x)⁻¹ ≤ 1 + ∑ x ∈ s, (r x)⁻¹ :=
      (Finset.single_le_sum (f := fun x => (r x)⁻¹) (fun _ _ => bot_le) hxs).trans
        (le_add_of_nonneg_left zero_le_one)
    rw [← inv_inv (r x)]
    exact inv_anti₀ (inv_pos.mpr (hr x)) ht
  refine ⟨p, hp.mono (ENNReal.coe_pos.mpr hδ) (ENNReal.coe_le_coe.mpr hδr), fun j => ?_⟩
  calc
    ‖p j‖₊ * δ ^ j ≤ ‖p j‖₊ * (r x) ^ j := by gcongr
    _ ≤ C x := hCp j
    _ ≤ _ := Finset.single_le_sum (fun _ _ => bot_le) hxs

private noncomputable def composeBounded {X : Type*} [TopologicalSpace X]
    {g : ℝ → ℝ} (hg : Continuous g) (v : X →ᵇ ℝ) : X →ᵇ ℝ := by
  let h := (isCompact_Icc (a := -‖v‖) (b := ‖v‖)).exists_bound_of_continuousOn
    hg.continuousOn
  exact BoundedContinuousFunction.ofNormedAddCommGroup (g ∘ v) (hg.comp v.continuous) (Classical.choose h)
    (fun x => Classical.choose_spec h (v x) (abs_le.mp (v.norm_coe_le_norm x)))

private theorem composeBounded_apply {X : Type*} [TopologicalSpace X]
    {g : ℝ → ℝ} (hg : Continuous g) (v : X →ᵇ ℝ) (x : X) :
    composeBounded hg v x = g (v x) := by
  classical
  unfold composeBounded
  rfl

private theorem analyticComposeBounded {X : Type*} [TopologicalSpace X] [Nonempty X]
    {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (v : X →ᵇ ℝ) :
    AnalyticAt ℝ (composeBounded hg.continuous) v := by
  let w (j : ℕ) (y : ℝ) : ℝ :=
    (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j g y (fun _ => 1)
  have hw (j : ℕ) : Continuous (w j) := by
    apply continuous_const.mul
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ) ℝ (fun _ => 1)).continuous.comp
      (hg.continuous_iteratedFDeriv (by simp))
  obtain ⟨r, C, hr, h⟩ := compactSeriesBound (fun x => hg.analyticOnNhd x (mem_univ x)) ‖v‖
  have hseries (x : X) :=
    h (v x) (abs_le.mp (v.norm_coe_le_norm x))
  have hc {x : X} {p : FormalMultilinearSeries ℝ ℝ ℝ}
      (hp : HasFPowerSeriesOnBall g p (v x) r) (j : ℕ) : w j (v x) = p j (fun _ => 1) := by
    change (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j g (v x) (fun _ => 1) = p j (fun _ => 1)
    rw [← hp.factorial_smul 1 j, nsmul_eq_mul]
    field_simp
  have hb (j : ℕ) : ‖composeBounded (hw j) v‖ ≤ (C : ℝ) / (r : ℝ) ^ j := by
    apply (norm_le (by positivity)).mpr
    intro x
    obtain ⟨p, hp, hpC⟩ := hseries x
    rw [composeBounded_apply, hc hp]
    apply (ContinuousMultilinearMap.le_opNorm _ _).trans
    simp only [norm_one, Finset.prod_const_one, mul_one]
    apply (le_div_iff₀ (by exact_mod_cast pow_pos hr j)).mpr
    exact_mod_cast hpC j
  let q : FormalMultilinearSeries ℝ (X →ᵇ ℝ) (X →ᵇ ℝ) := fun j =>
    ((ContinuousLinearMap.mul ℝ (X →ᵇ ℝ)) (composeBounded (hw j) v)).compContinuousMultilinearMap
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ j (X →ᵇ ℝ))
  have hq (j : ℕ) : ‖q j‖ ≤ (C : ℝ) / (r : ℝ) ^ j := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    simp only [q, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
    have hn := Finset.norm_prod_le Finset.univ m
    apply (norm_mul_le _ _).trans
    exact mul_le_mul (hb j) hn (norm_nonneg _) (by positivity)
  have hqr : (r : ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_bound (C : ℝ)
    intro j
    exact_mod_cast (le_div_iff₀ (by exact_mod_cast pow_pos hr j)).mp (hq j)
  refine ⟨q, r, ⟨hqr, by exact_mod_cast hr, ?_⟩⟩
  intro z hz
  have hsum := (q.hasSum (eball_subset_eball hqr hz))
  convert hsum using 1
  ext x
  obtain ⟨p, hp, _⟩ := hseries x
  have hzx : z x ∈ eball (0 : ℝ) r := by
    simp only [mem_eball_zero_iff] at *
    exact (by exact_mod_cast z.nnnorm_coe_le_nnnorm x : (‖z x‖₊ : ℝ≥0∞) ≤ ‖z‖₊).trans_lt hz
  have hsx := ((BoundedContinuousFunction.evalCLM ℝ x (β := ℝ)).hasSum hsum)
  have hx := hp.hasSum hzx
  rw [composeBounded_apply]
  apply hx.unique
  have hterms (j : ℕ) : (q j (fun _ => z)) x = p j (fun _ => z x) := by
    simp only [q, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn,
      ]
    have he : (fun _ : Fin j => z x) = fun i => (z x) • (fun _ : Fin j => (1 : ℝ)) i := by
      funext i
      simp
    rw [he, ContinuousMultilinearMap.map_smul_univ]
    simp [mul_comm]
    rw [composeBounded_apply, hc hp]
    exact mul_comm _ _
  simpa only [BoundedContinuousFunction.evalCLM_apply, hterms, BoundedContinuousFunction.add_apply] using hsx

private theorem convolutionIntegrable {N : ℕ} {K : Space N → ℝ} (hK : Integrable K)
    (v : Space N →ᵇ ℝ) (x : Space N) :
    Integrable (fun y => K y * v (x-y)) := by
  refine (hK.norm.mul_const ‖v‖).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact hK.aestronglyMeasurable.mul
      (v.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _)

private noncomputable def convolveFun {N : ℕ} {K : Space N → ℝ} (hK : Integrable K)
    (v : Space N →ᵇ ℝ) : Space N →ᵇ ℝ := by
  have hb : BddAbove (range fun x => ‖v x‖) := ⟨‖v‖, by
    rintro _ ⟨x, rfl⟩
    exact v.norm_coe_le_norm x⟩
  let L := ContinuousLinearMap.mul ℝ ℝ
  refine BoundedContinuousFunction.ofNormedAddCommGroup (K ⋆[L] (v : Space N → ℝ))
    (hb.continuous_convolution_right_of_integrable L hK v.continuous)
    ((∫ y, ‖K y‖) * ‖v‖) (fun x => ?_)
  rw [MeasureTheory.convolution_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono (convolutionIntegrable hK v x).norm (hK.norm.mul_const _) fun y => ?_
  change ‖K y * v (x-y)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _)

private theorem convolveFun_apply {N : ℕ} {K : Space N → ℝ} (hK : Integrable K)
    (v : Space N →ᵇ ℝ) (x : Space N) :
    convolveFun hK v x = ∫ y, K y * v (x-y) := rfl

private noncomputable def convolve {N : ℕ} {K : Space N → ℝ} (hK : Integrable K) :
    (Space N →ᵇ ℝ) →L[ℝ] (Space N →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := convolveFun hK
      map_add' := fun v w => by
        ext x
        rw [convolveFun_apply, BoundedContinuousFunction.add_apply, convolveFun_apply, convolveFun_apply,
          ← integral_add (convolutionIntegrable hK v x) (convolutionIntegrable hK w x)]
        simp only [BoundedContinuousFunction.add_apply, mul_add]
      map_smul' := fun c v => by
        ext x
        rw [convolveFun_apply, RingHom.id_apply, BoundedContinuousFunction.smul_apply, convolveFun_apply,
          ← integral_smul]
        simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul]
        congr with y
        ring }
    (∫ y, ‖K y‖) (fun v => by
      apply BoundedContinuousFunction.norm_le (by positivity) |>.mpr
      intro x
      change ‖convolveFun hK v x‖ ≤ _
      rw [convolveFun_apply]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      exact integral_mono (convolutionIntegrable hK v x).norm (hK.norm.mul_const _)
        (fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _)))

private theorem convolve_apply {N : ℕ} {K : Space N → ℝ} (hK : Integrable K)
    (v : Space N →ᵇ ℝ) (x : Space N) :
    convolve hK v x = ∫ y, K y * v (x-y) := rfl

private theorem norm_convolve_le {N : ℕ} {K : Space N → ℝ} (hK : Integrable K) :
    ‖convolve hK‖ ≤ ∫ y, ‖K y‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

private theorem normSquare_temperate {N : ℕ} {m : ℝ} (hm : m ≠ 0) (r : ℝ) :
    (fun x : Space N => (m ^ 2 + (2 * Real.pi * ‖x‖) ^ 2) ^ r).HasTemperateGrowth := by
  let a := (2 * Real.pi) / |m|
  have ha : 0 < a := by dsimp [a]; positivity
  let L := a • ContinuousLinearMap.id ℝ (Space N)
  have h := (Function.HasTemperateGrowth.const (E := Space N) ((m ^ 2) ^ r)).mul
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space N) r).comp L.hasTemperateGrowth)
  change (fun x : Space N => (m ^ 2) ^ r * (1 + ‖L x‖ ^ 2) ^ r).HasTemperateGrowth at h
  suffices he : (fun x : Space N => (m ^ 2 + (2 * Real.pi * ‖x‖) ^ 2) ^ r) =
      (fun x : Space N => (m ^ 2) ^ r * (1 + ‖L x‖ ^ 2) ^ r) by rw [he]; exact h
  funext x
  change _ = (m ^ 2) ^ r * (1 + ‖a • x‖ ^ 2) ^ r
  rw [← Real.mul_rpow (by positivity) (by positivity), norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  congr 1
  dsimp [a]
  rw [div_mul_eq_mul_div, div_pow, sq_abs]
  field_simp

private theorem sameRepresentative {N : ℕ} {U : TemperedDistribution (Space N) ℂ}
    {v w : Space N → ℝ} (hv : Continuous v) (hw : Continuous w)
    (hV : Represents U v) (hW : Represents U w) : v = w := by
  apply Measure.eq_of_ae_eq (μ := volume) _ hv hw
  apply ae_eq_of_integral_contDiff_smul_eq hv.locallyIntegrable hw.locallyIntegrable
  intro g hg hgs
  let φ : SchwartzMap (Space N) ℂ :=
    (show HasCompactSupport (Complex.ofRealCLM ∘ g) from
      hgs.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
  have he := (hV φ).symm.trans (hW φ)
  have hv' : Integrable (fun x => g x * v x) :=
    (hg.continuous.mul hv).integrable_of_hasCompactSupport hgs.mul_right
  have hw' : Integrable (fun x => g x * w x) :=
    (hg.continuous.mul hw).integrable_of_hasCompactSupport hgs.mul_right
  apply Complex.ofReal_injective
  change Complex.ofRealCLM (∫ x, g x * v x) = Complex.ofRealCLM (∫ x, g x * w x)
  rw [← Complex.ofRealCLM.integral_comp_comm hv', ← Complex.ofRealCLM.integral_comp_comm hw']
  simpa [φ, smul_eq_mul, Function.comp_def, mul_comm] using he

private theorem convolveRepresents {N : ℕ} {K : Space N → ℝ}
    (hK : Integrable K) {g : Space N → ℂ} (hg : g.HasTemperateGrowth)
    (hKg : ∀ x, 𝓕 (fun y => (K y : ℂ)) x = g x)
    (heven : ∀ x, g (-x) = g x) (hKeven : ∀ y, K (-y) = K y)
    (v : Space N →ᵇ ℝ) {U : TemperedDistribution (Space N) ℂ} (hU : Represents U v) :
    Represents (TemperedDistribution.fourierMultiplierCLM ℂ g U) (convolve hK v) := by
  intro φ
  rw [TemperedDistribution.fourierMultiplierCLM_apply_apply, hU]
  let k : Space N → ℂ := fun y => K y
  have hk : Integrable k := Complex.ofRealCLM.integrable_comp hK
  let L := ContinuousLinearMap.mul ℂ ℂ
  let b : Space N → ℂ := k ⋆[L] (φ : Space N → ℂ)
  let ψ := SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ φ)
  have hb : Integrable b := hk.integrable_convolution L φ.integrable
  have hφb : BddAbove (range fun x => ‖φ x‖) :=
    ⟨SchwartzMap.seminorm ℝ 0 0 φ,
      by rintro _ ⟨x, rfl⟩; exact SchwartzMap.norm_le_seminorm ℝ φ x⟩
  have hbcont : Continuous b := hφb.continuous_convolution_right_of_integrable L hk φ.continuous
  have hfreq : 𝓕⁻ b = (ψ : Space N → ℂ) := by
    funext x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_mul_convolution_eq hk φ.integrable,
      hKg, heven, ← Real.fourierInv_eq_fourier_neg]
    simp [ψ, SchwartzMap.smulLeftCLM_apply hg, SchwartzMap.fourierInv_coe, smul_eq_mul]
  have hfi : Integrable (𝓕⁻ b) := hfreq.symm ▸ ψ.integrable
  have hfi' : Integrable (𝓕 b) := by
    convert hfi.comp_neg using 1
    funext x
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  have htest : (⇑(𝓕 ψ : SchwartzMap (Space N) ℂ) : Space N → ℂ) = b := by
    rw [SchwartzMap.fourier_coe, ← hfreq, hbcont.fourier_fourierInv_eq hb hfi']
  change (∫ x, (v x : ℂ) * (𝓕 ψ : SchwartzMap (Space N) ℂ) x) = _
  simp_rw [congrFun htest]
  let J (p : Space N × Space N) : ℂ := k p.1 * ((v p.2 : ℂ) * φ (p.2 - p.1))
  have hJ : Integrable J (volume.prod volume) := by
    have hMeas : AEStronglyMeasurable J (volume.prod volume) := by
      refine hk.aestronglyMeasurable.comp_fst.mul ?_
      exact (show Continuous (fun p : Space N × Space N => (v p.2 : ℂ) * φ (p.2 - p.1))
        by fun_prop).aestronglyMeasurable
    apply (integrable_prod_iff hMeas).mpr
    have hφ (y : Space N) : Integrable (fun x => φ (x-y)) :=
      φ.integrable.comp_sub_right y
    constructor
    · filter_upwards with y
      refine ((hφ y).norm.const_mul (‖k y‖ * ‖v‖)).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact (show Continuous (fun x : Space N => J (y,x)) by dsimp [J]; fun_prop).aestronglyMeasurable
      · simp only [J, norm_mul, Complex.norm_real]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm x) (norm_nonneg _)) (norm_nonneg _)
    · refine (hk.norm.mul_const (‖v‖ * ∫ x, ‖φ x‖)).mono' hMeas.norm.integral_prod_right' ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc
        _ ≤ ∫ x, (‖k y‖ * ‖v‖) * ‖φ (x-y)‖ := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((hφ y).norm.const_mul _)
          filter_upwards with x
          simp only [J, norm_mul, Complex.norm_real]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm x) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖φ x‖) y]; ring
  calc
    _ = ∫ p, J p ∂(volume.prod volume) := by
      rw [integral_prod_symm _ hJ]
      apply integral_congr_ae
      filter_upwards with x
      change (v x : ℂ) * (∫ y, k y * φ (x-y)) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [J]
      ring
    _ = ∫ x, ((convolve hK v) x : ℂ) * φ x := by
      rw [integral_prod _ hJ]
      have htrans (y : Space N) : (∫ x, J (y,x)) =
          ∫ x, k y * ((v (x+y) : ℂ) * φ x) := by
        rw [← integral_add_right_eq_self (fun x => J (y,x)) y]
        simp [J]
      simp_rw [htrans]
      let J' (p : Space N × Space N) := k p.1 * ((v (p.2+p.1) : ℂ) * φ p.2)
      have hJ' : Integrable J' (volume.prod volume) := by
        refine ((hk.norm.mul_prod φ.integrable.norm).mul_const ‖v‖).mono' ?_ ?_
        · exact hk.aestronglyMeasurable.comp_fst.mul
            (show Continuous (fun p : Space N × Space N => (v (p.2+p.1) : ℂ) * φ p.2)
              by fun_prop).aestronglyMeasurable
        · filter_upwards with ⟨y,x⟩
          simp only [J', norm_mul, Complex.norm_real]
          calc
            ‖k y‖ * (‖v (x+y)‖ * ‖φ x‖) ≤ ‖k y‖ * (‖v‖ * ‖φ x‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm _) (norm_nonneg _)) (norm_nonneg _)
            _ = _ := by ring
      change (∫ y, ∫ x, J' (y,x)) = _
      rw [← integral_prod _ hJ', integral_prod_symm _ hJ']
      apply integral_congr_ae
      filter_upwards with x
      rw [convolve_apply]
      change _ = Complex.ofRealCLM (∫ y, K y * v (x-y)) * φ x
      rw [← Complex.ofRealCLM.integral_comp_comm (convolutionIntegrable hK v x),
        ← integral_mul_const]
      rw [← integral_neg_eq_self (fun y => J' (y,x))]
      apply integral_congr_ae
      filter_upwards with y
      simp only [J', k, Complex.ofRealCLM_apply, Complex.ofReal_mul,
        sub_eq_add_neg, mul_assoc, hKeven]

private noncomputable def heatKernel {N : ℕ} (s : ℝ) (x : Space N) : ℝ :=
  Real.exp (-(4 * s ^ 2)⁻¹ * ‖x‖ ^ 2) /
    (Real.pi / (4 * s ^ 2)⁻¹) ^ (N / 2 : ℝ)

private theorem heatKernel_nonneg {N : ℕ} (s : ℝ) (x : Space N) :
    0 ≤ heatKernel s x := by unfold heatKernel; positivity

private theorem heatKernel_integrable {N : ℕ} {s : ℝ} (hs : s ≠ 0) :
    Integrable (heatKernel (N := N) s) := by
  let b : ℝ := (4 * s ^ 2)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ))
    (show 0 < (b : ℂ).re from hb) 0 (0 : Space N)
  have h' := Complex.reCLM.integrable_comp h
  have h'' : Integrable (fun x : Space N => Real.exp (-b * ‖x‖ ^ 2)) := by
    convert h' using 1
    ext x
    simp only [Complex.reCLM_apply, zero_mul, add_zero, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact h''.div_const _

private theorem heatKernel_integral {N : ℕ} {s : ℝ} (hs : s ≠ 0) :
    ∫ x : Space N, heatKernel s x = 1 := by
  have hb : 0 < (4 * s ^ 2 : ℝ)⁻¹ := by positivity
  unfold heatKernel
  rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  rw [show Module.finrank ℝ (Space N) = N by simp]
  exact div_self (by positivity)

private theorem heatKernel_fourier {N : ℕ} {s : ℝ} (hs : s ≠ 0) (ξ : Space N) :
    𝓕 (fun x : Space N => (heatKernel s x : ℂ)) ξ =
      (Real.exp (-((2 * Real.pi * ‖ξ‖) ^ 2) * s ^ 2) : ℂ) := by
  let b : ℝ := (4 * s ^ 2)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have h₀ (x : Space N) :
      (heatKernel s x : ℂ) =
        ((↑((Real.pi / b) ^ (N / 2 : ℝ))) : ℂ)⁻¹ *
          Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    simp only [heatKernel, b, Complex.ofReal_div, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    rw [div_eq_inv_mul]
  rw [show (fun x : Space N => (heatKernel s x : ℂ)) =
    (fun x => ((↑((Real.pi / b) ^ (N / 2 : ℝ))) : ℂ)⁻¹ *
      Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2)) from funext h₀]
  change 𝓕 (fun x : Space N => ((↑((Real.pi / b) ^ (N / 2 : ℝ))) : ℂ)⁻¹ •
      Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2)) ξ = _
  have hsmul (c : ℂ) (g : Space N → ℂ) : 𝓕 (fun x => c • g x) ξ = c • 𝓕 g ξ := by
    simp only [Real.fourier_eq', smul_comm _ c, integral_smul]
  rw [hsmul, smul_eq_mul, fourier_gaussian_innerProductSpace (show 0 < (b : ℂ).re from hb)]
  rw [show Module.finrank ℝ (Space N) = N by simp]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / b)]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (show (Real.pi / b) ^ (N / 2 : ℝ) ≠ 0 by positivity)),
      one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  dsimp [b]
  push_cast
  rw [div_inv_eq_mul]
  ring

private noncomputable def heatWeight (m s : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * Real.exp (-(m ^ 2) * s ^ 2)

private theorem heatWeight_nonneg (m s : ℝ) : 0 ≤ heatWeight m s := by
  unfold heatWeight
  positivity

private theorem heatWeight_integrable {m : ℝ} (hm : m ≠ 0) : Integrable (heatWeight m) := by
  exact (integrable_exp_neg_mul_sq (show 0 < m ^ 2 by positivity)).const_mul _

private noncomputable def heatMixture {N : ℕ} (m : ℝ) (I : Set ℝ) (x : Space N) : ℝ :=
  ∫ s in I, heatWeight m s * heatKernel s x

private theorem heatMixture_nonneg {N : ℕ} (m : ℝ) (I : Set ℝ) (x : Space N) :
    0 ≤ heatMixture m I x :=
  integral_nonneg (fun s => mul_nonneg (heatWeight_nonneg m s) (heatKernel_nonneg s x))

private theorem heatMix_integrable_prod {N : ℕ} {m : ℝ} (hm : m ≠ 0) {I : Set ℝ}
    (hI : I ⊆ Ioi 0) :
    Integrable (fun p : ℝ × Space N => heatWeight m p.1 * heatKernel p.1 p.2)
      ((volume.restrict I).prod volume) := by
  have hmeas : Measurable (fun p : ℝ × Space N => heatWeight m p.1 * heatKernel p.1 p.2) := by
    unfold heatWeight heatKernel
    fun_prop
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
  have hva : ∀ᵐ s ∂(volume.restrict I), s ≠ (0 : ℝ) :=
    Filter.Eventually.mono (ae_mono (Measure.restrict_mono hI le_rfl) (ae_restrict_mem measurableSet_Ioi : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), s ∈ Ioi 0))
      (fun _ hs => ne_of_gt hs)
  refine ⟨hva.mono (fun s hs => ?_), ?_⟩
  · change Integrable (fun y : Space N => heatWeight m s * heatKernel s y)
    exact (heatKernel_integrable hs).const_mul _
  · refine (heatWeight_integrable hm).integrableOn.congr ?_
    filter_upwards [hva] with s hs
    simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatWeight_nonneg m s) (heatKernel_nonneg s _))]
    rw [integral_const_mul, heatKernel_integral hs, mul_one]

private theorem heatMixture_integrable {N : ℕ} {m : ℝ} (hm : m ≠ 0) {I : Set ℝ}
    (hI : I ⊆ Ioi 0) : Integrable (heatMixture (N := N) m I) :=
  (heatMix_integrable_prod (N := N) hm hI).integral_prod_right

private theorem heatMixture_integral {N : ℕ} {m : ℝ} (hm : m ≠ 0) {I : Set ℝ}
    (hI : I ⊆ Ioi 0) : ∫ x, heatMixture (N := N) m I x = ∫ s in I, heatWeight m s := by
  unfold heatMixture
  rw [← integral_prod_symm _ (heatMix_integrable_prod hm hI),
    integral_prod _ (heatMix_integrable_prod hm hI)]
  apply integral_congr_ae
  have hva : ∀ᵐ s ∂(volume.restrict I), s ≠ (0 : ℝ) :=
    Filter.Eventually.mono (ae_mono (Measure.restrict_mono hI le_rfl) (ae_restrict_mem measurableSet_Ioi : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), s ∈ Ioi 0))
      (fun _ hs => ne_of_gt hs)
  filter_upwards [hva] with s hs
  rw [integral_const_mul, heatKernel_integral hs, mul_one]


private theorem heatMixture_even {N : ℕ} (m : ℝ) (I : Set ℝ) (x : Space N) :
    heatMixture m I (-x) = heatMixture m I x := by
  simp only [heatMixture, heatKernel, norm_neg]

private theorem heatMixture_fourier {N : ℕ} {m : ℝ} (hm : m ≠ 0) (ξ : Space N) :
    𝓕 (fun x : Space N => (heatMixture m (Ioi 0) x : ℂ)) ξ =
      ((Real.sqrt (m ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2))⁻¹ : ℝ) := by
  let I : Set ℝ := Ioi 0
  let μ := volume.restrict I
  let c (x : Space N) : ℂ := Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I)
  let a (p : ℝ × Space N) := heatWeight m p.1 * heatKernel p.1 p.2
  let b (p : ℝ × Space N) := c p.2 * (a p : ℂ)
  have hc (x : Space N) : ‖c x‖ = 1 := by simp [c, Complex.norm_exp]
  have ha : Integrable a (μ.prod volume) := heatMix_integrable_prod hm (Subset.rfl)
  have hb : Integrable b (μ.prod volume) := by
    refine ha.mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine (show Continuous fun p : ℝ × Space N => c p.2 by dsimp [c]; fun_prop).aestronglyMeasurable.mul ?_
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable ha.aestronglyMeasurable
    · simp only [b, norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact le_of_eq (abs_of_nonneg (mul_nonneg (heatWeight_nonneg m p.1) (heatKernel_nonneg p.1 p.2)))
  rw [Real.fourier_eq']
  change (∫ x, c x * ↑(∫ s, a (s, x) ∂μ)) = _
  trans ∫ p, b p ∂(μ.prod volume)
  · rw [integral_prod_symm _ hb]
    apply integral_congr_ae
    filter_upwards [ha.prod_left_ae] with x hx
    change c x * Complex.ofRealCLM (∫ s, a (s,x) ∂μ) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hx]
    simp only [Complex.ofRealCLM_apply]
    rw [← integral_const_mul]
  · rw [integral_prod _ hb]
    trans ∫ s, (heatWeight m s * Real.exp (-((2 * Real.pi * ‖ξ‖) ^ 2) * s ^ 2) : ℝ) ∂μ
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      have hs0 : s ≠ 0 := ne_of_gt hs
      have he : ∀ x : Space N, b (s,x) = (heatWeight m s : ℂ) * (c x * (heatKernel s x : ℂ)) := by
        intro x
        dsimp [a,b]
        push_cast
        ring
      simp_rw [he, integral_const_mul]
      rw [← show 𝓕 (fun x : Space N => (heatKernel s x : ℂ)) ξ = ∫ x, c x * ↑(heatKernel s x) by
        rw [Real.fourier_eq']; rfl, heatKernel_fourier hs0, Complex.ofReal_mul]
    · let d := m ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2
      have hd : 0 < d := by dsimp [d]; positivity
      have hPi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
      have he (s : ℝ) : heatWeight m s * Real.exp (-((2 * Real.pi * ‖ξ‖) ^ 2) * s ^ 2) =
          (2 / Real.sqrt Real.pi) * Real.exp (-d * s ^ 2) := by
        rw [heatWeight, mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [d]
        ring
      simp_rw [he]
      rw [show (∫ s, ((2 / Real.sqrt Real.pi) * Real.exp (-d * s ^ 2) : ℝ) ∂μ : ℂ) = _ from
        (Complex.ofRealCLM.integral_comp_comm
          ((integrable_exp_neg_mul_sq hd).const_mul (2 / Real.sqrt Real.pi)).integrableOn)]
      apply congrArg Complex.ofReal
      change (∫ s in Ioi (0 : ℝ), (2 / Real.sqrt Real.pi) * Real.exp (-d * s^2)) = (Real.sqrt d)⁻¹
      rw [integral_const_mul, integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le]
      field_simp

private theorem heatMixture_small {N : ℕ} {m : ℝ} (hm : m ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : Space N, ‖heatMixture m (Ioc 0 δ) x‖ ≤ (2 / Real.sqrt Real.pi) * δ := by
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (heatMixture_nonneg m (Ioc 0 δ) _)]
  rw [heatMixture_integral hm (fun _ h => h.1)]
  calc
    _ ≤ ∫ s in Ioc (0 : ℝ) δ, (2 / Real.sqrt Real.pi) := by
      apply setIntegral_mono_on (heatWeight_integrable hm).integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc
      intro s _
      unfold heatWeight
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg m)) (sq_nonneg s)))
    _ = _ := by simp [Real.volume_Ioc, hδ.le, mul_comm]

private theorem heatMixture_split {N : ℕ} {m : ℝ} (hm : m ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    heatMixture (N := N) m (Ioi 0) =ᵐ[volume]
      heatMixture m (Ioc 0 δ) + heatMixture m (Ioi δ) := by
  have ha := (heatMix_integrable_prod (N := N) hm (I := Ioi 0) (Subset.rfl)).prod_left_ae
  filter_upwards [ha] with x hx
  have hsets : Ioc (0 : ℝ) δ ∪ Ioi δ = Ioi 0 := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hδ.trans h
    · intro h
      exact (le_or_gt s δ).elim (fun hs => Or.inl ⟨h, hs⟩) Or.inr
  have hdis : Disjoint (Ioc (0 : ℝ) δ) (Ioi δ) :=
    Set.disjoint_left.mpr fun _ hs ht => ht.not_ge hs.2
  change ∫ s in Ioi (0 : ℝ), heatWeight m s * heatKernel s x =
    (∫ s in Ioc (0 : ℝ) δ, heatWeight m s * heatKernel s x) +
      ∫ s in Ioi δ, heatWeight m s * heatKernel s x
  rw [← hsets]
  rw [setIntegral_union hdis measurableSet_Ioi]
  · exact hx.mono_measure (Measure.restrict_mono (fun _ h => h.1) le_rfl)
  · exact hx.mono_measure (Measure.restrict_mono (fun _ h => hδ.trans h) le_rfl)

private theorem realExpSeries (x : ℝ) : HasSum (fun n : ℕ => x^n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem analyticWeightedExp {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : X → ℝ} (ha : Continuous a) {L : X → E →L[ℝ] ℝ} (hL : Continuous L)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖a x‖ * Real.exp ‖L x‖ ≤ C) :
    ∃ F : E → X →ᵇ ℝ, AnalyticAt ℝ F 0 ∧
      ∀ h, ‖h‖ < 1 → ∀ x, F h x = a x * Real.exp (L x h) := by
  classical
  let M (n : ℕ) (x : X) : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ :=
    (a x / n.factorial) •
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap fun _ => L x)
  have hap (n : ℕ) (x : X) (v : Fin n → E) :
      M n x v = (a x / n.factorial) * ∏ i, L x (v i) := by
    simp [M, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have hbound (n : ℕ) (v : Fin n → E) (x : X) :
      ‖M n x v‖ ≤ C * ∏ i, ‖v i‖ := by
    rw [hap, norm_mul, norm_div, Real.norm_natCast]
    calc
      _ ≤ (‖a x‖ / n.factorial) * ∏ i, (‖L x‖ * ‖v i‖) := by
        gcongr
        exact (Finset.norm_prod_le _ _).trans
          (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (L x).le_opNorm (v i)))
      _ = (‖a x‖ * (‖L x‖ ^ n / n.factorial)) * ∏ i, ‖v i‖ := by
        rw [Finset.prod_mul_distrib]
        simp [Finset.prod_const]
        ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (?_ : ‖a x‖ * (‖L x‖ ^ n / n.factorial) ≤ C) (by positivity)
        apply (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hb x)
        exact (realExpSeries (‖L x‖)).summable.le_tsum n (fun _ _ => by positivity) |>.trans_eq
          (realExpSeries (‖L x‖)).tsum_eq
  let term (n : ℕ) (v : Fin n → E) : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => M n x v)
      (by simp_rw [hap]; fun_prop) (C * ∏ i, ‖v i‖) (hbound n v)
  let MM (n : ℕ) : MultilinearMap ℝ (fun _ : Fin n => E) (X →ᵇ ℝ) :=
    { toFun := term n
      map_update_add' := fun m i u v => by
        ext x
        exact (M n x).map_update_add m i u v
      map_update_smul' := fun m i c v => by
        ext x
        exact (M n x).map_update_smul m i c v }
  have hnorm (n : ℕ) (v : Fin n → E) : ‖MM n v‖ ≤ C * ∏ i, ‖v i‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (hbound n v)
  let p : FormalMultilinearSeries ℝ E (X →ᵇ ℝ) := fun n =>
    (MM n).mkContinuous C (hnorm n)
  have hp : 1 ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    simp only [NNReal.coe_one, one_pow, mul_one]
    exact MultilinearMap.mkContinuous_norm_le _ hC _
  refine ⟨p.sum, ⟨p, 1, ⟨hp, by simp, ?_⟩⟩, ?_⟩
  · intro y hy
    simpa only [zero_add] using p.hasSum (eball_subset_eball hp hy)
  · intro h hh x
    have he : h ∈ eball (0 : E) p.radius := by
      apply eball_subset_eball hp
      rw [mem_eball_zero_iff]
      change (‖h‖₊ : ℝ≥0∞) < 1
      apply ENNReal.coe_lt_one_iff.mpr
      exact_mod_cast hh
    have hs := (BoundedContinuousFunction.evalCLM ℝ x (β := ℝ)).hasSum (p.hasSum he)
    have ht := (realExpSeries (L x h)).mul_left (a x)
    have heq : (fun n : ℕ => BoundedContinuousFunction.evalCLM ℝ x (β := ℝ) (p n (fun _ => h))) =
        (fun n : ℕ => a x * (L x h ^ n / n.factorial)) := by
      funext n
      change M n x (fun _ => h) = _
      rw [hap]
      simp [Finset.prod_const, div_eq_mul_inv]
      ring
    rw [heq] at hs
    exact hs.unique ht

private theorem weighted_integrable {N : ℕ} {μ : Measure (ℝ × Space N)}
    {D : ℝ × Space N → ℝ} (hD : Integrable D μ)
    (w : Space N →ᵇ ℝ) (v : (ℝ × Space N) →ᵇ ℝ) (x : Space N) :
    Integrable (fun p => D p * v p * w (x-p.2)) μ := by
  refine ((hD.norm.mul_const ‖v‖).mul_const ‖w‖).mono' ?_ ?_
  · exact (hD.aestronglyMeasurable.mul v.continuous.aestronglyMeasurable).mul
      (w.continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable
  · filter_upwards with p
    simp only [norm_mul]
    gcongr
    exacts [v.norm_coe_le_norm p, w.norm_coe_le_norm _]

private noncomputable def weightedFun {N : ℕ} {μ : Measure (ℝ × Space N)}
    {D : ℝ × Space N → ℝ} (hD : Integrable D μ)
    (w : Space N →ᵇ ℝ) (v : (ℝ × Space N) →ᵇ ℝ) : Space N →ᵇ ℝ := by
  let F (x : Space N) (p : ℝ × Space N) := D p * v p * w (x-p.2)
  let B (p : ℝ × Space N) := ‖D p‖ * ‖v‖ * ‖w‖
  have hB : Integrable B μ := (hD.norm.mul_const _).mul_const _
  have hFb (x) (p) : ‖F x p‖ ≤ B p := by
    simp only [F, B, norm_mul]
    gcongr
    exacts [v.norm_coe_le_norm p, w.norm_coe_le_norm _]
  refine BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ∫ p, F x p ∂μ)
    ?_ (∫ p, B p ∂μ) (fun x =>
      (norm_integral_le_integral_norm _).trans
        (integral_mono (weighted_integrable hD w v x).norm hB (hFb x)))
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_dominated (bound := B)
  · exact Eventually.of_forall (fun y => (weighted_integrable hD w v y).aestronglyMeasurable)
  · exact Eventually.of_forall fun y => Eventually.of_forall (hFb y)
  · exact hB
  · filter_upwards with p
    dsimp [F]
    fun_prop

private theorem weightedFun_apply {N : ℕ} {μ : Measure (ℝ × Space N)}
    {D : ℝ × Space N → ℝ} (hD : Integrable D μ)
    (w : Space N →ᵇ ℝ) (v : (ℝ × Space N) →ᵇ ℝ) (x : Space N) :
    weightedFun hD w v x = ∫ p, D p * v p * w (x-p.2) ∂μ := rfl

private noncomputable def weightedConvolution {N : ℕ} {μ : Measure (ℝ × Space N)}
    {D : ℝ × Space N → ℝ} (hD : Integrable D μ) (w : Space N →ᵇ ℝ) :
    ((ℝ × Space N) →ᵇ ℝ) →L[ℝ] (Space N →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := weightedFun hD w
      map_add' := fun v v' => by
        ext x
        rw [weightedFun_apply, BoundedContinuousFunction.add_apply,
          weightedFun_apply, weightedFun_apply,
          ← integral_add (weighted_integrable hD w v x) (weighted_integrable hD w v' x)]
        simp only [BoundedContinuousFunction.add_apply, mul_add, add_mul]
      map_smul' := fun c v => by
        ext x
        rw [weightedFun_apply, RingHom.id_apply, BoundedContinuousFunction.smul_apply,
          weightedFun_apply, ← integral_smul]
        simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul]
        congr with p
        ring }
    ((∫ p, ‖D p‖ ∂μ) * ‖w‖) (fun v => by
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro x
      change ‖weightedFun hD w v x‖ ≤ _
      rw [weightedFun_apply]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc
        _ ≤ ∫ p, ‖D p‖ * ‖v‖ * ‖w‖ ∂μ :=
          integral_mono (weighted_integrable hD w v x).norm
            ((hD.norm.mul_const _).mul_const _) fun p => by
              simp only [norm_mul]
              gcongr
              exacts [v.norm_coe_le_norm p, w.norm_coe_le_norm _]
        _ = _ := by rw [integral_mul_const, integral_mul_const]; ring)

private theorem weightedConvolution_apply {N : ℕ} {μ : Measure (ℝ × Space N)}
    {D : ℝ × Space N → ℝ} (hD : Integrable D μ)
    (w : Space N →ᵇ ℝ) (v : (ℝ × Space N) →ᵇ ℝ) (x : Space N) :
    weightedConvolution hD w v x = ∫ p, D p * v p * w (x-p.2) ∂μ := rfl

private theorem heatTranslateAnalytic {N : ℕ} {m : ℝ} (hm : m ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (w : Space N →ᵇ ℝ) :
    AnalyticAt ℝ (orbit (convolve (heatMixture_integrable hm (fun _ hs => hδ.trans hs)) w)) 0 := by
  let X := ℝ × Space N
  let μ : Measure X := (volume.restrict (Ioi δ)).prod volume
  let b (s : ℝ) := (4 * (max δ s)^2)⁻¹
  have hb (s : ℝ) : 0 < b s := by
    have h := hδ.trans_le (le_max_left δ s)
    dsimp [b]
    positivity
  have hbb (s : ℝ) : b s ≤ b δ := by
    dsimp [b]
    rw [max_self]
    apply inv_anti₀
    · positivity
    · gcongr
      exact le_max_left _ _
  have hbc : Continuous b := by
    apply Continuous.inv₀ (by fun_prop)
    intro s
    have h := hδ.trans_le (le_max_left δ s)
    positivity
  let a (p : X) := Real.exp (-(b p.1 / 2) * ‖p.2‖ ^ 2)
  let L (p : X) := (-2 * b p.1) • innerSL ℝ p.2
  have ha : Continuous a := by
    change Continuous (fun p : ℝ × Space N => Real.exp (-(b p.1 / 2) * ‖p.2‖ ^ 2))
    fun_prop
  have hL : Continuous L := by
    change Continuous (fun p : ℝ × Space N => (-2 * b p.1) • innerSL ℝ p.2)
    fun_prop
  have hab (p : X) : ‖a p‖ * Real.exp ‖L p‖ ≤ Real.exp (2 * b δ) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [a,L]
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_of_nonpos (by linarith [hb p.1])]
    have hh : 0 ≤ b p.1 * (‖p.2‖ - 2) ^ 2 :=
      mul_nonneg (hb _).le (sq_nonneg _)
    nlinarith [hbb p.1]
  obtain ⟨F, hF, hFe⟩ := analyticWeightedExp ha hL (Real.exp_pos _).le hab
  let B : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => b p.1) (hbc.comp continuous_fst) (b δ) (fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (hb _)]
      exact hbb _)
  let Q (h : Space N) : X →ᵇ ℝ := (-‖h‖^2) • B
  have hQ : AnalyticAt ℝ Q 0 := by
    have hinner : AnalyticAt ℝ (fun h : Space N => inner ℝ h h) 0 := by
      have hp : AnalyticAt ℝ (fun h : Space N => (h,h)) 0 := analyticAt_id.prod analyticAt_id
      have hbil : AnalyticAt ℝ (fun p : Space N × Space N => inner ℝ p.1 p.2)
          ((fun h : Space N => (h,h)) 0) :=
        (innerSL ℝ (E := Space N)).analyticAt_bilinear (0,0)
      exact AnalyticAt.comp (f := fun h : Space N => (h,h)) hbil hp
    have hs : AnalyticAt ℝ (fun h : Space N => -(inner ℝ h h) • B) 0 :=
      hinner.neg.smul (analyticAt_const (v := B))
    simpa only [Q, real_inner_self_eq_norm_sq] using hs
  have hExp : ContDiff ℝ ⊤ Real.exp := Real.contDiff_exp
  let E (h : Space N) := composeBounded Real.continuous_exp (Q h)
  have hE : AnalyticAt ℝ E 0 := by
    exact (analyticComposeBounded hExp (Q 0)).comp hQ
  let D (p : X) := heatWeight m p.1 * (2 : ℝ) ^ (N / 2 : ℝ) *
    heatKernel (Real.sqrt 2 * p.1) p.2
  have hD : Integrable D μ := by
    have hdM : Measurable D := by dsimp [D, heatWeight, heatKernel]; fun_prop
    apply (integrable_prod_iff hdM.aestronglyMeasurable).mpr
    have hs : ∀ᵐ s ∂volume.restrict (Ioi δ), δ < s := ae_restrict_mem measurableSet_Ioi
    refine ⟨hs.mono (fun s hs => ?_), ?_⟩
    · change Integrable (fun y : Space N =>
        (heatWeight m s * (2 : ℝ) ^ (N / 2 : ℝ)) * heatKernel (Real.sqrt 2 * s) y)
      have hs0 : 0 < s := hδ.trans hs
      exact (heatKernel_integrable (show Real.sqrt 2 * s ≠ 0 by positivity)).const_mul _
    · refine ((heatWeight_integrable hm).mul_const ((2 : ℝ) ^ (N / 2 : ℝ))).integrableOn.congr ?_
      filter_upwards [hs] with s hs
      have hs0 : 0 < s := hδ.trans hs
      change heatWeight m s * 2 ^ (N / 2 : ℝ) =
        ∫ y : Space N, ‖(heatWeight m s * 2 ^ (N / 2 : ℝ)) * heatKernel (Real.sqrt 2 * s) y‖
      have hn (y : Space N) : 0 ≤
          heatWeight m s * (2 : ℝ) ^ (N / 2 : ℝ) * heatKernel (Real.sqrt 2 * s) y :=
        mul_nonneg (mul_nonneg (heatWeight_nonneg m s) (by positivity)) (heatKernel_nonneg _ _)
      simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
      rw [integral_const_mul, heatKernel_integral (show Real.sqrt 2 * s ≠ 0 by positivity), mul_one]
  have hDP (h : Space N) (hh : ‖h‖ < 1) (s : ℝ) (hs : δ < s) (y : Space N) :
      D (s,y) * (F h * E h) (s,y) = heatWeight m s * heatKernel s (y+h) := by
    have hs0 : 0 < s := hδ.trans hs
    have hb0 : 0 < b s := hb s
    have hbs : b s = (4 * s ^ 2)⁻¹ := by simp [b, max_eq_right hs.le]
    have htw : (4 * (Real.sqrt 2 * s) ^ 2)⁻¹ = b s / 2 := by
      rw [hbs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        show 4 * (2 * s ^ 2) = 2 * (4 * s ^ 2) by ring, mul_inv_rev]
      ring
    have hcoe : Q h (s,y) = -‖h‖^2 * b s := rfl
    rw [BoundedContinuousFunction.mul_apply, hFe h hh, show E h (s,y) = Real.exp (Q h (s,y)) from
      composeBounded_apply _ _ _, hcoe]
    change (heatWeight m s * (2 : ℝ) ^ (N / 2 : ℝ) * heatKernel (Real.sqrt 2 * s) y) *
        (Real.exp (-(b s / 2) * ‖y‖^2) * Real.exp ((-2 * b s) * inner ℝ y h) *
          Real.exp (-‖h‖^2 * b s)) = _
    unfold heatKernel
    rw [htw, ← hbs]
    have hden : Real.pi / (b s / 2) = 2 * (Real.pi / b s) := by
      rw [div_div_eq_mul_div]
      ring
    rw [hden, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    have hnorm := norm_add_sq_real y h
    have hex :
        -(b s / 2) * ‖y‖^2 + (-(b s / 2) * ‖y‖^2 + (-2*b s) * inner ℝ y h + (-‖h‖^2 * b s)) =
          -(b s) * ‖y+h‖^2 := by rw [hnorm]; ring
    have h₂ : (2 : ℝ) ^ (N / 2 : ℝ) ≠ 0 := by positivity
    have hd : (Real.pi / b s) ^ (N / 2 : ℝ) ≠ 0 := by positivity
    calc
      _ = heatWeight m s *
          (Real.exp (-(b s / 2) * ‖y‖^2) *
            Real.exp (-(b s / 2) * ‖y‖^2) *
            Real.exp ((-2 * b s) * inner ℝ y h) *
            Real.exp (-‖h‖^2 * b s)) / (Real.pi / b s) ^ (N / 2 : ℝ) := by
        field_simp <;> ring
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        rw [← mul_div_assoc]
        apply congrArg (fun t : ℝ => heatWeight m s * Real.exp t / (Real.pi / b s) ^ (N / 2 : ℝ))
        linarith only [hex]
  let P := weightedConvolution hD w
  have hP : AnalyticAt ℝ (fun h => P (F h * E h)) 0 :=
    (P.analyticAt _).comp (hF.mul hE)
  apply hP.congr
  filter_upwards [ball_mem_nhds (0 : Space N) (by norm_num : (0 : ℝ) < 1)] with h hh
  have hh' : ‖h‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hh
  ext x
  rw [weightedConvolution_apply]
  change (∫ p, D p * (F h * E h) p * w (x-p.2) ∂μ) =
    ∫ y, heatMixture m (Ioi δ) y * w (x+h-y)
  have hint := weighted_integrable hD w (F h * E h) x
  rw [integral_prod _ hint]
  have heq : (∫ s in Ioi δ, ∫ y : Space N, D (s,y) * (F h * E h) (s,y) * w (x-y)) =
      ∫ s in Ioi δ, ∫ y : Space N, heatWeight m s * heatKernel s y * w (x+h-y) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := δ))] with s hs
    have hy (y : Space N) : D (s,y) * (F h * E h) (s,y) * w (x-y) =
        heatWeight m s * heatKernel s (y+h) * w (x+h-(y+h)) := by
      rw [hDP h hh' s hs]
      congr 2
      abel
    simp_rw [hy]
    exact integral_add_right_eq_self
      (fun y : Space N => heatWeight m s * heatKernel s y * w (x+h-y)) h
  rw [heq]
  have hmix := heatMix_integrable_prod (N := N) hm (I := Ioi δ) (fun _ hs => hδ.trans hs)
  have hconv : Integrable (fun p : X => heatWeight m p.1 * heatKernel p.1 p.2 * w (x+h-p.2)) μ := by
    refine (hmix.norm.mul_const ‖w‖).mono' ?_ ?_
    · exact hmix.aestronglyMeasurable.mul
        (w.continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable
    · filter_upwards with p
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (norm_nonneg _)
  rw [← integral_prod _ hconv, integral_prod_symm _ hconv]
  apply integral_congr_ae
  filter_upwards with y
  simp [heatMixture, integral_mul_const]

private theorem massiveInverseConvolution {N : ℕ} {m : ℝ} (hm : m ≠ 0)
    (v w : Space N →ᵇ ℝ) {U : TemperedDistribution (Space N) ℂ}
    (hv : Represents U v)
    (hw : Represents (massiveOperator m U) (fun x => w x + v x)) :
    v = convolve (heatMixture_integrable hm (I := Ioi 0) (Subset.rfl)) w := by
  let q (x : Space N) : ℂ := (Real.sqrt (m ^ 2 + (2 * Real.pi * ‖x‖) ^ 2) : ℝ)
  let r (x : Space N) : ℂ := ((Real.sqrt (m ^ 2 + (2 * Real.pi * ‖x‖) ^ 2))⁻¹ : ℝ)
  let M := TemperedDistribution.fourierMultiplierCLM (E := Space N) ℂ
  have hs (x : Space N) : 0 < m ^ 2 + (2 * Real.pi * ‖x‖) ^ 2 := by positivity
  have hq : q.HasTemperateGrowth := by
    simpa only [q, Real.sqrt_eq_rpow, Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasTemperateGrowth).comp (normSquare_temperate (N := N) hm (1/2))
  have hr : r.HasTemperateGrowth := by
    have he (x : Space N) : (Real.sqrt (m ^ 2 + (2 * Real.pi * ‖x‖) ^ 2))⁻¹ =
        (m ^ 2 + (2 * Real.pi * ‖x‖) ^ 2) ^ (-(1/2 : ℝ)) := by
      rw [Real.rpow_neg (hs x).le, Real.sqrt_eq_rpow]
    simpa only [r, he, Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasTemperateGrowth).comp (normSquare_temperate (N := N) hm (-(1/2)))
  have h1 : (fun _ : Space N => (1 : ℂ)).HasTemperateGrowth := by fun_prop
  have hmU : massiveOperator m U = M q U + U := by
    unfold massiveOperator
    rw [show (fun x : Space N => ((Real.sqrt (m ^ 2 + (2 * Real.pi * ‖x‖) ^ 2) + 1 : ℝ) : ℂ)) =
      q + fun _ => 1 by funext x; simp [q, Pi.add_apply]]
    change M (q + fun _ => 1) U = _
    simp only [M, TemperedDistribution.fourierMultiplierCLM_apply,
      TemperedDistribution.smulLeftCLM_add hq h1, ContinuousLinearMap.add_apply, TemperedDistribution.smulLeftCLM_const,
      one_smul, FourierTransform.fourierInv_add, FourierTransform.fourierInv_fourier_eq]
  have hw' : Represents (M q U) w := by
    intro φ
    have hsum := hw φ
    rw [hmU] at hsum
    change (M q U) φ + U φ = _ at hsum
    rw [hv φ] at hsum
    have hb (a : Space N →ᵇ ℝ) : Integrable (fun x => (a x : ℂ) * φ x) := by
      refine (φ.integrable.norm.const_mul ‖a‖).mono' ?_ ?_
      · exact (Complex.continuous_ofReal.comp a.continuous).aestronglyMeasurable.mul
          φ.continuous.aestronglyMeasurable
      · filter_upwards with x
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)
    simpa only [Complex.ofReal_add, add_mul, integral_add (hb w) (hb v), add_left_inj] using hsum
  have hp : q * r = fun _ => 1 := by
    funext x
    change q x * r x = _
    dsimp [q, r]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hs x)).ne', Complex.ofReal_one]
  have hinv : M r (M q U) = U := by
    simp only [M, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hq hr,
      hp, TemperedDistribution.fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply]
  have hk := heatMixture_integrable (N := N) hm (I := Ioi 0) (Subset.rfl)
  have hconv := convolveRepresents hk hr (heatMixture_fourier hm)
    (fun x => by simp only [r, norm_neg]) (heatMixture_even m (Ioi 0)) w hw'
  rw [hinv] at hconv
  ext x
  exact congrFun (sameRepresentative v.continuous (convolve hk w).continuous hv hconv) x

private theorem massiveSplitting {N : ℕ} {m : ℝ} (hm : m ≠ 0)
    (v w : Space N →ᵇ ℝ) (U : TemperedDistribution (Space N) ℂ)
    (hv : Represents U v)
    (hw : Represents (massiveOperator m U) (fun x => w x + v x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : (Space N →ᵇ ℝ) →L[ℝ] (Space N →ᵇ ℝ))
      (A : Space N → (Space N →ᵇ ℝ)),
      ‖T‖ ≤ ε ∧ AnalyticAt ℝ A 0 ∧ ∀ h, orbit v h = A h + T (orbit w h) := by
  let δ : ℝ := ε / (2 / Real.sqrt Real.pi)
  have hpos : 0 < 2 / Real.sqrt Real.pi := by positivity
  have hδ : 0 < δ := div_pos hε hpos
  let hs := heatMixture_integrable (N := N) hm (I := Ioc 0 δ) (fun _ h => h.1)
  let hl := heatMixture_integrable (N := N) hm (I := Ioi δ) (fun _ h => hδ.trans h)
  refine ⟨convolve hs, orbit (convolve hl w), ?_, heatTranslateAnalytic hm hδ w, ?_⟩
  · refine (norm_convolve_le hs).trans ((heatMixture_small (N := N) hm hδ).trans ?_)
    dsimp [δ]
    rw [mul_div_cancel₀ _ hpos.ne']
  · intro h
    ext x
    change v (x+h) = (convolve hl w) (x+h) + (convolve hs (orbit w h)) x
    rw [massiveInverseConvolution hm v w hv hw, convolve_apply, convolve_apply, convolve_apply]
    have ha (y : Space N) :
        (orbit w h) (x-y) = w (x+h-y) := by
      change w (x-y+h) = _
      congr 1
      abel
    simp_rw [ha]
    rw [← integral_add (convolutionIntegrable hl w (x+h)) (convolutionIntegrable hs w (x+h))]
    apply integral_congr_ae
    filter_upwards [heatMixture_split (N := N) hm hδ] with y hy
    change heatMixture m (Ioi 0) y = heatMixture m (Ioc 0 δ) y + heatMixture m (Ioi δ) y at hy
    rw [hy, add_mul, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_115802.main := by
  intro N hN m hm f hf u hHolder hSolution hDecay
  have hcu : Continuous u := by
    obtain ⟨α, L, hα, _, hL, hh⟩ := hHolder
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hc : Continuous (fun y : Space N => L * ‖y - x‖ ^ α) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr hα.le))
    have ht := hc.continuousAt (x := x)
    rw [ContinuousAt] at ht
    apply squeeze_zero (fun _ => norm_nonneg _) (fun y => hh y x)
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using ht
  have hb : ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C := by
    obtain ⟨c, K, R, hc, hK, _, hd⟩ := hDecay
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space N) R).exists_bound_of_continuousOn
      hcu.continuousOn
    refine ⟨max B K, fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ R
    · exact (hB x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
    · have he : Real.exp (-c * ‖x‖) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (norm_nonneg _))
      exact (hd x (le_of_not_ge hx)).trans
        ((mul_le_of_le_one_right hK.le he).trans (le_max_right _ _))
  obtain ⟨C, hC⟩ := hb
  let v := BoundedContinuousFunction.ofNormedAddCommGroup u hcu C hC
  let g : ℝ → ℝ := fun y => f y - y
  have hg : ContDiff ℝ ⊤ g := hf.sub contDiff_id
  let G : (Space N →ᵇ ℝ) → (Space N →ᵇ ℝ) := composeBounded hg.continuous
  have hG : AnalyticAt ℝ G (orbit v 0) := analyticComposeBounded hg _
  have hcomm (h : Space N) : G (orbit v h) = orbit (G v) h := by
    ext x
    change composeBounded hg.continuous (orbit v h) x = composeBounded hg.continuous v (x+h)
    rw [composeBounded_apply, composeBounded_apply]
    rfl
  obtain ⟨U, hU, _, hFU⟩ := hSolution
  have hFw : Represents (massiveOperator m U) (fun x => (G v) x + v x) := by
    have he (x : Space N) : (G v) x + v x = f (u x) := by
      change composeBounded hg.continuous v x + v x = _
      rw [composeBounded_apply]
      exact sub_add_cancel _ _
    intro φ
    rw [hFU φ]
    simp only [he, Function.comp_apply]
  let ε : ℝ := (‖fderiv ℝ G (orbit v 0)‖ + 1)⁻¹
  have hpos : 0 < ‖fderiv ℝ G (orbit v 0)‖ + 1 := by positivity
  have hε : 0 < ε := inv_pos.mpr hpos
  obtain ⟨T, A, hT, hA, hEq⟩ := massiveSplitting hm v (G v) U hU hFw hε
  have hsmall : ‖T‖ * ‖fderiv ℝ G (orbit v 0)‖ < 1 := by
    refine (mul_le_mul_of_nonneg_right hT (norm_nonneg (fderiv ℝ G (orbit v 0)))).trans_lt ?_
    dsimp [ε]
    rw [inv_mul_eq_div]
    exact (div_lt_one hpos).mpr (lt_add_one _)
  have ha : AnalyticAt ℝ (orbit v) 0 :=
    analyticOfSmallPerturbation (orbit_continuousAt hHolder) hA hG hsmall
      (fun h => by rw [hcomm]; exact hEq h)
  obtain ⟨hu, hbound⟩ := regularOfOrbit ha
  exact ⟨hu, fun k _ => allDecay hu hbound hDecay k⟩
