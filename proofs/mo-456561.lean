import OMAStatements.S_mo_456561

/-
Crux. Write r(x,y) = √(x²+y²) on the punctured plane.
For every curve γ : ℝ → ℝ² ∖ {0}, if r ∘ γ, 5(r ∘ γ) + γ₁,
and 5(r ∘ γ) + γ₂ are monotone, then for every b : ℝ:
if log(r(γ t)) ≤ b for every t : ℝ, there is p in the punctured
plane such that γ tends to p at +∞. If b ≤ log(r(γ t)) for every
t : ℝ, there is p in the punctured plane such that γ tends to p
at −∞. The causal cone inequalities give all three monotonicities.
-/

open scoped Manifold ContDiff Topology
open Filter Set MeasureTheory TopologicalSpace Bundle OMA.S_mo_456561

namespace OpticalCounterexample

noncomputable section

private abbrev Plane := ℝ × ℝ
private def puncture : Opens Plane := ⟨{0}ᶜ, isOpen_compl_singleton⟩
private abbrev P := ↥puncture
private abbrev I := 𝓘(ℝ, Plane)
private abbrev J := 𝓘(ℝ, ℝ)

private theorem plane_rank : 1 < Module.rank ℝ Plane := by
  simp [Plane] <;> norm_num

private instance : ConnectedSpace P :=
  isConnected_iff_connectedSpace.mp (isConnected_compl_singleton_of_one_lt_rank plane_rank 0)

private theorem point_ne (p : P) : (p : Plane) ≠ 0 := p.property

private theorem chart_val (p : P) :
    (extChartAt I p : P → Plane) = Subtype.val := rfl

private theorem mfderiv_val (p : P) :
    mfderiv I I (Subtype.val : P → Plane) p = ContinuousLinearMap.id ℝ Plane := by
  rw [← chart_val p]
  exact mfderiv_extChartAt_self

private theorem has_mfderiv_val (p : P) :
    HasMFDerivAt I I (Subtype.val : P → Plane) p (ContinuousLinearMap.id ℝ Plane) := by
  rw [← mfderiv_val p]
  exact ((contMDiff_subtype_val (I := I) (U := puncture) (n := ∞)).mdifferentiableAt
    (by simp)).hasMFDerivAt

private theorem contMDiff_val :
    ContMDiff I I ∞ (Subtype.val : P → Plane) :=
  contMDiff_subtype_val

private theorem mfderiv_from_plane {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} {p : P} {D : Plane →L[ℝ] F} (h : HasFDerivAt f D (p : Plane)) :
    HasMFDerivAt I 𝓘(ℝ, F) (fun z : P => f z) p D := by
  have hh := h.hasMFDerivAt.comp p (has_mfderiv_val p)
  convert hh using 1 <;> rfl

private theorem mfderiv_to_plane {f : ℝ → P} {t : ℝ}
    (h : MDifferentiableAt J I f t) :
    HasDerivAt (fun s => (f s : Plane)) (mfderiv J I f t 1) t := by
  have hF : HasFDerivAt (fun s => (f s : Plane))
      (ContinuousLinearMap.id ℝ Plane ∘SL mfderiv J I f t) t :=
    ((has_mfderiv_val (f t)).comp t h.hasMFDerivAt).hasFDerivAt
  exact hF.hasDerivAt

private theorem contMDiff_from_plane {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} (h : ∀ p : P, ContDiffAt ℝ ∞ f (p : Plane)) :
    ContMDiff I 𝓘(ℝ, F) ∞ (fun z : P => f z) := by
  intro p
  exact (h p).contMDiffAt.comp p contMDiff_val.contMDiffAt

private def sq (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2
private def radius (z : Plane) : ℝ := Real.sqrt (sq z)
private def time (z : Plane) : ℝ := Real.log (radius z)

private theorem sq_pos {z : Plane} (hz : z ≠ 0) : 0 < sq z := by
  rcases z with ⟨x, y⟩
  change 0 < x ^ 2 + y ^ 2
  by_contra! h
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact hz (by simp [hx, hy])

private theorem radius_pos {z : Plane} (hz : z ≠ 0) : 0 < radius z :=
  Real.sqrt_pos.2 (sq_pos hz)

private theorem radius_sq (z : Plane) : radius z ^ 2 = sq z := by
  unfold radius
  exact Real.sq_sqrt (by unfold sq; positivity)

private theorem radius_zero : radius 0 = 0 := by norm_num [radius, sq]

private theorem abs_fst_le_radius (z : Plane) : |z.1| ≤ radius z := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  unfold sq
  linarith [sq_nonneg z.2]

private theorem abs_snd_le_radius (z : Plane) : |z.2| ≤ radius z := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  unfold sq
  linarith [sq_nonneg z.1]

private theorem radius_continuous : Continuous radius := by
  unfold radius sq
  fun_prop

private theorem mono_of_lipschitz_deriv {f : ℝ → ℝ} (hL : LocallyLipschitz f)
    (hD : ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ deriv f t) :
    Monotone f := by
  intro a b hab
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := uIcc a b) isCompact_uIcc hL.locallyLipschitzOn
  have hb : 0 ≤ ∫ x in a..b, deriv f x :=
    intervalIntegral.integral_nonneg_of_ae_restrict hab (ae_restrict_of_ae hD)
  rw [hK.absolutelyContinuousOnInterval.integral_deriv_eq_sub] at hb
  exact sub_nonneg.mp hb

private theorem endpoint_of_radial_limit (γ : ℝ → P) (l : Filter ℝ) [NeBot l]
    {r x y : ℝ} (hr : 0 < r)
    (hR : Tendsto (fun t => radius (γ t)) l (𝓝 r))
    (hX : Tendsto (fun t => 5 * radius (γ t) + (γ t).val.1) l (𝓝 x))
    (hY : Tendsto (fun t => 5 * radius (γ t) + (γ t).val.2) l (𝓝 y)) :
    ∃ p : P, Tendsto γ l (𝓝 p) := by
  have hX' := hX.sub (hR.const_mul 5)
  have hY' := hY.sub (hR.const_mul 5)
  simp only [add_sub_cancel_left] at hX' hY'
  have h := hX'.prodMk_nhds hY'
  have hrad : radius (x - 5 * r, y - 5 * r) = r :=
    tendsto_nhds_unique (radius_continuous.continuousAt.tendsto.comp h) hR
  have hn : (x - 5 * r, y - 5 * r) ≠ (0 : Plane) := by
    intro he
    rw [he, radius_zero] at hrad
    linarith
  exact ⟨⟨_, hn⟩, tendsto_subtype_rng.mpr h⟩

private theorem radial_endpoints (γ : ℝ → P)
    (hR : Monotone (fun t => radius (γ t)))
    (hX : Monotone (fun t => 5 * radius (γ t) + (γ t).val.1))
    (hY : Monotone (fun t => 5 * radius (γ t) + (γ t).val.2)) (b : ℝ) :
    ((∀ t, time (γ t) ≤ b) → ∃ p : P, Tendsto γ atTop (𝓝 p)) ∧
    ((∀ t, b ≤ time (γ t)) → ∃ p : P, Tendsto γ atBot (𝓝 p)) := by
  have hpos (t : ℝ) : 0 < radius (γ t) := radius_pos (point_ne (γ t))
  have hx (t : ℝ) := abs_le.mp (abs_fst_le_radius (γ t))
  have hy (t : ℝ) := abs_le.mp (abs_snd_le_radius (γ t))
  constructor
  · intro hb
    have hcap (t : ℝ) : radius (γ t) ≤ Real.exp b := by
      simpa [time, Real.exp_log (hpos t)] using Real.exp_le_exp.mpr (hb t)
    have hRb : BddAbove (range fun t => radius (γ t)) :=
      ⟨Real.exp b, forall_mem_range.mpr hcap⟩
    have hXb : BddAbove (range fun t => 5 * radius (γ t) + (γ t).val.1) :=
      ⟨6 * Real.exp b, forall_mem_range.mpr fun t => by linarith [hcap t, (hx t).2]⟩
    have hYb : BddAbove (range fun t => 5 * radius (γ t) + (γ t).val.2) :=
      ⟨6 * Real.exp b, forall_mem_range.mpr fun t => by linarith [hcap t, (hy t).2]⟩
    exact endpoint_of_radial_limit γ atTop ((hpos 0).trans_le (le_ciSup hRb 0))
      (tendsto_atTop_ciSup hR hRb) (tendsto_atTop_ciSup hX hXb) (tendsto_atTop_ciSup hY hYb)
  · intro hb
    have hfloor (t : ℝ) : Real.exp b ≤ radius (γ t) := by
      simpa [time, Real.exp_log (hpos t)] using Real.exp_le_exp.mpr (hb t)
    have hRb : BddBelow (range fun t => radius (γ t)) :=
      ⟨Real.exp b, forall_mem_range.mpr hfloor⟩
    have hXb : BddBelow (range fun t => 5 * radius (γ t) + (γ t).val.1) :=
      ⟨0, forall_mem_range.mpr fun t => by linarith [(hpos t).le, (hx t).1]⟩
    have hYb : BddBelow (range fun t => 5 * radius (γ t) + (γ t).val.2) :=
      ⟨0, forall_mem_range.mpr fun t => by linarith [(hpos t).le, (hy t).1]⟩
    exact endpoint_of_radial_limit γ atBot ((Real.exp_pos b).trans_le (le_ciInf hfloor))
      (tendsto_atBot_ciInf hR hRb) (tendsto_atBot_ciInf hX hXb) (tendsto_atBot_ciInf hY hYb)

private theorem contDiff_radius {z : Plane} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ radius z := by
  unfold radius
  apply ContDiffAt.sqrt _ (sq_pos hz).ne'
  unfold sq
  fun_prop

private theorem contDiff_time {z : Plane} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ time z :=
  (contDiff_radius hz).log (radius_pos hz).ne'

private abbrev fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev sndL := ContinuousLinearMap.snd ℝ ℝ ℝ

private def radial (z : Plane) : Plane →L[ℝ] ℝ :=
  (sq z)⁻¹ • (z.1 • fstL + z.2 • sndL)

private def angular (z : Plane) : Plane →L[ℝ] ℝ :=
  (sq z)⁻¹ • ((-z.2) • fstL + z.1 • sndL)

private theorem radial_apply (z w : Plane) :
    radial z w = (z.1 * w.1 + z.2 * w.2) / sq z := by
  simp [radial, div_eq_mul_inv, mul_comm] <;> ring

private theorem angular_apply (z w : Plane) :
    angular z w = (-z.2 * w.1 + z.1 * w.2) / sq z := by
  simp [angular, div_eq_mul_inv, mul_comm] <;> ring

private theorem has_sq (z : Plane) :
    HasFDerivAt sq ((2 * z.1) • fstL + (2 * z.2) • sndL) z := by
  have hf := (fstL.hasFDerivAt (x := z)).mul (fstL.hasFDerivAt (x := z))
  have hg := (sndL.hasFDerivAt (x := z)).mul (sndL.hasFDerivAt (x := z))
  have he : (fun i : Plane => fstL i * fstL i + sndL i * sndL i) = sq := by
    funext i
    simp [sq, pow_two]
  rw [← he]
  convert hf.add hg using 1 <;> try rfl
  change _ = z.1 • fstL + z.1 • fstL + (z.2 • sndL + z.2 • sndL)
  simp [two_mul, add_smul]

private theorem has_radius {z : Plane} (hz : z ≠ 0) :
    HasFDerivAt radius (radius z • radial z) z := by
  convert (has_sq z).sqrt (sq_pos hz).ne' using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  have hr := radius_pos hz
  have hs := radius_sq z
  change radius z * radial z w =
    (1 / (2 * radius z)) * ((2 * z.1) * w.1 + (2 * z.2) * w.2)
  rw [radial_apply, ← hs]
  field_simp
  <;> ring

private theorem has_time {z : Plane} (hz : z ≠ 0) :
    HasFDerivAt time (radial z) z := by
  have h := (has_radius hz).log (radius_pos hz).ne'
  rw [smul_smul, inv_mul_cancel₀ (radius_pos hz).ne', one_smul] at h
  exact h

private def rotate (z : Plane) : Plane := (-z.2, z.1)

private theorem radial_self {z : Plane} (hz : z ≠ 0) : radial z z = 1 := by
  rw [radial_apply]
  convert div_self (sq_pos hz).ne' using 1 <;> simp [sq, pow_two]

private theorem angular_self (z : Plane) : angular z z = 0 := by
  rw [angular_apply]
  rw [show -z.2 * z.1 + z.1 * z.2 = 0 by ring, zero_div]

private theorem radial_rotate (z : Plane) : radial z (rotate z) = 0 := by
  rw [radial_apply]
  simp [rotate, mul_comm]

private theorem angular_rotate {z : Plane} (hz : z ≠ 0) :
    angular z (rotate z) = 1 := by
  rw [angular_apply]
  convert div_self (sq_pos hz).ne' using 1 <;> simp [rotate, sq, pow_two, add_comm]

private theorem coframe_coords {z : Plane} (hz : z ≠ 0) (w : Plane) :
    w = radial z w • z + angular z w • rotate z := by
  apply Prod.ext
  · change w.1 = radial z w * z.1 + angular z w * (-z.2)
    rw [radial_apply, angular_apply]
    field_simp [(sq_pos hz).ne']
    unfold sq
    ring
  · change w.2 = radial z w * z.2 + angular z w * z.1
    rw [radial_apply, angular_apply]
    field_simp [(sq_pos hz).ne']
    unfold sq
    ring

-- The null coframe is d(log r) - B dθ and dθ.
private def shifted (B : Plane → ℝ) (z : Plane) : Plane →L[ℝ] ℝ :=
  radial z - B z • angular z

private theorem shifted_apply (B : Plane → ℝ) (z w : Plane) :
    shifted B z w = radial z w - B z * angular z w := rfl

private def form (B : Plane → ℝ) (p : P) :
    (Plane →L[ℝ] Plane →L[ℝ] ℝ) :=
  -(angular p).smulRight (shifted B p) - (shifted B p).smulRight (angular p)

private theorem form_apply (B : Plane → ℝ) (p : P) (x y : Plane) :
    form B p x y =
      -(angular p x * shifted B p y) - shifted B p x * angular p y := by
  simp [form, ContinuousLinearMap.smulRight_apply]

private def field (p : P) : Plane := (p : Plane) + rotate p

private theorem angular_field (p : P) : angular p (field p) = 1 := by
  unfold field
  rw [map_add, angular_self, angular_rotate (point_ne p), zero_add]

private theorem shifted_field (B : Plane → ℝ) (p : P) :
    shifted B p (field p) = 1 - B p := by
  rw [shifted_apply, angular_field, mul_one]
  unfold field
  rw [map_add, radial_self (point_ne p), radial_rotate, add_zero]

private theorem chart_source_all (p q : P) : q ∈ (chartAt Plane p).source := by
  rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  change q.val ∈ (chartAt Plane p.val).source
  exact mem_univ _

private def timeVec (p : P) : TangentSpace I p := field p

private theorem trivialization_field_continuous :
    Continuous (fun p : P => (⟨p, timeVec p⟩ : TangentBundle I P)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [FiberBundle.continuousAt_section Plane p]
  have hc : Continuous (fun q : P => (field q : Plane)) := by
    unfold field rotate
    fun_prop
  have he : (fun q : P => (trivializationAt Plane (TangentSpace I) p
      (⟨q, timeVec q⟩ : TangentBundle I P)).2) = fun q : P => (field q : Plane) := by
    funext q
    have hmem : q ∈ (trivializationAt Plane (TangentSpace I) p).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using chart_source_all p q
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem
      (trivializationAt Plane (TangentSpace I) p) (R := ℝ) hmem (timeVec q)]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (chart_source_all p q), chart_val,
      mfderiv_val]
    rfl
  rw [he]
  exact hc.continuousAt

private theorem smooth_form (B : Plane → ℝ) (hs : ∀ z : Plane, z ≠ 0 → ContDiffAt ℝ ∞ B z) :
    ContMDiff I.tangent J ∞ (fun X : TangentBundle I P => form B X.1 X.2 X.2) := by
  have hb : ContMDiff I.tangent I ∞ (fun X : TangentBundle I P => (X.1 : Plane)) :=
    contMDiff_val.comp (Bundle.contMDiff_proj (TangentSpace I))
  have ht : ContMDiff I.tangent I.tangent ∞
      (tangentMap I I (Subtype.val : P → Plane)) :=
    contMDiff_val.contMDiff_tangentMap (by simp)
  have hv : ContMDiff I.tangent I ∞ (fun X : TangentBundle I P => (X.2 : Plane)) := by
    have he : (fun X : TangentBundle I P => (X.2 : Plane)) =
        (fun X : TangentBundle I Plane => (X.2 : Plane)) ∘ tangentMap I I
          (Subtype.val : P → Plane) := by
      funext X
      change _ = mfderiv I I (Subtype.val : P → Plane) X.1 X.2
      rw [mfderiv_val]
      rfl
    rw [he]
    exact (contMDiff_snd_tangentBundle_modelSpace Plane I).comp ht
  intro X
  rw [show (fun Y : TangentBundle I P => form B Y.1 Y.2 Y.2) =
    (fun zw : Plane × Plane =>
      -(angular zw.1 zw.2 * shifted B zw.1 zw.2) - shifted B zw.1 zw.2 * angular zw.1 zw.2) ∘
      (fun Y : TangentBundle I P => ((Y.1 : Plane), (Y.2 : Plane))) from
      funext (fun Y => form_apply B Y.1 Y.2 Y.2)]
  apply ContMDiffAt.comp X _ (hb.prodMk_space hv).contMDiffAt
  apply ContDiffAt.contMDiffAt
  simp only [angular_apply, shifted_apply, radial_apply, sq]
  have hsq : X.1.val.1 ^ 2 + X.1.val.2 ^ 2 ≠ 0 := (sq_pos (point_ne X.1)).ne'
  have hn : ((X.1.val, X.2) : Plane × Plane).1 ≠ 0 := point_ne X.1
  fun_prop (disch := assumption)

private def metric (B : Plane → ℝ) (hs : ∀ z : Plane, z ≠ 0 → ContDiffAt ℝ ∞ B z)
    (hB : ∀ p : P, (1 / 4 : ℝ) ≤ B p ∧ B p ≤ 3 / 4) : SpacetimeMetric Plane P where
  form := form B
  symmetric p x y := by
    change Plane at x y
    change form B p x y = form B p y x
    simp only [form_apply]
    ring
  smooth := smooth_form B hs
  timeField := timeVec
  timeFieldContinuous := trivialization_field_continuous
  timelike p := by
    change form B p (field p) (field p) < 0
    rw [form_apply, angular_field, shifted_field]
    linarith [(hB p).2]
  positiveOrthogonal p x hx ho := by
    change Plane at x
    change x ≠ (0 : Plane) at hx
    change form B p x (field p) = 0 at ho
    change 0 < form B p x x
    rw [form_apply, angular_field, shifted_field] at ho
    have ha : angular p x ≠ 0 := by
      intro he
      rw [he] at ho
      have hb : shifted B p x = 0 := by linarith
      rw [shifted_apply, he, mul_zero, sub_zero] at hb
      apply hx
      rw [coframe_coords (point_ne p) x, he, hb, zero_smul, zero_smul, add_zero]
    have hb : shifted B p x = -(1 - B p) * angular p x := by linarith
    rw [form_apply, hb]
    calc
      0 < 2 * ((1 - B p) * (angular p x) ^ 2) := by
        exact mul_pos (by norm_num)
          (mul_pos (by linarith [(hB p).2]) (sq_pos_of_ne_zero ha))
      _ = _ := by ring

private theorem future_estimates {B : Plane → ℝ}
    {hs : ∀ z : Plane, z ≠ 0 → ContDiffAt ℝ ∞ B z}
    {hB : ∀ p : P, (1 / 4 : ℝ) ≤ B p ∧ B p ≤ 3 / 4}
    (p : P) (w : Plane) (hw : FutureCausal (metric B hs hB) p w) :
    0 < radial p w ∧ 0 ≤ angular p w ∧ angular p w ≤ 4 * radial p w := by
  change form B p w w ≤ 0 ∧ form B p w (field p) < 0 at hw
  obtain ⟨hww, hwt⟩ := hw
  simp only [form_apply, angular_field, shifted_field, mul_one] at hww hwt
  have hp : 0 ≤ angular p w * shifted B p w := by linarith
  have hco : 0 < 1 - B p := by linarith [(hB p).2]
  have ha : 0 ≤ angular p w := by
    by_contra! h
    have hb : shifted B p w ≤ 0 := nonpos_of_mul_nonneg_right hp h
    linarith [mul_neg_of_neg_of_pos h hco]
  have hb : 0 ≤ shifted B p w := by
    by_contra! h
    have h' : angular p w ≤ 0 := nonpos_of_mul_nonneg_left hp h
    have hz : angular p w = 0 := le_antisymm h' ha
    simp only [hz, zero_mul, neg_zero, zero_sub] at hwt
    linarith
  have hprod := mul_le_mul_of_nonneg_right (hB p).1 ha
  rw [shifted_apply] at hb
  refine ⟨?_, ha, by linarith⟩
  by_contra! ht
  have haz : angular p w = 0 := by linarith
  simp only [haz, zero_mul, neg_zero, zero_sub, shifted_apply, mul_zero, sub_zero] at hwt
  linarith

private theorem velocity_bound {z : Plane} (hz : z ≠ 0) (w : Plane)
    (ht : 0 ≤ radial z w) (ha : 0 ≤ angular z w) (hb : angular z w ≤ 4 * radial z w) :
    |w.1| ≤ 5 * (radius z * radial z w) ∧ |w.2| ≤ 5 * (radius z * radial z w) := by
  have h₁ := abs_fst_le_radius z
  have h₂ := abs_snd_le_radius z
  have hr := (radius_pos hz).le
  constructor
  · nth_rw 1 [coframe_coords hz w]
    change |radial z w * z.1 + angular z w * (-z.2)| ≤ _
    calc
      _ ≤ |radial z w * z.1| + |angular z w * (-z.2)| := abs_add_le ..
      _ ≤ radial z w * radius z + angular z w * radius z := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg ha, abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left h₁ ht) (mul_le_mul_of_nonneg_left h₂ ha)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hb hr]
  · nth_rw 1 [coframe_coords hz w]
    change |radial z w * z.2 + angular z w * z.1| ≤ _
    calc
      _ ≤ |radial z w * z.2| + |angular z w * z.1| := abs_add_le ..
      _ ≤ radial z w * radius z + angular z w * radius z := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg ha]
        exact add_le_add (mul_le_mul_of_nonneg_left h₂ ht) (mul_le_mul_of_nonneg_left h₁ ha)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hb hr]

private theorem radius_locallyLipschitz {γ : ℝ → P}
    (h : LocallyLipschitz (fun t => (γ t : Plane))) :
    LocallyLipschitz (fun t => radius (γ t)) := by
  intro t
  obtain ⟨K, u, hu, hK⟩ := (contDiff_radius (point_ne (γ t))).of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp) |>.exists_lipschitzOnWith
  obtain ⟨L, s, hs, hL⟩ := h t
  have hcu : (fun t => (γ t : Plane)) ⁻¹' u ∈ 𝓝 t := h.continuous.continuousAt.preimage_mem_nhds hu
  exact ⟨K * L, s ∩ (fun t => (γ t : Plane)) ⁻¹' u, inter_mem hs hcu,
    hK.comp (hL.mono inter_subset_left) (fun _ ht => ht.2)⟩

-- Bounded logarithmic radius forces an endpoint of every future causal curve.
private theorem metric_hyperbolic (B : Plane → ℝ)
    (hs : ∀ z : Plane, z ≠ 0 → ContDiffAt ℝ ∞ B z)
    (hB : ∀ p : P, (1 / 4 : ℝ) ≤ B p ∧ B p ≤ 3 / 4) :
    GloballyHyperbolic (metric B hs hB) := by
  have ht : ContMDiff I J ∞ (fun p : P => time p) :=
    contMDiff_from_plane (fun p => contDiff_time (point_ne p))
  refine ⟨fun p => time p, ht, ?_, ?_⟩
  · intro p w hw
    rw [(mfderiv_from_plane (has_time (point_ne p))).mfderiv]
    exact (future_estimates p w hw).1
  · intro γ hγ hbot htop
    have hL : LocallyLipschitz (fun t => (γ t : Plane)) := by
      intro t
      simpa only [chart_val] using hγ.2.1 t
    have hR := radius_locallyLipschitz hL
    have hx := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).locallyLipschitz.comp hL
    have hy := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).locallyLipschitz.comp hL
    have hmul : ContDiff ℝ 1 (fun x : ℝ => 5 * x) := by fun_prop
    have h5 : LocallyLipschitz (fun t => 5 * radius (γ t)) :=
      hmul.locallyLipschitz.comp hR
    have hDs : ∀ᵐ t ∂(volume : Measure ℝ),
        0 ≤ deriv (fun s => radius (γ s)) t ∧
        0 ≤ deriv (fun s => 5 * radius (γ s) + (γ s).val.1) t ∧
        0 ≤ deriv (fun s => 5 * radius (γ s) + (γ s).val.2) t := by
      filter_upwards [hγ.2.2] with t ht'
      let w : Plane := mfderiv J I γ t 1
      have hd := mfderiv_to_plane ht'.1
      have hrad : HasDerivAt (fun s => radius (γ s)) (radius (γ t) * radial (γ t) w) t := by
        exact (has_radius (point_ne (γ t))).comp_hasDerivAt t hd
      obtain ⟨h₀, h₁, h₂⟩ := future_estimates (γ t) w ht'.2
      obtain ⟨h₃, h₄⟩ := velocity_bound (point_ne (γ t)) w h₀.le h₁ h₂
      have hdx : HasDerivAt (fun s => 5 * radius (γ s) + (γ s).val.1)
          (5 * (radius (γ t) * radial (γ t) w) + w.1) t :=
        (hrad.const_mul 5).add hd.fst
      have hdy : HasDerivAt (fun s => 5 * radius (γ s) + (γ s).val.2)
          (5 * (radius (γ t) * radial (γ t) w) + w.2) t :=
        (hrad.const_mul 5).add hd.snd
      rw [hrad.deriv, hdx.deriv, hdy.deriv]
      exact ⟨mul_nonneg (radius_pos (point_ne (γ t))).le h₀.le,
        by linarith [(abs_le.mp h₃).1], by linarith [(abs_le.mp h₄).1]⟩
    have hRm := mono_of_lipschitz_deriv hR (hDs.mono (fun _ h => h.1))
    have hXm := mono_of_lipschitz_deriv (h5.add hx) (hDs.mono (fun _ h => h.2.1))
    have hYm := mono_of_lipschitz_deriv (h5.add hy) (hDs.mono (fun _ h => h.2.2))
    have htm : Monotone (fun t => time (γ t)) :=
      fun a b hab => Real.log_le_log (radius_pos (point_ne (γ a))) (hRm hab)
    apply (ht.continuous.comp hγ.1).surjective
    · apply htm.tendsto_atTop_atTop
      intro b
      by_contra! h
      exact htop ((radial_endpoints γ hRm hXm hYm b).1 fun t => (h t).le)
    · apply htm.tendsto_atBot_atBot
      intro b
      by_contra! h
      exact hbot ((radial_endpoints γ hRm hXm hYm b).2 fun t => (h t).le)

private def cosine (z : Plane) : ℝ := z.1 / radius z
private def sine (z : Plane) : ℝ := z.2 / radius z
private def delay (z : Plane) : ℝ := 2 * sine z - sine z * cosine z / 2
private def offset (z : Plane) : ℝ := time z - delay z
private def weight (z : Plane) : ℝ := (2 - cosine z)⁻¹

private theorem abs_cosine_le_one {z : Plane} (hz : z ≠ 0) : |cosine z| ≤ 1 := by
  rw [cosine, abs_div, abs_of_pos (radius_pos hz), div_le_iff₀ (radius_pos hz), one_mul]
  exact abs_fst_le_radius z

private theorem abs_sine_le_one {z : Plane} (hz : z ≠ 0) : |sine z| ≤ 1 := by
  rw [sine, abs_div, abs_of_pos (radius_pos hz), div_le_iff₀ (radius_pos hz), one_mul]
  exact abs_snd_le_radius z

private theorem weight_denom {z : Plane} (hz : z ≠ 0) : 1 ≤ 2 - cosine z := by
  linarith [(abs_le.mp (abs_cosine_le_one hz)).2]

private theorem weight_pos {z : Plane} (hz : z ≠ 0) : 0 < weight z := by
  unfold weight
  exact inv_pos.mpr (by linarith [weight_denom hz])

private theorem weight_le {z : Plane} (hz : z ≠ 0) : weight z ≤ 1 := by
  unfold weight
  exact inv_le_one_of_one_le₀ (weight_denom hz)

private theorem circle_eq {z : Plane} (hz : z ≠ 0) : sine z ^ 2 + cosine z ^ 2 = 1 := by
  rw [sine, cosine, div_pow, div_pow, ← add_div, radius_sq, sq]
  rw [add_comm (z.2 ^ 2)]
  exact div_self (sq_pos hz).ne'

private theorem contDiff_cosine {z : Plane} (hz : z ≠ 0) : ContDiffAt ℝ ∞ cosine z :=
  contDiff_fst.contDiffAt.div (contDiff_radius hz) (radius_pos hz).ne'

private theorem contDiff_sine {z : Plane} (hz : z ≠ 0) : ContDiffAt ℝ ∞ sine z :=
  contDiff_snd.contDiffAt.div (contDiff_radius hz) (radius_pos hz).ne'

private theorem contDiff_weight {z : Plane} (hz : z ≠ 0) : ContDiffAt ℝ ∞ weight z := by
  unfold weight
  have h : ContDiffAt ℝ ∞ (fun q => (2 : ℝ) - cosine q) z :=
    contDiffAt_const.sub (contDiff_cosine hz)
  exact h.inv (by linarith [weight_denom hz])

private theorem contDiff_offset {z : Plane} (hz : z ≠ 0) : ContDiffAt ℝ ∞ offset z := by
  have h₁ := contDiff_sine hz
  have h₂ := contDiff_cosine hz
  have h₃ := contDiff_time hz
  unfold offset delay
  fun_prop

private def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def clip (t : ℝ) : ℝ := t * bump t

private theorem abs_clip_le (t : ℝ) : |clip t| ≤ 1 / 4 := by
  by_cases ht : (1 / 4 : ℝ) ≤ |t|
  · have hz : bump t = 0 := bump.zero_of_le_dist (by simpa [Real.dist_eq, bump] using ht)
    norm_num [clip, hz]
  · have hb₀ : 0 ≤ bump t := bump.nonneg
    have hb₁ : bump t ≤ 1 := bump.le_one
    rw [clip, abs_mul, abs_of_nonneg hb₀]
    nlinarith [mul_le_mul_of_nonneg_left hb₁ (abs_nonneg t)]

private theorem clip_eq {t : ℝ} (ht : |t| < 1 / 8) : clip t = t := by
  have h : bump t = 1 := bump.one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, Real.dist_eq, bump] using ht.le)
  simp [clip, h]

private def coeff (z : Plane) : ℝ := 1 / 2 + sine z * weight z * clip (offset z)

private theorem contDiff_coeff (z : Plane) (hz : z ≠ 0) : ContDiffAt ℝ ∞ coeff z := by
  have h₁ := contDiff_sine hz
  have h₂ := contDiff_weight hz
  have h₃ := contDiff_offset hz
  have h₄ : ContDiff ℝ ∞ clip := contDiff_id.mul bump.contDiff
  change ContDiffAt ℝ ∞ (fun z => 1 / 2 + sine z * weight z * clip (offset z)) z
  exact contDiffAt_const.add ((h₁.mul h₂).mul (h₄.contDiffAt.comp z h₃))

private theorem coeff_bound (p : P) : (1 / 4 : ℝ) ≤ coeff p ∧ coeff p ≤ 3 / 4 := by
  have hz := point_ne p
  have habs : |sine p * weight p * clip (offset p)| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (weight_pos hz)]
    calc
      _ ≤ ((1 * 1) * (1 / 4) : ℝ) := by
        exact mul_le_mul (mul_le_mul (abs_sine_le_one hz) (weight_le hz)
          (weight_pos hz).le (by norm_num)) (abs_clip_le _) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  unfold coeff
  constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]

private abbrev g := metric coeff contDiff_coeff coeff_bound

-- On this annulus, the optical differential is weight times the first null form.
private def domain : Set P := {p | |offset p| < 1 / 8}
private def uPlane (z : Plane) : ℝ := sine z + weight z * offset z
private def uFun (p : P) : ℝ := uPlane p

private theorem open_domain : IsOpen domain := by
  have h : ContMDiff I J ∞ (fun p : P => offset p) :=
    contMDiff_from_plane (fun p => contDiff_offset (point_ne p))
  exact isOpen_lt h.continuous.abs continuous_const

private theorem has_inv_radius {z : Plane} (hz : z ≠ 0) :
    HasFDerivAt (fun q => (radius q)⁻¹) (-(radius z)⁻¹ • radial z) z := by
  have hh := (hasDerivAt_inv (radius_pos hz).ne').comp_hasFDerivAt z (has_radius hz)
  convert hh using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [(radius_pos hz).ne']

private theorem has_cosine {z : Plane} (hz : z ≠ 0) :
    HasFDerivAt cosine ((-sine z) • angular z) z := by
  have hh := (fstL.hasFDerivAt (x := z)).mul (has_inv_radius hz)
  change HasFDerivAt (fun w => w.1 * (radius w)⁻¹) _ z
  convert hh using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, sine, radial_apply, angular_apply]
  rw [show fstL z = z.1 from rfl, show fstL w = w.1 from rfl]
  field_simp [(radius_pos hz).ne', (sq_pos hz).ne']
  unfold sq
  ring

private theorem has_sine {z : Plane} (hz : z ≠ 0) :
    HasFDerivAt sine (cosine z • angular z) z := by
  have hh := (sndL.hasFDerivAt (x := z)).mul (has_inv_radius hz)
  change HasFDerivAt (fun w => w.2 * (radius w)⁻¹) _ z
  convert hh using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, cosine, radial_apply, angular_apply]
  rw [show sndL z = z.2 from rfl, show sndL w = w.2 from rfl]
  field_simp [(radius_pos hz).ne', (sq_pos hz).ne']
  unfold sq
  ring

private theorem has_weight {z : Plane} (hz : z ≠ 0) :
    HasFDerivAt weight ((-sine z * weight z ^ 2) • angular z) z := by
  have hn : (2 - cosine z) ≠ 0 := by linarith [weight_denom hz]
  have hc := (hasFDerivAt_const (c := (2 : ℝ)) (x := z)).sub (has_cosine hz)
  have hh := (hasDerivAt_inv hn).comp_hasFDerivAt z hc
  convert hh using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul, weight, Function.comp_apply]
  rw [inv_pow]
  ring

private theorem has_delay {z : Plane} (hz : z ≠ 0) :
    HasFDerivAt delay (((2 - cosine z) * cosine z + 1 / 2) • angular z) z := by
  have h₁ := (has_sine hz).const_mul (2 : ℝ)
  have h₂ := ((has_sine hz).mul (has_cosine hz)).mul_const (1 / 2 : ℝ)
  have hh := h₁.sub h₂
  convert hh using 1 <;> try rfl
  · funext w
    simp [delay, div_eq_mul_inv]
  · apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    linear_combination -(angular z w) / 2 * circle_eq hz

private theorem has_uPlane (p : P) (hp : p ∈ domain) :
    HasFDerivAt uPlane (weight p • shifted coeff p) (p : Plane) := by
  have hz := point_ne p
  have hd := (has_time hz).sub (has_delay hz)
  have h := (has_sine hz).add ((has_weight hz).mul hd)
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, shifted_apply, coeff, clip_eq hp]
  have he : weight p * (2 - cosine p) = 1 := by
    unfold weight
    exact inv_mul_cancel₀ (by linarith [weight_denom hz])
  change _ = cosine p * angular p w +
    (weight p * (radial p w - ((2 - cosine p) * cosine p + 1 / 2) * angular p w) +
      offset p * (-sine p * weight p ^ 2 * angular p w))
  linear_combination cosine p * angular p w * he

private def uGrad (p : P) : Plane :=
  (-weight p) • (rotate p + coeff p • (p : Plane))

private theorem angular_uGrad (p : P) : angular p (uGrad p) = -weight p := by
  unfold uGrad
  rw [map_smul, map_add, map_smul]
  simp [angular_rotate (point_ne p), angular_self]

private theorem radial_uGrad (p : P) : radial p (uGrad p) = -weight p * coeff p := by
  unfold uGrad
  rw [map_smul, map_add, map_smul]
  simp [radial_self (point_ne p), radial_rotate]

private theorem shifted_uGrad (p : P) : shifted coeff p (uGrad p) = 0 := by
  rw [shifted_apply, angular_uGrad, radial_uGrad]
  ring

private theorem optical_u : OpticalGradient g domain uFun uGrad := by
  refine ⟨?_, ?_⟩
  · apply ContMDiff.contMDiffOn
    exact contMDiff_from_plane fun p =>
      (contDiff_sine (point_ne p)).add ((contDiff_weight (point_ne p)).mul
        (contDiff_offset (point_ne p)))
  · intro p hp
    refine ⟨?_, ?_, ?_⟩
    · intro h
      change uGrad p = (0 : Plane) at h
      have he := angular_uGrad p
      rw [h, map_zero] at he
      linarith [weight_pos (point_ne p)]
    · change form coeff p (uGrad p) (uGrad p) = 0
      simp [form_apply, shifted_uGrad]
    · intro w
      change Plane at w
      rw [mfderivWithin_of_mem_nhds (open_domain.mem_nhds hp)]
      have hd := (mfderiv_from_plane (has_uPlane p hp)).mfderiv
      change form coeff p (uGrad p) w = mfderiv I J (fun p : P => uPlane p) p w
      rw [hd, form_apply, shifted_uGrad, angular_uGrad]
      change -(-weight p * shifted coeff p w) - 0 * angular p w = weight p * shifted coeff p w
      ring

private def loopTime (s : ℝ) : ℝ :=
  2 * Real.sin s - Real.sin s * Real.cos s / 2

private def loopPlane (s : ℝ) : Plane :=
  (Real.exp (loopTime s) * Real.cos s, Real.exp (loopTime s) * Real.sin s)

private theorem loop_sq (s : ℝ) : sq (loopPlane s) = (Real.exp (loopTime s)) ^ 2 := by
  unfold sq loopPlane
  linear_combination (Real.exp (loopTime s)) ^ 2 * Real.cos_sq_add_sin_sq s

private theorem loop_nonzero (s : ℝ) : loopPlane s ≠ 0 := by
  intro h
  have hsq := loop_sq s
  rw [h] at hsq
  simp [sq] at hsq
  exact (pow_pos (Real.exp_pos (loopTime s)) 2).ne' hsq.symm

private def loop (s : ℝ) : P := ⟨loopPlane s, loop_nonzero s⟩

private theorem loop_radius (s : ℝ) : radius (loop s) = Real.exp (loopTime s) := by
  change Real.sqrt (sq (loopPlane s)) = _
  rw [loop_sq, Real.sqrt_sq (Real.exp_pos _).le]

private theorem loop_cosine (s : ℝ) : cosine (loop s) = Real.cos s := by
  rw [cosine, loop_radius]
  change (Real.exp (loopTime s) * Real.cos s) / Real.exp (loopTime s) = _
  field_simp

private theorem loop_sine (s : ℝ) : sine (loop s) = Real.sin s := by
  rw [sine, loop_radius]
  change (Real.exp (loopTime s) * Real.sin s) / Real.exp (loopTime s) = _
  field_simp

private theorem loop_mem (s : ℝ) : loop s ∈ domain := by
  change |time (loop s) - delay (loop s)| < _
  rw [time, loop_radius, Real.log_exp, delay, loop_sine, loop_cosine]
  change |loopTime s - loopTime s| < (1 / 8 : ℝ)
  rw [sub_self, abs_zero]
  norm_num

private theorem loop_closed : loop (2 * Real.pi) = loop 0 := by
  apply Subtype.ext
  simp [loop, loopPlane, loopTime]

private theorem smooth_loop : ContMDiff J I ∞ loop := by
  intro s
  rw [← contMDiffWithinAt_univ, ← ContMDiffWithinAt.subtypeVal_comp_iff puncture]
  apply ContMDiffAt.contMDiffWithinAt
  apply ContDiffAt.contMDiffAt
  change ContDiffAt ℝ ∞ loopPlane s
  unfold loopPlane loopTime
  fun_prop

private theorem loop_angular (s : ℝ) :
    angular (loop s) (mfderiv J I loop s 1) = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun s => Real.exp (loopTime s)) d s := by
    have h : DifferentiableAt ℝ (fun s => Real.exp (loopTime s)) s := by
      unfold loopTime
      fun_prop
    exact ⟨_, h.hasDerivAt⟩
  have hD := (hd.mul (Real.hasDerivAt_cos s)).prodMk (hd.mul (Real.hasDerivAt_sin s))
  have hM := mfderiv_to_plane (smooth_loop.mdifferentiableAt (by simp) (x := s))
  have he := hM.deriv.symm.trans hD.deriv
  rw [he, angular_apply]
  change _ / sq (loopPlane s) = _
  rw [loop_sq, div_eq_iff (pow_ne_zero _ (Real.exp_pos _).ne')]
  change -(Real.exp (loopTime s) * Real.sin s) *
      (d * Real.cos s + Real.exp (loopTime s) * (-Real.sin s)) +
    (Real.exp (loopTime s) * Real.cos s) *
      (d * Real.sin s + Real.exp (loopTime s) * Real.cos s) = _
  linear_combination (Real.exp (loopTime s)) ^ 2 * Real.cos_sq_add_sin_sq s

-- A conjugate would increase strictly along the closed curve.
private theorem no_conjugate (v : P → ℝ) (Gv : P → Plane)
    (hv : OpticalGradient g domain v Gv)
    (hp : ∀ p ∈ domain, g.form p (Gv p) (uGrad p) < 0) : False := by
  have hm : StrictMono (v ∘ loop) := by
    apply strictMono_of_deriv_pos
    intro s
    let p := loop s
    have hmem := loop_mem s
    have hd := (hv.1.contMDiffAt (open_domain.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hc := hd.hasMFDerivAt.comp s (smooth_loop.mdifferentiableAt (by simp)).hasMFDerivAt
    let D : ℝ →L[ℝ] ℝ := (mfderiv I J v p).comp (mfderiv J I loop s)
    have hF : HasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ℝ) (v ∘ loop) D s := hc.hasFDerivAt
    have hder : deriv (v ∘ loop) s = D 1 := hF.hasDerivAt.deriv
    change deriv (v ∘ loop) s =
      mfderiv I J v p (mfderiv J I loop s 1) at hder
    rw [hder, ← mfderivWithin_of_mem_nhds (open_domain.mem_nhds hmem),
      ← (hv.2 p hmem).2.2]
    let w : Plane := mfderiv J I loop s 1
    change 0 < form coeff p (Gv p) w
    have hcross := hp p hmem
    change form coeff p (Gv p) (uGrad p) < 0 at hcross
    rw [form_apply, angular_uGrad, shifted_uGrad, mul_zero, neg_zero, zero_sub] at hcross
    have hneg : shifted coeff p (Gv p) < 0 := by
      by_contra! h
      linarith [mul_nonneg h (weight_pos (point_ne p)).le]
    have hnull := (hv.2 p hmem).2.1
    change form coeff p (Gv p) (Gv p) = 0 at hnull
    rw [form_apply] at hnull
    have hzero : angular p (Gv p) = 0 := by
      have hmul : angular p (Gv p) * shifted coeff p (Gv p) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hneg.ne
    rw [form_apply, hzero, zero_mul, neg_zero, zero_sub, show angular p w = 1 from loop_angular s, mul_one]
    linarith
  have hn := hm (show (0 : ℝ) < 2 * Real.pi by positivity)
  exact (lt_irrefl _ (by simpa only [Function.comp_apply, loop_closed] using hn))

open Topology

-- Lift the coordinate model and the manifold independently.
universe u v

private abbrev LiftPlane := ULift.{u} Plane
private abbrev LiftP := ULift.{v} P
private abbrev LI := 𝓘(ℝ, LiftPlane.{u})

private abbrev linearDown : LiftPlane.{u} ≃L[ℝ] Plane := ContinuousLinearEquiv.ulift
private abbrev pointDown : LiftP.{v} ≃ₜ P := Homeomorph.ulift

private def coordinates (p : LiftP.{v}) : LiftPlane.{u} := linearDown.{u}.symm (p.down : Plane)

private theorem coordinates_open : IsOpenEmbedding (coordinates.{u,v} : LiftP.{v} → LiftPlane.{u}) :=
  linearDown.{u}.symm.toHomeomorph.isOpenEmbedding.comp
    (puncture.isOpen.isOpenEmbedding_subtypeVal.comp pointDown.{v}.isOpenEmbedding)

private instance : ChartedSpace LiftPlane.{u} LiftP.{v} := coordinates_open.{u,v}.singletonChartedSpace
private instance : IsManifold LI.{u} ∞ LiftP.{v} := coordinates_open.{u,v}.isManifold_singleton
private instance : T2Space LiftP.{v} := pointDown.{v}.symm.t2Space
private instance : SecondCountableTopology LiftP.{v} := pointDown.{v}.isEmbedding.secondCountableTopology
private instance : ConnectedSpace LiftP.{v} := pointDown.{v}.connectedSpace_iff.mpr inferInstance

private theorem lifted_chart (p : LiftP.{v}) :
    (extChartAt LI.{u} p : LiftP.{v} → LiftPlane.{u}) = coordinates.{u,v} := rfl

private theorem smooth_coordinates : ContMDiff LI.{u} LI.{u} ∞ (coordinates.{u,v} : LiftP.{v} → LiftPlane.{u}) :=
  contMDiff_isOpenEmbedding coordinates_open.{u,v}

private theorem smooth_pointDown : ContMDiff LI.{u} I ∞ (pointDown.{v} : LiftP.{v} → P) := by
  apply (ContMDiff.subtypeVal_comp_iff puncture _).mp
  change ContMDiff LI.{u} I ∞ (linearDown.{u} ∘ coordinates.{u,v})
  exact linearDown.{u}.toContinuousLinearMap.contDiff.contMDiff.comp smooth_coordinates.{u,v}

private theorem smooth_pointUp : ContMDiff I LI.{u} ∞ (pointDown.{v}.symm : P → LiftP.{v}) := by
  apply ContMDiff.of_comp_isOpenEmbedding coordinates_open.{u,v}
  change ContMDiff I LI.{u} ∞ (linearDown.{u}.symm ∘ (Subtype.val : P → Plane))
  exact linearDown.{u}.symm.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_val

private theorem mfderiv_pointDown (p : LiftP.{v}) :
    mfderiv LI.{u} I (pointDown.{v} : LiftP.{v} → P) p = linearDown.{u}.toContinuousLinearMap := by
  have h₁ : HasMFDerivAt LI.{u} LI.{u} (coordinates.{u,v} : LiftP.{v} → LiftPlane.{u}) p
      (ContinuousLinearMap.id ℝ LiftPlane.{u}) := by
    have he : mfderiv LI.{u} LI.{u} coordinates.{u,v} p =
        ContinuousLinearMap.id ℝ LiftPlane.{u} := by
      rw [← lifted_chart p]
      exact mfderiv_extChartAt_self
    rw [← he]
    exact (smooth_coordinates.{u,v}.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ : HasMFDerivAt LI.{u} I ((Subtype.val : P → Plane) ∘ pointDown.{v}) p
      linearDown.{u}.toContinuousLinearMap := by
    have h := linearDown.{u}.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp p h₁
    have he : linearDown.{u}.toContinuousLinearMap ∘SL
        ContinuousLinearMap.id ℝ LiftPlane.{u} = linearDown.{u}.toContinuousLinearMap :=
      ContinuousLinearMap.comp_id _
    erw [he] at h
    exact h
  have h₃ := (has_mfderiv_val (pointDown.{v} p)).comp p
    (smooth_pointDown.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₄ := h₃.mfderiv
  have he : mfderiv LI.{u} I (pointDown.{v} : LiftP.{v} → P) p =
      ContinuousLinearMap.id ℝ Plane ∘SL mfderiv LI.{u} I (pointDown.{v} : LiftP.{v} → P) p :=
    (ContinuousLinearMap.id_comp _).symm
  exact he.trans (h₄.symm.trans h₂.mfderiv)

private theorem mfderiv_pointUp (p : P) :
    mfderiv I LI.{u} (pointDown.{v}.symm : P → LiftP.{v}) p = linearDown.{u}.symm.toContinuousLinearMap := by
  have hd := smooth_pointDown.{u,v}.contMDiffAt.mdifferentiableAt (x := pointDown.{v}.symm p) (by simp)
  have hu := smooth_pointUp.{u,v}.contMDiffAt.mdifferentiableAt (x := p) (by simp)
  have h := mfderiv_comp p hd hu
  rw [mfderiv_pointDown, show (pointDown.{v} : LiftP.{v} → P) ∘ pointDown.{v}.symm = id from
    funext pointDown.{v}.apply_symm_apply, mfderiv_id] at h
  apply ContinuousLinearMap.ext
  intro w
  have he : w = linearDown.{u} (mfderiv I LI.{u} (pointDown.{v}.symm : P → LiftP.{v}) p w) :=
    DFunLike.congr_fun h w
  exact linearDown.{u}.injective (he.symm.trans (linearDown.{u}.apply_symm_apply w).symm)

private def liftMetric (g₀ : SpacetimeMetric Plane P) :
    SpacetimeMetric LiftPlane.{u} LiftP.{v} where
  form p := (g₀.form (pointDown.{v} p)).bilinearComp linearDown.{u}.toContinuousLinearMap
    linearDown.{u}.toContinuousLinearMap
  symmetric p x y := g₀.symmetric (pointDown.{v} p) (linearDown.{u} x) (linearDown.{u} y)
  smooth := by
    have h := g₀.smooth.comp (smooth_pointDown.contMDiff_tangentMap (by simp))
    change ContMDiff LI.{u}.tangent J ∞ (fun X : TangentBundle LI.{u} LiftP.{v} =>
      g₀.form (pointDown.{v} X.1) (linearDown.{u} X.2) (linearDown.{u} X.2))
    have he : (fun X : TangentBundle LI.{u} LiftP.{v} =>
        g₀.form (pointDown.{v} X.1) (linearDown.{u} X.2) (linearDown.{u} X.2)) =
        (fun X : TangentBundle I P => g₀.form X.1 X.2 X.2) ∘
          tangentMap LI.{u} I (pointDown.{v} : LiftP.{v} → P) := by
      funext X
      change _ = g₀.form (pointDown.{v} X.1)
        (mfderiv LI.{u} I (pointDown.{v} : LiftP.{v} → P) X.1 X.2)
        (mfderiv LI.{u} I (pointDown.{v} : LiftP.{v} → P) X.1 X.2)
      rw [mfderiv_pointDown]
      rfl
    rw [he]
    exact h
  timeField p := linearDown.{u}.symm (g₀.timeField (pointDown.{v} p))
  timeFieldContinuous := by
    have h := (smooth_pointUp.{u,v}.continuous_tangentMap (by simp)).comp
      (g₀.timeFieldContinuous.comp pointDown.{v}.continuous)
    have he : (fun p : LiftP.{v} => (⟨p, linearDown.{u}.symm (g₀.timeField (pointDown.{v} p))⟩ :
        TangentBundle LI.{u} LiftP.{v})) =
        tangentMap I LI.{u} (pointDown.{v}.symm : P → LiftP.{v}) ∘
          ((fun p : P => (⟨p, g₀.timeField p⟩ : TangentBundle I P)) ∘ pointDown.{v}) := by
      funext p
      change _ = (⟨pointDown.{v}.symm (pointDown.{v} p),
        mfderiv I LI.{u} (pointDown.{v}.symm : P → LiftP.{v}) (pointDown.{v} p)
          (g₀.timeField (pointDown.{v} p))⟩ : TangentBundle LI.{u} LiftP.{v})
      rw [mfderiv_pointUp]
      exact Bundle.TotalSpace.ext (pointDown.{v}.symm_apply_apply p).symm HEq.rfl
    rw [he]
    exact h
  timelike p := by
    change g₀.form (pointDown.{v} p) (linearDown.{u} (linearDown.{u}.symm _))
      (linearDown.{u} (linearDown.{u}.symm _)) < 0
    exact g₀.timelike (pointDown.{v} p)
  positiveOrthogonal p x hx ho := by
    change g₀.form (pointDown.{v} p) (linearDown.{u} x) (linearDown.{u} (linearDown.{u}.symm _)) = 0 at ho
    exact g₀.positiveOrthogonal (pointDown.{v} p) (linearDown.{u} x)
      (fun h => hx (linearDown.{u}.injective (h.trans linearDown.{u}.map_zero.symm))) ho

private theorem future_liftMetric (g₀ : SpacetimeMetric Plane P)
    (p : LiftP.{v}) (w : LiftPlane.{u}) :
    FutureCausal (liftMetric g₀) p w ↔ FutureCausal g₀ (pointDown.{v} p) (linearDown.{u} w) := by
  rfl

private theorem future_curve_down (g₀ : SpacetimeMetric Plane P) (γ : ℝ → LiftP.{v})
    (hγ : FutureCausalCurve (liftMetric.{u,v} g₀) γ) :
    FutureCausalCurve g₀ (pointDown.{v} ∘ γ) := by
  refine ⟨pointDown.{v}.continuous.comp hγ.1, ?_, ?_⟩
  · intro t
    obtain ⟨K, s, hs, hK⟩ := hγ.2.1 t
    rw [lifted_chart] at hK
    have h := linearDown.{u}.toContinuousLinearMap.lipschitz.comp_lipschitzOnWith hK
    have he : (linearDown.{u}.toContinuousLinearMap ∘ fun r => coordinates.{u,v} (γ r)) =
        (fun r => ((pointDown.{v} ∘ γ) r : Plane)) := by
      funext r
      exact linearDown.{u}.apply_symm_apply _
    rw [he] at h
    exact ⟨_, s, hs, by simpa only [chart_val] using h⟩
  · filter_upwards [hγ.2.2] with t ht
    have hd := smooth_pointDown.{u,v}.contMDiffAt.mdifferentiableAt (x := γ t) (by simp)
    refine ⟨hd.comp t ht.1, ?_⟩
    rw [mfderiv_comp t hd ht.1, mfderiv_pointDown]
    exact (future_liftMetric g₀ _ _).mp ht.2

private theorem hyperbolic_liftMetric (g₀ : SpacetimeMetric Plane P)
    (hg : GloballyHyperbolic g₀) : GloballyHyperbolic (liftMetric.{u,v} g₀) := by
  obtain ⟨τ, hτ, htemp, hC⟩ := hg
  refine ⟨τ ∘ pointDown.{v}, hτ.comp smooth_pointDown, ?_, ?_⟩
  · intro p w hw
    have h₁ := hτ.contMDiffAt.mdifferentiableAt (x := pointDown.{v} p) (by simp)
    have h₂ := smooth_pointDown.contMDiffAt.mdifferentiableAt (x := p) (by simp)
    rw [mfderiv_comp p h₁ h₂, mfderiv_pointDown]
    exact htemp _ _ ((future_liftMetric g₀ p w).mp hw)
  · intro γ hγ hbot htop
    apply hC (pointDown.{v} ∘ γ) (future_curve_down g₀ γ hγ)
    · rintro ⟨p, hp⟩
      apply hbot
      exact ⟨pointDown.{v}.symm p, by
        simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
          pointDown.{v}.symm.continuous.continuousAt.tendsto.comp hp⟩
    · rintro ⟨p, hp⟩
      apply htop
      exact ⟨pointDown.{v}.symm p, by
        simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
          pointDown.{v}.symm.continuous.continuousAt.tendsto.comp hp⟩

private theorem lift_optical (g₀ : SpacetimeMetric Plane P) {U : Set P} (hU : IsOpen U)
    {f : P → ℝ} {G : ∀ p : P, TangentSpace I p} (h : OpticalGradient g₀ U f G) :
    OpticalGradient (liftMetric.{u,v} g₀) (pointDown.{v} ⁻¹' U) (f ∘ pointDown.{v})
      (fun p => linearDown.{u}.symm (G (pointDown.{v} p))) := by
  refine ⟨h.1.comp smooth_pointDown.{u,v}.contMDiffOn (fun _ hp => hp), ?_⟩
  intro p hp
  obtain ⟨hn, hnull, hgrad⟩ := h.2 (pointDown.{v} p) hp
  refine ⟨?_, ?_, ?_⟩
  · exact fun hz => hn (linearDown.{u}.symm.injective (hz.trans linearDown.{u}.symm.map_zero.symm))
  · change g₀.form (pointDown.{v} p) (linearDown.{u} (linearDown.{u}.symm _))
      (linearDown.{u} (linearDown.{u}.symm _)) = 0
    exact hnull
  · intro w
    have h₁ := ((h.1 _ hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have h₂ := smooth_pointDown.{u,v}.contMDiffAt.mdifferentiableAt (x := p) (by simp)
    have hmem : pointDown.{v} ⁻¹' U ∈ 𝓝 p :=
      (hU.preimage pointDown.{v}.continuous).mem_nhds hp
    rw [mfderivWithin_of_mem_nhds hmem, mfderiv_comp p h₁ h₂, mfderiv_pointDown]
    have hh := hgrad (linearDown.{u} w)
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hp)] at hh
    change g₀.form (pointDown.{v} p) (linearDown.{u} (linearDown.{u}.symm _))
      (linearDown.{u} w) = _
    exact hh

private theorem lower_optical (g₀ : SpacetimeMetric Plane P) {U : Set P} (hU : IsOpen U)
    {f : LiftP.{v} → ℝ} {G : ∀ p : LiftP.{v}, TangentSpace LI.{u} p}
    (h : OpticalGradient (liftMetric.{u,v} g₀) (pointDown.{v} ⁻¹' U) f G) :
    OpticalGradient g₀ U (f ∘ pointDown.{v}.symm)
      (fun p => linearDown.{u} (G (pointDown.{v}.symm p))) := by
  have hm (p : P) (hp : p ∈ U) : pointDown.{v}.symm p ∈ pointDown.{v} ⁻¹' U := by
    simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hp
  refine ⟨h.1.comp smooth_pointUp.{u,v}.contMDiffOn hm, ?_⟩
  intro p hp
  obtain ⟨hn, hnull, hgrad⟩ := h.2 (pointDown.{v}.symm p) (hm p hp)
  refine ⟨?_, ?_, ?_⟩
  · exact fun hz => hn (linearDown.{u}.injective (hz.trans linearDown.{u}.map_zero.symm))
  · change g₀.form (pointDown.{v} (pointDown.{v}.symm p))
      (linearDown.{u} (G (pointDown.{v}.symm p)))
      (linearDown.{u} (G (pointDown.{v}.symm p))) = 0 at hnull
    rwa [Homeomorph.apply_symm_apply] at hnull
  · intro w
    have hmem : pointDown.{v} ⁻¹' U ∈ 𝓝 (pointDown.{v}.symm p) :=
      (hU.preimage pointDown.{v}.continuous).mem_nhds (hm p hp)
    have h₁ := ((h.1 _ (hm p hp)).contMDiffAt hmem).mdifferentiableAt (by simp)
    have h₂ := smooth_pointUp.{u,v}.contMDiffAt.mdifferentiableAt (x := p) (by simp)
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hp), mfderiv_comp p h₁ h₂,
      mfderiv_pointUp]
    have hh := hgrad (linearDown.{u}.symm w)
    rw [mfderivWithin_of_mem_nhds hmem] at hh
    change g₀.form (pointDown.{v} (pointDown.{v}.symm p))
      (linearDown.{u} (G (pointDown.{v}.symm p))) (linearDown.{u} (linearDown.{u}.symm w)) = _ at hh
    rw [Homeomorph.apply_symm_apply] at hh
    exact hh

private theorem no_lifted_conjugate (f : LiftP.{v} → ℝ) (V : LiftP.{v} → LiftPlane.{u})
    (hf : OpticalGradient (liftMetric.{u,v} g) (pointDown.{v} ⁻¹' domain) f V)
    (hp : ∀ p ∈ pointDown.{v} ⁻¹' domain,
      (liftMetric.{u,v} g).form p (V p) (linearDown.{u}.symm (uGrad (pointDown.{v} p))) < 0) :
    False := by
  apply no_conjugate _ _ (lower_optical g open_domain hf)
  intro p hp'
  have hm : pointDown.{v}.symm p ∈ pointDown.{v} ⁻¹' domain := by
    change pointDown.{v} (pointDown.{v}.symm p) ∈ domain
    rwa [Homeomorph.apply_symm_apply]
  have hh := hp (pointDown.{v}.symm p) hm
  change g.form (pointDown.{v} (pointDown.{v}.symm p))
    (linearDown.{u} (V (pointDown.{v}.symm p)))
    (uGrad (pointDown.{v} (pointDown.{v}.symm p))) < 0 at hh
  rw [Homeomorph.apply_symm_apply] at hh
  exact hh

end

end OpticalCounterexample

open OpticalCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456561.main) := by
  intro h
  let : FiniteDimensional ℝ LiftPlane :=
    LinearEquiv.finiteDimensional (ULift.moduleEquiv (R := ℝ) (M := Plane)).symm
  have hd : 1 < Module.finrank ℝ LiftPlane := by
    norm_num [LiftPlane, finrank_ulift, Plane, Module.finrank_prod]
  let U := pointDown ⁻¹' domain
  have hU : IsOpen U := open_domain.preimage pointDown.continuous
  obtain ⟨v, V, hv, hp⟩ := h hd (liftMetric g)
    (hyperbolic_liftMetric g (metric_hyperbolic coeff contDiff_coeff coeff_bound))
    U hU (uFun ∘ pointDown) (fun p => linearDown.symm (uGrad (pointDown p)))
    (lift_optical g open_domain optical_u)
  exact no_lifted_conjugate v V hv hp
