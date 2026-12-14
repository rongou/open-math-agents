import OMAStatements.S_mo_294058

/-
Crux. For every g : Space 6 → ℝ that is smooth with topological support in the
closed unit ball, there exist A : ℝ and u : ℝ → Space 6 → ℝ such that A > 0,
u admits a WaveSolution for zero potential, zero initial displacement and
initial velocity g, and for every t : ℝ with 2 < t and every x : Space 6 in the
open unit ball, u t x equals A times the integral over the closed unit ball
of g y / (t² - ‖x - y‖²)^(5/2).
-/

open MeasureTheory Set Filter FourierTransform
open scoped ContDiff ENNReal Topology SchwartzMap TemperedDistribution FourierTransform Laplacian LineDeriv Interval

namespace OMA.S_mo_294058

private abbrev E := Space 6
private abbrev B : Set E := Metric.ball 0 1
private abbrev K : Set E := Metric.closedBall 0 1

section
variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private noncomputable def average (S : Set E) (w : E → ℝ) (G : P × E → F) (p : P) : F :=
  ∫ y in S, w y • G (p, y)

private noncomputable def firstFDeriv (G : P × E → F) (z : P × E) : P →L[ℝ] F :=
  (fderiv ℝ G z).comp (ContinuousLinearMap.inl ℝ P E)

private lemma average_hasFDerivAt {S : Set E} (hS : IsCompact S) (w : E → ℝ) (hw : Continuous w) (G : P × E → F)
    (hG : ContDiff ℝ 1 G) (p : P) :
    HasFDerivAt (average S w G) (average S w (firstFDeriv G) p) p := by
  have hD : Continuous (firstFDeriv G) :=
    ((ContinuousLinearMap.compL ℝ P (P × E) F).flip
      (ContinuousLinearMap.inl ℝ P E)).continuous.comp (hG.continuous_fderiv one_ne_zero)
  have hjoint : Continuous (fun z : P × E => w z.2 • firstFDeriv G z) :=
    (hw.comp continuous_snd).smul hD
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
    ((isCompact_closedBall p 1).prod hS) hjoint.continuousOn
  have hcont (q : P) : Continuous (fun y => w y • G (q, y)) :=
    hw.smul (hG.continuous.comp (continuous_const.prodMk continuous_id))
  have hdcont (q : P) : Continuous (fun y => w y • firstFDeriv G (q, y)) :=
    hw.smul (hD.comp (continuous_const.prodMk continuous_id))
  letI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (Metric.ball_mem_nhds p one_pos)
  · exact Eventually.of_forall fun q => (hcont q).aestronglyMeasurable
  · exact (hcont p).continuousOn.integrableOn_compact hS
  · exact (hdcont p).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := S) hS.isClosed.measurableSet]
      with y hy q hq
    exact hC (q, y) ⟨Metric.ball_subset_closedBall hq, hy⟩
  · exact integrable_const C
  · filter_upwards with y q _
    have hlin : HasFDerivAt (fun v : P => (v, y)) (ContinuousLinearMap.inl ℝ P E) q := by
      simpa [ContinuousLinearMap.inl_apply] using
        ((ContinuousLinearMap.inl ℝ P E).hasFDerivAt (x := q)).add_const (0, y)
    exact (((hG.differentiable one_ne_zero (q,y)).hasFDerivAt.comp q hlin).const_smul (w y))

private lemma average_smooth {S : Set E} (hS : IsCompact S) (w : E → ℝ) (hw : Continuous w) (G : P × E → F)
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (average S w G) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    have hd : Differentiable ℝ (average S w G) :=
      fun p => (average_hasFDerivAt hS w hw G (hG.of_le (by norm_num)) p).differentiableAt
    exact hd.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hder p := average_hasFDerivAt hS w hw G (hG.of_le (by norm_num)) p
    have hDG : ContDiff ℝ ∞ (firstFDeriv G) :=
      ((ContinuousLinearMap.compL ℝ P (P × E) F).flip
        (ContinuousLinearMap.inl ℝ P E)).contDiff.comp (hG.fderiv_right (by simp))
    refine ⟨fun p => (hder p).differentiableAt, by simp, ?_⟩
    simpa only [funext fun p => (hder p).fderiv] using ih (firstFDeriv G) hDG

end

private noncomputable def waveWeight (y : E) : ℝ := (1 - ‖y‖ ^ 2) ^ (3 / 2 : ℝ)

private lemma waveWeight_contDiff : ContDiff ℝ 1 waveWeight := by
  unfold waveWeight
  have hb : ContDiff ℝ 1 (fun y : E => 1 - ‖y‖ ^ 2) := contDiff_const.sub (contDiff_norm_sq ℝ)
  exact hb.rpow_const_of_le (m := 1) (by norm_num)

private lemma waveWeight_zero {y : E} (hy : y ∉ K) : waveWeight y = 0 := by
  have hy' : 1 < ‖y‖ := lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h)
  have hneg : 1 - ‖y‖ ^ 2 < 0 := by nlinarith
  rw [waveWeight, Real.rpow_def_of_neg hneg, show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring,
    Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]

private lemma waveWeight_pos {y : E} (hy : y ∈ B) : 0 < waveWeight y := by
  have h := mem_ball_zero_iff.mp hy
  exact Real.rpow_pos_of_pos (by nlinarith [norm_nonneg y]) _

private lemma waveWeight_integral_pos : 0 < ∫ y in K, waveWeight y := by
  have hi : IntegrableOn waveWeight K := waveWeight_contDiff.continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 1)
  have hn : 0 ≤ waveWeight := by
    intro y
    change 0 ≤ waveWeight y
    by_cases hy : y ∈ K
    · exact Real.rpow_nonneg (by nlinarith [mem_closedBall_zero_iff.mp hy, norm_nonneg y]) _
    · rw [waveWeight_zero hy]
  apply (integral_pos_iff_support_of_nonneg hn hi).mpr
  have hB : B ⊆ Function.support waveWeight ∩ K :=
    fun y hy => ⟨(waveWeight_pos hy).ne', Metric.ball_subset_closedBall hy⟩
  rw [Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet]
  exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩).trans_le (measure_mono hB)

private noncomputable def waveAverage (g : E → ℝ) : ℝ × E → ℝ :=
  average K waveWeight (fun z : (ℝ × E) × E => g (z.1.2 + z.1.1 • z.2))

private lemma waveAverage_smooth {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (waveAverage g) :=
  average_smooth (isCompact_closedBall _ _) _ waveWeight_contDiff.continuous _ (hg.comp (by fun_prop))

private lemma waveAverage_initial (g : E → ℝ) (x : E) :
    waveAverage g (0, x) = (∫ y in K, waveWeight y) * g x := by
  simp [waveAverage, average, smul_eq_mul, integral_mul_const]

private lemma waveAverage_zero {g : E → ℝ} (hg : tsupport g ⊆ K) {t : ℝ} {x : E}
    (hx : 1 + |t| < ‖x‖) : waveAverage g (t, x) = 0 := by
  unfold waveAverage average
  rw [← show (∫ _ : E in K, (0 : ℝ)) = 0 by simp]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) Metric.isClosed_closedBall.measurableSet] with y hy
  have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
  have hle : ‖x‖ ≤ ‖x + t • y‖ + |t| := by
    calc
      ‖x‖ = ‖(x + t • y) - t • y‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x + t • y‖ + ‖t • y‖ := norm_sub_le _ _
      _ ≤ ‖x + t • y‖ + |t| := by
        rw [norm_smul, Real.norm_eq_abs]
        nlinarith [abs_nonneg t]
  have hgy : g (x + t • y) = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
    (not_lt.mpr (mem_closedBall_zero_iff.mp (hg h))) (by linarith))
  simp [hgy]

private lemma inner_base_pos {t : ℝ} (ht : 2 < t) {x y : E} (hx : x ∈ B) (hy : y ∈ K) :
    0 < t ^ 2 - ‖x - y‖ ^ 2 := by
  have h := norm_sub_le x y
  have hxy : ‖x - y‖ < t := by linarith [mem_ball_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy]
  nlinarith [norm_nonneg (x - y)]

private noncomputable def powerIntegral (g : E → ℝ) (p t : ℝ) (x : E) : ℝ :=
  ∫ y in K, g y * (t ^ 2 - ‖x - y‖ ^ 2) ^ p

private lemma waveAverage_interior {g : E → ℝ} (hg : tsupport g ⊆ K)
    {t : ℝ} (ht : 2 < t) {x : E} (hx : x ∈ B) :
    t ^ 9 * waveAverage g (t, x) = powerIntegral g (3 / 2) t x := by
  have ht' : 0 < t := by linarith
  let F : E → ℝ := fun z => waveWeight (t⁻¹ • (z - x)) * g z
  have hF (y : E) : F (x + t • y) = waveWeight y * g (x + t • y) := by
    simp [F, smul_smul, inv_mul_cancel₀ ht'.ne']
  have hFsub : (∫ y in K, F y) = ∫ y, F y := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards with y hy
    simp [F, image_eq_zero_of_notMem_tsupport (fun h => hy (hg h))]
  have hWsub :
      (∫ y in K, waveWeight y * g (x + t • y)) = ∫ y, waveWeight y * g (x + t • y) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact Eventually.of_forall fun y hy => by simp [waveWeight_zero hy]
  have hdim : Module.finrank ℝ E = 6 := by simp [E]
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun z => F (x + z)) t (hR := ht'.le)
  simp only [hdim, smul_eq_mul] at hscale
  rw [integral_add_left_eq_self] at hscale
  have hform : waveAverage g (t, x) = (t ^ 6)⁻¹ * ∫ y in K, F y := by
    unfold waveAverage average
    simp only [smul_eq_mul]
    rw [hWsub, hFsub, ← hscale]
    simp_rw [hF]
  rw [hform, ← mul_assoc, show t ^ 9 * (t ^ 6)⁻¹ = t ^ 3 by field_simp <;> ring,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := K) Metric.isClosed_closedBall.measurableSet]
    with y hy
  have hp := inner_base_pos ht hx hy
  have hnorm : ‖t⁻¹ • (y - x)‖ ^ 2 = ‖x - y‖ ^ 2 / t ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le), norm_sub_rev]
    field_simp
  have hratio : 1 - ‖x - y‖ ^ 2 / t ^ 2 = (t ^ 2)⁻¹ * (t ^ 2 - ‖x - y‖ ^ 2) := by
    field_simp
  change t ^ 3 * ((1 - ‖t⁻¹ • (y - x)‖ ^ 2) ^ (3 / 2 : ℝ) * g y) =
    g y * (t ^ 2 - ‖x - y‖ ^ 2) ^ (3 / 2 : ℝ)
  rw [hnorm, hratio, Real.mul_rpow (by positivity) hp.le, Real.inv_rpow (by positivity)]
  have H : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht'.le]
    norm_num [Real.rpow_natCast]
  rw [H]
  field_simp

private lemma powerIntegral_deriv {g : E → ℝ} (hg : Continuous g) (p : ℝ)
    {t : ℝ} (ht : 2 < t) {x : E} (hx : x ∈ B) :
    HasDerivAt (fun s => powerIntegral g p s x)
      (2 * t * p * powerIntegral g (p - 1) t x) t := by
  let z (r : ℝ × E) : ℝ := r.1 ^ 2 - ‖x - r.2‖ ^ 2
  let s := Icc ((t + 2) / 2) (t + 1)
  have hs : s ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hp (r : ℝ × E) (hr : r ∈ s ×ˢ K) : 0 < z r :=
    inner_base_pos (by have hl : (t + 2) / 2 ≤ r.1 := hr.1.1; linarith) hx hr.2
  have hz : Continuous z := by dsimp [z]; fun_prop
  let F (p : ℝ) (a : ℝ) (y : E) := g y * z (a, y) ^ p
  let D (a : ℝ) (y : E) := (2 * a * p) * F (p - 1) a y
  have hFc (p : ℝ) : ContinuousOn (fun r : ℝ × E => F p r.1 r.2) (s ×ˢ K) :=
    (hg.comp continuous_snd).continuousOn.mul
      (hz.continuousOn.rpow_const fun r hr => Or.inl (hp r hr).ne')
  have hDc : ContinuousOn (fun r : ℝ × E => D r.1 r.2) (s ×ˢ K) :=
    (show Continuous (fun r : ℝ × E => 2 * r.1 * p) by fun_prop).continuousOn.mul (hFc _)
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc.prod (isCompact_closedBall (0 : E) 1)) hDc
  have htmem : t ∈ s := mem_of_mem_nhds hs
  have hFslice (p : ℝ) (a : ℝ) (ha : a ∈ s) : ContinuousOn (F p a) K :=
    (hFc p).comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ha, hy⟩
  have hDslice : ContinuousOn (D t) K :=
    hDc.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨htmem, hy⟩
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have heD : (∫ y in K, D t y) = 2 * t * p * powerIntegral g (p - 1) t x := by
    simp [D, F, z, powerIntegral, integral_const_mul]
  rw [← heD]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (bound := fun _ => C) hs ?_ ?_ ?_ ?_ (integrable_const C) ?_).2
  · exact (show ∀ᶠ a in 𝓝 t, a ∈ s from hs).mono fun a ha =>
      ((hFslice p a ha).integrableOn_compact (isCompact_closedBall 0 1)).aestronglyMeasurable
  · exact (hFslice p t htmem).integrableOn_compact (isCompact_closedBall 0 1)
  · exact (hDslice.integrableOn_compact (isCompact_closedBall 0 1)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := K) Metric.isClosed_closedBall.measurableSet]
      with y hy a ha
    exact hC (a, y) ⟨ha, hy⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (s := K) Metric.isClosed_closedBall.measurableSet]
      with y hy a ha
    have H := (((hasDerivAt_id a).pow 2).sub_const (‖x - y‖ ^ 2)).rpow_const
      (p := p) (Or.inl (hp (a, y) ⟨ha, hy⟩).ne')
    have HH := H.const_mul (g y)
    have heq : D a y = g y *
        ((2 : ℝ) * id a ^ (2 - 1 : ℕ) * 1 * p * ((id ^ 2) a - ‖x - y‖ ^ 2) ^ (p - 1)) := by
      simp [D, F, z]
      ring
    rw [heq]
    exact HH

private noncomputable def shDir (v : ℝ × E) (u : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ u p v

private noncomputable def timeD := shDir ((1 : ℝ), (0 : E))

private lemma shDir_smooth {u : ℝ × E → ℝ} (hu : ContDiff ℝ ∞ u) (v : ℝ × E) :
    ContDiff ℝ ∞ (shDir v u) :=
  ((ContinuousLinearMap.apply ℝ ℝ) v).contDiff.comp (hu.fderiv_right (by simp))

private lemma slice_smooth {u : ℝ × E → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => u (t, x)) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

private lemma slice_time {u : ℝ × E → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : E) :
    HasDerivAt (fun s => u (s, x)) (timeD u (t, x)) t :=
  ((hu.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))

private lemma slice_space {u : ℝ × E → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (i : Fin 6) :
    coordinateDerivative i (fun x => u (t, x)) =
      fun x => shDir (0, PiLp.single 2 i 1) u (t, x) := by
  funext x
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have hv : HasFDerivAt (fun y : E => (t, y)) L x := by
    simpa [L, ContinuousLinearMap.inr_apply] using (L.hasFDerivAt (x := x)).const_add (t, 0)
  have HH := (hu.differentiable (by simp) (t, x)).hasFDerivAt.comp x hv
  have H : fderiv ℝ (fun y => u (t, y)) x = (fderiv ℝ u (t, x)).comp L := HH.fderiv
  simp [coordinateDerivative, shDir, H, L]

private lemma shDir_cone {u : ℝ × E → ℝ}
    (hs : ∀ t x, 1 + |t| < ‖x‖ → u (t, x) = 0) (v : ℝ × E)
    (t : ℝ) (x : E) (hx : 1 + |t| < ‖x‖) : shDir v u (t, x) = 0 := by
  have hopen : IsOpen {p : ℝ × E | 1 + |p.1| < ‖p.2‖} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hmem : ∀ᶠ p : ℝ × E in 𝓝 (t, x), 1 + |p.1| < ‖p.2‖ := hopen.mem_nhds
    (show (t, x) ∈ {p : ℝ × E | 1 + |p.1| < ‖p.2‖} from hx)
  have hev : u =ᶠ[𝓝 (t, x)] 0 := hmem.mono fun p hp => hs p.1 p.2 hp
  simp [shDir, hev.fderiv_eq (𝕜 := ℝ)]

private lemma slice_memLp {u : ℝ × E → ℝ} (hu : Continuous u)
    (hs : ∀ t x, 1 + |t| < ‖x‖ → u (t, x) = 0) (t : ℝ) :
    MemLp (fun x => u (t, x)) 2 volume := by
  apply (hu.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) (1 + |t|))
  intro x hx
  exact hs t x (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h))

private lemma norm_sq_toLp {f : E → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 := by
  have hh := real_inner_self_eq_norm_sq (hf.toLp f)
  rw [MeasureTheory.L2.inner_def] at hh
  rw [← hh]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  change (hf.toLp f : E → ℝ) x * (hf.toLp f : E → ℝ) x = f x ^ 2
  rw [hx, pow_two]

private lemma slice_Lp_continuous {u : ℝ × E → ℝ} (hu : Continuous u)
    (hs : ∀ t x, 1 + |t| < ‖x‖ → u (t, x) = 0) :
    Continuous (fun t => (slice_memLp hu hs t).toLp (fun x => u (t, x))) := by
  let H := fun (t : ℝ) => (slice_memLp hu hs t).toLp (fun x => u (t, x))
  change Continuous H
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let R : ℝ := 2 + |t|
  let K : Set E := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  let I := Metric.closedBall t 1
  have hI : IsCompact I := isCompact_closedBall _ _
  have hit : t ∈ I := Metric.mem_closedBall_self zero_le_one
  obtain ⟨M, hM⟩ := (hI.prod hK).exists_bound_of_continuousOn hu.continuousOn
  have hdom (s : ℝ) (hs' : s ∈ I) (x : E) :
      ‖(u (s, x) - u (t, x)) ^ 2‖ ≤ K.indicator (fun _ => (2 * M) ^ 2) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
      rw [← sq_abs (u (s, x) - u (t, x))]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      calc
        |u (s, x) - u (t, x)| ≤ |u (s, x)| + |u (t, x)| := abs_sub _ _
        _ ≤ 2 * M := by
          have hsa : |u (s, x)| ≤ M := hM (s, x) ⟨hs', hx⟩
          have hta : |u (t, x)| ≤ M := hM (t, x) ⟨hit, hx⟩
          linarith
    · have hRx : R < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)
      have hst : |s| ≤ 1 + |t| := by
        calc
          |s| = |(s - t) + t| := by rw [sub_add_cancel]
          _ ≤ |s - t| + |t| := abs_add_le _ _
          _ ≤ 1 + |t| := by
            exact add_le_add (show |s - t| ≤ 1 by simpa [I, Real.dist_eq] using hs') le_rfl
      rw [hs s x (by dsimp [R] at hRx; linarith), hs t x (by dsimp [R] at hRx; linarith),
        indicator_of_notMem hx]
      simp
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := 𝓝 t) (F := fun s x => (u (s, x) - u (t, x)) ^ 2) (f := fun _ => 0)
    (K.indicator (fun _ => (2 * M) ^ 2))
    (Eventually.of_forall fun s => (((hu.comp (continuous_const.prodMk continuous_id)).sub
      (hu.comp (continuous_const.prodMk continuous_id))).pow 2).aestronglyMeasurable)
    ((show ∀ᶠ s in 𝓝 t, s ∈ I from Metric.closedBall_mem_nhds t one_pos).mono fun s hsi => Eventually.of_forall (hdom s hsi))
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet)
    (Eventually.of_forall fun x => by
      have hh : Continuous (fun s : ℝ => (u (s, x) - u (t, x)) ^ 2) := by fun_prop
      simpa using (hh.continuousAt (x := t)).tendsto)
  have hnorm (s : ℝ) : ‖H s - H t‖ = Real.sqrt (∫ x, (u (s, x) - u (t, x)) ^ 2) := by
    have hh := norm_sq_toLp ((slice_memLp hu hs s).sub (slice_memLp hu hs t))
    rw [MemLp.toLp_sub] at hh
    change ‖H s - H t‖ ^ 2 = (∫ x, (u (s, x) - u (t, x)) ^ 2) at hh
    rw [← hh, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hnorm]
  have hD : Tendsto (fun s => ∫ x, (u (s, x) - u (t, x)) ^ 2) (𝓝 t) (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using hd
  have H := (Real.continuous_sqrt.tendsto 0).comp hD
  rw [Real.sqrt_zero] at H
  exact H

private lemma slice_Lp_continuous_of_eq {μ : Measure E} (hμ : μ = volume)
    {u : ℝ × E → ℝ} (hu : Continuous u)
    (hs : ∀ t x, 1 + |t| < ‖x‖ → u (t, x) = 0)
    (hf : ∀ t : ℝ, MemLp (fun x => u (t, x)) 2 μ) :
    Continuous (fun t => (hf t).toLp (fun x => u (t, x))) := by
  subst μ
  exact slice_Lp_continuous hu hs

private lemma pair_ipb {f φ : E → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : E) :
    (∫ x, f x * fderiv ℝ φ x v) = -(∫ x, fderiv ℝ f x v * φ x) := by
  have cf := ((ContinuousLinearMap.apply ℝ ℝ) v).continuous.comp (hf.continuous_fderiv (by simp))
  have cφ := ((ContinuousLinearMap.apply ℝ ℝ) v).continuous.comp (hφ.continuous_fderiv (by simp))
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (cf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul cφ).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left
  · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hφ.differentiable (by simp) x

private lemma pair_laplace {f φ : E → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ x, laplace f x * φ x) = ∫ x, f x * laplace φ x := by
  have hcd (i : Fin 6) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (coordinateDerivative i g) :=
    ((ContinuousLinearMap.apply ℝ ℝ) (PiLp.single 2 i 1 : E)).contDiff.comp
      (hg.fderiv_right (by simp))
  simp only [laplace, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    have H₁ := pair_ipb (hcd i hf) hφ hc (PiLp.single 2 i 1)
    have H₂ := pair_ipb hf (hcd i hφ) (hc.fderiv_apply ℝ (PiLp.single 2 i 1)) (PiLp.single 2 i 1)
    change (∫ x, coordinateDerivative i f x * coordinateDerivative i φ x) =
      -(∫ x, coordinateDerivative i (coordinateDerivative i f) x * φ x) at H₁
    change (∫ x, f x * coordinateDerivative i (coordinateDerivative i φ) x) =
      -(∫ x, coordinateDerivative i f x * coordinateDerivative i φ x) at H₂
    rw [H₁, neg_neg] at H₂
    exact H₂.symm
  · intro i _
    have hc' := (hc.fderiv_apply ℝ (PiLp.single 2 i 1)).fderiv_apply ℝ (PiLp.single 2 i 1)
    exact (hf.continuous.mul (hcd i (hcd i hφ)).continuous).integrable_of_hasCompactSupport hc'.mul_left
  · intro i _
    exact ((hcd i (hcd i hf)).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left


private lemma test_pair_time {u : ℝ × E → ℝ} (hu : ContDiff ℝ ∞ u)
    {φ : E → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, u (s, x) * φ x) (∫ x, timeD u (t, x) * φ x) t := by
  have hG : ContDiff ℝ 1 u := hu.of_le (by simp)
  have H := (average_hasFDerivAt hc φ hφ u hG t).hasDerivAt
  have hEq (F : E → ℝ) : (∫ x in tsupport φ, φ x • F x) = ∫ x, F x * φ x := by
    calc
      (∫ x in tsupport φ, φ x • F x) = ∫ x, φ x • F x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx]
      _ = _ := by simp only [smul_eq_mul, mul_comm]
  have hInt : IntegrableOn (fun y => φ y • firstFDeriv u (t, y)) (tsupport φ) := by
    apply ContinuousOn.integrableOn_compact hc
    have hD : Continuous (firstFDeriv u) :=
      ((ContinuousLinearMap.compL ℝ ℝ (ℝ × E) ℝ).flip
        (ContinuousLinearMap.inl ℝ ℝ E)).continuous.comp (hu.continuous_fderiv (by simp))
    exact (hφ.smul (hD.comp (continuous_const.prodMk continuous_id))).continuousOn
  have hev := ((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).integral_comp_comm hInt
  change HasDerivAt (average (tsupport φ) φ u) (average (tsupport φ) φ (firstFDeriv u) t 1) t at H
  change (∫ x in tsupport φ, φ x • timeD u (t, x)) =
    average (tsupport φ) φ (firstFDeriv u) t 1 at hev
  rw [← hev, hEq, show average (tsupport φ) φ u = (fun s => ∫ x, u (s, x) * φ x)
    from funext fun s => hEq (fun x => u (s, x))] at H
  exact H

private lemma test_pair_integrate {u : ℝ × E → ℝ} (hu : ContDiff ℝ ∞ u)
    {φ : E → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (t : ℝ) :
    (∫ x, (u (t, x) - u (0, x)) * φ x) = ∫ s in 0..t, (∫ x, timeD u (s, x) * φ x) := by
  have hcont : Continuous (fun s => ∫ x, timeD u (s, x) * φ x) :=
    continuous_iff_continuousAt.mpr fun s =>
      (test_pair_time (shDir_smooth hu _) hφ hc s).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => test_pair_time hu hφ hc s) (hcont.intervalIntegrable 0 t)]
  simp_rw [sub_mul]
  apply integral_sub
  · exact (((slice_smooth hu t).continuous).mul hφ).integrable_of_hasCompactSupport hc.mul_left
  · exact (((slice_smooth hu 0).continuous).mul hφ).integrable_of_hasCompactSupport hc.mul_left

private lemma smooth_wave_solution {u : ℝ × E → ℝ} {g : E → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hs : ∀ t x, 1 + |t| < ‖x‖ → u (t, x) = 0)
    (h0 : ∀ x, u (0, x) = 0) (h1 : ∀ x, timeD u (0, x) = g x)
    (hpde : ∀ t x, timeD (timeD u) (t, x) = laplace (fun y => u (t, y)) x) :
    Nonempty (WaveSolution 0 0 g (fun t x => u (t, x))) := by
  let v : ℝ × E → ℝ := timeD u
  let grad (i : Fin 6) := shDir (0, PiLp.single 2 i 1) u
  have hv : ContDiff ℝ ∞ v := shDir_smooth hu _
  have hgrad (i : Fin 6) : ContDiff ℝ ∞ (grad i) := shDir_smooth hu _
  have hsv := shDir_cone hs (1, 0)
  have hsgrad (i : Fin 6) := shDir_cone hs (0, PiLp.single 2 i 1)
  let H (t : ℝ) : SobolevOne univ (fun x => u (t, x)) :=
    { gradient := fun i x => grad i (t, x)
      memLp := by simpa only [Measure.restrict_univ] using slice_memLp hu.continuous hs t
      gradient_memLp := fun i => by
        simpa only [Measure.restrict_univ] using slice_memLp (hgrad i).continuous (hsgrad i) t
      gradient_weak := fun i φ hφ => by
        simp only [Measure.restrict_univ]
        have Hi := pair_ipb (slice_smooth hu t) hφ.1 hφ.2.1 (PiLp.single 2 i 1)
        change (∫ x, u (t, x) * coordinateDerivative i φ x) =
          -(∫ x, coordinateDerivative i (fun y => u (t, y)) x * φ x) at Hi
        simpa only [slice_space hu] using Hi }
  refine ⟨{
    velocity := fun t x => v (t, x)
    displacementH1 := H
    velocityL2 := slice_memLp hv.continuous hsv
    displacement_continuous := ?_
    gradient_continuous := ?_
    velocity_continuous := (slice_Lp_continuous hv.continuous hsv).continuousOn
    initial_displacement := Eventually.of_forall h0
    initial_velocity := Eventually.of_forall h1
    displacement_equation := fun φ hφ t _ => test_pair_integrate hu hφ.1.continuous hφ.2.1 t
    velocity_equation := ?_ }⟩
  · exact (slice_Lp_continuous_of_eq (Measure.restrict_univ) hu.continuous hs
      (fun t => (H t).memLp)).continuousOn
  · intro i
    exact (slice_Lp_continuous_of_eq (Measure.restrict_univ) (hgrad i).continuous (hsgrad i)
      (fun t => (H t).gradient_memLp i)).continuousOn
  · intro φ hφ t _
    rw [test_pair_integrate hv hφ.1.continuous hφ.2.1 t, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [v, hpde, schrodingerPairing, Pi.zero_apply, zero_mul, add_zero, mul_neg,
      integral_neg, neg_neg]
    exact pair_laplace (slice_smooth hu s) hφ.1 hφ.2.1


private noncomputable def spaceD (i : Fin 6) := shDir ((0 : ℝ), (PiLp.single 2 i 1 : E))

private noncomputable def spaceLap (a : ℝ × E → ℝ) (p : ℝ × E) :=
  ∑ i : Fin 6, spaceD i (spaceD i a) p

private lemma spaceLap_slice {a : ℝ × E → ℝ} (ha : ContDiff ℝ ∞ a) (t : ℝ) (x : E) :
    spaceLap a (t, x) = laplace (fun y => a (t, y)) x := by
  unfold spaceLap laplace
  apply Finset.sum_congr rfl
  intro i _
  rw [slice_space ha, slice_space (shDir_smooth ha _)]
  rfl

private lemma shDir_add {a b : ℝ × E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (v p : ℝ × E) :
    shDir v (fun q => a q + b q) p = shDir v a p + shDir v b p := by
  change fderiv ℝ (a + b) p v = _
  rw [fderiv_add (ha.differentiable (by simp) p) (hb.differentiable (by simp) p)]
  rfl

private lemma shDir_mul {a b : ℝ × E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (v p : ℝ × E) :
    shDir v (fun q => a q * b q) p = shDir v a p * b p + a p * shDir v b p := by
  change fderiv ℝ (a * b) p v = _
  rw [fderiv_mul (ha.differentiable (by simp) p) (hb.differentiable (by simp) p)]
  simp [shDir, add_comm, mul_comm]

private lemma shDir_const (v p : ℝ × E) (c : ℝ) : shDir v (fun _ => c) p = 0 := by
  simp [shDir]

private lemma shDir_fst (v p : ℝ × E) : shDir v Prod.fst p = v.1 := by
  have h := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := p)
  change fderiv ℝ (⇑(ContinuousLinearMap.fst ℝ ℝ E)) p v = v.1
  rw [h.fderiv]
  rfl

private lemma shDir_swap {a : ℝ × E → ℝ} (ha : ContDiff ℝ ∞ a) (v w p : ℝ × E) :
    shDir v (shDir w a) p = shDir w (shDir v a) p := by
  have H (v w : ℝ × E) :
      shDir v (shDir w a) p = fderiv ℝ (fderiv ℝ a) p v w := by
    have hA : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
    have h := (((ContinuousLinearMap.apply ℝ ℝ) w).hasFDerivAt (x := fderiv ℝ a p)).comp p
      ((hA.differentiable (by simp) p).hasFDerivAt)
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ) w ∘ fderiv ℝ a) p v = _
    rw [h.fderiv]
    rfl
  rw [H, H]
  have h₂ : ContDiffAt ℝ 2 a p := (ha.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))).contDiffAt
  exact h₂.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) v w

private lemma spaceLap_smooth {a : ℝ × E → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (spaceLap a) := by
  unfold spaceLap
  exact ContDiff.sum (fun i _ => shDir_smooth (shDir_smooth ha _) _)

private lemma timeD_spaceLap {a : ℝ × E → ℝ} (ha : ContDiff ℝ ∞ a) (p : ℝ × E) :
    timeD (spaceLap a) p = spaceLap (timeD a) p := by
  rcases p with ⟨t, x⟩
  have H := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 6)))
    (fun i _ => slice_time (shDir_smooth (shDir_smooth ha _) _) t x
      (u := spaceD i (spaceD i a)))
  have he := (slice_time (spaceLap_smooth ha) t x).unique H
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  change shDir (1, 0) (shDir (0, PiLp.single 2 i 1) (shDir (0, PiLp.single 2 i 1) a)) (t, x) = _
  rw [shDir_swap (shDir_smooth ha _)]
  apply congrArg (fun f => shDir (0, PiLp.single 2 i 1) f (t, x))
  exact funext fun p => shDir_swap ha _ _ p

private noncomputable def waveStep (k : ℕ) (a : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  ((k : ℝ) + 2) * a p + p.1 * timeD a p

private lemma waveStep_smooth (k : ℕ) {a : ℝ × E → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (waveStep k a) :=
  (contDiff_const.mul ha).add (contDiff_fst.mul (shDir_smooth ha _))

private lemma waveStep_support (k : ℕ) {a : ℝ × E → ℝ}
    (hs : ∀ t x, 1 + |t| < ‖x‖ → a (t, x) = 0) :
    ∀ t x, 1 + |t| < ‖x‖ → waveStep k a (t, x) = 0 := by
  intro t x h
  simp [waveStep, timeD, hs t x h, shDir_cone hs (1, 0) t x h]

private lemma spaceLap_step (k : ℕ) {a : ℝ × E → ℝ} (ha : ContDiff ℝ ∞ a) (p : ℝ × E) :
    spaceLap (waveStep k a) p = ((k : ℝ) + 2) * spaceLap a p + p.1 * spaceLap (timeD a) p := by
  have H (v : ℝ × E) (hv : v.1 = 0) (f g : ℝ × E → ℝ)
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      shDir v (fun q => ((k : ℝ) + 2) * f q + q.1 * g q) =
        fun q => ((k : ℝ) + 2) * shDir v f q + q.1 * shDir v g q := by
    funext q
    rw [shDir_add (contDiff_const.mul hf) (contDiff_fst.mul hg),
      shDir_mul contDiff_const hf, shDir_mul contDiff_fst hg, shDir_fst, hv, shDir_const]
    ring
  unfold spaceLap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold spaceD waveStep
  rw [H (0, PiLp.single 2 i 1) rfl a (timeD a) ha (shDir_smooth ha _),
    congrFun (H (0, PiLp.single 2 i 1) rfl
      (shDir (0, PiLp.single 2 i 1) a) (shDir (0, PiLp.single 2 i 1) (timeD a))
      (shDir_smooth ha _) (shDir_smooth (shDir_smooth ha (1, 0)) _)) p]

-- Each time step lowers the coefficient of the Euler–Poisson–Darboux equation by two.
private lemma waveStep_epd (k : ℕ) {a : ℝ × E → ℝ} (ha : ContDiff ℝ ∞ a)
    (he : ∀ p, p.1 * timeD (timeD a) p + ((k : ℝ) + 3) * timeD a p = p.1 * spaceLap a p) :
    ∀ p, p.1 * timeD (timeD (waveStep k a)) p + ((k : ℝ) + 1) * timeD (waveStep k a) p =
      p.1 * spaceLap (waveStep k a) p := by
  have hd : timeD (waveStep k a) = fun p => p.1 * spaceLap a p := by
    funext p
    change shDir (1, 0) (fun q => ((k : ℝ) + 2) * a q + q.1 * timeD a q) p = _
    have ht : ContDiff ℝ ∞ (timeD a) := shDir_smooth ha _
    rw [shDir_add (contDiff_const.mul ha) (contDiff_fst.mul ht),
      shDir_mul contDiff_const ha, shDir_mul contDiff_fst ht,
      shDir_const, shDir_fst]
    have H := he p
    unfold timeD at H ⊢
    norm_num at ⊢
    linear_combination H
  intro p
  rw [hd, spaceLap_step k ha]
  unfold timeD at ⊢
  rw [shDir_mul contDiff_fst (spaceLap_smooth ha), shDir_fst,
    show shDir (1, 0) (spaceLap a) p = spaceLap (timeD a) p from timeD_spaceLap ha p]
  unfold timeD
  ring

private lemma waveStep_interior (k : ℕ) {a : ℝ × E → ℝ} (ha : ContDiff ℝ ∞ a)
    {g : E → ℝ} (hg : Continuous g) {c r : ℝ}
    (h : ∀ t : ℝ, 2 < t → ∀ x ∈ B, t ^ (k + 2) * a (t, x) = c * powerIntegral g r t x) :
    ∀ t : ℝ, 2 < t → ∀ x ∈ B,
      t ^ k * waveStep k a (t, x) = (c * (2 * r)) * powerIntegral g (r - 1) t x := by
  intro t ht x hx
  have hL := ((hasDerivAt_id t).pow (k + 2)).mul (slice_time ha t x)
  have hR := (powerIntegral_deriv hg r ht hx).const_mul c
  have hev : (fun s => c * powerIntegral g r s x) =ᶠ[𝓝 t]
      (fun s => s ^ (k + 2) * a (s, x)) :=
    (eventually_gt_nhds ht).mono fun s hs => (h s hs x hx).symm
  have H := hL.unique (hR.congr_of_eventuallyEq hev.symm)
  have ht0 : t ≠ 0 := by linarith
  apply mul_left_cancel₀ ht0
  simp only [waveStep, id_eq, Pi.pow_apply, Nat.cast_add, Nat.cast_ofNat, show k + 2 - 1 = k + 1 by omega,
    pow_succ t (k + 1), pow_succ t k, mul_one] at H ⊢
  linear_combination H

private lemma shDir_average {w : E → ℝ} (hw : Continuous w)
    {G : (ℝ × E) × E → ℝ} (hG : ContDiff ℝ ∞ G) (v p : ℝ × E) :
    shDir v (average K w G) p =
      ∫ y in K, w y * fderiv ℝ G (p, y) (v, 0) := by
  have H := (average_hasFDerivAt (isCompact_closedBall (0 : E) 1) w hw G
    (hG.of_le (by simp)) p).fderiv
  unfold shDir
  rw [H]
  have hD : Continuous (firstFDeriv G) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × E) ((ℝ × E) × E) ℝ).flip
      (ContinuousLinearMap.inl ℝ (ℝ × E) E)).continuous.comp (hG.continuous_fderiv (by simp))
  have hI : IntegrableOn (fun y => w y • firstFDeriv G (p, y)) K :=
    ((hw.smul (hD.comp (continuous_const.prodMk continuous_id))).continuousOn).integrableOn_compact
      (isCompact_closedBall 0 1)
  simpa only [average, firstFDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    _root_.smul_apply, smul_eq_mul] using ContinuousLinearMap.integral_apply hI v

private noncomputable def eBasis := EuclideanSpace.basisFun (Fin 6) ℝ

private lemma eBasis_single (i : Fin 6) : eBasis i = (PiLp.single 2 i 1 : E) := by
  simp [eBasis, EuclideanSpace.basisFun_apply]

private noncomputable def weightHalf (y : E) : ℝ := (1 - ‖y‖ ^ 2) ^ (1 / 2 : ℝ)

private lemma weightHalf_factor (y : E) :
    (1 - ‖y‖ ^ 2) * weightHalf y = waveWeight y := by
  unfold weightHalf waveWeight
  by_cases hy : 0 ≤ 1 - ‖y‖ ^ 2
  · calc
      (1 - ‖y‖ ^ 2) * (1 - ‖y‖ ^ 2) ^ (1 / 2 : ℝ) =
          (1 - ‖y‖ ^ 2) ^ (1 : ℝ) * (1 - ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by simp
      _ = _ := by
        rw [← Real.rpow_add' hy (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
        norm_num
  · have hneg : 1 - ‖y‖ ^ 2 < 0 := lt_of_not_ge hy
    rw [Real.rpow_def_of_neg hneg, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
      Real.cos_pi_div_two, mul_zero, mul_zero, ← waveWeight]
    exact (waveWeight_zero (y := y) (fun h => hy (by
      nlinarith [mem_closedBall_zero_iff.mp h, norm_nonneg y]))).symm

private lemma waveWeight_fderiv (y v : E) :
    fderiv ℝ waveWeight y v = -3 * (inner ℝ y v) * weightHalf y := by
  have H₀ := (hasFDerivAt_id (𝕜 := ℝ) y).norm_sq
  have H₁ := (H₀.const_sub 1)
  have H₂ := (Real.hasDerivAt_rpow_const (x := 1 - ‖y‖ ^ 2) (p := 3 / 2)
    (Or.inr (by norm_num))).comp_hasFDerivAt y H₁
  have H : HasFDerivAt waveWeight _ y := H₂
  rw [H.fderiv]
  simp [weightHalf, innerSL_apply_apply]
  ring_nf

private lemma weight_ipb {F G : E → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport F) (v : E) :
    (∫ y, F y * fderiv ℝ G y v) = -(∫ y, fderiv ℝ F y v * G y) := by
  have hF' := ((ContinuousLinearMap.apply ℝ ℝ) v).continuous.comp (hF.continuous_fderiv one_ne_zero)
  have hG' := ((ContinuousLinearMap.apply ℝ ℝ) v).continuous.comp (hG.continuous_fderiv one_ne_zero)
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hF'.mul hG.continuous).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_right
  · exact (hF.continuous.mul hG').integrable_of_hasCompactSupport hc.mul_right
  · exact (hF.continuous.mul hG.continuous).integrable_of_hasCompactSupport hc.mul_right
  · exact fun y _ => hF.differentiable one_ne_zero y
  · exact fun y _ => hG.differentiable one_ne_zero y


private noncomputable def waveArg (q : (ℝ × E) × E) : E := q.1.2 + q.1.1 • q.2

private lemma waveArg_fderiv (q : (ℝ × E) × E) (v : ℝ × E) (w : E) :
    fderiv ℝ waveArg q (v, w) = v.2 + v.1 • q.2 + q.1.1 • w := by
  have h₀ := (ContinuousLinearMap.fst ℝ (ℝ × E) E).hasFDerivAt (x := q)
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := q.1)
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt (x := q.1)
  have h₃ := (ContinuousLinearMap.snd ℝ (ℝ × E) E).hasFDerivAt (x := q)
  have h := (h₂.comp q h₀).add ((h₁.comp q h₀).smul h₃)
  change HasFDerivAt waveArg _ q at h
  rw [h.fderiv]
  simp [add_assoc, add_comm, add_left_comm]

private lemma waveArgContDiff : ContDiff ℝ ∞ waveArg := by
  unfold waveArg
  fun_prop

private lemma shDir_waveAverage {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (v p : ℝ × E) :
    shDir v (waveAverage g) p =
      ∫ y in K, waveWeight y * fderiv ℝ g (waveArg (p, y)) (v.2 + v.1 • y) := by
  change shDir v (average K waveWeight (g ∘ waveArg)) p = _
  rw [shDir_average waveWeight_contDiff.continuous (hg.comp waveArgContDiff)]
  congr 1
  funext y
  rw [fderiv_comp (p, y) (hg.differentiable (by simp) _) (waveArgContDiff.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply, waveArg_fderiv, smul_zero, add_zero]

private lemma second_shDir_waveAverage {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (v w p : ℝ × E) :
    shDir v (shDir w (waveAverage g)) p =
      ∫ y in K, waveWeight y *
        fderiv ℝ (fderiv ℝ g) (waveArg (p, y)) (v.2 + v.1 • y) (w.2 + w.1 • y) := by
  let F (q : (ℝ × E) × E) := fderiv ℝ g (waveArg q) (w.2 + w.1 • q.2)
  have hdg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have ht : ContDiff ℝ ∞ (fun q : (ℝ × E) × E => w.2 + w.1 • q.2) := by fun_prop
  have hF : ContDiff ℝ ∞ F := (hdg.comp waveArgContDiff).clm_apply ht
  have he : shDir w (waveAverage g) = average K waveWeight F := by
    funext q
    exact shDir_waveAverage hg w q
  rw [he, shDir_average waveWeight_contDiff.continuous hF]
  congr 1
  funext y
  have H (q : (ℝ × E) × E) :=
    ((hdg.differentiable (by simp) (waveArg q)).hasFDerivAt.comp q
      ((waveArgContDiff.differentiable (by simp) q).hasFDerivAt)).clm_apply
      (((ContinuousLinearMap.snd ℝ (ℝ × E) E).hasFDerivAt (x := q)).const_smul w.1
        |>.const_add w.2)
  have H' : HasFDerivAt F _ (p, y) := H (p, y)
  rw [H'.fderiv]
  change waveWeight y *
    (fderiv ℝ g (waveArg (p, y)) (w.1 • (0 : E)) +
      fderiv ℝ (fderiv ℝ g) (waveArg (p, y))
        (fderiv ℝ waveArg (p, y) (v, 0)) (w.2 + w.1 • y)) = _
  simp only [waveArg_fderiv, smul_zero, add_zero, map_zero, zero_add]


private noncomputable def basisCoord (i : Fin 6) : E →L[ℝ] ℝ :=
  innerSL ℝ (eBasis i)

private lemma basis_contract (L : E →L[ℝ] ℝ) (y : E) :
    ∑ i : Fin 6, basisCoord i y * L (eBasis i) = L y := by
  have H := congrArg L (eBasis.sum_repr' y)
  simpa only [_root_.map_sum, map_smul, smul_eq_mul, basisCoord, innerSL_apply_apply] using H

private lemma basis_sq_sum (y : E) :
    ∑ i : Fin 6, basisCoord i y * basisCoord i y = ‖y‖ ^ 2 := by
  have H := eBasis.sum_inner_mul_inner y y
  rw [real_inner_self_eq_norm_sq] at H
  simpa only [basisCoord, innerSL_apply_apply,
    show ∀ i : Fin 6, inner ℝ y (eBasis i) = inner ℝ (eBasis i) y from
      fun i => real_inner_comm _ _] using H

-- The field uses the matrix I minus y tensor y to combine the radial weight and the Hessian.
private noncomputable def weightedField (F : E → E →L[ℝ] ℝ) (i : Fin 6) (y : E) : ℝ :=
  waveWeight y * (F y (eBasis i) - basisCoord i y * F y y)

private lemma weightedField_contDiff {F : E → E →L[ℝ] ℝ} (hF : ContDiff ℝ 1 F) (i : Fin 6) :
    ContDiff ℝ 1 (weightedField F i) :=
  waveWeight_contDiff.mul <|
    (hF.clm_apply contDiff_const).sub ((basisCoord i).contDiff.mul (hF.clm_apply contDiff_id))

private lemma weightedField_compact (F : E → E →L[ℝ] ℝ) (i : Fin 6) :
    HasCompactSupport (weightedField F i) := by
  apply (isCompact_closedBall (0 : E) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  by_contra h
  exact hy (by simp [weightedField, waveWeight_zero h])

private lemma weightedField_fderiv {F : E → E →L[ℝ] ℝ} (hF : ContDiff ℝ 1 F)
    (y : E) (i : Fin 6) :
    fderiv ℝ (weightedField F i) y (eBasis i) =
      -3 * weightHalf y * (basisCoord i y * (F y (eBasis i) - basisCoord i y * F y y)) +
      waveWeight y *
        (fderiv ℝ F y (eBasis i) (eBasis i) -
          (F y y + basisCoord i y * (fderiv ℝ F y (eBasis i) y + F y (eBasis i)))) := by
  have h := (hF.differentiable one_ne_zero y).hasFDerivAt
  have h₁ := h.clm_apply (hasFDerivAt_const (eBasis i) y)
  have h₂ := h.clm_apply (hasFDerivAt_id (𝕜 := ℝ) y)
  have h₃ := (basisCoord i).hasFDerivAt (x := y)
  have H := (waveWeight_contDiff.differentiable one_ne_zero y).hasFDerivAt.mul (h₁.sub (h₃.mul h₂))
  change HasFDerivAt (weightedField F i) _ y at H
  have hic : basisCoord i (eBasis i) = 1 := eBasis.inner_eq_one i
  have hiy : inner ℝ y (eBasis i) = basisCoord i y := real_inner_comm _ _
  rw [H.fderiv]
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq, _root_.add_apply,
    _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, ContinuousLinearMap.flip_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, zero_add, hic, waveWeight_fderiv, hiy]
  ring

private lemma weightedField_div {F : E → E →L[ℝ] ℝ} (hF : ContDiff ℝ 1 F) (y : E) :
    (∑ i : Fin 6, fderiv ℝ (weightedField F i) y (eBasis i)) =
      waveWeight y * ((∑ i : Fin 6, fderiv ℝ F y (eBasis i) (eBasis i)) -
        fderiv ℝ F y y y - 10 * F y y) := by
  have h₁ : (∑ i : Fin 6, basisCoord i y * (F y (eBasis i) - basisCoord i y * F y y)) =
      (1 - ‖y‖ ^ 2) * F y y := by
    simp_rw [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul,
      basis_contract, basis_sq_sum, sub_mul, one_mul]
  have h₂ : (∑ i : Fin 6, basisCoord i y * fderiv ℝ F y (eBasis i) y) = fderiv ℝ F y y y :=
    basis_contract (((ContinuousLinearMap.apply ℝ ℝ) y).comp (fderiv ℝ F y)) y
  simp_rw [weightedField_fderiv hF, Finset.sum_add_distrib, ← Finset.mul_sum, h₁]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [mul_add, Finset.sum_add_distrib, h₂, basis_contract, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = -3 * ((1 - ‖y‖ ^ 2) * weightHalf y) * F y y + waveWeight y *
          ((∑ i : Fin 6, fderiv ℝ F y (eBasis i) (eBasis i)) -
            (6 * F y y + (fderiv ℝ F y y y + F y y))) := by ring
    _ = _ := by rw [weightHalf_factor]; ring

private lemma weightedField_integral {F : E → E →L[ℝ] ℝ} (hF : ContDiff ℝ 1 F) :
    (∫ y in K, waveWeight y * ((∑ i : Fin 6, fderiv ℝ F y (eBasis i) (eBasis i)) -
      fderiv ℝ F y y y - 10 * F y y)) = 0 := by
  simp_rw [← weightedField_div hF]
  have hD (i : Fin 6) : Continuous (fun y => fderiv ℝ (weightedField F i) y (eBasis i)) :=
    ((ContinuousLinearMap.apply ℝ ℝ) (eBasis i)).continuous.comp
      ((weightedField_contDiff hF i).continuous_fderiv one_ne_zero)
  rw [integral_finsetSum Finset.univ (fun i _ => (hD i).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 1))]
  apply Finset.sum_eq_zero
  intro i _
  have hzero (y : E) (hy : y ∉ K) : fderiv ℝ (weightedField F i) y (eBasis i) = 0 := by
    have he : weightedField F i =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      simp [weightedField, waveWeight_zero hz]
    simp [he.fderiv_eq (𝕜 := ℝ)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have H := weight_ipb (weightedField_contDiff hF i) (contDiff_const (c := (1 : ℝ)))
    (weightedField_compact F i) (eBasis i)
  simpa using H.symm


private lemma waveAverage_epd {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (p : ℝ × E) :
    p.1 * timeD (timeD (waveAverage g)) p + 10 * timeD (waveAverage g) p =
      p.1 * spaceLap (waveAverage g) p := by
  let z (y : E) := waveArg (p, y)
  let D (y : E) := fderiv ℝ g (z y)
  let H (y : E) := fderiv ℝ (fderiv ℝ g) (z y)
  have hz : ContDiff ℝ ∞ z := waveArgContDiff.comp (contDiff_const.prodMk contDiff_id)
  have hdg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hD : ContDiff ℝ ∞ D := hdg.comp hz
  have hddg : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := hdg.fderiv_right (by simp)
  have hH : Continuous H := hddg.continuous.comp hz.continuous
  have hDY (y v : E) : fderiv ℝ D y v = p.1 • H y v := by
    have hz' := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul p.1).const_add p.2
    have hh := ((hdg.differentiable (by simp) (z y)).hasFDerivAt.comp y hz')
    change HasFDerivAt D _ y at hh
    rw [hh.fderiv]
    simp [H]
  let m (y : E) := waveWeight y * D y y
  let a (y : E) := waveWeight y * H y y y
  let b (i : Fin 6) (y : E) := waveWeight y * H y (eBasis i) (eBasis i)
  let L (y : E) := ∑ i : Fin 6, b i y
  have hw := waveWeight_contDiff.continuous
  have hm : IntegrableOn m K :=
    (hw.mul (hD.continuous.clm_apply continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have ha : IntegrableOn a K :=
    (hw.mul ((hH.clm_apply continuous_id).clm_apply continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hb (i : Fin 6) : IntegrableOn (b i) K :=
    (hw.mul ((hH.clm_apply continuous_const).clm_apply continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hL : IntegrableOn L K := integrable_finsetSum Finset.univ fun i _ => hb i
  have hdt : timeD (waveAverage g) p = ∫ y in K, m y := by
    rw [timeD, shDir_waveAverage hg]
    simp [m, D, z]
  have hdtt : timeD (timeD (waveAverage g)) p = ∫ y in K, a y := by
    rw [timeD, second_shDir_waveAverage hg]
    simp [a, H, z]
  have hLap : spaceLap (waveAverage g) p = ∫ y in K, L y := by
    rw [integral_finsetSum Finset.univ (fun i _ => hb i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [spaceD, second_shDir_waveAverage hg]
    simp [b, H, z, eBasis_single]
  have hzero : (∫ y in K, p.1 * L y - p.1 * a y - 10 * m y) = 0 := by
    rw [← weightedField_integral (hD.of_le (by simp))]
    apply integral_congr_ae
    filter_upwards with y
    simp_rw [hDY, _root_.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    unfold L a b m
    rw [← Finset.mul_sum]
    ring
  have hbalance := integral_sub' ((hL.const_mul p.1).sub (ha.const_mul p.1)) (hm.const_mul 10)
  rw [integral_sub' (hL.const_mul p.1) (ha.const_mul p.1)] at hbalance
  simp only [Pi.sub_apply, integral_const_mul, hzero] at hbalance
  rw [hdt, hdtt, hLap]
  linear_combination hbalance

private noncomputable def interiorKernel (t : ℝ) (x y : E) : ℝ :=
  (t ^ 2 - ‖x - y‖ ^ 2) ^ (5 / 2 : ℝ)

private lemma free_wave_interior (g : E → ℝ) (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ K) :
    ∃ (A : ℝ) (u : ℝ → E → ℝ), 0 < A ∧ Nonempty (WaveSolution 0 0 g u) ∧
      ∀ t : ℝ, 2 < t → ∀ x ∈ B,
        u t x = A * ∫ y in K, g y / interiorKernel t x y := by
  let a := waveAverage g
  let b := waveStep 7 a
  let c := waveStep 5 b
  let d := waveStep 3 c
  let e := waveStep 1 d
  have ha : ContDiff ℝ ∞ a := waveAverage_smooth hg
  have hb : ContDiff ℝ ∞ b := waveStep_smooth 7 ha
  have hc : ContDiff ℝ ∞ c := waveStep_smooth 5 hb
  have hd : ContDiff ℝ ∞ d := waveStep_smooth 3 hc
  have he' : ContDiff ℝ ∞ e := waveStep_smooth 1 hd
  have H := waveStep_epd 7 ha (by rintro ⟨t, x⟩; norm_num [a]; exact waveAverage_epd hg (t, x))
  have H := waveStep_epd 5 hb (by norm_num [b] at H ⊢; exact H)
  have H := waveStep_epd 3 hc (by norm_num [c] at H ⊢; exact H)
  have H := waveStep_epd 1 hd (by norm_num [d] at H ⊢; exact H)
  have He (p : ℝ × E) : p.1 * timeD (timeD e) p + 2 * timeD e p = p.1 * spaceLap e p := by
    rcases p with ⟨t, x⟩; norm_num [e] at H ⊢; exact H t x
  have hs' : ∀ t x, 1 + |t| < ‖x‖ → a (t, x) = 0 := fun _ _ => waveAverage_zero hs
  have hes := waveStep_support 1 (waveStep_support 3 (waveStep_support 5 (waveStep_support 7 hs')))
  let M := 945 * ∫ y in K, waveWeight y
  have hM : 0 < M := mul_pos (by norm_num) waveWeight_integral_pos
  let u : ℝ × E → ℝ := fun p => M⁻¹ * (p.1 * e p)
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul (contDiff_fst.mul he')
  have htD (p : ℝ × E) : timeD u p = M⁻¹ * (e p + p.1 * timeD e p) := by
    unfold timeD u
    rw [shDir_mul contDiff_const (contDiff_fst.mul he'), shDir_mul contDiff_fst he',
      shDir_const, shDir_fst]
    ring
  refine ⟨M⁻¹ * 9, fun t x => u (t, x), mul_pos (inv_pos.mpr hM) (by norm_num), ?_, ?_⟩
  · apply smooth_wave_solution hu (fun t x hx => by
    change M⁻¹ * (t * e (t, x)) = 0
    rw [show e (t, x) = 0 from hes t x hx, mul_zero, mul_zero]) (fun x => by simp [u])
    · intro x
      rw [htD]
      simp only [zero_mul, add_zero]
      have he0 : e (0, x) = M * g x := by
        simp only [e, d, c, b, a, waveStep, zero_mul, add_zero, waveAverage_initial, M]
        ring
      rw [he0, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
    · intro t x
      rw [← spaceLap_slice hu]
      have he1 : ContDiff ℝ ∞ (timeD e) := shDir_smooth he' _
      have hf : timeD u = fun p => M⁻¹ * (e p + p.1 * timeD e p) := funext htD
      rw [hf]
      change shDir (1, 0) (fun p => M⁻¹ * (e p + p.1 * timeD e p)) (t, x) = _
      rw [shDir_mul contDiff_const (he'.add (contDiff_fst.mul he1)),
        shDir_add he' (contDiff_fst.mul he1), shDir_mul contDiff_fst he1,
        shDir_const, shDir_fst]
      have Hel := He (t, x)
      unfold timeD at Hel ⊢
      have hd (i : Fin 6) (f : ℝ × E → ℝ) (hf : ContDiff ℝ ∞ f) :
          spaceD i (fun p => M⁻¹ * (p.1 * f p)) =
            fun p => M⁻¹ * (p.1 * spaceD i f p) := by
        funext p
        unfold spaceD
        rw [shDir_mul contDiff_const (contDiff_fst.mul hf), shDir_mul contDiff_fst hf,
          shDir_fst, shDir_const]
        simp
      have hSL : spaceLap u (t, x) = M⁻¹ * (t * spaceLap e (t, x)) := by
        unfold spaceLap u
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hd i e he', congrFun (hd i (spaceD i e) (shDir_smooth he' _)) (t, x)]
      rw [hSL]
      linear_combination M⁻¹ * Hel
  · have h0 : ∀ t : ℝ, 2 < t → ∀ x ∈ B, t ^ (7 + 2) * a (t, x) =
        1 * powerIntegral g (3 / 2) t x := by
      intro t ht x hx
      simpa using waveAverage_interior hs ht hx
    have h1 := waveStep_interior 7 ha hg.continuous h0
    have h2 := waveStep_interior 5 hb hg.continuous (by simpa [b] using h1)
    have h3 := waveStep_interior 3 hc hg.continuous (by simpa [c] using h2)
    have h4 := waveStep_interior 1 hd hg.continuous (by simpa [d] using h3)
    intro t ht x hx
    have hlast : t * e (t, x) = 9 * powerIntegral g (-5 / 2) t x := by
      norm_num [e] at h4 ⊢
      exact h4 t ht x (mem_ball_zero_iff.mp hx)
    change M⁻¹ * (t * e (t, x)) = _
    rw [hlast, ← mul_assoc]
    simp only [interiorKernel]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := K) Metric.isClosed_closedBall.measurableSet]
      with y hy
    rw [show (-5 / 2 : ℝ) = -(5 / 2) by ring]
    rw [Real.rpow_neg (inner_base_pos ht hx hy).le]
    exact (div_eq_mul_inv (g y) _).symm

private lemma spectral_shell (c : ℝ) (g : Lp ℂ 2 (volume : Measure E))
    (h : TemperedDistribution.smulLeftCLM ℂ (fun x : E => ((‖x‖ ^ 2 - c : ℝ) : ℂ))
      (g : 𝓢'(E, ℂ)) = 0) :
    g = 0 := by
  let p := fun x : E => ((‖x‖ ^ 2 - c : ℝ) : ℂ)
  have hp : p.HasTemperateGrowth := by dsimp [p]; fun_prop
  have hcont : Continuous p := by dsimp [p]; fun_prop
  have hloc : LocallyIntegrable (fun x => p x * g x) volume :=
    (Lp.memLp g).locallyIntegrable (by norm_num) |>.continuous_mul hcont
  have hprod : ∀ᵐ x ∂volume, p x * g x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφ hc
    let ψ : 𝓢(E, ℂ) :=
      (hc.comp_left (g := Complex.ofRealCLM) (by simp)).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hφ)
    have H := congrArg (fun X : 𝓢'(E, ℂ) => X ψ) h
    simp only [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      ContinuousLinearMap.zero_apply] at H
    rw [← H]
    apply integral_congr_ae
    filter_upwards with x
    rw [SchwartzMap.smulLeftCLM_apply hp]
    change (φ x : ℂ) * (p x * g x) = (p x * (φ x : ℂ)) * g x
    ring
  have hs : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere 0 (Real.sqrt c) := by
    rw [ae_iff]
    simp only [not_not]
    change (volume : Measure E) (Metric.sphere 0 (Real.sqrt c)) = 0
    exact Measure.addHaar_sphere volume 0 (Real.sqrt c)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hprod, hs] with x hx hxs
  refine (mul_eq_zero.mp hx).resolve_left fun hp0 => hxs ?_
  have hsq : ‖x‖ ^ 2 = c := by exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hp0)
  rw [mem_sphere_zero_iff_norm, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma no_tempered_l2_eigen (energy : ℝ) (f : Lp ℂ 2 (volume : Measure E))
    (h : Δ (f : 𝓢'(E, ℂ)) = -(energy : ℂ) • (f : 𝓢'(E, ℂ))) :
    f = 0 := by
  let a : ℝ := (2 * Real.pi) ^ 2
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  let g : Lp ℂ 2 (volume : Measure E) := 𝓕 f
  let p := fun x : E => ((‖x‖ ^ 2 : ℝ) : ℂ)
  have hp : p.HasTemperateGrowth := by dsimp [p]; fun_prop
  have heq : -(a : ℂ) • TemperedDistribution.smulLeftCLM ℂ p (g : 𝓢'(E, ℂ)) =
      -(energy : ℂ) • (g : 𝓢'(E, ℂ)) := by
    have H := congrArg (fun X : 𝓢'(E, ℂ) => 𝓕 X) h
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM, ← Complex.coe_smul] at H
    simp only [TemperedDistribution.fourierMultiplierCLM_apply, fourier_smul,
      fourier_fourierInv_eq, Lp.fourier_toTemperedDistribution_eq] at H
    simpa only [a, p, g, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg] using H
  have hm := congrArg (fun X : 𝓢'(E, ℂ) => (-(a : ℂ))⁻¹ • X) heq
  simp only [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr haC), one_smul] at hm
  have hc : (-(a : ℂ))⁻¹ * -(energy : ℂ) = ((energy / a : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc] at hm
  have hs : TemperedDistribution.smulLeftCLM ℂ
      (fun x : E => ((‖x‖ ^ 2 - energy / a : ℝ) : ℂ)) (g : 𝓢'(E, ℂ)) = 0 := by
    simp_rw [Complex.ofReal_sub]
    change TemperedDistribution.smulLeftCLM ℂ (p - fun _ : E => ((energy / a : ℝ) : ℂ))
      (g : 𝓢'(E, ℂ)) = 0
    rw [TemperedDistribution.smulLeftCLM_sub hp (by fun_prop), ContinuousLinearMap.sub_apply,
      TemperedDistribution.smulLeftCLM_const, hm, sub_self]
  have hg := spectral_shell (energy / a) g hs
  have hf := congrArg (fun F : Lp ℂ 2 (volume : Measure E) => 𝓕⁻ F) hg
  simpa [g, fourierInv_fourier_eq] using hf

private lemma cd_coord {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (i : Fin 6) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x (PiLp.single 2 i 1)) :=
  ((ContinuousLinearMap.apply ℝ F) (PiLp.single 2 i 1 : E)).contDiff.comp
    (hf.fderiv_right (by simp))

private lemma coord_mul (i : Fin 6) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    coordinateDerivative i (f * g) =
      coordinateDerivative i f * g + f * coordinateDerivative i g := by
  funext x
  simp only [coordinateDerivative, Pi.mul_apply, Pi.add_apply]
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [smul_eq_mul, add_comm, mul_comm]

private lemma laplace_schwartz (φ : 𝓢(E, ℝ)) : (⇑(Δ φ : 𝓢(E, ℝ)) : E → ℝ) = laplace φ := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 6) ℝ)]
  funext x
  simp only [laplace, SchwartzMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hs : EuclideanSpace.basisFun (Fin 6) ℝ i = (PiLp.single 2 i 1 : E) :=
    EuclideanSpace.basisFun_apply _ _ _
  rw [hs, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  congr 2

private noncomputable def cut (n : ℕ) : E → ℝ :=
  (show ContDiffBump (0 : E) from ⟨1, 2, by norm_num, by norm_num⟩) ∘
    fun x => ((n : ℝ) + 1)⁻¹ • x

private lemma cut_contDiff (n : ℕ) : ContDiff ℝ ∞ (cut n) := by
  unfold cut
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  exact b.contDiff.comp (contDiff_id.const_smul _)

private lemma cut_compact (n : ℕ) : HasCompactSupport (cut n) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1)))
  intro x hx
  have h : 2 * ((n : ℝ) + 1) < ‖x‖ := lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h' : 2 ≤ ‖((n : ℝ) + 1)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_eq_div]
    exact (le_div_iff₀ hp).2 h.le
  exact b.zero_of_le_dist (by simpa [dist_zero_right] using h')

private lemma cut_loc_one (x : E) : ∀ᶠ n : ℕ in atTop, cut n =ᶠ[𝓝 x] 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnx : ‖x‖ < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hnx] with y hy
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h' : ‖((n : ℝ) + 1)⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_eq_div]
    exact (div_le_iff₀ hp).2 (by simpa only [one_mul] using (show ‖y‖ < (n : ℝ) + 1 from hy).le)
  exact b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h')

private lemma coord_scale (i : Fin 6) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    coordinateDerivative i (fun x => a • x |> f) =
      fun x => a * coordinateDerivative i f (a • x) := by
  funext x
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  change fderiv ℝ (f ∘ L) x (PiLp.single 2 i 1) = _
  rw [((hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  simp [L, coordinateDerivative, smul_eq_mul]

private lemma coord_const_mul (i : Fin 6) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    coordinateDerivative i (fun x => a * f x) = fun x => a * coordinateDerivative i f x := by
  funext x
  change (fderiv ℝ (a • f) x) (PiLp.single 2 i 1) = _
  simpa [coordinateDerivative, smul_eq_mul] using
    congrArg (fun L : E →L[ℝ] ℝ => L (PiLp.single 2 i 1))
      (((hf.differentiable (by simp) x).hasFDerivAt.const_smul a).fderiv)

private lemma cut_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (i : Fin 6) (x : E),
      |cut n x| ≤ C ∧ |coordinateDerivative i (cut n) x| ≤ C ∧
        |coordinateDerivative i (coordinateDerivative i (cut n)) x| ≤ C := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  have H (g : E → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
      ∃ M : ℝ, ∀ x, |g x| ≤ M := by
    obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max 0 M, fun x => ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact (hM x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact le_max_left _ _
  choose D hD using fun i : Fin 6 => H (coordinateDerivative i b) (cd_coord hb i).continuous
    (b.hasCompactSupport.fderiv_apply ℝ (PiLp.single 2 i 1))
  choose S hS using fun i : Fin 6 => H (coordinateDerivative i (coordinateDerivative i b))
    (cd_coord (cd_coord hb i) i).continuous
    ((b.hasCompactSupport.fderiv_apply ℝ (PiLp.single 2 i 1)).fderiv_apply ℝ (PiLp.single 2 i 1))
  let C : ℝ := 1 + ∑ i : Fin 6, (|D i| + |S i|)
  have hC : 1 ≤ C := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hBi (i : Fin 6) : |D i| + |S i| ≤ C := by
    refine (Finset.single_le_sum (f := fun i => |D i| + |S i|) (fun i _ => ?_)
      (Finset.mem_univ i)).trans ?_
    · exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    · dsimp [C]; linarith
  refine ⟨C, hC, fun n i x => ?_⟩
  let a : ℝ := ((n : ℝ) + 1)⁻¹
  have ha : |a| ≤ 1 := by
    rw [abs_of_nonneg (by dsimp [a]; positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hd : coordinateDerivative i (cut n) = fun x => a * coordinateDerivative i b (a • x) :=
    coord_scale i hb a
  have hdd : coordinateDerivative i (coordinateDerivative i (cut n)) x =
      a * (a * coordinateDerivative i (coordinateDerivative i b) (a • x)) := by
    have hdcd : ContDiff ℝ ∞ (fun x : E => coordinateDerivative i b (a • x)) :=
      (cd_coord hb i).comp (contDiff_id.const_smul a)
    rw [hd, coord_const_mul i hdcd a]
    change a * coordinateDerivative i (fun x => coordinateDerivative i b (a • x)) x = _
    rw [coord_scale i (f := coordinateDerivative i b) (cd_coord hb i) a]
  refine ⟨?_, ?_, ?_⟩
  · have hz : |cut n x| ≤ 1 := by
      change |b (a • x)| ≤ 1
      rw [abs_of_nonneg b.nonneg]
      exact b.le_one
    exact hz.trans hC
  · rw [hd, abs_mul]
    calc
      _ ≤ 1 * |coordinateDerivative i b (a • x)| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ C := by linarith [hD i (a • x), le_abs_self (D i), abs_nonneg (S i), hBi i]
  · rw [hdd, abs_mul, abs_mul]
    calc
      _ ≤ 1 * (1 * |coordinateDerivative i (coordinateDerivative i b) (a • x)|) := by
        gcongr
      _ ≤ C := by linarith [hS i (a • x), le_abs_self (S i), abs_nonneg (D i), hBi i]

private lemma coord_add (i : Fin 6) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    coordinateDerivative i (f + g) = coordinateDerivative i f + coordinateDerivative i g := by
  funext x
  simp only [coordinateDerivative, Pi.add_apply]
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private lemma coord_mul_twice (i : Fin 6) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    coordinateDerivative i (coordinateDerivative i (f * g)) x =
      coordinateDerivative i (coordinateDerivative i f) x * g x +
      coordinateDerivative i f x * coordinateDerivative i g x +
      (coordinateDerivative i f x * coordinateDerivative i g x +
        f x * coordinateDerivative i (coordinateDerivative i g) x) := by
  have hcf : ContDiff ℝ ∞ (coordinateDerivative i f) := cd_coord hf i
  have hcg : ContDiff ℝ ∞ (coordinateDerivative i g) := cd_coord hg i
  have H₁ : ContDiff ℝ ∞ (coordinateDerivative i f * g) := hcf.mul hg
  have H₂ : ContDiff ℝ ∞ (f * coordinateDerivative i g) := hf.mul hcg
  rw [coord_mul i hf hg, coord_add i H₁ H₂, coord_mul i hcf hg, coord_mul i hf hcg]
  rfl

private lemma integrable_pair {f g : E → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * g x) volume := by
  letI : ENNReal.HolderTriple 2 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
  exact memLp_one_iff_integrable.mp (hg.mul' hf)

private lemma cut_eventually (x : E) (i : Fin 6) :
    ∀ᶠ n : ℕ in atTop,
      cut n x = 1 ∧ coordinateDerivative i (cut n) x = 0 ∧
        coordinateDerivative i (coordinateDerivative i (cut n)) x = 0 := by
  filter_upwards [cut_loc_one x] with n hn
  have h1 : coordinateDerivative i (cut n) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hn.fderiv (𝕜 := ℝ)] with y hy
    simp [coordinateDerivative, hy]
  refine ⟨hn.eq_of_nhds, h1.eq_of_nhds, ?_⟩
  simp [coordinateDerivative, h1.fderiv_eq (𝕜 := ℝ)]

private lemma integral_cut_tendsto {a : ℕ → E → ℝ} {a₀ C : ℝ} (ha : ∀ n, Continuous (a n))
    (hC : 0 ≤ C) (hbound : ∀ n x, |a n x| ≤ C)
    (hpoint : ∀ x, ∀ᶠ n in atTop, a n x = a₀) {g : E → ℝ} (hg : Integrable g volume) :
    Tendsto (fun n => ∫ x, a n x * g x) atTop (𝓝 (∫ x, a₀ * g x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C * |g x|)
    (Eventually.of_forall fun n => (ha n).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_)
    (hg.abs.const_mul C) (Eventually.of_forall fun x => ?_)
  · exact (by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hbound n x) (abs_nonneg _))
  · exact tendsto_const_nhds.congr' ((hpoint x).mono fun n hn => congrArg (· * g x) hn.symm)

private lemma weak_on_schwartz_real (energy : ℝ) (f : E → ℝ)
    (hf : MemLp f 2 volume)
    (heq : ∀ φ, IsTestFunction univ φ →
      schrodingerPairing 0 f φ = energy * (∫ x, f x * φ x))
    (φ : 𝓢(E, ℝ)) :
    (∫ x, f x * (Δ φ : 𝓢(E, ℝ)) x) = -energy * ∫ x, f x * φ x := by
  let φn : ℕ → E → ℝ := fun n => cut n * φ
  have hφn n : ContDiff ℝ ∞ (φn n) := (cut_contDiff n).mul (φ.smooth ⊤)
  have htest n : IsTestFunction univ (φn n) :=
    ⟨hφn n, (cut_compact n).mul_right, subset_univ _⟩
  have heqn n : (∫ x, f x * laplace (φn n) x) = -energy * ∫ x, f x * φn n x := by
    have H := heq (φn n) (htest n)
    simp only [schrodingerPairing, Pi.zero_apply, zero_mul, add_zero, mul_neg, integral_neg] at H
    rw [neg_mul, ← H, neg_neg]
  obtain ⟨C, hC, hb⟩ := cut_bounds
  have hCn : 0 ≤ C := zero_le_one.trans hC
  let e (i : Fin 6) : E := PiLp.single 2 i 1
  let ψ (i : Fin 6) : 𝓢(E, ℝ) := ∂_{e i} φ
  let ξ (i : Fin 6) : 𝓢(E, ℝ) := ∂_{e i} (ψ i)
  have hψ (i : Fin 6) : (⇑(ψ i) : E → ℝ) = coordinateDerivative i φ := by
    funext x
    simp [ψ, e, SchwartzMap.lineDerivOp_apply_eq_fderiv, coordinateDerivative]
  have hξ (i : Fin 6) : (⇑(ξ i) : E → ℝ) = coordinateDerivative i (coordinateDerivative i φ) := by
    funext x
    simp [ξ, e, SchwartzMap.lineDerivOp_apply_eq_fderiv, coordinateDerivative, ← hψ i]
  have hsφ : Integrable (fun x => f x * φ x) volume := integrable_pair hf (φ.memLp 2)
  have hsψ i : Integrable (fun x => f x * ψ i x) volume := integrable_pair hf ((ψ i).memLp 2)
  have hsξ i : Integrable (fun x => f x * ξ i x) volume := integrable_pair hf ((ξ i).memLp 2)
  have hterm (a : ℕ → E → ℝ) (k : ℝ) (ha : ∀ n, Continuous (a n))
      (hbound : ∀ n x, |a n x| ≤ C) (hpoint : ∀ x, ∀ᶠ n in atTop, a n x = k)
      (g : E → ℝ) (hg : Integrable (fun x => f x * g x) volume) :
      Tendsto (fun n => ∫ x, f x * (a n x * g x)) atTop (𝓝 (k * ∫ x, f x * g x)) := by
    have H := integral_cut_tendsto ha hCn hbound hpoint hg
    rw [integral_const_mul] at H
    simpa only [mul_left_comm] using H
  let i₀ : Fin 6 := 0
  have hz (g : E → ℝ) (hg : Integrable (fun x => f x * g x) volume) :
      Tendsto (fun n => ∫ x, f x * (cut n x * g x)) atTop (𝓝 (∫ x, f x * g x)) := by
    simpa using hterm cut 1 (fun n => (cut_contDiff n).continuous)
      (fun n x => (hb n i₀ x).1) (fun x => (cut_eventually x i₀).mono fun n hn => hn.1) g hg
  have h1 i : Tendsto (fun n => ∫ x, f x * (coordinateDerivative i (cut n) x * ψ i x))
      atTop (𝓝 0) := by
    simpa using hterm (fun n => coordinateDerivative i (cut n)) 0
      (fun n => (cd_coord (cut_contDiff n) i).continuous) (fun n x => (hb n i x).2.1)
      (fun x => (cut_eventually x i).mono fun n hn => hn.2.1) (ψ i) (hsψ i)
  have h2 i : Tendsto
      (fun n => ∫ x, f x * (coordinateDerivative i (coordinateDerivative i (cut n)) x * φ x))
      atTop (𝓝 0) := by
    simpa using hterm (fun n => coordinateDerivative i (coordinateDerivative i (cut n))) 0
      (fun n => (cd_coord (cd_coord (cut_contDiff n) i) i).continuous) (fun n x => (hb n i x).2.2)
      (fun x => (cut_eventually x i).mono fun n hn => hn.2.2) φ hsφ
  have hmult (a g : E → ℝ) (ha : Continuous a) (ha' : ∀ x, |a x| ≤ C)
      (hg : Integrable (fun x => f x * g x) volume) :
      Integrable (fun x => f x * (a x * g x)) volume := by
    refine (hg.abs.const_mul C).mono' ?_ (Eventually.of_forall fun x => ?_)
    · change AEStronglyMeasurable (fun x => f x * (a x * g x)) volume
      have A : AEStronglyMeasurable (fun x => a x * (f x * g x)) volume :=
        (ha.aestronglyMeasurable (μ := volume)).mul hg.aestronglyMeasurable
      have H : (fun x => f x * (a x * g x)) = (fun x => a x * (f x * g x)) :=
        funext fun x => mul_left_comm (f x) (a x) (g x)
      rwa [H]
    · rw [mul_left_comm, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (ha' x) (abs_nonneg _)
  have hcoord i : Tendsto
      (fun n => ∫ x, f x * coordinateDerivative i (coordinateDerivative i (φn n)) x)
      atTop (𝓝 (∫ x, f x * ξ i x)) := by
    have hrewrite n :
        (∫ x, f x * coordinateDerivative i (coordinateDerivative i (φn n)) x) =
        (∫ x, f x * (coordinateDerivative i (coordinateDerivative i (cut n)) x * φ x)) +
        (∫ x, f x * (coordinateDerivative i (cut n) x * ψ i x)) +
        ((∫ x, f x * (coordinateDerivative i (cut n) x * ψ i x)) +
          (∫ x, f x * (cut n x * ξ i x))) := by
      have H₂ := hmult _ _ (cd_coord (cd_coord (cut_contDiff n) i) i).continuous
        (fun x => (hb n i x).2.2) hsφ
      have H₁ := hmult _ _ (cd_coord (cut_contDiff n) i).continuous (fun x => (hb n i x).2.1) (hsψ i)
      have H₀ := hmult _ _ (cut_contDiff n).continuous (fun x => (hb n i x).1) (hsξ i)
      have Hξ : (⇑(ξ i) : E → ℝ) = coordinateDerivative i (ψ i) := by
        rw [hψ i, hξ i]
      simp only [φn, coord_mul_twice i (cut_contDiff n) (φ.smooth ⊤), ← hψ i, ← Hξ, mul_add]
      exact (integral_add (H₂.add H₁) (H₁.add H₀)).trans
        (congrArg₂ (· + ·) (integral_add H₂ H₁) (integral_add H₁ H₀))
    simpa only [hrewrite, zero_add] using ((h2 i).add (h1 i)).add ((h1 i).add (hz (ξ i) (hsξ i)))
  have hsum n :
      (∫ x, f x * laplace (φn n) x) =
        ∑ i : Fin 6, ∫ x, f x * coordinateDerivative i (coordinateDerivative i (φn n)) x := by
    simp only [laplace, Finset.mul_sum]
    apply integral_finset_sum
    intro i _
    apply integrable_pair hf
    exact (cd_coord (cd_coord (hφn n) i) i).continuous.memLp_of_hasCompactSupport
      ((((htest n).2.1.fderiv_apply ℝ (e i))).fderiv_apply ℝ (e i))
  have hsumlim : (∫ x, f x * (Δ φ : 𝓢(E, ℝ)) x) = ∑ i : Fin 6, ∫ x, f x * ξ i x := by
    simp only [laplace_schwartz, laplace, Finset.mul_sum, ← hξ]
    exact integral_finset_sum _ (fun i _ => hsξ i)
  have hL : Tendsto (fun n => ∫ x, f x * laplace (φn n) x)
      atTop (𝓝 (∫ x, f x * (Δ φ : 𝓢(E, ℝ)) x)) := by
    simpa only [hsum, hsumlim] using tendsto_finset_sum Finset.univ (fun i _ => hcoord i)
  have hR := tendsto_const_nhds.mul (hz (φ : E → ℝ) hsφ) (a := -energy)
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun n => (heqn n).symm))

private lemma postcomp_laplacian (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(E, ℂ)) (x : E) :
    (Δ (φ.postcompCLM L) : 𝓢(E, ℝ)) x = L ((Δ φ : 𝓢(E, ℂ)) x) := by
  let b := EuclideanSpace.basisFun (Fin 6) ℝ
  rw [SchwartzMap.laplacian_eq_sum b, SchwartzMap.laplacian_eq_sum b, SchwartzMap.sum_apply,
    SchwartzMap.sum_apply, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have H (ψ : 𝓢(E, ℂ)) : (∂_{b i} (ψ.postcompCLM L) : 𝓢(E, ℝ)) =
      (∂_{b i} ψ : 𝓢(E, ℂ)).postcompCLM L := by
    ext y
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply]
    have hd := ((L.hasFDerivAt (x := ψ y)).comp y
      (((ψ.smooth ⊤).differentiable (by simp) y).hasFDerivAt)).fderiv
    change (fderiv ℝ (L ∘ ⇑ψ) y) (b i) = _
    rw [hd, ContinuousLinearMap.comp_apply]
  rw [H φ, H (∂_{b i} φ), SchwartzMap.postcompCLM_apply]

private lemma free_no_l2_eigen (energy : ℝ) (f : E → ℝ)
    (hf : MemLp f 2 volume)
    (heq : ∀ φ, IsTestFunction univ φ →
      schrodingerPairing 0 f φ = energy * (∫ x, f x * φ x)) :
    f =ᵐ[volume] 0 := by
  have hfC : MemLp (fun x => (f x : ℂ)) 2 volume := hf.ofReal
  let F : Lp ℂ 2 (volume : Measure E) := hfC.toLp _
  have hae : ∀ᵐ x ∂volume, F x = (f x : ℂ) := hfC.coeFn_toLp
  have hEq : Δ (F : 𝓢'(E, ℂ)) = -(energy : ℂ) • (F : 𝓢'(E, ℂ)) := by
    ext φ
    rw [TemperedDistribution.laplacian_apply_apply, ContinuousLinearMap.smul_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    change (∫ x, (Δ φ : 𝓢(E, ℂ)) x * F x) =
      -(energy : ℂ) * ∫ x, φ x * F x
    have H (ψ : 𝓢(E, ℂ)) : (∫ x, ψ x * F x) = ∫ x, ψ x * (f x : ℂ) :=
      integral_congr_ae (hae.mono fun x hx => congrArg (ψ x * ·) hx)
    rw [H, H]
    have hInt (ψ : 𝓢(E, ℂ)) : Integrable (fun x => ψ x * (f x : ℂ)) volume := by
      letI : ENNReal.HolderTriple 2 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
      exact memLp_one_iff_integrable.mp (hfC.mul' (ψ.memLp 2))
    have Hre (ψ : 𝓢(E, ℂ)) :
        (∫ x, ψ x * (f x : ℂ)).re = ∫ x, f x * (ψ x).re := by
      have H := Complex.reCLM.integral_comp_comm (hInt ψ)
      simpa [Complex.mul_re, mul_comm] using H.symm
    have Him (ψ : 𝓢(E, ℂ)) :
        (∫ x, ψ x * (f x : ℂ)).im = ∫ x, f x * (ψ x).im := by
      have H := Complex.imCLM.integral_comp_comm (hInt ψ)
      simpa [Complex.mul_im, mul_comm] using H.symm
    apply Complex.ext
    · have J := weak_on_schwartz_real energy f hf heq (φ.postcompCLM Complex.reCLM)
      simp only [postcomp_laplacian, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply] at J
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Hre]
      exact J
    · have J := weak_on_schwartz_real energy f hf heq (φ.postcompCLM Complex.imCLM)
      simp only [postcomp_laplacian, SchwartzMap.postcompCLM_apply, Complex.imCLM_apply] at J
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, zero_mul, add_zero, zero_add, Him]
      exact J
  have hzero := (Lp.eq_zero_iff_ae_eq_zero.mp (no_tempered_l2_eigen energy F hEq))
  filter_upwards [hae, hzero] with x hx hz
  exact Complex.ofReal_eq_zero.mp (hx.symm.trans hz)

private lemma outgoing_memLp (f : E → ℝ)
    (hf : ∀ R : ℝ, 0 < R → Nonempty (SobolevTwo (Metric.ball 0 R) f))
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hdecay : ∀ᵐ x ∂volume, R < ‖x‖ → |f x| ≤ C / ‖x‖ ^ (6 - 2 : ℕ)) :
    MemLp f 2 volume := by
  have hball (r : ℝ) (hr : 0 < r) : MemLp f 2 (volume.restrict (Metric.ball 0 r)) :=
    (hf r hr).some.memLp
  have hmeas : AEStronglyMeasurable f volume := by
    have hun : (⋃ n : ℕ, Metric.ball (0 : E) (n + 1 : ℝ)) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.mpr ⟨n, mem_ball_zero_iff.mpr (by linarith)⟩
    have hm := AEStronglyMeasurable.iUnion
      (fun n : ℕ => (hball (n + 1) (by positivity)).aestronglyMeasurable)
    rwa [hun, Measure.restrict_univ] at hm
  let profile : ℝ → ℝ := (Ioi R).indicator (fun r => r ^ (-8 : ℝ))
  have hprofile : Integrable (fun x : E => profile ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar]
    have hi : IntegrableOn (fun r : ℝ => r ^ (-3 : ℝ)) (Ioi R) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hR
    have hind := hi.integrable_indicator measurableSet_Ioi
    refine hind.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro r (hr : 0 < r)
    by_cases h : r ∈ Ioi R
    · simp only [profile, indicator_of_mem h, smul_eq_mul]
      have hdim : Module.finrank ℝ E - 1 = 5 := by simp [E]
      rw [hdim, ← Real.rpow_natCast r 5, ← Real.rpow_add hr]
      norm_num
    · simp [profile, h]
  have htail : IntegrableOn (fun x : E => f x ^ 2) {x | R < ‖x‖} volume := by
    refine ((hprofile.const_mul (C ^ 2)).integrableOn).mono' (hmeas.pow 2).restrict ?_
    have hm : MeasurableSet {x : E | R < ‖x‖} := isOpen_lt continuous_const continuous_norm |>.measurableSet
    filter_upwards [ae_restrict_of_ae hdecay, ae_restrict_mem (μ := volume) hm] with x hx hxR
    have hr : 0 < ‖x‖ := hR.trans hxR
    have hpow : f x ^ 2 ≤ (C / ‖x‖ ^ 4) ^ 2 := by
      have hh := hx hxR
      norm_num at hh
      simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (f x)) hh 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine hpow.trans_eq ?_
    simp only [profile, indicator_of_mem (show ‖x‖ ∈ Ioi R from hxR)]
    rw [Real.rpow_neg hr.le, show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  apply (memLp_two_iff_integrable_sq hmeas).2
  rw [← integrableOn_univ, ← show Metric.ball (0 : E) (R + 1) ∪ {x | R < ‖x‖} = univ from ?_,
    integrableOn_union]
  · exact ⟨(hball (R + 1) (by linarith)).integrable_sq, htail⟩
  · apply eq_univ_of_forall
    intro x
    by_cases hx : R < ‖x‖
    · exact Or.inr hx
    · exact Or.inl (mem_ball_zero_iff.mpr (by linarith [not_lt.mp hx]))

private lemma free_no_discrete (energy : ℝ) : ¬ InDiscreteSpectrum (0 : E → ℝ) energy := by
  rintro ⟨⟨f, ⟨⟨h₂⟩, _, heq⟩, hnz⟩, _⟩
  apply hnz
  apply free_no_l2_eigen energy f (by simpa only [Measure.restrict_univ] using h₂.memLp)
  intro φ hφ
  have h := heq φ hφ
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h
  exact sub_eq_zero.mp h

private lemma free_no_resonance : ¬ HasZeroResonance (0 : E → ℝ) := by
  rintro ⟨f, hnz, hf, heq, C, R, hC, hR, hdecay⟩
  apply hnz
  apply free_no_l2_eigen 0 f (outgoing_memLp f hf hC hR hdecay)
  intro φ hφ
  simpa using heq φ hφ

private lemma kernel_bounds {t : ℝ} (ht : 2 < t) {x y : E} (hx : x ∈ B) (hy : y ∈ K) :
    0 < interiorKernel t x y ∧ interiorKernel t x y ≤ t ^ 5 := by
  have hxy : ‖x - y‖ < t := by
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    calc
      ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ < t := by linarith
  have hb : 0 < t ^ 2 - ‖x - y‖ ^ 2 := by
    nlinarith [norm_nonneg (x - y)]
  constructor
  · exact Real.rpow_pos_of_pos hb _
  · calc
      interiorKernel t x y ≤ (t ^ 2) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow hb.le (sub_le_self _ (sq_nonneg _)) (by norm_num)
      _ = t ^ 5 := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (by linarith : 0 ≤ t)]
        norm_num [Real.rpow_natCast]

private lemma interior_integral_lower (g : E → ℝ) (hg : Continuous g)
    (hn : ∀ y, 0 ≤ g y) {t : ℝ} (ht : 2 < t) {x : E} (hx : x ∈ B) :
    (∫ y in K, g y) / t ^ 5 ≤ ∫ y in K, g y / interiorKernel t x y := by
  rw [← integral_div]
  have hc : Continuous (interiorKernel t x) := by
    unfold interiorKernel
    exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (5 / 2 : ℝ))).comp (by fun_prop)
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => div_nonneg (hn y) (by positivity))
    ((hg.continuousOn.div hc.continuousOn fun y hy => (kernel_bounds ht hx hy).1.ne').integrableOn_compact (isCompact_closedBall 0 1)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := K) Metric.isClosed_closedBall.measurableSet]
    with y hy
  exact div_le_div_of_nonneg_left (hn y) (kernel_bounds ht hx hy).1 (kernel_bounds ht hx hy).2

private lemma local_norm_lower (f : E → ℝ) (h : SobolevTwo B f) {a : ℝ} (ha : 0 ≤ a)
    (hpoint : ∀ x ∈ B, a ≤ f x) :
    a * ((volume : Measure E) B).toReal ^ (1 / 2 : ℝ) ≤ h.norm := by
  have hm : 0 < (volume : Measure E) B :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hmv : volume.restrict B ≠ (0 : Measure E) := by
    intro hz
    have hh := congrArg (fun m : Measure E => m univ) hz
    simp [Measure.restrict_apply_univ] at hh
    exact hm.ne' hh
  have hh : l2Norm B (fun _ => a) ≤ l2Norm B f := by
    apply ENNReal.toReal_mono h.memLp.eLpNorm_ne_top
    apply eLpNorm_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := B) Metric.isOpen_ball.measurableSet]
      with x hx
    rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg (ha.trans (hpoint x hx))]
    exact hpoint x hx
  have ha' : l2Norm B (fun _ => a) = a * ((volume : Measure E) B).toReal ^ (1 / 2 : ℝ) := by
    rw [l2Norm, eLpNorm_const _ (by norm_num) hmv, Measure.restrict_apply_univ,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
    simp [Real.norm_of_nonneg ha]
  rw [← ha']
  refine hh.trans ?_
  unfold SobolevTwo.norm SobolevOne.normSq
  have hfirst : 0 ≤ ∑ i : Fin 6, l2Norm B (h.gradient i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsecond : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6,
      if i ≤ j then l2Norm B (h.hessian i j) ^ 2 else 0 := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      ite_nonneg (sq_nonneg _) le_rfl
  have hsq : l2Norm B f ^ 2 ≤ l2Norm B f ^ 2 +
      ∑ i, l2Norm B (h.gradient i) ^ 2 +
      ∑ i, ∑ j, if i ≤ j then l2Norm B (h.hessian i j) ^ 2 else 0 := by
    exact (le_add_of_nonneg_right hfirst).trans (le_add_of_nonneg_right hsecond)
  calc
    l2Norm B f = Real.sqrt (l2Norm B f ^ 2) := by
      exact (Real.sqrt_sq (show 0 ≤ l2Norm B f from ENNReal.toReal_nonneg)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

private lemma no_exp_upper_bound {A D γ T : ℝ} (hA : 0 < A) (hD : 0 ≤ D)
    (hγ : 0 < γ) :
    ¬ ∀ t : ℝ, T ≤ t → 2 < t → A / t ^ 5 ≤ D * Real.exp (-γ * t) := by
  intro h
  let t := max (max T 3) (D * 720 / (A * γ ^ 6) + 1)
  have htT : T ≤ t := (le_max_left T 3).trans (le_max_left _ _)
  have ht3 : 3 ≤ t := (le_max_right T 3).trans (le_max_left _ _)
  have ht : 0 < t := by linarith
  have htD : D * 720 / (A * γ ^ 6) < t :=
    (lt_add_one _).trans_le (le_max_right _ _)
  have hlt : D * 720 < (A * γ ^ 6) * t := by
    exact (div_lt_iff₀ (by positivity)).mp htD |>.trans_eq (mul_comm _ _)
  have h₁ := h t htT (by linarith)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at h₁
  have h₂ := (div_le_div_iff₀ (by positivity) (Real.exp_pos _)).mp h₁
  have h₃ := Real.pow_div_factorial_le_exp (γ * t) (by positivity) 6
  norm_num [Nat.factorial] at h₃
  have h₄ : A * ((γ * t) ^ 6 / 720) ≤ D * t ^ 5 :=
    (mul_le_mul_of_nonneg_left h₃ hA.le).trans h₂
  have h₅ : (A * γ ^ 6 * t - D * 720) * t ^ 5 ≤ 0 := by
    nlinarith only [h₄]
  exact (not_lt_of_ge h₅) (mul_pos (sub_pos.mpr hlt) (by positivity))

private def zero_sobolev : SobolevOne (univ : Set E) (0 : E → ℝ) where
  gradient := fun _ => 0
  memLp := MemLp.zero
  gradient_memLp := fun _ => MemLp.zero
  gradient_weak := by intro i φ hφ; simp

end OMA.S_mo_294058

open OMA.S_mo_294058

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294058.main) := by
  intro h
  have hz : SupportedInBall 1 (0 : E → ℝ) := by simp [SupportedInBall]
  obtain ⟨C, γ, T, hC, hγ, _, hdecay⟩ :=
    h 6 (by decide) (by decide) 0 MemLp.zero ⟨1, by norm_num, hz⟩
      free_no_discrete free_no_resonance 1 (by norm_num) B Metric.isOpen_ball
      ((convex_ball _ _).isConnected ⟨0, Metric.mem_ball_self (by norm_num)⟩) Metric.isBounded_ball
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g : E → ℝ := b
  have hg : ContDiff ℝ ∞ g := b.contDiff
  have hs : tsupport g ⊆ K := b.tsupport_eq.le
  have hgmem : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  have hgsupp : SupportedInBall 1 g := by
    refine Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport fun hxs => ?_
    exact (not_le_of_gt hx) (mem_closedBall_zero_iff.mp (hs hxs))
  obtain ⟨A, u, hA, hu, hkernel⟩ := free_wave_interior g hg hs
  let J := ∫ y in K, g y
  have hJ : 0 < J := by
    rw [show J = ∫ y : E, g y from setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hs h))]
    exact b.integral_pos
  have hvol : 0 < ((volume : Measure E) B).toReal :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩).ne'
      measure_ball_lt_top.ne
  let F := ((volume : Measure E) B).toReal ^ (1 / 2 : ℝ)
  have hF : 0 < F := Real.rpow_pos_of_pos hvol _
  let D := C * (Real.sqrt zero_sobolev.normSq + l2Norm univ g)
  have hD : 0 ≤ D := mul_nonneg hC.le (add_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
  apply no_exp_upper_bound (T := T) (A := A * J * F) (D := D) (by positivity) hD hγ
  intro t htT ht
  obtain ⟨htwo, hbound⟩ := hdecay 0 g zero_sobolev hgmem hz hgsupp u hu t htT
  have hlower : ∀ x ∈ B, (A * J) / t ^ 5 ≤ u t x := by
    intro x hx
    rw [hkernel t ht x hx, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (interior_integral_lower g hg.continuous (fun _ => b.nonneg) ht hx) hA.le
  have htpos : 0 < t := by linarith
  have hnorm := local_norm_lower (u t) htwo
    (show 0 ≤ A * J / t ^ 5 by positivity) hlower
  calc
    A * J * F / t ^ 5 = A * J / t ^ 5 * F := by ring
    _ ≤ htwo.norm := hnorm
    _ ≤ C * Real.exp (-γ * t) * (Real.sqrt zero_sobolev.normSq + l2Norm univ g) := hbound
    _ = D * Real.exp (-γ * t) := by dsimp [D]; ring
