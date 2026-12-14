import OMAStatements.S_mo_471245

/-
Crux: For every finite-dimensional complex normed space E, every open U ⊆ E,
every a ∈ U, every c ∈ ℂ and r > 0, every k : ℕ, every j : Fin k, and every
family f : Fin k → (E × ℂ → ℂ) analytic on a neighborhood of each point of
U × closedBall c r, suppose f j (x,z) ≠ 0 for every x ∈ U and z ∈ sphere c r.
Then there exist an open W with a ∈ W ⊆ U, a natural number l, and functions
g : Fin l → E → ℂ analytic on a neighborhood of each point of W, such that
for every x ∈ W, (∃ z ∈ ball c r, ∀ i : Fin k, f i (x,z) = 0) if and only
if ∀ i : Fin l, g i x = 0.
-/


open Set Filter Metric Topology Function
open OMA.S_mo_471245

private def LocalZeros {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U A : Set E) : Prop :=
  A ⊆ U ∧ ∀ p ∈ U, ∃ (W : Set E) (k : ℕ) (f : Fin k → E → ℂ),
    IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ (∀ i, AnalyticOnNhd ℂ (f i) W) ∧
      ∀ q ∈ W, q ∈ A ↔ ∀ i, f i q = 0

private theorem LocalZeros.sdiff_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U A : Set E} (h : LocalZeros U A) :
    IsOpen (U \ A) := by
  classical
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨W, k, f, hWo, hpW, hWU, hf, heq⟩ := h.2 p hp.1
  obtain ⟨i, hi⟩ : ∃ i, f i p ≠ 0 := not_forall.mp (mt (heq p hpW).2 hp.2)
  have hn : ∀ᶠ q in 𝓝 p, f i q ≠ 0 :=
    (hf i p hpW).continuousAt.eventually_ne hi
  filter_upwards [hWo.mem_nhds hpW, hn] with q hq hneq
  exact ⟨hWU hq, fun hqA => hneq ((heq q hq).1 hqA i)⟩

private theorem LocalZeros.pullback {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U A : Set E} (h : LocalZeros U A) {g : F → E}
    (hg : AnalyticOnNhd ℂ g univ) : LocalZeros (g ⁻¹' U) (g ⁻¹' A) := by
  refine ⟨preimage_mono h.1, fun p hp => ?_⟩
  obtain ⟨W, k, f, hWo, hpW, hWU, hf, heq⟩ := h.2 (g p) hp
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x =>
    (hg x (mem_univ x)).continuousAt
  exact ⟨g ⁻¹' W, k, fun i => f i ∘ g, hWo.preimage hgc, hpW,
    preimage_mono hWU, fun i q hq => (hf i (g q) hq).comp (hg q (mem_univ q)),
      fun q hq => heq (g q) hq⟩

private theorem LocalZeros.full_of_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U A : Set E} (h : LocalZeros U A)
    (hU : IsPreconnected U) (hne : (interior A).Nonempty) : A = U := by
  have hs : U \ interior A = U \ closure (interior A) := by
    refine Subset.antisymm (fun p hp => ⟨hp.1, fun hpc => hp.2 ?_⟩)
      (fun p hp => ⟨hp.1, fun hpi => hp.2 (subset_closure hpi)⟩)
    obtain ⟨W, k, f, hWo, hpW, hWU, hf, heq⟩ := h.2 p hp.1
    obtain ⟨r, hr, hBW⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hpW)
    obtain ⟨q, hq, hqa⟩ := mem_closure_iff_nhds.mp hpc _ (ball_mem_nhds p hr)
    have hfull : ball p r ⊆ A := by
      intro z hz
      apply (heq z (hBW hz)).2
      intro i
      have hev : f i =ᶠ[𝓝 q] 0 := by
        filter_upwards [isOpen_interior.mem_nhds hqa, isOpen_ball.mem_nhds hq]
          with t ht ht'
        exact (heq t (hBW ht')).1 (interior_subset ht) i
      exact (hf i |>.mono hBW |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball p r |>.isPreconnected) hq hev) hz
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds p hr) hfull)
  have hsub : interior A ⊆ U := interior_subset.trans h.1
  have ho : IsOpen (U \ interior A) := by
    have hUo : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp => by
      obtain ⟨W, _, _, hWo, hpW, hWU, _, _⟩ := h.2 p hp
      exact mem_of_superset (hWo.mem_nhds hpW) hWU
    rw [hs]
    exact hUo.sdiff isClosed_closure
  have hcover : U ⊆ interior A ∪ (U \ interior A) := by
    intro p hp
    by_cases hpi : p ∈ interior A
    · exact Or.inl hpi
    · exact Or.inr ⟨hp, hpi⟩
  have : U ⊆ interior A := hU.subset_left_of_subset_union isOpen_interior ho
    disjoint_sdiff_right hcover (hne.mono (subset_inter hsub (Subset.refl _)))
  exact h.1.antisymm (this.trans interior_subset)

private theorem LocalZeros.complex_finite {A : Set ℂ} (h : LocalZeros univ A)
    (hc : IsCompact A) : A.Finite := by
  apply hc.finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun p hp => ?_
  obtain ⟨W, k, f, hWo, hpW, _, hf, heq⟩ := h.2 p (mem_univ p)
  obtain ⟨r, hr, hBW⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hpW)
  have hn : ¬ (ball p r ⊆ A) := by
    intro hall
    have he := h.full_of_interior isPreconnected_univ
      ⟨p, mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds p hr) hall)⟩
    have hu : IsCompact (univ : Set ℂ) := he ▸ hc
    obtain ⟨C, hC⟩ := hu.isBounded.exists_norm_le
    have ht := hC (Complex.ofReal (|C| + 1)) (mem_univ _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ht
    linarith [le_abs_self C]
  obtain ⟨q, hq, hqa⟩ := not_subset.mp hn
  obtain ⟨i, hi⟩ : ∃ i, f i q ≠ 0 :=
    not_forall.mp (mt (heq q (hBW hq)).2 hqa)
  have hnot : ¬ ∃ᶠ z in 𝓝[≠] p, f i z = 0 := by
    intro hfreq
    exact hi ((hf i |>.mono hBW |>.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball p r |>.isPreconnected) (mem_ball_self hr) hfreq) hq)
  have hnz : ∀ᶠ z in 𝓝[≠] p, f i z ≠ 0 := not_frequently.mp hnot
  rw [eventually_nhdsWithin_iff] at hnz
  obtain ⟨a, ha, hBa⟩ := Metric.mem_nhds_iff.mp hnz
  refine ⟨ball p a ∩ W, isOpen_ball.inter hWo, Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨⟨hz, hzW⟩, hzA⟩
    by_contra hnz'
    exact (hBa hz hnz') ((heq z hzW).1 hzA i)
  · intro hz
    have heq' : z = p := hz
    subst z
    exact ⟨⟨mem_ball_self ha, hpW⟩, hp⟩

section ScalarElimination

open Complex MeasureTheory
open scoped BigOperators

section ParameterIntegrals

open scoped ENNReal Interval NNReal

-- Lift power series coefficients to continuous functions on a compact interval.
private noncomputable def continuousPointwiseMultilinear
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {n : ℕ}
    (m : ContinuousMultilinearMap ℂ (fun _ : Fin n => F) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => C(S, F)) C(S, ℂ) :=
  MultilinearMap.mkContinuous
    { toFun := fun v => ⟨fun t => m (fun i => v i t),
        m.coe_continuous.comp (continuous_pi fun i => (v i).continuous)⟩
      map_update_add' := by
        intro _ v i x y
        ext t
        change m (fun j => Function.update v i (x + y) j t) =
          m (fun j => Function.update v i x j t) + m (fun j => Function.update v i y j t)
        have h (z : C(S, F)) :
            (fun j => Function.update v i z j t) = Function.update (fun j => v j t) i (z t) := by
          funext j
          by_cases hj : j = i
          · subst j; simp
          · simp [Function.update_of_ne hj]
        rw [h, h, h]
        exact m.map_update_add _ _ _ _
      map_update_smul' := by
        intro _ v i z x
        ext t
        change m (fun j => Function.update v i (z • x) j t) =
          z • m (fun j => Function.update v i x j t)
        have h (y : C(S, F)) :
            (fun j => Function.update v i y j t) = Function.update (fun j => v j t) i (y t) := by
          funext j
          by_cases hj : j = i
          · subst j; simp
          · simp [Function.update_of_ne hj]
        rw [h, h]
        exact m.map_update_smul _ _ _ _ }
    ‖m‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
      (m.le_opNorm _).trans (by
        gcongr with i
        exact ContinuousMap.norm_coe_le_norm (v i) t))

private theorem continuousPointwiseMultilinear_norm
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {n : ℕ}
    (m : ContinuousMultilinearMap ℂ (fun _ : Fin n => F) ℂ) :
    ‖continuousPointwiseMultilinear (S := S) m‖ ≤ ‖m‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

local instance (s t : ℝ) : CompactSpace ↑[[s, t]] := isCompact_iff_compactSpace.mp isCompact_uIcc

private noncomputable def intervalIntegration (s t : ℝ) : C([[s, t]], ℂ) →L[ℂ] ℂ :=
  let project := Set.projIcc (min s t) (max s t) (min_le_max)
  let L : C([[s, t]], ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∫ y in s..t, v (project y)
      map_add' := by
        intro v w
        exact intervalIntegral.integral_add
          ((v.continuous.comp continuous_projIcc).intervalIntegrable s t)
          ((w.continuous.comp continuous_projIcc).intervalIntegrable s t)
      map_smul' := by
        intro z v
        exact intervalIntegral.integral_smul z (fun y => v (project y)) }
  L.mkContinuous |t - s| (fun (v : C([[s, t]], ℂ)) => by
    change ‖∫ y in s..t, v (project y)‖ ≤ _
    simpa only [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s) (b := t) (fun y _ => v.norm_coe_le_norm (project y)))

set_option maxHeartbeats 1500000 in
private theorem analyticIntervalLocal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : E × ℂ → ℂ} {a : E} {u : ℝ} (h : AnalyticAt ℂ H (a, (u : ℂ))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ ball u δ, ∀ t ∈ ball u δ,
      AnalyticAt ℂ (fun x => ∫ y in s..t, H (x, (y : ℂ))) a := by
  obtain ⟨p, R, hp⟩ := h
  obtain ⟨R', hR', hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr' : 0 < (R' : ℝ) := by exact_mod_cast hR'
  refine ⟨(R' : ℝ) / 2, by positivity, fun s ht t hs => ?_⟩
  let S := [[s, t]]
  letI : CompactSpace ↑S := isCompact_iff_compactSpace.mp isCompact_uIcc
  let P : FormalMultilinearSeries ℂ C(S, E × ℂ) C(S, ℂ) :=
    fun n => continuousPointwiseMultilinear (p n)
  have hpP : p.radius ≤ P.radius :=
    FormalMultilinearSeries.radius_le_of_le (fun n => continuousPointwiseMultilinear_norm (p n))
  let L : E →L[ℂ] C(S, E × ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun x => ContinuousMap.const S (x, 0)
        map_add' := by
          intro x y
          apply ContinuousMap.ext
          intro z
          change (x + y, (0 : ℂ)) = (x, 0) + (y, 0)
          simp
        map_smul' := by
          intro z x
          apply ContinuousMap.ext
          intro w
          change (z • x, (0 : ℂ)) = z • (x, (0 : ℂ))
          simp }
      1 (fun x => by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => by
          change ‖(x, (0 : ℂ))‖ ≤ ‖x‖
          simp)
  let V : C(S, E × ℂ) := ⟨fun y => (0, (y.val : ℂ) - (u : ℂ)), by fun_prop⟩
  let A : E → C(S, E × ℂ) := fun x => L (x - a) + V
  have hAx (x : E) (y : S) : A x y = (x - a, (y.val : ℂ) - (u : ℂ)) := by
    change (x - a, (0 : ℂ)) + (0, (y.val : ℂ) - (u : ℂ)) = _
    simp
  have hA : AnalyticAt ℂ A a := ((L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)).add
    analyticAt_const
  have hsmall : ∀ y : S, |y.val - u| ≤ (R' : ℝ) / 2 := by
    intro y
    have hy : y.val ∈ ball u ((R' : ℝ) / 2) :=
      (convex_ball u ((R' : ℝ) / 2)).ordConnected.uIcc_subset ht hs y.property
    exact (show |y.val - u| < (R' : ℝ) / 2 from by simpa [Real.dist_eq] using mem_ball.mp hy).le
  have hbound : ∀ x ∈ ball a ((R' : ℝ) / 2), ‖A x‖ ≤ (R' : ℝ) / 2 := by
    intro x hx
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    rw [hAx]
    rw [Prod.norm_def, max_le_iff, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact ⟨(show ‖x - a‖ < (R' : ℝ) / 2 from by simpa [dist_eq_norm] using mem_ball.mp hx).le, hsmall y⟩
  have hball : ∀ x ∈ ball a ((R' : ℝ) / 2), A x ∈ eball 0 P.radius := by
    intro x hx
    apply mem_eball_zero_iff.mpr
    refine lt_of_lt_of_le ?_ (hlt.le.trans (hp.r_le.trans hpP))
    exact_mod_cast (hbound x hx).trans_lt (by linarith : (R' : ℝ) / 2 < R')
  have hpPb := P.hasFPowerSeriesOnBall (hp.r_pos.trans_le (hp.r_le.trans hpP))
  have hP : AnalyticAt ℂ P.sum (A a) :=
    hpPb.analyticOnNhd _ (hball a (mem_ball_self (by positivity)))
  have hPA := ((intervalIntegration s t).analyticAt _).comp (hP.comp hA)
  apply hPA.congr
  filter_upwards [ball_mem_nhds a (by positivity : 0 < (R' : ℝ) / 2)] with x hx
  change (∫ y in s..t, (P.sum (A x)) (projIcc (min s t) (max s t) min_le_max y)) = _
  apply intervalIntegral.integral_congr
  intro y hy
  let w : S := ⟨y, hy⟩
  have heval : (P.sum (A x)) w = H (x, (y : ℂ)) := by
    have hu' : (A x) w ∈ eball 0 R := by
      apply mem_eball_zero_iff.mpr
      refine lt_trans ?_ hlt
      exact_mod_cast ((ContinuousMap.norm_coe_le_norm (A x) w).trans (hbound x hx)).trans_lt
        (by linarith : (R' : ℝ) / 2 < R')
    have hsum := hpPb.hasSum (hball x hx)
    have hsum' := (ContinuousMap.evalCLM ℂ w).hasSum hsum
    have hp' := hp.hasSum hu'
    have heq : (a, (u : ℂ)) + (A x) w = (x, (y : ℂ)) := by
      rw [hAx]
      change (a + (x - a), (u : ℂ) + ((y : ℂ) - (u : ℂ))) = _
      congr 1 <;> abel
    rw [heq] at hp'
    have hsum'' : HasSum (fun n : ℕ => p n fun _ => (A x) w) (P.sum (A x) w) := by
      have hterm (n : ℕ) : (ContinuousMap.evalCLM ℂ w) (P n fun _ => A x) =
          p n (fun _ => (A x) w) := by
        rfl
      simpa only [zero_add, hterm, ContinuousMap.evalCLM_apply] using hsum'
    exact hsum''.unique hp'
  change (P.sum (A x)) (projIcc (min s t) (max s t) min_le_max y) = _
  rw [projIcc_of_mem _ hy]
  exact heval

set_option maxHeartbeats 1500000 in
private theorem analyticCircleIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {c : ℂ} {r : ℝ} (hr : 0 < r) {h : E × ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (U.prod (sphere c r))) :
    AnalyticOnNhd ℂ (fun x => ∮ z in C(c, r), h (x, z)) U := by
  intro a ha
  let g := fun z : ℂ => (r : ℂ) * exp (z * I)
  let H : E × ℂ → ℂ := fun p => (g p.2 * I) * h (p.1, c + g p.2)
  have hcurve : ∀ t : ℝ, c + g t = circleMap c r t := by
    intro t
    simp [circleMap, g]
  have hGa : ∀ t : ℝ, AnalyticAt ℂ H (a, (t : ℂ)) := by
    intro t
    have hs : (a, c + g (t : ℂ)) ∈ U.prod (sphere c r) :=
      ⟨ha, hcurve t ▸ circleMap_mem_sphere c hr.le t⟩
    have hg : AnalyticAt ℂ (fun p : E × ℂ => g p.2) (a, (t : ℂ)) := by
      dsimp [g]
      exact analyticAt_const.mul (analyticAt_cexp.comp (analyticAt_snd.mul analyticAt_const))
    have hmap : AnalyticAt ℂ (fun p : E × ℂ => (p.1, c + g p.2)) (a, (t : ℂ)) :=
      analyticAt_fst.prod (analyticAt_const.add hg)
    exact (hg.mul analyticAt_const).mul ((hh _ hs).fun_comp_of_eq hmap rfl)
  have hsph : ({a} : Set E).prod (sphere c r) ⊆ {p | AnalyticAt ℂ h p} := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    exact hh (x, z) ⟨(mem_singleton_iff.mp hx).symm ▸ ha, hz⟩
  obtain ⟨W, Q, hWo, _, haW, hQ, hW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere c r) (isOpen_analyticAt ℂ h) hsph
  have hxcont : ∀ x ∈ W, Continuous (fun t : ℝ => H (x, (t : ℂ))) := by
    intro x hx
    apply continuous_iff_continuousAt.mpr
    intro t
    have hmaps : (x, c + g (t : ℂ)) ∈ W.prod Q :=
      ⟨hx, hQ (by rw [hcurve]; exact circleMap_mem_sphere c hr.le t)⟩
    have han := hW hmaps
    have hgcont : Continuous (fun t : ℝ => g (t : ℂ)) := by dsimp [g]; fun_prop
    have hmap : ContinuousAt (fun y : ℝ => (x, c + g (y : ℂ))) t :=
      continuousAt_const.prodMk (continuousAt_const.add hgcont.continuousAt)
    exact (hgcont.continuousAt.mul continuousAt_const).mul (han.continuousAt.comp_of_eq hmap rfl)
  let F : ℝ → E → ℂ := fun t x => ∫ y in (0 : ℝ)..t, H (x, (y : ℂ))
  let T : Set ℝ := {t | AnalyticAt ℂ (F t) a}
  have hloc : ∀ (t : ℝ), ∀ᶠ s in 𝓝 t, s ∈ T ↔ t ∈ T := by
    intro t
    obtain ⟨δ, hδ, hδa⟩ := analyticIntervalLocal (hGa t)
    filter_upwards [ball_mem_nhds t hδ] with s hs
    have hI := hδa t (mem_ball_self hδ) s hs
    have heq : (fun x => F t x + ∫ y in t..s, H (x, (y : ℂ))) =ᶠ[𝓝 a] F s := by
      filter_upwards [hWo.mem_nhds (haW (mem_singleton a))] with x hx
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hxcont x hx).intervalIntegrable 0 t) ((hxcont x hx).intervalIntegrable t s)
    constructor
    · intro hs
      have heq' : (fun x => F s x - ∫ y in t..s, H (x, (y : ℂ))) =ᶠ[𝓝 a] F t := by
        filter_upwards [heq] with x hx
        rw [← hx, add_sub_cancel_right]
      exact ((show AnalyticAt ℂ (F s) a from hs).sub hI).congr heq'
    · intro ht
      exact ((show AnalyticAt ℂ (F t) a from ht).add hI).congr heq
  have hTo : IsOpen T := isOpen_iff_mem_nhds.mpr fun t ht => (hloc t).mono fun _ hs => hs.mpr ht
  have hTc : IsClosed T := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht =>
    (hloc t).mono fun _ hs h => ht (hs.mp h))
  have hT0 : (0 : ℝ) ∈ T := by
    simpa [T, F] using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) a)
  have hTall := (isClopen_iff.mp ⟨hTc, hTo⟩).resolve_left (nonempty_iff_ne_empty.mp ⟨0, hT0⟩)
  have hlast : AnalyticAt ℂ (F (2 * Real.pi)) a := by
    change 2 * Real.pi ∈ T
    rw [hTall]
    exact mem_univ _
  have he : (fun x => ∮ z in C(c, r), h (x, z)) = F (2 * Real.pi) := by
    funext x
    unfold circleIntegral F
    apply intervalIntegral.integral_congr
    intro t _
    simp only [deriv_circleMap, smul_eq_mul, H, hcurve]
    have hg0 : g (t : ℂ) = circleMap 0 r t := by simp [circleMap, g]
    rw [hg0]
  rwa [he]

end ParameterIntegrals

-- The logarithmic derivative computes weighted sums over the roots with multiplicity.
set_option maxHeartbeats 1500000 in
private theorem rootMoment {c : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (hfn : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∃ (S : Finset ℂ) (m : ℂ → ℕ),
      (∀ z, z ∈ S ↔ z ∈ ball c r ∧ f z = 0) ∧
      (∀ z ∈ S, 0 < m z) ∧
      ∀ (v : ℂ → ℂ), AnalyticOnNhd ℂ v (closedBall c r) →
        (2 * ↑Real.pi * I : ℂ)⁻¹ * (∮ z in C(c, r), v z * logDeriv f z) =
          ∑ w ∈ S, (m w : ℂ) * v w := by
  classical
  let D := MeromorphicOn.divisor f (closedBall c r)
  have hD := D.finiteSupport (isCompact_closedBall c r)
  let S := hD.toFinset
  have hd : ∀ z, z ∈ S ↔ D z ≠ 0 := fun z => hD.mem_toFinset
  obtain ⟨b, hb⟩ := (NormedSpace.sphere_nonempty (x := c)).mpr hr.le
  have hb' := sphere_subset_closedBall hb
  have ho : ∀ z ∈ closedBall c r, meromorphicOrderAt f z ≠ ⊤ := fun z hz =>
    hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall c r |>.isPreconnected) hb' hz
      (by rw [(hf b hb').meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hfn b hb)]
          exact WithTop.zero_ne_top)
  have hd0 : ∀ z ∈ closedBall c r, D z = 0 ↔ f z ≠ 0 := by
    intro z hz
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz, WithTop.untop₀_eq_zero]
    simpa [ho z hz] using (hf z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff
  have hS : ∀ z, z ∈ S ↔ z ∈ ball c r ∧ f z = 0 := by
    intro z
    constructor
    · intro hz
      have hzc := D.supportWithinDomain ((hd z).mp hz)
      have hzf : f z = 0 := not_ne_iff.mp (mt (hd0 z hzc).mpr ((hd z).mp hz))
      refine ⟨mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hzc) ?_), hzf⟩
      exact fun hz' => hfn z (mem_sphere.mpr hz') hzf
    · rintro ⟨hz, hzf⟩
      exact (hd z).mpr (mt (hd0 z (ball_subset_closedBall hz)).mp (not_ne_iff.mpr hzf))
  let m : ℂ → ℕ := fun z => (D z).toNat
  have hm : ∀ z, (m z : ℤ) = D z := fun z =>
    Int.toNat_of_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z)
  refine ⟨S, m, hS, fun z hz => ?_, fun v hv => ?_⟩
  · have hn := (hd z).mp hz
    rw [← hm z] at hn
    exact Nat.pos_of_ne_zero (by exact_mod_cast hn)
  obtain ⟨g, hg, hgn, hfg⟩ := hf.meromorphicOn.extract_zeros_poles
    (fun z => ho z z.property) hD
  let P : ℂ → ℂ := fun w => ∏ z ∈ S, (w - z) ^ m z
  have hprod : (∏ᶠ u, (· - u) ^ D u : ℂ → ℂ) = P := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    · ext w
      simp only [P, Finset.prod_apply, Pi.pow_apply, ← hm, zpow_natCast]
    · intro z hz
      by_contra hn
      have hDz : D z = 0 := not_ne_iff.mp (mt (hd z).mpr hn)
      exact hz (by simp [hDz])
  rw [hprod] at hfg
  have hp : AnalyticOnNhd ℂ P univ := Finset.analyticOnNhd_fun_prod S
    (fun z hz => fun w hw => by fun_prop)
  let q : ℂ → ℂ := P * g
  have hq : AnalyticOnNhd ℂ q (closedBall c r) := (hp.mono (subset_univ _)).mul hg
  have heq : EqOn f q (ball c r) := by
    intro z hz
    have he := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hfg z (ball_subset_closedBall hz)
    have hev : f =ᶠ[𝓝[≠] z] q := by
      filter_upwards [he, eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds hz)]
        with w hw hw'
      rcases hw with h | h
      · simpa [q, smul_eq_mul] using h
      · exact (h (ball_subset_closedBall hw')).elim
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hf z (ball_subset_closedBall hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hq z (ball_subset_closedBall hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have heqD : EqOn (deriv f) (deriv q) (ball c r) :=
    fun z hz => (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hclose : closedBall c r ⊆ closure (ball c r) := by rw [closure_ball c hr.ne']
  have heq' := heq.of_subset_closure hf.continuousOn hq.continuousOn ball_subset_closedBall hclose
  have heqD' := heqD.of_subset_closure (hf.deriv.continuousOn) (hq.deriv.continuousOn)
    ball_subset_closedBall hclose
  let H : ℂ → ℂ := fun w => v w * logDeriv g w
  have hH : AnalyticOnNhd ℂ H (closedBall c r) := hv.mul (fun w hw =>
    (hg w hw).deriv.div (hg w hw) (hgn ⟨w, hw⟩))
  let J : ℂ → ℂ → ℂ := fun z w => (m z : ℂ) • ((w - z)⁻¹ • v w)
  have hJs : ∀ z ∈ S, CircleIntegrable (J z) c r := by
    intro z hz
    have hzc := (hS z).mp hz |>.1
    apply ContinuousOn.circleIntegrable hr.le
    have hne : ∀ w ∈ sphere c r, w - z ≠ 0 := by
      intro w hw
      apply sub_ne_zero.mpr
      rintro rfl
      exact (mem_ball.mp hzc).ne (mem_sphere.mp hw)
    have hdif : Continuous (fun w : ℂ => w - z) := continuous_id.sub continuous_const
    exact (continuousOn_const (c := (m z : ℂ))).smul
      ((hdif.continuousOn.inv₀ hne).smul (hv.continuousOn.mono sphere_subset_closedBall))
  have hOn : EqOn (fun w => v w * logDeriv f w)
      (fun w => H w + ∑ z ∈ S, J z w) (sphere c r) := by
    intro w hw
    have hwc := sphere_subset_closedBall hw
    have hpne : ∀ z ∈ S, w - z ≠ 0 := by
      intro z hz
      apply sub_ne_zero.mpr
      rintro rfl
      exact (mem_ball.mp ((hS w).mp hz).1).ne (mem_sphere.mp hw)
    have hpn : P w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z hz => pow_ne_zero _ (hpne z hz)
    have hlog : logDeriv P w = ∑ z ∈ S, (m z : ℂ) * (w - z)⁻¹ := by
      unfold P
      have h := logDeriv_prod (𝕜 := ℂ) (s := S) (x := w)
        (f := fun z w => (w - z) ^ m z)
        (fun z hz => pow_ne_zero _ (hpne z hz)) (fun z _ => by fun_prop)
      rw [h]
      apply Finset.sum_congr rfl
      intro z hz
      rw [logDeriv_fun_pow (f := fun q : ℂ => q - z) (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    change v w * logDeriv f w = v w * logDeriv g w + ∑ z ∈ S, J z w
    have hlfq : logDeriv f w = logDeriv q w := by
      simp only [logDeriv_apply, heqD' hwc, heq' hwc]
    rw [hlfq, show logDeriv q w = _ from logDeriv_mul w hpn (hgn ⟨w, hwc⟩)
        (hp w (mem_univ _)).differentiableAt (hg w hwc).differentiableAt, hlog,
      mul_add, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [J, smul_eq_mul]
    ring
  have hHd : DiffContOnCl ℂ H (ball c r) := by
    refine ⟨hH.differentiableOn.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball c hr.ne']
    exact hH.continuousOn
  have hvd : DiffContOnCl ℂ v (ball c r) := by
    refine ⟨hv.differentiableOn.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball c hr.ne']
    exact hv.continuousOn
  have hI : ∀ z ∈ S, (∮ w in C(c, r), J z w) = (2 * ↑Real.pi * I : ℂ) * ((m z : ℂ) * v z) := by
    intro z hz
    change (∮ w in C(c, r), (m z : ℂ) • ((w - z)⁻¹ • v w)) = _
    rw [circleIntegral.integral_smul, hvd.circleIntegral_sub_inv_smul ((hS z).mp hz).1]
    simp only [smul_eq_mul]
    ring
  rw [circleIntegral.integral_congr hr.le hOn, circleIntegral.integral_add,
    hHd.circleIntegral_eq_zero hr.le, zero_add, circleIntegral.integral_fun_sum hJs,
    Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [hI z hz, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero : (2 * ↑Real.pi * I : ℂ) ≠ 0), one_mul]
  · exact (hH.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  · rw [show (fun z => ∑ i ∈ S, J i z) = ∑ i ∈ S, J i by
      funext z
      simp only [Finset.sum_apply]]
    exact CircleIntegrable.sum S hJs

set_option maxHeartbeats 1500000 in
private theorem analyticSymmetricFromMoments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {p : ℕ → E → ℂ} (hp : ∀ n, AnalyticOnNhd ℂ (p n) U) :
    ∀ n : ℕ, ∃ e : E → ℂ, AnalyticOnNhd ℂ e U ∧
      ∀ x ∈ U, ∀ (ι : Type) [Fintype ι] (v : ι → ℂ),
        (∀ m, p m x = ∑ i, v i ^ m) →
        e x = MvPolynomial.eval v (MvPolynomial.esymm ι ℂ n) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨1, analyticOnNhd_const, fun _ _ _ _ _ _ => by simp [MvPolynomial.esymm_zero]⟩
    let s := (Finset.HasAntidiagonal.antidiagonal n).filter (fun a => a.1 < n)
    have hz : ∀ a : s, a.val.1 < n := fun a => (Finset.mem_filter.mp a.property).2
    choose e he using fun a : s => ih a.val.1 (hz a)
    let g : E → ℂ := fun x => (n : ℂ)⁻¹ * (-1) ^ (n + 1) *
      ∑ a : s, (-1 : ℂ) ^ a.val.1 * e a x * p a.val.2 x
    refine ⟨g, ?_, fun x hx ι _ v hv => ?_⟩
    · exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun a _ =>
        (analyticOnNhd_const.mul (he a).1).mul (hp a.val.2))
    · have H := congrArg (MvPolynomial.eval v) (MvPolynomial.mul_esymm_eq_sum ι ℂ n)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
        MvPolynomial.psum, MvPolynomial.eval_X] at H
      have hs : (∑ a : s, (-1 : ℂ) ^ a.val.1 * e a x * p a.val.2 x) =
          ∑ a ∈ s, (-1 : ℂ) ^ a.1 * MvPolynomial.eval v (MvPolynomial.esymm ι ℂ a.1) *
            ∑ i, v i ^ a.2 := by
        rw [← Finset.sum_attach s]
        apply Finset.sum_congr rfl
        intro a ha
        rw [(he a).2 x hx ι v hv, hv]
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      change _ * _ * _ = _
      rw [hs, mul_assoc, ← H, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]

private theorem eval_esymm_card {ι : Type} [Fintype ι] (v : ι → ℂ) :
    MvPolynomial.eval v (MvPolynomial.esymm ι ℂ (Fintype.card ι)) = ∏ i, v i := by
  classical
  rw [MvPolynomial.esymm, ← Finset.card_univ, Finset.powersetCard_self]
  simp

set_option maxHeartbeats 1500000 in
private theorem localScalarElimination
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    {k : ℕ} (f : Fin k → E × ℂ → ℂ) (j : Fin k)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (U.prod (closedBall c r)))
    (hj : ∀ x ∈ U, ∀ z ∈ sphere c r, f j (x, z) ≠ 0) :
    ∃ (W : Set E) (l : ℕ) (g : Fin l → E → ℂ),
      IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧ (∀ i, AnalyticOnNhd ℂ (g i) W) ∧
        ∀ x ∈ W, (∃ z ∈ ball c r, ∀ i, f i (x, z) = 0) ↔ ∀ i, g i x = 0 := by
  classical
  let fj : E × ℂ → ℂ := f j
  let d : E × ℂ → ℂ := fun p => fderiv ℂ fj p (0, 1)
  have hd : AnalyticOnNhd ℂ d (U.prod (closedBall c r)) := fun p hp =>
    (ContinuousLinearMap.apply ℂ ℂ ((0, 1) : E × ℂ)).analyticAt _ |>.comp
      ((hf j p hp).fderiv)
  have hs : ∀ x ∈ U, ∀ z ∈ closedBall c r,
      deriv (fun w => fj (x, w)) z = d (x, z) := by
    intro x hx z hz
    have hxi : HasDerivAt (fun w : ℂ => (x, w)) (0, 1) z :=
      (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
    exact (((hf j (x, z) ⟨hx, hz⟩).differentiableAt.hasFDerivAt).comp_hasDerivAt z hxi).deriv
  let J : E × ℂ → ℂ := fun p => d p / fj p
  have hJ : AnalyticOnNhd ℂ J (U.prod (sphere c r)) := fun p hp =>
    (hd p ⟨hp.1, sphere_subset_closedBall hp.2⟩).div
      (hf j p ⟨hp.1, sphere_subset_closedBall hp.2⟩) (hj p.1 hp.1 p.2 hp.2)
  let M : (E × ℂ → ℂ) → (E → ℂ) := fun v x =>
    (2 * ↑Real.pi * I : ℂ)⁻¹ * ∮ z in C(c, r), v (x, z) * J (x, z)
  have hM : ∀ v, AnalyticOnNhd ℂ v (U.prod (closedBall c r)) → AnalyticOnNhd ℂ (M v) U := by
    intro v hv
    exact analyticOnNhd_const.mul
      (analyticCircleIntegral hr ((hv.mono (prod_mono_right sphere_subset_closedBall)).mul hJ))
  have hslice : ∀ (v : E × ℂ → ℂ), AnalyticOnNhd ℂ v (U.prod (closedBall c r)) → ∀ x ∈ U,
      AnalyticOnNhd ℂ (fun z => v (x, z)) (closedBall c r) := by
    intro v hv x hx z hz
    exact (hv (x, z) ⟨hx, hz⟩).comp (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (x, w)) z)
  have hroot : ∀ x ∈ U, ∃ (S : Finset ℂ) (m : ℂ → ℕ),
      (∀ z, z ∈ S ↔ z ∈ ball c r ∧ fj (x, z) = 0) ∧
      (∀ z ∈ S, 0 < m z) ∧
      ∀ (v : E × ℂ → ℂ), AnalyticOnNhd ℂ v (U.prod (closedBall c r)) →
        M v x = ∑ z ∈ S, (m z : ℂ) * v (x, z) := by
    intro x hx
    obtain ⟨S, m, hS, hm, hmoment⟩ := rootMoment (f := fun z => fj (x, z))
      hr (hslice fj (hf j) x hx) (hj x hx)
    refine ⟨S, m, hS, hm, fun v hv => ?_⟩
    refine Eq.trans (congrArg (fun u : ℂ => (2 * ↑Real.pi * I : ℂ)⁻¹ * u)
      (circleIntegral.integral_congr hr.le ?_))
      (hmoment (fun z => v (x, z)) (hslice v hv x hx))
    intro z hz
    simp only [J, logDeriv_apply, hs x hx z (sphere_subset_closedBall hz)]
  choose S m hS hm hmoment using hroot
  let N : ℕ := ∑ z ∈ S a ha, m a ha z
  have hcount : ∀ x (hx : x ∈ U), M 1 x = ((∑ z ∈ S x hx, m x hx z : ℕ) : ℂ) := by
    intro x hx
    simpa using (hmoment x hx 1 analyticOnNhd_const)
  let W := U ∩ (M 1) ⁻¹' ball (N : ℂ) 1
  have hWo : IsOpen W := (hM 1 analyticOnNhd_const).continuousOn.isOpen_inter_preimage
    hU isOpen_ball
  have haW : a ∈ W := by
    refine ⟨ha, ?_⟩
    change M 1 a ∈ ball (N : ℂ) 1
    have h : M 1 a = (N : ℂ) := hcount a ha
    rw [h]
    exact mem_ball_self zero_lt_one
  have hW : ∀ x (hx : x ∈ W), (∑ z ∈ S x hx.1, m x hx.1 z) = N := by
    intro x hx
    let C : ℕ := ∑ z ∈ S x hx.1, m x hx.1 z
    have hh : dist (C : ℂ) (N : ℂ) < 1 := by
      rw [show (C : ℂ) = M 1 x from (hcount x hx.1).symm]
      exact mem_ball.mp hx.2
    rw [← Int.cast_natCast (R := ℂ) C, ← Int.cast_natCast (R := ℂ) N, dist_eq_norm,
      ← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_one,
      Int.cast_lt, Int.abs_lt_one_iff] at hh
    exact_mod_cast sub_eq_zero.mp hh
  -- A polynomial with the defining functions as coefficients encodes their common zeros.
  let G : E × ℂ → Polynomial ℂ := fun p =>
    ∑ i : Fin k, Polynomial.monomial i.val (f i p)
  let q : ℂ → E × ℂ → ℂ := fun t p => (G p).eval t
  have hq : ∀ t, AnalyticOnNhd ℂ (q t) (U.prod (closedBall c r)) := by
    intro t
    simpa only [q, G, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using
      (Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => (hf i).mul
        (analyticOnNhd_const (v := t ^ (i : ℕ))))
  let l := N * k + 1
  let t : Fin l → ℂ := fun i => (i.val : ℂ)
  have hti : Injective t := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℂ) hij)
  have hg : ∀ i : Fin l, ∃ g : E → ℂ, AnalyticOnNhd ℂ g U ∧
      ∀ x (hx : x ∈ W), g x = ∏ z ∈ S x hx.1, (q (t i) (x, z)) ^ m x hx.1 z := by
    intro i
    let p : ℕ → E → ℂ := fun n => M (fun z => q (t i) z ^ n)
    have hpa (n : ℕ) : AnalyticOnNhd ℂ (p n) U :=
      hM (fun z : E × ℂ => q (t i) z ^ n) ((hq (t i)).pow n)
    obtain ⟨g, hga, hge⟩ := analyticSymmetricFromMoments
      (E := E) (U := U) (p := p) hpa N
    refine ⟨g, hga, fun x hx => ?_⟩
    let T := S x hx.1
    let b := m x hx.1
    let ι := Σ z : T, Fin (b z)
    letI : Fintype ι := inferInstanceAs (Fintype (Σ z : T, Fin (b z)))
    let value : ι → ℂ := fun b => q (t i) (x, b.1)
    have hcard : Fintype.card ι = N := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact (Finset.sum_coe_sort (s := T) (f := b)).trans (hW x hx)
    have hp : ∀ n, p n x = ∑ i : ι, value i ^ n := by
      intro n
      change M (fun z : E × ℂ => q (t i) z ^ n) x = _
      rw [hmoment x hx.1 (fun z : E × ℂ => q (t i) z ^ n) ((hq (t i)).pow n),
        Fintype.sum_sigma]
      refine (Finset.sum_coe_sort (s := T) (f := fun z =>
        (b z : ℂ) * q (t i) (x, z) ^ n)).symm.trans ?_
      simp [value, nsmul_eq_mul]
    calc
      g x = MvPolynomial.eval value (MvPolynomial.esymm ι ℂ N) := hge x hx.1 ι value hp
      _ = MvPolynomial.eval value (MvPolynomial.esymm ι ℂ (Fintype.card ι)) :=
        congrArg (fun n => MvPolynomial.eval value (MvPolynomial.esymm ι ℂ n)) hcard.symm
      _ = ∏ z ∈ T, (q (t i) (x, z)) ^ b z := by
        rw [eval_esymm_card, Fintype.prod_sigma]
        refine Eq.trans ?_ (Finset.prod_coe_sort (s := T)
          (f := fun z => q (t i) (x, z) ^ b z))
        simp [value]
  choose g hga hge using hg
  refine ⟨W, l, g, hWo, haW, inter_subset_left, fun i => (hga i).mono inter_subset_left,
    fun x hx => ?_⟩
  have hG0 : ∀ z, G (x, z) = 0 ↔ ∀ i, f i (x, z) = 0 := by
    intro z
    constructor
    · intro h i
      simpa [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using
        congrArg (fun p : Polynomial ℂ => p.coeff i.val) h
    · intro h
      simp [G, h]
  let Q : Polynomial ℂ := ∏ z ∈ S x hx.1, G (x, z) ^ m x hx.1 z
  have hEval : ∀ i, Q.eval (t i) = g i x := by
    intro i
    change (∏ z ∈ S x hx.1, G (x, z) ^ m x hx.1 z).eval (t i) = g i x
    rw [Polynomial.eval_prod, hge i x hx]
    simp only [q, Polynomial.eval_pow]
  constructor
  · rintro ⟨z, hz, hzf⟩ i
    have hzS := (hS x hx.1 z).mpr ⟨hz, hzf j⟩
    have hQ : Q = 0 := Finset.prod_eq_zero hzS (by
      rw [(hG0 z).mpr hzf, zero_pow (hm x hx.1 z hzS).ne'])
    rw [← hEval i, hQ, Polynomial.eval_zero]
  · intro hg0
    have hdegG : ∀ z, (G (x, z)).natDegree ≤ k := fun z =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ =>
        (Polynomial.natDegree_monomial_le _).trans i.isLt.le)
    have hdeg : Q.natDegree ≤ N * k := by
      calc
        Q.natDegree ≤ ∑ z ∈ S x hx.1, (G (x, z) ^ m x hx.1 z).natDegree :=
          Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ z ∈ S x hx.1, m x hx.1 z * k := Finset.sum_le_sum fun z _ =>
          Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hdegG z))
        _ = N * k := by rw [← Finset.sum_mul, hW x hx]
    have hQ : Q = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hti
      (fun i => (hEval i).trans (hg0 i)) (hdeg.trans_lt (by simp [l]))
    obtain ⟨z, hz, hzQ⟩ := Finset.prod_eq_zero_iff.mp hQ
    have hzf := (hG0 z).mp (eq_zero_of_pow_eq_zero hzQ)
    exact ⟨z, ((hS x hx.1 z).mp hz).1, hzf⟩

end ScalarElimination

private def ZeroChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Set E) (p : E) : Prop :=
  ∃ (W : Set E) (k : ℕ) (f : Fin k → E → ℂ),
    IsOpen W ∧ p ∈ W ∧ (∀ i, AnalyticOnNhd ℂ (f i) W) ∧
      ∀ q ∈ W, q ∈ A ↔ ∀ i, f i q = 0

private theorem ZeroChart.empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : E) : ZeroChart ∅ p := by
  refine ⟨univ, 1, fun _ _ => 1, isOpen_univ, mem_univ _, fun _ => analyticOnNhd_const, ?_⟩
  intro q hq
  simp

private theorem ZeroChart.union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : Set E} {p : E} (hA : ZeroChart A p) (hB : ZeroChart B p) :
    ZeroChart (A ∪ B) p := by
  classical
  obtain ⟨W, k, f, hWo, hpW, hf, hW⟩ := hA
  obtain ⟨V, l, g, hVo, hpV, hg, hV⟩ := hB
  let e := Fintype.equivFin (Fin k × Fin l)
  refine ⟨W ∩ V, Fintype.card (Fin k × Fin l),
    fun i x => f (e.symm i).1 x * g (e.symm i).2 x,
    hWo.inter hVo, ⟨hpW, hpV⟩, fun i => ?_, fun q hq => ?_⟩
  · exact ((hf (e.symm i).1).mono inter_subset_left).mul
      ((hg (e.symm i).2).mono inter_subset_right)
  · rw [mem_union, hW q hq.1, hV q hq.2]
    constructor
    · intro he i
      rcases he with he | he
      · simp [he]
      · simp [he]
    · intro he
      by_cases hqf : ∀ i, f i q = 0
      · exact Or.inl hqf
      · obtain ⟨i, hi⟩ := not_forall.mp hqf
        refine Or.inr (fun j => ?_)
        simpa [mul_eq_zero, hi] using he (e (i, j))

private theorem ZeroChart.finite_union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (A : ι → Set E) (p : E)
    (h : ∀ i ∈ s, ZeroChart (A i) p) : ZeroChart (⋃ i ∈ s, A i) p := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => simpa using ZeroChart.empty p
  | insert i s hi ih =>
    intro h
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem LocalZeros.scalar_fiber {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {A : Set (E × ℂ)} {K : Set ℂ}
    (h : LocalZeros (U.prod univ) A) (hK : IsCompact K) (hAK : A ⊆ U.prod K)
    {a : E} (ha : a ∈ U) : {z : ℂ | (a, z) ∈ A}.Finite := by
  have hf : LocalZeros univ {z : ℂ | (a, z) ∈ A} := by
    have hp : AnalyticOnNhd ℂ (fun z : ℂ => (a, z)) univ := fun z _ => by fun_prop
    have he : (fun z : ℂ => (a, z)) ⁻¹' (U.prod univ) = univ := by
      ext z
      change (a ∈ U ∧ z ∈ (univ : Set ℂ)) ↔ z ∈ univ
      simp [ha]
    rw [← he]
    exact h.pullback hp
  have hcl : IsClosed {z : ℂ | (a, z) ∈ A} := by
    rw [← isOpen_compl_iff]
    simpa only [compl_eq_univ_sdiff] using hf.sdiff_open
  exact hf.complex_finite (hK.of_isClosed_subset hcl fun z hz => (hAK hz).2)

private theorem LocalZeros.chart_scalar_fiber {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {A : Set (E × ℂ)}
    (h : LocalZeros (U.prod univ) A) {a : E} {c : ℂ}
    (hac : (a, c) ∈ A) (hfinite : {z : ℂ | (a, z) ∈ A}.Finite) :
    ∃ r > 0, ZeroChart {x : E | ∃ z ∈ ball c r, (x, z) ∈ A} a := by
  classical
  obtain ⟨N, k, f, hNo, hcN, hNU, hf, heq⟩ := h.2 (a, c) (h.1 hac)
  have hcomp : ∀ i, AnalyticAt ℂ (fun z => f i (a, z)) c := fun i =>
    (hf i (a, c) hcN).comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (a, z)) c)
  have hij : ∃ j, ∀ᶠ z in 𝓝[≠] c, f j (a, z) ≠ 0 := by
    by_contra! hh
    have hevent : ∀ᶠ z in 𝓝 c, ∀ i, f i (a, z) = 0 :=
      Filter.eventually_all.mpr fun i =>
        (hcomp i).eventually_eq_zero_or_eventually_ne_zero.resolve_right (hh i)
    have hNevent : ∀ᶠ z in 𝓝 c, (a, z) ∈ N := by
      have hc : Continuous (fun z : ℂ => (a, z)) := by fun_prop
      exact hc.continuousAt (hNo.mem_nhds hcN)
    have hmem : {z : ℂ | (a, z) ∈ A} ∈ 𝓝 c := by
      filter_upwards [hevent, hNevent] with z hz hzN
      exact (heq (a, z) hzN).2 hz
    exact (infinite_of_mem_nhds c hmem).not_finite hfinite
  obtain ⟨j, hj⟩ := hij
  rw [eventually_nhdsWithin_iff] at hj
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp hj
  obtain ⟨t, ht, ht'⟩ := Metric.mem_nhds_iff.mp (hNo.mem_nhds hcN)
  let r := min s t / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r < s := by dsimp [r]; have := min_le_left s t; linarith
  have hrt : r < t := by dsimp [r]; have := min_le_right s t; linarith
  have hprod : (ball a r).prod (closedBall c r) ⊆ N := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    apply ht'
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hx).trans hrt, (mem_closedBall.mp hz).trans_lt hrt⟩
  have hnonzero : IsOpen (N ∩ {p | f j p ≠ 0}) := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    exact inter_mem (hNo.mem_nhds hp.1) ((hf j p hp.1).continuousAt.eventually_ne hp.2)
  have hcenter : ({a} : Set E).prod (sphere c r) ⊆ N ∩ {p | f j p ≠ 0} := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hxa : x = a := hx
    subst x
    have hd := mem_sphere.mp hz
    have hzc : z ≠ c := by intro h; subst z; simp at hd; linarith
    exact ⟨hprod ⟨mem_ball_self hr, sphere_subset_closedBall hz⟩,
      hs' (mem_ball.mpr (hd.trans_lt hrs)) hzc⟩
  obtain ⟨P, Q, hPo, _, haP, hQ, hPQ⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) hnonzero hcenter
  let T := P ∩ ball a r
  have hTo : IsOpen T := hPo.inter isOpen_ball
  have haT : a ∈ T := ⟨haP (mem_singleton a), mem_ball_self hr⟩
  have hTN : T.prod (closedBall c r) ⊆ N := fun _ hp => hprod ⟨hp.1.2, hp.2⟩
  obtain ⟨W, l, g, hWo, haW, hWT, hg, hW⟩ :=
    localScalarElimination hTo haT hr f j (fun i => (hf i).mono hTN)
      (fun x hx z hz => (hPQ ⟨hx.1, hQ hz⟩).2)
  refine ⟨r, hr, W, l, g, hWo, haW, hg, fun x hx => (Iff.trans ?_ (hW x hx))⟩
  exact exists_congr fun z => and_congr_right fun hz =>
    heq (x, z) (hTN ⟨hWT hx, ball_subset_closedBall hz⟩)

private theorem LocalZeros.scalar_projection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {A : Set (E × ℂ)} {K : Set ℂ}
    (h : LocalZeros (U.prod univ) A) (hU : IsOpen U) (hK : IsCompact K)
    (hAK : A ⊆ U.prod K) : LocalZeros U (Prod.fst '' A) := by
  classical
  refine ⟨fun x ⟨p, hp, hpx⟩ => hpx ▸ (hAK hp).1, fun a ha => ?_⟩
  let F : Set ℂ := {z | (a, z) ∈ A}
  have hF : F.Finite := h.scalar_fiber hK hAK ha
  have hloc : ∀ z : F, ∃ r > 0,
      ZeroChart {x : E | ∃ w ∈ ball (z : ℂ) r, (x, w) ∈ A} a :=
    fun z => h.chart_scalar_fiber z.property hF
  choose r hr hchart using hloc
  let B : Set ℂ := ⋃ z : F, ball (z : ℂ) (r z)
  have hBo : IsOpen B := isOpen_iUnion fun _ => isOpen_ball
  have hFB : F ⊆ B := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩
  have hK' : IsCompact (K \ B) := hK.diff hBo
  have h_center : ({a} : Set E).prod (K \ B) ⊆ (U.prod univ) \ A := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hxa : x = a := hx
    subst x
    exact ⟨⟨ha, mem_univ _⟩, fun hzA => hz.2 (hFB hzA)⟩
  obtain ⟨P, Q, hPo, _, haP, hQ, hPQ⟩ :=
    generalized_tube_lemma isCompact_singleton hK' h.sdiff_open h_center
  letI := hF.fintype
  let C : F → Set E := fun z => {x | ∃ w ∈ ball (z : ℂ) (r z), (x, w) ∈ A}
  have hchart' := ZeroChart.finite_union Finset.univ C a fun z _ => hchart z
  obtain ⟨W, l, g, hWo, haW, hg, hW⟩ := hchart'
  let W' := W ∩ P ∩ U
  refine ⟨W', l, g, (hWo.inter hPo).inter hU, ⟨⟨haW, haP (mem_singleton _)⟩, ha⟩,
    inter_subset_right, fun i => (hg i).mono (inter_subset_left.trans inter_subset_left),
    fun x hx => (Iff.trans ?_ (hW x hx.1.1))⟩
  simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and]
  constructor
  · rintro ⟨⟨_, z⟩, hz, rfl⟩
    have hzB : z ∈ B := by
      by_contra hzb
      exact (hPQ ⟨hx.1.2, hQ ⟨(hAK hz).2, hzb⟩⟩).2 hz
    obtain ⟨w, hw⟩ := mem_iUnion.mp hzB
    exact ⟨w, z, hw, hz⟩
  · rintro ⟨w, z, _, hz⟩
    exact ⟨(x, z), hz, rfl⟩

private theorem boundedCoordinateProjection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {K : Set ℂ} (hK : IsCompact K) :
    ∀ (m : ℕ) (A : Set (E × (Fin m → ℂ))),
      LocalZeros (U.prod univ) A →
      (∀ p ∈ A, ∀ i, p.2 i ∈ K) →
      LocalZeros U (Prod.fst '' A) ∧ ∀ x ∈ U, {y : Fin m → ℂ | (x, y) ∈ A}.Finite := by
  classical
  intro m
  induction m with
  | zero =>
    intro A h _
    have ha : AnalyticOnNhd ℂ (fun x : E => (x, (0 : Fin 0 → ℂ))) univ :=
      fun x _ => by fun_prop
    have he : (fun x : E => (x, (0 : Fin 0 → ℂ))) ⁻¹' A = Prod.fst '' A := by
      ext x
      constructor
      · intro hx
        exact ⟨(x, 0), hx, rfl⟩
      · rintro ⟨⟨y, z⟩, hz, rfl⟩
        have : z = 0 := Subsingleton.elim _ _
        subst z
        exact hz
    have hu : (fun x : E => (x, (0 : Fin 0 → ℂ))) ⁻¹' (U.prod univ) = U := by
      ext x
      change (x ∈ U ∧ (0 : Fin 0 → ℂ) ∈ (univ : Set (Fin 0 → ℂ))) ↔ x ∈ U
      simp
    rw [← he, ← hu]
    exact ⟨h.pullback ha, fun _ _ => Set.toFinite _⟩
  | succ m ih =>
    intro A h hbound
    let S := E × (Fin m → ℂ)
    let L : S × ℂ →ₗ[ℂ] E × (Fin (m + 1) → ℂ) :=
      { toFun := fun p => (p.1.1, Fin.cons p.2 p.1.2)
        map_add' := by
          intro p q
          refine Prod.ext rfl (funext fun i => ?_)
          exact Fin.cases rfl (fun _ => rfl) i
        map_smul' := by
          intro b p
          refine Prod.ext rfl (funext fun i => ?_)
          exact Fin.cases rfl (fun _ => rfl) i }
    let g : S × ℂ → E × (Fin (m + 1) → ℂ) := L
    have hG : ∀ p : S × ℂ, g p = (p.1.1, Fin.cons p.2 p.1.2) := fun _ => rfl
    have hg : AnalyticOnNhd ℂ g univ := fun p _ =>
      L.toContinuousLinearMap.analyticAt p
    let U' : Set S := U.prod univ
    let A' : Set (S × ℂ) := g ⁻¹' A
    let Z : Set S := Prod.fst '' A'
    have hU' : IsOpen U' := hU.prod isOpen_univ
    have he : g ⁻¹' (U.prod univ) = U'.prod univ := by
      ext p
      change (g p).1 ∈ U ∧ (g p).2 ∈ (univ : Set (Fin (m + 1) → ℂ)) ↔
        (p.1.1 ∈ U ∧ p.1.2 ∈ (univ : Set (Fin m → ℂ))) ∧ p.2 ∈ (univ : Set ℂ)
      simp [hG]
    have hA' : LocalZeros (U'.prod univ) A' := he ▸ h.pullback hg
    have hAK : A' ⊆ U'.prod K := by
      intro p hp
      have hp' : g p ∈ A := hp
      exact ⟨⟨(h.1 hp').1, mem_univ _⟩, by
        simpa [hG] using hbound (g p) hp' 0⟩
    have hZbound : ∀ p ∈ Z, ∀ i, p.2 i ∈ K := by
      rintro p ⟨q, hq, rfl⟩ i
      have hq' : g q ∈ A := hq
      simpa [hG] using hbound (g q) hq' i.succ
    obtain ⟨hZ, hZfin⟩ := ih Z (hA'.scalar_projection hU' hK hAK) hZbound
    have hZe : Prod.fst '' Z = Prod.fst '' A := by
      ext x
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨g p, hp, rfl⟩
      · rintro ⟨⟨y, w⟩, hw, rfl⟩
        refine ⟨(y, Fin.tail w), ⟨((y, Fin.tail w), w 0), ?_, rfl⟩, rfl⟩
        change g ((y, Fin.tail w), w 0) ∈ A
        rwa [hG, Fin.cons_self_tail]
    refine ⟨hZe ▸ hZ, fun x hx => ?_⟩
    let F : Set (Fin m → ℂ) := {y | (x, y) ∈ Z}
    let G : (Fin m → ℂ) → Set (Fin (m + 1) → ℂ) := fun y =>
      (fun z : ℂ => Fin.cons z y) '' {z | ((x, y), z) ∈ A'}
    have hf : F.Finite := hZfin x hx
    have hgf : ∀ y ∈ F, (G y).Finite := fun y _ =>
      (hA'.scalar_fiber hK hAK (show (x, y) ∈ U' from ⟨hx, mem_univ _⟩)).image _
    refine (hf.biUnion hgf).subset fun w hw => ?_
    have hw' : ((x, Fin.tail w), w 0) ∈ A' := by
      change g ((x, Fin.tail w), w 0) ∈ A
      rwa [hG, Fin.cons_self_tail]
    exact mem_iUnion₂.mpr ⟨Fin.tail w, ⟨((x, Fin.tail w), w 0), hw', rfl⟩,
      w 0, hw', Fin.cons_self_tail w⟩

private theorem ambientProjection {n m : ℕ} {V : Set (ComplexSpace n × ComplexSpace m)}
    (hV : IsAnalyticSetIn (unitProduct n m) V)
    (hv : V ⊆ (openBall n 1).prod (openBall m (1 / 2))) :
    LocalZeros (openBall n 1) (Prod.fst '' V) ∧
      ∀ x ∈ openBall n 1, {y : ComplexSpace m | (x, y) ∈ V}.Finite := by
  let U := openBall n 1
  have hU : IsOpen U := isOpen_ball
  let K := closedBall (0 : ℂ) (1 / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hV' : LocalZeros (U.prod univ) V := by
    refine ⟨fun p hp => ⟨(hv hp).1, mem_univ _⟩, fun p hp => ?_⟩
    by_cases h : p ∈ unitProduct n m
    · obtain ⟨W, k, f, hWo, hpW, hWU, hfa, hf⟩ := hV.2 p h
      exact ⟨W, k, f, hWo, hpW, fun q hq => ⟨(hWU hq).1, mem_univ _⟩, hfa, hf⟩
    · let W := U.prod (closedBall (0 : ComplexSpace m) (1 / 2))ᶜ
      have hW : p ∈ W := by
        refine ⟨hp.1, fun h₂ => h ⟨hp.1, ?_⟩⟩
        exact mem_ball.mpr ((mem_closedBall.mp h₂).trans_lt (by norm_num))
      refine ⟨W, 1, fun _ _ => 1, hU.prod isClosed_closedBall.isOpen_compl,
        hW, fun _ hq => ⟨hq.1, mem_univ _⟩, fun _ => analyticOnNhd_const,
        fun q hq => ?_⟩
      have hn : q ∉ V := fun hqV => hq.2 (ball_subset_closedBall (hv hqV).2)
      simp [hn]
  let e : ComplexSpace m ≃L[ℂ] (Fin m → ℂ) := PiLp.continuousLinearEquiv 2 ℂ _
  let g : (ComplexSpace n × (Fin m → ℂ)) →L[ℂ] (ComplexSpace n × ComplexSpace m) :=
    (ContinuousLinearMap.id ℂ _).prodMap e.symm.toContinuousLinearMap
  let A := g ⁻¹' V
  have hg : ∀ x y, g (x, y) = (x, e.symm y) := fun _ _ => rfl
  have hu : g ⁻¹' (U.prod univ) = U.prod univ := by
    ext ⟨x, y⟩
    change (g (x, y)).1 ∈ U ∧ (g (x, y)).2 ∈ (univ : Set (ComplexSpace m)) ↔
      x ∈ U ∧ y ∈ (univ : Set (Fin m → ℂ))
    simp [hg]
  have ha : LocalZeros (U.prod univ) A := hu ▸ hV'.pullback (fun p _ => g.analyticAt p)
  have hb : ∀ p ∈ A, ∀ i, p.2 i ∈ K := by
    rintro ⟨x, y⟩ hy i
    have hgp : (x, e.symm y) ∈ V := hy
    have hy' : ‖e.symm y‖ < 1 / 2 := by
      simpa [openBall, mem_ball_zero_iff] using (hv hgp).2
    refine mem_closedBall_zero_iff.mpr (le_of_lt ?_)
    exact (show ‖y i‖ ≤ ‖e.symm y‖ from PiLp.norm_apply_le (e.symm y) i).trans_lt hy'
  obtain ⟨hZ, hfin⟩ := boundedCoordinateProjection hU hK m A ha hb
  have hZe : Prod.fst '' A = Prod.fst '' V := by
    ext x
    constructor
    · rintro ⟨⟨y, z⟩, hz, rfl⟩
      exact ⟨(y, e.symm z), hz, rfl⟩
    · rintro ⟨⟨y, z⟩, hz, rfl⟩
      refine ⟨(y, e z), ?_, rfl⟩
      change g (y, e z) ∈ V
      rwa [hg, e.symm_apply_apply]
  refine ⟨hZe ▸ hZ, fun x hx => (hfin x hx).of_injOn ?_ e.injective.injOn⟩
  intro y hy
  change g (x, e y) ∈ V
  rwa [hg, e.symm_apply_apply]
private theorem injection_near_of_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {a : E} (hf : AnalyticAt ℂ f a)
    (hi : Injective (fderiv ℂ f a)) :
    ∃ W : Set E, IsOpen W ∧ a ∈ W ∧ InjOn f W := by
  let D := fderiv ℂ f a
  let R := LinearMap.range D.toLinearMap
  obtain ⟨R', hR'⟩ := R.exists_isCompl
  let L : F →L[ℂ] R := (R.projectionOnto R' hR').toContinuousLinearMap
  have hL : ∀ r : R, L r = r := fun r => Submodule.projectionOnto_apply_left hR' r
  let e : E ≃L[ℂ] R := (LinearEquiv.ofInjective D.toLinearMap hi).toContinuousLinearEquiv
  have hD : L.comp D = e.toContinuousLinearMap := by
    ext x
    exact congrArg Subtype.val (hL ⟨D x, ⟨x, rfl⟩⟩)
  have hg : HasStrictFDerivAt (L ∘ f) e.toContinuousLinearMap a :=
    hD ▸ (L.hasStrictFDerivAt.comp a hf.hasStrictFDerivAt)
  let H := hg.toOpenPartialHomeomorph (L ∘ f)
  refine ⟨H.source, H.open_source, hg.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro x hx y hy he
  exact H.injOn hx hy (congrArg L he)

private theorem finiteFibers_image_interior
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hdim : Module.finrank ℂ E = Module.finrank ℂ F)
    {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty) {f : E → F}
    (hf : AnalyticOnNhd ℂ f U) (hfin : ∀ y, {x ∈ U | f x = y}.Finite) :
    (interior (f '' U)).Nonempty := by
  let D := fderiv ℂ f
  let rk := fun x => Module.finrank ℂ (LinearMap.range (D x).toLinearMap)
  have hrkf : (rk '' U).Finite := (finite_le_nat (Module.finrank ℂ E)).subset
    (fun _ ⟨x, _, hx⟩ => hx ▸ (D x).toLinearMap.finrank_range_le)
  obtain ⟨a, ha, hea⟩ := (hUne.image rk).csSup_mem hrkf
  have hmax : ∀ x ∈ U, rk x ≤ rk a := fun x hx =>
    hea ▸ le_csSup hrkf.bddAbove ⟨x, hx, rfl⟩
  let R := LinearMap.range (D a).toLinearMap
  let K := LinearMap.ker (D a).toLinearMap
  obtain ⟨R', hR'⟩ := R.exists_isCompl
  obtain ⟨K', hK'⟩ := K.exists_isCompl
  let L : F →L[ℂ] R := (R.projectionOnto R' hR').toContinuousLinearMap
  let P : E →L[ℂ] K := (K.projectionOnto K' hK').toContinuousLinearMap
  have hL : ∀ r : R, L r = r := fun r => Submodule.projectionOnto_apply_left hR' r
  have hP : ∀ k : K, P k = k := fun k => Submodule.projectionOnto_apply_left hK' k
  let g : E → R × K := fun x => (L (f x), P x)
  let A : E →L[ℂ] R × K := (L.comp (D a)).prod P
  have hA : Bijective A := by
    constructor
    · apply (injective_iff_map_eq_zero A.toLinearMap).mpr
      intro x hx
      have hx₁ : L (D a x) = 0 := congrArg Prod.fst hx
      have hx₂ : P x = 0 := congrArg Prod.snd hx
      have hxR : D a x ∈ R := ⟨x, rfl⟩
      have hxK : x ∈ K := by
        change D a x = 0
        exact congrArg Subtype.val ((hL ⟨D a x, hxR⟩).symm.trans hx₁)
      exact congrArg Subtype.val ((hP ⟨x, hxK⟩).symm.trans hx₂)
    · rintro ⟨r, k⟩
      obtain ⟨x, hx⟩ := r.property
      refine ⟨x + (↑(k - P x) : E), Prod.ext ?_ ?_⟩
      · change L (D a (x + ↑(k - P x))) = r
        have hzero : D a (↑(k - P x) : E) = 0 := (k - P x).property
        rw [map_add, hzero, add_zero]
        exact (congrArg (fun y : F => L y) hx).trans (hL r)
      · change P (x + ↑(k - P x)) = k
        rw [map_add, hP, add_sub_cancel]
  let e : E ≃L[ℂ] R × K := (LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv
  have hg : ∀ x ∈ U, AnalyticAt ℂ g x := fun x hx =>
    ((L.analyticAt (f x)).comp (hf x hx)).prod (P.analyticAt x)
  have hgd : HasStrictFDerivAt g e.toContinuousLinearMap a :=
    (L.hasStrictFDerivAt.comp a (hf a ha).hasStrictFDerivAt).prodMk P.hasStrictFDerivAt
  let H := hgd.toOpenPartialHomeomorph g
  have hHs : a ∈ H.source := hgd.mem_toOpenPartialHomeomorph_source
  have hHt : g a ∈ H.target := hgd.image_mem_toOpenPartialHomeomorph_target
  have hdim' : Module.finrank ℂ E = Module.finrank ℂ (R × K) := e.toLinearEquiv.finrank_eq
  have hnear : ∀ᶠ x in 𝓝 a, Injective (fderiv ℂ g x) := by
    have heq : fderiv ℂ g a = A := hgd.hasFDerivAt.fderiv
    have hc := ((hg a ha).fderiv).continuousAt
    have hp : 0 < (‖e.symm.toContinuousLinearMap‖ + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hn : ∀ᶠ x in 𝓝 a, ‖fderiv ℂ g x - A‖ < (‖e.symm.toContinuousLinearMap‖ + 1)⁻¹ := by
      have hh := hc (ball_mem_nhds (fderiv ℂ g a) hp)
      filter_upwards [hh] with x hx
      simpa only [mem_preimage, mem_ball, dist_eq_norm, heq] using hx
    filter_upwards [hn] with x hx
    apply (injective_iff_map_eq_zero (fderiv ℂ g x).toLinearMap).mpr
    intro u hu
    by_contra huz
    have hu' : fderiv ℂ g x u = 0 := hu
    have h₁ := (e.symm.toContinuousLinearMap).le_opNorm (A u)
    change ‖e.symm (e u)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖A u‖ at h₁
    rw [e.symm_apply_apply] at h₁
    have h₂ := (fderiv ℂ g x - A).le_opNorm u
    simp only [ContinuousLinearMap.sub_apply, hu', zero_sub, norm_neg] at h₂
    have hnz : 0 < ‖u‖ := norm_pos_iff.mpr huz
    have h₃ : ‖A u‖ < (‖e.symm.toContinuousLinearMap‖ + 1)⁻¹ * ‖u‖ :=
      h₂.trans_lt (mul_lt_mul_of_pos_right hx hnz)
    have h₄ := mul_le_mul_of_nonneg_left h₃.le (norm_nonneg e.symm.toContinuousLinearMap)
    have ht : 0 < ‖e.symm.toContinuousLinearMap‖ + 1 := by positivity
    have hh : ‖e.symm.toContinuousLinearMap‖ * (‖e.symm.toContinuousLinearMap‖ + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one ht]
      linarith
    have h₅ : ‖e.symm.toContinuousLinearMap‖ * ((‖e.symm.toContinuousLinearMap‖ + 1)⁻¹ * ‖u‖) < ‖u‖ := by
      rw [← mul_assoc]
      simpa using mul_lt_mul_of_pos_right hh hnz
    exact (lt_irrefl ‖u‖) (h₁.trans_lt (h₄.trans_lt h₅))
  obtain ⟨W, hW, hWo, haW⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hnear (hU.mem_nhds ha))
  let V := H '' (W ∩ H.source)
  have hVo : IsOpen V := H.isOpen_image_of_subset_source (hWo.inter H.open_source) inter_subset_right
  have haV : g a ∈ V := ⟨a, ⟨haW, hHs⟩, rfl⟩
  have hxV : ∀ y ∈ V, y ∈ H.target ∧ H.symm y ∈ W := by
    rintro y ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨H.map_source hx', (H.left_inv hx').symm ▸ hx⟩
  have hkill : ∀ y ∈ V, ∃ B : R × K →L[ℂ] F,
      HasFDerivAt (f ∘ H.symm) B y ∧ ∀ k : K, B (0, k) = 0 := by
    intro y hy
    obtain ⟨hyt, hyW⟩ := hxV y hy
    have hyU := (hW hyW).2
    have hj := (hW hyW).1
    let e' : E ≃L[ℂ] R × K :=
      ((fderiv ℂ g (H.symm y)).toLinearMap.linearEquivOfInjective hj hdim').toContinuousLinearEquiv
    have hyD : HasFDerivAt H e'.toContinuousLinearMap (H.symm y) :=
      (hg (H.symm y) hyU).differentiableAt.hasFDerivAt
    have hyInv := H.hasFDerivAt_symm hyt hyD
    let B := (D (H.symm y)).comp e'.symm.toContinuousLinearMap
    have hB : HasFDerivAt (f ∘ H.symm) B y :=
      (hf _ hyU).differentiableAt.hasFDerivAt.comp y hyInv
    have hLB : L.comp B = ContinuousLinearMap.fst ℂ R K := by
      have he : (L ∘ (f ∘ H.symm)) =ᶠ[𝓝 y] Prod.fst := by
        filter_upwards [H.open_target.mem_nhds hyt] with z hz
        exact congrArg Prod.fst (H.right_inv hz)
      exact (L.hasFDerivAt.comp y hB).unique
        ((ContinuousLinearMap.fst ℂ R K).hasFDerivAt.congr_of_eventuallyEq he)
    let S := LinearMap.range B.toLinearMap
    have hsS : S ≤ LinearMap.range (D (H.symm y)).toLinearMap := by
      rintro w ⟨v, rfl⟩
      exact ⟨e'.symm v, rfl⟩
    have hsR : Module.finrank ℂ S ≤ Module.finrank ℂ R :=
      (Submodule.finrank_mono hsS).trans (hmax _ hyU)
    let Q : S →ₗ[ℂ] R := L.toLinearMap.comp S.subtype
    have hQs : Surjective Q := by
      intro r
      refine ⟨⟨B (r, 0), ⟨(r, 0), rfl⟩⟩, ?_⟩
      exact DFunLike.congr_fun hLB (r, 0)
    have hQi : Injective Q :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hsR.antisymm (Q.finrank_le_finrank_of_surjective hQs))).mpr hQs
    refine ⟨B, hB, fun k => ?_⟩
    exact congrArg Subtype.val (hQi (show Q ⟨B (0, k), ⟨(0, k), rfl⟩⟩ = Q 0 from
      (DFunLike.congr_fun hLB (0, k)).trans (map_zero Q).symm))
  have hDin : Injective (D a) := by
    apply (injective_iff_map_eq_zero (D a).toLinearMap).mpr
    intro u hu
    by_contra huz
    let k : K := ⟨u, hu⟩
    have hk : k ≠ 0 := fun h => huz (congrArg Subtype.val h)
    let line : ℂ → R × K := fun t => g a + (0, t • k)
    have hline : ∀ t, HasDerivAt line (0, k) t := by
      intro t
      have hd₁ : HasDerivAt (fun _ : ℂ => (0 : R)) 0 t := hasDerivAt_const t 0
      simpa only [line, one_smul, id_eq] using
        (hd₁.prodMk ((hasDerivAt_id t).smul_const k)).const_add (g a)
    have hzero : line 0 = g a := by simp [line]
    have hnb : line ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
      (hline 0).continuousAt.preimage_mem_nhds (hzero ▸ hVo.mem_nhds haV)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnb
    let w := H.symm ∘ line
    have hwd : ∀ t ∈ ball (0 : ℂ) r, HasDerivAt (f ∘ w) 0 t := by
      intro t ht
      obtain ⟨B, hB, hBk⟩ := hkill (line t) (hsub ht)
      exact hBk k ▸ hB.comp_hasDerivAt t (hline t)
    have hwEq : ∀ t ∈ ball (0 : ℂ) r, f (w t) = f (w 0) :=
      fun t ht => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun s hs => (hwd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hwd s hs).deriv) ht (mem_ball_self hr)
    have hwI : InjOn w (ball (0 : ℂ) r) := by
      intro s hs t ht he
      have hst := H.symm.injOn (hxV _ (hsub hs)).1 (hxV _ (hsub ht)).1 he
      have hst' : s • k = t • k := by
        simpa [line] using congrArg Prod.snd hst
      exact smul_left_injective ℂ hk hst'
    have hwM : MapsTo w (ball (0 : ℂ) r) {x ∈ U | f x = f (w 0)} :=
      fun t ht => ⟨(hW (hxV _ (hsub ht)).2).2, hwEq t ht⟩
    exact (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds _ hr)).not_finite
      ((hfin _).of_injOn hwM hwI)
  let e'' : E ≃L[ℂ] F :=
    ((D a).toLinearMap.linearEquivOfInjective hDin hdim).toContinuousLinearEquiv
  have hfd : HasStrictFDerivAt f e''.toContinuousLinearMap a := (hf a ha).hasStrictFDerivAt
  let Q := hfd.toOpenPartialHomeomorph f
  have hQa : a ∈ Q.source := hfd.mem_toOpenPartialHomeomorph_source
  have hQo := Q.isOpen_image_of_subset_source (hU.inter Q.open_source) inter_subset_right
  exact ⟨f a, interior_maximal (image_mono inter_subset_left) hQo ⟨a, ⟨ha, hQa⟩, rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_471245.main := by
  intro n m V hV hdim hv
  obtain ⟨hproj, hfinite⟩ := ambientProjection hV.1 hv
  obtain ⟨r, f, hr, hf, hmap, hfi⟩ := hdim.1
  have h0 : (0 : ComplexSpace n) ∈ openBall n r := mem_ball_self hr
  obtain ⟨W, hWo, h0W, hW⟩ := injection_near_of_fderiv (hf 0 h0) hfi
  let U := W ∩ openBall n r
  have hU : IsOpen U := hWo.inter isOpen_ball
  have hUne : U.Nonempty := ⟨0, h0W, h0⟩
  let g : ComplexSpace n → ComplexSpace n := Prod.fst ∘ f
  have hg : AnalyticOnNhd ℂ g U := fun x hx =>
    (ContinuousLinearMap.fst ℂ (ComplexSpace n) (ComplexSpace m)).analyticAt (f x) |>.comp
      (hf x hx.2)
  have hgfin : ∀ y, {x ∈ U | g x = y}.Finite := by
    intro y
    by_cases hy : y ∈ openBall n 1
    · apply (hfinite y hy).of_injOn (f := Prod.snd ∘ f)
      · intro x hx
        have hxV := hmap hx.1.2
        have he : (f x).1 = y := hx.2
        simpa only [mem_setOf_eq, Function.comp_apply, ← he, Prod.mk.eta] using hxV
      · intro x hx z hz he
        exact hW hx.1.1 hz.1.1 (Prod.ext (hx.2.trans hz.2.symm) he)
    · refine (Set.finite_empty : (∅ : Set (ComplexSpace n)).Finite).subset ?_
      intro x hx
      exact (hy (hx.2 ▸ (hv (hmap hx.1.2)).1)).elim
  have hne := finiteFibers_image_interior rfl hU hUne hg hgfin
  have hgsub : g '' U ⊆ Prod.fst '' V := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨f x, hmap hx.2, rfl⟩
  have hsurj := hproj.full_of_interior
    (convex_ball (0 : ComplexSpace n) 1 |>.isPreconnected)
    (hne.mono (interior_mono hgsub))
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have hx : x.val ∈ Prod.fst '' V := by
      rw [hsurj]
      exact x.property
    obtain ⟨p, hp, he⟩ := hx
    exact ⟨⟨p, hp⟩, Subtype.ext he⟩
  · apply (hfinite x.val x.property).of_injOn (f := fun p : V => p.val.2)
    · intro p hp
      have he := congrArg Subtype.val (mem_singleton_iff.mp hp)
      change p.val.1 = x.val at he
      change (x.val, p.val.2) ∈ V
      rw [← he, Prod.mk.eta]
      exact p.property
    · intro p hp q hq he
      have hp' := congrArg Subtype.val (mem_singleton_iff.mp hp)
      have hq' := congrArg Subtype.val (mem_singleton_iff.mp hq)
      exact Subtype.ext (Prod.ext (hp'.trans hq'.symm) he)
