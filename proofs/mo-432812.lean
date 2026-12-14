import OMAStatements.S_mo_432812

open Asymptotics Filter MeasureTheory MeasureTheory.Measure Set OMA.S_mo_432812
open scoped ContDiff ENNReal Manifold SchwartzMap Topology

namespace OMA.MatrixCoefficients

noncomputable section

private lemma clm_contDiffOn_of_apply
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set X} {n : ℕ∞ω} {A : X → E →L[ℝ] F}
    (h : ∀ u, ContDiffOn ℝ n (fun x => A x u) s) : ContDiffOn ℝ n A s := by
  classical
  let b := Module.finBasis ℝ E
  let c i : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let L i : F →L[ℝ] E →L[ℝ] F :=
    (show F →ₗ[ℝ] E →L[ℝ] F from
      { toFun := fun z => (c i).smulRight z
        map_add' := fun x y => by ext u; simp [smul_add]
        map_smul' := fun a x => by
          ext u
          exact smul_comm (c i u) a x }).mkContinuous ‖c i‖
        (fun z => by change ‖(c i).smulRight z‖ ≤ _; rw [ContinuousLinearMap.norm_smulRight_apply])

  have he : A = fun x => ∑ i, L i (A x (b i)) := by
    funext x
    ext u
    calc
      A x u = A x (∑ i, b.repr u i • b i) := congrArg (A x) (b.sum_repr u).symm
      _ = _ := by simp only [_root_.sum_apply, _root_.map_sum, map_smul]; rfl
  rw [he]
  exact ContDiffOn.sum fun i _ => (L i).contDiff.comp_contDiffOn (h (b i))

private lemma localTestDual : LocalTestDualTheorem := by
  intro E V _ _ _ _ _ _ _ _ _ _ _ s hs f hf a
  obtain ⟨J, hzero, hJ⟩ := hf
  let B (n : ℕ) (d : Fin n → E) (x : E) := a (J n d x)
  have hstep (n : ℕ) (d : Fin n → E) (x : E) (hx : x ∈ s) :
      ∃ D : E →L[ℝ] ℂ, HasFDerivAt (B n d) D x ∧
        ∀ u, D u = B (n + 1) (Fin.cons u d) x := by
    obtain ⟨D, hD, hval⟩ := hJ n d x hx
    let aa : V →L[ℝ] ℂ := a.restrictScalars ℝ
    refine ⟨aa.comp D, (hasFDerivWithinAt_of_isOpen hs hx).mp ?_,
      fun u => congrArg a (hval u)⟩
    apply hasFDerivWithinAt_iff_isLittleOTVS.mpr
    change (fun y => aa (J n d y) - aa (J n d x) - aa (D (y - x))) =o[ℝ; 𝓝[s] x]
      (fun y => y - x)
    simpa only [map_sub] using aa.isBigOTVS_fun_comp.trans_isLittleOTVS hD.isLittleOTVS
  have hfinite (k : ℕ) : ∀ n d, ContDiffOn ℝ (k : ℕ∞ω) (B n d) s := by
    induction k with
    | zero =>
      intro n d
      apply contDiffOn_zero.mpr
      intro x hx
      obtain ⟨D, hD, _⟩ := hstep n d x hx
      exact hD.continuousAt.continuousWithinAt
    | succ k ih =>
      intro n d
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun x hx => ?_, by simp, clm_contDiffOn_of_apply fun u => ?_⟩
      · obtain ⟨D, hD, _⟩ := hstep n d x hx
        exact hD.differentiableAt.differentiableWithinAt
      · apply (ih (n + 1) (Fin.cons u d)).congr
        intro x hx
        obtain ⟨D, hD, hval⟩ := hstep n d x hx
        rw [hD.fderiv, hval]
  exact (contDiffOn_infty.mpr fun k => hfinite k 0 Fin.elim0).congr
    (fun x hx => congrArg a (hzero x hx).symm)

section WeakSmooth

open Asymptotics InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {s : Set E} {f : E → H}

private lemma weakBound {ι : Type*} (z : ι → H)
    (h : ∀ w : H, ∃ C, ∀ i, ‖innerSL ℝ (z i) w‖ ≤ C) :
    ∃ C, ∀ i, ‖z i‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun i => innerSL ℝ (z i)) h
  exact ⟨C, fun i => by simpa using hC i⟩

private lemma weakDerivative (hs : IsOpen s)
    (hf : ∀ w : H, ContDiffOn ℝ ∞ (fun x => innerSL ℝ (f x) w) s)
    (x : E) (hx : x ∈ s) :
    ∃ A : E →L[ℝ] H, HasFDerivAt f A x ∧
      ∀ w u, innerSL ℝ (A u) w = fderiv ℝ (fun y => innerSL ℝ (f y) w) x u := by
  let F (w : H) (y : E) := innerSL ℝ (f y) w
  let D (w : H) := fderiv ℝ (F w)
  have hd (w : H) (y : E) (hy : y ∈ s) : HasFDerivAt (F w) (D w y) y :=
    ((hf w).differentiableOn (by simp) y hy).differentiableAt (hs.mem_nhds hy)
      |>.hasFDerivAt
  have lift (u : E) : ∃ z : H, ∀ w, innerSL ℝ z w = D w x u := by
    let t (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    let q (n : ℕ) : H := (t n)⁻¹ • (f (x + t n • u) - f x)
    have ht : Tendsto t atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htu : Tendsto (fun n => t n • u) atTop (𝓝 0) := by
      simpa using ht.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u))
    have htne (n : ℕ) : t n ≠ 0 := by dsimp [t]; positivity
    have hlim (w : H) : Tendsto (fun n => innerSL ℝ (q n) w) atTop (𝓝 (D w x u)) := by
      have h := (hd w x hx).hasFDerivWithinAt (s := univ) |>.lim
        (c := fun n => (t n)⁻¹) htu (Eventually.of_forall fun _ => mem_univ _)
        (show Tendsto (fun n => (t n)⁻¹ • (t n • u)) atTop (𝓝 u) by
          simpa only [smul_smul, inv_mul_cancel₀ (htne _), one_smul] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u)))
      simpa [q, F, innerSL_apply_apply, inner_sub_left, real_inner_smul_left] using h
    obtain ⟨C, hC⟩ := weakBound q fun w => by
      have h := Metric.isBounded_range_of_tendsto _ (hlim w)
      obtain ⟨M, hM⟩ := h.subset_closedBall (0 : ℝ)
      exact ⟨M, fun n => by simpa using hM (mem_range_self n)⟩
    let L : H →ₗ[ℝ] ℝ :=
      { toFun := fun w => D w x u
        map_add' := fun a b => tendsto_nhds_unique (hlim (a + b))
          (by simpa only [map_add] using (hlim a).add (hlim b))
        map_smul' := fun c a => tendsto_nhds_unique (hlim (c • a))
          (by simpa only [map_smul, RingHom.id_apply] using (hlim a).const_smul c) }
    let ℓ : H →L[ℝ] ℝ := L.mkContinuous C fun w => by
      apply le_of_tendsto (hlim w).norm
      exact Eventually.of_forall fun n =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg w))
    refine ⟨(toDual ℝ H).symm ℓ, fun w => ?_⟩
    exact toDual_symm_apply
  choose z hz using lift
  have sep (a b : H) (h : ∀ w, innerSL ℝ a w = innerSL ℝ b w) : a = b :=
    (toDualMap ℝ H).injective (ContinuousLinearMap.ext h)
  let L : E →ₗ[ℝ] H :=
    { toFun := z
      map_add' := fun u v => sep _ _ fun w => by
        rw [hz, map_add, ← map_add] <;>
          simp [innerSL_apply_apply, inner_add_left, ← innerSL_apply_apply, hz]
      map_smul' := fun c u => sep _ _ fun w => by
        rw [hz, map_smul]
        simp only [map_smul, _root_.smul_apply, hz, RingHom.id_apply] }
  let A : E →L[ℝ] H := L.toContinuousLinearMap
  have hA (w : H) (u : E) : innerSL ℝ (A u) w = D w x u := hz u w
  refine ⟨A, hasFDerivAt_iff_isLittleO.mpr (isLittleO_iff.mpr fun ε hε => ?_), hA⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let K := Metric.closedBall x (r / 2)
  have hK : K ⊆ s := fun y hy => hb (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hy).trans_lt (by linarith)))
  let R (y : E) := f y - f x - A (y - x)
  have ub : ∃ C, ∀ y : K, ‖(‖(y : E) - x‖ ^ 2)⁻¹ • R y‖ ≤ C := by
    apply weakBound
    intro w
    have hDD : ContDiffOn ℝ ∞ (D w) s :=
      (hf w).fderiv_of_isOpen hs (by simp)
    obtain ⟨M, hM⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn
      ((hDD.continuousOn_fderiv_of_isOpen hs (by simp)).mono hK)
    refine ⟨max M 0, fun ⟨y, hy⟩ => ?_⟩
    have hMx : 0 ≤ max M 0 := le_max_right .. 
    have hxK : x ∈ K := Metric.mem_closedBall_self (by positivity)
    by_cases hxy : y = x
    · subst y
      simp [R, hMx]
    have hn : 0 < ‖y - x‖ ^ 2 := by
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
    let B := Metric.closedBall x ‖y - x‖
    have hyB : y ∈ B := by simp [B, dist_eq_norm]
    have hxB : x ∈ B := Metric.mem_closedBall_self (norm_nonneg _)
    have hBK : B ⊆ K := Metric.closedBall_subset_closedBall
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy)
    have hDb (u : E) (hu : u ∈ B) : ‖D w u - D w x‖ ≤ max M 0 * ‖y - x‖ := by
      have hm := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
        (f := D w)
        (fun v hv => (hDD.differentiableOn (by simp) v (hK (hBK hv))).differentiableAt
          (hs.mem_nhds (hK (hBK hv))))
        (C := max M 0) (fun v hv => (hM v (hBK hv)).trans (le_max_left ..)) hxB hu
      exact hm.trans (mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu) hMx)
    have hrem := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le'
      (f := F w) (φ := D w x)
      (fun u hu => (hd w u (hK (hBK hu))).differentiableAt) hDb hxB hyB
    have htest : innerSL ℝ (R y) w = F w y - F w x - D w x (y - x) := by
      simp only [R, F, map_sub, ContinuousLinearMap.sub_apply, hA]
    rw [map_smul, ContinuousLinearMap.smul_apply, htest, norm_smul, norm_inv,
      Real.norm_of_nonneg hn.le, ← div_eq_inv_mul, div_le_iff₀ hn]
    simpa only [pow_two, mul_assoc] using hrem
  obtain ⟨C, hC⟩ := ub
  have hev : ∀ᶠ y in 𝓝 x, y ∈ K ∧ ‖y - x‖ < ε / (max C 0 + 1) := by
    have hp : 0 < min (r / 2) (ε / (max C 0 + 1)) := by positivity
    filter_upwards [Metric.ball_mem_nhds x hp] with y hy
    have hy' : ‖y - x‖ < min (r / 2) (ε / (max C 0 + 1)) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    refine ⟨?_, hy'.trans_le (min_le_right _ _)⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy'.le.trans (min_le_left _ _)
  filter_upwards [hev] with y ⟨hy, hsmall⟩
  change ‖R y‖ ≤ ε * ‖y - x‖
  by_cases hxy : y = x
  · simp [hxy, R]
  have hn : 0 < ‖y - x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  have hb' := (hC ⟨y, hy⟩).trans (le_max_left C 0)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hn.le, ← div_eq_inv_mul, div_le_iff₀ hn] at hb'
  have hsmall' := (lt_div_iff₀ (show 0 < max C 0 + 1 by positivity)).mp hsmall
  calc
    ‖R y‖ ≤ max C 0 * ‖y - x‖ ^ 2 := hb'
    _ = (‖y - x‖ * max C 0) * ‖y - x‖ := by ring
    _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (y - x)]) (norm_nonneg _)

private lemma weakSmoothReal (hs : IsOpen s)
    (hf : ∀ w : H, ContDiffOn ℝ ∞ (fun x => innerSL ℝ (f x) w) s) :
    ContDiffOn ℝ ∞ f s := by
  apply contDiffOn_infty.mpr
  suffices h : ∀ n : ℕ, ∀ g : E → H,
      (∀ w : H, ContDiffOn ℝ ∞ (fun x => innerSL ℝ (g x) w) s) →
      ContDiffOn ℝ (n : ℕ∞ω) g s from fun n => h n f hf
  intro n
  induction n with
  | zero =>
    intro g hg
    exact contDiffOn_zero.mpr fun x hx => by
      obtain ⟨A, hA, _⟩ := weakDerivative hs hg x hx
      exact hA.continuousAt.continuousWithinAt
  | succ n ih =>
    intro g hg
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => ?_, by simp, clm_contDiffOn_of_apply fun u => ih _ fun w => ?_⟩
    · obtain ⟨A, hA, _⟩ := weakDerivative hs hg x hx
      exact hA.differentiableAt.differentiableWithinAt
    · let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
      apply (ev.contDiff.comp_contDiffOn ((hg w).fderiv_of_isOpen hs (by simp))).congr
      intro x hx
      obtain ⟨A, hA, hval⟩ := weakDerivative hs hg x hx
      rw [hA.fderiv]
      exact hval w u

end WeakSmooth

private lemma hilbertWeak : HilbertWeakTheorem := by
  intro E H _ _ _ _ _ _ s hs f
  constructor
  · intro hw
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    apply weakSmoothReal hs
    intro w
    have he (x : E) : innerSL ℝ (f x) w = (inner ℂ w (f x)).re := by
      rw [innerSL_apply_apply, real_inner_eq_re_inner ℂ]
      exact inner_re_symm _ _
    exact (Complex.reCLM.contDiff.comp_contDiffOn (hw w)).congr fun x _ => he x
  · intro hf w
    exact ((innerSL ℂ w).restrictScalars ℝ).contDiff.comp_contDiffOn hf

private lemma manifoldBridges : ManifoldBridges := by
  constructor
  · intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ _ orbit horb a x
    rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt,
      show range (𝓘(ℝ, E)) = univ by simp, contDiffWithinAt_univ]
    let e := extChartAt 𝓘(ℝ, E) x
    have hU : IsOpen e.target := isOpen_extChartAt_target _
    have hx : e x ∈ e.target := by simp [e, extChartAt]
    exact (localTestDual E V e.target hU (orbit ∘ e.symm) (horb x) a).contDiffAt
      (hU.mem_nhds hx)
  · intro E G V _ _ _ _ _ _ _ _ _ orbit
    constructor
    · intro hw x
      rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt,
        show range (𝓘(ℝ, E)) = univ by simp, contDiffWithinAt_univ]
      let e := extChartAt 𝓘(ℝ, E) x
      have hU : IsOpen e.target := isOpen_extChartAt_target _
      have hx : e x ∈ e.target := by simp [e, extChartAt]
      apply ((hilbertWeak E V e.target hU (orbit ∘ e.symm)).mp fun w => ?_).contDiffAt
        (hU.mem_nhds hx)
      exact contMDiffOn_iff_contDiffOn.mp
        ((hw w).comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
    · intro hv w
      exact ((innerSL ℂ w).restrictScalars ℝ).contMDiff.comp hv

section DistributionVectors

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [ContMDiffMul 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  (π : G →* (V →L[ℂ] V))

private lemma orbitChartSmooth (v : smoothVectors (E := E) π) :
    ContDiffAt ℝ ∞ (fun u => π ((extChartAt 𝓘(ℝ, E) (1 : G)).symm u) v)
      (extChartAt 𝓘(ℝ, E) (1 : G) 1) := by
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g : G => π g v) := v.property
  simpa [Function.comp_def, contMDiffWithinAt_iff_contDiffWithinAt, contDiffWithinAt_univ] using
    (contMDiffAt_iff_source.mp (hv (1 : G)))

private def orbitJetLinear (n : ℕ) :
    smoothVectors (E := E) π →ₗ[ℂ] (E [×n]→L[ℝ] V) where
  toFun := orbitJet π n
  map_add' v w := by
    simpa [orbitJet, Pi.add_def, map_add] using
      iteratedFDeriv_add_apply ((orbitChartSmooth π v).of_le (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top))
        ((orbitChartSmooth π w).of_le (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top))
  map_smul' c v := by
    simpa [orbitJet, Pi.smul_def, map_smul] using
      iteratedFDeriv_const_smul_apply (a := c)
        ((orbitChartSmooth π v).of_le (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top))

private lemma smoothOrbitJet (v : smoothVectors (E := E) π) (n : ℕ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E [×n]→L[ℝ] V) ∞
      (fun g => orbitJet π n (smoothOrbit π v g)) := by
  intro g
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  rw [show range (𝓘(ℝ, E)) = univ by simp, contDiffWithinAt_univ]
  let e := extChartAt 𝓘(ℝ, E) (1 : G)
  let d := extChartAt 𝓘(ℝ, E) g
  let q := e 1
  let U := e.target ×ˢ d.target
  have he : IsOpen e.target := isOpen_extChartAt_target _
  have hd : IsOpen d.target := isOpen_extChartAt_target _
  have hu : IsOpen U := he.prod hd
  have hq : q ∈ e.target := by simp [q, e, extChartAt]
  have hg : d g ∈ d.target := by simp [d, extChartAt]
  let F (z : E × E) := π (e.symm z.1 * d.symm z.2) v
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun a : G => π a v) := v.property
  have hF : ContDiffOn ℝ ∞ F U := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h₁ : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞
        (fun z : E × E => e.symm z.1) U :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (1 : G)).comp
        (ContinuousLinearMap.fst ℝ E E).contMDiffOn (fun _ hz => hz.1)
    have h₂ : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞
        (fun z : E × E => d.symm z.2) U :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) g).comp
        (ContinuousLinearMap.snd ℝ E E).contMDiffOn (fun _ hz => hz.2)
    exact hv.comp_contMDiffOn (h₁.mul h₂)
  let L := ContinuousLinearMap.inl ℝ E E
  let P : ((E × E) [×n]→L[ℝ] V) →L[ℝ] (E [×n]→L[ℝ] V) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
  have hFF (k : ℕ) : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ k F) U := by
    induction k with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ (E × E) V).symm.contDiff.comp_contDiffOn hF
    | succ k ih =>
      rw [iteratedFDeriv_succ_eq_comp_left]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E × E)
        V).symm.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen hu).mp ih).2
  have hjet : ContDiffOn ℝ ∞ (fun y => P (iteratedFDeriv ℝ n F (q, y))) d.target :=
    P.contDiff.comp_contDiffOn
      ((hFF n).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨hq, hy⟩))
  have heq (y : E) (hy : y ∈ d.target) :
      orbitJet π n (smoothOrbit π v (d.symm y)) =
        P (iteratedFDeriv ℝ n F (q, y)) := by
    let c : E × E := (0, y)
    let T (z : E × E) := z + c
    have hT : ContDiffOn ℝ ∞ (F ∘ T) (T ⁻¹' U) :=
      hF.comp (contDiff_id.add contDiff_const).contDiffOn (mapsTo_preimage T U)
    have hTo : IsOpen (T ⁻¹' U) := hu.preimage (continuous_id.add continuous_const)
    have hm : L q ∈ T ⁻¹' U := by simpa [L, T, c, U] using And.intro hq hy
    have h := L.iteratedFDerivWithin_comp_right hT hTo.uniqueDiffOn
      (hTo.preimage L.continuous).uniqueDiffOn hm (i := n) (WithTop.coe_le_coe.mpr le_top)
    rw [iteratedFDerivWithin_of_isOpen n (hTo.preimage L.continuous) hm,
      iteratedFDerivWithin_of_isOpen n hTo hm] at h
    have hfun : (F ∘ T) ∘ L = fun u => π (e.symm u) (π (d.symm y) v) := by
      funext u
      simp [F, T, c, L, Function.comp_def, map_mul]
    rw [hfun] at h
    change iteratedFDeriv ℝ n (fun u => π (e.symm u) (π (d.symm y) v)) q = _
    rw [h]
    change (iteratedFDeriv ℝ n (fun z => F (z + c)) (L q)).compContinuousLinearMap _ = _
    rw [iteratedFDeriv_comp_add_right]
    simp [L, c, P]
  change ContDiffAt ℝ ∞ (fun y => orbitJet π n (smoothOrbit π v (d.symm y))) (d g)
  exact ((hjet.congr fun y hy => heq y hy).contDiffAt (hd.mem_nhds hg))

private lemma smoothDistributions : SmoothDistributionTheorem := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ π
  letI := smoothVectorTopology (E := E) π
  constructor
  · let S := smoothVectors (E := E) π
    have hj : Continuous (fun (v : S) (n : ℕ) => orbitJet π n v) := continuous_induced_dom
    have h0 := (continuous_apply 0).comp hj
    have hi := (continuousMultilinearCurryFin0 ℝ E V).continuous.comp h0
    convert hi using 1
    funext v
    simp [orbitJet, Function.comp_def, iteratedFDeriv_zero_eq_comp, extChartAt]
  intro v a
  classical
  let J := orbitJetLinear (E := E) π
  let Q := LinearMap.pi J
  have hp := Q.withSeminorms_induced
    (withSeminorms_pi fun n => norm_withSeminorms ℂ (E [×n]→L[ℝ] V))
  obtain ⟨t, C, _, hb⟩ := Seminorm.bound_of_continuous hp
    ((normSeminorm ℂ ℂ).comp a.toLinearMap) (continuous_norm.comp a.continuous)
  let P : smoothVectors (E := E) π →ₗ[ℂ] (∀ j : ↥t, E [×(j.val.1)]→L[ℝ] V) :=
    LinearMap.pi fun j => J j.val.1
  have hB (x : smoothVectors (E := E) π) : ‖a x‖ ≤ (C : ℝ) * ‖P x‖ := by
    apply (hb x).trans
    rw [Seminorm.smul_apply]
    apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
    apply Seminorm.finset_sup_apply_le (norm_nonneg _)
    intro j hj
    exact norm_le_pi_norm (P x) ⟨j, hj⟩
  have hk : LinearMap.ker P ≤ LinearMap.ker a.toLinearMap := by
    intro x hx
    have hx' := LinearMap.mem_ker.mp hx
    have hn := hB x
    rw [hx', norm_zero, mul_zero, norm_le_zero_iff] at hn
    exact LinearMap.mem_ker.mpr hn
  let b := (P.ker.liftQ a.toLinearMap hk).comp P.quotKerEquivRange.symm.toLinearMap
  have heq (x : smoothVectors (E := E) π) : b (P.rangeRestrict x) = a x := by
    change P.ker.liftQ a.toLinearMap hk (P.quotKerEquivRange.symm ⟨P x, _⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let bc := b.mkContinuous (C : ℝ) (fun z => by
    obtain ⟨x, hx⟩ := z.property
    have hx' : P.rangeRestrict x = z := Subtype.ext hx
    rw [← hx', heq x]
    exact hB x)
  obtain ⟨ext, hext, _⟩ := exists_extension_norm_eq P.range bc
  let FF (g : G) := P (smoothOrbit π v g)
  have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ∀ j : ↥t, E [×(j.val.1)]→L[ℝ] V) ∞ FF := by
    apply contMDiff_pi_space.mpr
    exact fun j => smoothOrbitJet π v j.val.1
  exact ((ext.restrictScalars ℝ).contMDiff.comp hsmooth).congr (fun g => by
    have h := hext (P.rangeRestrict (smoothOrbit π v g))
    exact ((heq _).symm.trans h.symm))

end DistributionVectors

private abbrev HilbertSequence := lp (fun _ : ℕ => ℂ) 2

private def shiftFn (x : HilbertSequence) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

private lemma shift_mem (x : HilbertSequence) : Memℓp (shiftFn x) 2 := by
  have h : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  apply (memℓp_gen_iff h).2
  apply (summable_nat_add_iff 1).1
  simpa only [shiftFn, Nat.succ_eq_add_one] using (show Memℓp (⇑x) 2 from x.property).summable h

private def shiftLinear : HilbertSequence →ₗ[ℂ] HilbertSequence where
  toFun x := ⟨shiftFn x, shift_mem x⟩
  map_add' x y := by
    ext n
    cases n with
    | zero => change (0 : ℂ) = 0 + 0; simp
    | succ n => rfl
  map_smul' c x := by
    ext n
    cases n with
    | zero => change (0 : ℂ) = c • (0 : ℂ); simp
    | succ n => rfl

private def shift : HilbertSequence →L[ℂ] HilbertSequence :=
  shiftLinear.mkContinuous 1 fun x => by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    apply le_of_eq
    congr 1
    change (∑' i, ‖shiftFn x i‖ ^ (2 : ℝ≥0∞).toReal) = _
    rw [(shift_mem x).summable hp |>.tsum_eq_zero_add]
    simp [shiftFn]

private lemma shift_single (n : ℕ) :
    shift (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)) = lp.single (E := fun _ : ℕ => ℂ) 2 (n + 1) (1 : ℂ) := by
  ext i
  cases i with
  | zero =>
    change 0 = lp.single (E := fun _ : ℕ => ℂ) 2 (n + 1) (1 : ℂ) 0
    simp [lp.single_apply]
  | succ i =>
    change lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ) i = lp.single (E := fun _ : ℕ => ℂ) 2 (n + 1) (1 : ℂ) (i + 1)
    simp [lp.single_apply, Pi.single_apply]

private def representation (t : ℝ) : HilbertSequence →L[ℂ] HilbertSequence :=
  NormedSpace.exp (t • shift)

private def initial : HilbertSequence := lp.single (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ)

private lemma power_initial (n : ℕ) :
    (shift ^ n) initial = lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change shift ((shift ^ n) initial) = _
    rw [ih, shift_single]

private lemma orbit_coordinate (t : ℝ) (n : ℕ) :
    representation t initial n = (t : ℂ) ^ n / (n.factorial : ℂ) := by
  let ev : (HilbertSequence →L[ℂ] HilbertSequence) →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).comp
      (ContinuousLinearMap.apply ℂ HilbertSequence initial)
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • shift)).mapL ev
  have hterm (k : ℕ) :
      ev ((k.factorial : ℂ)⁻¹ • (t • shift) ^ k) =
        if n = k then (t : ℂ) ^ k / (k.factorial : ℂ) else 0 := by
    rw [show t • shift = (t : ℂ) • shift by rfl, smul_pow, map_smul, map_smul]
    change (k.factorial : ℂ)⁻¹ * ((t : ℂ) ^ k * (shift ^ k) initial n) = _
    rw [power_initial, lp.single_apply]
    split <;> simp_all [div_eq_mul_inv, mul_comm]
  simp_rw [hterm] at h
  apply h.unique
  convert hasSum_ite_eq n ((t : ℂ) ^ n / (n.factorial : ℂ)) using 1
  funext k
  by_cases hk : k = n
  · subst k
    simp
  · simp [hk, Ne.symm hk]

/-- The first coordinates of finitely many orbit vectors give a Vandermonde matrix. -/
private lemma finite_orbits_independent {m : ℕ} (q : Fin m → ℝ)
    (hq : Function.Injective q) :
    LinearIndependent ℂ (fun i => representation (q i) initial) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hcoord (i : Fin m) :
      (∑ j, c j * (q j : ℂ) ^ (i : ℕ)) = 0 := by
    have he := congrArg (lp.evalₗ (𝕜 := ℂ) (fun _ : ℕ => ℂ) 2 i) hc
    simp only [_root_.map_sum, map_smul, map_zero, lp.evalₗ_apply, orbit_coordinate, smul_eq_mul,
      ← mul_div_assoc, ← Finset.sum_div] at he
    exact (div_eq_zero_iff.mp he).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (Complex.ofReal_injective.comp hq) hcoord
  exact congrFun hz j

private lemma all_orbits_independent :
    LinearIndependent ℂ (fun t => representation t initial) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let e := (Fintype.equivFin (↥s)).symm
  exact (linearIndependent_equiv e).mp
    (finite_orbits_independent (fun i => (e i : ℝ)) (Subtype.val_injective.comp e.injective))

/-- An algebraic dual vector can prescribe values on the entire independent orbit. -/
private lemma discontinuous_pairing :
    ∃ a : HilbertSequence →ₗ[ℂ] ℂ, ¬ Continuous (fun t => a (representation t initial)) := by
  classical
  let f : ℝ → ℂ := fun t => if t = 0 then 1 else 0
  let L := Finsupp.linearCombination ℂ (fun t => representation t initial)
  have hinj : Function.Injective L := all_orbits_independent
  obtain ⟨J, hJ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot_of_injective hinj)
  let a := (Finsupp.linearCombination ℂ f).comp J
  have ha : (fun t => a (representation t initial)) = f := by
    funext t
    have h := LinearMap.congr_fun hJ (Finsupp.single t (1 : ℂ))
    change J (L _) = _ at h
    have he : L (Finsupp.single t 1) = representation t initial := by simp [L]
    rw [he] at h
    simp [a, h]
  refine ⟨a, fun h => ?_⟩
  rw [ha] at h
  have hc := (isClosed_singleton : IsClosed ({(0 : ℂ)} : Set ℂ)).preimage h
  have he : f ⁻¹' {(0 : ℂ)} = ({(0 : ℝ)} : Set ℝ)ᶜ := by
    ext t
    by_cases ht : t = 0 <;> simp [f, ht]
  rw [he] at hc
  exact not_isOpen_singleton (0 : ℝ) (isClosed_compl_iff.mp hc)

private lemma smooth_representation : ContDiff ℝ ∞ representation := by
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp :
      (HilbertSequence →L[ℂ] HilbertSequence) → _) :=
    AnalyticOnNhd.contDiff (fun x _ => NormedSpace.exp_analytic x)
  exact hexp.comp (contDiff_id.smul contDiff_const)

private lemma translate_apply (f : 𝓢(ℝ, ℂ)) (t x : ℝ) :
    schwartzTranslate t f x = f (x - t) := rfl

private lemma translate_iterated (f : 𝓢(ℝ, ℂ)) (t x : ℝ) (n : ℕ) :
    iteratedDeriv n (schwartzTranslate t f) x = iteratedDeriv n f (x - t) := by
  change iteratedDeriv n (fun z => f (z - t)) x = _
  exact congrFun (iteratedDeriv_comp_sub_const n (⇑f) t) x

private lemma iterated_hasDeriv (f : 𝓢(ℝ, ℂ)) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((ContDiff.differentiable_iteratedDeriv n (f.smooth ⊤)
    (by exact_mod_cast ENat.natCast_lt_top n)) x).hasDerivAt

/-- A Taylor bound uniform in the test-variable, with its Schwartz weight retained. -/
private lemma taylor_shift (f : 𝓢(ℝ, ℂ)) (k n : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖s - t‖ ≤ 1 → ∀ x : ℝ,
      |x| ^ k * ‖iteratedDeriv n f (x - s) - iteratedDeriv n f (x - t) +
        (s - t) • iteratedDeriv (n + 1) f (x - t)‖ ≤ C * ‖s - t‖ ^ 2 := by
  let B := (2 + ‖t‖) ^ k
  let Q := 2 ^ k * (Finset.Iic (k, n + 2)).sup
    (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f
  let C := B * Q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC : 0 ≤ C := mul_nonneg hB hQ
  refine ⟨C, hC, fun s hs x => ?_⟩
  let r := ‖s - t‖
  let D := Metric.closedBall t r
  have htD : t ∈ D := Metric.mem_closedBall_self (norm_nonneg _)
  have hsD : s ∈ D := by simp [D, r, dist_eq_norm]
  let w := |x| ^ k
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let A (u : ℝ) := iteratedDeriv n f (x - u)
  let A₁ (u : ℝ) := - iteratedDeriv (n + 1) f (x - u)
  let A₂ (u : ℝ) := iteratedDeriv (n + 2) f (x - u)
  have dx (u : ℝ) : HasDerivAt (fun v : ℝ => x - v) (-1) u := by
    simpa only [id_eq] using (hasDerivAt_id u).const_sub x
  have d₁ (u : ℝ) : HasDerivAt A (A₁ u) u := by
    simpa only [A, A₁, Function.comp_def, neg_smul, one_smul] using
      (iterated_hasDeriv f n (x - u)).scomp u (dx u)
  have d₂ (u : ℝ) : HasDerivAt A₁ (A₂ u) u := by
    change HasDerivAt (-(fun v : ℝ => iteratedDeriv (n + 1) f (x - v))) (A₂ u) u
    simpa only [A₂, Function.comp_def, neg_smul, one_smul, neg_neg] using
      ((iterated_hasDeriv f (n + 1) (x - u)).scomp u
        (dx u)).neg
  have weighted (u : ℝ) (hu : u ∈ D) : ‖w • A₂ u‖ ≤ C := by
    have hut : ‖u - t‖ ≤ r := by simpa [D, dist_eq_norm] using hu
    have hu' : ‖u‖ ≤ 1 + ‖t‖ :=
      (norm_le_norm_sub_add u t).trans (add_le_add_left (hut.trans hs) _)
    have hx : ‖x‖ ≤ (2 + ‖t‖) * (1 + ‖x - u‖) := by
      calc
        ‖x‖ ≤ ‖x - u‖ + ‖u‖ := norm_le_norm_sub_add x u
        _ ≤ (2 + ‖t‖) * (1 + ‖x - u‖) := by
          nlinarith [norm_nonneg (x - u), mul_nonneg (norm_nonneg t) (norm_nonneg (x - u))]
    have hw' : w ≤ B * (1 + ‖x - u‖) ^ k := by
      rw [← mul_pow]
      simpa only [w, Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg x) hx k
    have hQ' : (1 + ‖x - u‖) ^ k * ‖A₂ u‖ ≤ Q := by
      simpa only [Q, A₂, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, n + 2))
          le_rfl le_rfl f (x - u))
    rw [norm_smul, Real.norm_of_nonneg hw]
    calc
      w * ‖A₂ u‖ ≤ (B * (1 + ‖x - u‖) ^ k) * ‖A₂ u‖ :=
        mul_le_mul_of_nonneg_right hw' (norm_nonneg _)
      _ = B * ((1 + ‖x - u‖) ^ k * ‖A₂ u‖) := mul_assoc _ _ _
      _ ≤ C := mul_le_mul_of_nonneg_left hQ' hB
  have hder (u : ℝ) (hu : u ∈ D) : ‖w • (A₁ u - A₁ t)‖ ≤ C * r := by
    rw [smul_sub]
    exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => w • A₁ v) (f' := fun v => w • A₂ v)
      (fun v _ => ((d₂ v).const_smul w).hasDerivWithinAt) weighted
      (convex_closedBall t r) htD hu).trans <|
        mul_le_mul_of_nonneg_left (by simpa [D, dist_eq_norm] using hu) hC
  have hR := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => w • (A u - (u - t) • A₁ t))
    (f' := fun u => w • (A₁ u - A₁ t))
    (fun u _ => by
      have hlinear : HasDerivAt (fun v : ℝ => (v - t) • A₁ t) (A₁ t) u := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id u).sub_const t).smul_const (A₁ t)
      exact (((d₁ u).sub hlinear).const_smul w).hasDerivWithinAt)
    hder (convex_closedBall t r) htD hsD
  have he : (A s - (s - t) • A₁ t) - (A t - (t - t) • A₁ t) =
      iteratedDeriv n f (x - s) - iteratedDeriv n f (x - t) +
        (s - t) • iteratedDeriv (n + 1) f (x - t) := by
    dsimp only [A, A₁]
    rw [sub_self, zero_smul, sub_zero, smul_neg, sub_neg_eq_add]
    abel
  rw [← smul_sub, he, norm_smul, Real.norm_of_nonneg hw] at hR
  convert hR using 1
  dsimp only [r]
  ring

private lemma deriv_iterated_coe (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    iteratedDeriv n (⇑(SchwartzMap.derivCLM ℂ ℂ f)) = iteratedDeriv (n + 1) f := by
  rw [iteratedDeriv_succ']
  rfl

/-- The derivative of translation exists in the full Schwartz topology. -/
private lemma slope_translate (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    Tendsto (slope (fun s => schwartzTranslate s f) t) (𝓝[≠] t)
      (𝓝 (- schwartzTranslate t (SchwartzMap.derivCLM ℂ ℂ f))) := by
  rw [(schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  obtain ⟨C, hC, hTaylor⟩ := taylor_shift f k n t
  have hsmall : ∀ᶠ s : ℝ in 𝓝[≠] t, ‖s - t‖ < min 1 (ε / (C + 1)) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hpos : 0 < min 1 (ε / (C + 1)) := lt_min zero_lt_one (div_pos hε (by linarith))
    have hb : ∀ᶠ s : ℝ in 𝓝 t, s ∈ Metric.ball t (min 1 (ε / (C + 1))) :=
      Metric.ball_mem_nhds t hpos
    exact hb.mono (fun s hs => by simpa only [Metric.mem_ball, dist_eq_norm] using hs)
  filter_upwards [self_mem_nhdsWithin, hsmall] with s hst hs
  have hne : s - t ≠ 0 := sub_ne_zero.mpr (by simpa using hst)
  have hr : 0 < ‖s - t‖ := norm_pos_iff.mpr hne
  change SchwartzMap.seminorm ℂ k n
    (slope (fun u => schwartzTranslate u f) t s -
      (-schwartzTranslate t (SchwartzMap.derivCLM ℂ ℂ f))) < ε
  apply lt_of_le_of_lt (b := C * ‖s - t‖)
  · have hEq :
        slope (fun u => schwartzTranslate u f) t s -
            (-schwartzTranslate t (SchwartzMap.derivCLM ℂ ℂ f)) =
          (s - t)⁻¹ • (schwartzTranslate s f - schwartzTranslate t f +
            (s - t) • schwartzTranslate t (SchwartzMap.derivCLM ℂ ℂ f)) := by
      change (s - t)⁻¹ • (schwartzTranslate s f - schwartzTranslate t f) -
        (-schwartzTranslate t (SchwartzMap.derivCLM ℂ ℂ f)) = _
      rw [sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hEq]
    apply SchwartzMap.seminorm_le_bound' ℂ k n _ (mul_nonneg hC hr.le)
    intro x
    let g := schwartzTranslate s f - schwartzTranslate t f
    let d := (s - t) • schwartzTranslate t (SchwartzMap.derivCLM ℂ ℂ f)
    have hsmooth (q : 𝓢(ℝ, ℂ)) : ContDiffAt ℝ n (⇑q) x := (q.smooth _).contDiffAt
    change |x| ^ k * ‖iteratedDeriv n ((s - t)⁻¹ • (⇑g + ⇑d)) x‖ ≤ _
    have hsum : ContDiffAt ℝ n (⇑g + ⇑d) x := (hsmooth g).add (hsmooth d)
    have hscale : iteratedDeriv n ((s - t)⁻¹ • (⇑g + ⇑d)) x =
        (s - t)⁻¹ • iteratedDeriv n (⇑g + ⇑d) x :=
      iteratedDeriv_const_smul hsum ((s - t)⁻¹)
    have hadd : iteratedDeriv n (⇑g + ⇑d) x =
        iteratedDeriv n (⇑g) x + iteratedDeriv n (⇑d) x :=
      iteratedDeriv_add (hsmooth g) (hsmooth d)
    rw [hscale, norm_smul, norm_inv, hadd]
    change |x| ^ k * (‖s - t‖⁻¹ * ‖iteratedDeriv n (⇑g) x + iteratedDeriv n (⇑d) x‖) ≤ _
    rw [show |x| ^ k * (‖s - t‖⁻¹ *
      ‖iteratedDeriv n (⇑g) x + iteratedDeriv n (⇑d) x‖) =
      ‖s - t‖⁻¹ * (|x| ^ k *
      ‖iteratedDeriv n (⇑g) x + iteratedDeriv n (⇑d) x‖) by ring, ← div_eq_inv_mul]
    apply (div_le_iff₀ hr).mpr
    have hg : iteratedDeriv n (⇑g) x =
        iteratedDeriv n f (x - s) - iteratedDeriv n f (x - t) := by
      change iteratedDeriv n (⇑(schwartzTranslate s f) - ⇑(schwartzTranslate t f)) x = _
      rw [iteratedDeriv_sub (hsmooth (schwartzTranslate s f)) (hsmooth (schwartzTranslate t f)),
        translate_iterated, translate_iterated]
    have hd : iteratedDeriv n (⇑d) x =
        (s - t) • iteratedDeriv (n + 1) f (x - t) := by
      change iteratedDeriv n ((s - t) • ⇑(schwartzTranslate t (SchwartzMap.derivCLM ℂ ℂ f))) x = _
      rw [iteratedDeriv_const_smul (hsmooth (schwartzTranslate t (SchwartzMap.derivCLM ℂ ℂ f))),
        translate_iterated, deriv_iterated_coe]
    rw [hg, hd, mul_assoc, ← pow_two]
    exact hTaylor s (hs.le.trans (min_le_left ..)) x
  · have hh := (lt_div_iff₀ (show 0 < C + 1 by linarith)).mp
      (hs.trans_le (min_le_right ..))
    nlinarith

private lemma smooth_pairing (f : 𝓢(ℝ, ℂ)) (a : 𝓢'(ℝ, ℂ)) :
    ContDiff ℝ ∞ (fun t => a (schwartzTranslate t f)) := by
  have hd (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
      HasDerivAt (fun s => a (schwartzTranslate s g))
        (-a (schwartzTranslate t (SchwartzMap.derivCLM ℂ ℂ g))) t := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    change Tendsto (fun s => (s - t)⁻¹ •
      (a (schwartzTranslate s g) - a (schwartzTranslate t g))) (𝓝[≠] t) _
    have hc : Continuous (fun x : 𝓢(ℝ, ℂ) => a x) := a.continuous
    have h := (hc.tendsto _).comp (slope_translate g t)
    have ha (r : ℝ) (q : 𝓢(ℝ, ℂ)) : a (r • q) = r • a q :=
      map_smul a (r : ℂ) q
    simpa only [Function.comp_def, slope, vsub_eq_sub, map_neg, map_sub, ha] using h
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hd f t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd f t).differentiableAt, ?_, ?_⟩
    · simp
    · have he : deriv (fun t => a (schwartzTranslate t f)) =
          fun t => -a (schwartzTranslate t (SchwartzMap.derivCLM ℂ ℂ f)) :=
        funext fun t => (hd f t).deriv
      rw [he]
      exact (ih _).neg

private lemma integral_translate (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (volume : Measure ℝ).toTemperedDistribution (schwartzTranslate t f) = ∫ y, f y := by
  simp only [Measure.toTemperedDistribution_apply, translate_apply]
  exact integral_sub_right_eq_self f t

private lemma delta_memLp (f : 𝓢(ℝ, ℂ)) (x : ℝ) (p : ℝ≥0∞) (_hp : p ≠ 0) :
    MemLp (fun t => TemperedDistribution.delta x (schwartzTranslate t f)) p volume := by
  have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self _⟩
  simpa only [TemperedDistribution.delta_apply, translate_apply, Function.comp_def, sub_eq_add_neg] using
    (f.memLp p volume).comp_measurePreserving ((measurePreserving_add_left volume x).comp hneg)

private lemma integral_not_memLp (f : 𝓢(ℝ, ℂ)) (p : ℝ≥0∞) (h₀ : p ≠ 0)
    (hTop : p ≠ ⊤) (h : (∫ y, f y) ≠ 0) :
    ¬ MemLp (fun t => (volume : Measure ℝ).toTemperedDistribution (schwartzTranslate t f))
      p volume := by
  have he : (fun t => (volume : Measure ℝ).toTemperedDistribution (schwartzTranslate t f)) =
      fun _ : ℝ => ∫ y, f y := funext (integral_translate f)
  rw [he, memLp_const_iff h₀ hTop]
  simp [h]

private lemma schwartz_integral_one : ∃ f : 𝓢(ℝ, ℂ), (∫ y, f y) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hc : HasCompactSupport (fun t : ℝ => (b.normed volume t : ℂ)) := by
    exact (b.hasCompactSupport_normed (μ := volume)).comp_left
      (g := Complex.ofReal) Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun t : ℝ => (b.normed volume t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  refine ⟨hc.toSchwartzMap hs, ?_⟩
  change (∫ t : ℝ, (b.normed volume t : ℂ)) = 1
  rw [integral_complex_ofReal, b.integral_normed]
  norm_num

private lemma relative_smooth_submodule
    (E G H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : G →* Module.End ℂ V) (a : V →ₗ[ℂ] ℂ)
    (hR : ∀ h : G, ContMDiff I I ∞ (fun g : G => g * h)) :
    ∃ W : Submodule ℂ V,
      (∀ v, v ∈ W ↔ ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => a (π g v))) ∧
      ∀ (h : G) (v : V), v ∈ W → π h v ∈ W := by
  let P (v : V) := ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => a (π g v))
  let W : Submodule ℂ V :=
    { carrier := {v | P v}
      zero_mem' := by simpa [P] using
        (contMDiff_const : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun _ : G => (0 : ℂ)))
      add_mem' := fun {v w} (hv : P v) (hw : P w) => by
        simpa [P, Pi.add_def] using hv.add hw
      smul_mem' := fun c v (hv : P v) => by
        let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ
        simpa [P, L, Function.comp_def] using L.contMDiff.comp hv }
  refine ⟨W, fun _ => Iff.rfl, fun h v (hv : P v) => ?_⟩
  change P (π h v)
  simpa [P, Function.comp_def, map_mul, Module.End.mul_apply] using hv.comp (hR h)

end

end OMA.MatrixCoefficients

open OMA.MatrixCoefficients

theorem OMA.solution : type_of% @OMA.S_mo_432812.main := by
  refine ⟨localTestDual, hilbertWeak, manifoldBridges, smoothDistributions, ?_, smooth_pairing, ?_, delta_memLp, integral_not_memLp, schwartz_integral_one,
    relative_smooth_submodule, ?_, ?_⟩
  · intro E G H _ _ _ I _ _ V _ _ _ _ orbit h a
    exact (a.restrictScalars ℝ).contMDiff.comp h
  · intro f x t
    exact ⟨TemperedDistribution.delta_apply _ _, integral_translate _ _⟩
  · intro G _ μ p f bound hf hb hfb
    exact hb.mono' hf hfb
  · obtain ⟨a, ha⟩ := discontinuous_pairing
    refine ⟨HilbertSequence, inferInstance, inferInstance, inferInstance,
      representation, initial, a, ?_, ?_, ?_, ha⟩
    · simp [representation]
    · intro t s
      rw [representation, representation, representation, add_smul]
      exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
        (((Commute.refl shift).smul_left t).smul_right s)
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
    · exact ((ContinuousLinearMap.apply ℂ HilbertSequence initial).restrictScalars ℝ).contDiff.comp
        smooth_representation
