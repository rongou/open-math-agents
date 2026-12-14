import OMAStatements.S_mo_321160
import Mathlib

-- Problem: mo-321160
-- Upstream: https://mathoverflow.net/questions/321160
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_321160

open OMA.S_mo_321160
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff Manifold UniformConvergence Pointwise

noncomputable def e (n : ℕ) : RapidSequences :=
  ⟨fun i => if i = n then 1 else 0, by
    intro k
    refine ⟨‖sequenceWeight k n‖, fun i => ?_⟩
    by_cases h : i = n
    · simp [h]
    · simp [h]⟩

theorem weight_cont (k : ℕ) :
    Continuous (fun a : RapidSequences => UniformFun.ofFun (fun n => sequenceWeight k n * a.val n)) := by
  apply continuous_iInf_dom (i := k)
  exact continuous_induced_dom

noncomputable def evalR (n : ℕ) : StrongDual ℂ RapidSequences where
  toFun a := a.val n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have h := (UniformFun.uniformContinuous_eval (β := ℂ) n).continuous.comp (weight_cont 0)
    simpa [Function.comp_def, sequenceWeight, Function.eval] using h

theorem weight_bound {B : Set RapidSequences} (hB : IsVonNBounded ℂ B) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ B, ∀ n, ‖sequenceWeight k n * a.val n‖ ≤ C := by
  let U : Set RapidSequences := {a | ∀ n, ‖sequenceWeight k n * a.val n‖ < 1}
  have hU : U ∈ 𝓝 (0 : RapidSequences) := by
    have hh := (UniformFun.hasBasis_nhds_of_basis ℕ ℂ
       (UniformFun.ofFun (fun n => sequenceWeight k n * (0 : RapidSequences).val n))
       Metric.uniformity_basis_dist).mem_of_mem (i := 1) zero_lt_one
    have ht := (weight_cont k).continuousAt.preimage_mem_nhds hh
    exact Filter.mem_of_superset ht (by
      intro a ha n
      have hh' := ha n
      change dist (sequenceWeight k n * (0 : ℂ)) (sequenceWeight k n * a.val n) < 1 at hh'
      simpa [dist_comm, dist_zero_right] using hh')
  obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (hB hU)
  let C := max 1 r
  have hC : 0 ≤ C := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨C, hC, fun a ha n => ?_⟩
  have ha' := hr (C : ℂ) (by rw [Complex.norm_of_nonneg hC]; exact le_max_right _ _) ha
  obtain ⟨b, hb, hba⟩ := ha'
  have hba' : a.val n = (C : ℂ) * b.val n := by
    rw [← hba]
    rfl
  rw [hba', mul_left_comm, norm_mul, Complex.norm_of_nonneg hC]
  exact mul_le_of_le_one_right hC (le_of_lt (hb n))

noncomputable def cut (N : ℕ) (a : RapidSequences) : RapidSequences :=
  ∑ i ∈ Finset.range N, a.val i • e i

theorem cut_apply (N : ℕ) (a : RapidSequences) (n : ℕ) :
    (cut N a).val n = if n < N then a.val n else 0 := by
  classical
  change (∑ i ∈ Finset.range N, a.val i • e i).val n = _
  change (evalR n) (∑ i ∈ Finset.range N, a.val i • e i) = _
  rw [map_sum]
  simp only [map_smul, evalR, e, smul_eq_mul]
  simp [mul_ite, Finset.mem_range, eq_comm]

theorem weight_norm (k n : ℕ) : ‖sequenceWeight k n‖ = (1 + (n : ℝ)) ^ k := by
  rw [sequenceWeight, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_of_nonneg (by positivity)]

theorem tail_tendsto (B : Set RapidSequences) (hB : IsVonNBounded ℂ B) :
    Tendsto (fun p : ℕ × RapidSequences => p.2 - cut p.1 p.2)
      (atTop ×ˢ 𝓟 B) (𝓝 0) := by
  change Tendsto _ _ (@nhds RapidSequences (⨅ k : ℕ, TopologicalSpace.induced
      (fun a : RapidSequences => UniformFun.ofFun (fun n => sequenceWeight k n * a.val n))
      inferInstance) 0)
  rw [nhds_iInf, tendsto_iInf]
  intro k
  rw [nhds_induced, tendsto_comap_iff, UniformFun.tendsto_iff_tendstoUniformly,
    Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨C, hC, hCb⟩ := weight_bound hB (k+1)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have hev : ∀ᶠ p : ℕ × RapidSequences in atTop ×ˢ 𝓟 B, N ≤ p.1 ∧ p.2 ∈ B :=
    (eventually_ge_atTop N).prod_mk (eventually_principal.mpr fun _ h => h)
  filter_upwards [hev] with p hp n
  change dist (sequenceWeight k n * (0 : ℂ))
    (sequenceWeight k n * (p.2.val n - (cut p.1 p.2).val n)) < ε
  rw [cut_apply]
  by_cases hn : n < p.1
  · simp [hn, hε]
  · simp only [hn, if_false, sub_zero, mul_zero, dist_zero_left, norm_mul, weight_norm]
    have hh := hCb p.2 hp.2 n
    rw [norm_mul, weight_norm, pow_succ] at hh
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hp.1.trans (Nat.le_of_not_gt hn)
    have hn'' : C < ε * (1 + (n : ℝ)) := by
      have := (div_lt_iff₀ hε).mp hN
      nlinarith
    nlinarith [mul_pos hε (show 0 < 1 + (n : ℝ) by positivity)]

noncomputable def dualCut (v : StrongDual ℂ RapidSequences) (N : ℕ) :
    StrongDual ℂ RapidSequences := ∑ i ∈ Finset.range N, v (e i) • evalR i

theorem dualCut_eval (v : StrongDual ℂ RapidSequences) (N : ℕ) (a : RapidSequences) :
    dualCut v N a = v (cut N a) := by
  simp only [dualCut, cut, map_sum, sum_apply, smul_apply,
    smul_eq_mul, evalR]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_comm]

theorem dualCut_tendsto (v : StrongDual ℂ RapidSequences) :
    Tendsto (dualCut v) atTop (𝓝 v) := by
  apply ContinuousLinearMap.isUniformEmbedding_toUniformOnFun.isInducing.tendsto_nhds_iff.mpr
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro B hB
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht := v.continuous.continuousAt.tendsto.comp (tail_tendsto B hB)
  rw [map_zero, Metric.tendsto_nhds] at ht
  have hh := ht ε hε
  simp only [Function.comp_apply, map_sub, dist_zero_right] at hh
  rw [Filter.eventually_prod_principal_iff] at hh
  filter_upwards [hh] with N hN a ha
  simpa [Function.comp_def, dualCut_eval, dist_eq_norm] using hN a ha


abbrev E := Model 1

universe u

abbrev M := ULift.{u} E

def chart : OpenPartialHomeomorph M.{u} E := Homeomorph.ulift.toOpenPartialHomeomorph

instance : ChartedSpace E M.{u} := chart.singletonChartedSpace (by rfl)

instance : IsManifold (𝓘(ℝ, E)) ∞ M.{u} := chart.isManifold_singleton (by rfl)

theorem chart_eq (x : M.{u}) : chartAt E x = chart := rfl

theorem smooth_iff (f : M.{u} → ℂ) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) ∞ f ↔ ContDiff ℝ ∞ (fun z : E => f (ULift.up z)) := by
  rw [contMDiff_iff]
  constructor
  · rintro ⟨hc, h⟩
    have hh := h (0 : M.{u}) (0 : ℂ)
    apply contDiffOn_univ.mp
    simpa [extChartAt, chart_eq, chart, chartAt_self_eq, Function.comp_def, Homeomorph.ulift, Equiv.ulift] using hh
  · intro h
    refine ⟨h.continuous.comp continuous_uliftDown, fun x y => ?_⟩
    simpa [extChartAt, chart_eq, chart, chartAt_self_eq, Function.comp_def, Homeomorph.ulift, Equiv.ulift] using h.contDiffOn

theorem smooth_contDiff (g : SmoothFunctions 1 M.{u}) : ContDiff ℝ ∞ (fun z : E => g.val (ULift.up z)) :=
  (smooth_iff _).mp g.property

theorem smooth_weight_cont (x : M.{u}) (k : ℕ) :
    Continuous (fun f : SmoothFunctions 1 M.{u} =>
      UniformOnFun.ofFun {L : Set E | IsCompact L ∧ L ⊆ (chartAt E x).target}
        (iteratedFDeriv ℝ k (fun z => f.val ((chartAt E x).symm z)))) := by
  apply continuous_iInf_dom (i := x)
  apply continuous_iInf_dom (i := k)
  exact continuous_induced_dom

noncomputable def evalS (x : M.{u}) : StrongDual ℂ (SmoothFunctions 1 M.{u}) where
  toFun g := g.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have h := (UniformOnFun.uniformContinuous_eval_of_mem
      (β := E [×0]→L[ℝ] ℂ) (s := {x.down})
      {L : Set E | IsCompact L ∧ L ⊆ (chartAt E x).target} (x := x.down)
      (by simp) (show {x.down} ∈ {L : Set E | IsCompact L ∧ L ⊆ (chartAt E x).target} by
        simp [chart])).continuous.comp (smooth_weight_cont x 0)
    have h' := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℂ (fun _ => 0)).continuous.comp h
    convert h' using 1
    funext g
    change g.val x = iteratedFDeriv ℝ 0 (fun z => g.val (ULift.up z)) x.down (fun _ => 0)
    rw [iteratedFDeriv_zero_apply]

theorem scalar_tendsto (g : SmoothFunctions 1 M.{u}) :
    Tendsto (fun c : ℂ => c • g) (𝓝 0) (𝓝 0) := by
  change Tendsto _ _ (@nhds _ (⨅ x : M.{u}, ⨅ k : ℕ,
    let e := chartAt E x
    TopologicalSpace.induced
      (fun f : SmoothFunctions 1 M.{u} =>
        UniformOnFun.ofFun {L : Set E | IsCompact L ∧ L ⊆ e.target}
          (iteratedFDeriv ℝ k (fun z => f.val (e.symm z)))) inferInstance) 0)
  rw [nhds_iInf, tendsto_iInf]
  intro x
  rw [nhds_iInf, tendsto_iInf]
  intro k
  rw [nhds_induced, tendsto_comap_iff, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro L hL
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hLc : IsCompact L := hL.1
  obtain ⟨C, hC⟩ := hLc.exists_bound_of_continuousOn
    ((smooth_contDiff g).continuous_iteratedFDeriv (show (k : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).continuousOn
  let D := max 1 C
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (div_pos hε hD)] with c hc z hz
  have hc' : ‖c‖ < ε / D := by simpa [Metric.mem_ball, dist_zero_right] using hc
  change dist (iteratedFDeriv ℝ k (fun z => (0 : SmoothFunctions 1 M.{u}).val ((chartAt E x).symm z)) z)
    (iteratedFDeriv ℝ k (fun z => (c • g).val ((chartAt E x).symm z)) z) < ε
  simp only [chart_eq]
  change dist (iteratedFDeriv ℝ k (fun _ : E => (0 : ℂ)) z)
    (iteratedFDeriv ℝ k (fun z : E => c • g.val (ULift.up z)) z) < ε
  rw [iteratedFDeriv_const_smul_apply' (a := c) (f := fun z : E => g.val (ULift.up z))
    ((smooth_contDiff g).of_le (show (k : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    show (fun _ : E => (0 : ℂ)) = 0 from rfl, iteratedFDeriv_zero, Pi.zero_apply, dist_zero_left]
  calc
    ‖c • iteratedFDeriv ℝ k (fun z : E => g.val (ULift.up z)) z‖ ≤ ‖c‖ * ‖iteratedFDeriv ℝ k (fun z : E => g.val (ULift.up z)) z‖ := norm_smul_le _ _
    _ ≤ ‖c‖ * D := mul_le_mul_of_nonneg_left ((hC z hz).trans (le_max_right _ _)) (norm_nonneg _)
    _ < ε := (lt_div_iff₀ hD).mp hc'

theorem singleton_bounded (g : SmoothFunctions 1 M.{u}) :
    IsVonNBounded ℂ ({g} : Set (SmoothFunctions 1 M.{u})) := by
  intro V hV
  apply (absorbs_iff_eventually_nhds_zero (mem_of_mem_nhds hV)).2
  filter_upwards [(scalar_tendsto g).eventually_mem hV] with c hc
  intro x hx
  rw [mem_singleton_iff] at hx
  simpa [hx] using hc

theorem dual_eval_cont (g : SmoothFunctions 1 M.{u}) :
    Continuous (fun u : StrongDual ℂ (SmoothFunctions 1 M.{u}) => u g) := by
  exact (UniformOnFun.uniformContinuous_eval_of_mem (β := ℂ)
    (s := {g}) {s : Set (SmoothFunctions 1 M.{u}) | IsVonNBounded ℂ s} (x := g) (by simp)
    (show {g} ∈ {s : Set (SmoothFunctions 1 M.{u}) | IsVonNBounded ℂ s} from singleton_bounded g)).continuous.comp
      ContinuousLinearMap.isUniformEmbedding_toUniformOnFun.isInducing.continuous

noncomputable def μ : Measure M.{u} :=
  Measure.map (MeasurableEquiv.ulift.symm : E → M.{u}) volume

theorem oriented : OrientedSmoothVolume (d := 1) (μ : Measure M.{u}) := by
  refine ⟨{chart}, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [Set.mem_singleton_iff] at he
    subst e
    exact IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (0 : M.{u})
  · intro x
    exact ⟨chart, by simp, by change x ∈ univ; simp⟩
  · intro e he e' he' x hx
    rw [Set.mem_singleton_iff] at he he'
    subst e e'
    change 0 < LinearMap.det (fderiv ℝ (fun z : E => z) x.down).toLinearMap
    simp
  · intro e he
    rw [Set.mem_singleton_iff] at he
    subst e
    refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => zero_lt_one, ?_⟩
    change Measure.map ULift.down (μ.restrict univ) = (volume.restrict univ).withDensity _
    simp only [Measure.restrict_univ, ENNReal.ofReal_one]
    change Measure.map (MeasurableEquiv.ulift : M.{u} → E) μ = volume.withDensity 1
    rw [withDensity_one, μ, Measure.map_map MeasurableEquiv.ulift.measurable MeasurableEquiv.ulift.symm.measurable]
    exact Measure.map_id

end OMA.Aux_mo_321160

open OMA.S_mo_321160 OMA.Aux_mo_321160
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff Manifold UniformConvergence Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321160.main) := by
  classical
  intro h
  let _ : ConnectedSpace M.{u_1} := Homeomorph.ulift.connectedSpace_iff.mpr (inferInstance : ConnectedSpace E)
  obtain ⟨p, hp⟩ := NormedSpace.exists_lt_norm ℝ M.{u_1} 3
  let K : Set M.{u_1} := Metric.closedBall 0 1 ∪ {p}
  have hK : IsCompact K := (isCompact_closedBall _ _).union isCompact_singleton
  have hKi : (interior K).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one)
      (Metric.ball_subset_closedBall.trans subset_union_left)
  obtain ⟨Φ, Ψ, hΦΨ⟩ := h 1 (by decide) M.{u_1} μ oriented K hK hKi
  have hpK : p ∈ K := by simp [K]
  have hpball : p ∉ Metric.closedBall (0 : M.{u_1}) 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hpzero (f : testFunctions (d := 1) K) : f.val.val p = 0 := by
    by_contra hne
    let U : Set M.{u_1} := (f.val.val ⁻¹' {0}ᶜ) \ Metric.closedBall 0 1
    have hU : IsOpen U := (isOpen_compl_singleton.preimage (ContMDiff.continuous f.val.property)).sdiff
      Metric.isClosed_closedBall
    have hpU : p ∈ U := ⟨hne, hpball⟩
    have hsub : U ⊆ ({p} : Set M.{u_1}) := by
      intro x hx
      have hxK : x ∈ K := by
        by_contra hnot
        exact hx.1 (f.property x hnot)
      exact hxK.resolve_left hx.2
    have hEq : U = {p} := subset_antisymm hsub (singleton_subset_iff.mpr hpU)
    have hcl : IsClopen ({p} : Set M.{u_1}) := ⟨isClosed_singleton, hEq ▸ hU⟩
    have hAll := hcl.eq_univ (singleton_nonempty p)
    have hz : (0 : M.{u_1}) ∈ ({p} : Set M.{u_1}) := by rw [hAll]; exact mem_univ _
    rw [mem_singleton_iff] at hz
    rw [← hz, norm_zero] at hp
    linarith
  let b : ContDiffBump p.down := ⟨1/2, 1, by norm_num, by norm_num⟩
  let g : SmoothFunctions 1 M.{u_1} := ⟨fun x => (b x.down : ℂ), by
    apply (smooth_iff _).mpr
    exact Complex.ofRealCLM.contDiff.comp b.contDiff⟩
  have hgp : g.val p = 1 := by
    change (b p.down : ℂ) = 1
    rw [b.one_of_mem_closedBall (by simp [b])]
    norm_num
  have hgb (x : M.{u_1}) (hx : x ∈ Metric.closedBall (0 : M.{u_1}) 1) : g.val x = 0 := by
    have hdist := dist_triangle p x (0 : M.{u_1})
    rw [dist_zero_right, dist_comm p x, dist_zero_right] at hdist
    have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
    change (b x.down : ℂ) = 0
    rw [b.zero_of_le_dist (by change 1 ≤ dist x p; linarith)]
    norm_num
  let D : supportedDistributions (d := 1) K := ⟨evalS p, by
    intro a ha
    change a.val p = 0
    by_contra hn
    exact (ha (subset_tsupport _ hn)) hpK⟩
  have hzero (f : testFunctions (d := 1) K) :
      (∫ x, f.val.val x * g.val x ∂(μ : Measure M.{u_1})) = 0 := by
    have heq : (fun x => f.val.val x * g.val x) = fun _ => 0 := by
      funext x
      by_cases hx : x ∈ K
      · rcases hx with hx | hx
        · rw [hgb x hx, mul_zero]
        · rw [Set.mem_singleton_iff] at hx
          rw [hx, hpzero f, zero_mul]
      · rw [f.property x hx, zero_mul]
    rw [heq, integral_zero]
  let H : StrongDual ℂ RapidSequences → ℂ := fun v => (Ψ.symm v).val g
  have hH : Continuous H :=
    (dual_eval_cont g).comp (continuous_subtype_val.comp Ψ.symm.continuous)
  have he (n : ℕ) : H (evalR n) = 0 := by
    obtain ⟨u, hu, huv⟩ := hΦΨ (Φ.symm (e n))
    have hu' : Ψ u = evalR n := by
      ext a
      rw [huv, Φ.apply_symm_apply]
      change (∑' i, (if i = n then 1 else 0) * a.val i) = a.val n
      rw [tsum_eq_single n]
      · simp
      · intro i hi
        simp [hi]
    rw [← hu']
    change (Ψ.symm (Ψ u)).val g = 0
    rw [Ψ.symm_apply_apply, hu, hzero]
  have hz (v : StrongDual ℂ RapidSequences) : H v = 0 := by
    have ht := hH.continuousAt.tendsto.comp (dualCut_tendsto v)
    have hh : H ∘ dualCut v = fun _ => 0 := by
      funext N
      change (Ψ.symm (dualCut v N)).val g = 0
      rw [dualCut, map_sum]
      change (∑ i ∈ Finset.range N, Ψ.symm (v (e i) • evalR i)).val g = 0
      simp only [map_smul]
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, sum_apply, smul_apply, smul_eq_mul]
      change (∑ i ∈ Finset.range N, v (e i) * H (evalR i)) = 0
      simp [he]
    rw [hh] at ht
    exact (tendsto_nhds_unique ht tendsto_const_nhds)
  have hD := hz (Ψ D)
  change (Ψ.symm (Ψ D)).val g = 0 at hD
  rw [Ψ.symm_apply_apply] at hD
  change g.val p = 0 at hD
  rw [hgp] at hD
  exact one_ne_zero hD
