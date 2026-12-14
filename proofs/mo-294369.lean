import OMAStatements.S_mo_294369

/-
Crux. For every d r : ℕ with r + 1 ≤ d, every type N with a topology, a
chart structure modeled on Coordinates d, an IsManifold structure of order ∞
for its real model with corners, and T2Space and SecondCountableTopology
instances, every orientation : OrientationForm d N, every g : Metric d N,
every y : N, and every β : CoordForm d (r + 1), there exists
η : Form d (r + 1) N such that IsSmoothForm η and IsCoclosed g η.
Writing t = chartAt (Coordinates d) y y, it satisfies formInChart η y t = β,
and for every u : Coordinates d and every w : Fin (r + 1) → Coordinates d,
  covariantDerivativeInChart (metricInChart g y)
    (fun p v => formInChart η y p v) t u w = 0.
-/

open OMA.S_mo_294369
open scoped Manifold ContDiff BigOperators Topology
open Filter Set Bundle Function
open scoped Matrix

namespace OMA.Mo294369

universe u v

variable {d r : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
  [IsManifold 𝓘(ℝ, Coordinates d) ∞ M]
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (Coordinates d) N]
  [IsManifold 𝓘(ℝ, Coordinates d) ∞ N]

noncomputable abbrev model (d : ℕ) := 𝓘(ℝ, Coordinates d)

private theorem inverseChartDerivative (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) :
    mfderiv (model d) (model d) (chartAt (Coordinates d) x).symm p =
      tangentCoordChange (model d) x ((chartAt (Coordinates d) x).symm p)
        ((chartAt (Coordinates d) x).symm p) := by
  have h := mdifferentiableAt_atlas_symm (I := model d) (chart_mem_atlas (Coordinates d) x) hp
  rw [h.mfderiv, tangentCoordChange_def]
  have he : extChartAt (model d) x ((chartAt (Coordinates d) x).symm p) = p :=
    (chartAt (Coordinates d) x).right_inv hp
  rw [he]
  rfl

private theorem pullback_chart (f : M → N) (hf : ContMDiff (model d) (model d) ∞ f)
    (x : M) (form : Form d (r + 1) N) :
    let c := chartAt (Coordinates d) x
    let e := chartAt (Coordinates d) (f x)
    let z := c x
    let F := (e : N → Coordinates d) ∘ f ∘ c.symm
    ContDiffAt ℝ ∞ F z ∧
      formInChart (pullback f form) x =ᶠ[𝓝 z]
        fun p => (formInChart form (f x) (F p)).compContinuousLinearMap (fderiv ℝ F p) := by
  let c := chartAt (Coordinates d) x
  let e := chartAt (Coordinates d) (f x)
  let z := c x
  let G : Coordinates d → M := c.symm
  let F := (e : N → Coordinates d) ∘ f ∘ G
  change ContDiffAt ℝ ∞ F z ∧ _
  have hz : z ∈ c.target := c.map_source (mem_chart_source (Coordinates d) x)
  have hc : c.symm z = x := c.left_inv (mem_chart_source (Coordinates d) x)
  have ht : f (c.symm z) ∈ e.source := by
    rw [hc]
    exact mem_chart_source (Coordinates d) (f x)
  have hsmooth (p : Coordinates d) (hp : p ∈ c.target) (hq : f (c.symm p) ∈ e.source) :=
    (contMDiffOn_chart (I := model d) (n := ∞) (x := f x)).contMDiffAt
      (e.open_source.mem_nhds hq) |>.comp p
      ((hf (c.symm p)).comp p
        ((contMDiffOn_chart_symm (I := model d) (n := ∞) (x := x)).contMDiffAt
          (c.open_target.mem_nhds hp)))
  refine ⟨(hsmooth z hz ht).contDiffAt, ?_⟩
  have hcnear : ∀ᶠ p in 𝓝 z, p ∈ c.target := c.open_target.mem_nhds hz
  have henear : ∀ᶠ p in 𝓝 z, f (c.symm p) ∈ e.source :=
    ((hf.continuous.continuousAt).comp (c.continuousAt_symm hz)).preimage_mem_nhds
      (e.open_source.mem_nhds ht)
  filter_upwards [hcnear, henear] with p hp hq
  let y := c.symm p
  have hright : e.symm (F p) = f y := e.left_inv hq
  have hy : MDifferentiableAt (model d) (model d) G p :=
    mdifferentiableAt_atlas_symm (I := model d) (chart_mem_atlas (Coordinates d) x) hp
  have hf' := (hf y).mdifferentiableAt (by simp)
  have he : MDifferentiableAt (model d) (model d) e (f y) :=
    mdifferentiableAt_atlas (I := model d) (chart_mem_atlas (Coordinates d) (f x)) hq
  have hJ : fderiv ℝ F p =
      (tangentCoordChange (model d) (f y) (f x) (f y)).comp
        ((mfderiv (model d) (model d) f y).comp (tangentCoordChange (model d) x y y)) := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv (model d) (model d) ((e : N → Coordinates d) ∘ f ∘ G) p = _
    have hinner := mfderiv_comp p hf' hy
    have houter := mfderiv_comp p he (hf'.comp p hy)
    have htarg := mfderiv_chartAt_eq_tangentCoordChange (I := model d) hq
    have hsource := inverseChartDerivative x p hp
    exact houter.trans ((congrArg₂ ContinuousLinearMap.comp htarg hinner).trans
      (congrArg (fun L => (tangentCoordChange (model d) (f y) (f x) (f y)).comp
        ((mfderiv (model d) (model d) f y).comp L)) hsource))
  ext w
  change form (f y) (fun l => mfderiv (model d) (model d) f y
      (tangentCoordChange (model d) x y y (w l))) =
    form (e.symm (F p))
      (fun l => tangentCoordChange (model d) (f x) (e.symm (F p)) (e.symm (F p))
        (fderiv ℝ F p (w l)))
  rw [hright, hJ]
  congr 1
  funext l
  change _ = tangentCoordChange (model d) (f x) (f y) (f y)
    (tangentCoordChange (model d) (f y) (f x) (f y) _)
  have hs : f y ∈ (extChartAt (model d) (f y)).source := by
    rw [extChartAt_source]
    exact mem_chart_source (Coordinates d) (f y)
  have ht : f y ∈ (extChartAt (model d) (f x)).source := by
    rw [extChartAt_source]
    exact hq
  rw [tangentCoordChange_comp (I := model d) ⟨⟨hs, ht⟩, hs⟩, tangentCoordChange_self hs]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem extend_chart_germ [T2Space M] (x : M) (Q : Coordinates d → ℝ)
    (hQ : ContDiff ℝ ∞ Q) :
    ∃ f : M → ℝ, ContMDiff (model d) 𝓘(ℝ) ∞ f ∧
      f ∘ (chartAt (Coordinates d) x).symm =ᶠ[𝓝 (chartAt (Coordinates d) x x)] Q := by
  let c := chartAt (Coordinates d) x
  let z := c x
  let b : SmoothBumpFunction (model d) x := Classical.choice inferInstance
  let f : M → ℝ := fun y => b y • Q (c y)
  have hchart : ContMDiffOn (model d) (model d) ∞ c c.source := contMDiffOn_chart
  refine ⟨f, b.contMDiff_smul (hQ.contMDiff.comp_contMDiffOn hchart), ?_⟩
  have hz : z ∈ c.target := c.map_source (mem_chart_source _ _)
  have ht : Tendsto (↑c.symm : Coordinates d → M) (𝓝 z) (𝓝 x) := by
    have h := (c.continuousAt_symm hz).tendsto
    rw [c.left_inv (mem_chart_source _ _)] at h
    exact h
  have hb := b.eventuallyEq_one.comp_tendsto ht
  filter_upwards [hb, c.open_target.mem_nhds hz] with p hp hpt
  change b (c.symm p) = 1 at hp
  change b (c.symm p) • Q (c (c.symm p)) = Q p
  rw [hp, one_smul, c.right_inv hpt]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem exists_scalar_jet [T2Space M] (x : M)
    (L : Coordinates d →L[ℝ] ℝ)
    (B : Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) :
    ∃ f : M → ℝ, ContMDiff (model d) 𝓘(ℝ) ∞ f ∧
      let c := chartAt (Coordinates d) x
      let z := c x
      let F := f ∘ c.symm
      fderiv ℝ F z = L ∧ fderiv ℝ (fderiv ℝ F) z = B := by
  let z := chartAt (Coordinates d) x x
  let Q (p : Coordinates d) : ℝ := L (p - z) + (1 / 2 : ℝ) * B (p - z) (p - z)
  have hQ : ContDiff ℝ ∞ Q := by dsimp [Q]; fun_prop
  obtain ⟨f, hf, heq⟩ := extend_chart_germ x Q hQ
  refine ⟨f, hf, ?_⟩
  have hder (p : Coordinates d) : fderiv ℝ Q p = L + B (p - z) := by
    have hp : HasFDerivAt (fun y : Coordinates d => y - z)
        (ContinuousLinearMap.id ℝ (Coordinates d)) p := (hasFDerivAt_id p).sub_const z
    have hL := L.hasFDerivAt.comp p hp
    have hquad := (B.hasFDerivAt.comp p hp).clm_apply hp
    have h := (hL.add (hquad.const_mul (1 / 2 : ℝ))).fderiv
    change fderiv ℝ Q p = _ at h
    rw [h]
    ext u
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, Function.comp_apply]
    rw [hB u (p - z)]
    ring
  constructor
  · rw [heq.fderiv_eq, hder]
    simp [z]
  · rw [heq.fderiv.fderiv_eq]
    have he : fderiv ℝ Q = fun p => L + B (p - z) := funext hder
    rw [he]
    have hz : HasFDerivAt (fun p : Coordinates d => p - z)
        (ContinuousLinearMap.id ℝ (Coordinates d)) z := (hasFDerivAt_id z).sub_const z
    simpa using ((B.hasFDerivAt.comp z hz).const_add L).fderiv


set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem metric_chart_smooth (g : Metric d M) (x : M) (u v : Coordinates d) :
    ContDiffOn ℝ ∞ (fun p => metricInChart g x p u v) (chartAt (Coordinates d) x).target := by
  let c := chartAt (Coordinates d) x
  let e := trivializationAt (Coordinates d) (TangentSpace (model d) : M → Type) x
  let vector (w : Coordinates d) (p : Coordinates d) : TangentSpace (model d) (c.symm p) :=
    tangentCoordChange (model d) x (c.symm p) (c.symm p) w
  have hbase : ContMDiffOn (model d) (model d) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hvector (w : Coordinates d) :
      ContMDiffOn (model d) ((model d).prod (model d)) ∞
        (fun p => TotalSpace.mk' (Coordinates d) (c.symm p) (vector w p)) c.target := by
    have hpair : ContMDiffOn (model d) ((model d).prod (model d)) ∞
        (fun p => (c.symm p, w)) c.target := hbase.prodMk contMDiffOn_const
    have hm : MapsTo (fun p => (c.symm p, w)) c.target e.target := by
      intro p hp
      change (c.symm p, w) ∈ (trivializationAt (Coordinates d)
        (TangentSpace (model d) : M → Type) x).target
      rw [TangentBundle.trivializationAt_target]
      exact ⟨c.map_target hp, mem_univ _⟩
    refine (e.contMDiffOn_symm.comp hpair hm).congr ?_
    intro p hp
    have hx : c.symm p ∈ e.baseSet := by
      change c.symm p ∈ (trivializationAt (Coordinates d)
        (TangentSpace (model d) : M → Type) x).baseSet
      rw [TangentBundle.trivializationAt_baseSet]
      exact c.map_target hp
    have hcore : e.symmL ℝ (c.symm p) =
        tangentCoordChange (model d) x (c.symm p) (c.symm p) :=
      TangentBundle.symmL_trivializationAt_eq_core (I := model d) (c.map_target hp)
    change TotalSpace.mk' _ (c.symm p) (vector w p) = e.toOpenPartialHomeomorph.symm (c.symm p, w)
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ hx]
    rw [show ((e.continuousLinearEquivAt ℝ (c.symm p) hx).symm : Coordinates d →
      TangentSpace (model d) (c.symm p)) = e.symmL ℝ (c.symm p) from
        e.symm_continuousLinearEquivAt_eq hx, hcore]
    rfl
  have hform := g.contMDiff.comp_contMDiffOn hbase
  have h := hform.clm_bundle_apply₂ (E₃ := Bundle.Trivial M ℝ) (F₃ := ℝ)
    (F₁ := Coordinates d) (F₂ := Coordinates d) (hvector u) (hvector v)
  apply ContMDiffOn.contDiffOn
  intro p hp
  have hh := h p hp
  simp only [contMDiffWithinAt_totalSpace] at hh
  exact hh.2

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem coordinate_sum (v : Coordinates d) :
    (∑ i, v i • coordinateVector i) = v := by
  classical
  have h (i : Fin d) : v i • coordinateVector i = Pi.single i (v i) := by
    ext j
    by_cases hij : j = i
    · subst j
      simp [coordinateVector]
    · simp [coordinateVector, Pi.single_eq_of_ne hij]
  simp_rw [h]
  exact Finset.univ_sum_single v


set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem swap_volume_slots {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (vol : E [⋀^ι]→L[ℝ] ℝ) (v : ι → E) {a b : ι} (hab : a ≠ b)
    (x y : E) [DecidableEq ι] :
    vol (update (update v a x) b y) = -vol (update (update v a y) b x) := by
  have he : update (update v a y) b x ∘ Equiv.swap a b = update (update v a x) b y := by
    funext i
    by_cases ha : i = a
    · subst i
      simp [hab]
    by_cases hb : i = b
    · subst i
      simp [hab]
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]
  rw [← he]
  exact vol.toAlternatingMap.map_swap _ hab

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem symmetric_volume_sum {ι I E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [DecidableEq ι]
    (vol : E [⋀^ι]→L[ℝ] ℝ) (v : ι → E) {a b : ι} (hab : a ≠ b)
    (s : I → E) (H : I → I → ℝ) (hH : ∀ i j, H i j = H j i) :
    (∑ i, ∑ j, H i j * vol (update (update v a (s i)) b (s j))) = 0 := by
  let q i j := H i j * vol (update (update v a (s i)) b (s j))
  have hq (i j : I) : q i j = -q j i := by
    dsimp [q]
    rw [hH i j, swap_volume_slots vol v hab (s i) (s j), mul_neg]
  change (∑ i, ∑ j, q i j) = 0
  have he : (∑ i, ∑ j, q i j) = -(∑ i, ∑ j, q i j) := calc
    _ = ∑ i, ∑ j, q j i := Finset.sum_comm
    _ = -(∑ i, ∑ j, q i j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hq j i
  linarith

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gradient_trace_cancel {ι I E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [DecidableEq ι]
    (vol : E [⋀^ι]→L[ℝ] ℝ) (v : ι → E) {a b : ι} (hab : a ≠ b)
    (e : I → E) (B H : I → I → ℝ) (hH : ∀ i j, H i j = H j i) :
    let s := fun i => ∑ j, B i j • e j
    let P := fun i => ∑ j, H i j • s j
    (∑ i, ∑ j, B i j * vol (update (update v a (P i)) b (e j))) = 0 := by
  let s := fun i => ∑ j, B i j • e j
  let P := fun i => ∑ j, H i j • s j
  change (∑ i, ∑ j, B i j * vol (update (update v a (P i)) b (e j))) = 0
  calc
    _ = ∑ i, vol (update (update v a (P i)) b (s i)) := by
      classical
      apply Finset.sum_congr rfl
      intro i _
      change (∑ j, B i j * vol.toAlternatingMap (update (update v a (P i)) b (e j))) =
        vol.toAlternatingMap (update (update v a (P i)) b (∑ j, B i j • e j))
      rw [AlternatingMap.map_update_sum]
      simp only [AlternatingMap.map_update_smul, smul_eq_mul]
    _ = ∑ i, ∑ j, H i j * vol (update (update v a (s j)) b (s i)) := by
      classical
      apply Finset.sum_congr rfl
      intro i _
      rw [Function.update_comm hab (P i) (s i) v]
      change vol.toAlternatingMap (update (update v b (s i)) a (P i)) = _
      simp only [P, AlternatingMap.map_update_sum, AlternatingMap.map_update_smul,
        smul_eq_mul, ContinuousAlternatingMap.coe_toAlternatingMap]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Function.update_comm hab (s j) (s i) v]
    _ = ∑ i, ∑ j, H i j * vol (update (update v a (s i)) b (s j)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hH i j]
    _ = 0 := symmetric_volume_sum vol v hab s H hH

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def chartMetricCLM (g : Metric d M) (x : M) (p : Coordinates d) :
    Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ :=
  let y := (chartAt (Coordinates d) x).symm p
  let C := tangentCoordChange (model d) x y y
  ((ContinuousLinearMap.compL ℝ (Coordinates d) (Coordinates d) ℝ).flip C).comp
    ((g.inner y).comp C)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem chartMetricCLM_apply (g : Metric d M) (x : M) (p u v : Coordinates d) :
    chartMetricCLM g x p u v = metricInChart g x p u v := rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem coordinate_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Coordinates d →L[ℝ] E) (v : Coordinates d) :
    L v = ∑ i, v i • L (coordinateVector i) := by
  conv_lhs => rw [← coordinate_sum v]
  rw [map_sum]
  simp only [map_smul]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem bilinear_expand (Q : Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ)
    (u v : Coordinates d) :
    Q u v = ∑ i, ∑ j, u i * Q (coordinateVector i) (coordinateVector j) * v j := by
  conv_lhs => rw [coordinate_expand Q u]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinate_expand (Q (coordinateVector i)) v, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_eq_mul]
  ring

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem chartMetricCLM_smooth (g : Metric d M) (x : M) :
    ContDiffOn ℝ ∞ (chartMetricCLM g x) (chartAt (Coordinates d) x).target := by
  let L (i j : Fin d) : Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj j)
  have h (p : Coordinates d) :
      chartMetricCLM g x p = ∑ i, ∑ j, metricInChart g x p
        (coordinateVector i) (coordinateVector j) • L i j := by
    ext u v
    rw [bilinear_expand]
    simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      chartMetricCLM_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    ring
  rw [funext h]
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  letI : NormedSpace ℝ (Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ) := inferInstance
  exact (metric_chart_smooth g x _ _).smul_const (L i j)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def gram (Q : Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => Q (coordinateVector i) (coordinateVector j)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem bilinear_dotProduct (Q : Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ)
    (u v : Coordinates d) : Q u v = u ⬝ᵥ (gram Q *ᵥ v) := by
  rw [bilinear_expand]
  simp only [dotProduct, Matrix.mulVec, gram, Matrix.of_apply, Finset.mul_sum, mul_assoc]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem chartMetricCLM_symm (g : Metric d M) (x : M) (p u v : Coordinates d) :
    chartMetricCLM g x p u v = chartMetricCLM g x p v u := by
  simp only [chartMetricCLM_apply, metricInChart]
  exact g.symm _ _ _

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem chartMetricCLM_posDef (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) :
    (gram (chartMetricCLM g x p)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simpa [gram, Matrix.conjTranspose_apply] using
      (chartMetricCLM_symm g x p (coordinateVector j) (coordinateVector i))
  · intro u hu
    rw [star_trivial, ← bilinear_dotProduct, chartMetricCLM_apply]
    let y := (chartAt (Coordinates d) x).symm p
    let C := tangentCoordChange (model d) x y y
    change 0 < g.inner y (C u) (C u)
    apply g.pos y (C u)
    intro hn
    have hx : y ∈ (extChartAt (model d) x).source := by
      rw [extChartAt_source]
      exact (chartAt (Coordinates d) x).map_target hp
    have hy : y ∈ (extChartAt (model d) y).source := by
      rw [extChartAt_source]
      exact mem_chart_source _ _
    have he : tangentCoordChange (model d) y x y
        (tangentCoordChange (model d) x y y u) =
        tangentCoordChange (model d) y x y (0 : Coordinates d) :=
      congrArg (fun a : Coordinates d => tangentCoordChange (model d) y x y a) hn
    rw [tangentCoordChange_comp (I := model d) ⟨⟨hx, hy⟩, hx⟩,
      tangentCoordChange_self hx, map_zero] at he
    exact hu he

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem chartMetric_deriv (g : Metric d M) (x : M) (p u v : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) :
    fderiv ℝ (fun z => metricInChart g x z u v) p =
      (((ContinuousLinearMap.apply ℝ ℝ v).comp
        (ContinuousLinearMap.apply ℝ (Coordinates d →L[ℝ] ℝ) u))).comp
          (fderiv ℝ (chartMetricCLM g x) p) := by
  let E := (chartAt (Coordinates d) x)
  have hd := ((chartMetricCLM_smooth g x).contDiffAt (E.open_target.mem_nhds hp)).differentiableAt
    (by simp)
  have h := ((ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ (Coordinates d →L[ℝ] ℝ) u)).hasFDerivAt.comp p hd.hasFDerivAt
  exact h.fderiv

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def metricDerivative (g : Metric d M) (x : M) (p : Coordinates d) :
    Coordinates d →L[ℝ] Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ :=
  fderiv ℝ (chartMetricCLM g x) p

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem metricDerivative_apply (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) (u v w : Coordinates d) :
    metricDerivative g x p u v w = fderiv ℝ (fun z => metricInChart g x z v w) p u := by
  rw [chartMetric_deriv g x p v w hp]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem metricDerivative_symm (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) (u v w : Coordinates d) :
    metricDerivative g x p u v w = metricDerivative g x p u w v := by
  rw [metricDerivative_apply g x p hp, metricDerivative_apply g x p hp]
  congr 2
  funext z
  exact chartMetricCLM_symm g x z v w

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def lowerConnection
    (D : Coordinates d →L[ℝ] Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ) :
    Coordinates d →L[ℝ] Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ :=
  letI : NormedAddCommGroup (Coordinates d →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ) := inferInstance
  let flipInner := ContinuousLinearMap.flipₗᵢ ℝ (Coordinates d) (Coordinates d) ℝ
  (1 / 2 : ℝ) • (D + D.flip - flipInner.toContinuousLinearEquiv.toContinuousLinearMap.comp D.flip)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem lowerConnection_apply
    (D : Coordinates d →L[ℝ] Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ)
    (u v w : Coordinates d) :
    lowerConnection D u v w = (D u v w + D v u w - D w u v) / 2 := by
  simp only [lowerConnection, smul_apply, smul_eq_mul, sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
  change (1 / 2 : ℝ) * (D u v w + D v u w - D w u v) = _
  ring

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def covectorComponents :
    (Coordinates d →L[ℝ] ℝ) →L[ℝ] Coordinates d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def matrixCLM (A : Matrix (Fin d) (Fin d) ℝ) :
    Coordinates d →L[ℝ] Coordinates d :=
  (Matrix.mulVecLin A).toContinuousLinearMap

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem matrixCLM_apply (A : Matrix (Fin d) (Fin d) ℝ) (v : Coordinates d) :
    matrixCLM A v = A *ᵥ v := rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def raiseIndex (Q : Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ) :
    (Coordinates d →L[ℝ] ℝ) →L[ℝ] Coordinates d :=
  (matrixCLM (gram Q)⁻¹).comp covectorComponents

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem pair_raiseIndex (Q : Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ)
    (hQ : IsUnit (gram Q).det) (L : Coordinates d →L[ℝ] ℝ) (w : Coordinates d) :
    Q w (raiseIndex Q L) = L w := by
  rw [bilinear_dotProduct]
  change w ⬝ᵥ (gram Q *ᵥ (matrixCLM (gram Q)⁻¹ (covectorComponents L))) = L w
  rw [matrixCLM_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec]
  rw [coordinate_expand L w]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def connectionCLM (g : Metric d M) (x : M) (p : Coordinates d) :
    Coordinates d →L[ℝ] Coordinates d →L[ℝ] Coordinates d :=
  ((ContinuousLinearMap.compL ℝ (Coordinates d) (Coordinates d →L[ℝ] ℝ) (Coordinates d))
    (raiseIndex (chartMetricCLM g x p))).comp (lowerConnection (metricDerivative g x p))

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem connectionCLM_apply (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) (u v : Coordinates d) :
    connectionCLM g x p u v = christoffel (metricInChart g x) p u v := by
  change matrixCLM (gram (chartMetricCLM g x p))⁻¹
    (covectorComponents (lowerConnection (metricDerivative g x p) u v)) = _
  rw [matrixCLM_apply]
  ext i
  simp only [Matrix.mulVec, dotProduct, covectorComponents, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.apply_apply, lowerConnection_apply, metricDerivative_apply g x p hp,
    christoffel]
  apply Finset.sum_congr rfl
  intro j _
  rw [show inverseMetric (metricInChart g x p) = (gram (chartMetricCLM g x p))⁻¹ from rfl]
  ring

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem connectionCLM_symm (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) (u v : Coordinates d) :
    connectionCLM g x p u v = connectionCLM g x p v u := by
  rw [connectionCLM_apply g x p hp, connectionCLM_apply g x p hp]
  ext i
  simp only [christoffel, add_comm]
  congr 1
  funext j
  have h : (fun q => metricInChart g x q u v) = fun q => metricInChart g x q v u :=
    funext fun q => chartMetricCLM_symm g x q u v
  rw [h]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem metric_compatibility (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) (u v w : Coordinates d) :
    metricDerivative g x p u v w =
      chartMetricCLM g x p (connectionCLM g x p u v) w +
      chartMetricCLM g x p v (connectionCLM g x p u w) := by
  let Q := chartMetricCLM g x p
  let D := metricDerivative g x p
  have hQ : IsUnit (gram Q).det :=
    (isUnit_iff_ne_zero.mpr (chartMetricCLM_posDef g x p hp).det_pos.ne')
  rw [chartMetricCLM_symm g x p (connectionCLM g x p u v) w]
  change D u v w =
    Q w (raiseIndex Q (lowerConnection D u v)) +
    Q v (raiseIndex Q (lowerConnection D u w))
  rw [pair_raiseIndex Q hQ, pair_raiseIndex Q hQ, lowerConnection_apply, lowerConnection_apply]
  rw [metricDerivative_symm g x p hp u w v]
  ring

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem basisFun_coordinates :
    ⇑(Pi.basisFun ℝ (Fin d)) = (coordinateVector : Fin d → Coordinates d) := by
  funext i
  exact Pi.basisFun_apply ℝ (Fin d) i

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem topForm_eval (A : CoordForm d d) (v : Fin d → Coordinates d) :
    A v = A coordinateVector * (Matrix.of v).det := by
  have h := congrArg (fun B : (Coordinates d) [⋀^Fin d]→ₗ[ℝ] ℝ => B v)
    (A.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin d)))
  simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, basisFun_coordinates,
    AlternatingMap.smul_apply, smul_eq_mul, Pi.basisFun_det_apply] using h

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem topForm_ext_coordinate {A B : CoordForm d d}
    (h : A coordinateVector = B coordinateVector) : A = B := by
  ext v
  rw [topForm_eval A v, topForm_eval B v, h]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem topForm_coordinate_ne_zero {A : CoordForm d d} (hA : A ≠ 0) :
    A coordinateVector ≠ 0 := by
  intro h
  apply hA
  apply topForm_ext_coordinate
  exact h

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gram_det_basis_change
    (Q : Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ) (v : Fin d → Coordinates d) :
    (Matrix.of (fun i j => Q (v i) (v j))).det = (Matrix.of v).det ^ 2 * (gram Q).det := by
  let A := Matrix.of v
  have h : Matrix.of (fun i j => Q (v i) (v j)) = A * (gram Q * A.transpose) := by
    ext i j
    change Q (v i) (v j) = _
    rw [bilinear_expand]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, gram, A,
      Finset.mul_sum, mul_assoc]
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def normalizedVolume (orientation : OrientationForm d M)
    (g : Metric d M) : Form d d M := fun x =>
  (Real.sqrt (gram (g.inner x)).det / |orientation.form x coordinateVector|) • orientation.form x

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def fiberMetric (g : Metric d M) (x : M) :
    Coordinates d →L[ℝ] Coordinates d →L[ℝ] ℝ := g.inner x

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem tangentMetric_posDef (g : Metric d M) (x : M) :
    (gram (fiberMetric g x)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [gram, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact g.symm x (coordinateVector j) (coordinateVector i)
  · intro u hu
    rw [star_trivial, ← bilinear_dotProduct]
    exact g.pos x u hu

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem normalizedVolume_square
    (orientation : OrientationForm d M) (g : Metric d M) (x : M) (v : Fin d → Coordinates d) :
    normalizedVolume orientation g x v ^ 2 =
      (Matrix.of (fun i j => g.inner x (v i) (v j))).det := by
  let A : CoordForm d d := orientation.form x
  let Q := fiberMetric g x
  change ((Real.sqrt (gram Q).det / |A coordinateVector|) * A v) ^ 2 =
    (Matrix.of (fun i j => Q (v i) (v j))).det
  rw [gram_det_basis_change, topForm_eval A v, mul_pow, mul_pow, div_pow,
    Real.sq_sqrt (tangentMetric_posDef g x).det_pos.le, sq_abs]
  have hn : A coordinateVector ≠ 0 :=
    topForm_coordinate_ne_zero (orientation.nonzero x)
  field_simp
  exact mul_comm _ _

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem formVolume_chart_square
    (orientation : OrientationForm d M) (g : Metric d M) (x : M) (p : Coordinates d)
    (v : Fin d → Coordinates d) :
    formInChart (normalizedVolume orientation g) x p v ^ 2 =
      (Matrix.of (fun i j => metricInChart g x p (v i) (v j))).det := by
  exact normalizedVolume_square orientation g _ _

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem formOrientation_chart_coordinate_ne
    (orientation : OrientationForm d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) :
    formInChart orientation.form x p coordinateVector ≠ 0 := by
  apply topForm_coordinate_ne_zero
  intro h
  let y := (chartAt (Coordinates d) x).symm p
  let C := tangentCoordChange (model d) x y y
  let D := tangentCoordChange (model d) y x y
  have hx : y ∈ (extChartAt (model d) x).source := by
    rw [extChartAt_source]
    exact (chartAt (Coordinates d) x).map_target hp
  have hy : y ∈ (extChartAt (model d) y).source := by
    rw [extChartAt_source]
    exact mem_chart_source _ _
  apply orientation.nonzero y
  ext v
  have hv := congrArg (fun A : CoordForm d d => A (fun i => D (v i))) h
  change orientation.form y (fun i => C (D (v i))) = 0 at hv
  have hCD (w : Coordinates d) : C (D w) = w := by
    change tangentCoordChange (model d) x y y (tangentCoordChange (model d) y x y w) = w
    rw [tangentCoordChange_comp (I := model d) ⟨⟨hy, hx⟩, hy⟩, tangentCoordChange_self hy]
  have he : (fun i => C (D (v i))) = v := funext fun i => hCD (v i)
  change orientation.form y v = 0
  exact he ▸ hv

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem contDiffOn_det_of_entries {S : Set (Coordinates d)}
    (A : Coordinates d → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) S) :
    ContDiffOn ℝ ∞ (fun p => (A p).det) S := by
  classical
  simp only [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  exact (contDiffOn_prod fun i _ => hA (σ i) i).const_smul _

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem smooth_form_eval (A : Form d r M) (hA : IsSmoothForm A) (x : M)
    (v : Fin r → Coordinates d) :
    ContDiffOn ℝ ∞ (fun p => formInChart A x p v) (chartAt (Coordinates d) x).target :=
  ((ContinuousMultilinearMap.apply ℝ _ ℝ v).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)).contDiff.comp_contDiffOn (hA x)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem normalizedVolume_chart_smooth (orientation : OrientationForm d M)
    (g : Metric d M) : IsSmoothForm (normalizedVolume orientation g) := by
  intro x
  let c := chartAt (Coordinates d) x
  let A := formInChart orientation.form x
  let vol := formInChart (normalizedVolume orientation g) x
  let D p := (gram (chartMetricCLM g x p)).det
  let h (p : Coordinates d) := A p coordinateVector
  have hD : ContDiffOn ℝ ∞ D c.target :=
    contDiffOn_det_of_entries (fun p => gram (chartMetricCLM g x p))
      (fun i j => metric_chart_smooth g x _ _)
  have hh : ContDiffOn ℝ ∞ h c.target := smooth_form_eval _ orientation.smooth x _
  have hDpos (p : Coordinates d) (hp : p ∈ c.target) : 0 < D p :=
    (chartMetricCLM_posDef g x p hp).det_pos
  have hhn (p : Coordinates d) (hp : p ∈ c.target) : h p ≠ 0 :=
    formOrientation_chart_coordinate_ne orientation x p hp
  have hSqrt : ContDiffOn ℝ ∞ (fun p => Real.sqrt (D p)) c.target :=
    fun p hp => (Real.contDiffAt_sqrt (hDpos p hp).ne').comp_contDiffWithinAt p (hD p hp)
  have hAbs : ContDiffOn ℝ ∞ (fun p => |h p|) c.target :=
    fun p hp => (contDiffAt_abs (hhn p hp)).comp_contDiffWithinAt p (hh p hp)
  refine ((hSqrt.div hAbs (fun p hp => abs_ne_zero.mpr (hhn p hp))).smul
    (orientation.smooth x)).congr ?_
  intro p hp
  let y := c.symm p
  let a := Real.sqrt (gram (g.inner y)).det / |orientation.form y coordinateVector|
  have ha : 0 ≤ a := div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hDeq : D p = (a * h p) ^ 2 := by
    change (Matrix.of (fun i j => metricInChart g x p (coordinateVector i) (coordinateVector j))).det = _
    rw [← formVolume_chart_square orientation g x p coordinateVector]
    rfl
  have hscalar : Real.sqrt (D p) / |h p| = a := by
    rw [hDeq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg ha, mul_div_cancel_right₀]
    exact abs_ne_zero.mpr (hhn p hp)
  change vol p = (Real.sqrt (D p) / |h p|) • A p
  rw [hscalar]
  ext w
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def metricGradient (g : Metric d M) (f : M → ℝ) (y : M) :
    Coordinates d :=
  raiseIndex (fiberMetric g y) (mfderiv (model d) 𝓘(ℝ) f y)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem metricGradient_pair (g : Metric d M) (f : M → ℝ) (y : M)
    (w : Coordinates d) :
    g.inner y w (metricGradient g f y) = mfderiv (model d) 𝓘(ℝ) f y w :=
  pair_raiseIndex (fiberMetric g y) (isUnit_iff_ne_zero.mpr
    (tangentMetric_posDef g y).det_pos.ne') (mfderiv (model d) 𝓘(ℝ) f y) w

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def gradientInChart (g : Metric d M) (f : M → ℝ) (x : M)
    (p : Coordinates d) : Coordinates d :=
  raiseIndex (chartMetricCLM g x p) (fderiv ℝ (f ∘ (chartAt (Coordinates d) x).symm) p)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gradientInChart_pair (g : Metric d M) (f : M → ℝ) (x : M)
    (p : Coordinates d) (hp : p ∈ (chartAt (Coordinates d) x).target) (w : Coordinates d) :
    chartMetricCLM g x p w (gradientInChart g f x p) =
      fderiv ℝ (f ∘ (chartAt (Coordinates d) x).symm) p w :=
  pair_raiseIndex (chartMetricCLM g x p)
    (isUnit_iff_ne_zero.mpr (chartMetricCLM_posDef g x p hp).det_pos.ne') _ w

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gradientInChart_transition (g : Metric d M) (f : M → ℝ)
    (hf : ContMDiff (model d) 𝓘(ℝ) ∞ f) (x : M)
    (p : Coordinates d) (hp : p ∈ (chartAt (Coordinates d) x).target) :
    let y := (chartAt (Coordinates d) x).symm p
    tangentCoordChange (model d) x y y (gradientInChart g f x p) = metricGradient g f y := by
  let c := chartAt (Coordinates d) x
  let y := c.symm p
  let C := tangentCoordChange (model d) x y y
  let D := tangentCoordChange (model d) y x y
  let V := gradientInChart g f x p
  let W := metricGradient g f y
  change C V = W
  have hx : y ∈ (extChartAt (model d) x).source := by
    rw [extChartAt_source]
    exact c.map_target hp
  have hy : y ∈ (extChartAt (model d) y).source := by
    rw [extChartAt_source]
    exact mem_chart_source _ _
  have hCD (w : Coordinates d) : C (D w) = w := by
    change tangentCoordChange (model d) x y y (tangentCoordChange (model d) y x y w) = w
    rw [tangentCoordChange_comp (I := model d) ⟨⟨hy,hx⟩,hy⟩, tangentCoordChange_self hy]
  have hF : fderiv ℝ (f ∘ c.symm) p = (mfderiv (model d) 𝓘(ℝ) f y).comp C := by
    let G : Coordinates d → M := c.symm
    have hG : MDifferentiableAt (model d) (model d) G p :=
      mdifferentiableAt_atlas_symm (I := model d) (chart_mem_atlas (Coordinates d) x) hp
    rw [← mfderiv_eq_fderiv]
    change mfderiv (model d) 𝓘(ℝ) (f ∘ G) p = _
    exact (mfderiv_comp p ((hf y).mdifferentiableAt (by simp)) hG).trans
      (congrArg (fun L => (mfderiv (model d) 𝓘(ℝ) f y).comp L) (inverseChartDerivative x p hp))
  have hPair (w : Coordinates d) : g.inner y w (C V) = g.inner y w W := by
    have h := gradientInChart_pair g f x p hp (D w)
    rw [hF] at h
    change g.inner y (C (D w)) (C V) = mfderiv (model d) 𝓘(ℝ) f y (C (D w)) at h
    rw [hCD] at h
    exact h.trans (metricGradient_pair g f y w).symm
  by_contra hne
  have hPos := g.pos y (C V - W) (sub_ne_zero.mpr hne)
  change 0 < fiberMetric g y (C V - W) (C V - W) at hPos
  have he := hPair (C V - W)
  change fiberMetric g y (C V - W) (C V) = fiberMetric g y (C V - W) W at he
  rw [map_sub, he, sub_self] at hPos
  exact (lt_irrefl 0) hPos

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem inverseMetric_entries_smooth (g : Metric d M) (x : M) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun p => (gram (chartMetricCLM g x p))⁻¹ i j)
      (chartAt (Coordinates d) x).target := by
  let c := chartAt (Coordinates d) x
  let G p := gram (chartMetricCLM g x p)
  have hG (a b : Fin d) : ContDiffOn ℝ ∞ (fun p => G p a b) c.target :=
    metric_chart_smooth g x _ _
  have hdet := contDiffOn_det_of_entries G hG
  have hinv := hdet.inv (fun p hp => (chartMetricCLM_posDef g x p hp).det_pos.ne')
  have hadj : ContDiffOn ℝ ∞ (fun p => (G p).adjugate i j) c.target := by
    simp only [Matrix.adjugate_apply]
    apply contDiffOn_det_of_entries
    intro a b
    by_cases hab : a = j
    · subst a
      simp only [Matrix.updateRow_apply, if_pos rfl]
      exact contDiffOn_const
    · simpa [Matrix.updateRow_apply, hab] using hG a b
  refine (hinv.mul hadj).congr ?_
  intro p hp
  have hUnit := isUnit_iff_ne_zero.mpr (chartMetricCLM_posDef g x p hp).det_pos.ne'
  change (G p)⁻¹ i j = _ 
  rw [Matrix.nonsing_inv_apply _ hUnit]
  simp only [Matrix.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gradientInChart_smooth (g : Metric d M) (f : M → ℝ)
    (hf : ContMDiff (model d) 𝓘(ℝ) ∞ f) (x : M) :
    ContDiffOn ℝ ∞ (gradientInChart g f x) (chartAt (Coordinates d) x).target := by
  let c := chartAt (Coordinates d) x
  have hF : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target :=
    (hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := model d) (n := ∞) (x := x))).contDiffOn
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (f ∘ c.symm)) c.target := by
    intro p hp
    exact ((hF.contDiffAt (c.open_target.mem_nhds hp)).fderiv_right
      (by exact WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  apply contDiffOn_pi.mpr
  intro i
  change ContDiffOn ℝ ∞ (fun p => ∑ j, (gram (chartMetricCLM g x p))⁻¹ i j *
    fderiv ℝ (f ∘ c.symm) p (coordinateVector j)) c.target
  refine ContDiffOn.sum fun j _ => (inverseMetric_entries_smooth g x i j).mul ?_
  exact (ContinuousLinearMap.apply ℝ ℝ (coordinateVector j)).contDiff.comp_contDiffOn hD

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem chartPairing_injective (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) {v w : Coordinates d}
    (h : ∀ u, chartMetricCLM g x p u v = chartMetricCLM g x p u w) : v = w := by
  by_contra hn
  have hPos := (chartMetricCLM_posDef g x p hp).dotProduct_mulVec_pos (sub_ne_zero.mpr hn)
  rw [star_trivial, ← bilinear_dotProduct, map_sub, h, sub_self] at hPos
  exact (lt_irrefl 0) hPos

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def gradientCovDeriv (g : Metric d M) (f : M → ℝ)
    (x : M) (p u : Coordinates d) : Coordinates d :=
  fderiv ℝ (gradientInChart g f x) p u + connectionCLM g x p u (gradientInChart g f x p)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gradientCovDeriv_pair (g : Metric d M) (f : M → ℝ)
    (hf : ContMDiff (model d) 𝓘(ℝ) ∞ f) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) (u w : Coordinates d) :
    let F := f ∘ (chartAt (Coordinates d) x).symm
    chartMetricCLM g x p w (gradientCovDeriv g f x p u) =
      fderiv ℝ (fderiv ℝ F) p u w -
        fderiv ℝ F p (connectionCLM g x p u w) := by
  let c := chartAt (Coordinates d) x
  let F := f ∘ c.symm
  let Q := chartMetricCLM g x
  let G := gradientInChart g f x
  have hQ : DifferentiableAt ℝ Q p :=
    ((chartMetricCLM_smooth g x).contDiffAt (c.open_target.mem_nhds hp)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G p :=
    ((gradientInChart_smooth g f hf x).contDiffAt (c.open_target.mem_nhds hp)).differentiableAt (by simp)
  have hF := ((hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := model d) (n := ∞) (x := x))).contDiffOn
    ).contDiffAt (c.open_target.mem_nhds hp)
  have hD : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have heq : (fun q => Q q w (G q)) =ᶠ[𝓝 p] (fun q => fderiv ℝ F q w) :=
    Filter.Eventually.mono (c.open_target.mem_nhds hp : ∀ᶠ q in 𝓝 p, q ∈ c.target)
      (fun q hq => gradientInChart_pair g f x q hq w)
  have hqW : DifferentiableAt ℝ (fun q => Q q w) p := hQ.clm_apply (differentiableAt_const w)
  have he := congrArg (fun D : Coordinates d →L[ℝ] ℝ => D u) heq.fderiv_eq
  rw [fderiv_clm_apply hqW hG, fderiv_clm_apply hQ (differentiableAt_const w),
    fderiv_clm_apply hD (differentiableAt_const w)] at he
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at he
  change Q p w (fderiv ℝ G p u) + metricDerivative g x p u w (G p) =
    fderiv ℝ (fderiv ℝ F) p u w at he
  rw [metric_compatibility g x p hp, gradientInChart_pair g f x p hp] at he
  change Q p w (gradientCovDeriv g f x p u) = _
  unfold gradientCovDeriv
  rw [map_add]
  linarith only [he]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gradientCovDeriv_pair_symm (g : Metric d M) (f : M → ℝ)
    (hf : ContMDiff (model d) 𝓘(ℝ) ∞ f) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) (u v : Coordinates d) :
    chartMetricCLM g x p v (gradientCovDeriv g f x p u) =
      chartMetricCLM g x p u (gradientCovDeriv g f x p v) := by
  let c := chartAt (Coordinates d) x
  have hF := ((hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := model d) (n := ∞) (x := x))).contDiffOn
    ).contDiffAt (c.open_target.mem_nhds hp)
  have hOrder : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  have hSymm := hF.isSymmSndFDerivAt hOrder u v
  rw [gradientCovDeriv_pair g f hf x p hp, gradientCovDeriv_pair g f hf x p hp]
  rw [hSymm, connectionCLM_symm g x p hp u v]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem exists_gradient_parallel [T2Space M] (g : Metric d M) (x : M)
    (v : Coordinates d) :
    ∃ f : M → ℝ, ContMDiff (model d) 𝓘(ℝ) ∞ f ∧
      let p := chartAt (Coordinates d) x x
      gradientInChart g f x p = v ∧
        ∀ u, gradientCovDeriv g f x p u = 0 := by
  let c := chartAt (Coordinates d) x
  let p := c x
  let Q := chartMetricCLM g x p
  let L := Q.flip v
  let B := (ContinuousLinearMap.compL ℝ (Coordinates d) (Coordinates d) ℝ L).comp
    (connectionCLM g x p)
  have hp : p ∈ c.target := c.map_source (mem_chart_source _ _)
  have hB (u w : Coordinates d) : B u w = B w u := by
    change L (connectionCLM g x p u w) = L (connectionCLM g x p w u)
    rw [connectionCLM_symm g x p hp]
  obtain ⟨f, hf, hL, hess⟩ := exists_scalar_jet x L B hB
  refine ⟨f, hf, ?_, ?_⟩
  · apply chartPairing_injective g x p hp
    intro w
    rw [gradientInChart_pair g f x p hp, hL]
    rfl
  · intro u
    apply chartPairing_injective g x p hp
    intro w
    rw [gradientCovDeriv_pair g f hf x p hp]
    rw [hess, hL, map_zero]
    exact sub_self _

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem hasDerivAt_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) :
    HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem det_differentiable (d : ℕ) :
    Differentiable ℝ (fun W : Fin d → Coordinates d => (Matrix.of W).det) := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  fun_prop

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem normalizedVolume_coordinate_ne_zero
    (orientation : OrientationForm d M) (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) :
    formInChart (normalizedVolume orientation g) x p coordinateVector ≠ 0 := by
  have hS := formVolume_chart_square orientation g x p coordinateVector
  have hPos := (chartMetricCLM_posDef g x p hp).det_pos
  change 0 < (Matrix.of (fun i j => metricInChart g x p
    (coordinateVector i) (coordinateVector j))).det at hPos
  rw [← hS] at hPos
  intro h
  rw [h, zero_pow (by decide : 2 ≠ 0)] at hPos
  exact (lt_irrefl 0) hPos

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem volume_parallel
    (orientation : OrientationForm d M) (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) (u : Coordinates d) (v : Fin d → Coordinates d) :
    covariantDerivativeInChart (metricInChart g x)
      (fun q w => formInChart (normalizedVolume orientation g) x q w) p u v = 0 := by
  let c := chartAt (Coordinates d) x
  let A := formInChart (normalizedVolume orientation g) x
  let Q := chartMetricCLM g x
  let L := connectionCLM g x p u
  let e : Fin d → Coordinates d := coordinateVector
  have hA : DifferentiableAt ℝ A p :=
    ((normalizedVolume_chart_smooth orientation g x).contDiffAt
      (c.open_target.mem_nhds hp)).differentiableAt (by simp)
  let T : CoordForm d d := (A p).fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ _) L
  have hT (w : Fin d → Coordinates d) :
      T w = ∑ i, A p (update w i (L (w i))) := by
    rw [ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji]
  have hReduce : fderiv ℝ A p u = T := by
    apply topForm_ext_coordinate
    change fderiv ℝ A p u e = T e
    let γ (t : ℝ) := p + t • u
    let w (i : Fin d) (t : ℝ) := e i + t • L (e i)
    have hγ := hasDerivAt_affine p u
    have hw (i : Fin d) := hasDerivAt_affine (e i) (L (e i))
    have hγ0 : γ 0 = p := by simp [γ]
    have hw0 (i : Fin d) : w i 0 = e i := by simp [w]
    -- The two Gram matrices have the same derivative by metric compatibility.
    let G (t : ℝ) (i j : Fin d) := Q (γ t) (e i) (e j)
    let K (t : ℝ) (i j : Fin d) := Q p (w i t) (w j t)
    let D (i j : Fin d) := metricDerivative g x p u (e i) (e j)
    have hG : HasDerivAt G D 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      apply hasDerivAt_pi.mpr
      intro j
      let F := fun q => metricInChart g x q (e i) (e j)
      have hF : DifferentiableAt ℝ F p :=
        ((metric_chart_smooth g x (e i) (e j)).contDiffAt
          (c.open_target.mem_nhds hp)).differentiableAt (by simp)
      have hγ' : HasDerivAt γ u 0 := hγ
      change HasDerivAt (F ∘ γ) (metricDerivative g x p u (e i) (e j)) 0
      rw [metricDerivative_apply g x p hp]
      exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ' hγ0.symm
    have hK : HasDerivAt K D 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      apply hasDerivAt_pi.mpr
      intro j
      change HasDerivAt (fun t => Q p (w i t) (w j t))
        (metricDerivative g x p u (e i) (e j)) 0
      rw [metric_compatibility g x p hp]
      simpa only [Function.comp_apply, zero_smul, add_zero] using
        ((Q p).hasFDerivAt.comp_hasDerivAt 0 (hw i)).clm_apply (hw j)
    have hGK : G 0 = K 0 := by
      funext i j
      simp [G, K, hγ0, hw0]
    let detW := fun W : Fin d → Coordinates d => (Matrix.of W).det
    have hdet := (det_differentiable d (G 0)).hasFDerivAt
    have hdetG := hdet.comp_hasDerivAt 0 hG
    have hdetK := hdet.comp_hasDerivAt_of_eq 0 hK hGK
    have hEval := ((ContinuousMultilinearMap.apply ℝ _ ℝ e).comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)).hasFDerivAt.comp p hA.hasFDerivAt
    have hvol := hEval.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
    have hvol' : HasDerivAt (fun t => A p (fun i => w i t)) (T e) 0 := by
      have hdw : HasDerivAt (fun t => fun i => w i t) (fun i => L (e i)) 0 :=
        hasDerivAt_pi.mpr hw
      have hh := ((A p).hasFDerivAt (fun i => w i 0)).comp_hasDerivAt 0 hdw
      have hd : (A p).toContinuousMultilinearMap.linearDeriv (fun i => w i 0)
          (fun i => L (e i)) = T e := by
        rw [show (fun i => w i 0) = e from funext hw0, hT]
        simp [ContinuousMultilinearMap.linearDeriv_apply]
      exact hd ▸ hh
    have hvolG : HasDerivAt (fun t => detW (G t))
        (2 * A p e * fderiv ℝ A p u e) 0 := by
      have hh := hvol.pow 2
      change HasDerivAt (fun t => A (γ t) e ^ 2)
        ((2 : ℕ) * (A (γ 0) e) ^ (2 - 1) * fderiv ℝ A p u e) 0 at hh
      have he : (fun t => detW (G t)) = (fun t => A (γ t) e ^ 2) := funext fun t =>
        (formVolume_chart_square orientation g x (γ t) e).symm
      rw [he]
      simpa only [hγ0, Nat.cast_ofNat, Nat.reduceSub, pow_one] using hh
    have hvolK : HasDerivAt (fun t => detW (K t)) (2 * A p e * T e) 0 := by
      have hh := hvol'.pow 2
      change HasDerivAt (fun t => A p (fun i => w i t) ^ 2)
        ((2 : ℕ) * (A p (fun i => w i 0)) ^ (2 - 1) * T e) 0 at hh
      have he : (fun t => detW (K t)) = fun t => A p (fun i => w i t) ^ 2 :=
        funext fun t => (formVolume_chart_square orientation g x p (fun i => w i t)).symm
      rw [he]
      simpa only [show (fun i => w i 0) = e from funext hw0,
        Nat.cast_ofNat, Nat.reduceSub, pow_one] using hh
    have hEq := (hvolG.unique hdetG).trans (hvolK.unique hdetK).symm
    have hAn : A p e ≠ 0 := normalizedVolume_coordinate_ne_zero orientation g x p hp
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hAn) hEq
  change fderiv ℝ (fun q => A q v) p u -
    ∑ i, A p (update v i (christoffel (metricInChart g x) p u (v i))) = 0
  rw [fderiv_continuousAlternatingMap_apply_const hA]
  change fderiv ℝ A p u v - _ = 0
  rw [hReduce, hT]
  simp only [L, connectionCLM_apply g x p hp, sub_self]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem update_sum_inl {ι κ E : Type*} [DecidableEq ι] [DecidableEq κ]
    (a : ι → E) (b : κ → E) (i : ι) (x : E) :
    update (Sum.elim a b) (Sum.inl i) x = Sum.elim (update a i x) b := by
  funext j
  cases j <;> simp [Function.update]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem update_sum_inr {ι κ E : Type*} [DecidableEq ι] [DecidableEq κ]
    (a : ι → E) (b : κ → E) (i : κ) (x : E) :
    update (Sum.elim a b) (Sum.inr i) x = Sum.elim a (update b i x) := by
  funext j
  cases j <;> simp [Function.update]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def insertVectors {ι κ E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : E [⋀^ι ⊕ κ]→L[ℝ] ℝ) (a : ι → E) : E [⋀^κ]→L[ℝ] ℝ :=
  { toFun := fun b => A (Sum.elim a b)
    map_update_add' := fun b i x y => by
      simp only [← update_sum_inr, A.map_update_add]
    map_update_smul' := fun b i c x => by
      simp only [← update_sum_inr, A.map_update_smul]
    map_eq_zero_of_eq' := fun b i j h hij =>
      A.map_eq_zero_of_eq (Sum.elim a b) (i := Sum.inr i) (j := Sum.inr j) h (fun he => hij (Sum.inr.inj he))
    cont := A.cont.comp (continuous_pi fun j => by
      cases j with
      | inl i => exact continuous_const
      | inr i => exact continuous_apply i) }

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def reindexForm {ι κ E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : E [⋀^ι]→L[ℝ] ℝ) : E [⋀^κ]→L[ℝ] ℝ :=
  { A.toAlternatingMap.domDomCongr e with
    cont := A.cont.comp (continuous_pi fun j => continuous_apply (e j)) }

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem reindexForm_apply {ι κ E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : E [⋀^ι]→L[ℝ] ℝ) (a : κ → E) :
    reindexForm e A a = A (a ∘ e) := rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def formCoefficients (d k : ℕ) :
    CoordForm d k →ₗ[ℝ] ((Fin k → Fin d) → ℝ) where
  toFun A s := A (coordinateVector ∘ s)
  map_add' A B := by ext s; rfl
  map_smul' c A := by ext s; rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem formCoefficients_injective (d k : ℕ) :
    Injective (formCoefficients d k) := by
  intro A B h
  have he : A.toAlternatingMap = B.toAlternatingMap := by
    apply (Pi.basisFun ℝ (Fin d)).ext_alternating
    intro s _
    simp only [Pi.basisFun_apply]
    change A (coordinateVector ∘ s) = B (coordinateVector ∘ s)
    exact congrFun h s
  ext w
  exact congrArg (fun C : (Coordinates d) [⋀^Fin k]→ₗ[ℝ] ℝ => C w) he

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem smooth_of_formCoefficients {d k : ℕ} {S : Set (Coordinates d)}
    (A : Coordinates d → CoordForm d k)
    (hA : ∀ s : Fin k → Fin d, ContDiffOn ℝ ∞ (fun p => A p (coordinateVector ∘ s)) S) :
    ContDiffOn ℝ ∞ A S := by
  let L := (formCoefficients d k).leftInverse.toContinuousLinearMap
  have hL (p : Coordinates d) : L (formCoefficients d k (A p)) = A p :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (formCoefficients_injective d k)) _
  have hC : ContDiffOn ℝ ∞ (fun p => formCoefficients d k (A p)) S := contDiffOn_pi.mpr hA
  exact (L.contDiff.comp_contDiffOn hC).congr (fun p _ => (hL p).symm)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem inserted_covariantDerivative {d k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (A : Coordinates d → (Coordinates d [⋀^ι ⊕ Fin k]→L[ℝ] ℝ))
    (G : ι → Coordinates d → Coordinates d)
    (connection : Coordinates d →L[ℝ] Coordinates d)
    (p u : Coordinates d) (v : Fin k → Coordinates d)
    (hA : DifferentiableAt ℝ A p) (hG : ∀ i, DifferentiableAt ℝ (G i) p)
    (parallel : ∀ w, fderiv ℝ A p u w = ∑ j, A p (update w j (connection (w j)))) :
    fderiv ℝ (fun q => A q (Sum.elim (fun i => G i q) v)) p u
      - ∑ j, A p (Sum.elim (fun i => G i p) (update v j (connection (v j)))) =
    ∑ i, A p (Sum.elim (update (fun j => G j p) i
      (fderiv ℝ (G i) p u + connection (G i p))) v) := by
  let B := Sum.elim G (fun j _ => v j)
  let C : (ι ⊕ Fin k) → Coordinates d →L[ℝ] Coordinates d := Sum.elim (fun i => fderiv ℝ (G i) p) (fun _ => (0 : Coordinates d →L[ℝ] Coordinates d))
  have hB (i : ι ⊕ Fin k) : HasFDerivAt (B i) (C i) p := by
    cases i with
    | inl i => exact (hG i).hasFDerivAt
    | inr j => exact hasFDerivAt_const _ _
  have hAm := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).hasFDerivAt.comp p
    hA.hasFDerivAt
  have h := congrArg (fun L : Coordinates d →L[ℝ] ℝ => L u)
    (hAm.continuousMultilinearMap_apply hB).fderiv
  have hsplit (q : Coordinates d) : (fun i => B i q) = Sum.elim (fun i => G i q) v := by
    funext i
    cases i <;> rfl
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply, hsplit] at h
  change fderiv ℝ (fun q => A q (Sum.elim (fun i => G i q) v)) p u =
    fderiv ℝ A p u (Sum.elim (fun i => G i p) v) +
      ∑ i, A p (update (Sum.elim (fun j => G j p) v) i (C i u)) at h
  rw [h, parallel, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [C, Sum.elim_inl, Sum.elim_inr, ContinuousLinearMap.zero_apply,
    ContinuousAlternatingMap.map_update_zero, Finset.sum_const_zero, add_zero]
  simp only [update_sum_inr]
  rw [add_right_comm (∑ i : ι, _) (∑ j : Fin k, _) (∑ i : ι, _), add_sub_cancel_right]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← update_sum_inl, (A p).map_update_add]
  exact add_comm _ _

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem inverseMetric_symm (g : Metric d M) (x : M) (p : Coordinates d) (i j : Fin d) :
    inverseMetric (metricInChart g x p) i j = inverseMetric (metricInChart g x p) j i := by
  let Q := chartMetricCLM g x p
  have hGram : (gram Q)ᵀ = gram Q := by
    ext i j
    exact chartMetricCLM_symm g x p _ _
  have hInv : (gram Q)⁻¹ᵀ = (gram Q)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hGram]
  exact (congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) hInv).symm

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem expand_metric_dual (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) (z : Coordinates d) :
    z = ∑ i, chartMetricCLM g x p (coordinateVector i) z •
      (∑ j, inverseMetric (metricInChart g x p) i j • coordinateVector j) := by
  let Q := chartMetricCLM g x p
  let B := inverseMetric (metricInChart g x p)
  have hQ := isUnit_iff_ne_zero.mpr (chartMetricCLM_posDef g x p hp).det_pos.ne'
  have hz : raiseIndex Q (Q.flip z) = z := by
    apply chartPairing_injective g x p hp
    intro w
    exact pair_raiseIndex Q hQ (Q.flip z) w
  conv_lhs => rw [← hz]
  change (gram Q)⁻¹ *ᵥ covectorComponents (Q.flip z) =
    ∑ i, Q (coordinateVector i) z • (∑ j, B i j • coordinateVector j)
  have hc (i : Fin d) : (∑ j, B i j • coordinateVector j) = fun j => B i j :=
    coordinate_sum (fun j => B i j)
  simp_rw [hc]
  ext j
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change B j i * Q (coordinateVector i) z = Q (coordinateVector i) z * B i j
  have hB : B j i = B i j := inverseMetric_symm g x p j i
  rw [hB, mul_comm]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem raised_trace_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target)
    (vol : Coordinates d [⋀^ι]→L[ℝ] ℝ) (v : ι → Coordinates d) {a b : ι} (hab : a ≠ b)
    (P : Fin d → Coordinates d)
    (hP : ∀ i j, chartMetricCLM g x p (coordinateVector j) (P i) =
      chartMetricCLM g x p (coordinateVector i) (P j)) :
    (∑ i, ∑ j, inverseMetric (metricInChart g x p) i j *
      vol (update (update v a (P i)) b (coordinateVector j))) = 0 := by
  let B := inverseMetric (metricInChart g x p)
  let H i j := chartMetricCLM g x p (coordinateVector j) (P i)
  have he (i : Fin d) : P i = ∑ j, H i j • (∑ k, B j k • coordinateVector k) :=
    expand_metric_dual g x p hp (P i)
  convert gradient_trace_cancel vol v hab coordinateVector B H hP using 3
  rw [he]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def gradientForm {k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : Fin d ≃ ι ⊕ Fin k)
    (orientation : OrientationForm d M) (g : Metric d M) (f : ι → M → ℝ) :
    Form d k M := fun y =>
  insertVectors (reindexForm e (normalizedVolume orientation g y)) (fun i => metricGradient g (f i) y)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gradientForm_chart {k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : Fin d ≃ ι ⊕ Fin k)
    (orientation : OrientationForm d M) (g : Metric d M) (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff (model d) 𝓘(ℝ) ∞ (f i))
    (x : M) (p : Coordinates d) (hp : p ∈ (chartAt (Coordinates d) x).target)
    (v : Fin k → Coordinates d) :
    formInChart (gradientForm e orientation g f) x p v =
      reindexForm e (formInChart (normalizedVolume orientation g) x p)
        (Sum.elim (fun i => gradientInChart g (f i) x p) v) := by
  let y := (chartAt (Coordinates d) x).symm p
  let L := tangentCoordChange (model d) x y y
  change normalizedVolume orientation g y
    ((Sum.elim (fun i => metricGradient g (f i) y) (fun j => L (v j))) ∘ e) =
    normalizedVolume orientation g y
      (fun j => L (Sum.elim (fun i => gradientInChart g (f i) x p) v (e j)))
  congr 1
  funext j
  simp only [Function.comp_apply]
  cases h : e j with
  | inl i =>
    change metricGradient g (f i) y = L (gradientInChart g (f i) x p)
    exact (gradientInChart_transition g (f i) (hf i) x p hp).symm
  | inr i => rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gradientForm_smooth {k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : Fin d ≃ ι ⊕ Fin k)
    (orientation : OrientationForm d M) (g : Metric d M) (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff (model d) 𝓘(ℝ) ∞ (f i)) :
    IsSmoothForm (gradientForm e orientation g f) := by
  intro x
  apply smooth_of_formCoefficients
  intro s
  let c := chartAt (Coordinates d) x
  let A := formInChart (normalizedVolume orientation g) x
  let W (p : Coordinates d) (j : Fin d) :=
    Sum.elim (fun i => gradientInChart g (f i) x p) (coordinateVector ∘ s) (e j)
  have hW (j : Fin d) : ContDiffOn ℝ ∞ (fun p => W p j) c.target := by
    unfold W
    cases h : e j with
    | inl i => simpa [h] using gradientInChart_smooth g (f i) (hf i) x
    | inr i => exact contDiffOn_const
  have hDet : ContDiffOn ℝ ∞
      (fun p => (Matrix.of (fun i j => W p i j)).det) c.target :=
    contDiffOn_det_of_entries _ (fun i j => (contDiff_apply ℝ ℝ j).comp_contDiffOn (hW i))
  have hVol := smooth_form_eval (normalizedVolume orientation g)
    (normalizedVolume_chart_smooth orientation g) x coordinateVector
  apply (hVol.mul hDet).congr
  intro p hp
  rw [gradientForm_chart e orientation g f hf x p hp]
  change A p (W p) = _
  exact topForm_eval (A p) (W p)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem update_comp_equiv {ι κ E : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (w : κ → E) (i : ι) (v : E) :
    update w (e i) v ∘ e = update (w ∘ e) i v := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.comp_apply, h]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def reindexFormCLM {d k : ℕ} {ι : Type*}
    [Fintype ι] (e : Fin d ≃ ι ⊕ Fin k) :
    CoordForm d d →L[ℝ] (Coordinates d [⋀^ι ⊕ Fin k]→L[ℝ] ℝ) := by
  letI : FiniteDimensional ℝ (CoordForm d d) :=
    FiniteDimensional.of_injective (formCoefficients d d) (formCoefficients_injective d d)
  exact (show CoordForm d d →ₗ[ℝ] (Coordinates d [⋀^ι ⊕ Fin k]→L[ℝ] ℝ) from
    { toFun := reindexForm e
      map_add' := fun A B => by ext w; rfl
      map_smul' := fun c A => by ext w; rfl }).toContinuousLinearMap

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem reindex_volume_parallel {k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : Fin d ≃ ι ⊕ Fin k)
    (orientation : OrientationForm d M) (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target) (u : Coordinates d)
    (w : ι ⊕ Fin k → Coordinates d) :
    fderiv ℝ (fun q => reindexForm e (formInChart (normalizedVolume orientation g) x q)) p u w =
      ∑ j, reindexForm e (formInChart (normalizedVolume orientation g) x p)
        (update w j (connectionCLM g x p u (w j))) := by
  let A := formInChart (normalizedVolume orientation g) x
  let c := chartAt (Coordinates d) x
  have hA : DifferentiableAt ℝ A p :=
    ((normalizedVolume_chart_smooth orientation g x).contDiffAt
      (c.open_target.mem_nhds hp)).differentiableAt (by simp)
  change fderiv ℝ (reindexFormCLM e ∘ A) p u w = _
  have hD := (reindexFormCLM e).hasFDerivAt.comp p hA.hasFDerivAt
  rw [hD.fderiv]
  change fderiv ℝ A p u (w ∘ e) =
    ∑ j, A p (update w j (connectionCLM g x p u (w j)) ∘ e)
  have h := sub_eq_zero.mp (volume_parallel orientation g x p hp u (w ∘ e))
  change fderiv ℝ (fun q => A q (w ∘ e)) p u =
    ∑ j, A p (update (w ∘ e) j (christoffel (metricInChart g x) p u ((w ∘ e) j))) at h
  rw [fderiv_continuousAlternatingMap_apply_const hA] at h
  change fderiv ℝ A p u (w ∘ e) = _ at h
  rw [h]
  refine Fintype.sum_equiv e _ _ fun j => ?_
  rw [update_comp_equiv e, connectionCLM_apply g x p hp]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gradientForm_covariantDerivative {k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : Fin d ≃ ι ⊕ Fin k)
    (orientation : OrientationForm d M) (g : Metric d M) (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff (model d) 𝓘(ℝ) ∞ (f i))
    (x : M) (p : Coordinates d) (hp : p ∈ (chartAt (Coordinates d) x).target)
    (u : Coordinates d) (v : Fin k → Coordinates d) :
    covariantDerivativeInChart (metricInChart g x)
      (fun q w => formInChart (gradientForm e orientation g f) x q w) p u v =
    ∑ i, reindexForm e (formInChart (normalizedVolume orientation g) x p)
      (update (Sum.elim (fun i => gradientInChart g (f i) x p) v)
        (Sum.inl i) (gradientCovDeriv g (f i) x p u)) := by
  let c := chartAt (Coordinates d) x
  let A := fun q => reindexForm e (formInChart (normalizedVolume orientation g) x q)
  let G := fun i => gradientInChart g (f i) x
  have hA : DifferentiableAt ℝ A p :=
    (reindexFormCLM e).differentiableAt.comp p
      (((normalizedVolume_chart_smooth orientation g x).contDiffAt
        (c.open_target.mem_nhds hp)).differentiableAt (by simp))
  have hG (i : ι) : DifferentiableAt ℝ (G i) p :=
    ((gradientInChart_smooth g (f i) (hf i) x).contDiffAt
      (c.open_target.mem_nhds hp)).differentiableAt (by simp)
  have he : (fun q => formInChart (gradientForm e orientation g f) x q v) =ᶠ[𝓝 p]
      (fun q => A q (Sum.elim (fun i => G i q) v)) :=
    Filter.Eventually.mono
      (c.open_target.mem_nhds hp : ∀ᶠ q in 𝓝 p, q ∈ c.target)
      (fun q hq => gradientForm_chart e orientation g f hf x q hq v)
  unfold covariantDerivativeInChart
  rw [he.fderiv_eq]
  simp only [gradientForm_chart e orientation g f hf x p hp,
    ← connectionCLM_apply g x p hp, update_sum_inl]
  exact inserted_covariantDerivative A G (connectionCLM g x p u) p u v hA hG
    (reindex_volume_parallel e orientation g x p hp u)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem cons_eq_update {k : ℕ} {E : Type*} (v : Fin k → E) (a b : E) :
    Fin.cons b v = update (β := fun _ : Fin (k + 1) => E) (Fin.cons a v) 0 b := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp [Fin.succ_ne_zero]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem gradientForm_coclosed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin d ≃ ι ⊕ Fin (r + 1))
    (orientation : OrientationForm d M) (g : Metric d M) (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff (model d) 𝓘(ℝ) ∞ (f i)) :
    IsCoclosed g (gradientForm e orientation g f) := by
  intro x v
  let p := chartAt (Coordinates d) x x
  have hp : p ∈ (chartAt (Coordinates d) x).target :=
    (chartAt (Coordinates d) x).map_source (mem_chart_source _ _)
  let A := reindexForm e (formInChart (normalizedVolume orientation g) x p)
  let G := fun i => gradientInChart g (f i) x p
  let P := fun i j => gradientCovDeriv g (f i) x p (coordinateVector j)
  let B := inverseMetric (metricInChart g x p)
  let V := Sum.elim G (Fin.cons 0 v)
  change -(∑ a, ∑ b, B a b * covariantDerivativeInChart (metricInChart g x)
    (fun q w => formInChart (gradientForm e orientation g f) x q w)
    p (coordinateVector a) (Fin.cons (coordinateVector b) v)) = 0
  rw [neg_eq_zero]
  simp only [gradientForm_covariantDerivative e orientation g f hf x p hp]
  let K a b i := B a b * A (update
    (Sum.elim G (Fin.cons (coordinateVector b) v)) (Sum.inl i) (P i a))
  simp only [Finset.mul_sum]
  change (∑ a, ∑ b, ∑ i, K a b i) = 0
  calc
    _ = ∑ i, ∑ a, ∑ b, K a b i := by
      calc
        _ = ∑ a, ∑ i, ∑ b, K a b i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hv (b : Fin d) : Sum.elim G (Fin.cons (coordinateVector b) v) =
          update V (Sum.inr (0 : Fin (r + 1))) (coordinateVector b) := by
        rw [cons_eq_update v (0 : Coordinates d), update_sum_inr]
      simp only [K, hv, update_comm (by simp : Sum.inr (0 : Fin (r + 1)) ≠ Sum.inl i)]
      exact raised_trace_cancel g x p hp A V
        (a := Sum.inl i) (b := Sum.inr (0 : Fin (r + 1))) (by simp) (P i)
        (fun a b => gradientCovDeriv_pair_symm g (f i) (hf i) x p hp _ _)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private noncomputable def chartFormLinear {k : ℕ} (x : M) (p : Coordinates d) :
    Form d k M →ₗ[ℝ] CoordForm d k :=
  let y := (chartAt (Coordinates d) x).symm p
  (ContinuousAlternatingMap.compContinuousLinearMapₗ
    (tangentCoordChange (model d) x y y)).comp (LinearMap.proj y)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem formInChart_weightedSum {k : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (A : ι → Form d k M) (x : M) (p : Coordinates d) :
    formInChart (∑ i, c i • A i) x p = ∑ i, c i • formInChart (A i) x p := by
  change chartFormLinear x p (∑ i, c i • A i) = ∑ i, c i • chartFormLinear x p (A i)
  simp only [map_sum, map_smul]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem smooth_weightedSum {k : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (A : ι → Form d k M) (hA : ∀ i, IsSmoothForm (A i)) :
    IsSmoothForm (∑ i, c i • A i) := by
  intro x
  have h : ContDiffOn ℝ ∞ (fun p => ∑ i, c i • formInChart (A i) x p)
      (chartAt (Coordinates d) x).target :=
    ContDiffOn.sum fun i _ => (hA i x).const_smul (c i)
  exact h.congr fun p _ => formInChart_weightedSum c A x p

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem covariantDerivative_weightedSum {k : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (A : ι → Form d k M) (hA : ∀ i, IsSmoothForm (A i))
    (g : Metric d M) (x : M) (p : Coordinates d)
    (hp : p ∈ (chartAt (Coordinates d) x).target)
    (u : Coordinates d) (w : Fin k → Coordinates d) :
    covariantDerivativeInChart (metricInChart g x)
      (fun q v => formInChart (∑ i, c i • A i) x q v) p u w =
    ∑ i, c i * covariantDerivativeInChart (metricInChart g x)
      (fun q v => formInChart (A i) x q v) p u w := by
  have ev (q : Coordinates d) (v : Fin k → Coordinates d) :
      formInChart (∑ i, c i • A i) x q v =
      ∑ i, c i * formInChart (A i) x q v := by
    rw [formInChart_weightedSum]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hd (i : ι) : DifferentiableAt ℝ
      (fun q => c i • formInChart (A i) x q w) p := by
    change DifferentiableAt ℝ (c i • (fun q => formInChart (A i) x q w)) p
    exact (((smooth_form_eval (A i) (hA i) x w).contDiffAt
      ((chartAt (Coordinates d) x).open_target.mem_nhds hp)).differentiableAt
      (by simp)).const_smul (c i)
  have hs : fderiv ℝ (fun q => formInChart (∑ i, c i • A i) x q w) p u =
      ∑ i, c i * fderiv ℝ (fun q => formInChart (A i) x q w) p u := by
    rw [show (fun q => formInChart (∑ i, c i • A i) x q w) =
      (fun q => ∑ i, c i • formInChart (A i) x q w) from funext (fun q => ev q w)]
    rw [fderiv_fun_sum (fun i _ => hd i)]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ (c i • (fun q => formInChart (A i) x q w)) p u = _
    rw [fderiv_const_smul_field]
    rfl
  unfold covariantDerivativeInChart
  rw [hs]
  simp only [ev, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  exact congrArg (fun a : ℝ => _ - a) Finset.sum_comm

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem coclosed_weightedSum {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (A : ι → Form d (r + 1) M) (hA : ∀ i, IsSmoothForm (A i))
    (g : Metric d M) (hδ : ∀ i, IsCoclosed g (A i)) :
    IsCoclosed g (∑ i, c i • A i) := by
  intro x v
  let p := chartAt (Coordinates d) x x
  have hp : p ∈ (chartAt (Coordinates d) x).target :=
    (chartAt (Coordinates d) x).map_source (mem_chart_source _ _)
  let B := inverseMetric (metricInChart g x p)
  let D := fun i a b => covariantDerivativeInChart (metricInChart g x)
    (fun q w => formInChart (A i) x q w) p (coordinateVector a) (Fin.cons (coordinateVector b) v)
  change -(∑ a, ∑ b, B a b * covariantDerivativeInChart (metricInChart g x)
    (fun q w => formInChart (∑ i, c i • A i) x q w) p
    (coordinateVector a) (Fin.cons (coordinateVector b) v)) = 0
  simp only [neg_eq_zero, covariantDerivative_weightedSum c A hA g x p hp, Finset.mul_sum]
  change (∑ a, ∑ b, ∑ i, B a b * (c i * D i a b)) = 0
  calc
    _ = ∑ i, c i * (∑ a, ∑ b, B a b * D i a b) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hh := hδ i x v
      change -(∑ a, ∑ b, B a b * D i a b) = 0 at hh
      rw [neg_eq_zero.mp hh, mul_zero]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem exists_basis_jet [T2Space M] (orientation : OrientationForm d M)
    (g : Metric d M) (x : M) (s : Fin (r + 1) ↪ Fin d) :
    ∃ η : Form d (r + 1) M, IsSmoothForm η ∧ IsCoclosed g η ∧
      let p := chartAt (Coordinates d) x x
      (∀ u w, covariantDerivativeInChart (metricInChart g x)
        (fun q v => formInChart η x q v) p u w = 0) ∧
      formInChart η x p (coordinateVector ∘ s) ≠ 0 ∧
      ∀ t : Fin (r + 1) ↪ Fin d, range t ≠ range s →
        formInChart η x p (coordinateVector ∘ t) = 0 := by
  classical
  let p := chartAt (Coordinates d) x x
  have hp : p ∈ (chartAt (Coordinates d) x).target :=
    (chartAt (Coordinates d) x).map_source (mem_chart_source _ _)
  let ι := (range s)ᶜ
  let e : ι ⊕ Fin (r + 1) ≃ Fin d :=
    ((Equiv.sumComm _ _).trans ((Equiv.ofInjective s s.injective).sumCongr (Equiv.refl ι))).trans
      (Equiv.Set.sumCompl (range s))
  have heL (i : ι) : e (Sum.inl i) = i.val := rfl
  have heR (j : Fin (r + 1)) : e (Sum.inr j) = s j := rfl
  let U (i : ι) := coordinateVector i.val
  choose f hf hG hP using fun i : ι => exists_gradient_parallel g x (U i)
  have hGradient (i : ι) : gradientInChart g (f i) x p = U i := hG i
  have hParallel (i : ι) (u : Coordinates d) : gradientCovDeriv g (f i) x p u = 0 := hP i u
  let A := formInChart (normalizedVolume orientation g) x p
  let η := gradientForm e.symm orientation g f
  have hη (w : Fin (r + 1) → Coordinates d) :
      formInChart η x p w = reindexForm e.symm A (Sum.elim U w) := by
    rw [gradientForm_chart e.symm orientation g f hf x p hp]
    change reindexForm e.symm A (Sum.elim (fun i => gradientInChart g (f i) x p) w) = _
    rw [funext hGradient]
  refine ⟨η, gradientForm_smooth e.symm orientation g f hf,
    gradientForm_coclosed e.symm orientation g f hf, ?_, ?_, ?_⟩
  · intro u w
    rw [gradientForm_covariantDerivative e.symm orientation g f hf x p hp]
    simp only [hParallel, ContinuousAlternatingMap.map_update_zero, Finset.sum_const_zero]
  · rw [hη, reindexForm_apply]
    have he : Sum.elim U (coordinateVector ∘ s) = coordinateVector ∘ e := by
      funext i
      cases i with
      | inl i => exact congrArg coordinateVector (heL i).symm
      | inr i => exact congrArg coordinateVector (heR i).symm
    rw [he, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    exact normalizedVolume_coordinate_ne_zero orientation g x p hp
  · intro t ht
    rw [hη]
    have hbad : ∃ j, t j ∉ range s := by
      by_contra! hall
      apply ht
      apply Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hall)
      rw [Set.ncard_range_of_injective s.injective, Set.ncard_range_of_injective t.injective]
    obtain ⟨j, hj⟩ := hbad
    let i : ι := ⟨t j, hj⟩
    exact (reindexForm e.symm A).map_eq_zero_of_eq _ (i := Sum.inl i) (j := Sum.inr j)
      rfl (by simp)

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem alternating_basis_value_of_range {k : ℕ} {A B : CoordForm d k}
    {s t : Fin k ↪ Fin d} (h : range t = range s)
    (hAB : A (coordinateVector ∘ s) = B (coordinateVector ∘ s)) :
    A (coordinateVector ∘ t) = B (coordinateVector ∘ t) := by
  classical
  obtain ⟨σ, hσ⟩ := Set.range_subset_range_iff_exists_comp.mp h.subset
  have hi : Injective σ := by
    intro i j hij
    apply t.injective
    have he := congrFun hσ i
    have he' := congrFun hσ j
    rw [he, he', Function.comp_apply, Function.comp_apply, hij]
  let e : Equiv.Perm (Fin k) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi)
  rw [hσ, ← Function.comp_assoc]
  change A.toAlternatingMap ((coordinateVector ∘ s) ∘ e) =
    B.toAlternatingMap ((coordinateVector ∘ s) ∘ e)
  rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
  change Equiv.Perm.sign e • A (coordinateVector ∘ s) =
    Equiv.Perm.sign e • B (coordinateVector ∘ s)
  rw [hAB]

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 1024 in
private theorem exists_coclosed_parallel_jet [T2Space M] [SecondCountableTopology M]
    (orientation : OrientationForm d M) (g : Metric d M) (_hk : r + 1 ≤ d) (x : M)
    (β : CoordForm d (r + 1)) :
    ∃ η : Form d (r + 1) M, IsSmoothForm η ∧ IsCoclosed g η ∧
      let p := chartAt (Coordinates d) x x
      formInChart η x p = β ∧
        ∀ u w, covariantDerivativeInChart (metricInChart g x)
          (fun q v => formInChart η x q v) p u w = 0 := by
  classical
  let p := chartAt (Coordinates d) x x
  have hp : p ∈ (chartAt (Coordinates d) x).target :=
    (chartAt (Coordinates d) x).map_source (mem_chart_source _ _)
  -- Choose one basis tuple for each range to interpolate the prescribed form.
  let I := {S : Set (Fin d) // ∃ s : Fin (r + 1) ↪ Fin d, range s = S}
  letI : Fintype I := Fintype.ofFinite I
  choose s hs using fun S : I => S.property
  choose η hη hδ hpar hne hoff using fun S : I =>
    exists_basis_jet orientation g x (s S)
  let c (S : I) := β (coordinateVector ∘ s S) / formInChart (η S) x p (coordinateVector ∘ s S)
  refine ⟨∑ S, c S • η S, smooth_weightedSum c η hη, coclosed_weightedSum c η hη g hδ, ?_, ?_⟩
  · have he : (formInChart (∑ S, c S • η S) x p).toAlternatingMap = β.toAlternatingMap := by
      apply (Pi.basisFun ℝ (Fin d)).ext_alternating
      intro t ht
      let T : Fin (r + 1) ↪ Fin d := ⟨t, ht⟩
      let S : I := ⟨range T, ⟨T, rfl⟩⟩
      simp only [Pi.basisFun_apply]
      change formInChart (∑ S, c S • η S) x p (coordinateVector ∘ T) =
        β (coordinateVector ∘ T)
      rw [formInChart_weightedSum]
      simp only [ContinuousAlternatingMap.sum_apply]
      rw [Finset.sum_eq_single S]
      · apply alternating_basis_value_of_range (hs S).symm
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        exact div_mul_cancel₀ _ (hne S)
      · intro Q _ hQS
        have hneRange : range T ≠ range (s Q) := by
          intro heq
          exact hQS (Subtype.ext ((hs Q).symm.trans heq.symm))
        have hz : formInChart (η Q) x p (coordinateVector ∘ T) = 0 :=
          hoff Q T hneRange
        rw [ContinuousAlternatingMap.smul_apply, hz, smul_zero]
      · simp
    ext w
    exact congrArg (fun C : Coordinates d [⋀^Fin (r + 1)]→ₗ[ℝ] ℝ => C w) he
  · intro u w
    rw [covariantDerivative_weightedSum c η hη g x p hp]
    apply Finset.sum_eq_zero
    intro S _
    have hz : covariantDerivativeInChart (metricInChart g x)
        (fun q v => formInChart (η S) x q v) p u w = 0 := hpar S u w
    rw [hz, mul_zero]

private theorem covariantDerivative_pullback
    (f : M → N) (hf : ContMDiff (model d) (model d) ∞ f)
    (gM : Metric d M) (gN : Metric d N)
    (x : M) (η : Form d (r + 1) N) (hη : IsSmoothForm η)
    (β : CoordForm d (r + 1))
    (hβ : formInChart η (f x) (chartAt (Coordinates d) (f x) (f x)) = β)
    (hParallel : ∀ u w, covariantDerivativeInChart (metricInChart gN (f x))
      (fun p v => formInChart η (f x) p v) (chartAt (Coordinates d) (f x) (f x)) u w = 0) :
    let z := chartAt (Coordinates d) x x
    let F := fun p => chartAt (Coordinates d) (f x) (f ((chartAt (Coordinates d) x).symm p))
    let J := fderiv ℝ F
    let gChart := metricInChart gM x
    let a := fun p w => β (fun l => J p (w l))
    ∀ u w, covariantDerivativeInChart gChart
        (fun p v => formInChart (pullback f η) x p v) z u w =
      covariantDerivativeInChart gChart a z u w +
        ∑ l : Fin (r + 1), β (Function.update (fun m => J z (w m)) l
          (christoffel (metricInChart gN (f x)) (F z) (J z u) (J z (w l)))) := by
  let c := chartAt (Coordinates d) x
  let e := chartAt (Coordinates d) (f x)
  let z := c x
  let F := (e : N → Coordinates d) ∘ f ∘ c.symm
  let J := fderiv ℝ F
  let A := formInChart η (f x)
  let gChart := metricInChart gM x
  let gTarget := metricInChart gN (f x)
  let a := fun p (w : Fin (r + 1) → Coordinates d) => β (fun l => J p (w l))
  obtain ⟨hF, hpb⟩ := pullback_chart f hf x η
  change ContDiffAt ℝ ∞ F z at hF
  change formInChart (pullback f η) x =ᶠ[𝓝 z]
    fun p => (A (F p)).compContinuousLinearMap (J p) at hpb
  have ht : F z = e (f x) := by
    change e (f (c.symm (c x))) = _
    rw [c.left_inv (mem_chart_source (Coordinates d) x)]
  have hval : A (F z) = β := ht ▸ hβ
  have hconn (U : Coordinates d) (W : Fin (r + 1) → Coordinates d) :
      fderiv ℝ (fun p => A p W) (F z) U =
      ∑ l, β (Function.update W l (christoffel gTarget (F z) U (W l))) := by
    have hh := hParallel U W
    change fderiv ℝ (fun p => A p W) (e (f x)) U -
      ∑ l, A (e (f x)) (Function.update W l (christoffel gTarget (e (f x)) U (W l))) = 0 at hh
    have hβ' : A (e (f x)) = β := hβ
    rw [ht]
    exact (sub_eq_zero.mp hh).trans (by rw [hβ'])
  have hdA : DifferentiableAt ℝ A (F z) := by
    rw [ht]
    exact ((hη (f x)).contDiffAt (e.open_target.mem_nhds
      (e.map_source (mem_chart_source (Coordinates d) (f x))))).differentiableAt (by simp)
  have hdJ : DifferentiableAt ℝ J z :=
    (hF.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have hdF := hF.differentiableAt (by simp)
  have heval (w : Fin (r + 1) → Coordinates d) :
      formInChart (pullback f η) x z w = a z w := by
    rw [hpb.eq_of_nhds]
    change A (F z) (fun l => J z (w l)) = _
    rw [hval]
  dsimp only
  intro u w
  change fderiv ℝ (fun p => formInChart (pullback f η) x p w) z u -
      (∑ l, formInChart (pullback f η) x z (Function.update w l (christoffel gChart z u (w l)))) =
    fderiv ℝ (fun p => a p w) z u -
      (∑ l, a z (Function.update w l (christoffel gChart z u (w l)))) +
      ∑ l, β (Function.update (fun m => J z (w m)) l
        (christoffel gTarget (F z) (J z u) (J z (w l))))
  simp only [heval]
  have hg (i : Fin (r + 1)) : DifferentiableAt ℝ (fun p => J p (w i)) z :=
    hdJ.clm_apply (differentiableAt_const (w i))
  have hlocal : (fun p => formInChart (pullback f η) x p w) =ᶠ[𝓝 z]
      (fun p => A (F p) (fun l => J p (w l))) :=
    hpb.mono fun p hp => congrArg (fun form : CoordForm d (r + 1) => form w) hp
  have hchain (W : Fin (r + 1) → Coordinates d) :
      fderiv ℝ (A ∘ F) z u W = fderiv ℝ (fun p => A p W) (F z) (J z u) := by
    rw [fderiv_comp z hdA hdF, fderiv_continuousAlternatingMap_apply_const hdA]
    rfl
  have hproduct := fderiv_continuousAlternatingMap_apply_apply (hdA.comp z hdF) hg u
  have hconst := fderiv_continuousAlternatingMap_apply_apply
    (differentiableAt_const β : DifferentiableAt ℝ (fun _ : Coordinates d => β) z) hg u
  rw [hlocal.fderiv_eq]
  change fderiv ℝ (fun p => (A ∘ F) p (fun l => J p (w l))) z u - _ =
    fderiv ℝ (fun p => (fun _ : Coordinates d => β) p (fun l => J p (w l))) z u - _ + _
  rw [hproduct, hconst, hchain, hconn]
  simp [Function.comp_apply, hval]
  ring

end OMA.Mo294369

open OMA.Mo294369

theorem OMA.solution : type_of% @OMA.S_mo_294369.main := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ orientation gM gN f hf hk H x β v
  obtain ⟨η, hη, hδ, hβ, hParallel⟩ :=
    exists_coclosed_parallel_jet orientation gN hk (f x) β
  have hp := H η hη hδ x v
  have heq := covariantDerivative_pullback f hf gM gN x η hη β hβ hParallel
  change negativeMetricTrace _ _ _ = 0 at hp ⊢
  convert hp using 2
  funext u w
  exact (heq u w).symm
