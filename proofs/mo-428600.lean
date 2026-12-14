import OMAStatements.S_mo_428600

/- Crux. For every sequence P : ℕ → ℝ with ∀ n, 0 < P n, equip
   Σ n : ℕ, ℝ ⧸ (ℤ ∙ P n) with the translation atlas and unit tangent metric.
   For every n : ℕ, the intrinsic extended distance from the class of 0 to the
   class of P n / 2 in component n is ENNReal.ofReal (P n / 2).
   A shorter smooth path would lift to a real path of the same length, with
   displacement congruent to P n / 2 modulo P n. -/

open Bundle Set Filter Function Topology Manifold MeasureTheory
open scoped Bundle ContDiff ENNReal Manifold
open OMA.S_mo_428600

namespace OMA.Mo428600

noncomputable section

def Circles (P : ℕ → ℝ) := Σ n : ℕ, AddCircle (P n)

instance (P : ℕ → ℝ) : TopologicalSpace (Circles P) :=
  inferInstanceAs (TopologicalSpace (Σ n : ℕ, AddCircle (P n)))

instance (P : ℕ → ℝ) : T3Space (Circles P) :=
  inferInstanceAs (T3Space (Σ n : ℕ, AddCircle (P n)))

instance (P : ℕ → ℝ) : SecondCountableTopology (Circles P) :=
  inferInstanceAs (SecondCountableTopology (Σ n : ℕ, AddCircle (P n)))

def project (P : ℕ → ℝ) (n : ℕ) (t : ℝ) : Circles P :=
  ⟨n, (t : AddCircle (P n))⟩

lemma continuous_project (P : ℕ → ℝ) (n : ℕ) : Continuous (project P n) :=
  continuous_sigmaMk.comp (AddCircle.continuous_mk' (P n))

lemma project_surjective (P : ℕ → ℝ) (x : Circles P) :
    ∃ n t, project P n t = x := by
  rcases x with ⟨n, x⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨n, t, rfl⟩

variable {P Q : ℕ → ℝ} [∀ n, Fact (0 < P n)] [∀ n, Fact (0 < Q n)]

def sheet (P : ℕ → ℝ) [∀ n, Fact (0 < P n)] (n : ℕ) (a : ℝ) :
    OpenPartialHomeomorph ℝ (Circles P) := by
  change OpenPartialHomeomorph ℝ (Σ i : ℕ, AddCircle (P i))
  exact (AddCircle.openPartialHomeomorphCoe (P n) a).trans
    (Topology.IsOpenEmbedding.toOpenPartialHomeomorph
      (@Sigma.mk ℕ (fun i ↦ AddCircle (P i)) n)
      (Topology.IsOpenEmbedding.sigmaMk (i := n) (σ := fun i ↦ AddCircle (P i))))

lemma sheet_apply (n : ℕ) (a t : ℝ) : sheet P n a t = project P n t := by
  rfl

lemma sheet_source (n : ℕ) (a : ℝ) : (sheet P n a).source = Ioo a (a + P n) := by
  simp [sheet, id, OpenPartialHomeomorph.trans_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]

lemma exists_sheet (x : Circles P) : ∃ n a, x ∈ (sheet P n a).target := by
  obtain ⟨n, t, rfl⟩ := project_surjective P x
  have hp : 0 < P n := Fact.out
  refine ⟨n, t - P n / 2, ?_⟩
  rw [← sheet_apply n (t - P n / 2)]
  apply (sheet P n (t - P n / 2)).map_source
  rw [sheet_source]
  exact ⟨by linarith, by linarith⟩

instance : ChartedSpace ℝ (Circles P) where
  atlas := {e | ∃ n a, e = (sheet P n a).symm}
  chartAt x := (sheet P (exists_sheet x).choose (exists_sheet x).choose_spec.choose).symm
  mem_chart_source x := (exists_sheet x).choose_spec.choose_spec
  chart_mem_atlas x := ⟨_, _, rfl⟩

lemma chart_is_sheet (x : Circles P) : ∃ n a, chartAt ℝ x = (sheet P n a).symm :=
  chart_mem_atlas ℝ x

lemma sheet_target_component {n : ℕ} {a : ℝ} {x : Circles P}
    (hx : x ∈ (sheet P n a).target) : x.1 = n := by
  rw [← (sheet P n a).right_inv hx, sheet_apply]
  rfl

lemma project_translate {n : ℕ} {s t : ℝ}
    (h : project P n s = project P n t) (u : ℝ) :
    project P n (u + (s - t)) = project P n u := by
  have hst : (s : AddCircle (P n)) = (t : AddCircle (P n)) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hz : ((s - t : ℝ) : AddCircle (P n)) = 0 := by
    rw [AddCircle.coe_sub, hst, sub_self]
  rw [project, project, AddCircle.coe_add, hz, add_zero]

lemma chart_project_eventually {n : ℕ} {a t : ℝ}
    (ht : project P n t ∈ (sheet P n a).target) :
    (fun u ↦ (sheet P n a).symm (project P n u)) =ᶠ[𝓝 t]
      (fun u ↦ u + ((sheet P n a).symm (project P n t) - t)) := by
  let e := sheet P n a
  let c := e.symm (project P n t) - t
  have hct : t + c = e.symm (project P n t) := by dsimp [c]; ring
  have hc : t + c ∈ e.source := hct ▸ e.map_target ht
  have hmem : (fun u : ℝ ↦ u + c) ⁻¹' e.source ∈ 𝓝 t :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hc)
  have heq : project P n (e.symm (project P n t)) = project P n t := by
    simpa only [e, sheet_apply] using e.right_inv ht
  filter_upwards [hmem] with u hu
  have h := e.left_inv hu
  rw [sheet_apply, project_translate heq] at h
  exact h

lemma transition_eventually {i j : ℕ} {a b t : ℝ}
    (ht : t ∈ ((sheet P i a).trans (sheet P j b).symm).source) :
    ((sheet P i a).trans (sheet P j b).symm : ℝ → ℝ) =ᶠ[𝓝 t]
      (fun u ↦ u + ((sheet P j b).symm (project P i t) - t)) := by
  have ht' : project P i t ∈ (sheet P j b).target := by
    rw [← sheet_apply i a]
    exact ht.2
  have hji : i = j := sheet_target_component ht'
  subst j
  filter_upwards [chart_project_eventually ht'] with u hu
  change (sheet P i b).symm (sheet P i a u) = _
  rwa [sheet_apply]

instance : IsManifold 𝓘(ℝ, ℝ) ∞ (Circles P) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨i, a, rfl⟩ ⟨j, b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    preimage_id, range_id, inter_univ, OpenPartialHomeomorph.symm_symm]
  intro t ht
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (transition_eventually ht)).contDiffWithinAt


lemma chart_symm_project (x : Circles P) : ⇑(chartAt ℝ x).symm = project P x.1 := by
  obtain ⟨n, a, ha⟩ := chart_is_sheet x
  have hx : x ∈ (sheet P n a).target := by
    rw [← OpenPartialHomeomorph.symm_source, ← ha]
    exact mem_chart_source ℝ x
  rw [ha, OpenPartialHomeomorph.symm_symm, sheet_target_component hx]
  exact funext (sheet_apply n a)

lemma chart_eval_project {x : Circles P} {n : ℕ} {t : ℝ}
    (h : project P n t ∈ (chartAt ℝ x).source) :
    (chartAt ℝ x ∘ project P n) =ᶠ[𝓝 t]
      (fun u ↦ u + (chartAt ℝ x (project P n t) - t)) := by
  obtain ⟨i, a, ha⟩ := chart_is_sheet x
  rw [ha] at h ⊢
  have hi : n = i := sheet_target_component h
  subst i
  exact chart_project_eventually h

lemma project_chart (x : Circles P) : project P x.1 (chartAt ℝ x x) = x := by
  rw [← chart_symm_project]
  exact (chartAt ℝ x).left_inv (mem_chart_source ℝ x)

def twice (P : ℕ → ℝ) (n : ℕ) : ℝ := 2 * P n

instance : ∀ n, Fact (0 < twice P n) := fun n ↦ ⟨by
  have h : 0 < P n := Fact.out
  unfold twice
  positivity⟩

def circleCover (p : ℝ) : AddCircle (2 * p) →+ AddCircle p :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (2 * p)) (AddSubgroup.zmultiples p)
    (AddMonoidHom.id ℝ) (by
      intro x hx
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k * 2, by push_cast; simp [zsmul_eq_mul]; ring⟩)

lemma continuous_circleCover (p : ℝ) : Continuous (circleCover p) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact AddCircle.continuous_mk' p

def cover (P : ℕ → ℝ) : Circles (twice P) → Circles P :=
  fun x ↦ ⟨x.1, circleCover (P x.1) x.2⟩

@[simp] lemma cover_project (n : ℕ) (t : ℝ) :
    cover P (project (twice P) n t) = project P n t := rfl

lemma continuous_cover : Continuous (cover P) := by
  apply continuous_sigma_iff.mpr
  intro n
  exact continuous_sigmaMk.comp (continuous_circleCover (P n))

lemma proper_cover : IsProperMap (cover P) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_cover, ?_⟩
  intro s hs
  obtain ⟨u, v, hu, hv, rfl⟩ := hs.sigma_exists_finite_sigma_eq s
  have hpre : cover P ⁻¹' u.sigma v = u.sigma (fun n ↦ circleCover (P n) ⁻¹' v n) := by
    ext x
    rfl
  rw [hpre]
  refine Set.isCompact_sigma hu fun n _ ↦ ?_
  haveI : Fact (0 < 2 * P n) := inferInstanceAs (Fact (0 < twice P n))
  exact ((hv n).isClosed.preimage (continuous_circleCover (P n))).isCompact


universe u v w z

instance : InnerProductSpace ℝ (ULift.{u} ℝ) where
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

instance : FiniteDimensional ℝ (ULift.{u} ℝ) :=
  (LinearIsometryEquiv.ulift ℝ ℝ).symm.toLinearEquiv.finiteDimensional

abbrev upReal : ℝ ≃ₗᵢ[ℝ] ULift.{u} ℝ :=
  (LinearIsometryEquiv.ulift ℝ ℝ).symm

abbrev downReal : ULift.{u} ℝ ≃ₗᵢ[ℝ] ℝ :=
  LinearIsometryEquiv.ulift ℝ ℝ

def Wide.{v', u'} (A : Type u') (P : ℕ → ℝ) : Type v' := ULift.{v'} (Circles P)

instance (A : Type u) (P : ℕ → ℝ) : TopologicalSpace (Wide.{v} A P) :=
  inferInstanceAs (TopologicalSpace (ULift.{v} (Circles P)))

instance (A : Type u) (P : ℕ → ℝ) : T3Space (Wide.{v} A P) :=
  inferInstanceAs (T3Space (ULift.{v} (Circles P)))

def wideHomeo (A : Type u) (P : ℕ → ℝ) : Wide.{v} A P ≃ₜ Circles P :=
  Homeomorph.ulift

instance (A : Type u) (P : ℕ → ℝ) : SecondCountableTopology (Wide.{v} A P) :=
  (wideHomeo A P).isEmbedding.secondCountableTopology

abbrev wideProject (n : ℕ) (t : ℝ) : Wide.{v} (ULift.{u} ℝ) P :=
  (wideHomeo (ULift.{u} ℝ) P).symm (project P n t)

lemma continuous_wideProject (n : ℕ) :
    Continuous (wideProject (P := P) n : ℝ → Wide.{v} (ULift.{u} ℝ) P) :=
  (wideHomeo _ _).symm.continuous.comp (continuous_project P n)

def liftChart.{v',u'} (e : OpenPartialHomeomorph (Circles P) ℝ) :
    OpenPartialHomeomorph (Wide.{v'} (ULift.{u'} ℝ) P) (ULift.{u'} ℝ) :=
  ((wideHomeo _ P).toOpenPartialHomeomorph.trans e).transHomeomorph upReal.toHomeomorph

lemma liftChart_source (e : OpenPartialHomeomorph (Circles P) ℝ) :
    (liftChart.{v,u} e).source = (wideHomeo _ _) ⁻¹' e.source := by
  simp [liftChart, OpenPartialHomeomorph.transHomeomorph_source,
    OpenPartialHomeomorph.trans_source]

lemma liftChart_symm_apply (e : OpenPartialHomeomorph (Circles P) ℝ) (t : ULift.{u} ℝ) :
    (liftChart.{v,u} e).symm t = (wideHomeo _ _).symm (e.symm t.down) := rfl

instance : ChartedSpace (ULift.{u} ℝ) (Wide.{v} (ULift.{u} ℝ) P) where
  atlas := liftChart '' atlas ℝ (Circles P)
  chartAt x := liftChart (chartAt ℝ (wideHomeo _ _ x))
  mem_chart_source x := by
    rw [liftChart_source]
    exact mem_chart_source ℝ (wideHomeo _ _ x)
  chart_mem_atlas x := ⟨_, chart_mem_atlas ℝ (wideHomeo _ _ x), rfl⟩

lemma liftChart_transition {e e' : OpenPartialHomeomorph (Circles P) ℝ}
    (he : e ∈ atlas ℝ (Circles P)) (he' : e' ∈ atlas ℝ (Circles P))
    {t : ULift.{u} ℝ}
    (ht : t ∈ ((liftChart.{v,u} e).symm.trans (liftChart.{v,u} e')).source) :
    ((liftChart.{v,u} e).symm.trans (liftChart.{v,u} e') : ULift.{u} ℝ → ULift.{u} ℝ) =ᶠ[𝓝 t]
      fun s ↦ s + ULift.up ((e' ∘ e.symm) t.down - t.down) := by
  have ht' : t.down ∈ (e.symm.trans e').source := by
    have h1 := ht.1
    have h2 := ht.2
    change t ∈ (liftChart e).target at h1
    change (liftChart e).symm t ∈ (liftChart e').source at h2
    rw [liftChart_source, liftChart_symm_apply] at h2
    refine ⟨?_, h2⟩
    simp only [liftChart, OpenPartialHomeomorph.transHomeomorph_target,
      OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      preimage_univ, inter_univ, Homeomorph.image_eq_preimage_symm] at h1
    change t.down ∈ e.target
    exact h1
  obtain ⟨i, a, rfl⟩ := he
  obtain ⟨j, b, rfl⟩ := he'
  rw [OpenPartialHomeomorph.symm_symm] at ht'
  have h := transition_eventually ht'
  have ht'' : (sheet P j b).symm (sheet P i a t.down) =
      (sheet P j b).symm (project P i t.down) := by rw [sheet_apply]
  rw [← ht''] at h
  filter_upwards [h.comp_tendsto downReal.continuous.continuousAt] with s hs
  exact congrArg ULift.up hs

instance : IsManifold 𝓘(ℝ, ULift.{u} ℝ) ∞ (Wide.{v} (ULift.{u} ℝ) P) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    preimage_id, range_id, inter_univ]
  intro t ht
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (liftChart_transition he he' ht)).contDiffWithinAt

lemma wide_chart_project {x : Wide.{v} (ULift.{u} ℝ) P} {n : ℕ} {t : ℝ}
    (h : project P n t ∈ (chartAt ℝ (wideHomeo _ _ x)).source) :
    (chartAt (ULift.{u} ℝ) x ∘ wideProject (P := P) n) =ᶠ[𝓝 t]
      fun s ↦ upReal s + ULift.up (chartAt ℝ (wideHomeo _ _ x) (project P n t) - t) := by
  filter_upwards [chart_eval_project h] with s hs
  exact congrArg ULift.up hs

lemma smooth_wideProject (n : ℕ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ULift.{u} ℝ) ∞
      (wideProject (P := P) n : ℝ → Wide.{v} (ULift.{u} ℝ) P) := by
  intro t
  rw [contMDiffAt_iff]
  refine ⟨(continuous_wideProject (P := P) n).continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ (chartAt (ULift.{u} ℝ) (wideProject n t) ∘ wideProject n) _ t
  exact ((upReal.toContinuousLinearEquiv.contDiff.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (wide_chart_project (mem_chart_source ℝ (project P n t)))).contDiffWithinAt

lemma hasMFDerivAt_wideProject (n : ℕ) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ULift.{u} ℝ)
      (wideProject (P := P) n : ℝ → Wide.{v} (ULift.{u} ℝ) P) t
      upReal.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ⟨(continuous_wideProject (P := P) n).continuousAt, ?_⟩
  change HasFDerivWithinAt (chartAt (ULift.{u} ℝ) (wideProject n t) ∘ wideProject n) _ _ t
  exact ((upReal.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const _).congr_of_eventuallyEq
    (wide_chart_project (mem_chart_source ℝ (project P n t)))).hasFDerivWithinAt

lemma wideCoordChange {x y q : Wide.{v} (ULift.{u} ℝ) P}
    (hx : q ∈ (chartAt (ULift.{u} ℝ) x).source)
    (hy : q ∈ (chartAt (ULift.{u} ℝ) y).source) :
    (tangentBundleCore 𝓘(ℝ, ULift.{u} ℝ) (Wide.{v} (ULift.{u} ℝ) P)).coordChange
      (achart (ULift.{u} ℝ) x) (achart (ULift.{u} ℝ) y) q =
        ContinuousLinearMap.id ℝ (ULift.{u} ℝ) := by
  rw [tangentBundleCore_coordChange_achart]
  change fderivWithin ℝ (chartAt (ULift.{u} ℝ) y ∘ (chartAt (ULift.{u} ℝ) x).symm)
    (range (id : ULift.{u} ℝ → ULift.{u} ℝ)) (chartAt (ULift.{u} ℝ) x q) = _
  rw [range_id, fderivWithin_univ]
  let e := chartAt (ULift.{u} ℝ) x
  let e' := chartAt (ULift.{u} ℝ) y
  have ht : e q ∈ (e.symm.trans e').source := by
    refine ⟨e.map_source hx, ?_⟩
    change e.symm (e q) ∈ e'.source
    rwa [e.left_inv hx]
  have h := liftChart_transition (chart_mem_atlas ℝ (wideHomeo _ _ x))
    (chart_mem_atlas ℝ (wideHomeo _ _ y)) ht
  change fderiv ℝ (e.symm.trans e' : ULift.{u} ℝ → ULift.{u} ℝ) (e q) = _
  exact (h.fderiv_eq (𝕜 := ℝ)).trans ((hasFDerivAt_id _).add_const _).fderiv


def wideMetric : ContMDiffRiemannianMetric 𝓘(ℝ, ULift.{u} ℝ) ∞ (ULift.{u} ℝ)
    (fun x : Wide.{v} (ULift.{u} ℝ) P ↦ TangentSpace 𝓘(ℝ, ULift.{u} ℝ) x) where
  inner _ := innerSL ℝ (E := ULift.{u} ℝ)
  symm _ := (riemannianMetricVectorSpace (ULift.{u} ℝ)).symm 0
  pos _ := (riemannianMetricVectorSpace (ULift.{u} ℝ)).pos 0
  isVonNBounded _ := (riemannianMetricVectorSpace (ULift.{u} ℝ)).isVonNBounded 0
  contMDiff := by
    intro x
    letI : NormedAddCommGroup (ULift.{u} ℝ →L[ℝ] ULift.{u} ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
        (E := ULift.{u} ℝ) (F := ULift.{u} ℝ →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
    let T := fun y : Wide.{v} (ULift.{u} ℝ) P ↦ TangentSpace 𝓘(ℝ, ULift.{u} ℝ) y
    let G := ULift.{u} ℝ →L[ℝ] ULift.{u} ℝ →L[ℝ] ℝ
    let D := fun y ↦ T y →L[ℝ] T y →L[ℝ] ℝ
    letI : TopologicalSpace (TotalSpace G D) :=
      Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
        (ULift.{u} ℝ) T (ULift.{u} ℝ →L[ℝ] ℝ) (fun y ↦ T y →L[ℝ] ℝ)
    letI : FiberBundle G D :=
      Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
        (ULift.{u} ℝ) T (ULift.{u} ℝ →L[ℝ] ℝ) (fun y ↦ T y →L[ℝ] ℝ)
    let c : ULift.{u} ℝ →L[ℝ] ULift.{u} ℝ →L[ℝ] ℝ := innerSL ℝ
    refine (contMDiffAt_section (IB := 𝓘(ℝ, ULift.{u} ℝ)) (F := G) (E := D)
      (s := fun _ ↦ c) x).mpr ?_
    apply (contMDiffAt_const (c := c)).congr_of_eventuallyEq
    filter_upwards [(chartAt (ULift.{u} ℝ) x).open_source.mem_nhds
      (mem_chart_source (ULift.{u} ℝ) x)] with y hy
    change ContinuousLinearMap.inCoordinates (σ := RingHom.id ℝ)
      (ULift.{u} ℝ) T (ULift.{u} ℝ →L[ℝ] ℝ) (fun z ↦ T z →L[ℝ] ℝ) x y x y c = c
    dsimp only [ContinuousLinearMap.inCoordinates]
    have hS := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, ULift.{u} ℝ)) hy
    rw [hS, wideCoordChange hy (mem_chart_source (ULift.{u} ℝ) y)]
    ext a b
    have hy' : y ∈ (trivializationAt (ULift.{u} ℝ →L[ℝ] ℝ)
        (fun z : Wide.{v} (ULift.{u} ℝ) P ↦ TangentSpace 𝓘(ℝ, ULift.{u} ℝ) z →L[ℝ] ℝ) x).baseSet := by
      rw [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
      exact ⟨hy, mem_univ _⟩
    have hA := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (B := Wide.{v} (ULift.{u} ℝ) P) (F := ULift.{u} ℝ →L[ℝ] ℝ)
      (E := fun z : Wide.{v} (ULift.{u} ℝ) P ↦ TangentSpace 𝓘(ℝ, ULift.{u} ℝ) z →L[ℝ] ℝ)
      (b := y)
      (trivializationAt (ULift.{u} ℝ →L[ℝ] ℝ)
        (fun z : Wide.{v} (ULift.{u} ℝ) P ↦ TangentSpace 𝓘(ℝ, ULift.{u} ℝ) z →L[ℝ] ℝ) x) hy' (c a)
    refine (congrArg (fun L : ULift.{u} ℝ →L[ℝ] ℝ ↦ L b) hA).trans ?_
    change (ContinuousLinearMap.inCoordinates (σ := RingHom.id ℝ)
      (ULift.{u} ℝ) T ℝ (Bundle.Trivial (Wide.{v} (ULift.{u} ℝ) P) ℝ) x y x y (c a)) b = _
    dsimp only [ContinuousLinearMap.inCoordinates]
    rw [hS, wideCoordChange hy (mem_chart_source (ULift.{u} ℝ) y)]
    change ((Bundle.Trivial.trivialization (Wide.{v} (ULift.{u} ℝ) P) ℝ).continuousLinearMapAt ℝ y)
      ((c a) b) = _
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization] <;> simp

instance : RiemannianBundle (fun x : Wide.{v} (ULift.{u} ℝ) P ↦
    TangentSpace 𝓘(ℝ, ULift.{u} ℝ) x) :=
  ⟨wideMetric.toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ULift.{u} ℝ) ∞ (ULift.{u} ℝ)
    (fun x : Wide.{v} (ULift.{u} ℝ) P ↦ TangentSpace 𝓘(ℝ, ULift.{u} ℝ) x) :=
  ⟨_, wideMetric.contMDiff, fun _ _ _ ↦ rfl⟩

instance : IsContinuousRiemannianBundle (ULift.{u} ℝ)
    (fun x : Wide.{v} (ULift.{u} ℝ) P ↦ TangentSpace 𝓘(ℝ, ULift.{u} ℝ) x) :=
  ⟨_, wideMetric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩

lemma wideNorm {x : Wide.{v} (ULift.{u} ℝ) P} (a : TangentSpace 𝓘(ℝ, ULift.{u} ℝ) x) :
    ‖a‖ = ‖letI b : ULift.{u} ℝ := a; b‖ :=
  (norm_eq_sqrt_real_inner a).trans (norm_eq_sqrt_real_inner (letI b : ULift.{u} ℝ := a; b)).symm

lemma wideENorm {x : Wide.{v} (ULift.{u} ℝ) P} (a : TangentSpace 𝓘(ℝ, ULift.{u} ℝ) x) :
    ‖a‖ₑ = ‖letI b : ULift.{u} ℝ := a; b‖ₑ := by
  simp only [enorm, nnnorm, wideNorm]

instance : EMetricSpace (Wide.{v} (ULift.{u} ℝ) P) :=
  .ofRiemannianMetric 𝓘(ℝ, ULift.{u} ℝ) (Wide.{v} (ULift.{u} ℝ) P)

instance : IsRiemannianManifold 𝓘(ℝ, ULift.{u} ℝ) (Wide.{v} (ULift.{u} ℝ) P) :=
  ⟨fun _ _ ↦ rfl⟩

lemma wideProject_path_length (n : ℕ) (a b : ℝ) :
    pathELength 𝓘(ℝ, ULift.{u} ℝ)
      (wideProject (P := P) n : ℝ → Wide.{v} (ULift.{u} ℝ) P) a b = ENNReal.ofReal (b - a) := by
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have h (t : ℝ) :
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ULift.{u} ℝ)
        (wideProject n : ℝ → Wide.{v} (ULift.{u} ℝ) P) t 1‖ₑ = 1 := by
    rw [(hasMFDerivAt_wideProject (P := P) n t).mfderiv]
    change ‖(show TangentSpace 𝓘(ℝ, ULift.{u} ℝ) (wideProject (P := P) n t :
      Wide.{v} (ULift.{u} ℝ) P) from upReal (1 : ℝ))‖ₑ = 1
    exact (wideENorm (upReal (1 : ℝ))).trans (by simp)
  simp [h, Real.volume_Icc]

lemma wideProject_edist_le (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    edist (wideProject n a : Wide.{v} (ULift.{u} ℝ) P) (wideProject n b) ≤ ENNReal.ofReal (b - a) := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ULift.{u} ℝ)), ← wideProject_path_length (P := P) n]
  exact riemannianEDist_le_pathELength ((smooth_wideProject n).of_le (by simp)).contMDiffOn
    rfl rfl hab

lemma wideProject_lipschitz (n : ℕ) :
    LipschitzWith 1 (wideProject n : ℝ → Wide.{v} (ULift.{u} ℝ) P) := by
  intro a b
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact wideProject_edist_le n h
  · rw [edist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact wideProject_edist_le n h

lemma smooth_wide_real_lift (n : ℕ) {γ : ℝ → Wide.{v} (ULift.{u} ℝ) P} {lift : ℝ → ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ULift.{u} ℝ) 1 γ) (hc : Continuous lift)
    (hl : wideProject n ∘ lift = γ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 lift := by
  intro t
  rw [contMDiffAt_iff_contDiffAt]
  have ht : project P n (lift t) = wideHomeo _ _ (γ t) :=
    congrArg (wideHomeo _ _) (congr_fun hl t)
  have hh : project P n (lift t) ∈ (chartAt ℝ (wideHomeo _ _ (γ t))).source := by
    rw [ht]
    exact mem_chart_source ℝ _
  have hlocal := (chart_eval_project hh).comp_tendsto (hc.continuousAt (x := t))
  have hs := (contMDiffAt_extChartAt (I := 𝓘(ℝ, ULift.{u} ℝ)) (n := 1) (x := γ t)).comp t (hγ t)
  have hs' := downReal.toContinuousLinearEquiv.contDiff.contDiffAt.comp t
    (contMDiffAt_iff_contDiffAt.mp hs)
  change ContDiffAt ℝ 1 (chartAt ℝ (wideHomeo _ _ (γ t)) ∘ wideHomeo _ _ ∘ γ) t at hs'
  let c := chartAt ℝ (wideHomeo _ _ (γ t)) (project P n (lift t)) - lift t
  apply (hs'.sub (contDiffAt_const (c := c))).congr_of_eventuallyEq
  filter_upwards [hlocal] with s hs
  change lift s = chartAt ℝ (wideHomeo _ _ (γ t)) (wideHomeo _ _ (γ s)) - c
  rw [← congr_fun hl s]
  change lift s = chartAt ℝ (wideHomeo _ _ (γ t)) (project P n (lift s)) - c
  change chartAt ℝ (wideHomeo _ _ (γ t)) (project P n (lift s)) = lift s + c at hs
  rw [hs]
  ring

lemma wideLift_path_length (n : ℕ) {lift : ℝ → ℝ} {a b : ℝ}
    (hl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 lift) :
    pathELength 𝓘(ℝ, ULift.{u} ℝ)
      ((wideProject n : ℝ → Wide.{v} (ULift.{u} ℝ) P) ∘ lift) a b =
        pathELength 𝓘(ℝ, ℝ) lift a b := by
  simp only [pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ULift.{u} ℝ)
    ((wideProject n : ℝ → Wide.{v} (ULift.{u} ℝ) P) ∘ lift) t 1‖ₑ =
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) lift t 1‖ₑ
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ULift.{u} ℝ)
      (wideProject n : ℝ → Wide.{v} (ULift.{u} ℝ) P) (lift t) _ :=
    hasMFDerivAt_wideProject n (lift t)
  rw [mfderiv_comp t hd.mdifferentiableAt (hl.mdifferentiable (by simp) t), hd.mfderiv]
  let a : ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) lift t 1
  change ‖(show TangentSpace 𝓘(ℝ, ULift.{u} ℝ)
    (wideProject n (lift t) : Wide.{v} (ULift.{u} ℝ) P) from upReal a)‖ₑ =
      ‖(show TangentSpace 𝓘(ℝ, ℝ) (lift t) from a)‖ₑ
  exact (wideENorm (upReal a)).trans
    ((upReal.{u}.enorm_map a).trans enorm_tangentSpace_vectorSpace.symm)

lemma wideProject_edist_half (n : ℕ) :
    edist (wideProject n 0 : Wide.{v} (ULift.{u} ℝ) P) (wideProject n (P n / 2)) = ENNReal.ofReal (P n / 2) := by
  have hp : 0 < P n := Fact.out
  apply le_antisymm
  · simpa only [sub_zero] using wideProject_edist_le (P := P) n (a := 0) (b := P n / 2)
      (by positivity)
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ULift.{u} ℝ))]
  by_contra! hh
  obtain ⟨γ, h0, h1, hγ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hh (a := 0) (b := 1) zero_lt_one
  let p := wideHomeo (ULift.{u} ℝ) P
  have hc : Continuous (show ℝ → Σ i : ℕ, AddCircle (P i) from p ∘ γ) :=
    p.continuous.comp hγ.continuous
  have h0' : p (γ 0) = project P n 0 := congrArg p h0
  have h1' : p (γ 1) = project P n (P n / 2) := congrArg p h1
  obtain ⟨i, g, hg, hcomp⟩ := hc.exists_lift_sigma
  have hpoint (t : ℝ) : p (γ t) = (⟨i, g t⟩ : Circles P) := congr_fun hcomp t
  have hi : n = i := by
    exact congrArg (fun x : Circles P ↦ x.1) (h0'.symm.trans (hpoint 0))
  subst i
  have hg0 : (↑(0 : ℝ) : AddCircle (P n)) = g 0 :=
    eq_of_heq (Sigma.mk.inj_iff.mp (h0'.symm.trans (hpoint 0))).2
  have hg1 : (↑(P n / 2) : AddCircle (P n)) = g 1 :=
    eq_of_heq (Sigma.mk.inj_iff.mp (h1'.symm.trans (hpoint 1))).2
  obtain ⟨lift, ⟨hl0, hlcomp⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (P n)).existsUnique_continuousMap_lifts
      (⟨g, hg⟩ : C(ℝ, AddCircle (P n))) 0 0 hg0
  have hl : wideProject n ∘ lift = γ := by
    funext t
    apply p.injective
    change project P n (lift t) = p (γ t)
    rw [hpoint t]
    have hlt : (lift t : AddCircle (P n)) = g t := congr_fun hlcomp t
    exact congrArg (fun z : AddCircle (P n) ↦ (⟨n, z⟩ : Circles P)) hlt
  have hls := smooth_wide_real_lift n hγ lift.continuous hl
  have hq' : (lift 1 : AddCircle (P n)) = g 1 := congr_fun hlcomp 1
  have hq : (lift 1 : AddCircle (P n)) = ↑(P n / 2) := hq'.trans hg1.symm
  have hnorm : P n / 2 ≤ ‖lift 1‖ := by
    have hle : ‖(lift 1 : AddCircle (P n))‖ ≤ ‖lift 1‖ :=
      QuotientAddGroup.norm_mk_le_norm
    rwa [hq, AddCircle.norm_half_period_eq, abs_of_pos hp] at hle
  have hdist : ENNReal.ofReal (P n / 2) ≤ edist (lift 0) (lift 1) := by
    rw [hl0, edist_dist, dist_zero_left]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hle : edist (lift 0) (lift 1) ≤ pathELength 𝓘(ℝ, ℝ) lift 0 1 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ))]
    exact riemannianEDist_le_pathELength hls.contMDiffOn rfl rfl zero_le_one
  rw [← hl, wideLift_path_length n hls] at hlen
  exact (not_lt_of_ge (hdist.trans hle)) hlen

lemma wideProject_variation_le (n : ℕ) (a b : ℝ) :
    eVariationOn (wideProject n : ℝ → Wide.{v} (ULift.{u} ℝ) P) (Icc a b) ≤
      ENNReal.ofReal (b - a) := by
  simpa only [comp_id, ENNReal.coe_one, one_mul, eVariationOn_id_Icc] using
    (wideProject_lipschitz (P := P) n).lipschitzOnWith.comp_eVariationOn_le
      (g := id) (s := Icc a b) (t := univ) (mapsTo_univ _ _)

abbrev wideCover (P : ℕ → ℝ) :
    Wide.{v} (ULift.{u} ℝ) (twice P) → Wide.{z} (ULift.{w} ℝ) P :=
  (wideHomeo _ _).symm ∘ cover P ∘ wideHomeo _ _

lemma proper_wideCover : IsProperMap
    (wideCover P : Wide.{v} (ULift.{u} ℝ) (twice P) → Wide.{z} (ULift.{w} ℝ) P) :=
  (wideHomeo _ _).symm.isProperMap.comp (proper_cover.comp (wideHomeo _ _).isProperMap)

abbrev acrossReal : ULift.{u} ℝ ≃ₗᵢ[ℝ] ULift.{w} ℝ := downReal.trans upReal

lemma wideCover_coordinate (x : Wide.{v} (ULift.{u} ℝ) (twice P)) :
    let f : Wide.{v} (ULift.{u} ℝ) (twice P) → Wide.{z} (ULift.{w} ℝ) P := wideCover P
    (chartAt (ULift.{w} ℝ) (f x) ∘ f ∘ (chartAt (ULift.{u} ℝ) x).symm)
      =ᶠ[𝓝 (chartAt (ULift.{u} ℝ) x x)] fun s ↦
      acrossReal s + ULift.up (chartAt ℝ (cover P (wideHomeo _ _ x)) (cover P (wideHomeo _ _ x)) -
        chartAt ℝ (wideHomeo _ _ x) (wideHomeo _ _ x)) := by
  let q := wideHomeo (ULift.{u} ℝ) (twice P) x
  let r := chartAt ℝ q q
  have hx : project P q.1 r = cover P q := by rw [← cover_project, project_chart]
  have h := chart_eval_project (x := cover P q) (n := q.1) (t := r)
    (by rw [hx]; exact mem_chart_source ℝ _)
  rw [hx] at h
  intro f
  change _ =ᶠ[𝓝 (ULift.up r : ULift.{u} ℝ)] _
  filter_upwards [h.comp_tendsto (downReal.continuous.continuousAt (x := ULift.up r))] with s hs
  change ULift.up (chartAt ℝ (cover P q) (cover P ((chartAt ℝ q).symm s.down))) = _
  rw [chart_symm_project, cover_project]
  exact congrArg ULift.up hs

lemma smooth_wideCover :
    ContMDiff 𝓘(ℝ, ULift.{u} ℝ) 𝓘(ℝ, ULift.{w} ℝ) ∞
      (wideCover P : Wide.{v} (ULift.{u} ℝ) (twice P) → Wide.{z} (ULift.{w} ℝ) P) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨proper_wideCover.continuous.continuousAt, ?_⟩
  let f : Wide.{v} (ULift.{u} ℝ) (twice P) → Wide.{z} (ULift.{w} ℝ) P := wideCover P
  change ContDiffWithinAt ℝ ∞
    (chartAt (ULift.{w} ℝ) (f x) ∘ f ∘ (chartAt (ULift.{u} ℝ) x).symm) _
      (chartAt (ULift.{u} ℝ) x x)
  exact ((acrossReal.toContinuousLinearEquiv.contDiff.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (wideCover_coordinate x)).contDiffWithinAt

lemma hasMFDerivAt_wideCover (x : Wide.{v} (ULift.{u} ℝ) (twice P)) :
    HasMFDerivAt 𝓘(ℝ, ULift.{u} ℝ) 𝓘(ℝ, ULift.{w} ℝ)
      (wideCover P : Wide.{v} (ULift.{u} ℝ) (twice P) → Wide.{z} (ULift.{w} ℝ) P) x
        acrossReal.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ⟨proper_wideCover.continuous.continuousAt, ?_⟩
  let f : Wide.{v} (ULift.{u} ℝ) (twice P) → Wide.{z} (ULift.{w} ℝ) P := wideCover P
  change HasFDerivWithinAt (chartAt (ULift.{w} ℝ) (f x) ∘ f ∘ (chartAt (ULift.{u} ℝ) x).symm)
    _ _ (chartAt (ULift.{u} ℝ) x x)
  exact ((acrossReal.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const _).congr_of_eventuallyEq
    (wideCover_coordinate x)).hasFDerivWithinAt

lemma wideCover_surjective (x : Wide.{v} (ULift.{u} ℝ) (twice P)) :
    Surjective (mfderiv 𝓘(ℝ, ULift.{u} ℝ) 𝓘(ℝ, ULift.{w} ℝ)
      (wideCover P : Wide.{v} (ULift.{u} ℝ) (twice P) → Wide.{z} (ULift.{w} ℝ) P) x) := by
  rw [(hasMFDerivAt_wideCover x).mfderiv]
  exact acrossReal.surjective

lemma wideCover_distortion {ε : ℝ} (hε : 0 ≤ ε) :
    hasHorizontalDistortion (E := ULift.{u} ℝ) (F := ULift.{w} ℝ)
      (wideCover P : Wide.{v} (ULift.{u} ℝ) (twice P) → Wide.{z} (ULift.{w} ℝ) P) ε := by
  intro x a _
  let f : Wide.{v} (ULift.{u} ℝ) (twice P) → Wide.{z} (ULift.{w} ℝ) P := wideCover P
  have h : ‖mfderiv 𝓘(ℝ, ULift.{u} ℝ) 𝓘(ℝ, ULift.{w} ℝ) f x a‖ = ‖a‖ := by
    rw [(hasMFDerivAt_wideCover x).mfderiv]
    exact (wideNorm (x := f x) _).trans
      ((acrossReal.norm_map a).trans (wideNorm (x := x) a).symm)
  change (1 - ε) * ‖mfderiv 𝓘(ℝ, ULift.{u} ℝ) 𝓘(ℝ, ULift.{w} ℝ) f x a‖ ≤ ‖a‖ ∧
    ‖a‖ ≤ (1 + ε) * ‖mfderiv 𝓘(ℝ, ULift.{u} ℝ) 𝓘(ℝ, ULift.{w} ℝ) f x a‖
  rw [h]
  constructor <;> nlinarith [mul_nonneg hε (norm_nonneg a)]

lemma angle_bot {x : Wide.{v} (ULift.{u} ℝ) P}
    {a : TangentSpace 𝓘(ℝ, ULift.{u} ℝ) x} (ha : a ≠ 0) :
    angleToSubspace (E := ULift.{u} ℝ) a ⊥ = Real.pi / 2 := by
  rw [angleToSubspace, Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right,
    div_self (norm_ne_zero_iff.mpr ha), Real.arcsin_one]

def periods (n : ℕ) : ℝ := 1 / (n + 1)

instance : ∀ n, Fact (0 < periods n) := fun n ↦ ⟨by unfold periods; positivity⟩

end

end OMA.Mo428600

open OMA.Mo428600 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428600.main) := by
  intro h
  obtain ⟨δ, hδ, hex⟩ :=
    h (E := ULift ℝ) (F := ULift ℝ)
      (M := Wide (ULift ℝ) (twice periods)) (N := Wide (ULift ℝ) periods)
      (1 / 200) (by norm_num) (by norm_num) (wideCover periods)
      smooth_wideCover wideCover_surjective proper_wideCover (wideCover_distortion (by norm_num))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hp : 0 < periods n := Fact.out
  let γ := wideProject (P := twice periods) n
  have hmin : eVariationOn γ (Icc 0 (periods n)) = edist (γ 0) (γ (periods n)) := by
    have hh := wideProject_edist_half (P := twice periods) n
    rw [show twice periods n / 2 = periods n by unfold twice; ring] at hh
    change edist (γ 0) (γ (periods n)) = _ at hh
    apply le_antisymm
    · rw [hh]
      simpa only [sub_zero] using wideProject_variation_le (P := twice periods) n 0 (periods n)
    · exact eVariationOn.edist_le _ (left_mem_Icc.mpr hp.le) (right_mem_Icc.mpr hp.le)
  have hfin : eVariationOn γ (Icc 0 (periods n)) < ⊤ :=
    lt_of_le_of_lt (wideProject_variation_le (P := twice periods) n 0 (periods n))
      ENNReal.ofReal_lt_top
  have hreturn : wideCover periods (γ (periods n)) = wideProject (P := periods) n 0 := by
    change (wideHomeo _ _).symm (project periods n (periods n)) = _
    have he : project periods n (periods n) = project periods n 0 := by
      exact congrArg (fun z : AddCircle (periods n) ↦ (⟨n, z⟩ : Circles periods))
        ((AddCircle.coe_period (periods n)).trans (AddCircle.coe_zero (periods n)).symm)
    exact congrArg (wideHomeo _ _).symm he
  have hd := hasMFDerivAt_wideProject (P := twice periods) n 0
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc 0 (periods n)) 0 :=
    ((uniqueDiffOn_Icc hp) 0 (left_mem_Icc.mpr hp.le)).uniqueMDiffWithinAt
  let a := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ULift ℝ) γ (Icc 0 (periods n)) 0 1
  have hv : a ≠ 0 := by
    dsimp only [a, γ]
    rw [mfderivWithin_eq_mfderiv hu hd.mdifferentiableAt, hd.mfderiv]
    change upReal (1 : ℝ) ≠ upReal 0
    exact fun he ↦ one_ne_zero (upReal.injective he)
  have ha : |angleToSubspace (E := ULift ℝ) a
      (verticalSpace (E := ULift ℝ) (F := ULift ℝ) (wideCover periods) (γ 0)) -
      Real.pi / 2| < 1 / 200 := by
    have hk : verticalSpace (E := ULift ℝ) (F := ULift ℝ) (wideCover periods) (γ 0) = ⊥ := by
      rw [verticalSpace, (hasMFDerivAt_wideCover (γ 0)).mfderiv]
      exact LinearMap.ker_eq_bot.mpr acrossReal.injective
    rw [hk, angle_bot hv, sub_self, abs_zero]
    norm_num
  obtain ⟨t, ht, hlarge⟩ := hex (wideProject (P := periods) n 0) 0 (periods n) γ hp
    (continuous_wideProject _).continuousOn hfin hmin rfl hreturn
    hd.mdifferentiableAt.mdifferentiableWithinAt hv ha
  have hsmall : edist (wideCover periods (γ t)) (wideProject (P := periods) n 0) ≤
      ENNReal.ofReal (periods n) := by
    change edist (wideProject (P := periods) n t) (wideProject n 0) ≤ _
    rw [edist_comm]
    exact (wideProject_edist_le n ht.1).trans (ENNReal.ofReal_le_ofReal (by linarith [ht.2]))
  exact (not_lt_of_ge (hlarge.trans hsmall)) ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hn)
