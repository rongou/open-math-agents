import OMAStatements.S_mo_485642

/-
Crux. For every e : UnitSphere → E3, if e is smooth, is a
topological embedding, and for every x : UnitSphere the manifold
derivative of e at x is injective, then there exists b : UnitBall → E3
such that b is a topological embedding, frontier (range b) = range e,
and for every x : UnitSphere, b at the point x of UnitBall equals e x.
-/

open OMA.S_mo_485642
open Set Filter
open scoped Manifold ContDiff Topology

universe u

private noncomputable def torusLattice : Submodule ℤ E3 :=
  Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)

private abbrev Torus3 := ULift.{u} (E3 ⧸ torusLattice.toAddSubgroup)

private noncomputable def torusQuotient : E3 →+ Torus3.{u} :=
  { toFun := fun x => ULift.up (QuotientAddGroup.mk x)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

private instance torusLattice_discrete : DiscreteTopology torusLattice := by
  unfold torusLattice
  infer_instance

private lemma torusQuotient_covering :
    IsAddQuotientCoveringMap torusQuotient.{u} torusLattice.toAddSubgroup :=
  (torusLattice.toAddSubgroup.isAddQuotientCoveringMap_of_comm
    (SetLike.isDiscrete_iff_discreteTopology.mpr torusLattice_discrete)).homeomorph_comp
      Homeomorph.ulift.symm

private instance : IsClosed (torusLattice.toAddSubgroup : Set E3) := by
  haveI : DiscreteTopology torusLattice.toAddSubgroup := torusLattice_discrete
  exact AddSubgroup.isClosed_of_discrete (H := torusLattice.toAddSubgroup)

private lemma torusQuotient_eq_zero {w : E3} (hw : w ∈ torusLattice) :
    torusQuotient.{u} w = 0 := by
  change ULift.up (w : E3 ⧸ torusLattice.toAddSubgroup) = ULift.up 0
  exact congrArg ULift.up ((QuotientAddGroup.eq_zero_iff w).mpr hw)

private instance : CompactSpace Torus3.{u} := by
  haveI : IsZLattice ℝ torusLattice := by
    unfold torusLattice
    infer_instance
  refine ⟨?_⟩
  rw [← torusQuotient_covering.surjective.range_eq]
  refine IsZLattice.isCompact_range_of_periodic torusLattice torusQuotient
    torusQuotient_covering.continuous fun z w hw => ?_
  rw [map_add, torusQuotient_eq_zero hw, add_zero]

private instance : ConnectedSpace Torus3.{u} :=
  torusQuotient_covering.surjective.connectedSpace torusQuotient_covering.continuous

private lemma torusQuotient_localHomeomorph : IsLocalHomeomorph torusQuotient.{u} :=
  torusQuotient_covering.isCoveringMap.isLocalHomeomorph

private noncomputable def torusChart (x : E3) : OpenPartialHomeomorph Torus3.{u} E3 :=
  torusQuotient_localHomeomorph.localInverseAt x

private lemma torusChart_right_inv {x : E3} {y : Torus3.{u}}
    (hy : y ∈ (torusChart x).source) :
    torusQuotient (torusChart x y) = y :=
  torusQuotient_localHomeomorph.apply_localInverseAt_of_mem hy

private noncomputable instance : ChartedSpace E3 Torus3.{u} where
  atlas := range torusChart
  chartAt y := torusChart (torusQuotient_covering.surjective y).choose
  mem_chart_source y := by
    let x := (torusQuotient_covering.surjective y).choose
    have hq : torusQuotient x = y := (torusQuotient_covering.surjective y).choose_spec
    have hqmem : torusQuotient x ∈ (torusChart x).source :=
      torusQuotient_localHomeomorph.apply_self_mem_localInverseAt_source
    change y ∈ (torusChart x).source
    exact hq ▸ hqmem
  chart_mem_atlas y := mem_range_self _

private lemma torusChart_comp_eventuallyEq_add (w z : E3)
    (hz : torusQuotient z ∈ (torusChart.{u} w).source) :
    ∃ d : E3, torusQuotient.{u} d = 0 ∧
      (torusChart.{u} w ∘ torusQuotient) =ᶠ[𝓝 z] fun y => y + d := by
  let d : E3 := torusChart w (torusQuotient z) - z
  have hd : torusQuotient d = 0 := by
    dsimp [d]
    rw [map_sub, torusChart_right_inv hz, sub_self]
  refine ⟨d, hd, ?_⟩
  have hz' : z + d ∈ (torusChart w).target := by
    simpa [d] using (torusChart w).map_source hz
  have hs : ∀ᶠ y in 𝓝 z, torusQuotient y ∈ (torusChart w).source :=
    torusQuotient_covering.continuous.continuousAt
      ((torusChart w).open_source.mem_nhds hz)
  have ht : ∀ᶠ y in 𝓝 z, y + d ∈ (torusChart w).target :=
    (continuous_id.add continuous_const).continuousAt
      ((torusChart w).open_target.mem_nhds hz')
  filter_upwards [hs, ht] with y hy hyt
  apply torusQuotient_localHomeomorph.injOn_localInverseAt_target
    ((torusChart w).map_source hy) hyt
  rw [torusChart_right_inv hy, map_add, hd, add_zero]

private lemma torusChart_change_contDiffOn (x y : E3) :
    ContDiffOn ℝ ∞ ((torusChart.{u} x).symm.trans (torusChart y))
      ((torusChart.{u} x).symm.trans (torusChart y)).source := by
  intro z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  have hx : (⇑(torusChart x).symm : E3 → Torus3) = torusQuotient :=
    torusQuotient_localHomeomorph.localInverseAt_symm x
  have hyz : torusQuotient z ∈ (torusChart y).source := by
    have h := hz.2
    change (torusChart x).symm z ∈ (torusChart y).source at h
    rwa [hx] at h
  obtain ⟨d, _, hd⟩ := torusChart_comp_eventuallyEq_add y z hyz
  apply ContDiffAt.contDiffWithinAt
  have hcd : ContDiff ℝ ∞ (fun w : E3 => w + d) := contDiff_id.add contDiff_const
  refine hcd.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hd] with w hw
  rw [OpenPartialHomeomorph.trans_apply, hx]
  exact hw

private instance : IsManifold Model3 ∞ Torus3.{u} := by
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨x, rfl⟩ := (show a ∈ range torusChart from ha)
  obtain ⟨y, rfl⟩ := (show b ∈ range torusChart from hb)
  exact (torusChart_change_contDiffOn x y).mono inter_subset_left

namespace TorusTwister


private theorem lift_of_two_open_sets
    {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    {U V : Set A} (hU : IsOpen U) (hV : IsOpen V)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    [LocallyPathConnectedSpace U] [LocallyPathConnectedSpace V]
    (hcover : U ∪ V = univ) (hoverlap : IsConnected (U ∩ V)) (f : C(A, X)) :
    ∃ g : C(A, E), p ∘ g = f := by
  classical
  obtain ⟨a, haU, haV⟩ := hoverlap.nonempty
  obtain ⟨e, he⟩ := hsurj (f a)
  obtain ⟨gU, ⟨hgUa, hgU⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (f.restrict U) ⟨a, haU⟩ e he
  obtain ⟨gV, ⟨hgVa, hgV⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (f.restrict V) ⟨a, haV⟩ e he
  let F : A → E := fun x => if h : x ∈ U then gU ⟨x, h⟩ else e
  let G : A → E := fun x => if h : x ∈ V then gV ⟨x, h⟩ else e
  have hF : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_restrict]
    exact gU.continuous.congr fun x => by simp [F, x.property]
  have hG : ContinuousOn G V := by
    rw [continuousOn_iff_continuous_restrict]
    exact gV.continuous.congr fun x => by simp [G, x.property]
  have hFU : EqOn (p ∘ F) f U := by
    intro x hx
    simpa [F, hx, Function.comp_def] using congr_fun hgU ⟨x, hx⟩
  have hGV : EqOn (p ∘ G) f V := by
    intro x hx
    simpa [G, hx, Function.comp_def] using congr_fun hgV ⟨x, hx⟩
  have hFG : EqOn F G (U ∩ V) :=
    hp.eqOn_of_comp_eqOn hoverlap.isPreconnected (hF.mono inter_subset_left)
      (hG.mono inter_subset_right) (fun x hx => (hFU hx.1).trans (hGV hx.2).symm)
      ⟨haU, haV⟩ (by simpa [F, G, haU, haV] using hgUa.trans hgVa.symm)
  let g := U.piecewise F G
  have hgu : EqOn g F U := fun x hx => piecewise_eq_of_mem U F G hx
  have hgv : EqOn g G V := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact (hgu hxU).trans (hFG ⟨hxU, hx⟩)
    · exact piecewise_eq_of_notMem U F G hxU
  have hg : Continuous g := by
    rw [← continuousOn_univ, ← hcover]
    exact (hF.congr hgu).union_of_isOpen (hG.congr hgv) hU hV
  refine ⟨⟨g, hg⟩, funext fun x => ?_⟩
  have hx : x ∈ U ∪ V := hcover.symm ▸ mem_univ x
  rcases hx with hx | hx
  · change p (g x) = f x
    rw [hgu hx]
    exact hFU hx
  · change p (g x) = f x
    rw [hgv hx]
    exact hGV hx

local instance : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private noncomputable def sphereChart (w : UnitSphere) :
    ({w}ᶜ : Set UnitSphere) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (Homeomorph.setCongr (stereographic'_source w).symm).trans
    ((stereographic' 2 w).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target w)).trans (Homeomorph.Set.univ _)))

private theorem unitSphere_lift
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) (hsurj : Function.Surjective p) (f : C(UnitSphere, X)) :
    ∃ g : C(UnitSphere, E), p ∘ g = f := by
  let v : E3 := (EuclideanSpace.basisFun (Fin 3) ℝ) 0
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
  let w : UnitSphere := ⟨v, by simpa using hv⟩
  let z : UnitSphere := ⟨-v, by simpa using hv⟩
  have hzw : z ≠ w := by
    intro h
    have hzv : -v = v := congrArg Subtype.val h
    have hz0 : v = 0 := by
      have he : (2 : ℝ) • v = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact hzv
      exact (smul_eq_zero.mp he).resolve_left (by norm_num)
    simp [hz0] at hv
  let U : Set UnitSphere := {w}ᶜ
  let V : Set UnitSphere := {z}ᶜ
  let eU := sphereChart w
  let eV := sphereChart z
  letI : SimplyConnectedSpace U := eU.toHomotopyEquiv.simplyConnectedSpace
  letI : SimplyConnectedSpace V := eV.toHomotopyEquiv.simplyConnectedSpace
  letI : LocallyPathConnectedSpace U := eU.isOpenEmbedding.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace V := eV.isOpenEmbedding.locallyPathConnectedSpace
  have hzU : z ∈ U := by simpa [U] using hzw
  have hcover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x = w
    · exact Or.inr (by simpa [V, hx] using hzw.symm)
    · exact Or.inl (by simpa [U] using hx)
  have hoverlap : IsConnected (U ∩ V) := by
    let zU : U := ⟨z, hzU⟩
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {eU zU}ᶜ
    have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank]
      simp [finrank_euclideanSpace_fin]
    have hS : IsConnected S :=
      (isPathConnected_compl_singleton_of_one_lt_rank hr (eU zU)).isConnected
    have himage : (Subtype.val ∘ eU.symm) '' S = U ∩ V := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(eU.symm y).property, ?_⟩
        change (eU.symm y).val ≠ z
        intro h
        have he : eU.symm y = zU := Subtype.ext h
        exact hy (by simpa using congrArg eU he)
      · rintro ⟨hxU, hxV⟩
        refine ⟨eU ⟨x, hxU⟩, ?_, by simp [Function.comp_def]⟩
        intro h
        have he : eU (⟨x, hxU⟩ : U) = eU zU := h
        exact hxV (congrArg Subtype.val (eU.injective he))
    rw [← himage]
    exact hS.image _ (continuous_subtype_val.comp eU.symm.continuous).continuousOn
  exact lift_of_two_open_sets hp hsurj isOpen_compl_singleton isOpen_compl_singleton
    hcover hoverlap f

end TorusTwister

namespace TorusTwister


private theorem subset_compl_of_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {s k : Set X} (hs : IsPreconnected s)
    (hdisj : Disjoint s (frontier k)) (hx : ∃ x ∈ s, x ∉ k) :
    s ⊆ kᶜ := by
  have hsub : s ⊆ interior k ∪ interior kᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact Set.disjoint_left.mp hdisj
  have hsep : Disjoint (interior k) (interior kᶜ) :=
    Disjoint.mono interior_subset interior_subset disjoint_compl_right
  rcases hs.subset_or_subset isOpen_interior isOpen_interior hsep hsub with hin | hout
  · obtain ⟨x, hxs, hxk⟩ := hx
    exact (hxk (interior_subset (hin hxs))).elim
  · exact hout.trans interior_subset

private theorem isMaxOn_mem_frontier {K : Set E3} (hK : IsClosed K)
    {x v : E3} (hx : x ∈ K) (l : E3 →L[ℝ] ℝ) (hv : 0 < l v)
    (hmax : IsMaxOn l K x) : x ∈ frontier K := by
  rw [frontier, hK.closure_eq]
  refine ⟨hx, fun hi => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
  have hv' : v ≠ 0 := by
    intro hv'
    simp [hv'] at hv
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv'
  let t := ε / (2 * ‖v‖)
  have ht : 0 < t := div_pos hε (mul_pos (by norm_num) hnv)
  have htv : t * ‖v‖ = ε / 2 := by
    dsimp [t]
    field_simp
  have hy : x + t • v ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, htv]
    linarith
  have hle := hmax (interior_subset (hball hy))
  change l (x + t • v) ≤ l x at hle
  rw [map_add, map_smul, smul_eq_mul] at hle
  linarith [mul_pos ht hv]

private theorem disjoint_translate_of_disjoint_frontier
    {K : Set E3} (hK : IsCompact K) (hc : IsPreconnected K)
    (hfc : IsPreconnected (frontier K)) (hne : K.Nonempty) {v : E3} (hv : v ≠ 0)
    (hdisj : Disjoint (frontier K) ((Homeomorph.addRight v) '' frontier K)) :
    Disjoint K ((Homeomorph.addRight v) '' K) := by
  let T := Homeomorph.addRight v
  let L := T '' K
  have hfront : T '' frontier K = frontier L := T.image_frontier K
  have hdis : Disjoint (frontier K) (frontier L) :=
    hfront ▸ (show Disjoint (frontier K) (T '' frontier K) from hdisj)
  let l : E3 →L[ℝ] ℝ := innerSL ℝ v
  have hlv : 0 < l v := by
    change 0 < innerSL ℝ v v
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne l.continuous.continuousOn
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne l.continuous.continuousOn
  have hfx : x ∈ frontier K := by
    apply isMaxOn_mem_frontier hK.isClosed hx (-l) (v := -v)
    · simpa using hlv
    · intro z hz
      simpa using hmin hz
  have hfy : y ∈ frontier K := isMaxOn_mem_frontier hK.isClosed hy l hlv hmax
  have hTx : x ∉ L := by
    rintro ⟨z, hz, heq⟩
    have hzmin := hmin hz
    change z + v = x at heq
    change l x ≤ l z at hzmin
    rw [← heq, map_add] at hzmin
    linarith
  have hTy : T y ∉ K := by
    intro hyK
    have hyle := hmax hyK
    change l (y + v) ≤ l y at hyle
    rw [map_add] at hyle
    linarith
  have hLfc : IsPreconnected (frontier L) := by
    rw [← hfront]
    exact hfc.image _ T.continuous.continuousOn
  have hfrontL : frontier L ⊆ Kᶜ :=
    subset_compl_of_disjoint_frontier hLfc hdis.symm
      ⟨T y, hfront ▸ mem_image_of_mem T hfy, hTy⟩
  have hLK : Disjoint K (frontier L) :=
    Set.disjoint_left.mpr fun _ hz hk => hfrontL hk hz
  exact Set.disjoint_left.mpr
    (subset_compl_of_disjoint_frontier hc hLK ⟨x, hx, hTx⟩)

private theorem injOn_integerQuotient_of_injOn_frontier
    {M : Type*} {K : Set E3} (hK : IsCompact K) (hc : IsPreconnected K)
    (hfc : IsPreconnected (frontier K)) (hne : K.Nonempty)
    (p : E3 → M) (Λ : AddSubgroup E3)
    (hp : ∀ x y, p x = p y ↔ ∃ v ∈ Λ, x = y + v)
    (hf : InjOn p (frontier K)) : InjOn p K := by
  intro x hx y hy heq
  obtain ⟨v, hv, he⟩ := (hp x y).mp heq
  by_contra hneXY
  have hneV : v ≠ 0 := by
    intro h
    exact hneXY (by simpa [h] using he)
  let T := Homeomorph.addRight v
  have hfront : Disjoint (frontier K) (T '' frontier K) := by
    refine Set.disjoint_left.mpr ?_
    rintro a ha ⟨b, hb, hab⟩
    change b + v = a at hab
    have h₁ : p a = p b := (hp a b).mpr ⟨v, hv, hab.symm⟩
    have h₂ := hf ha hb h₁
    rw [h₂, add_eq_left] at hab
    exact hneV hab
  exact Set.disjoint_left.mp
    (disjoint_translate_of_disjoint_frontier hK hc hfc hne hneV hfront) hx
      ⟨y, hy, he.symm⟩

end TorusTwister

private lemma torusQuotient_smooth :
    ContMDiff Model3 Model3 ∞ torusQuotient.{u} := by
  intro z
  rw [contMDiffAt_iff_target]
  refine ⟨torusQuotient_covering.continuous.continuousAt, ?_⟩
  rw [contMDiffAt_iff_contDiffAt]
  let w := (torusQuotient_covering.surjective (torusQuotient z)).choose
  have hmem : torusQuotient z ∈ (torusChart.{u} w).source :=
    mem_chart_source E3 (torusQuotient z)
  obtain ⟨d, _, hd⟩ := torusChart_comp_eventuallyEq_add w z hmem
  change ContDiffAt ℝ ∞ (torusChart.{u} w ∘ torusQuotient) z
  exact (contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hd

private lemma torusLift_smooth
    {e : UnitSphere → Torus3.{u}} (he : ContMDiff (𝓡 2) Model3 ∞ e)
    (g : C(UnitSphere, E3)) (hg : torusQuotient ∘ g = e) :
    ContMDiff (𝓡 2) Model3 ∞ g := by
  intro x
  let w := (torusQuotient_covering.surjective (e x)).choose
  have hmem : torusQuotient (g x) ∈ (torusChart.{u} w).source := by
    change (torusQuotient ∘ g) x ∈ (chartAt E3 (e x)).source
    rw [hg]
    exact mem_chart_source E3 (e x)
  obtain ⟨d, _, hd⟩ := torusChart_comp_eventuallyEq_add w (g x) hmem
  have hlocal : (extChartAt Model3 (e x) ∘ e) =ᶠ[𝓝 x] fun y => g y + d := by
    filter_upwards [g.continuous.continuousAt hd] with y hy
    change torusChart w (e y) = g y + d
    rw [← hg]
    exact hy
  have hchart := (contMDiffAt_iff_target.mp (he x)).2
  have hadd : ContMDiff Model3 Model3 ∞ (fun y : E3 => y - d) :=
    (contDiff_id.sub contDiff_const).contMDiff
  refine ((hadd.contMDiffAt).comp x hchart).congr_of_eventuallyEq ?_
  filter_upwards [hlocal] with y hy
  change g y = (extChartAt Model3 (e x) ∘ e) y - d
  rw [hy, add_sub_cancel_right]

private def EuclideanSphereBoundsBall : Prop :=
  ∀ e : UnitSphere → E3, ContMDiff (𝓡 2) Model3 ∞ e →
    Topology.IsEmbedding e →
    (∀ x, Function.Injective (mfderiv (𝓡 2) Model3 e x)) →
    ∃ b : UnitBall → E3, Topology.IsEmbedding b ∧ frontier (range b) = range e ∧
      ∀ x : UnitSphere, b ⟨x.val, Metric.sphere_subset_closedBall x.property⟩ = e x

private theorem torus_irreducible_of_schoenflies (hS : EuclideanSphereBoundsBall) :
    Irreducible Torus3.{u} := by
  intro e heSmooth he heInjective
  obtain ⟨g, hg⟩ := TorusTwister.unitSphere_lift
    torusQuotient_covering.isCoveringMap torusQuotient_covering.surjective
    ⟨e, he.continuous⟩
  change (torusQuotient ∘ g) = e at hg
  have hgSmooth := torusLift_smooth heSmooth g hg
  have hgInjective : Function.Injective g := by
    intro x y hxy
    apply he.injective
    rw [← hg]
    exact congrArg torusQuotient hxy
  haveI : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  have hge := (g.continuous.isClosedEmbedding hgInjective).isEmbedding
  have hgd : ∀ x, Function.Injective (mfderiv (𝓡 2) Model3 g x) := by
    intro x v w hvw
    apply heInjective x
    rw [← hg, mfderiv_comp x
      ((torusQuotient_smooth (g x)).mdifferentiableAt (by simp))
      ((hgSmooth x).mdifferentiableAt (by simp))]
    exact congrArg (mfderiv Model3 Model3 torusQuotient (g x)) hvw
  obtain ⟨b, hb, hf, hbext⟩ := hS g hgSmooth hge hgd
  have hq : ∀ x y : E3, torusQuotient.{u} x = torusQuotient y ↔
      ∃ v ∈ torusLattice.toAddSubgroup, x = y + v := by
    intro x y
    rw [torusQuotient_covering.apply_eq_iff_mem_orbit]
    change (∃ v : torusLattice.toAddSubgroup, (v : E3) + y = x) ↔
      ∃ v ∈ torusLattice.toAddSubgroup, x = y + v
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, v.property, by rw [add_comm, hv]⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨⟨v, hv⟩, by rw [add_comm, ← h]⟩
  haveI : CompactSpace UnitBall :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E3) 1)
  have hconnB : ConnectedSpace UnitBall := isConnected_iff_connectedSpace.mp
    ((convex_closedBall (0 : E3) 1).isConnected ⟨0, by simp⟩)
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]
    simp [finrank_euclideanSpace_fin]
  have hconnS : ConnectedSpace UnitSphere := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hrank (0 : E3) (r := 1) zero_le_one)
  have hcompact : IsCompact (range b) := isCompact_range hb.continuous
  have hconnected : IsConnected (range b) := isConnected_range hb.continuous
  have hfc : IsConnected (frontier (range b)) := hf ▸ isConnected_range g.continuous
  have hfront : InjOn torusQuotient (frontier (range b)) := by
    rw [hf]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    have hxy : e x = e y := by
      rw [← hg]
      exact h
    rw [he.injective hxy]
  have hinj := TorusTwister.injOn_integerQuotient_of_injOn_frontier
    hcompact hconnected.isPreconnected hfc.isPreconnected hconnected.nonempty
    torusQuotient torusLattice.toAddSubgroup hq hfront
  have hinj' : Function.Injective (torusQuotient ∘ b) :=
    fun x y h => hb.injective (hinj (mem_range_self x) (mem_range_self y) h)
  refine ⟨torusQuotient ∘ b,
    ((torusQuotient_covering.continuous.comp hb.continuous).isClosedEmbedding hinj').isEmbedding,
    fun x => ?_⟩
  have heq := congr_fun hg x
  simpa [Function.comp_def, hbext x] using heq

private noncomputable def torusAxisVector : E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis 0

private noncomputable def torusAxisLift : ℝ →+ E3 where
  toFun r := r • torusAxisVector
  map_zero' := zero_smul _ _
  map_add' r s := add_smul _ _ _

private noncomputable def torusAxisHom : AngularCircle →+ Torus3.{u} := by
  refine QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ))
    (torusQuotient.comp torusAxisLift) ?_
  intro r hr
  obtain ⟨n, rfl⟩ := (AddSubgroup.mem_zmultiples_iff.mp hr)
  change torusQuotient (torusAxisLift (n • (1 : ℝ))) = 0
  rw [map_zsmul, map_zsmul]
  have hunit : torusAxisLift 1 ∈ torusLattice := by
    change (1 : ℝ) • torusAxisVector ∈ torusLattice
    rw [one_smul]
    exact Submodule.subset_span (mem_range_self (0 : Fin 3))
  rw [torusQuotient_eq_zero hunit, zsmul_zero]

private noncomputable def torusAxis : C(AngularCircle, Torus3.{u}) where
  toFun := torusAxisHom
  continuous_toFun := by
    apply (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).continuous_iff.mpr
    change Continuous (fun r : ℝ => torusQuotient (r • torusAxisVector))
    exact torusQuotient_covering.continuous.comp
      (continuous_id.smul continuous_const)

private lemma angularCircle_no_section (v : C(AngularCircle, ℝ))
    (hv : ∀ t, (v t : AngularCircle) = t) : False := by
  let q : ℝ →+ AngularCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have hq : IsCoveringMap q := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hcont : Continuous q := AddCircle.continuous_mk' (1 : ℝ)
  have hlift (t : AngularCircle) : q (v t) = t := hv t
  have he : (q ∘ fun t => v (q t)) = (q ∘ fun t => t + v (q 0)) := by
    funext t
    change q (v (q t)) = q (t + v (q 0))
    simp only [map_add, hlift, map_zero, add_zero]
  have hl := hq.eq_of_comp_eq (v.continuous.comp hcont)
    (continuous_id.add continuous_const) he 0 (zero_add _).symm
  have h1 : q 1 = q 0 := by
    rw [map_zero]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨1, one_zsmul _⟩
  have h := congr_fun hl 1
  change v (q 1) = 1 + v (q 0) at h
  rw [h1] at h
  linarith

private lemma no_lift_of_section {M : Type*} [TopologicalSpace M]
    (f : C(M, AngularCircle)) (s : C(AngularCircle, M))
    (hs : ∀ t, f (s t) = t) :
    ¬ ∃ u : C(M, ℝ), ∀ x, (u x : AngularCircle) = f x := by
  rintro ⟨u, hu⟩
  exact angularCircle_no_section (u.comp s) (fun t => (hu (s t)).trans (hs t))

private lemma exists_min_regular_value {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    (f : C(M, AngularCircle)) (hex : ∃ θ, IsRegularValue f θ) :
    ∃ θ, IsRegularValue f θ ∧
      ∀ φ, IsRegularValue f φ → totalGenus (Fiber f θ) ≤ totalGenus (Fiber f φ) := by
  classical
  let P (n : ℕ) := ∃ θ, IsRegularValue f θ ∧ totalGenus (Fiber f θ) = n
  have hP : ∃ n, P n := by
    obtain ⟨θ, hθ⟩ := hex
    exact ⟨_, θ, hθ, rfl⟩
  obtain ⟨θ, hθ, hgenus⟩ := Nat.find_spec hP
  refine ⟨θ, hθ, fun φ hφ => ?_⟩
  rw [hgenus]
  exact Nat.find_min' hP (show P (totalGenus (Fiber f φ)) from ⟨φ, hφ, rfl⟩)

private lemma exists_centered_angular_lift (θ : AngularCircle) :
    ∃ c : ℝ, |c| ≤ 1 / 2 ∧ (c : AngularCircle) = θ := by
  let q : ℝ →+ AngularCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  obtain ⟨r, hr⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective θ
  let k : ℤ := ⌊r + 1 / 2⌋
  refine ⟨r - k, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · dsimp [k]
    linarith [Int.floor_le (r + 1 / 2)]
  · dsimp [k]
    linarith [Int.lt_floor_add_one (r + 1 / 2)]
  · have hk : q (k : ℝ) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    have hr' : q r = θ := hr
    change q (r - k) = θ
    rw [map_sub, hr', hk, sub_zero]

open OMA.S_mo_485642
open Set unitInterval CategoryTheory

namespace TorusTwister

private theorem path_homotopic_of_map_homotopic
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) {x y : X} (p q : Path x y)
    (hinj : Function.Injective (FundamentalGroup.map i x))
    (h : (p.map i.continuous).Homotopic (q.map i.continuous)) : p.Homotopic q := by
  let a : FundamentalGroupoid X := ⟨x⟩
  let b : FundamentalGroupoid X := ⟨y⟩
  let P : a ⟶ b := ⟦p⟧
  let Q : a ⟶ b := ⟦q⟧
  let F := FundamentalGroupoid.map i
  have he : F.map P = F.map Q := Quotient.sound h
  have he' : FundamentalGroup.map i x (P ≫ inv Q) =
      FundamentalGroup.map i x (Q ≫ inv Q) := by
    change F.map (P ≫ inv Q) = F.map (Q ≫ inv Q)
    rw [Functor.map_comp, Functor.map_comp, he]
  exact Quotient.exact ((cancel_mono (inv Q)).mp (hinj he'))

private theorem real_lift_end_eq_of_path_homotopic
    {x y : AngularCircle} {p q : Path x y} (hpq : p.Homotopic q)
    (P Q : C(I, ℝ)) (hP : ∀ t, (P t : AngularCircle) = p t)
    (hQ : ∀ t, (Q t : AngularCircle) = q t) (h0 : P 0 = Q 0) : P 1 = Q 1 := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hP0 : p 0 = (P 0 : AngularCircle) := (hP 0).symm
  have hQ0 : q 0 = (P 0 : AngularCircle) := by rw [h0, hQ]
  have hP' := (cov.eq_liftPath_iff' hP0).mpr ⟨funext hP, rfl⟩
  have hQ' := (cov.eq_liftPath_iff' hQ0).mpr ⟨funext hQ, h0.symm⟩
  rw [hP', hQ']
  exact cov.liftPath_apply_one_eq_of_homotopicRel hpq _ hP0 hQ0

private theorem not_injective_of_detected_paths
    {X E Y : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    [SimplyConnectedSpace E] (i : C(X, Y)) (j : C(E, Y)) (d : C(X, AngularCircle))
    {x y : X} {a b : E} (p q : Path x y) (p' q' : Path a b)
    (hp : ∀ t, j (p' t) = i (p t)) (hq : ∀ t, j (q' t) = i (q t))
    (P Q : C(I, ℝ)) (hP : ∀ t, (P t : AngularCircle) = d (p t))
    (hQ : ∀ t, (Q t : AngularCircle) = d (q t)) (hstart : P 0 = Q 0)
    (hend : P 1 ≠ Q 1) : ¬ Function.Injective (FundamentalGroup.map i x) := by
  intro hinj
  have hp' : ((p'.map j.continuous : Path (j a) (j b)) : C(I, Y)) =
      (p.map i.continuous : C(I, Y)) := ContinuousMap.ext hp
  have hq' : ((q'.map j.continuous : Path (j a) (j b)) : C(I, Y)) =
      (q.map i.continuous : C(I, Y)) := ContinuousMap.ext hq
  have he : (p.map i.continuous).Homotopic (q.map i.continuous) := by
    change (p.map i.continuous : C(I, Y)).HomotopicRel (q.map i.continuous) {0, 1}
    rw [← hp', ← hq']
    exact (SimplyConnectedSpace.paths_homotopic p' q').map j
  exact hend (real_lift_end_eq_of_path_homotopic
    ((path_homotopic_of_map_homotopic i p q hinj he).map d) P Q hP hQ hstart)

private theorem extend_circle_from_cut
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [Nonempty Y]
    {j : Y → X} (hj : Topology.IsOpenEmbedding j) (d : C(Y, AngularCircle))
    (K : Set Y) (hK : IsCompact K) (hzero : ∀ y ∈ K, y ∉ interior K → d y = 0) :
    ∃ D : C(X, AngularCircle), (∀ y ∈ K, D (j y) = d y) ∧
      ∀ x ∉ j '' K, D x = 0 := by
  classical
  let S := j '' K
  let f : X → AngularCircle := d ∘ Function.invFun j
  let D : X → AngularCircle := S.piecewise f (fun _ => 0)
  have hS : IsClosed S := (hK.image hj.continuous).isClosed
  have hfj (y : Y) : f (j y) = d y := by
    change d (Function.invFun j (j y)) = d y
    rw [Function.leftInverse_invFun hj.injective y]
  have hf : ContinuousOn f S := by
    apply (hj.isEmbedding.isInducing.continuousOn_image_iff).2
    exact d.continuous.continuousOn.congr (fun y _ => hfj y)
  have hfr (x : X) (hx : x ∈ frontier S) : f x = 0 := by
    rw [frontier, hS.closure_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx.1
    rw [hfj]
    apply hzero y hy
    intro hi
    apply hx.2
    apply mem_interior_iff_mem_nhds.2
    refine Filter.mem_of_superset ((hj.isOpenMap (interior K) isOpen_interior).mem_nhds ?_) ?_
    · exact ⟨y, hi, rfl⟩
    · exact image_mono interior_subset
  have hD : Continuous D := by
    rw [← continuousOn_univ]
    apply ContinuousOn.piecewise
    · exact fun x hx => hfr x hx.2
    · rw [hS.closure_eq, univ_inter]
      exact hf
    · exact continuousOn_const
  refine ⟨⟨D, hD⟩, ?_, ?_⟩
  · intro y hy
    change S.piecewise f (fun _ => 0) (j y) = d y
    rw [piecewise_eq_of_mem S _ _ (mem_image_of_mem j hy), hfj]
  · intro x hx
    change S.piecewise f (fun _ => 0) x = 0
    exact piecewise_eq_of_notMem S _ _ hx

private abbrev LiftLevel {E : Type*} (D : Set E) (u : E → ℝ) (c : ℝ) :=
  {z : E // z ∈ D ∧ u z = c}

private def liftLevelToFiber {E X : Type*} [TopologicalSpace X]
    {D : Set E} {u : E → ℝ} {j : E → X} {f : C(X, AngularCircle)} {c : ℝ}
    (hf : ∀ z ∈ D, f (j z) = (u z : AngularCircle)) :
    LiftLevel D u c → Fiber f (c : AngularCircle) := fun z =>
  ⟨j z.1, (hf z.1 z.2.1).trans (congrArg _ z.2.2)⟩

private theorem isOpenEmbedding_liftLevelToFiber
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {D : Set E} {u : C(E, ℝ)} {j : C(E, X)} {f : C(X, AngularCircle)} {c : ℝ}
    (hj : Topology.IsOpenEmbedding (D.domRestrict j))
    (hf : ∀ z ∈ D, f (j z) = (u z : AngularCircle)) :
    Topology.IsOpenEmbedding (liftLevelToFiber hf : LiftLevel D u c → _) := by
  let k : LiftLevel D u c → D := fun z => ⟨z.1, z.2.1⟩
  have hk : Topology.IsEmbedding k :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp
      (Topology.IsEmbedding.subtypeVal (p := fun z => z ∈ D ∧ u z = c))
  have he : Topology.IsEmbedding (liftLevelToFiber hf : LiftLevel D u c → _) :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp (hj.isEmbedding.comp hk)
  refine ⟨he, ?_⟩
  let cov := (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph
  let J := (cov.localInverseAt c).target
  have hJ : IsOpen J := (cov.localInverseAt c).open_target
  have hcJ : c ∈ J := cov.self_mem_localInverseAt_target
  let W : Set D := (fun z : D => u z.1) ⁻¹' J
  have hW : IsOpen W := hJ.preimage (u.continuous.comp continuous_subtype_val)
  have hR : range (liftLevelToFiber hf : LiftLevel D u c → _) =
      Subtype.val ⁻¹' ((D.domRestrict j) '' W) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨k z, show u z.1 ∈ J from z.2.2.symm ▸ hcJ, rfl⟩
    · rintro ⟨z, hz, heq⟩
      have hphase : (u z.1 : AngularCircle) = (c : AngularCircle) := by
        rw [← hf z.1 z.2]
        exact (congrArg f heq).trans x.2
      have huc : u z.1 = c := cov.injOn_localInverseAt_target hz hcJ hphase
      exact ⟨⟨z.1, z.2, huc⟩, Subtype.ext heq⟩
  rw [hR]
  exact (hj.isOpenMap W hW).preimage continuous_subtype_val

end TorusTwister


open Set

namespace TorusTwister

private abbrev BoxCoords := ℝ × ℝ × ℝ

private noncomputable def innerProfile (h : ℝ → ℝ) (z : BoxCoords) : ℝ :=
  z.1 + (h z.1 + 2 * (z.2.1 ^ 2 - z.2.2 ^ 2)) /
    Real.sqrt (1 + z.2.1 ^ 2 + z.2.2 ^ 2)

private theorem profile_lt_on_box_boundary (h : ℝ → ℝ) (c t x y : ℝ)
    (hc : -(1 / 2) ≤ c) (hlo : -2 ≤ t) (hhi : t ≤ 1 / 2)
    (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 2)
    (hbound : h t ≤ 4) (hstart : h (-2) = 0) (hend : h (1 / 2) = -(15 / 8))
    (hedge : t = -2 ∨ t = 1 / 2 ∨ |y| = 2) : innerProfile h (t, x, y) < c := by
  have hx2 : x ^ 2 ≤ 1 / 16 := by
    have h := mul_self_le_mul_self (abs_nonneg x) hx
    rwa [← sq, sq_abs, ← sq, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at h
  have hy2 : y ^ 2 ≤ 4 := by
    have h := mul_self_le_mul_self (abs_nonneg y) hy
    rwa [← sq, sq_abs, ← sq, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  let w := Real.sqrt (1 + x ^ 2 + y ^ 2)
  have hw : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hw2 : w ^ 2 = 1 + x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hw₁ : 1 ≤ w := by nlinarith only [hw2, sq_nonneg x, sq_nonneg y, hw, sq_nonneg (w - 1)]
  have hw₃ : w < 5 / 2 := by nlinarith only [hw2, hx2, hy2, hw, sq_nonneg (w - 5 / 2)]
  change t + (h t + 2 * (x ^ 2 - y ^ 2)) / w < c
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ hw]
  rcases hedge with ht | ht | hyedge
  · rw [ht, hstart]
    have hb := mul_le_mul_of_nonneg_left hw₁ (show 0 ≤ c - (-2) by linarith)
    nlinarith only [hb, hc, hx2, sq_nonneg y]
  · rw [ht, hend]
    have hneg : -(1 : ℝ) ≤ c - 1 / 2 := by linarith
    have hb := mul_le_mul_of_nonneg_right hneg hw.le
    have hwy : w ≤ 5 / 4 + y ^ 2 := by
      nlinarith only [hw2, hx2, sq_nonneg y, sq_nonneg (w - 1)]
    linarith only [hx2, hwy, hb, sq_nonneg y]
  · have hyedge2 : y ^ 2 = 4 := by rw [← sq_abs, hyedge]; norm_num
    have hb := mul_le_mul_of_nonneg_right (show -(1 : ℝ) ≤ c - t by linarith) hw.le
    linarith only [hbound, hx2, hyedge2, hw₃, hb]

private noncomputable def profileRoot (h : ℝ → ℝ) (c t : ℝ) : ℝ :=
  ((c - t) + Real.sqrt ((c - t) ^ 2 + 8 * (2 - h t))) / 4

private noncomputable def profileRadius (h : ℝ → ℝ) (c t : ℝ) : ℝ :=
  Real.sqrt (profileRoot h c t ^ 2 - 1)

private theorem continuous_profileRadius {h : ℝ → ℝ} (hh : Continuous h) (c : ℝ) :
    Continuous (profileRadius h c) := by
  unfold profileRadius profileRoot
  fun_prop

private theorem profile_radius_spec (h : ℝ → ℝ) (c t : ℝ)
    (hlo : -4 ≤ h t) (hhi : h t ≤ 1) (hd : c - t ≤ 3 / 4)
    (hle : t + h t ≤ c) :
    profileRadius h c t < 2 ∧ innerProfile h (t, profileRadius h c t, 0) = c ∧
      innerProfile h (t, -profileRadius h c t, 0) = c ∧
      (t + h t = c → profileRadius h c t = 0) ∧
      (t = 1 / 2 → h t = -(15 / 8) → -1 ≤ c - t → 1 / 4 < profileRadius h c t) := by
  let d := c - t
  let w := profileRoot h c t
  have hrad : 0 ≤ d ^ 2 + 8 * (2 - h t) := by nlinarith [sq_nonneg d]
  have hwD : 4 * w - d = Real.sqrt (d ^ 2 + 8 * (2 - h t)) := by
    unfold w profileRoot d
    ring
  have hwpos : 0 < w := by
    have hs : |d| < Real.sqrt (d ^ 2 + 8 * (2 - h t)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_abs_le d]
  have hquad : 2 * w ^ 2 - d * w + h t - 2 = 0 := by
    have h := Real.sq_sqrt hrad
    rw [← hwD] at h
    nlinarith only [h]
  have hfact (v : ℝ) : (w - v) * (2 * (w + v) - d) = -(2 * v ^ 2 - d * v + h t - 2) := by
    linear_combination hquad
  have hw1 : 1 ≤ w := by
    have hpos : 0 < 2 * (w + 1) - d := by linarith
    have h := hfact 1
    have hz : 0 ≤ (w - 1) * (2 * (w + 1) - d) := by linarith
    linarith [(mul_nonneg_iff_of_pos_right hpos).mp hz]
  have hw2 : w < 2 := by
    have hpos : 0 < 2 * (w + 2) - d := by linarith
    have h := hfact 2
    have hz : (w - 2) * (2 * (w + 2) - d) < 0 := by linarith
    by_contra! h'
    exact hz.not_ge (mul_nonneg (sub_nonneg.mpr h') hpos.le)
  let r := profileRadius h c t
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = w ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hnorm : Real.sqrt (1 + r ^ 2 + 0 ^ 2) = w := by
    rw [hr2, show (1 + (w ^ 2 - 1) + 0 ^ 2 : ℝ) = w ^ 2 by ring, Real.sqrt_sq hwpos.le]
  have heq : innerProfile h (t, r, 0) = c := by
    change t + (h t + 2 * (r ^ 2 - 0 ^ 2)) / Real.sqrt (1 + r ^ 2 + 0 ^ 2) = c
    rw [hnorm]
    have hv : (h t + 2 * (r ^ 2 - 0 ^ 2)) / w = d :=
      (div_eq_iff hwpos.ne').2 (by nlinarith only [hr2, hquad])
    rw [hv]
    dsimp [d]
    ring
  refine ⟨?_, heq, ?_, ?_, ?_⟩
  · nlinarith only [hr2, hr, hw1, hw2, sq_nonneg (r - 2), sq_nonneg (w - 2)]
  · simpa only [innerProfile, neg_sq] using heq
  · intro hzero
    have h := hfact 1
    have hpos : 0 < 2 * (w + 1) - d := by linarith
    have hz : (w - 1) * (2 * (w + 1) - d) = 0 := by linarith
    have hw' : w = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hpos.ne')
    change Real.sqrt (w ^ 2 - 1) = 0
    rw [hw']
    norm_num
  · intro _ ht hlo
    have hpos : 0 < 2 * (w + 9 / 8) - d := by linarith
    have h := hfact (9 / 8)
    have hz : 0 < (w - 9 / 8) * (2 * (w + 9 / 8) - d) := by linarith
    have hw' := (mul_pos_iff_of_pos_right hpos).mp hz
    nlinarith only [hw', hr, hr2, sq_nonneg (w - 9 / 8), sq_nonneg (r - 1 / 4)]

private theorem sublevel_interval_between_roots (u : C(ℝ, ℝ)) (c l b r : ℝ)
    (hlb : l ≤ b) (hbr : b ≤ r) (hl : c < u l) (hb : u b < c) (hr : c < u r) :
    ∃ m ∈ Ico l b, ∃ n ∈ Ioc b r,
      u m = c ∧ u n = c ∧ ∀ t ∈ Icc m n, u t ≤ c := by
  let L := Icc l b ∩ u ⁻¹' {c}
  let R := Icc b r ∩ u ⁻¹' {c}
  have hc : IsClosed (u ⁻¹' {c}) := isClosed_singleton.preimage u.continuous
  obtain ⟨m, hm⟩ := (isCompact_Icc.inter_right hc : IsCompact L).exists_isGreatest (by
    obtain ⟨t, ht, htc⟩ := intermediate_value_Icc' hlb u.continuous.continuousOn ⟨hb.le, hl.le⟩
    exact ⟨t, ht, htc⟩)
  obtain ⟨n, hn⟩ := (isCompact_Icc.inter_right hc : IsCompact R).exists_isLeast (by
    obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hbr u.continuous.continuousOn ⟨hb.le, hr.le⟩
    exact ⟨t, ht, htc⟩)
  have hm' : u m = c := hm.1.2
  have hn' : u n = c := hn.1.2
  have hmb : m < b := lt_of_le_of_ne hm.1.1.2 (fun e => hb.ne (e ▸ hm'))
  have hbn : b < n := lt_of_le_of_ne hn.1.1.1 (fun e => hb.ne (e.symm ▸ hn'))
  refine ⟨m, ⟨hm.1.1.1, hmb⟩, n, ⟨hbn, hn.1.1.2⟩, hm', hn', ?_⟩
  intro t ht
  by_contra! htc
  rcases le_or_gt t b with htb | hbt
  · obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc' htb u.continuous.continuousOn
      ⟨hb.le, htc.le⟩
    have hs' := hm.2 (show s ∈ L from ⟨⟨hm.1.1.1.trans (ht.1.trans hs.1), hs.2⟩, hsc⟩)
    have he := le_antisymm (hs'.trans ht.1) hs.1
    exact htc.ne ((he ▸ hsc : u t = c).symm)
  · obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc hbt.le u.continuous.continuousOn
      ⟨hb.le, htc.le⟩
    have hs' := hn.2 (show s ∈ R from ⟨⟨hs.1, hs.2.trans (ht.2.trans hn.1.1.2)⟩, hsc⟩)
    have he := le_antisymm hs.2 (ht.2.trans hs')
    exact htc.ne ((he ▸ hsc : u t = c).symm)

end TorusTwister


open OMA.S_mo_485642
open Set unitInterval

namespace TorusTwister

private def fiberCore : Set BoxCoords :=
  Icc (-2) 2 ×ˢ (Icc (-2) 2 ×ˢ Icc (-2) 2)

private def fiberWindow : Set BoxCoords :=
  Icc (-2) (1 / 2) ×ˢ (Icc (-(1 / 4)) (1 / 4) ×ˢ Icc (-2) 2)

private theorem fiberWindow_subset_core : fiberWindow ⊆ fiberCore := by
  rintro ⟨t, x, y⟩ ⟨ht, hx, hy⟩
  exact ⟨⟨ht.1, ht.2.trans (by norm_num)⟩,
    ⟨(by norm_num : (-2 : ℝ) ≤ -(1 / 4)).trans hx.1, hx.2.trans (by norm_num)⟩, hy⟩

private noncomputable def windowRamp (x : ℝ) : ℝ := min 1 (max 0 (2 * x + 1 / 2))

private theorem continuous_windowRamp : Continuous windowRamp := by
  unfold windowRamp
  fun_prop

private theorem windowRamp_eq_zero {x : ℝ} (hx : x ≤ -(1 / 4)) : windowRamp x = 0 := by
  unfold windowRamp
  rw [max_eq_left (by linarith), min_eq_right (by norm_num)]

private theorem windowRamp_eq_one {x : ℝ} (hx : 1 / 4 ≤ x) : windowRamp x = 1 := by
  unfold windowRamp
  exact min_eq_left ((show (1 : ℝ) ≤ 2 * x + 1 / 2 by linarith).trans (le_max_right _ _))

private theorem angular_windowRamp_eq_zero {x : ℝ} (hx : 1 / 4 ≤ |x|) :
    (windowRamp x : AngularCircle) = 0 := by
  rcases le_or_gt 0 x with hx₀ | hx₀
  · rw [abs_of_nonneg hx₀] at hx
    rw [windowRamp_eq_one hx]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨1, by norm_num⟩
  · rw [abs_of_neg hx₀] at hx
    rw [windowRamp_eq_zero (by linarith)]
    rfl

private theorem exists_window_detector
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {D : Set BoxCoords} {u : C(BoxCoords, ℝ)} {j : C(BoxCoords, X)}
    {f : C(X, AngularCircle)} {c : ℝ} {h : ℝ → ℝ}
    (hj : Topology.IsOpenEmbedding (D.domRestrict j))
    (hf : ∀ z ∈ D, f (j z) = (u z : AngularCircle))
    (hcore : fiberCore ⊆ D) (hu : EqOn u (innerProfile h) fiberCore)
    (hc : -(1 / 2) ≤ c) (hbound : ∀ t ∈ Icc (-2) 2, h t ≤ 4)
    (hstart : h (-2) = 0) (hmid : h (1 / 2) = -(15 / 8))
    [Nonempty (LiftLevel D u c)] :
    ∃ d : C(Fiber f (c : AngularCircle), AngularCircle),
      (∀ z : LiftLevel D u c, z.1 ∈ fiberWindow →
        d (liftLevelToFiber hf z) = (windowRamp z.1.2.1 : AngularCircle)) ∧
      (∀ z : LiftLevel D u c, z.1 ∉ fiberWindow → d (liftLevelToFiber hf z) = 0) := by
  let K : Set (LiftLevel D u c) := Subtype.val ⁻¹' fiberWindow
  let e := liftLevelToFiber (c := c) hf
  have he := isOpenEmbedding_liftLevelToFiber (c := c) hj hf
  let d₀ : C(LiftLevel D u c, AngularCircle) :=
    ⟨fun z => (windowRamp z.1.2.1 : AngularCircle),
      (AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_windowRamp.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))⟩
  have hK : IsCompact K := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.2
    have hKW : Subtype.val '' K = fiberWindow ∩ u ⁻¹' {c} := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hp, p.2.2⟩
      · rintro ⟨hz, hzu⟩
        exact ⟨⟨z, hcore (fiberWindow_subset_core hz), hzu⟩, hz, rfl⟩
    rw [hKW]
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_singleton.preimage u.continuous)
  have hzero (z : LiftLevel D u c) (hz : z ∈ K) (hzi : z ∉ interior K) : d₀ z = 0 := by
    rcases z with ⟨⟨t, x, y⟩, hzD, hzc⟩
    obtain ⟨ht, hx, hy⟩ := (show (t, x, y) ∈ fiberWindow from hz)
    have hxt : |x| ≤ 1 / 4 := abs_le.mpr ⟨hx.1, hx.2⟩
    have hyt : |y| ≤ 2 := abs_le.mpr ⟨hy.1, hy.2⟩
    have htcore : t ∈ Icc (-2) 2 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have hnot : ¬ (t = -2 ∨ t = 1 / 2 ∨ |y| = 2) := by
      intro hb
      have hh := profile_lt_on_box_boundary h c t x y hc ht.1 ht.2 hxt hyt
        (hbound t htcore) hstart hmid hb
      rw [← hu (fiberWindow_subset_core hz), hzc] at hh
      exact lt_irrefl _ hh
    apply angular_windowRamp_eq_zero
    by_contra! hxs
    have hys : |y| < 2 := lt_of_le_of_ne hyt (fun hy' => hnot (Or.inr (Or.inr hy')))
    apply hzi
    apply mem_interior_iff_mem_nhds.2
    let V : Set BoxCoords := Ioo (-2) (1 / 2) ×ˢ (Ioo (-(1 / 4)) (1 / 4) ×ˢ Ioo (-2) 2)
    have hV : IsOpen V := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hzV : (t, x, y) ∈ V :=
      ⟨⟨lt_of_le_of_ne ht.1 (fun e => hnot (Or.inl e.symm)),
          lt_of_le_of_ne ht.2 (fun e => hnot (Or.inr (Or.inl e)))⟩,
        abs_lt.mp hxs, abs_lt.mp hys⟩
    exact Filter.mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hzV)
      (preimage_mono (prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
  obtain ⟨detector, hd₁, hd₂⟩ := extend_circle_from_cut he d₀ K hK hzero
  refine ⟨detector, fun z hz => hd₁ z hz, fun z hz => hd₂ (e z) ?_⟩
  rintro ⟨z', hz', heq⟩
  exact hz (he.injective heq ▸ hz')

private theorem not_injective_of_innerProfile
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {D : Set BoxCoords} {u : C(BoxCoords, ℝ)} {j : C(BoxCoords, X)}
    {f : C(X, AngularCircle)} {c : ℝ} (h : C(ℝ, ℝ))
    (hj : Topology.IsOpenEmbedding (D.domRestrict j))
    (hf : ∀ z ∈ D, f (j z) = (u z : AngularCircle))
    (hcore : fiberCore ⊆ D) (hu : EqOn u (innerProfile h) fiberCore)
    (hc : |c| ≤ 1 / 2) (hbound : ∀ t ∈ Icc (-2) 2, |h t| ≤ 4)
    (hsmall : ∀ t ∈ Icc (-(1 / 4)) 2, h t ≤ 1)
    (hstart : h (-2) = 0) (hleft : h (-(1 / 4)) = 63 / 64)
    (hmid : h (1 / 2) = -(15 / 8)) (hright : h 2 = 0) :
    ∃ x : Fiber f (c : AngularCircle), ¬ Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Fiber f (c : AngularCircle), X)) x) := by
  classical
  have hc₁ := (abs_le.mp hc).1
  have hc₂ := (abs_le.mp hc).2
  let a : C(ℝ, ℝ) := ⟨fun t => t + h t, continuous_id.add h.continuous⟩
  obtain ⟨m, hm, n, hn, hmc, hnc, hmn⟩ := sublevel_interval_between_roots a c
    (-(1 / 4)) (1 / 2) 2 (by norm_num) (by norm_num)
    (by change c < -(1 / 4) + h (-(1 / 4)); linarith)
    (by change 1 / 2 + h (1 / 2) < c; linarith)
    (by change c < 2 + h 2; linarith)
  let T (τ : I) : ℝ := m + (n - m) * (τ : ℝ)
  have hT : Continuous T := by unfold T; fun_prop
  have hTmn (τ : I) : T τ ∈ Icc m n := by
    have hmn' : 0 ≤ n - m := by linarith [hm.2, hn.1]
    have h₀ := mul_nonneg hmn' τ.2.1
    have h₁ := mul_le_mul_of_nonneg_left τ.2.2 hmn'
    change m ≤ T τ ∧ T τ ≤ n
    constructor <;> linarith [show T τ = m + (n - m) * (τ : ℝ) from rfl]
  let ρ := profileRadius h c
  have hρ : Continuous ρ := continuous_profileRadius h.continuous c
  have hspec (t : ℝ) (ht : t ∈ Icc m n) :=
    profile_radius_spec h c t
      ((abs_le.mp (hbound t ⟨by linarith [hm.1, ht.1], ht.2.trans hn.2⟩)).1)
      (hsmall t ⟨hm.1.trans ht.1, ht.2.trans hn.2⟩)
      (by linarith [hm.1, ht.1]) (hmn t ht)
  have hρmid : 1 / 4 < ρ (1 / 2) :=
    (hspec (1 / 2) ⟨hm.2.le, hn.1.le⟩).2.2.2.2 rfl hmid (by linarith)
  have hρm : ρ m = 0 := (hspec m ⟨le_rfl, hm.2.le.trans hn.1.le⟩).2.2.2.1 hmc
  have hρn : ρ n = 0 := (hspec n ⟨hm.2.le.trans hn.1.le, le_rfl⟩).2.2.2.1 hnc
  let A (s : ℝ) (τ : I) : BoxCoords := (T τ, s * ρ (T τ), 0)
  have hA (s : ℝ) : Continuous (A s) :=
    hT.prodMk ((continuous_const.mul (hρ.comp hT)).prodMk continuous_const)
  have hA0 (s : ℝ) : A s 0 = (m, 0, 0) := by simp [A, T, hρm]
  have hA1 (s : ℝ) : A s 1 = (n, 0, 0) := by
    have h : T 1 = n := by simp [T]
    simp [A, h, hρn]
  have hAc (s : ℝ) (hs : s = 1 ∨ s = -1) (τ : I) :
      A s τ ∈ fiberCore ∧ u (A s τ) = c := by
    have ht := hTmn τ
    have hsp := hspec (T τ) ht
    have hρ₀ : 0 ≤ ρ (T τ) := Real.sqrt_nonneg _
    have hprod : |s * ρ (T τ)| = ρ (T τ) := by
      rcases hs with rfl | rfl <;> simp [abs_mul, abs_of_nonneg hρ₀]
    have hmem : A s τ ∈ fiberCore := by
      refine ⟨⟨by linarith [hm.1, ht.1], ht.2.trans hn.2⟩, ?_, ?_⟩
      · exact abs_le.mp (by rw [hprod]; exact hsp.1.le)
      · norm_num
    refine ⟨hmem, (hu hmem).trans ?_⟩
    rcases hs with rfl | rfl
    · simpa only [A, one_mul] using hsp.2.1
    · simpa only [A, neg_one_mul] using hsp.2.2.1
  let Z (s : ℝ) (hs : s = 1 ∨ s = -1) (τ : I) : LiftLevel D u c :=
    ⟨A s τ, hcore (hAc s hs τ).1, (hAc s hs τ).2⟩
  let zp := Z 1 (Or.inl rfl)
  letI : Nonempty (LiftLevel D u c) := ⟨zp 0⟩
  obtain ⟨d, hd₁, hd₂⟩ := exists_window_detector hj hf hcore hu hc₁
    (fun t ht => (abs_le.mp (hbound t ht)).2) hstart hmid
  let i : C(Fiber f (c : AngularCircle), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let e := liftLevelToFiber (c := c) hf
  have he := (isOpenEmbedding_liftLevelToFiber (c := c) hj hf).continuous
  let x := e (zp 0)
  let y := e (zp 1)
  let γ (s : ℝ) (hs : s = 1 ∨ s = -1) : Path x y :=
    { toContinuousMap := ⟨fun τ => e (Z s hs τ), he.comp ((hA s).subtype_mk _)⟩
      source' := congrArg e (Subtype.ext ((hA0 s).trans (hA0 1).symm))
      target' := congrArg e (Subtype.ext ((hA1 s).trans (hA1 1).symm)) }
  let γ' (s : ℝ) : Path (m, (0 : ℝ), (0 : ℝ)) (n, 0, 0) := ⟨⟨A s, hA s⟩, hA0 s, hA1 s⟩
  have hramp (s : ℝ) (hs : s = 1 ∨ s = -1) : (windowRamp s : AngularCircle) = 0 := by
    apply angular_windowRamp_eq_zero
    rcases hs with rfl | rfl <;> norm_num
  have hrampmid (s : ℝ) (hs : s = 1 ∨ s = -1) :
      windowRamp (s * ρ (1 / 2)) = windowRamp s := by
    rcases hs with rfl | rfl
    · simp only [one_mul]
      rw [windowRamp_eq_one hρmid.le, windowRamp_eq_one (by norm_num : (1 / 4 : ℝ) ≤ 1)]
    · simp only [neg_one_mul]
      rw [windowRamp_eq_zero (by linarith), windowRamp_eq_zero (by norm_num : (-1 : ℝ) ≤ -(1 / 4))]
  let L (s : ℝ) (hs : s = 1 ∨ s = -1) : C(I, ℝ) :=
    ⟨fun τ => if T τ ≤ 1 / 2 then windowRamp (A s τ).2.1 else windowRamp s, by
      apply Continuous.if_le
        (continuous_windowRamp.comp (continuous_fst.comp (continuous_snd.comp (hA s))))
        continuous_const hT continuous_const
      intro τ ht
      simpa [A, ht] using hrampmid s hs⟩
  have hL (s : ℝ) (hs : s = 1 ∨ s = -1) (τ : I) :
      (L s hs τ : AngularCircle) = d (γ s hs τ) := by
    change (↑(if T τ ≤ 1 / 2 then windowRamp (A s τ).2.1 else windowRamp s) : AngularCircle) =
      d (e (Z s hs τ))
    by_cases ht : T τ ≤ 1 / 2
    · rw [if_pos ht]
      by_cases hx : |(A s τ).2.1| ≤ 1 / 4
      · have hlo : (-2 : ℝ) ≤ T τ := (by norm_num : (-2 : ℝ) ≤ -(1 / 4)).trans
          (hm.1.trans (hTmn τ).1)
        have hw : A s τ ∈ fiberWindow :=
          ⟨⟨hlo, ht⟩, abs_le.mp hx, by norm_num [A, Set.mem_Icc]⟩
        exact (hd₁ (Z s hs τ) hw).symm
      · rw [hd₂ (Z s hs τ) (fun hz => hx (abs_le.mpr hz.2.1))]
        exact angular_windowRamp_eq_zero (le_of_not_ge hx)
    · rw [if_neg ht, hd₂ (Z s hs τ) (fun hz => ht hz.1.2)]
      exact hramp s hs
  have hL0 (s : ℝ) (hs : s = 1 ∨ s = -1) : L s hs 0 = windowRamp 0 := by
    change (if T 0 ≤ 1 / 2 then windowRamp (A s 0).2.1 else windowRamp s) = _
    have h : T 0 ≤ 1 / 2 := by simpa [T] using hm.2.le
    rw [if_pos h, hA0]
  have hL1 (s : ℝ) (hs : s = 1 ∨ s = -1) : L s hs 1 = windowRamp s := by
    change (if T 1 ≤ 1 / 2 then windowRamp (A s 1).2.1 else windowRamp s) = _
    have h : ¬ T 1 ≤ 1 / 2 := by simpa [T] using not_le.mpr hn.1
    rw [if_neg h]
  refine ⟨x, not_injective_of_detected_paths i j d (γ 1 (Or.inl rfl)) (γ (-1) (Or.inr rfl))
    (γ' 1) (γ' (-1)) (fun _ => rfl) (fun _ => rfl) (L 1 (Or.inl rfl))
    (L (-1) (Or.inr rfl)) (hL 1 (Or.inl rfl)) (hL (-1) (Or.inr rfl))
    ((hL0 1 (Or.inl rfl)).trans (hL0 (-1) (Or.inr rfl)).symm) ?_⟩
  rw [hL1 1 (Or.inl rfl), hL1 (-1) (Or.inr rfl), windowRamp_eq_one (by norm_num : (1 / 4 : ℝ) ≤ 1),
    windowRamp_eq_zero (by norm_num : (-1 : ℝ) ≤ -(1 / 4))]
  norm_num

end TorusTwister

open TorusTwister



open OMA.S_mo_485642 Set

private lemma integer_torusLattice_coord {z : E3} (hz : z ∈ torusLattice) (i : Fin 3) :
    ∃ n : ℤ, z i = n := by
  unfold torusLattice at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    by_cases h : i = j
    · subst j
      exact ⟨1, by simp [EuclideanSpace.basisFun_apply]⟩
    · exact ⟨0, by simp [EuclideanSpace.basisFun_apply, h, Ne.symm h]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, by rw [PiLp.add_apply, hm, hn, Int.cast_add]⟩
  | smul m x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨m * n, by rw [PiLp.smul_apply, hn, Int.cast_mul, zsmul_eq_mul]⟩

private lemma int_eq_zero_of_real_abs_lt_one {n : ℤ} (hn : |(n : ℝ)| < 1) : n = 0 := by
  have h₁ : (-1 : ℤ) < n := by exact_mod_cast (abs_lt.mp hn).1
  have h₂ : n < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hn).2
  omega

private def twistTube : Set BoxCoords :=
  Ioo (-110) 110 ×ˢ (Ioo (-6) 6 ×ˢ Ioo (-6) 6)

private lemma twistTube_open : IsOpen twistTube := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

private lemma fiberCore_subset_twistTube : fiberCore ⊆ twistTube := by
  rintro ⟨t, x, y⟩ ⟨ht, hx, hy⟩
  exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

private noncomputable def twistAffine (z : BoxCoords) : E3 :=
  WithLp.toLp 2 ![z.1, 1 / 2 + z.1 / 1000 + z.2.1 / 20000, 1 / 2 + z.2.2 / 20000]

private noncomputable def twistAffineInv (v : E3) : BoxCoords :=
  (v 0, 20000 * (v 1 - 1 / 2 - v 0 / 1000), 20000 * (v 2 - 1 / 2))

private lemma twistAffine_apply_zero (z : BoxCoords) : twistAffine z 0 = z.1 := rfl

private lemma twistAffine_apply_one (z : BoxCoords) :
    twistAffine z 1 = 1 / 2 + z.1 / 1000 + z.2.1 / 20000 := rfl

private lemma twistAffine_apply_two (z : BoxCoords) :
    twistAffine z 2 = 1 / 2 + z.2.2 / 20000 := rfl

private noncomputable def twistAffineHomeomorph : BoxCoords ≃ₜ E3 where
  toFun := twistAffine
  invFun := twistAffineInv
  left_inv z := by
    unfold twistAffineInv
    rw [twistAffine_apply_zero, twistAffine_apply_one, twistAffine_apply_two]
    rcases z with ⟨t, x, y⟩
    congr 1
    apply Prod.ext <;> dsimp <;> ring
  right_inv v := by
    ext i
    fin_cases i
    · rfl
    · change twistAffine (twistAffineInv v) 1 = v 1
      rw [twistAffine_apply_one]
      unfold twistAffineInv
      ring
    · change twistAffine (twistAffineInv v) 2 = v 2
      rw [twistAffine_apply_two]
      unfold twistAffineInv
      ring
  continuous_toFun := by
    unfold twistAffine
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact (continuous_const.add (continuous_fst.div_const _)).add
        ((continuous_fst.comp continuous_snd).div_const _)
    · exact continuous_const.add ((continuous_snd.comp continuous_snd).div_const _)
  continuous_invFun := by
    have h (i : Fin 3) : Continuous (fun v : E3 => v i) := PiLp.continuous_apply 2 _ i
    exact (h 0).prodMk ((continuous_const.mul (((h 1).sub continuous_const).sub
      ((h 0).div_const _))).prodMk (continuous_const.mul ((h 2).sub continuous_const)))

private noncomputable def twistTubeMap : C(BoxCoords, Torus3.{u}) :=
  ⟨torusQuotient ∘ twistAffine, torusQuotient_covering.continuous.comp twistAffineHomeomorph.continuous⟩

private lemma twistTubeMap_injOn : InjOn twistTubeMap.{u} twistTube := by
  rintro ⟨t, x, y⟩ ⟨ht, hx, hy⟩ ⟨t', x', y'⟩ ⟨ht', hx', hy'⟩ he
  have hq : torusQuotient (twistAffine (t, x, y)) = torusQuotient (twistAffine (t', x', y')) := he
  obtain ⟨v, hv⟩ := torusQuotient_covering.apply_eq_iff_mem_orbit.mp hq
  change (v : E3) + twistAffine (t', x', y') = twistAffine (t, x, y) at hv
  obtain ⟨n₀, hn₀⟩ := integer_torusLattice_coord v.property 0
  obtain ⟨n₁, hn₁⟩ := integer_torusLattice_coord v.property 1
  obtain ⟨n₂, hn₂⟩ := integer_torusLattice_coord v.property 2
  have h₀ := congrArg (fun z : E3 => z 0) hv
  have h₁ := congrArg (fun z : E3 => z 1) hv
  have h₂ := congrArg (fun z : E3 => z 2) hv
  simp only [PiLp.add_apply, hn₀, twistAffine_apply_zero, Prod.fst] at h₀
  simp only [PiLp.add_apply, hn₁, twistAffine_apply_one, Prod.fst, Prod.snd] at h₁
  simp only [PiLp.add_apply, hn₂, twistAffine_apply_two, Prod.snd] at h₂
  have hn₁' : n₁ = 0 := int_eq_zero_of_real_abs_lt_one (abs_lt.mpr
    ⟨by linarith [ht.1, ht'.2, hx.1, hx'.2], by linarith [ht.2, ht'.1, hx.2, hx'.1]⟩)
  have hn₂' : n₂ = 0 := int_eq_zero_of_real_abs_lt_one (abs_lt.mpr
    ⟨by linarith [hy.1, hy'.2], by linarith [hy.2, hy'.1]⟩)
  rw [hn₁', Int.cast_zero] at h₁
  rw [hn₂', Int.cast_zero] at h₂
  have hn₀' : n₀ = 0 := int_eq_zero_of_real_abs_lt_one (abs_lt.mpr
    ⟨by linarith [hx.2, hx'.1], by linarith [hx.1, hx'.2]⟩)
  rw [hn₀', Int.cast_zero] at h₀
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

private lemma twistTubeMap_openEmbedding : Topology.IsOpenEmbedding (twistTube.domRestrict twistTubeMap.{u}) := by
  have hopen : IsOpenMap twistTubeMap.{u} :=
    torusQuotient_localHomeomorph.isOpenMap.comp twistAffineHomeomorph.isOpenMap
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (twistTubeMap.continuous.comp continuous_subtype_val)
    (fun x y he => Subtype.ext (twistTubeMap_injOn x.2 y.2 he)) (hopen.restrict twistTube_open)

private noncomputable def torusFirstCoordHom : (E3 ⧸ torusLattice.toAddSubgroup) →+ AngularCircle := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  let p : E3 →+ ℝ :=
    { toFun := fun v => v 0, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine QuotientAddGroup.lift torusLattice.toAddSubgroup (q.comp p) ?_
  intro z hz
  change (z 0 : AngularCircle) = 0
  obtain ⟨k, hk⟩ := integer_torusLattice_coord hz 0
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simpa using hk.symm⟩

private noncomputable def torusFirstCoord : C(Torus3.{u}, AngularCircle) where
  toFun z := torusFirstCoordHom z.down
  continuous_toFun := by
    apply torusQuotient_covering.continuous_iff.mpr
    change Continuous (fun v : E3 => (v 0 : AngularCircle))
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (PiLp.continuous_apply 2 _ 0)

private lemma torusFirstCoord_twistTubeMap (z : BoxCoords) :
    torusFirstCoord (twistTubeMap.{u} z) = (z.1 : AngularCircle) := rfl

private lemma torusFirstCoord_torusAxis (θ : AngularCircle) : torusFirstCoord (torusAxis.{u} θ) = θ := by
  obtain ⟨t, rfl⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective θ
  change (((t • torusAxisVector) 0 : ℝ) : AngularCircle) = (t : AngularCircle)
  congr 1
  simp [torusAxisVector, EuclideanSpace.basisFun_apply]

private lemma torusAxis_not_mem_twistTubeMap (θ : AngularCircle) :
    torusAxis.{u} θ ∉ twistTubeMap '' twistTube := by
  rintro ⟨⟨t, x, y⟩, ⟨ht, hx, hy⟩, h⟩
  obtain ⟨r, rfl⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective θ
  have hq : torusQuotient (twistAffine (t, x, y)) = torusQuotient (r • torusAxisVector) := h
  obtain ⟨v, hv⟩ := torusQuotient_covering.apply_eq_iff_mem_orbit.mp hq
  change (v : E3) + r • torusAxisVector = twistAffine (t, x, y) at hv
  obtain ⟨k, hk⟩ := integer_torusLattice_coord v.property 2
  have hy' := congrArg (fun z : E3 => z 2) hv
  simp [PiLp.add_apply, hk, torusAxisVector, EuclideanSpace.basisFun_apply, twistAffine_apply_two] at hy'
  have hpos : 0 < (k : ℝ) := by linarith [hy.1]
  have hlt : (k : ℝ) < 1 := by linarith [hy.2]
  have hkpos : (0 : ℤ) < k := by exact_mod_cast hpos
  have hklt : k < (1 : ℤ) := by exact_mod_cast hlt
  omega


open Set
open scoped ContDiff

namespace TorusTwister

private noncomputable def twistTimeBump (t : ℝ) : ℝ :=
  Real.smoothTransition ((4 - t ^ 2) / (7 / 4))

private theorem twistTimeBump_smooth : ContDiff ℝ ∞ twistTimeBump := by
  unfold twistTimeBump
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private noncomputable def twistTime : C(ℝ, ℝ) :=
  ⟨fun t => t * (t ^ 2 - 4) * twistTimeBump t,
    (continuous_id.mul ((continuous_id.pow 2).sub continuous_const)).mul twistTimeBump_smooth.continuous⟩

private theorem twistTime_smooth : ContDiff ℝ ∞ twistTime :=
  (contDiff_id.mul ((contDiff_id.pow 2).sub contDiff_const)).mul twistTimeBump_smooth

private theorem twistTime_at_left : twistTime (-(1 / 4)) = 63 / 64 := by
  have h : twistTimeBump (-(1 / 4)) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  change (-(1 / 4) : ℝ) * ((-(1 / 4)) ^ 2 - 4) * twistTimeBump (-(1 / 4)) = _
  rw [h]
  norm_num

private theorem twistTime_at_middle : twistTime (1 / 2) = -(15 / 8) := by
  have h : twistTimeBump (1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  change (1 / 2 : ℝ) * ((1 / 2) ^ 2 - 4) * twistTimeBump (1 / 2) = _
  rw [h]
  norm_num

private theorem twistTime_abs_le (t : ℝ) (ht : t ∈ Icc (-2) 2) : |twistTime t| ≤ 4 := by
  have ht' : |t| ≤ 2 := abs_le.mpr ht
  have ht₀ : 0 ≤ |t| := abs_nonneg t
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have hsub : 0 ≤ 4 - t ^ 2 := by
    have hm := mul_self_le_mul_self ht₀ ht'
    nlinarith
  have hpoly : |t| * (4 - t ^ 2) ≤ 4 := by
    have h := mul_nonneg (sq_nonneg (|t| - 1)) (show 0 ≤ |t| + 2 by positivity)
    rw [← hsq]
    linarith only [show (|t| - 1) ^ 2 * (|t| + 2) =
      4 - |t| * (4 - |t| ^ 2) - (2 - |t|) by ring, h, ht']
  change |t * (t ^ 2 - 4) * twistTimeBump t| ≤ 4
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ twistTimeBump t from Real.smoothTransition.nonneg _),
      abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hsub)), neg_sub]
  exact (mul_le_of_le_one_right (mul_nonneg ht₀ hsub) (Real.smoothTransition.le_one _)).trans hpoly

private theorem twistTime_le_one (t : ℝ) (ht : t ∈ Icc (-(1 / 4)) 2) : twistTime t ≤ 1 := by
  have hsq : t ^ 2 ≤ 4 := by
    have ha : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hm := mul_self_le_mul_self (abs_nonneg t) ha
    nlinarith [sq_abs t]
  change t * (t ^ 2 - 4) * twistTimeBump t ≤ 1
  rcases le_or_gt 0 t with ht₀ | ht₀
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht₀ (sub_nonpos.mpr hsq)) (Real.smoothTransition.nonneg _)).trans zero_le_one
  · have hraw : t * (t ^ 2 - 4) ≤ 1 := by
      have hb := mul_le_mul_of_nonpos_left (show -4 ≤ t ^ 2 - 4 by nlinarith) ht₀.le
      linarith [ht.1]
    exact (mul_le_of_le_one_right
      (mul_nonneg_of_nonpos_of_nonpos ht₀.le (sub_nonpos.mpr hsq)) (Real.smoothTransition.le_one _)).trans hraw

private theorem twistTime_eq_zero_of_sq {t : ℝ} (ht : 4 ≤ t ^ 2) : twistTime t = 0 := by
  have h : twistTimeBump t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  change t * (t ^ 2 - 4) * twistTimeBump t = 0
  rw [h, mul_zero]

end TorusTwister


open Set
open TorusTwister
open scoped ContDiff

private def twistRadiusSq (z : BoxCoords) : ℝ := z.2.1 ^ 2 + z.2.2 ^ 2

private lemma twistRadiusSq_nonneg (z : BoxCoords) : 0 ≤ twistRadiusSq z := by
  unfold twistRadiusSq
  positivity

private noncomputable def twistContrast (t : ℝ) : ℝ :=
  2 * Real.smoothTransition ((104 ^ 2 - t ^ 2) / (104 ^ 2 - 4))

private lemma twistContrast_smooth : ContDiff ℝ ∞ twistContrast := by
  unfold twistContrast
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

private noncomputable def twistCorrectionFun (z : BoxCoords) : ℝ :=
  (Real.smoothTransition ((25 - twistRadiusSq z) / 9) /
    Real.sqrt (1 + twistRadiusSq z)) *
      (twistTime z.1 + twistContrast z.1 * (z.2.1 ^ 2 - z.2.2 ^ 2))

private theorem twistCorrection_smooth : ContDiff ℝ ∞ twistCorrectionFun := by
  have hr : ContDiff ℝ ∞ twistRadiusSq := by unfold twistRadiusSq; fun_prop
  have hs (z : BoxCoords) : 0 < 1 + twistRadiusSq z := by linarith [twistRadiusSq_nonneg z]
  have hsq := (contDiff_const.add hr).sqrt (fun z => (hs z).ne')
  have hcut : ContDiff ℝ ∞ (fun z : BoxCoords => Real.smoothTransition ((25 - twistRadiusSq z) / 9)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hr).div_const _)
  unfold twistCorrectionFun
  exact (hcut.div hsq (fun z => (Real.sqrt_pos.2 (hs z)).ne')).mul
    ((twistTime_smooth.comp contDiff_fst).add
      ((twistContrast_smooth.comp contDiff_fst).mul (by fun_prop)))

private noncomputable def twistCorrection : C(BoxCoords, ℝ) :=
  ⟨twistCorrectionFun, twistCorrection_smooth.continuous⟩

private noncomputable def twistLift : C(BoxCoords, ℝ) :=
  ⟨fun z => z.1 + twistCorrection z, continuous_fst.add twistCorrection.continuous⟩

private theorem twistLift_eqOn_core : EqOn twistLift (innerProfile twistTime) fiberCore := by
  rintro ⟨t, x, y⟩ ⟨ht, hx, hy⟩
  have hsquare (v : ℝ) (hv : v ∈ Icc (-2 : ℝ) 2) : v ^ 2 ≤ 4 := by
    have h : |v| ≤ |(2 : ℝ)| := by simpa using (abs_le.mpr hv)
    have hs := sq_le_sq.mpr h
    norm_num at hs
    exact hs
  have ht' := hsquare t ht
  have hx' := hsquare x hx
  have hy' := hsquare y hy
  have hRad : Real.smoothTransition ((25 - twistRadiusSq (t, x, y)) / 9) = 1 :=
    Real.smoothTransition.one_of_one_le (by change 1 ≤ (25 - (x ^ 2 + y ^ 2)) / 9; linarith)
  have hK : twistContrast t = 2 := by
    unfold twistContrast
    rw [Real.smoothTransition.one_of_one_le (by norm_num; linarith), mul_one]
  change t + twistCorrectionFun (t, x, y) = _
  unfold twistCorrectionFun innerProfile
  rw [hRad]
  change t + 1 / Real.sqrt (1 + (x ^ 2 + y ^ 2)) *
      (twistTime t + twistContrast t * (x ^ 2 - y ^ 2)) =
    t + (twistTime t + 2 * (x ^ 2 - y ^ 2)) / Real.sqrt (1 + x ^ 2 + y ^ 2)
  rw [hK, add_assoc 1, one_div, div_eq_mul_inv, mul_comm (Real.sqrt (1 + (x ^ 2 + y ^ 2)))⁻¹]

private theorem twistCorrection_eq_zero_of_outside (z : BoxCoords)
    (hz : 104 ≤ |z.1| ∨ 5 ≤ |z.2.1| ∨ 5 ≤ |z.2.2|) : twistCorrection z = 0 := by
  change twistCorrectionFun z = 0
  rcases hz with ht | hxy
  · have ht' : 104 ^ 2 ≤ z.1 ^ 2 := sq_le_sq.mpr (by simpa using ht)
    have hh : twistTime z.1 = 0 := twistTime_eq_zero_of_sq (by linarith)
    have hk : twistContrast z.1 = 0 := by
      unfold twistContrast
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num at ht' ⊢; linarith), mul_zero]
    unfold twistCorrectionFun
    rw [hh, hk, zero_mul, add_zero, mul_zero]
  · have hr : 25 ≤ twistRadiusSq z := by
      unfold twistRadiusSq
      rcases hxy with hx | hy
      · have h : 5 ^ 2 ≤ z.2.1 ^ 2 := sq_le_sq.mpr (by simpa using hx)
        nlinarith only [h, sq_nonneg z.2.2]
      · have h : 5 ^ 2 ≤ z.2.2 ^ 2 := sq_le_sq.mpr (by simpa using hy)
        nlinarith only [h, sq_nonneg z.2.1]
    unfold twistCorrectionFun
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : (25 - twistRadiusSq z) / 9 ≤ 0), zero_div, zero_mul]


open OMA.S_mo_485642 Set TorusTwister

private def twistSupport : Set BoxCoords :=
  Icc (-104) 104 ×ˢ (Icc (-5) 5 ×ˢ Icc (-5) 5)

private theorem twistSupport_subset_tube : twistSupport ⊆ twistTube := by
  rintro ⟨t, x, y⟩ ⟨ht, hx, hy⟩
  exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

private theorem exists_twist_phase :
    ∃ f : C(Torus3.{u}, AngularCircle), (∀ θ, f (torusAxis.{u} θ) = θ) ∧
      (∀ z ∈ twistTube, f (twistTubeMap.{u} z) = (twistLift z : AngularCircle)) ∧
      ∀ p ∉ twistTubeMap.{u} '' twistSupport, f p = torusFirstCoord.{u} p := by
  let K : Set twistTube := Subtype.val ⁻¹' twistSupport
  let j := twistTube.domRestrict twistTubeMap.{u}
  let d : C(twistTube, AngularCircle) := ⟨fun z => (twistCorrection z : AngularCircle),
    (AddCircle.continuous_mk' (1 : ℝ)).comp (twistCorrection.continuous.comp continuous_subtype_val)⟩
  letI : Nonempty twistTube := ⟨⟨(0, 0, 0), by norm_num [twistTube]⟩⟩
  have hK : IsCompact K := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.2
    have hS : Subtype.val '' K = twistSupport := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp
      · exact fun hz => ⟨⟨z, twistSupport_subset_tube hz⟩, hz, rfl⟩
    rw [hS]
    exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hzero (z : twistTube) (hz : z ∈ K) (hzi : z ∉ interior K) : d z = 0 := by
    change (twistCorrection z.1 : AngularCircle) = 0
    suffices hc : twistCorrection z.1 = 0 from by rw [hc]; rfl
    apply twistCorrection_eq_zero_of_outside
    by_contra! hnot
    apply hzi
    let V : Set BoxCoords := Ioo (-104) 104 ×ˢ (Ioo (-5) 5 ×ˢ Ioo (-5) 5)
    have hV : IsOpen V := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hzV : z.1 ∈ V := ⟨abs_lt.mp hnot.1, abs_lt.mp hnot.2.1, abs_lt.mp hnot.2.2⟩
    exact mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hzV)
        (preimage_mono (prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))))
  obtain ⟨A, hAin, hAout⟩ := extend_circle_from_cut twistTubeMap_openEmbedding.{u} d K hK hzero
  let f : C(Torus3.{u}, AngularCircle) := torusFirstCoord.{u} + A
  have hphase (p : Torus3.{u}) (hp : p ∉ twistTubeMap.{u} '' twistSupport) : f p = torusFirstCoord.{u} p := by
    have hA : A p = 0 := by
      apply hAout
      rintro ⟨z, hz, rfl⟩
      exact hp ⟨z.1, hz, rfl⟩
    change torusFirstCoord.{u} p + A p = torusFirstCoord.{u} p
    rw [hA, add_zero]
  refine ⟨f, ?_, ?_, hphase⟩
  · intro θ
    refine (hphase _ ?_).trans (torusFirstCoord_torusAxis.{u} θ)
    exact fun hp => torusAxis_not_mem_twistTubeMap.{u} θ (image_mono twistSupport_subset_tube hp)
  · intro z hz
    have hA : A (twistTubeMap.{u} z) = (twistCorrection z : AngularCircle) := by
      by_cases hs : z ∈ twistSupport
      · exact hAin ⟨z, hz⟩ hs
      · have hh : twistCorrection z = 0 := by
          apply twistCorrection_eq_zero_of_outside
          by_contra! hnot
          have ht := abs_lt.mp hnot.1
          have hx := abs_lt.mp hnot.2.1
          have hy := abs_lt.mp hnot.2.2
          exact hs ⟨⟨ht.1.le, ht.2.le⟩, ⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
        rw [hh]
        apply hAout
        rintro ⟨v, hv, heq⟩
        exact hs (twistTubeMap_injOn.{u} v.2 hz heq ▸ hv)
    change torusFirstCoord.{u} (twistTubeMap.{u} z) + A (twistTubeMap.{u} z) = (twistLift z : AngularCircle)
    rw [torusFirstCoord_twistTubeMap, hA]
    exact ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_add _ _).symm

private noncomputable def twistPhase : C(Torus3.{u}, AngularCircle) :=
  Classical.choose exists_twist_phase.{u}

private theorem twistPhase_spec :
    (∀ θ, twistPhase.{u} (torusAxis.{u} θ) = θ) ∧
    (∀ z ∈ twistTube, twistPhase.{u} (twistTubeMap.{u} z) = (twistLift z : AngularCircle)) ∧
    ∀ p ∉ twistTubeMap.{u} '' twistSupport, twistPhase.{u} p = torusFirstCoord.{u} p :=
  Classical.choose_spec exists_twist_phase.{u}


open OMA.S_mo_485642 Set Filter TorusTwister
open scoped Manifold ContDiff Topology

private lemma twistAffine_smooth : ContDiff ℝ ∞ twistAffine := by
  unfold twistAffine
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact (contDiff_const.add (contDiff_fst.div_const _)).add
      ((contDiff_fst.comp contDiff_snd).div_const _)
  · exact contDiff_const.add ((contDiff_snd.comp contDiff_snd).div_const _)

private lemma euclidean_coord_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun v : E3 => v i) :=
  (contDiff_apply ℝ ℝ i).comp PiLp.contDiff_ofLp

private lemma twistAffineInv_smooth : ContDiff ℝ ∞ twistAffineInv := by
  unfold twistAffineInv
  exact (euclidean_coord_smooth 0).prodMk
    ((contDiff_const.mul (((euclidean_coord_smooth 1).sub contDiff_const).sub
      ((euclidean_coord_smooth 0).div_const _))).prodMk
      (contDiff_const.mul ((euclidean_coord_smooth 2).sub contDiff_const)))

private lemma twistLift_smooth : ContDiff ℝ ∞ twistLift :=
  contDiff_fst.add twistCorrection_smooth

private lemma torus_extChart_symm (p : Torus3.{u}) :
    (⇑(extChartAt Model3 p).symm : E3 → Torus3.{u}) = torusQuotient.{u} := by
  let w := (torusQuotient_covering.surjective p).choose
  change (⇑(torusChart.{u} w).symm : E3 → Torus3.{u}) = torusQuotient.{u}
  exact torusQuotient_localHomeomorph.localInverseAt_symm w

private lemma torus_extChart_quotient (p : Torus3.{u}) :
    torusQuotient.{u} (extChartAt Model3 p p) = p := by
  rw [← torus_extChart_symm p]
  exact (extChartAt Model3 p).left_inv (mem_extChartAt_source p)

private theorem twistPhase_lift_in_tube {z : BoxCoords} (hz : z ∈ twistTube) :
    ∃ d : E3, (extChartAt Model3 (twistTubeMap.{u} z) (twistTubeMap.{u} z)) + d = twistAffine z ∧
      IsLocalLift twistPhase.{u} (twistTubeMap.{u} z) (fun y => twistLift (twistAffineInv (y + d))) := by
  let p := twistTubeMap.{u} z
  let a := extChartAt Model3 p p
  let d := twistAffine z - a
  have had : a + d = twistAffine z := by dsimp [d]; abel
  have hd : torusQuotient.{u} d = 0 := by
    change torusQuotient.{u} (twistAffine z - a) = 0
    rw [map_sub, torus_extChart_quotient p]
    exact sub_self p
  have hcenter : twistAffineInv (a + d) = z := by
    rw [had]
    exact twistAffineHomeomorph.left_inv z
  have hs : ContDiff ℝ ∞ (fun y : E3 => twistAffineInv (y + d)) :=
    twistAffineInv_smooth.comp (contDiff_id.add contDiff_const)
  refine ⟨d, had, (twistLift_smooth.comp hs).contDiffAt, ?_⟩
  change ∀ᶠ y in 𝓝 a, (twistLift (twistAffineInv (y + d)) : AngularCircle) =
    twistPhase.{u} ((extChartAt Model3 p).symm y)
  have hnear : ∀ᶠ y in 𝓝 a, twistAffineInv (y + d) ∈ twistTube :=
    hs.continuous.continuousAt (twistTube_open.mem_nhds (hcenter.symm ▸ hz))
  filter_upwards [hnear] with y hy
  rw [← twistPhase_spec.{u}.2.1 _ hy, torus_extChart_symm p]
  change twistPhase.{u} (torusQuotient.{u} (twistAffine (twistAffineInv (y + d)))) = _
  rw [show twistAffine (twistAffineInv (y + d)) = y + d from twistAffineHomeomorph.right_inv _,
    map_add, hd, add_zero]

private theorem twistPhase_lift_outside {p : Torus3.{u}}
    (hp : p ∉ twistTubeMap.{u} '' twistSupport) :
    IsLocalLift twistPhase.{u} p (fun v : E3 => v 0) := by
  refine ⟨(euclidean_coord_smooth 0).contDiffAt, ?_⟩
  change ∀ᶠ y in 𝓝 (extChartAt Model3 p p), (y 0 : AngularCircle) =
    twistPhase.{u} ((extChartAt Model3 p).symm y)
  rw [torus_extChart_symm p]
  have hcompact : IsCompact (twistTubeMap.{u} '' twistSupport) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image twistTubeMap.continuous
  have hnear : ∀ᶠ y in 𝓝 (extChartAt Model3 p p), torusQuotient.{u} y ∉ twistTubeMap.{u} '' twistSupport :=
    torusQuotient_covering.continuous.continuousAt (hcompact.isClosed.isOpen_compl.mem_nhds
      (by rw [torus_extChart_quotient p]; exact hp))
  filter_upwards [hnear] with y hy
  rw [twistPhase_spec.{u}.2.2 _ hy]
  rfl

private theorem twistPhase_isRegularValue_of_profile (θ : AngularCircle)
    (h : ∀ z ∈ twistSupport, (twistLift z : AngularCircle) = θ → fderiv ℝ twistLift z ≠ 0) :
    IsRegularValue twistPhase.{u} θ := by
  intro p hp
  by_cases hpS : p ∈ twistTubeMap.{u} '' twistSupport
  · obtain ⟨z, hz, rfl⟩ := hpS
    have hzT := twistSupport_subset_tube hz
    have hθ : (twistLift z : AngularCircle) = θ := (twistPhase_spec.{u}.2.1 z hzT).symm.trans hp
    obtain ⟨d, hd, hu⟩ := twistPhase_lift_in_tube.{u} hzT
    let a := extChartAt Model3 (twistTubeMap.{u} z) (twistTubeMap.{u} z)
    let U : E3 → ℝ := fun y => twistLift (twistAffineInv (y + d))
    let B : BoxCoords → E3 := fun q => twistAffine q - d
    have hB : ContDiff ℝ ∞ B := twistAffine_smooth.sub contDiff_const
    have hU : ContDiff ℝ ∞ U :=
      twistLift_smooth.comp (twistAffineInv_smooth.comp (contDiff_id.add contDiff_const))
    have hcomp : U ∘ B = twistLift := by
      funext q
      change twistLift (twistAffineInv (twistAffine q - d + d)) = twistLift q
      rw [sub_add_cancel, show twistAffineInv (twistAffine q) = q from twistAffineHomeomorph.left_inv q]
    have hBz : B z = a := by change twistAffine z - d = a; rw [← hd, add_sub_cancel_right]
    refine ⟨U, hu, ?_⟩
    change fderiv ℝ U a ≠ 0
    intro hzero
    apply h z hz hθ
    rw [← hcomp, fderiv_comp z ((hU.differentiable (by simp)).differentiableAt)
      ((hB.differentiable (by simp)).differentiableAt), hBz, hzero, ContinuousLinearMap.zero_comp]
  · refine ⟨fun v : E3 => v 0, twistPhase_lift_outside hpS, ?_⟩
    let P := (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
    change fderiv ℝ P (extChartAt Model3 p p) ≠ 0
    rw [P.fderiv]
    intro he
    have hP : P (PiLp.single 2 (0 : Fin 3) (1 : ℝ)) = 1 := by simp [P]
    rw [he] at hP
    exact zero_ne_one hP

private theorem torusQuotient_mfderiv (z : E3) :
    mfderiv Model3 Model3 torusQuotient.{u} z = ContinuousLinearMap.id ℝ E3 := by
  have hq : HasMFDerivAt Model3 Model3 torusQuotient.{u} z (ContinuousLinearMap.id ℝ E3) := by
    refine ⟨torusQuotient_covering.continuous.continuousAt, ?_⟩
    let w := (torusQuotient_covering.surjective (torusQuotient.{u} z)).choose
    have hmem : torusQuotient.{u} z ∈ (torusChart.{u} w).source :=
      mem_chart_source E3 (torusQuotient.{u} z)
    obtain ⟨d, _, hd⟩ := torusChart_comp_eventuallyEq_add w z hmem
    change HasFDerivWithinAt (torusChart.{u} w ∘ torusQuotient.{u})
      (ContinuousLinearMap.id ℝ E3) (Set.range Model3) z
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    apply HasFDerivAt.congr_of_eventuallyEq _ hd
    exact (hasFDerivAt_id z).add_const d
  exact hq.mfderiv

private noncomputable def liftedTorusMetric (g : MetricOn Torus3.{u}) (y : E3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => g.inner (torusQuotient.{u} y) (PiLp.single 2 i 1) (PiLp.single 2 j 1)

private theorem torus_coordinateMetric (g : MetricOn Torus3.{u}) (p : Torus3.{u}) (y : E3) :
    coordinateMetric g p y = liftedTorusMetric g y := by
  let A (q : E3 → Torus3.{u}) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    g.inner (q y) (mfderiv Model3 Model3 q y (PiLp.single 2 i 1))
      (mfderiv Model3 Model3 q y (PiLp.single 2 j 1))
  change A (extChartAt Model3 p).symm = _
  rw [torus_extChart_symm p]
  dsimp only [A]
  rw [torusQuotient_mfderiv]
  rfl

private theorem laplaceTimesDensity_translate (G : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (U : E3 → ℝ) (a d : E3) (hG : ∀ y, G (y + d) = G y) :
    laplaceTimesDensity G (fun y => U (y + d)) a = laplaceTimesDensity G U (a + d) := by
  unfold laplaceTimesDensity
  apply Finset.sum_congr rfl
  intro i hi
  let v : E3 → ℝ := fun y => Real.sqrt (G y).det *
      ∑ j : Fin 3, ((G y)⁻¹) i j * fderiv ℝ U y (PiLp.single 2 j 1)
  have hv : (fun y : E3 => Real.sqrt (G y).det *
      ∑ j : Fin 3, ((G y)⁻¹) i j * fderiv ℝ (fun z => U (z + d)) y (PiLp.single 2 j 1)) =
      fun y => v (y + d) := by
    ext y
    simp only [v, hG, fderiv_comp_add_right]
  rw [hv, fderiv_comp_add_right]

private theorem twistPhase_isHarmonic_of_coordinate_laplace (g : MetricOn Torus3.{u})
    (htube : ∀ z ∈ twistSupport, laplaceTimesDensity (liftedTorusMetric g)
      (twistLift ∘ twistAffineInv) (twistAffine z) = 0)
    (hout : ∀ y : E3, torusQuotient.{u} y ∉ twistTubeMap.{u} '' twistSupport →
      laplaceTimesDensity (liftedTorusMetric g) (fun v : E3 => v 0) y = 0) :
    IsHarmonic g twistPhase.{u} := by
  intro p
  by_cases hp : p ∈ twistTubeMap.{u} '' twistSupport
  · obtain ⟨z, hz, rfl⟩ := hp
    let p := twistTubeMap.{u} z
    let a := extChartAt Model3 p p
    have hzT := twistSupport_subset_tube hz
    obtain ⟨d, hd, hu⟩ := twistPhase_lift_in_tube.{u} hzT
    refine ⟨_, hu, ?_⟩
    change laplaceTimesDensity (coordinateMetric g p) (fun y => (twistLift ∘ twistAffineInv) (y + d)) a = 0
    have hqd : torusQuotient.{u} d = 0 := by
      have hq := congrArg torusQuotient.{u} hd
      change torusQuotient.{u} (a + d) = p at hq
      rw [map_add, torus_extChart_quotient p, add_eq_left] at hq
      exact hq
    have hG (y : E3) : coordinateMetric g p (y + d) = coordinateMetric g p y := by
      rw [torus_coordinateMetric g p, torus_coordinateMetric g p]
      unfold liftedTorusMetric
      rw [map_add, hqd, add_zero]
    rw [laplaceTimesDensity_translate _ _ _ _ hG, hd]
    rw [funext (torus_coordinateMetric g p)]
    exact htube z hz
  · refine ⟨_, twistPhase_lift_outside hp, ?_⟩
    let a := extChartAt Model3 p p
    have ha : torusQuotient.{u} a = p := torus_extChart_quotient p
    rw [funext (torus_coordinateMetric g p)]
    exact hout a (by rwa [ha])

private theorem profile_transverse_deriv (a b c x : ℝ) (hb : 0 < b) :
    HasDerivAt (fun r : ℝ => (a + c * r ^ 2) / Real.sqrt (b + r ^ 2))
      (x * ((2 * c) * b + c * x ^ 2 - a) /
        (Real.sqrt (b + x ^ 2) * (b + x ^ 2))) x := by
  have hb' : 0 < b + x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (b + x ^ 2) := Real.sqrt_pos.2 hb'
  have hsq := Real.sq_sqrt hb'.le
  have hx := (hasDerivAt_id x).pow 2
  have hnum := (hx.const_mul c).const_add a
  have hden := (hx.const_add b).sqrt hb'.ne'
  convert hnum.div hden hs.ne' using 1 <;> try rfl
  simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat]
  generalize Real.sqrt (b + x ^ 2) = r at hs hsq ⊢
  field_simp
  linear_combination (-a * x - c * x ^ 3) * hsq

private theorem innerProfile_hasDerivAt_x (h : C(ℝ, ℝ)) (t x y : ℝ) :
    HasDerivAt (fun r : ℝ => innerProfile h (t, r, y))
      (x * (4 + 2 * x ^ 2 + 6 * y ^ 2 - h t) /
        (Real.sqrt (1 + x ^ 2 + y ^ 2) * (1 + x ^ 2 + y ^ 2))) x := by
  have hf : (fun r : ℝ => innerProfile h (t, r, y)) =
      fun r => t + (h t - 2 * y ^ 2 + 2 * r ^ 2) / Real.sqrt (1 + y ^ 2 + r ^ 2) := by
    funext q
    change t + (h t + 2 * (q ^ 2 - y ^ 2)) / Real.sqrt (1 + q ^ 2 + y ^ 2) = _
    rw [show 1 + q ^ 2 + y ^ 2 = 1 + y ^ 2 + q ^ 2 by ring]
    congr 2
    ring
  have hc : (4 + 2 * x ^ 2 + 6 * y ^ 2 - h t) = 2 * 2 * (1 + y ^ 2) + 2 * x ^ 2 - (h t - 2 * y ^ 2) := by ring
  rw [hf, hc, show 1 + x ^ 2 + y ^ 2 = 1 + y ^ 2 + x ^ 2 by ring]
  exact (profile_transverse_deriv (h t - 2 * y ^ 2) (1 + y ^ 2) 2 x (by positivity)).const_add t

private theorem innerProfile_hasDerivAt_y (h : C(ℝ, ℝ)) (t x y : ℝ) :
    HasDerivAt (fun r : ℝ => innerProfile h (t, x, r))
      (y * (-4 - 6 * x ^ 2 - 2 * y ^ 2 - h t) /
        (Real.sqrt (1 + x ^ 2 + y ^ 2) * (1 + x ^ 2 + y ^ 2))) y := by
  have hf : (fun r : ℝ => innerProfile h (t, x, r)) =
      fun r => t + (h t + 2 * x ^ 2 + (-2) * r ^ 2) / Real.sqrt (1 + x ^ 2 + r ^ 2) := by
    funext q
    change t + (h t + 2 * (x ^ 2 - q ^ 2)) / Real.sqrt (1 + x ^ 2 + q ^ 2) = _
    congr 2
    ring
  have hc : (-4 - 6 * x ^ 2 - 2 * y ^ 2 - h t) = 2 * (-2) * (1 + x ^ 2) + (-2) * y ^ 2 - (h t + 2 * x ^ 2) := by ring
  rw [hf, hc]
  exact (profile_transverse_deriv (h t + 2 * x ^ 2) (1 + x ^ 2) (-2) y (by positivity)).const_add t

private theorem innerProfile_transverse_noncritical (h : C(ℝ, ℝ)) (t x y : ℝ)
    (hh : |h t| ≤ 4) (hxy : x ≠ 0 ∨ y ≠ 0) :
    deriv (fun r => innerProfile h (t, r, y)) x ≠ 0 ∨
      deriv (fun r => innerProfile h (t, x, r)) y ≠ 0 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hh
  have hden : 0 < Real.sqrt (1 + x ^ 2 + y ^ 2) * (1 + x ^ 2 + y ^ 2) := by positivity
  rcases hxy with hx | hy
  · left
    rw [(innerProfile_hasDerivAt_x h t x y).deriv]
    exact div_ne_zero (mul_ne_zero hx (ne_of_gt (by nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]))) hden.ne'
  · right
    rw [(innerProfile_hasDerivAt_y h t x y).deriv]
    exact div_ne_zero (mul_ne_zero hy (ne_of_lt (by nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]))) hden.ne'

private theorem twistLift_axis_hasDerivAt (t : ℝ) (ht : |t| < 3 / 2) :
    HasDerivAt (fun r => twistLift (r, 0, 0)) (3 * t ^ 2 - 3) t := by
  have hnear : ∀ᶠ r in 𝓝 t, |r| < 3 / 2 := continuous_abs.continuousAt (Iio_mem_nhds ht)
  have heq : (fun r => twistLift (r, 0, 0)) =ᶠ[𝓝 t] fun r => r + r * (r ^ 2 - 4) := by
    filter_upwards [hnear] with r hr
    obtain ⟨hl, hu⟩ := abs_lt.mp hr
    have hr2 : r ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := sq_le_sq.mpr
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; exact hr.le)
    change twistLift (r, 0, 0) = _
    rw [twistLift_eqOn_core (show (r, 0, 0) ∈ fiberCore from
      ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)]
    change r + (twistTime r + 2 * ((0 : ℝ) ^ 2 - 0 ^ 2)) / Real.sqrt (1 + 0 ^ 2 + 0 ^ 2) = _
    have hb : twistTimeBump r = 1 := Real.smoothTransition.one_of_one_le (by norm_num at hr2 ⊢; linarith)
    simp [twistTime, hb]
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  have h := (hasDerivAt_id t).add ((hasDerivAt_id t).mul (((hasDerivAt_id t).pow 2).sub_const 4))
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply, id_eq]
  ring

private theorem glue_hasDerivAt {p : ℝ} (hp : 0 < p) :
    HasDerivAt expNegInvGlue (Real.exp (-p⁻¹) * (p⁻¹) ^ 2) p := by
  have h := ((hasDerivAt_id p).inv hp.ne').neg.exp
  refine HasDerivAt.congr_of_eventuallyEq (f := fun q : ℝ => Real.exp (-q⁻¹)) ?_ ?_
  · convert h using 1 <;> try rfl
    simp only [Pi.neg_apply, Pi.inv_apply, id_eq, inv_pow, div_eq_mul_inv]
    ring
  · filter_upwards [Ioi_mem_nhds hp] with q hq
    exact if_neg (not_le.mpr (show 0 < q from hq))

private lemma transition_deriv_eq_zero_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    deriv Real.smoothTransition p = 0 := by
  apply IsLocalMin.deriv_eq_zero
  show ∀ᶠ q in 𝓝 p, Real.smoothTransition p ≤ Real.smoothTransition q
  rw [Real.smoothTransition.zero_of_nonpos hp]
  exact Filter.Eventually.of_forall Real.smoothTransition.nonneg

private lemma transition_deriv_eq_zero_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    deriv Real.smoothTransition p = 0 := by
  apply IsLocalMax.deriv_eq_zero
  show ∀ᶠ q in 𝓝 p, Real.smoothTransition q ≤ Real.smoothTransition p
  rw [Real.smoothTransition.one_of_one_le hp]
  exact Filter.Eventually.of_forall Real.smoothTransition.le_one

private lemma transition_deriv_formula {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    deriv Real.smoothTransition p = Real.smoothTransition p * (1 - Real.smoothTransition p) *
      ((p⁻¹) ^ 2 + ((1 - p)⁻¹) ^ 2) := by
  have hp₁ : 0 < 1 - p := sub_pos.mpr hp'
  have hA := glue_hasDerivAt hp
  have hB := (glue_hasDerivAt hp₁).comp p ((hasDerivAt_id p).const_sub 1)
  have hden : 0 < expNegInvGlue p + expNegInvGlue (1 - p) :=
    add_pos (expNegInvGlue.pos_of_pos hp) (expNegInvGlue.pos_of_pos hp₁)
  unfold Real.smoothTransition
  change deriv (expNegInvGlue / (expNegInvGlue + expNegInvGlue ∘ (1 - ·))) p = _
  rw [(hA.div (hA.add hB) hden.ne').deriv]
  simp only [Function.comp_def, Pi.add_apply, neg_one_mul, mul_neg, mul_one]
  have hAe : expNegInvGlue p = Real.exp (-p⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hp]
  have hBe : expNegInvGlue (1 - p) = Real.exp (-((1 - p)⁻¹)) := by
    simp [expNegInvGlue, not_le.mpr hp₁]
  rw [← hAe, ← hBe]
  field_simp [hden.ne', hp.ne', hp₁.ne']
  ring

private lemma transition_reflect (p : ℝ) :
    Real.smoothTransition (1 - p) = 1 - Real.smoothTransition p := by
  unfold Real.smoothTransition
  rw [sub_sub_cancel]
  have hden : 0 < expNegInvGlue p + expNegInvGlue (1 - p) := by
    rcases le_or_gt p 0 with h | h
    · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by linarith))
    · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos h) (expNegInvGlue.nonneg _)
  rw [add_comm (expNegInvGlue (1 - p)) (expNegInvGlue p)]
  field_simp
  ring

private lemma transition_product_le {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) :
    Real.smoothTransition p * (1 - Real.smoothTransition p) *
      ((p⁻¹) ^ 2 + ((1 - p)⁻¹) ^ 2) ≤ 5 := by
  let u := Real.smoothTransition p
  have hpu : 0 ≤ u := Real.smoothTransition.nonneg p
  have hu₁ : u ≤ 1 := Real.smoothTransition.le_one p
  have hb : 0 < 1 - p := by linarith
  have hp₂ : 2 ≤ p⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hp]
    norm_num
    exact hp'
  have hb₂ : (1 - p)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hb (by norm_num : (0 : ℝ) < 2)]
    norm_num
    linarith
  have hbound : u ≤ Real.exp (2 - p⁻¹) := by
    change expNegInvGlue p / (expNegInvGlue p + expNegInvGlue (1 - p)) ≤ _
    have hd := expNegInvGlue.pos_of_pos hb
    calc
      _ ≤ expNegInvGlue p / expNegInvGlue (1 - p) :=
        div_le_div_of_nonneg_left (expNegInvGlue.nonneg _) hd (le_add_of_nonneg_left (expNegInvGlue.nonneg _))
      _ ≤ _ := by
        rw [expNegInvGlue, if_neg (not_le.mpr hp), expNegInvGlue, if_neg (not_le.mpr hb), ← Real.exp_sub]
        apply Real.exp_le_exp.mpr
        linarith
  have hex : (p⁻¹ / 2) ^ 2 ≤ Real.exp (p⁻¹ - 2) := by
    have he := Real.add_one_le_exp ((p⁻¹ - 2) / 2)
    rw [show (p⁻¹ - 2) / 2 + 1 = p⁻¹ / 2 by ring] at he
    rw [show p⁻¹ - 2 = ((p⁻¹ - 2) / 2) + ((p⁻¹ - 2) / 2) by ring, Real.exp_add, ← pow_two]
    exact pow_le_pow_left₀ (by positivity) he 2
  have hfour : Real.exp (2 - p⁻¹) * (p⁻¹) ^ 2 ≤ 4 := by
    have heq : Real.exp (2 - p⁻¹) * Real.exp (p⁻¹ - 2) = 1 := by
      rw [← Real.exp_add, show 2 - p⁻¹ + (p⁻¹ - 2) = 0 by ring, Real.exp_zero]
    have h := mul_le_mul_of_nonneg_left hex (Real.exp_pos (2 - p⁻¹)).le
    rw [heq] at h
    rw [div_pow] at h
    linarith [show Real.exp (2 - p⁻¹) * ((p⁻¹) ^ 2 / 2 ^ 2) =
      Real.exp (2 - p⁻¹) * (p⁻¹) ^ 2 / 4 by ring]
  have hprod₀ : 0 ≤ u * (1 - u) := mul_nonneg hpu (sub_nonneg.mpr hu₁)
  have hprod : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * u - 1)]
  have hprod' : u * (1 - u) ≤ Real.exp (2 - p⁻¹) :=
    (mul_le_of_le_one_right hpu (by linarith)).trans hbound
  have hs : ((1 - p)⁻¹) ^ 2 ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hb.le) hb₂ 2
      _ = _ := by norm_num
  change u * (1 - u) * ((p⁻¹) ^ 2 + ((1 - p)⁻¹) ^ 2) ≤ 5
  rw [mul_add]
  have hx := (mul_le_mul_of_nonneg_right hprod' (sq_nonneg _)).trans hfour
  have hy := mul_le_mul hprod hs (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith

private theorem transition_deriv_le (p : ℝ) : deriv Real.smoothTransition p ≤ 5 := by
  rcases le_or_gt p 0 with hp | hp
  · rw [transition_deriv_eq_zero_of_nonpos hp]
    norm_num
  rcases le_or_gt 1 p with hp' | hp'
  · rw [transition_deriv_eq_zero_of_one_le hp']
    norm_num
  rw [transition_deriv_formula hp hp']
  by_cases half : p ≤ 1 / 2
  · exact transition_product_le hp half
  · have h := transition_product_le (p := 1 - p) (by linarith) (by linarith)
    rw [transition_reflect, sub_sub_cancel, sub_sub_cancel, mul_comm (1 - Real.smoothTransition p),
      add_comm] at h
    exact h


private theorem twistTime_deriv_formula (t : ℝ) :
    deriv twistTime t = (3 * t ^ 2 - 4) * twistTimeBump t +
      t * (t ^ 2 - 4) * (deriv Real.smoothTransition ((4 - t ^ 2) / (7 / 4)) *
        (-2 * t / (7 / 4))) := by
  have ht := hasDerivAt_id t
  have hs : HasDerivAt (fun r : ℝ => (4 - r ^ 2) / (7 / 4)) (-2 * t / (7 / 4)) t := by
    convert ((ht.pow 2).const_sub 4).div_const (7 / 4) using 1 <;> try rfl
    simp only [id_eq, Pi.pow_apply]
    ring
  have hcd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hb := (hcd _).hasDerivAt.comp t hs
  have hp : HasDerivAt (fun r : ℝ => r * (r ^ 2 - 4)) (3 * t ^ 2 - 4) t := by
    convert ht.mul ((ht.pow 2).sub_const 4) using 1 <;> try rfl
    simp only [id_eq, Pi.pow_apply]
    ring
  exact (hp.mul hb).deriv

private lemma twistTime_deriv_of_four_le {t : ℝ} (ht : 4 ≤ t ^ 2) :
    deriv twistTime t = 0 := by
  rw [twistTime_deriv_formula, transition_deriv_eq_zero_of_nonpos (show (4 - t ^ 2) / (7 / 4) ≤ 0 by linarith)]
  unfold twistTimeBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : (4 - t ^ 2) / (7 / 4) ≤ 0)]
  ring

private lemma twistTime_deriv_lower (t : ℝ) :
    -4 ≤ deriv twistTime t ∧ (9 / 4 ≤ t ^ 2 → 0 ≤ deriv twistTime t) := by
  by_cases ht : 4 ≤ t ^ 2
  · rw [twistTime_deriv_of_four_le ht]
    norm_num
  have hb₀ : 0 ≤ twistTimeBump t := Real.smoothTransition.nonneg _
  have hb₁ : twistTimeBump t ≤ 1 := Real.smoothTransition.le_one _
  rw [twistTime_deriv_formula]
  have hp : 0 ≤ t * (t ^ 2 - 4) *
      (deriv Real.smoothTransition ((4 - t ^ 2) / (7 / 4)) * (-2 * t / (7 / 4))) := by
    have heq : t * (t ^ 2 - 4) *
        (deriv Real.smoothTransition ((4 - t ^ 2) / (7 / 4)) * (-2 * t / (7 / 4))) =
        (4 - t ^ 2) * t ^ 2 *
          (2 * deriv Real.smoothTransition ((4 - t ^ 2) / (7 / 4)) / (7 / 4)) := by ring
    rw [heq]
    have hnonneg : 0 ≤ deriv Real.smoothTransition ((4 - t ^ 2) / (7 / 4)) :=
      Real.smoothTransition.monotone.deriv_nonneg
    apply mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    positivity
  constructor
  · have h := mul_le_mul_of_nonneg_right (show -4 ≤ 3 * t ^ 2 - 4 by nlinarith) hb₀
    linarith
  · intro hts
    exact add_nonneg (mul_nonneg (by linarith) hb₀) hp

private theorem twistContrast_deriv_formula (t : ℝ) :
    deriv twistContrast t =
      2 * (deriv Real.smoothTransition ((104 ^ 2 - t ^ 2) / (104 ^ 2 - 4)) *
        (-2 * t / (104 ^ 2 - 4))) := by
  have ht := hasDerivAt_id t
  have hs : HasDerivAt (fun r : ℝ => (104 ^ 2 - r ^ 2) / (104 ^ 2 - 4))
      (-2 * t / (104 ^ 2 - 4)) t := by
    convert ((ht.pow 2).const_sub (104 ^ 2)).div_const (104 ^ 2 - 4) using 1 <;> try rfl
    simp only [id_eq, Pi.pow_apply]
    ring
  have hcd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  exact (((hcd _).hasDerivAt.comp t hs).const_mul 2).deriv

private lemma twistContrast_deriv_eq_zero {t : ℝ} (ht : t ^ 2 ≤ 4) :
    deriv twistContrast t = 0 := by
  rw [twistContrast_deriv_formula, transition_deriv_eq_zero_of_one_le
    (show 1 ≤ (104 ^ 2 - t ^ 2) / (104 ^ 2 - 4) by linarith)]
  ring

private lemma twistContrast_deriv_abs_lt (t : ℝ) : |deriv twistContrast t| < 1 / 5 := by
  rw [twistContrast_deriv_formula]
  by_cases ht : 104 ≤ |t|
  · have ht' : (104 : ℝ) ^ 2 ≤ t ^ 2 :=
      sq_le_sq.mpr (by simpa using ht)
    rw [transition_deriv_eq_zero_of_nonpos
      (show (104 ^ 2 - t ^ 2) / (104 ^ 2 - 4) ≤ 0 by linarith)]
    norm_num
  have hv₀ : 0 ≤ deriv Real.smoothTransition ((104 ^ 2 - t ^ 2) / (104 ^ 2 - 4)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hv₅ := transition_deriv_le ((104 ^ 2 - t ^ 2) / (104 ^ 2 - 4))
  rw [abs_mul, abs_mul, abs_of_nonneg hv₀, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
  have h := mul_le_mul hv₅ (show 2 * |t| / 10812 ≤ 2 * 104 / 10812 by linarith)
      (by positivity) (by norm_num : (0 : ℝ) ≤ 5)
  norm_num at h
  linarith

private noncomputable def twistRadial (s : ℝ) : ℝ :=
  Real.smoothTransition ((25 - s) / 9) / Real.sqrt (1 + s)

private theorem twistLift_hasDerivAt_t (t x y : ℝ) :
    HasDerivAt (fun r : ℝ => twistLift (r, x, y))
      (1 + twistRadial (x ^ 2 + y ^ 2) *
        (deriv twistTime t + deriv twistContrast t * (x ^ 2 - y ^ 2))) t := by
  have ht : Differentiable ℝ twistTime := twistTime_smooth.differentiable (by simp)
  have hk : Differentiable ℝ twistContrast := twistContrast_smooth.differentiable (by simp)
  exact (hasDerivAt_id t).add (((ht t).hasDerivAt.add
    ((hk t).hasDerivAt.mul_const (x ^ 2 - y ^ 2))).const_mul (twistRadial (x ^ 2 + y ^ 2)))

private lemma twistRadial_nonneg {s : ℝ} : 0 ≤ twistRadial s :=
  div_nonneg (Real.smoothTransition.nonneg _) (Real.sqrt_nonneg _)

private lemma twistRadial_le_inv_sqrt {s : ℝ} : twistRadial s ≤ 1 / Real.sqrt (1 + s) :=
  div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) (Real.sqrt_nonneg _)

private lemma twistRadial_mul_contrast_abs_le (x y : ℝ) :
    |twistRadial (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2)| ≤ 5 := by
  let s := x ^ 2 + y ^ 2
  have hs : 0 ≤ s := by positivity
  by_cases h : 25 ≤ s
  · have hzero : twistRadial s = 0 := by
      unfold twistRadial
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : (25 - s) / 9 ≤ 0), zero_div]
    rw [show x ^ 2 + y ^ 2 = s by rfl, hzero, zero_mul, abs_zero]
    norm_num
  have hq : |x ^ 2 - y ^ 2| ≤ s :=
    abs_le.mpr ⟨by dsimp [s]; linarith [sq_nonneg x], by dsimp [s]; linarith [sq_nonneg y]⟩
  have hroot : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt : s ≤ Real.sqrt (1 + s) * 5 := by
    have hsquare := Real.sq_sqrt (show 0 ≤ 1 + s by linarith)
    have hss := mul_nonneg hs (show 0 ≤ 25 - s by linarith)
    have hnorm : s ^ 2 ≤ (Real.sqrt (1 + s) * 5) ^ 2 := by
      nlinarith only [hsquare, hss, hs]
    have hfive : 0 ≤ Real.sqrt (1 + s) * 5 := by positivity
    simpa only [abs_of_nonneg hs, abs_of_nonneg hfive] using sq_le_sq.mp hnorm
  change |twistRadial s * (x ^ 2 - y ^ 2)| ≤ 5
  rw [abs_mul, abs_of_nonneg twistRadial_nonneg]
  calc
    _ ≤ (1 / Real.sqrt (1 + s)) * s :=
      mul_le_mul twistRadial_le_inv_sqrt hq (abs_nonneg _) (by positivity)
    _ ≤ 5 := by
      rw [one_div, inv_mul_eq_div]
      exact (div_le_iff₀ hroot).mpr (by linarith only [hsqrt, mul_comm (Real.sqrt (1 + s)) 5])

private theorem twistLift_deriv_t_pos_outside (t x y : ℝ)
    (h : 9 / 4 ≤ t ^ 2 ∨ 16 ≤ x ^ 2 + y ^ 2) :
    0 < deriv (fun r : ℝ => twistLift (r, x, y)) t := by
  rw [(twistLift_hasDerivAt_t t x y).deriv]
  by_cases ht : 4 ≤ t ^ 2
  · rw [twistTime_deriv_of_four_le ht, zero_add]
    have hb := twistContrast_deriv_abs_lt t
    have hc := twistRadial_mul_contrast_abs_le x y
    have hd : |(twistRadial (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2)) * deriv twistContrast t| < 1 := by
      rw [abs_mul]
      have hr := mul_le_mul_of_nonneg_right hc (abs_nonneg (deriv twistContrast t))
      linarith
    rw [show twistRadial (x ^ 2 + y ^ 2) * (deriv twistContrast t * (x ^ 2 - y ^ 2)) =
      (twistRadial (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2)) * deriv twistContrast t by ring]
    linarith [(abs_lt.mp hd).1]
  rw [twistContrast_deriv_eq_zero (le_of_not_ge ht), zero_mul, add_zero]
  rcases h with ht' | hs
  · linarith [mul_nonneg (twistRadial_nonneg (s := x ^ 2 + y ^ 2)) ((twistTime_deriv_lower t).2 ht')]
  · have hsqrt : 4 < Real.sqrt (1 + (x ^ 2 + y ^ 2)) := by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
    have hr : twistRadial (x ^ 2 + y ^ 2) < 1 / 4 :=
      twistRadial_le_inv_sqrt.trans_lt (div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt)
    have hp := mul_le_mul_of_nonneg_left (twistTime_deriv_lower t).1
      (twistRadial_nonneg (s := x ^ 2 + y ^ 2))
    linarith


private lemma twistLift_eq_inner {t x y : ℝ} (ht : t ^ 2 ≤ 4) (hs : x ^ 2 + y ^ 2 ≤ 16) :
    twistLift (t, x, y) = innerProfile twistTime (t, x, y) := by
  have hRad : Real.smoothTransition ((25 - (x ^ 2 + y ^ 2)) / 9) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hK : twistContrast t = 2 := by
    unfold twistContrast
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  change t + (Real.smoothTransition ((25 - (x ^ 2 + y ^ 2)) / 9) /
    Real.sqrt (1 + (x ^ 2 + y ^ 2))) * (twistTime t + twistContrast t * (x ^ 2 - y ^ 2)) = _
  unfold innerProfile
  simp only [Prod.fst, Prod.snd]
  rw [hRad, hK, add_assoc 1, one_div, div_eq_mul_inv, mul_comm (Real.sqrt (1 + (x ^ 2 + y ^ 2)))⁻¹]

private lemma twistLift_deriv_x_eq_inner {t x y : ℝ} (ht : t ^ 2 ≤ 4)
    (hs : x ^ 2 + y ^ 2 < 16) :
    deriv (fun r : ℝ => twistLift (t, r, y)) x =
      deriv (fun r : ℝ => innerProfile twistTime (t, r, y)) x := by
  have hc : Continuous (fun r : ℝ => r ^ 2 + y ^ 2) := by fun_prop
  have he : (fun r : ℝ => twistLift (t, r, y)) =ᶠ[𝓝 x]
      fun r : ℝ => innerProfile twistTime (t, r, y) := by
    filter_upwards [hc.continuousAt (Iio_mem_nhds hs)] with r hr
    exact twistLift_eq_inner ht (le_of_lt hr)
  exact he.deriv_eq

private lemma twistLift_deriv_y_eq_inner {t x y : ℝ} (ht : t ^ 2 ≤ 4)
    (hs : x ^ 2 + y ^ 2 < 16) :
    deriv (fun r : ℝ => twistLift (t, x, r)) y =
      deriv (fun r : ℝ => innerProfile twistTime (t, x, r)) y := by
  have hc : Continuous (fun r : ℝ => x ^ 2 + r ^ 2) := by fun_prop
  have he : (fun r : ℝ => twistLift (t, x, r)) =ᶠ[𝓝 y]
      fun r : ℝ => innerProfile twistTime (t, x, r) := by
    filter_upwards [hc.continuousAt (Iio_mem_nhds hs)] with r hr
    exact twistLift_eq_inner ht (le_of_lt hr)
  exact he.deriv_eq

private theorem twistLift_critical_coordinates (z : BoxCoords) (hz : fderiv ℝ twistLift z = 0) :
    z.1 ^ 2 = 1 ∧ z.2.1 = 0 ∧ z.2.2 = 0 := by
  obtain ⟨t, x, y⟩ := z
  have hcomp (f : ℝ → BoxCoords) (r : ℝ) (hf : DifferentiableAt ℝ f r)
      (hfr : f r = (t, x, y)) : deriv (twistLift ∘ f) r = 0 := by
    have ht := (twistLift_smooth.differentiable (by simp) (f r)).hasFDerivAt
    rw [hfr, hz] at ht
    have hk : HasFDerivAt twistLift 0 (f r) := hfr ▸ ht
    simpa using (hk.comp_hasDerivAt r hf.hasDerivAt).deriv
  have hd₀ := hcomp (fun r => (r, x, y)) t (by fun_prop) rfl
  have hd₁ := hcomp (fun r => (t, r, y)) x (by fun_prop) rfl
  have hd₂ := hcomp (fun r => (t, x, r)) y (by fun_prop) rfl
  change deriv (fun r : ℝ => twistLift (r, x, y)) t = 0 at hd₀
  change deriv (fun r : ℝ => twistLift (t, r, y)) x = 0 at hd₁
  change deriv (fun r : ℝ => twistLift (t, x, r)) y = 0 at hd₂
  have ht : t ^ 2 < 9 / 4 :=
    lt_of_not_ge fun h => (twistLift_deriv_t_pos_outside t x y (Or.inl h)).ne' hd₀
  have hs : x ^ 2 + y ^ 2 < 16 :=
    lt_of_not_ge fun h => (twistLift_deriv_t_pos_outside t x y (Or.inr h)).ne' hd₀
  have ht' : |t| < 3 / 2 := by
    have h : t ^ 2 < (3 / 2 : ℝ) ^ 2 := by linarith
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] using (sq_lt_sq.mp h)
  have ht₂ : t ^ 2 ≤ 4 := by linarith
  rw [twistLift_deriv_x_eq_inner ht₂ hs] at hd₁
  rw [twistLift_deriv_y_eq_inner ht₂ hs] at hd₂
  have htMem : t ∈ Icc (-2 : ℝ) 2 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp ht'
    exact ⟨by linarith, by linarith⟩
  have hxy : x = 0 ∧ y = 0 := by
    by_contra h
    rcases innerProfile_transverse_noncritical twistTime t x y (twistTime_abs_le t htMem)
      (not_and_or.mp h) with hn | hn
    · exact hn hd₁
    · exact hn hd₂
  obtain ⟨rfl, rfl⟩ := hxy
  rw [(twistLift_axis_hasDerivAt t ht').deriv] at hd₀
  exact ⟨by linarith, rfl, rfl⟩

private theorem twistLift_critical_phase (z : BoxCoords)
    (hz : fderiv ℝ twistLift z = 0) : (twistLift z : AngularCircle) = 0 := by
  obtain ⟨t, x, y⟩ := z
  obtain ⟨ht, hx, hy⟩ := twistLift_critical_coordinates (t, x, y) hz
  change t ^ 2 = 1 at ht
  change x = 0 at hx
  change y = 0 at hy
  subst x
  subst y
  have ht₂ : t ^ 2 ≤ 4 := by linarith
  have htEq : t = 1 ∨ t = -1 := by
    have h : (t - 1) * (t + 1) = 0 := by nlinarith only [ht]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [twistLift_eq_inner ht₂ (by norm_num : (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 16)]
  have hb : twistTimeBump t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  change ((t + (t * (t ^ 2 - 4) * twistTimeBump t + 2 * (0 ^ 2 - 0 ^ 2)) /
    Real.sqrt (1 + 0 ^ 2 + 0 ^ 2) : ℝ) : AngularCircle) = 0
  rw [hb]
  rcases htEq with rfl | rfl
  · have hc : ((-2 : ℝ) : AngularCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨-2, by norm_num⟩
    convert hc using 2 <;> norm_num
  · have hc : ((2 : ℝ) : AngularCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨2, by norm_num⟩
    convert hc using 2 <;> norm_num

private theorem twistLift_half_regular (z : BoxCoords)
    (hz : (twistLift z : AngularCircle) = ((1 / 2 : ℝ) : AngularCircle)) :
    fderiv ℝ twistLift z ≠ 0 := by
  intro hd
  have hθ := (twistLift_critical_phase z hd).symm.trans hz
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hθ.symm
  have hk' : (k : ℝ) = 1 / 2 := by simpa [zsmul_eq_mul] using hk
  have hlo : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hhi : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  omega


private noncomputable def directionalPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (v : E) : E → ℝ := fun x => fderiv ℝ F x v

private theorem directionalPartial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (v : E) :
    ContDiff ℝ ∞ (directionalPartial F v) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem directionalPartial_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (x v w : E) :
    directionalPartial (directionalPartial F v) w x =
      directionalPartial (directionalPartial F w) v x := by
  have hc : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x := hc.differentiable (by simp) x
  unfold directionalPartial
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const w)]
  simpa using hF.contDiffAt.isSymmSndFDerivAt
    (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω)) w v

private noncomputable def divergence3 (V : E3 → E3) (x : E3) : ℝ :=
  ∑ i : Fin 3, directionalPartial (fun y => V y i) (PiLp.single 2 i 1) x

private theorem divergence3_add {V W : E3 → E3} (hV : Differentiable ℝ V)
    (hW : Differentiable ℝ W) (x : E3) :
    divergence3 (fun y => V y + W y) x = divergence3 V x + divergence3 W x := by
  unfold divergence3 directionalPartial
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hproj : Differentiable ℝ (fun y : E3 => y i) :=
    ((contDiff_apply ℝ ℝ i).comp PiLp.contDiff_ofLp :
      ContDiff ℝ ∞ (fun y : E3 => y i)).differentiable (by simp)
  simp only [PiLp.add_apply]
  have hVi : DifferentiableAt ℝ (fun y => V y i) x := (hproj.comp hV) x
  have hWi : DifferentiableAt ℝ (fun y => W y i) x := (hproj.comp hW) x
  change (fderiv ℝ ((fun y => V y i) + (fun y => W y i)) x) _ = _
  rw [fderiv_add hVi hWi, ContinuousLinearMap.add_apply]

private theorem divergence3_const (b x : E3) : divergence3 (fun _ => b) x = 0 := by
  simp [divergence3, directionalPartial]

private theorem divergence3_smul_const {F : E3 → ℝ} (hF : Differentiable ℝ F)
    (b x : E3) :
    divergence3 (fun y => F y • b) x = directionalPartial F b x := by
  unfold divergence3 directionalPartial
  have hf (i : Fin 3) : (fun y : E3 => (F y • b) i) = fun y => F y * b i := by
    funext y
    simp [PiLp.smul_apply, smul_eq_mul]
  simp_rw [hf, fderiv_mul_const (hF x), ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hb : (∑ i : Fin 3, b i • PiLp.single 2 i 1) = b := by
    ext j
    simp [PiLp.smul_apply, PiLp.single_apply, Pi.single_apply, smul_eq_mul]
  calc
    _ = fderiv ℝ F x (∑ i : Fin 3, b i • PiLp.single 2 i 1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    _ = _ := by rw [hb]

private noncomputable def solenoidalPair (F : E3 → ℝ) (v w : E3) (x : E3) : E3 :=
  directionalPartial F w x • v + directionalPartial F (-v) x • w

private theorem solenoidalPair_smooth {F : E3 → ℝ} (hF : ContDiff ℝ ∞ F) (v w : E3) :
    ContDiff ℝ ∞ (solenoidalPair F v w) :=
  ((directionalPartial_smooth hF w).smul contDiff_const).add
    ((directionalPartial_smooth hF (-v)).smul contDiff_const)

private theorem directionalPartial_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (v : E) : directionalPartial F (-v) = -directionalPartial F v := by
  funext x
  simp [directionalPartial]

private theorem divergence3_solenoidalPair {F : E3 → ℝ} (hF : ContDiff ℝ ∞ F) (v w x : E3) :
    divergence3 (solenoidalPair F v w) x = 0 := by
  have hFw := (directionalPartial_smooth hF w).differentiable (by simp)
  have hFv := (directionalPartial_smooth hF (-v)).differentiable (by simp)
  have hA : Differentiable ℝ (fun y => directionalPartial F w y • v) :=
    hFw.smul (differentiable_const v)
  have hB : Differentiable ℝ (fun y => directionalPartial F (-v) y • w) :=
    hFv.smul (differentiable_const w)
  unfold solenoidalPair
  rw [divergence3_add hA hB,
    divergence3_smul_const hFw, divergence3_smul_const hFv,
    directionalPartial_commute hF x w v, directionalPartial_neg]
  unfold directionalPartial
  rw [fderiv_neg, ContinuousLinearMap.neg_apply, add_neg_cancel]

private noncomputable def extendFromTwistTube {A : Type*} (F : BoxCoords → A) (a : A)
    (p : Torus3.{u}) : A := by
  classical
  exact if h : p ∈ twistTubeMap.{u} '' twistTube then F (Classical.choose h) else a

private theorem extendFromTwistTube_eq {A : Type*} (F : BoxCoords → A) (a : A)
    {z : BoxCoords} (hz : z ∈ twistTube) :
    extendFromTwistTube F a (twistTubeMap.{u} z) = F z := by
  unfold extendFromTwistTube
  have h : twistTubeMap.{u} z ∈ twistTubeMap.{u} '' twistTube := mem_image_of_mem _ hz
  rw [dif_pos h]
  exact congrArg F (twistTubeMap_injOn (Classical.choose_spec h).1 hz (Classical.choose_spec h).2)

private theorem extendFromTwistTube_eq_outside {A : Type*} (F : BoxCoords → A) (a : A)
    {K : Set BoxCoords} (hF : ∀ z ∉ K, F z = a)
    {p : Torus3.{u}} (hp : p ∉ twistTubeMap.{u} '' K) :
    extendFromTwistTube F a p = a := by
  unfold extendFromTwistTube
  split
  · rename_i h
    apply hF
    exact fun hk => hp ⟨Classical.choose h, hk, (Classical.choose_spec h).2⟩
  · rfl

private theorem extendFromTwistTube_comp_eventuallyEq {A : Type*}
    (F : BoxCoords → A) (a : A) {z : BoxCoords} (hz : z ∈ twistTube) :
    (extendFromTwistTube.{u} F a ∘ torusQuotient.{u}) =ᶠ[𝓝 (twistAffine z)] F ∘ twistAffineInv := by
  have hz' : twistAffineInv (twistAffine z) ∈ twistTube := by
    rw [show twistAffineInv (twistAffine z) = z from twistAffineHomeomorph.left_inv z]
    exact hz
  filter_upwards [twistAffineHomeomorph.symm.continuous.continuousAt
    (twistTube_open.mem_nhds hz')] with y hy
  change twistAffineInv y ∈ twistTube at hy
  change extendFromTwistTube F a (torusQuotient y) = F (twistAffineInv y)
  rw [← extendFromTwistTube_eq F a hy]
  congr 1
  unfold twistTubeMap
  change torusQuotient y = torusQuotient (twistAffine (twistAffineInv y))
  rw [show twistAffine (twistAffineInv y) = y from twistAffineHomeomorph.right_inv y]

private theorem extendFromTwistTube_comp_smooth {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {F : BoxCoords → A} (hF : ContDiff ℝ ∞ F) (a : A)
    {K : Set BoxCoords} (hK : IsCompact K) (hKT : K ⊆ twistTube)
    (hzero : ∀ z ∉ K, F z = a) :
    ContDiff ℝ ∞ (extendFromTwistTube.{u} F a ∘ torusQuotient.{u}) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : torusQuotient.{u} x ∈ twistTubeMap.{u} '' K
  · obtain ⟨z, hz, hzx⟩ := hx
    let d := twistAffine z - x
    have hd : torusQuotient.{u} d = 0 := by
      dsimp [d]
      rw [map_sub, show torusQuotient (twistAffine z) = torusQuotient x from hzx, sub_self]
    have hxd : x + d = twistAffine z := by dsimp [d]; abel
    have hs : ContDiff ℝ ∞ (fun y => twistAffineInv (y + d)) :=
      twistAffineInv_smooth.comp (contDiff_id.add contDiff_const)
    apply (hF.comp hs).contDiffAt.congr_of_eventuallyEq
    have he := extendFromTwistTube_comp_eventuallyEq.{u} F a (hKT hz)
    rw [← hxd] at he
    filter_upwards [(continuous_id.add continuous_const).continuousAt he] with y hy
    change extendFromTwistTube F a (torusQuotient (y + d)) = F (twistAffineInv (y + d)) at hy
    rwa [map_add, hd, add_zero] at hy
  · have hc := (hK.image twistTubeMap.continuous).isClosed
    have hnear : ∀ᶠ y in 𝓝 x, torusQuotient.{u} y ∉ twistTubeMap.{u} '' K :=
      torusQuotient_covering.continuous.continuousAt (hc.isOpen_compl.mem_nhds hx)
    apply (contDiffAt_const (c := a)).congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    exact extendFromTwistTube_eq_outside F a hzero hy

private noncomputable def twistedRealLift (y : E3) : ℝ :=
  y 0 + extendFromTwistTube.{u} twistCorrectionFun 0 (torusQuotient.{u} y)

private theorem twistedRealLift_eq_in_tube {z : BoxCoords} (hz : z ∈ twistTube) :
    twistedRealLift.{u} =ᶠ[𝓝 (twistAffine z)] twistLift ∘ twistAffineInv := by
  filter_upwards [extendFromTwistTube_comp_eventuallyEq.{u} twistCorrectionFun 0 hz] with y hy
  change extendFromTwistTube twistCorrectionFun 0 (torusQuotient y) =
    twistCorrectionFun (twistAffineInv y) at hy
  exact congrArg (fun a : ℝ => y 0 + a) hy

private theorem twistCorrectionFun_eq_zero_outside {z : BoxCoords} (hz : z ∉ twistSupport) :
    twistCorrectionFun z = 0 := by
  apply twistCorrection_eq_zero_of_outside
  by_contra! h
  exact hz ⟨⟨(abs_lt.mp h.1).1.le, (abs_lt.mp h.1).2.le⟩,
    ⟨(abs_lt.mp h.2.1).1.le, (abs_lt.mp h.2.1).2.le⟩,
    ⟨(abs_lt.mp h.2.2).1.le, (abs_lt.mp h.2.2).2.le⟩⟩

private theorem twistedRealLift_eq_outside {y : E3}
    (hy : torusQuotient.{u} y ∉ twistTubeMap.{u} '' twistSupport) :
    twistedRealLift.{u} =ᶠ[𝓝 y] fun w : E3 => w 0 := by
  have hK : IsCompact twistSupport :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc := (hK.image twistTubeMap.continuous).isClosed
  filter_upwards [torusQuotient_covering.continuous.continuousAt (hc.isOpen_compl.mem_nhds hy)] with w hw
  change w 0 + extendFromTwistTube twistCorrectionFun 0 (torusQuotient w) = w 0
  rw [extendFromTwistTube_eq_outside _ _ (fun _ hz => twistCorrectionFun_eq_zero_outside hz) hw,
    add_zero]

private theorem twistedRealLift_smooth : ContDiff ℝ ∞ twistedRealLift.{u} :=
  (euclidean_coord_smooth 0).add (extendFromTwistTube_comp_smooth.{u}
    twistCorrection_smooth 0 (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    twistSupport_subset_tube (fun _ hz => twistCorrectionFun_eq_zero_outside hz))

private theorem twistedRealLift_fderiv_periodic {d : E3} (hd : torusQuotient.{u} d = 0) (y : E3) :
    fderiv ℝ twistedRealLift.{u} (y + d) = fderiv ℝ twistedRealLift.{u} y := by
  have he : (fun x : E3 => twistedRealLift.{u} (x + d)) =
      fun x => twistedRealLift.{u} x + d 0 := by
    funext x
    unfold twistedRealLift
    rw [map_add, hd, add_zero, PiLp.add_apply]
    ring
  rw [← fderiv_comp_add_right, he, fderiv_add_const]


private theorem laplaceTimesDensity_congr_lift (G : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    {U W : E3 → ℝ} {y : E3} (h : U =ᶠ[𝓝 y] W) :
    laplaceTimesDensity G U y = laplaceTimesDensity G W y := by
  unfold laplaceTimesDensity
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (fun z : E3 => Real.sqrt (G z).det *
      ∑ j : Fin 3, ((G z)⁻¹) i j * fderiv ℝ U z (PiLp.single 2 j 1)) =ᶠ[𝓝 y]
      fun z : E3 => Real.sqrt (G z).det *
        ∑ j : Fin 3, ((G z)⁻¹) i j * fderiv ℝ W z (PiLp.single 2 j 1) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
    rw [hz]
  rw [he.fderiv_eq]

private theorem twistPhase_isHarmonic_of_global_lift (g : MetricOn Torus3.{u})
    (h : ∀ y : E3, laplaceTimesDensity (liftedTorusMetric g) twistedRealLift.{u} y = 0) :
    IsHarmonic g twistPhase.{u} := by
  apply twistPhase_isHarmonic_of_coordinate_laplace
  · intro z hz
    rw [← laplaceTimesDensity_congr_lift _ (twistedRealLift_eq_in_tube.{u} (twistSupport_subset_tube hz))]
    exact h _
  · intro y hy
    rw [← laplaceTimesDensity_congr_lift _ (twistedRealLift_eq_outside.{u} hy)]
    exact h _


private noncomputable def twistRadialCut (s : ℝ) : ℝ :=
  Real.smoothTransition ((25 - s) / 9)

private noncomputable def twistFluxTimeCut (t : ℝ) : ℝ :=
  Real.smoothTransition ((108 ^ 2 - t ^ 2) / (108 ^ 2 - 104 ^ 2))

private noncomputable def twistSaddleTimeCut (t : ℝ) : ℝ :=
  Real.smoothTransition ((9 - t ^ 2) / 5)

private noncomputable def twistFluxPotentials (boost saddle : ℝ) (z : BoxCoords) : BoxCoords :=
  let t := z.1
  let x := z.2.1
  let y := z.2.2
  let s := twistRadiusSq z
  let c := twistRadialCut s
  let R := c * (deriv twistTime t / (1 + Real.sqrt (1 + s)) -
    (boost - 1) * twistFluxTimeCut t / 2)
  (x * R, y * R, saddle * twistSaddleTimeCut t * x * y * c)

private theorem twistFluxPotentials_smooth (boost saddle : ℝ) :
    ContDiff ℝ ∞ (twistFluxPotentials boost saddle) := by
  have hs : ContDiff ℝ ∞ twistRadiusSq := by unfold twistRadiusSq; fun_prop
  have hχ : ContDiff ℝ ∞ twistRadialCut :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψ : ContDiff ℝ ∞ twistFluxTimeCut :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hη : ContDiff ℝ ∞ twistSaddleTimeCut :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hdh : ContDiff ℝ ∞ (deriv twistTime) := by
    rw [← show (fun t => fderiv ℝ twistTime t 1) = deriv twistTime from
      funext fun t => fderiv_apply_one_eq_deriv]
    exact directionalPartial_smooth twistTime_smooth 1
  have hroot : ContDiff ℝ ∞ (fun z : BoxCoords => Real.sqrt (1 + twistRadiusSq z)) :=
    (contDiff_const.add hs).sqrt fun z => ne_of_gt (by linarith [twistRadiusSq_nonneg z])
  have hR : ContDiff ℝ ∞ (fun z : BoxCoords =>
      twistRadialCut (twistRadiusSq z) *
      (deriv twistTime z.1 / (1 + Real.sqrt (1 + twistRadiusSq z)) -
        (boost - 1) * twistFluxTimeCut z.1 / 2)) :=
    (hχ.comp hs).mul (((hdh.comp contDiff_fst).div (contDiff_const.add hroot)
      (fun _ => by positivity)).sub ((contDiff_const.mul (hψ.comp contDiff_fst)).div_const _))
  unfold twistFluxPotentials
  exact ((contDiff_fst.comp contDiff_snd).mul hR).prodMk
    (((contDiff_snd.comp contDiff_snd).mul hR).prodMk
      ((((contDiff_const.mul (hη.comp contDiff_fst)).mul (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_snd.comp contDiff_snd)).mul (hχ.comp hs)))

private def twistFluxSupport : Set BoxCoords :=
  Icc (-108) 108 ×ˢ (Icc (-5) 5 ×ˢ Icc (-5) 5)

private theorem twistFluxSupport_subset_tube : twistFluxSupport ⊆ twistTube := by
  rintro ⟨t, x, y⟩ ⟨ht, hx, hy⟩
  exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

private theorem twistFluxPotentials_eq_zero_outside (boost saddle : ℝ) {z : BoxCoords}
    (hz : z ∉ twistFluxSupport) : twistFluxPotentials boost saddle z = 0 := by
  obtain ⟨t, x, y⟩ := z
  have hout : 108 ≤ |t| ∨ 5 ≤ |x| ∨ 5 ≤ |y| := by
    by_contra! h
    exact hz ⟨⟨(abs_lt.mp h.1).1.le, (abs_lt.mp h.1).2.le⟩,
      ⟨(abs_lt.mp h.2.1).1.le, (abs_lt.mp h.2.1).2.le⟩,
      ⟨(abs_lt.mp h.2.2).1.le, (abs_lt.mp h.2.2).2.le⟩⟩
  rcases hout with ht | hxy
  · have ht' : (108 : ℝ) ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by simpa using ht)
    have hh := twistTime_deriv_of_four_le (show 4 ≤ t ^ 2 by linarith)
    have hψ : twistFluxTimeCut t = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hη : twistSaddleTimeCut t = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [twistFluxPotentials, hh, hψ, hη]
  · have hs : 25 ≤ twistRadiusSq (t, x, y) := by
      unfold twistRadiusSq
      rcases hxy with hx | hy
      · have hx' : (5 : ℝ) ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (by simpa using hx)
        change 25 ≤ x ^ 2 + y ^ 2
        linarith [sq_nonneg y]
      · have hy' : (5 : ℝ) ^ 2 ≤ y ^ 2 := sq_le_sq.mpr (by simpa using hy)
        change 25 ≤ x ^ 2 + y ^ 2
        linarith [sq_nonneg x]
    have hχ : twistRadialCut (twistRadiusSq (t, x, y)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [twistFluxPotentials, hχ, zero_mul, mul_zero]
    rfl

private noncomputable def liftedFluxPotentials (boost saddle : ℝ) (y : E3) : BoxCoords :=
  extendFromTwistTube.{u} (twistFluxPotentials boost saddle) 0 (torusQuotient.{u} y)

private theorem liftedFluxPotentials_smooth (boost saddle : ℝ) :
    ContDiff ℝ ∞ (liftedFluxPotentials.{u} boost saddle) :=
  extendFromTwistTube_comp_smooth.{u} (twistFluxPotentials_smooth boost saddle) 0
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) twistFluxSupport_subset_tube
    (fun _ hz => twistFluxPotentials_eq_zero_outside boost saddle hz)

private noncomputable def twistTimeDirection : E3 := WithLp.toLp 2 ![1, 1 / 1000, 0]
private noncomputable def twistXDirection : E3 := WithLp.toLp 2 ![0, 1 / 20000, 0]
private noncomputable def twistYDirection : E3 := WithLp.toLp 2 ![0, 0, 1 / 20000]

private noncomputable def twistFlux (boost saddle : ℝ) (y : E3) : E3 :=
  let P := liftedFluxPotentials.{u} boost saddle
  boost • twistTimeDirection +
    (solenoidalPair (fun w => (P w).1) twistTimeDirection twistXDirection y +
      (solenoidalPair (fun w => (P w).2.1) twistTimeDirection twistYDirection y +
        solenoidalPair (fun w => (P w).2.2) twistXDirection twistYDirection y))

private theorem twistFlux_smooth (boost saddle : ℝ) :
    ContDiff ℝ ∞ (twistFlux.{u} boost saddle) := by
  have h := liftedFluxPotentials_smooth.{u} boost saddle
  exact contDiff_const.add
    ((solenoidalPair_smooth h.fst _ _).add
      ((solenoidalPair_smooth h.snd.fst _ _).add (solenoidalPair_smooth h.snd.snd _ _)))

private theorem twistFlux_divergence (boost saddle : ℝ) (y : E3) :
    divergence3 (twistFlux.{u} boost saddle) y = 0 := by
  have h := liftedFluxPotentials_smooth.{u} boost saddle
  have hP := solenoidalPair_smooth h.fst twistTimeDirection twistXDirection
  have hQ := solenoidalPair_smooth h.snd.fst twistTimeDirection twistYDirection
  have hW := solenoidalPair_smooth h.snd.snd twistXDirection twistYDirection
  have hd (F : E3 → E3) (hF : ContDiff ℝ ∞ F) : Differentiable ℝ F :=
    hF.differentiable (by simp)
  unfold twistFlux
  rw [divergence3_add (differentiable_const _) (hd _ (hP.add (hQ.add hW))),
    divergence3_add (hd _ hP) (hd _ (hQ.add hW)), divergence3_add (hd _ hQ) (hd _ hW),
    divergence3_const, divergence3_solenoidalPair h.fst,
    divergence3_solenoidalPair h.snd.fst, divergence3_solenoidalPair h.snd.snd]
  norm_num


private theorem periodic_fderiv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (F : E3 → A) {d : E3} (hF : ∀ y, F (y + d) = F y) (y : E3) :
    fderiv ℝ F (y + d) = fderiv ℝ F y := by
  rw [← fderiv_comp_add_right, funext hF]

private theorem twistFlux_periodic (boost saddle : ℝ) {d : E3}
    (hd : torusQuotient.{u} d = 0) (y : E3) :
    twistFlux.{u} boost saddle (y + d) = twistFlux.{u} boost saddle y := by
  have hp (w : E3) : liftedFluxPotentials.{u} boost saddle (w + d) =
      liftedFluxPotentials.{u} boost saddle w := by
    unfold liftedFluxPotentials
    rw [map_add, hd, add_zero]
  dsimp only [twistFlux, solenoidalPair, directionalPartial]
  rw [periodic_fderiv _ (fun w => congrArg Prod.fst (hp w)) y,
    periodic_fderiv _ (fun w => congrArg (fun z : BoxCoords => z.2.1) (hp w)) y,
    periodic_fderiv _ (fun w => congrArg (fun z : BoxCoords => z.2.2) (hp w)) y]

private theorem twistFlux_eq_outside (boost saddle : ℝ) {y : E3}
    (hy : torusQuotient.{u} y ∉ twistTubeMap.{u} '' twistFluxSupport) :
    twistFlux.{u} boost saddle y = boost • twistTimeDirection := by
  have hK : IsCompact twistFluxSupport :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc := (hK.image twistTubeMap.continuous).isClosed
  have he : liftedFluxPotentials.{u} boost saddle =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [torusQuotient_covering.continuous.continuousAt (hc.isOpen_compl.mem_nhds hy)] with w hw
    exact extendFromTwistTube_eq_outside _ _ (fun _ hz => twistFluxPotentials_eq_zero_outside boost saddle hz) hw
  have hP : (fun w => (liftedFluxPotentials.{u} boost saddle w).1) =ᶠ[𝓝 y] fun _ => 0 :=
    he.fun_comp Prod.fst
  have hQ : (fun w => (liftedFluxPotentials.{u} boost saddle w).2.1) =ᶠ[𝓝 y] fun _ => 0 :=
    he.fun_comp (fun z : BoxCoords => z.2.1)
  have hW : (fun w => (liftedFluxPotentials.{u} boost saddle w).2.2) =ᶠ[𝓝 y] fun _ => 0 :=
    he.fun_comp (fun z : BoxCoords => z.2.2)
  simp only [twistFlux, solenoidalPair, directionalPartial, hP.fderiv_eq, hQ.fderiv_eq, hW.fderiv_eq,
    fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_smul, add_zero]

private theorem exists_boost_on_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {base gain : X → ℝ}
    (hb : Continuous base) (hg : Continuous gain) (hn : ∀ z ∈ K, 0 ≤ gain z)
    (hp : ∀ z ∈ K, gain z = 0 → 0 < base z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, 0 < base z + B * gain z := by
  let L := K ∩ base ⁻¹' Iic 0
  have hL : IsCompact L := hK.inter_right (isClosed_Iic.preimage hb)
  by_cases hne : L.Nonempty
  · obtain ⟨q, hq, hmin⟩ := hL.exists_isMinOn hne hg.continuousOn
    obtain ⟨w, hw, hbase⟩ := hL.exists_isMinOn hne hb.continuousOn
    have hpq : 0 < gain q := lt_of_le_of_ne (hn q hq.1) (fun he => (not_lt_of_ge hq.2) (hp q hq.1 he.symm))
    let B := (1 - base w) / gain q
    have hB : 0 ≤ B := div_nonneg (by linarith [show base w ≤ 0 from hw.2]) hpq.le
    have hBq : B * gain q = 1 - base w := div_mul_cancel₀ _ hpq.ne'
    refine ⟨B, hB, fun z hz => ?_⟩
    by_cases hz' : z ∈ L
    · have hgain' : gain q ≤ gain z := hmin hz'
      have hle := mul_le_mul_of_nonneg_left hgain' hB
      rw [hBq] at hle
      have hbase' : base w ≤ base z := hbase hz'
      linarith
    · have hzbase : 0 < base z := lt_of_not_ge (fun h => hz' ⟨hz, h⟩)
      linarith [mul_nonneg hB (hn z hz)]
  · refine ⟨0, le_rfl, fun z hz => ?_⟩
    rw [zero_mul, add_zero]
    exact lt_of_not_ge (fun h => hne ⟨z, hz, h⟩)


private noncomputable def boxTimeDirection : BoxCoords := (1, 0, 0)
private noncomputable def boxXDirection : BoxCoords := (0, 1, 0)
private noncomputable def boxYDirection : BoxCoords := (0, 0, 1)

private noncomputable def boxLinearPart (z : BoxCoords) : E3 :=
  z.1 • twistTimeDirection + (z.2.1 • twistXDirection + z.2.2 • twistYDirection)

private theorem twistAffine_line (z v : BoxCoords) (r : ℝ) :
    twistAffine (z + r • v) = twistAffine z + r • boxLinearPart v := by
  ext i
  fin_cases i <;> simp [boxLinearPart, twistAffine, twistTimeDirection, twistXDirection,
    twistYDirection, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> ring

private theorem twistAffineInv_line (z v : BoxCoords) (r : ℝ) :
    twistAffineInv (twistAffine z + r • boxLinearPart v) = z + r • v := by
  rw [← twistAffine_line]
  exact twistAffineHomeomorph.left_inv _

private theorem directionalPartial_eq_line_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {z v : E} (hF : DifferentiableAt ℝ F z) :
    directionalPartial F v z = deriv (fun r : ℝ => F (z + r • v)) 0 := by
  have hv : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hF' : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • v) := by simpa using hF.hasFDerivAt
  have h := hF'.comp_hasDerivAt 0 hv
  exact h.deriv.symm

private theorem directionalPartial_twistAffine (F : BoxCoords → ℝ)
    (hF : Differentiable ℝ F) (z v : BoxCoords) :
    directionalPartial (F ∘ twistAffineInv) (boxLinearPart v) (twistAffine z) =
      directionalPartial F v z := by
  rw [directionalPartial_eq_line_deriv ((hF.comp (twistAffineInv_smooth.differentiable (by simp))) _),
    directionalPartial_eq_line_deriv (hF z)]
  congr 1
  funext r
  exact congrArg F (twistAffineInv_line z v r)

private theorem boxLinearPart_time : boxLinearPart boxTimeDirection = twistTimeDirection := by
  simp [boxLinearPart, boxTimeDirection]

private theorem boxLinearPart_x : boxLinearPart boxXDirection = twistXDirection := by
  simp [boxLinearPart, boxXDirection]

private theorem boxLinearPart_y : boxLinearPart boxYDirection = twistYDirection := by
  simp [boxLinearPart, boxYDirection]

private theorem liftedFluxPotential_partial (boost saddle : ℝ) {z : BoxCoords}
    (hz : z ∈ twistTube) {p : BoxCoords → ℝ} (hp : Differentiable ℝ p) (v : BoxCoords) :
    directionalPartial (p ∘ liftedFluxPotentials.{u} boost saddle) (boxLinearPart v)
      (twistAffine z) = directionalPartial (p ∘ twistFluxPotentials boost saddle) v z := by
  have he := (extendFromTwistTube_comp_eventuallyEq.{u}
    (twistFluxPotentials boost saddle) 0 hz).fun_comp p
  change p ∘ liftedFluxPotentials.{u} boost saddle =ᶠ[𝓝 (twistAffine z)]
    (p ∘ twistFluxPotentials boost saddle) ∘ twistAffineInv at he
  unfold directionalPartial
  rw [he.fderiv_eq]
  exact directionalPartial_twistAffine _
    (hp.comp ((twistFluxPotentials_smooth boost saddle).differentiable (by simp))) z v

private theorem twistFlux_in_tube (boost saddle : ℝ) {z : BoxCoords} (hz : z ∈ twistTube) :
    let P := Prod.fst ∘ twistFluxPotentials boost saddle
    let Q := (fun w : BoxCoords => w.2.1) ∘ twistFluxPotentials boost saddle
    let W := (fun w : BoxCoords => w.2.2) ∘ twistFluxPotentials boost saddle
    twistFlux.{u} boost saddle (twistAffine z) =
      boxLinearPart (boost + directionalPartial P boxXDirection z + directionalPartial Q boxYDirection z,
        directionalPartial W boxYDirection z - directionalPartial P boxTimeDirection z,
        -directionalPartial Q boxTimeDirection z - directionalPartial W boxXDirection z) := by
  have hP := liftedFluxPotential_partial.{u} boost saddle hz (p := Prod.fst) differentiable_fst
  have hQ := liftedFluxPotential_partial.{u} boost saddle hz (p := fun w => w.2.1)
    (differentiable_fst.comp differentiable_snd)
  have hW := liftedFluxPotential_partial.{u} boost saddle hz (p := fun w => w.2.2)
    (differentiable_snd.comp differentiable_snd)
  have hPx := hP boxXDirection
  have hPt := hP boxTimeDirection
  have hQy := hQ boxYDirection
  have hQt := hQ boxTimeDirection
  have hWy := hW boxYDirection
  have hWx := hW boxXDirection
  simp only [boxLinearPart_time, boxLinearPart_x, boxLinearPart_y,
    Function.comp_def] at hPx hPt hQy hQt hWy hWx
  dsimp only [twistFlux, solenoidalPair, Function.comp_def, boxLinearPart, Prod.fst, Prod.snd]
  simp only [directionalPartial_neg, Pi.neg_apply, neg_smul, hPx, hPt, hQy, hQt, hWy, hWx,
    add_smul, sub_smul]
  abel

private theorem twistedRealLift_partial_in_tube {z v : BoxCoords} (hz : z ∈ twistTube) :
    directionalPartial twistedRealLift.{u} (boxLinearPart v) (twistAffine z) =
      directionalPartial twistLift v z := by
  unfold directionalPartial
  rw [(twistedRealLift_eq_in_tube.{u} hz).fderiv_eq]
  exact directionalPartial_twistAffine _ (twistLift_smooth.differentiable (by simp)) z v



open Matrix
namespace TorusTwister

noncomputable def metricOfDensity (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := A.det • A⁻¹

theorem metricOfDensity_posDef {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) :
    (metricOfDensity A).PosDef :=
  hA.inv.smul hA.det_pos

noncomputable def densityOfFlux (a v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (a ⬝ᵥ v)⁻¹ • vecMulVec v v + ((a ⬝ᵥ a) • 1 - vecMulVec a a)

theorem densityOfFlux_mulVec (a v : Fin 3 → ℝ) (h : 0 < a ⬝ᵥ v) :
    densityOfFlux a v *ᵥ a = v := by
  rw [densityOfFlux, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, one_mulVec]
  simp only [op_smul_eq_smul, sub_self, add_zero]
  rw [dotProduct_comm v a, inv_smul_smul₀ h.ne']

theorem densityOfFlux_posDef (a v : Fin 3 → ℝ) (h : 0 < a ⬝ᵥ v) :
    (densityOfFlux a v).PosDef := by
  have ha : a ≠ 0 := by
    intro ha
    simp [ha] at h
  have hAA : 0 < a ⬝ᵥ a := by
    simpa using (dotProduct_self_star_pos_iff (v := a)).mpr ha
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [densityOfFlux, vecMulVec, Matrix.one_apply, eq_comm, mul_comm]
  intro w hw
  let t : ℝ := (a ⬝ᵥ w) / (a ⬝ᵥ a)
  let y := w - t • a
  have hty : t * (a ⬝ᵥ a) = a ⬝ᵥ w := by
    exact div_mul_cancel₀ _ hAA.ne'
  have hay : a ⬝ᵥ y = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hty, sub_self]
  have he : w = y + t • a := by simp [y]
  have hproj : (a ⬝ᵥ a) • w - (a ⬝ᵥ w) • a = (a ⬝ᵥ a) • y := by
    rw [← hty, mul_comm t, ← smul_smul, ← smul_sub]
  have hQ :
      star w ⬝ᵥ (densityOfFlux a v *ᵥ w) =
        (a ⬝ᵥ v)⁻¹ * (v ⬝ᵥ w)^2 + (a ⬝ᵥ a) * (y ⬝ᵥ y) := by
    rw [densityOfFlux, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec,
      vecMulVec_mulVec, vecMulVec_mulVec, one_mulVec]
    simp only [op_smul_eq_smul]
    rw [hproj, dotProduct_add, smul_smul, dotProduct_smul, dotProduct_smul]
    have hstar : star w = w := by ext i; rfl
    rw [hstar, dotProduct_comm w v]
    have hyw : w ⬝ᵥ y = y ⬝ᵥ y := by
      conv_lhs => rw [he]
      rw [add_dotProduct, smul_dotProduct, hay, smul_zero, add_zero]
    rw [hyw]
    simp only [smul_eq_mul]
    ring
  rw [hQ]
  have hfirst : 0 ≤ (a ⬝ᵥ v)⁻¹ * (v ⬝ᵥ w)^2 :=
    mul_nonneg (inv_pos.mpr h).le (sq_nonneg _)
  by_cases hy : y = 0
  · have ht : t ≠ 0 := by
      intro ht
      exact hw (by simp [he, hy, ht])
    have hvw : v ⬝ᵥ w ≠ 0 := by
      rw [he, hy, zero_add, dotProduct_smul, smul_eq_mul, dotProduct_comm v a]
      exact mul_ne_zero ht h.ne'
    rw [hy, dotProduct_zero, mul_zero, add_zero]
    exact mul_pos (inv_pos.mpr h) (sq_pos_of_ne_zero hvw)
  · have hYY : 0 < y ⬝ᵥ y := by
      simpa using (dotProduct_self_star_pos_iff (v := y)).mpr hy
    linarith [mul_pos hAA hYY]

theorem density_metricOfDensity (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : 0 < A.det) :
    Real.sqrt (metricOfDensity A).det • (metricOfDensity A)⁻¹ = A := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.ne'
  have huInv : IsUnit A⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact hu.inv
  have hdet : (metricOfDensity A).det = A.det ^ 2 := by
    rw [metricOfDensity, Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      Fintype.card_fin]
    field_simp
  rw [hdet, Real.sqrt_sq hA.le, metricOfDensity]
  letI := invertibleOfNonzero hA.ne'
  rw [Matrix.inv_smul A⁻¹ A.det huInv, Matrix.nonsing_inv_nonsing_inv A hu,
    invOf_eq_inv, smul_inv_smul₀ hA.ne']

theorem laplace_metricOfDensity
    (A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (u : E3 → ℝ) (y : E3)
    (hA : ∀ z, 0 < (A z).det) :
    laplaceTimesDensity (fun z => metricOfDensity (A z)) u y =
      ∑ i : Fin 3, fderiv ℝ (fun z : E3 =>
        ∑ j : Fin 3, A z i j * fderiv ℝ u z (PiLp.single 2 j 1)) y
          (PiLp.single 2 i 1) := by
  unfold laplaceTimesDensity
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext z
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  congr 1
  exact congrFun (congrFun (density_metricOfDensity (A z) (hA z)) i) j

theorem laplace_eq_divergence_of_flux
    (G A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (u : E3 → ℝ)
    (v : E3 → Fin 3 → ℝ) (y : E3)
    (hG : G =ᶠ[𝓝 y] fun z => metricOfDensity (A z))
    (hA : ∀ᶠ z in 𝓝 y, 0 < (A z).det)
    (hv : ∀ᶠ z in 𝓝 y,
      A z *ᵥ (fun j => fderiv ℝ u z (PiLp.single 2 j 1)) = v z) :
    laplaceTimesDensity G u y =
      ∑ i : Fin 3, fderiv ℝ (fun z => v z i) y (PiLp.single 2 i 1) := by
  unfold laplaceTimesDensity
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlocal :
      (fun z : E3 => Real.sqrt (G z).det *
        ∑ j : Fin 3, ((G z)⁻¹) i j * fderiv ℝ u z (PiLp.single 2 j 1)) =ᶠ[𝓝 y]
        fun z => v z i := by
    filter_upwards [hG, hA, hv] with z hzG hzA hzv
    have hentry (j : Fin 3) :
        Real.sqrt (G z).det * ((G z)⁻¹) i j = A z i j := by
      rw [hzG]
      exact congrFun (congrFun (density_metricOfDensity (A z) hzA) i) j
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, hentry]
    exact congrFun hzv i
  rw [hlocal.fderiv_eq]

theorem laplace_eq_zero_of_linear_flux
    (G A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (u : E3 → ℝ)
    (V : E3 →L[ℝ] (Fin 3 → ℝ)) (y : E3)
    (hG : G =ᶠ[𝓝 y] fun z => metricOfDensity (A z))
    (hA : ∀ᶠ z in 𝓝 y, 0 < (A z).det)
    (hV : ∀ᶠ z in 𝓝 y,
      A z *ᵥ (fun j => fderiv ℝ u z (PiLp.single 2 j 1)) = V z)
    (htrace : ∑ i : Fin 3, V (PiLp.single 2 i 1) i = 0) :
    laplaceTimesDensity G u y = 0 := by
  rw [laplace_eq_divergence_of_flux G A u V y hG hA hV, ← htrace]
  refine Finset.sum_congr rfl fun i _ => ?_
  let L := (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp V
  change fderiv ℝ L y (PiLp.single 2 i 1) = L (PiLp.single 2 i 1)
  rw [L.fderiv]

end TorusTwister
private abbrev TorusBilinear := E3 →L[ℝ] E3 →L[ℝ] ℝ

private noncomputable def matrixBilinear (A : Matrix (Fin 3) (Fin 3) ℝ) : TorusBilinear :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j •
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : E3 →L[ℝ] ℝ))

private theorem matrixBilinear_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v w : E3) :
    matrixBilinear A v w = (fun i => v i) ⬝ᵥ (A *ᵥ (fun j => w j)) := by
  simp only [matrixBilinear, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change A i j * (v i * w j) = v i * (A i j * w j)
    ring

private theorem matrixBilinear_basis (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    matrixBilinear A (PiLp.single 2 i 1) (PiLp.single 2 j 1) = A i j := by
  simp [matrixBilinear_apply, PiLp.single_apply, dotProduct, Matrix.mulVec, Pi.single_apply, eq_comm]

private theorem matrixBilinear_smooth (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) : ContDiff ℝ ∞ (matrixBilinear ∘ A) := by
  change ContDiff ℝ ∞ (fun x => matrixBilinear (A x))
  unfold matrixBilinear
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  let L : ℝ →L[ℝ] TorusBilinear := (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : E3 →L[ℝ] ℝ))
  exact (ContinuousLinearMap.contDiff (F := TorusBilinear) L).comp (hA i j)

private theorem matrixBilinear_symm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef)
    (v w : E3) : matrixBilinear A v w = matrixBilinear A w v := by
  have hS : Aᵀ = A := hA.isHermitian
  rw [matrixBilinear_apply, matrixBilinear_apply, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hS, dotProduct_comm]

private theorem matrixBilinear_pos {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef)
    {v : E3} (hv : v ≠ 0) : 0 < matrixBilinear A v v := by
  have hv' : (fun i => v i) ≠ 0 := by
    intro h
    apply hv
    ext i
    exact congrFun h i
  rw [matrixBilinear_apply]
  simpa using hA.dotProduct_mulVec_pos hv'

private theorem bilinear_isVonNBounded (B : TorusBilinear)
    (hB : ∀ v : E3, v ≠ 0 → 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v : E3 | B v v < 1} := by
  have hs : (Metric.sphere (0 : E3) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨w, hw, hm⟩ := (isCompact_sphere (0 : E3) 1).exists_isMinOn hs
    (B.continuous.clm_apply continuous_id).continuousOn
  have hw₀ : w ≠ 0 := by rintro rfl; simpa using hw
  have hpos : 0 < B w w := hB w hw₀
  refine Bornology.IsVonNBounded.subset ?_
    (NormedSpace.isVonNBounded_closedBall ℝ E3 (1 + (B w w)⁻¹))
  intro v hv
  change B v v < 1 at hv
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hv₀ : v = 0
  · subst v
    simp only [norm_zero]
    positivity
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
  let a := ‖v‖⁻¹ • v
  have ha : a ∈ Metric.sphere (0 : E3) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hmin : B w w ≤ B a a := hm ha
  have he : v = ‖v‖ • a := by simp [a, smul_smul, hn.ne']
  have hq : B v v = ‖v‖ ^ 2 * B a a := by
    conv_lhs => rw [he]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hle : B w w * ‖v‖ ^ 2 < 1 := by
    have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖v‖)
    rw [hq] at hv
    linarith only [hmul, hv, mul_comm (B w w) (‖v‖ ^ 2)]
  by_contra! h
  have h₁ : 1 ≤ ‖v‖ := by linarith [inv_pos.mpr hpos]
  have h₂ : (B w w)⁻¹ ≤ ‖v‖ := by linarith
  have h₃ := mul_le_mul h₂ h₁ zero_le_one hn.le
  have h₄ : 1 / B w w ≤ ‖v‖ ^ 2 := by simpa [one_div, pow_two] using h₃
  exact (not_lt_of_ge ((div_le_iff₀ hpos).mp h₄)) (by simpa [mul_comm] using hle)

private theorem torus_tangent_symmL {p q : Torus3.{u}} (hq : q ∈ (chartAt E3 p).source) :
    (trivializationAt E3 (TangentSpace Model3 (M := Torus3.{u})) p).symmL ℝ q =
      ContinuousLinearMap.id ℝ E3 := by
  rw [TangentBundle.symmL_trivializationAt hq, ModelWithCorners.range_eq_univ,
    mfderivWithin_univ, torus_extChart_symm p, torusQuotient_mfderiv]

set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 500000 in
private theorem torus_bilinear_contMDiff (B : Torus3.{u} → TorusBilinear)
    (hB : ContDiff ℝ ∞ (B ∘ torusQuotient.{u})) :
    ContMDiff Model3 (Model3.prod 𝓘(ℝ, TorusBilinear)) ∞
      (fun p => (⟨p, B p⟩ : Bundle.TotalSpace TorusBilinear
        (fun q : Torus3.{u} => TangentSpace Model3 q →L[ℝ] TangentSpace Model3 q →L[ℝ] ℝ))) := by
  let V := TangentSpace Model3 (M := Torus3.{u})
  let e := fun p => trivializationAt TorusBilinear (fun q => V q →L[ℝ] V q →L[ℝ] ℝ) p
  intro p
  have hmem : (⟨p, B p⟩ : Bundle.TotalSpace TorusBilinear
      (fun q => V q →L[ℝ] V q →L[ℝ] ℝ)) ∈ (e p).source := by
    rw [(e p).source_eq]
    exact FiberBundle.mem_baseSet_trivializationAt TorusBilinear
      (fun q => V q →L[ℝ] V q →L[ℝ] ℝ) p
  apply ((e p).contMDiffAt_iff hmem).2
  refine ⟨contMDiffAt_id, ?_⟩
  have hBp : ContMDiffAt Model3 𝓘(ℝ, TorusBilinear) ∞ B p := by
    rw [contMDiffAt_iff_source, torus_extChart_symm p]
    exact hB.contDiffAt.contMDiffAt.contMDiffWithinAt
  apply hBp.congr_of_eventuallyEq
  filter_upwards [(chartAt E3 p).open_source.mem_nhds (mem_chart_source E3 p)] with q hq
  change ((e p) ⟨q, B q⟩).2 = B q
  dsimp only [e]
  rw [hom_trivializationAt_apply (RingHom.id ℝ)]
  ext v w
  simp only [ContinuousLinearMap.inCoordinates, torus_tangent_symmL hq,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem]
  · rw [hom_trivializationAt_apply (RingHom.id ℝ)]
    simp [ContinuousLinearMap.inCoordinates, torus_tangent_symmL hq] <;> rfl
  · exact ⟨hq, by simp⟩

private noncomputable def descendTorusMatrix (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (p : Torus3.{u}) : Matrix (Fin 3) (Fin 3) ℝ :=
  A ((torusQuotient_covering.surjective p).choose)

private theorem descendTorusMatrix_eq (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ d : E3, torusQuotient.{u} d = 0 → ∀ y : E3, A (y + d) = A y) (y : E3) :
    descendTorusMatrix.{u} A (torusQuotient.{u} y) = A y := by
  let r := (torusQuotient_covering.surjective (torusQuotient.{u} y)).choose
  have hr : torusQuotient.{u} r = torusQuotient.{u} y :=
    (torusQuotient_covering.surjective (torusQuotient.{u} y)).choose_spec
  have hq : torusQuotient.{u} (r - y) = 0 := by rw [map_sub, hr, sub_self]
  have he : y + (r - y) = r := by abel
  change A r = A y
  simpa only [he] using hA _ hq y

private theorem exists_torusMetric_of_periodic_matrix (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j)) (hp : ∀ y, (A y).PosDef)
    (hA : ∀ d : E3, torusQuotient.{u} d = 0 → ∀ y : E3, A (y + d) = A y) :
    ∃ g : MetricOn Torus3.{u}, liftedTorusMetric g = A := by
  let B := matrixBilinear ∘ descendTorusMatrix.{u} A
  have he : B ∘ torusQuotient.{u} = matrixBilinear ∘ A := by
    funext y
    exact congrArg matrixBilinear (descendTorusMatrix_eq A hA y)
  have hPD (p : Torus3.{u}) : (descendTorusMatrix A p).PosDef := hp _
  refine ⟨⟨B, ?_, ?_, ?_, torus_bilinear_contMDiff B (he ▸ matrixBilinear_smooth A hs)⟩, ?_⟩
  · exact fun p => matrixBilinear_symm (hPD p)
  · exact fun p _ hv => matrixBilinear_pos (hPD p) hv
  · exact fun p => bilinear_isVonNBounded (B p) fun _ hv => matrixBilinear_pos (hPD p) hv
  funext y i j
  change (B ∘ torusQuotient.{u}) y (PiLp.single 2 i 1) (PiLp.single 2 j 1) = _
  rw [he]
  exact matrixBilinear_basis (A y) i j

private theorem matrix_det_smooth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : E3 → Matrix ι ι ℝ) (hs : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j)) :
    ContDiff ℝ ∞ (fun y => (A y).det) := by
  simp only [Matrix.det_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
  apply ContDiff.sum
  intro perm _
  have hprod (K : Finset ι) : ContDiff ℝ ∞ (fun y => ∏ i ∈ K, A y (perm i) i) := by
    induction K using Finset.induction_on with
    | empty => simpa using (contDiff_const (E := E3) (n := ∞) (c := (1 : ℝ)))
    | @insert i K hi ih =>
      simpa only [Finset.prod_insert hi] using (hs (perm i) i).mul ih
  exact contDiff_const.mul (hprod Finset.univ)

private theorem metricOfDensity_eq_adjugate (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A.PosDef) : metricOfDensity A = A.adjugate := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  rw [metricOfDensity, Matrix.nonsing_inv_apply _ hu, smul_smul]
  have hmul : A.det * (↑hu.unit⁻¹ : ℝ) = 1 :=
    (congrArg (fun x : ℝ => x * (↑hu.unit⁻¹ : ℝ)) hu.unit_spec.symm).trans (Units.mul_inv hu.unit)
  rw [hmul, one_smul]

private theorem metricOfDensity_smooth (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j)) (hp : ∀ y, (A y).PosDef) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun y => metricOfDensity (A y) i j) := by
  simp only [metricOfDensity_eq_adjugate _ (hp _), Matrix.adjugate_apply]
  apply matrix_det_smooth
  intro a b
  by_cases h : a = j
  · simpa [Matrix.updateRow_apply, h] using
      (contDiff_const (E := E3) (n := ∞) (c := (Pi.single i (1 : ℝ) : Fin 3 → ℝ) b))
  · simpa [Matrix.updateRow_apply, h] using hs a b

private noncomputable def twistedLiftGradient (y : E3) : Fin 3 → ℝ :=
  fun j => directionalPartial twistedRealLift.{u} (PiLp.single 2 j 1) y

private theorem twistedLiftGradient_periodic {d : E3} (hd : torusQuotient.{u} d = 0) (y : E3) :
    twistedLiftGradient.{u} (y + d) = twistedLiftGradient.{u} y := by
  funext j
  simp only [twistedLiftGradient, directionalPartial, twistedRealLift_fderiv_periodic hd y]

private theorem exists_torus_harmonic_of_density (boost saddle : ℝ)
    (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j)) (hp : ∀ y, (A y).PosDef)
    (hA : ∀ d : E3, torusQuotient.{u} d = 0 → ∀ y : E3, A (y + d) = A y)
    (hflux : ∀ y : E3, A y *ᵥ twistedLiftGradient.{u} y = fun j => twistFlux.{u} boost saddle y j) :
    ∃ g : MetricOn Torus3.{u}, IsHarmonic g twistPhase.{u} := by
  obtain ⟨g, hg⟩ := exists_torusMetric_of_periodic_matrix.{u} (fun y => metricOfDensity (A y))
    (metricOfDensity_smooth A hs hp) (fun y => metricOfDensity_posDef (hp y))
    (fun d hd y => congrArg metricOfDensity (hA d hd y))
  refine ⟨g, twistPhase_isHarmonic_of_global_lift g (fun y => ?_)⟩
  rw [laplace_eq_divergence_of_flux _ A twistedRealLift.{u} (fun z j => twistFlux.{u} boost saddle z j) y
    (Filter.EventuallyEq.of_eq hg) (Filter.Eventually.of_forall (fun z => (hp z).det_pos))
    (Filter.Eventually.of_forall hflux)]
  exact twistFlux_divergence boost saddle y

private theorem local_density_from_pairing (boost saddle : ℝ) (y : E3)
    (hy : 0 < twistedLiftGradient.{u} y ⬝ᵥ (fun j => twistFlux.{u} boost saddle y j)) :
    let A := fun z => densityOfFlux (twistedLiftGradient.{u} z) (fun j => twistFlux.{u} boost saddle z j)
    (∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) y) ∧
      ∀ᶠ z in 𝓝 y, (A z).PosDef ∧
        A z *ᵥ twistedLiftGradient.{u} z = fun j => twistFlux.{u} boost saddle z j := by
  let a := twistedLiftGradient.{u}
  let v := fun z : E3 => fun j => twistFlux.{u} boost saddle z j
  have ha (i : Fin 3) : ContDiff ℝ ∞ (fun z => a z i) :=
    directionalPartial_smooth twistedRealLift_smooth _
  have hv (i : Fin 3) : ContDiff ℝ ∞ (fun z => v z i) :=
    (euclidean_coord_smooth i).comp (twistFlux_smooth boost saddle)
  have hav : ContDiff ℝ ∞ (fun z => a z ⬝ᵥ v z) :=
    ContDiff.sum fun i _ => (ha i).mul (hv i)
  have haa : ContDiff ℝ ∞ (fun z => a z ⬝ᵥ a z) :=
    ContDiff.sum fun i _ => (ha i).mul (ha i)
  refine ⟨fun i j => ?_, ?_⟩
  · have h := ((hav.contDiffAt.inv hy.ne').mul ((hv i).mul (hv j)).contDiffAt).add
      ((haa.mul (contDiff_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j))).sub
        ((ha i).mul (ha j))).contDiffAt
    simpa only [densityOfFlux, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply, Pi.inv_apply, a, v] using h
  · have hn : ∀ᶠ z in 𝓝 y, 0 < a z ⬝ᵥ v z :=
      hav.continuous.continuousAt (Ioi_mem_nhds hy)
    filter_upwards [hn] with z hz
    exact ⟨densityOfFlux_posDef _ _ hz, densityOfFlux_mulVec _ _ hz⟩


/- Evaluate the divergence-free flux in the affine box coordinates. -/
private theorem boxPartial_x {F : BoxCoords → ℝ} (hF : Differentiable ℝ F)
    (t x y a : ℝ) (ha : HasDerivAt (fun r : ℝ => F (t, r, y)) a x) :
    directionalPartial F boxXDirection (t, x, y) = a := by
  rw [directionalPartial_eq_line_deriv (hF (t, x, y))]
  have hshift : HasDerivAt (fun r : ℝ => x + r) 1 0 := (hasDerivAt_id 0).const_add x
  have ha' : HasDerivAt (fun r : ℝ => F (t, r, y)) a (x + 0) := by simpa using ha
  have h := (ha'.comp 0 hshift).deriv
  simpa [boxXDirection, Function.comp_def, Prod.smul_fst, Prod.smul_snd] using h

private theorem boxPartial_y {F : BoxCoords → ℝ} (hF : Differentiable ℝ F)
    (t x y a : ℝ) (ha : HasDerivAt (fun r : ℝ => F (t, x, r)) a y) :
    directionalPartial F boxYDirection (t, x, y) = a := by
  rw [directionalPartial_eq_line_deriv (hF (t, x, y))]
  have hshift : HasDerivAt (fun r : ℝ => y + r) 1 0 := (hasDerivAt_id 0).const_add y
  have ha' : HasDerivAt (fun r : ℝ => F (t, x, r)) a (y + 0) := by simpa using ha
  have h := (ha'.comp 0 hshift).deriv
  simpa [boxYDirection, Function.comp_def, Prod.smul_fst, Prod.smul_snd] using h

private theorem boxPartial_t {F : BoxCoords → ℝ} (hF : Differentiable ℝ F)
    (t x y a : ℝ) (ha : HasDerivAt (fun r : ℝ => F (r, x, y)) a t) :
    directionalPartial F boxTimeDirection (t, x, y) = a := by
  rw [directionalPartial_eq_line_deriv (hF (t, x, y))]
  have hshift : HasDerivAt (fun r : ℝ => t + r) 1 0 := (hasDerivAt_id 0).const_add t
  have ha' : HasDerivAt (fun r : ℝ => F (r, x, y)) a (t + 0) := by simpa using ha
  have h := (ha'.comp 0 hshift).deriv
  simpa [boxTimeDirection, Function.comp_def, Prod.smul_fst, Prod.smul_snd] using h

private noncomputable def fluxRadialPrimitive (s : ℝ) : ℝ := (1 + Real.sqrt (1 + s))⁻¹

private theorem fluxRadialPrimitive_hasDerivAt {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt fluxRadialPrimitive
      (-(1 / (2 * Real.sqrt (1 + s))) / (1 + Real.sqrt (1 + s)) ^ 2) s := by
  have hpos : 0 < 1 + s := by linarith
  have hroot := ((hasDerivAt_id s).const_add 1).sqrt (by simpa using hpos.ne')
  have h := (hroot.const_add 1).inv (by dsimp; positivity)
  convert h using 1 <;> try rfl <;> try (funext r; rfl) <;> simp [id]

private theorem fluxRadialPrimitive_identity {s : ℝ} (hs : 0 ≤ s) :
    2 * (fluxRadialPrimitive s + s * deriv fluxRadialPrimitive s) = (Real.sqrt (1 + s))⁻¹ := by
  have hroot : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by linarith)
  have hplus : 0 < 1 + Real.sqrt (1 + s) := by positivity
  have hsquare := Real.sq_sqrt (show 0 ≤ 1 + s by linarith)
  rw [(fluxRadialPrimitive_hasDerivAt hs).deriv]
  unfold fluxRadialPrimitive
  field_simp
  nlinarith only [hsquare]

private theorem twistFlux_pairing_outside (boost saddle : ℝ) {y : E3}
    (hy : torusQuotient.{u} y ∉ twistTubeMap.{u} '' twistFluxSupport) :
    directionalPartial twistedRealLift.{u} (twistFlux.{u} boost saddle y) y = boost := by
  have hsupport : twistSupport ⊆ twistFluxSupport := by
    rintro ⟨t, x, w⟩ ⟨ht, hx, hw⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx, hw⟩
  have hy' : torusQuotient.{u} y ∉ twistTubeMap.{u} '' twistSupport :=
    fun h => hy (Set.image_mono hsupport h)
  let p : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  rw [twistFlux_eq_outside boost saddle hy]
  unfold directionalPartial
  rw [(twistedRealLift_eq_outside.{u} hy').fderiv_eq]
  change fderiv ℝ p y (boost • twistTimeDirection) = boost
  rw [p.fderiv, map_smul]
  change boost * 1 = boost
  exact mul_one boost

private theorem smooth_deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  rw [← show directionalPartial f 1 = deriv f from funext fun t => fderiv_apply_one_eq_deriv]
  exact directionalPartial_smooth hf 1

private theorem radialCut_smooth : ContDiff ℝ ∞ twistRadialCut :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem fluxTimeCut_smooth : ContDiff ℝ ∞ twistFluxTimeCut :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem radialCut_deriv_eq (s : ℝ) :
    deriv twistRadialCut s = deriv Real.smoothTransition ((25 - s) / 9) * (-1 / 9) := by
  have h : HasDerivAt (fun r : ℝ => (25 - r) / 9) (-1 / 9) s :=
    ((hasDerivAt_id s).const_sub 25).div_const 9
  exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp s h).deriv

private theorem fluxTimeCut_deriv_of_sq_le {t : ℝ} (ht : t ^ 2 ≤ 104 ^ 2) :
    deriv twistFluxTimeCut t = 0 := by
  have h : HasDerivAt (fun r : ℝ => (108 ^ 2 - r ^ 2) / (108 ^ 2 - 104 ^ 2))
      (-(2 * t) / (108 ^ 2 - 104 ^ 2)) t := by
    simpa using (((hasDerivAt_id t).pow 2).const_sub (108 ^ 2)).div_const (108 ^ 2 - 104 ^ 2)
  have he := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t h
  exact he.deriv.trans (by rw [transition_deriv_eq_zero_of_one_le (by norm_num at ht ⊢; linarith), zero_mul])

private theorem time_deriv_deriv_of_four_le {t : ℝ} (ht : 4 ≤ t ^ 2) :
    deriv (deriv twistTime) t = 0 := by
  have hd := (smooth_deriv_smooth twistTime_smooth).differentiable (by simp) t
  by_cases ht' : 4 < t ^ 2
  · have hnear : ∀ᶠ r : ℝ in 𝓝 t, 4 < r ^ 2 :=
      (continuous_id.pow 2).continuousAt (Ioi_mem_nhds ht')
    have he : deriv twistTime =ᶠ[𝓝 t] fun _ => 0 :=
      hnear.mono (fun _ hr => twistTime_deriv_of_four_le hr.le)
    rw [he.deriv_eq, deriv_const]
  · have hEq : t ^ 2 = 4 := le_antisymm (le_of_not_gt ht') ht
    have hCases : t = 2 ∨ t = -2 := by
      have h : (t - 2) * (t + 2) = 0 := by linarith only [hEq, show (t - 2) * (t + 2) = t ^ 2 - 4 by ring]
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hRight : HasDerivWithinAt (deriv twistTime) 0 (Ici (2 : ℝ)) 2 :=
      (hasDerivWithinAt_const 2 (Ici (2 : ℝ)) (0 : ℝ)).congr
        (fun r hr => twistTime_deriv_of_four_le (by nlinarith [show 2 ≤ r from hr])) (twistTime_deriv_of_four_le (by norm_num))
    have hLeft : HasDerivWithinAt (deriv twistTime) 0 (Iic (-2 : ℝ)) (-2) :=
      (hasDerivWithinAt_const (-2) (Iic (-2 : ℝ)) (0 : ℝ)).congr
        (fun r hr => twistTime_deriv_of_four_le (by nlinarith [show r ≤ -2 from hr])) (twistTime_deriv_of_four_le (by norm_num))
    rcases hCases with rfl | rfl
    · exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
        (hRight.derivWithin (uniqueDiffWithinAt_Ici _))
    · exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
        (hLeft.derivWithin (uniqueDiffWithinAt_Iic _))

private noncomputable def fluxPotentialRadial (boost t s : ℝ) : ℝ :=
  twistRadialCut s * (deriv twistTime t * fluxRadialPrimitive s - (boost - 1) * twistFluxTimeCut t / 2)

private theorem fluxPotentialRadial_hasDerivAt_s (boost t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fluxPotentialRadial boost t)
      (deriv twistRadialCut s *
        (deriv twistTime t * fluxRadialPrimitive s - (boost - 1) * twistFluxTimeCut t / 2) +
        twistRadialCut s * (deriv twistTime t * deriv fluxRadialPrimitive s)) s := by
  have hp := fluxRadialPrimitive_hasDerivAt hs
  have hpd : HasDerivAt fluxRadialPrimitive (deriv fluxRadialPrimitive s) s := hp.deriv ▸ hp
  have h := (radialCut_smooth.differentiable (by simp) s).hasDerivAt.mul
    ((hpd.const_mul (deriv twistTime t)).sub_const ((boost - 1) * twistFluxTimeCut t / 2))
  convert h using 1 <;> try rfl

private theorem fluxPotentialRadial_hasDerivAt_t (boost t s : ℝ) :
    HasDerivAt (fun r => fluxPotentialRadial boost r s)
      (twistRadialCut s * (deriv (deriv twistTime) t * fluxRadialPrimitive s -
        (boost - 1) * deriv twistFluxTimeCut t / 2)) t :=
  ((((smooth_deriv_smooth twistTime_smooth).differentiable (by simp) t).hasDerivAt.mul_const
    (fluxRadialPrimitive s)).sub
      (((fluxTimeCut_smooth.differentiable (by simp) t).hasDerivAt.const_mul (boost - 1)).div_const 2)).const_mul _

private theorem hasDerivAt_radius_sq (x y : ℝ) :
    HasDerivAt (fun r : ℝ => r ^ 2 + y ^ 2) (2 * x) x := by
  simpa using ((hasDerivAt_id x).pow 2).add_const (y ^ 2)

private theorem radial_mul_hasDerivAt {F : ℝ → ℝ} {f x y : ℝ}
    (hf : HasDerivAt F f (x ^ 2 + y ^ 2)) :
    HasDerivAt (fun r : ℝ => r * F (r ^ 2 + y ^ 2))
      (F (x ^ 2 + y ^ 2) + 2 * x ^ 2 * f) x := by
  convert (hasDerivAt_id x).mul (hf.comp x (hasDerivAt_radius_sq x y)) using 1 <;>
    try rfl
  simp only [Function.comp_def, id_eq]
  ring

private theorem twistFlux_formula (boost saddle t x y : ℝ) (hz : (t, x, y) ∈ twistTube) :
    let s := x ^ 2 + y ^ 2
    let c := twistRadialCut s
    let c' := deriv twistRadialCut s
    let d := deriv twistTime t
    let p := twistFluxTimeCut t
    let e := saddle * twistSaddleTimeCut t
    let w := c * ((boost - 1) * deriv twistFluxTimeCut t / 2 -
      deriv (deriv twistTime) t * fluxRadialPrimitive s)
    twistFlux.{u} boost saddle (twistAffine (t, x, y)) =
      boxLinearPart (boost - (boost - 1) * p * (c + s * c') +
          d * (c * (Real.sqrt (1 + s))⁻¹ + 2 * s * fluxRadialPrimitive s * c'),
        x * (w + e * (c + 2 * y ^ 2 * c')), y * (w - e * (c + 2 * x ^ 2 * c'))) := by
  dsimp only
  let s := x ^ 2 + y ^ 2
  let c := twistRadialCut s
  let c' := deriv twistRadialCut s
  let d := deriv twistTime t
  let P := Prod.fst ∘ twistFluxPotentials boost saddle
  let Q := (fun z : BoxCoords => z.2.1) ∘ twistFluxPotentials boost saddle
  let W := (fun z : BoxCoords => z.2.2) ∘ twistFluxPotentials boost saddle
  let f := fluxPotentialRadial boost t s
  let f' := c' * (d * fluxRadialPrimitive s - (boost - 1) * twistFluxTimeCut t / 2) +
    c * (d * deriv fluxRadialPrimitive s)
  let w := c * (deriv (deriv twistTime) t * fluxRadialPrimitive s -
    (boost - 1) * deriv twistFluxTimeCut t / 2)
  let e := saddle * twistSaddleTimeCut t
  have hD := (twistFluxPotentials_smooth boost saddle).differentiable (by simp)
  have hpD := differentiable_fst.comp hD
  have hqD := (differentiable_fst.comp differentiable_snd).comp hD
  have hwD := (differentiable_snd.comp differentiable_snd).comp hD
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hPₓ : directionalPartial P boxXDirection (t, x, y) = f + 2 * x ^ 2 * f' := by
    apply boxPartial_x hpD
    simpa only [P, f, f', s, c, c', d, Function.comp_def, twistFluxPotentials, fluxPotentialRadial,
      twistRadiusSq, fluxRadialPrimitive, div_eq_mul_inv] using
      radial_mul_hasDerivAt (x := x) (y := y) (fluxPotentialRadial_hasDerivAt_s boost t hs)
  have hQᵧ : directionalPartial Q boxYDirection (t, x, y) = f + 2 * y ^ 2 * f' := by
    apply boxPartial_y hqD
    have hh := radial_mul_hasDerivAt (x := y) (y := x)
      (fluxPotentialRadial_hasDerivAt_s boost t (by positivity : 0 ≤ y ^ 2 + x ^ 2))
    simpa only [Q, f, f', s, c, c', d, Function.comp_def, twistFluxPotentials, fluxPotentialRadial,
      twistRadiusSq, fluxRadialPrimitive, div_eq_mul_inv, add_comm (y ^ 2) (x ^ 2), add_comm (_ ^ 2) (x ^ 2)] using hh
  have hPₜ : directionalPartial P boxTimeDirection (t, x, y) = x * w := by
    apply boxPartial_t hpD
    simpa only [P, w, s, c, Function.comp_def, twistFluxPotentials, fluxPotentialRadial,
      twistRadiusSq, fluxRadialPrimitive, div_eq_mul_inv] using
      (fluxPotentialRadial_hasDerivAt_t boost t s).const_mul x
  have hQₜ : directionalPartial Q boxTimeDirection (t, x, y) = y * w := by
    apply boxPartial_t hqD
    simpa only [Q, w, s, c, Function.comp_def, twistFluxPotentials, fluxPotentialRadial,
      twistRadiusSq, fluxRadialPrimitive, div_eq_mul_inv] using
      (fluxPotentialRadial_hasDerivAt_t boost t s).const_mul y
  have hWₓ : directionalPartial W boxXDirection (t, x, y) = e * y * (c + 2 * x ^ 2 * c') := by
    apply boxPartial_x hwD
    have hh := (radial_mul_hasDerivAt (x := x) (y := y)
      (radialCut_smooth.differentiable (by simp) s).hasDerivAt).const_mul (e * y)
    refine hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)

    change e * r * y * twistRadialCut (r ^ 2 + y ^ 2) = _
    ring
  have hWᵧ : directionalPartial W boxYDirection (t, x, y) = e * x * (c + 2 * y ^ 2 * c') := by
    apply boxPartial_y hwD
    have hc := (radialCut_smooth.differentiable (by simp) (y ^ 2 + x ^ 2)).hasDerivAt
    have hh := (radial_mul_hasDerivAt (x := y) (y := x) hc).const_mul (e * x)
    rw [add_comm (y ^ 2) (x ^ 2)] at hh
    refine hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)

    change e * x * r * twistRadialCut (x ^ 2 + r ^ 2) = _
    dsimp only
    rw [add_comm (r ^ 2) (x ^ 2)]
    ring
  rw [twistFlux_in_tube boost saddle hz]
  change boxLinearPart (boost + directionalPartial P boxXDirection (t, x, y) +
      directionalPartial Q boxYDirection (t, x, y), directionalPartial W boxYDirection (t, x, y) -
      directionalPartial P boxTimeDirection (t, x, y), -directionalPartial Q boxTimeDirection (t, x, y) -
      directionalPartial W boxXDirection (t, x, y)) = _
  rw [hPₓ, hQᵧ, hPₜ, hQₜ, hWₓ, hWᵧ]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change boost + (f + 2 * x ^ 2 * f') + (f + 2 * y ^ 2 * f') =
      boost - (boost - 1) * twistFluxTimeCut t * (c + s * c') +
        d * (c * (Real.sqrt (1 + s))⁻¹ + 2 * s * fluxRadialPrimitive s * c')
    rw [← fluxRadialPrimitive_identity hs]
    dsimp only [f, f']
    unfold fluxPotentialRadial
    dsimp only [s, c, c', d]
    ring
  · dsimp [e, w, s, c, c']; ring
  · dsimp [e, w, s, c, c']; ring
private theorem radialCut_plateau {s : ℝ} (hs : s ≤ 16) :
    twistRadialCut s = 1 ∧ deriv twistRadialCut s = 0 := by
  have h : 1 ≤ (25 - s) / 9 := by linarith
  refine ⟨Real.smoothTransition.one_of_one_le h, ?_⟩
  rw [radialCut_deriv_eq, transition_deriv_eq_zero_of_one_le h, zero_mul]

private theorem fluxTimeCut_plateau {t : ℝ} (ht : t ^ 2 ≤ 104 ^ 2) :
    twistFluxTimeCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num at ht ⊢; linarith)


private theorem fluxSaddleCut_plateau {t : ℝ} (ht : t ^ 2 ≤ 4) :
    twistSaddleTimeCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem twistContrast_eq_zero {t : ℝ} (ht : 104 ^ 2 ≤ t ^ 2) :
    twistContrast t = 0 := by
  unfold twistContrast
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num at ht ⊢; linarith), mul_zero]

private theorem twistContrast_eq_two {t : ℝ} (ht : t ^ 2 ≤ 4) :
    twistContrast t = 2 := by
  unfold twistContrast
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem twistTime_abs_lt_four (t : ℝ) : |twistTime t| < 4 := by
  by_cases ht : 4 ≤ t ^ 2
  · rw [twistTime_eq_zero_of_sq ht, abs_zero]
    norm_num
  have hta : |t| < 2 := by
    simpa using (sq_lt_sq.mp (show t ^ 2 < (2 : ℝ) ^ 2 by linarith))
  have hsub : 0 ≤ 4 - t ^ 2 := by linarith
  have hpoly : |t| * (4 - t ^ 2) < 4 := by
    have h := mul_nonneg (sq_nonneg (|t| - 1)) (show 0 ≤ |t| + 2 by positivity)
    rw [← sq_abs t]
    linarith only [show (|t| - 1) ^ 2 * (|t| + 2) =
      2 + |t| - |t| * (4 - |t| ^ 2) by ring, h, hta]
  change |t * (t ^ 2 - 4) * twistTimeBump t| < 4
  have hb : 0 ≤ twistTimeBump t := Real.smoothTransition.nonneg _
  rw [abs_mul, abs_mul, abs_of_nonneg hb,
      abs_of_nonpos (by linarith : t ^ 2 - 4 ≤ 0), neg_sub]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hsub)
    (Real.smoothTransition.le_one _)).trans_lt hpoly

private theorem exists_saddle_bound : ∃ saddle : ℝ, 0 < saddle ∧
    ∀ t : ℝ, |deriv (deriv twistTime) t| < saddle := by
  let f := fun t : ℝ => |deriv (deriv twistTime) t|
  have hc : Continuous f := (smooth_deriv_smooth (smooth_deriv_smooth twistTime_smooth)).continuous.abs
  have hmem : (0 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hmem⟩ hc.continuousOn
  refine ⟨f z + 1, by dsimp [f]; positivity, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-2 : ℝ) 2
  · exact (hz ht).trans_lt (lt_add_one _)
  · have h : (2 : ℝ) < |t| := lt_of_not_ge fun hh => ht (abs_le.mp hh)
    have h' := sq_lt_sq.mpr (show |(2 : ℝ)| < |t| by simpa using h)
    rw [time_deriv_deriv_of_four_le (by linarith), abs_zero]
    dsimp [f]
    positivity

private theorem radial_profile_hasDerivAt {a b c x : ℝ} (hb : 0 < b)
    (hs : b + x ^ 2 - 1 ≤ 16) :
    HasDerivAt (fun r : ℝ => twistRadialCut (b + r ^ 2 - 1) *
      ((a + c * r ^ 2) / Real.sqrt (b + r ^ 2)))
      (x * ((2 * c) * b + c * x ^ 2 - a) /
        (Real.sqrt (b + x ^ 2) * (b + x ^ 2))) x := by
  have hbump := (radialCut_smooth.differentiable (by simp) (b + x ^ 2 - 1)).hasDerivAt
  obtain ⟨hval, hderiv⟩ := radialCut_plateau hs
  rw [hderiv] at hbump
  have harg : DifferentiableAt ℝ (fun r : ℝ => b + r ^ 2 - 1) x := by fun_prop
  have h := (hbump.comp x harg.hasDerivAt).mul (profile_transverse_deriv a b c x hb)
  simp only [Function.comp_def, Pi.mul_apply, hval, zero_mul, one_mul, zero_add] at h
  convert h using 1 <;> try rfl

private theorem twistLift_hasDerivAt_x_of_radial (t x y : ℝ) (hs : x ^ 2 + y ^ 2 ≤ 16) :
    HasDerivAt (fun r : ℝ => twistLift (t, r, y))
      (x * (twistContrast t * (2 + x ^ 2 + 3 * y ^ 2) - twistTime t) /
        (Real.sqrt (1 + (x ^ 2 + y ^ 2)) * (1 + (x ^ 2 + y ^ 2)))) x := by
  let k := twistContrast t
  have h := (radial_profile_hasDerivAt (a := twistTime t - k * y ^ 2) (b := 1 + y ^ 2)
    (c := k) (x := x) (by positivity) (by linarith)).const_add t
  convert h using 1 <;> try rfl
  · funext r
    change t + twistRadialCut (r ^ 2 + y ^ 2) / Real.sqrt (1 + (r ^ 2 + y ^ 2)) *
      (twistTime t + k * (r ^ 2 - y ^ 2)) = _
    rw [show 1 + y ^ 2 + r ^ 2 - 1 = r ^ 2 + y ^ 2 by ring,
      show 1 + y ^ 2 + r ^ 2 = 1 + (r ^ 2 + y ^ 2) by ring]
    ring
  · rw [show 1 + y ^ 2 + x ^ 2 = 1 + (x ^ 2 + y ^ 2) by ring]
    dsimp [k]
    ring

private theorem twistLift_hasDerivAt_y_of_radial (t x y : ℝ) (hs : x ^ 2 + y ^ 2 ≤ 16) :
    HasDerivAt (fun r : ℝ => twistLift (t, x, r))
      (y * (-twistContrast t * (2 + 3 * x ^ 2 + y ^ 2) - twistTime t) /
        (Real.sqrt (1 + (x ^ 2 + y ^ 2)) * (1 + (x ^ 2 + y ^ 2)))) y := by
  let k := twistContrast t
  have h := (radial_profile_hasDerivAt (a := twistTime t + k * x ^ 2) (b := 1 + x ^ 2)
    (c := -k) (x := y) (by positivity) (by linarith)).const_add t
  convert h using 1 <;> try rfl
  · funext r
    change t + twistRadialCut (x ^ 2 + r ^ 2) / Real.sqrt (1 + (x ^ 2 + r ^ 2)) *
      (twistTime t + k * (x ^ 2 - r ^ 2)) = _
    rw [show 1 + x ^ 2 + r ^ 2 - 1 = x ^ 2 + r ^ 2 by ring]
    ring
  · dsimp [k]
    ring

private theorem twistLift_hasDerivAt_x_of_far (t x y : ℝ) (ht : 104 ^ 2 ≤ t ^ 2) :
    HasDerivAt (fun r : ℝ => twistLift (t, r, y)) 0 x := by
  convert hasDerivAt_const x t using 1 <;> try rfl
  funext r
  simp [twistLift, twistCorrectionFun, twistCorrection, twistTime_eq_zero_of_sq (by linarith : 4 ≤ t ^ 2),
    twistContrast_eq_zero ht]

private theorem twistLift_hasDerivAt_y_of_far (t x y : ℝ) (ht : 104 ^ 2 ≤ t ^ 2) :
    HasDerivAt (fun r : ℝ => twistLift (t, x, r)) 0 y := by
  convert hasDerivAt_const y t using 1 <;> try rfl
  funext r
  simp [twistLift, twistCorrectionFun, twistCorrection, twistTime_eq_zero_of_sq (by linarith : 4 ≤ t ^ 2),
    twistContrast_eq_zero ht]

private theorem twistLift_box_pairing (t x y a b c : ℝ) (hz : (t, x, y) ∈ twistTube) :
    directionalPartial twistedRealLift.{u} (boxLinearPart (a, b, c)) (twistAffine (t, x, y)) =
      a * deriv (fun r : ℝ => twistLift (r, x, y)) t +
      b * deriv (fun r : ℝ => twistLift (t, r, y)) x +
      c * deriv (fun r : ℝ => twistLift (t, x, r)) y := by
  have hD := twistLift_smooth.differentiable (by simp)
  have h₀ := boxPartial_t hD t x y _ ((hD.comp (by fun_prop : Differentiable ℝ
    (fun r : ℝ => ((r, x, y) : BoxCoords)))) t).hasDerivAt
  have h₁ := boxPartial_x hD t x y _ ((hD.comp (by fun_prop : Differentiable ℝ
    (fun r : ℝ => ((t, r, y) : BoxCoords)))) x).hasDerivAt
  have h₂ := boxPartial_y hD t x y _ ((hD.comp (by fun_prop : Differentiable ℝ
    (fun r : ℝ => ((t, x, r) : BoxCoords)))) y).hasDerivAt
  change directionalPartial twistLift boxTimeDirection (t, x, y) = _ at h₀
  change directionalPartial twistLift boxXDirection (t, x, y) = _ at h₁
  change directionalPartial twistLift boxYDirection (t, x, y) = _ at h₂
  rw [twistedRealLift_partial_in_tube hz]
  have hvec : ((a, b, c) : BoxCoords) =
      a • boxTimeDirection + (b • boxXDirection + c • boxYDirection) := by
    simp [boxTimeDirection, boxXDirection, boxYDirection]
  conv_lhs => rw [hvec]
  simp only [directionalPartial, map_add, map_smul, smul_eq_mul] at h₀ h₁ h₂ ⊢
  rw [h₀, h₁, h₂]
  simp only [Function.comp_def, add_assoc]

private theorem twistFlux_inner_formula_closed (boost saddle t x y : ℝ)
    (hz : (t, x, y) ∈ twistTube) (ht : t ^ 2 ≤ 4) (hs : x ^ 2 + y ^ 2 ≤ 16) :
    let r := Real.sqrt (1 + (x ^ 2 + y ^ 2))
    let k := deriv (deriv twistTime) t * fluxRadialPrimitive (x ^ 2 + y ^ 2)
    twistFlux.{u} boost saddle (twistAffine (t, x, y)) =
      boxLinearPart (1 + deriv twistTime t / r, (saddle - k) * x, (-saddle - k) * y) := by
  obtain ⟨hc, hdc⟩ := radialCut_plateau hs
  have htb : t ^ 2 ≤ (104 : ℝ) ^ 2 := by linarith
  dsimp only
  rw [twistFlux_formula boost saddle t x y hz, hc, hdc, fluxTimeCut_plateau htb,
    fluxTimeCut_deriv_of_sq_le htb, fluxSaddleCut_plateau ht]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [div_eq_mul_inv]
    ring
  · ring
  · ring
private noncomputable def boostCoefficient (t s : ℝ) : ℝ :=
  1 - twistFluxTimeCut t * (twistRadialCut s + s * deriv twistRadialCut s)

/- Choose the boost by compactness using the flux pairing on the radial plateau. -/
private theorem boostCoefficient_nonneg {t s : ℝ} (hs : 0 ≤ s) :
    0 ≤ boostCoefficient t s := by
  have hdc : deriv twistRadialCut s ≤ 0 := by
    rw [radialCut_deriv_eq]
    exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg (by norm_num)
  have hp : 0 ≤ twistFluxTimeCut t := Real.smoothTransition.nonneg _
  have hc := mul_nonpos_of_nonneg_of_nonpos hs hdc
  unfold boostCoefficient
  have h := mul_le_mul_of_nonneg_left (show twistRadialCut s + s * deriv twistRadialCut s ≤ 1 by
    linarith [show twistRadialCut s ≤ 1 from Real.smoothTransition.le_one _]) hp
  linarith [show twistFluxTimeCut t ≤ 1 from Real.smoothTransition.le_one _]

private theorem boostCoefficient_pos_of_radial {t s : ℝ} (hs : 16 < s) :
    0 < boostCoefficient t s := by
  have hdc : deriv twistRadialCut s ≤ 0 := by
    rw [radialCut_deriv_eq]
    exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg (by norm_num)
  have hχ : twistRadialCut s < 1 := Real.smoothTransition.lt_one_of_lt_one (by linarith)
  have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s by linarith) hdc
  have hsum : twistRadialCut s + s * deriv twistRadialCut s < 1 := by linarith
  unfold boostCoefficient
  by_cases hp : 0 < twistFluxTimeCut t
  · have hlt := mul_lt_mul_of_pos_left hsum hp
    linarith [show twistFluxTimeCut t ≤ 1 from Real.smoothTransition.le_one _]
  · have hzero : twistFluxTimeCut t = 0 :=
      le_antisymm (le_of_not_gt hp) (Real.smoothTransition.nonneg _)
    rw [hzero, zero_mul, sub_zero]
    norm_num

private theorem twistFlux_pairing_affine (boost saddle t x y : ℝ) (hz : (t, x, y) ∈ twistTube) :
    directionalPartial twistedRealLift.{u} (twistFlux.{u} boost saddle (twistAffine (t, x, y)))
        (twistAffine (t, x, y)) =
      directionalPartial twistedRealLift.{u} (twistFlux.{u} 1 saddle (twistAffine (t, x, y)))
        (twistAffine (t, x, y)) +
      (boost - 1) * (boostCoefficient t (x ^ 2 + y ^ 2) *
        deriv (fun r : ℝ => twistLift (r, x, y)) t) := by
  rw [twistFlux_formula boost saddle t x y hz, twistFlux_formula 1 saddle t x y hz]
  rw [twistLift_box_pairing _ _ _ _ _ _ hz, twistLift_box_pairing _ _ _ _ _ _ hz]
  unfold boostCoefficient
  by_cases ht : t ^ 2 ≤ (104 : ℝ) ^ 2
  · rw [fluxTimeCut_deriv_of_sq_le ht]
    ring
  · have ht' := (le_of_not_ge ht)
    rw [(twistLift_hasDerivAt_x_of_far t x y ht').deriv,
      (twistLift_hasDerivAt_y_of_far t x y ht').deriv]
    ring

private theorem saddle_sub_radial_pos {s t saddle : ℝ} (hs : 0 ≤ s)
    (hbd : |deriv (deriv twistTime) t| < saddle) :
    0 < saddle - deriv (deriv twistTime) t * fluxRadialPrimitive s ∧
      0 < saddle + deriv (deriv twistTime) t * fluxRadialPrimitive s := by
  have hp : 0 ≤ fluxRadialPrimitive s := by unfold fluxRadialPrimitive; positivity
  have hq : fluxRadialPrimitive s ≤ 1 := by
    unfold fluxRadialPrimitive
    exact inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg (1 + s)] : 1 ≤ 1 + Real.sqrt (1 + s))
  have h : |deriv (deriv twistTime) t * fluxRadialPrimitive s| < saddle := by
    rw [abs_mul, abs_of_nonneg hp]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans_lt hbd
  exact ⟨by linarith [(abs_lt.mp h).2], by linarith [(abs_lt.mp h).1]⟩

private theorem twistFlux_pairing_inner (boost saddle t x y : ℝ) (hz : (t, x, y) ∈ twistTube)
    (ht : t ^ 2 ≤ 4) (hs : x ^ 2 + y ^ 2 ≤ 16)
    (hbd : |deriv (deriv twistTime) t| < saddle)
    (hreg : fderiv ℝ twistLift (t, x, y) ≠ 0) :
    0 < directionalPartial twistedRealLift.{u} (twistFlux.{u} boost saddle (twistAffine (t, x, y)))
      (twistAffine (t, x, y)) := by
  let r := Real.sqrt (1 + (x ^ 2 + y ^ 2))
  let d := 1 + deriv twistTime t / r
  let k := deriv (deriv twistTime) t * fluxRadialPrimitive (x ^ 2 + y ^ 2)
  let px := (twistContrast t * (2 + x ^ 2 + 3 * y ^ 2) - twistTime t) /
    (r * (1 + (x ^ 2 + y ^ 2)))
  let py := (twistContrast t * (2 + 3 * x ^ 2 + y ^ 2) + twistTime t) /
    (r * (1 + (x ^ 2 + y ^ 2)))
  have hpx : 0 < px := by
    dsimp [px]
    rw [twistContrast_eq_two ht]
    exact div_pos (by nlinarith [(abs_lt.mp (twistTime_abs_lt_four t)).2, sq_nonneg x, sq_nonneg y])
      (by positivity)
  have hpy : 0 < py := by
    dsimp [py]
    rw [twistContrast_eq_two ht]
    exact div_pos (by nlinarith [(abs_lt.mp (twistTime_abs_lt_four t)).1, sq_nonneg x, sq_nonneg y])
      (by positivity)
  have hx : deriv (fun q : ℝ => twistLift (t, q, y)) x = x * px := by
    rw [(twistLift_hasDerivAt_x_of_radial t x y hs).deriv]
    dsimp [px, r]
    ring
  have hy : deriv (fun q : ℝ => twistLift (t, x, q)) y = -y * py := by
    rw [(twistLift_hasDerivAt_y_of_radial t x y hs).deriv]
    dsimp [py, r]
    ring
  have hd : deriv (fun q : ℝ => twistLift (q, x, y)) t = d := by
    rw [(twistLift_hasDerivAt_t t x y).deriv, twistContrast_deriv_eq_zero ht, zero_mul, add_zero]
    dsimp [d, r, twistRadial]
    have hc := (radialCut_plateau hs).1
    unfold twistRadialCut at hc
    rw [hc, one_div]
    ring
  have ⟨hlo, hhi⟩ := saddle_sub_radial_pos (by positivity : 0 ≤ x ^ 2 + y ^ 2) hbd
  rw [twistFlux_inner_formula_closed boost saddle t x y hz ht hs]
  change 0 < directionalPartial twistedRealLift.{u}
    (boxLinearPart (d, (saddle - k) * x, (-saddle - k) * y)) (twistAffine (t, x, y))
  rw [twistLift_box_pairing _ _ _ _ _ _ hz, hd, hx, hy]
  have heq : d * d + (saddle - k) * x * (x * px) + (-saddle - k) * y * (-y * py) =
      d ^ 2 + ((saddle - k) * px) * x ^ 2 + ((saddle + k) * py) * y ^ 2 := by ring
  rw [heq]
  have hx0 := mul_nonneg (mul_nonneg hlo.le hpx.le) (sq_nonneg x)
  have hy0 := mul_nonneg (mul_nonneg hhi.le hpy.le) (sq_nonneg y)
  by_cases hxx : x = 0
  · by_cases hyy : y = 0
    · have hdd : d ≠ 0 := by
        intro hd0
        apply hreg
        apply ContinuousLinearMap.ext
        rintro ⟨a, b, c⟩
        have he := twistLift_box_pairing.{u} t x y a b c hz
        rw [twistedRealLift_partial_in_tube.{u} hz, hd, hx, hy, hd0] at he
        simp only [hxx, hyy, zero_mul, neg_zero, mul_zero, add_zero] at he
        simpa only [directionalPartial, hxx, hyy, ContinuousLinearMap.zero_apply] using he
      linarith [sq_pos_of_ne_zero hdd]
    · linarith [mul_pos (mul_pos hhi hpy) (sq_pos_of_ne_zero hyy), sq_nonneg d]
  · linarith [mul_pos (mul_pos hlo hpx) (sq_pos_of_ne_zero hxx), sq_nonneg d]

private theorem twistFlux_pairing_outer_plateau (saddle t x y : ℝ)
    (hz : (t, x, y) ∈ twistTube) (ht : 4 ≤ t ^ 2) (hs : x ^ 2 + y ^ 2 ≤ 16)
    (hsa : 0 ≤ saddle) :
    0 < directionalPartial twistedRealLift.{u} (twistFlux.{u} 1 saddle (twistAffine (t, x, y)))
      (twistAffine (t, x, y)) := by
  obtain ⟨hc, hdc⟩ := radialCut_plateau hs
  rw [twistFlux_formula 1 saddle t x y hz]
  rw [hc, hdc, twistTime_deriv_of_four_le ht, time_deriv_deriv_of_four_le ht]
  simp only [sub_self, mul_zero, zero_mul, add_zero, zero_sub, neg_zero, sub_zero, mul_one, zero_add]
  rw [twistLift_box_pairing _ _ _ _ _ _ hz, (twistLift_hasDerivAt_x_of_radial t x y hs).deriv,
    (twistLift_hasDerivAt_y_of_radial t x y hs).deriv, twistTime_eq_zero_of_sq ht]
  simp only [zero_div, mul_zero, zero_add, one_mul, zero_sub, sub_zero]
  have hk : 0 ≤ twistContrast t := mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)
  have he : 0 ≤ saddle * twistSaddleTimeCut t :=
    mul_nonneg hsa (Real.smoothTransition.nonneg _)
  have ht' := twistLift_deriv_t_pos_outside t x y (Or.inl (by linarith))
  rw [show x * (saddle * twistSaddleTimeCut t) *
      (x * (twistContrast t * (2 + x ^ 2 + 3 * y ^ 2)) /
        (Real.sqrt (1 + (x ^ 2 + y ^ 2)) * (1 + (x ^ 2 + y ^ 2)))) =
      (x ^ 2 * (saddle * twistSaddleTimeCut t) *
        (twistContrast t * (2 + x ^ 2 + 3 * y ^ 2))) /
        (Real.sqrt (1 + (x ^ 2 + y ^ 2)) * (1 + (x ^ 2 + y ^ 2))) by ring,
    show y * (-(saddle * twistSaddleTimeCut t)) *
      (y * (-twistContrast t * (2 + 3 * x ^ 2 + y ^ 2)) /
        (Real.sqrt (1 + (x ^ 2 + y ^ 2)) * (1 + (x ^ 2 + y ^ 2)))) =
      (y ^ 2 * (saddle * twistSaddleTimeCut t) *
        (twistContrast t * (2 + 3 * x ^ 2 + y ^ 2))) /
        (Real.sqrt (1 + (x ^ 2 + y ^ 2)) * (1 + (x ^ 2 + y ^ 2))) by ring]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by simpa using ht') (by positivity))
    (by positivity)
private theorem pairing_eq_dotProduct (y v : E3) :
    directionalPartial twistedRealLift.{u} v y =
      twistedLiftGradient.{u} y ⬝ᵥ (fun j => v j) := by
  have hv : ∑ j : Fin 3, v j • (PiLp.single 2 j 1 : E3) = v := by
    ext i
    simp [PiLp.smul_apply, PiLp.single_apply, Pi.single_apply, smul_eq_mul]
  let D := fderiv ℝ twistedRealLift.{u} y
  change D v = ∑ j : Fin 3, D (PiLp.single 2 j 1) * v j
  calc
    D v = D (∑ j : Fin 3, v j • (PiLp.single 2 j 1 : E3)) := congrArg D hv.symm
    _ = _ := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, mul_comm]

private theorem twistLift_fderiv_ne_zero_of_time {t x y : ℝ}
    (h : 0 < deriv (fun r : ℝ => twistLift (r, x, y)) t) :
    fderiv ℝ twistLift (t, x, y) ≠ 0 := by
  have he := boxPartial_t (twistLift_smooth.differentiable (by simp)) t x y _
    (twistLift_hasDerivAt_t t x y)
  rw [← (twistLift_hasDerivAt_t t x y).deriv] at he
  unfold directionalPartial at he
  intro hzero
  rw [hzero, ContinuousLinearMap.zero_apply] at he
  exact h.ne' he.symm

private theorem exists_positive_flux :
    ∃ boost saddle : ℝ, (∀ t : ℝ, |deriv (deriv twistTime) t| < saddle) ∧
      ∀ y : E3, twistedLiftGradient.{u} y ≠ 0 →
        0 < twistedLiftGradient.{u} y ⬝ᵥ (fun j => twistFlux.{u} boost saddle y j) := by
  obtain ⟨saddle, hsad, hbd⟩ := exists_saddle_bound
  let K : Set BoxCoords := twistFluxSupport ∩ {z |
    9 / 4 ≤ z.1 ^ 2 ∨ 16 ≤ twistRadiusSq z}
  let B := fun z : BoxCoords =>
    twistedLiftGradient.{u} (twistAffine z) ⬝ᵥ (fun j => twistFlux.{u} 1 saddle (twistAffine z) j)
  let G := fun z : BoxCoords => boostCoefficient z.1 (twistRadiusSq z) *
    (1 + twistRadial (twistRadiusSq z) *
      (deriv twistTime z.1 + deriv twistContrast z.1 * (z.2.1 ^ 2 - z.2.2 ^ 2)))
  have hcₜ : Continuous (fun z : BoxCoords => z.1 ^ 2) := by fun_prop
  have hcᵣ : Continuous twistRadiusSq := by unfold twistRadiusSq; fun_prop
  have hClosed : IsClosed {z : BoxCoords | 9 / 4 ≤ z.1 ^ 2 ∨ 16 ≤ twistRadiusSq z} :=
    (isClosed_le continuous_const hcₜ).union (isClosed_le continuous_const hcᵣ)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right hClosed
  have hB : Continuous B := by
    apply continuous_finset_sum
    intro j _
    exact (((directionalPartial_smooth twistedRealLift_smooth _).continuous.comp
      twistAffine_smooth.continuous).mul ((euclidean_coord_smooth j).continuous.comp
        ((twistFlux_smooth 1 saddle).continuous.comp twistAffine_smooth.continuous)))
  have hG : Continuous G := by
    have hc := radialCut_smooth.continuous.comp hcᵣ
    have hp := fluxTimeCut_smooth.continuous.comp (continuous_fst : Continuous (Prod.fst : BoxCoords → ℝ))
    have hcd := (smooth_deriv_smooth radialCut_smooth).continuous.comp hcᵣ
    have hd := (smooth_deriv_smooth twistTime_smooth).continuous.comp (continuous_fst : Continuous (Prod.fst : BoxCoords → ℝ))
    have hk := (smooth_deriv_smooth twistContrast_smooth).continuous.comp (continuous_fst : Continuous (Prod.fst : BoxCoords → ℝ))
    have hroot : Continuous (fun z : BoxCoords => Real.sqrt (1 + twistRadiusSq z)) :=
      Real.continuous_sqrt.comp (continuous_const.add hcᵣ)
    have hr : Continuous (fun z : BoxCoords => twistRadial (twistRadiusSq z)) :=
      hc.div hroot fun z => (Real.sqrt_pos.mpr (by linarith [twistRadiusSq_nonneg z])).ne'
    have hxy : Continuous (fun z : BoxCoords => z.2.1 ^ 2 - z.2.2 ^ 2) := by fun_prop
    exact (continuous_const.sub (hp.mul (hc.add (hcᵣ.mul hcd)))).mul
      (continuous_const.add (hr.mul (hd.add (hk.mul hxy))))
  have hG_eq (t x y : ℝ) : G (t, x, y) =
      boostCoefficient t (x ^ 2 + y ^ 2) * deriv (fun r : ℝ => twistLift (r, x, y)) t := by
    rw [(twistLift_hasDerivAt_t t x y).deriv]
    rfl
  have hG_nonneg : ∀ z ∈ K, 0 ≤ G z := by
    rintro ⟨t, x, y⟩ ⟨_, hz⟩
    rw [hG_eq]
    exact mul_nonneg (boostCoefficient_nonneg (by positivity))
      (twistLift_deriv_t_pos_outside t x y hz).le
  have hBase_pos : ∀ z ∈ K, G z = 0 → 0 < B z := by
    rintro ⟨t, x, y⟩ ⟨hKz, hz⟩ hzero
    rw [hG_eq] at hzero
    have hT := twistLift_deriv_t_pos_outside t x y hz
    have hG₀ := (mul_eq_zero.mp hzero).resolve_right hT.ne'
    have hs : x ^ 2 + y ^ 2 ≤ 16 :=
      le_of_not_gt fun hs => (boostCoefficient_pos_of_radial (t := t) hs).ne' hG₀
    let hz' := twistFluxSupport_subset_tube hKz
    change 0 < twistedLiftGradient.{u} (twistAffine (t, x, y)) ⬝ᵥ _
    rw [← pairing_eq_dotProduct]
    by_cases ht : 4 ≤ t ^ 2
    · exact twistFlux_pairing_outer_plateau saddle t x y hz' ht hs hsad.le
    · exact twistFlux_pairing_inner 1 saddle t x y hz' (by linarith) hs (hbd t)
        (twistLift_fderiv_ne_zero_of_time hT)
  obtain ⟨b, hb, hbpos⟩ := exists_boost_on_compact hK hB hG hG_nonneg hBase_pos
  let boost := 1 + b
  refine ⟨boost, saddle, hbd, fun y hy => ?_⟩
  by_cases hyq : torusQuotient.{u} y ∈ twistTubeMap.{u} '' twistFluxSupport
  · obtain ⟨⟨t, x, q⟩, hz, hq⟩ := hyq
    let z : BoxCoords := (t, x, q)
    let d := y - twistAffine z
    have hd : torusQuotient.{u} d = 0 := by
      change torusQuotient.{u} (y - twistAffine z) = 0
      rw [map_sub, show torusQuotient.{u} (twistAffine z) = torusQuotient.{u} y from hq, sub_self]
    have hy' : y = twistAffine z + d := by dsimp [d]; abel
    rw [hy', twistedLiftGradient_periodic hd, twistFlux_periodic boost saddle hd, ← pairing_eq_dotProduct]
    rw [hy', twistedLiftGradient_periodic hd] at hy
    have hTube := twistFluxSupport_subset_tube hz
    by_cases hzK : z ∈ K
    · rw [twistFlux_pairing_affine _ _ _ _ _ hTube, pairing_eq_dotProduct]
      rw [show boost - 1 = b by dsimp [boost]; ring, ← hG_eq]
      exact hbpos z hzK
    · have hn : ¬ (9 / 4 ≤ t ^ 2 ∨ 16 ≤ x ^ 2 + q ^ 2) := fun h => hzK ⟨hz, h⟩
      push_neg at hn
      have hreg : fderiv ℝ twistLift z ≠ 0 := by
        intro hzero
        apply hy
        have he := (twistedRealLift_eq_in_tube.{u} hTube).fderiv_eq (𝕜 := ℝ)
        have hD := twistLift_smooth.differentiable (by simp)
        rw [fderiv_comp _ (hD _) (twistAffineInv_smooth.differentiable (by simp) _),
          show twistAffineInv (twistAffine (t, x, q)) = z from twistAffineHomeomorph.left_inv z,
          hzero, ContinuousLinearMap.zero_comp] at he
        funext j
        simp [twistedLiftGradient, directionalPartial, z, he]
      exact twistFlux_pairing_inner boost saddle t x q hTube (by linarith [hn.1])
        hn.2.le (hbd t) hreg
  · rw [← pairing_eq_dotProduct, twistFlux_pairing_outside boost saddle hyq]
    dsimp [boost]
    linarith
/- Use a smooth diagonal density in the box coordinates near the critical points. -/
private noncomputable def innerRoot (z : BoxCoords) : ℝ :=
  Real.sqrt (1 + twistRadiusSq z)

private noncomputable def innerSlopeX (z : BoxCoords) : ℝ :=
  (2 * (2 + z.2.1 ^ 2 + 3 * z.2.2 ^ 2) - twistTime z.1) /
    (innerRoot z * (1 + twistRadiusSq z))

private noncomputable def innerSlopeY (z : BoxCoords) : ℝ :=
  (2 * (2 + 3 * z.2.1 ^ 2 + z.2.2 ^ 2) + twistTime z.1) /
    (innerRoot z * (1 + twistRadiusSq z))

private theorem innerSlopeX_pos (z : BoxCoords) : 0 < innerSlopeX z := by
  unfold innerSlopeX innerRoot twistRadiusSq
  have h := (abs_lt.mp (twistTime_abs_lt_four z.1)).2
  exact div_pos (by nlinarith [sq_nonneg z.2.1, sq_nonneg z.2.2]) (by positivity)

private theorem innerSlopeY_pos (z : BoxCoords) : 0 < innerSlopeY z := by
  unfold innerSlopeY innerRoot twistRadiusSq
  have h := (abs_lt.mp (twistTime_abs_lt_four z.1)).1
  exact div_pos (by nlinarith [sq_nonneg z.2.1, sq_nonneg z.2.2]) (by positivity)

private noncomputable def innerFluxCorrection (z : BoxCoords) : ℝ :=
  deriv (deriv twistTime) z.1 * fluxRadialPrimitive (twistRadiusSq z)

private noncomputable def innerDensity (saddle : ℝ) (z : BoxCoords) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let T : Fin 3 → ℝ := fun i => twistTimeDirection i
  let X : Fin 3 → ℝ := fun i => twistXDirection i
  let Y : Fin 3 → ℝ := fun i => twistYDirection i
  vecMulVec T T + ((saddle - innerFluxCorrection z) / innerSlopeX z) • vecMulVec X X +
    ((saddle + innerFluxCorrection z) / innerSlopeY z) • vecMulVec Y Y

private theorem innerDensity_pos (saddle : ℝ)
    (hbd : ∀ t : ℝ, |deriv (deriv twistTime) t| < saddle) (z : BoxCoords) :
    (innerDensity saddle z).PosDef := by
  let T : Fin 3 → ℝ := fun i => twistTimeDirection i
  let X : Fin 3 → ℝ := fun i => twistXDirection i
  let Y : Fin 3 → ℝ := fun i => twistYDirection i
  let b := (saddle - innerFluxCorrection z) / innerSlopeX z
  let c := (saddle + innerFluxCorrection z) / innerSlopeY z
  have ⟨hL, hR⟩ := saddle_sub_radial_pos (twistRadiusSq_nonneg z) (hbd z.1)
  have hb : 0 < b := div_pos hL (innerSlopeX_pos z)
  have hc : 0 < c := div_pos hR (innerSlopeY_pos z)
  change (vecMulVec T T + b • vecMulVec X X + c • vecMulVec Y Y).PosDef
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [vecMulVec, mul_comm]
  intro w hw
  have hstar : star w = w := by ext i; rfl
  rw [hstar, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    dotProduct_add, dotProduct_add]
  simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm w T, dotProduct_comm w X, dotProduct_comm w Y]
  have h₀ : 0 ≤ (T ⬝ᵥ w) * (T ⬝ᵥ w) := mul_self_nonneg _
  have h₁ : 0 ≤ b * (X ⬝ᵥ w) * (X ⬝ᵥ w) := by
    rw [mul_assoc]; exact mul_nonneg hb.le (mul_self_nonneg _)
  have h₂ : 0 ≤ c * (Y ⬝ᵥ w) * (Y ⬝ᵥ w) := by
    rw [mul_assoc]; exact mul_nonneg hc.le (mul_self_nonneg _)
  by_cases hX : X ⬝ᵥ w = 0
  · by_cases hY : Y ⬝ᵥ w = 0
    · have hT : T ⬝ᵥ w ≠ 0 := by
        intro hT
        apply hw
        have hx : w 1 = 0 := by
          rw [dotProduct, Fin.sum_univ_three] at hX
          change (0 : ℝ) * w 0 + (1 / 20000) * w 1 + 0 * w 2 = 0 at hX
          linarith only [hX]
        have hy : w 2 = 0 := by
          rw [dotProduct, Fin.sum_univ_three] at hY
          change (0 : ℝ) * w 0 + 0 * w 1 + (1 / 20000) * w 2 = 0 at hY
          linarith only [hY]
        have ht : w 0 = 0 := by
          rw [dotProduct, Fin.sum_univ_three] at hT
          change (1 : ℝ) * w 0 + (1 / 1000) * w 1 + 0 * w 2 = 0 at hT
          linarith only [hT, hx]
        funext i
        fin_cases i <;> assumption
      have hp : 0 < (T ⬝ᵥ w) * (T ⬝ᵥ w) := mul_self_pos.mpr hT
      linarith
    · have hp : 0 < c * (Y ⬝ᵥ w) * (Y ⬝ᵥ w) := by
        rw [mul_assoc]; exact mul_pos hc (mul_self_pos.mpr hY)
      linarith
  · have hp : 0 < b * (X ⬝ᵥ w) * (X ⬝ᵥ w) := by
      rw [mul_assoc]; exact mul_pos hb (mul_self_pos.mpr hX)
    linarith

private theorem innerDensity_smooth (saddle : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun z : BoxCoords => innerDensity saddle z i j) := by
  have hs : ContDiff ℝ ∞ twistRadiusSq := by unfold twistRadiusSq; fun_prop
  have hr : ContDiff ℝ ∞ innerRoot :=
    (contDiff_const.add hs).sqrt fun z => by linarith [twistRadiusSq_nonneg z]
  have ht := twistTime_smooth.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : BoxCoords → ℝ))
  have hden := hr.mul ((contDiff_const (c := (1 : ℝ))).add hs)
  have hden₀ (z : BoxCoords) : innerRoot z * (1 + twistRadiusSq z) ≠ 0 := by
    unfold innerRoot twistRadiusSq
    positivity
  have hx : ContDiff ℝ ∞ innerSlopeX := by
    unfold innerSlopeX
    exact (ContDiff.sub (by fun_prop) ht).div hden hden₀
  have hy : ContDiff ℝ ∞ innerSlopeY := by
    unfold innerSlopeY
    exact (ContDiff.add (by fun_prop) ht).div hden hden₀
  have hk : ContDiff ℝ ∞ innerFluxCorrection := by
    unfold innerFluxCorrection
    refine ((smooth_deriv_smooth (smooth_deriv_smooth twistTime_smooth)).comp
      contDiff_fst).mul ?_
    change ContDiff ℝ ∞ (fun z => (1 + innerRoot z)⁻¹)
    exact (contDiff_const.add hr).inv fun z => by unfold innerRoot; positivity
  simp only [innerDensity, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (contDiff_const.add (((contDiff_const.sub hk).div hx
    (fun z => (innerSlopeX_pos z).ne')).mul contDiff_const)).add
    (((contDiff_const.add hk).div hy (fun z => (innerSlopeY_pos z).ne')).mul contDiff_const)

private theorem innerDensity_mul_gradient (boost saddle t x y : ℝ)
    (hz : (t, x, y) ∈ twistTube) (ht : t ^ 2 ≤ 4) (hs : x ^ 2 + y ^ 2 ≤ 16) :
    innerDensity saddle (t, x, y) *ᵥ twistedLiftGradient.{u} (twistAffine (t, x, y)) =
      fun i => twistFlux.{u} boost saddle (twistAffine (t, x, y)) i := by
  let z : BoxCoords := (t, x, y)
  let a := twistedLiftGradient.{u} (twistAffine z)
  let T : Fin 3 → ℝ := fun i => twistTimeDirection i
  let X : Fin 3 → ℝ := fun i => twistXDirection i
  let Y : Fin 3 → ℝ := fun i => twistYDirection i
  let b := (saddle - innerFluxCorrection z) / innerSlopeX z
  let c := (saddle + innerFluxCorrection z) / innerSlopeY z
  let r := innerRoot z
  let d := 1 + deriv twistTime t / r
  have hd : T ⬝ᵥ a = d := by
    rw [dotProduct_comm]
    change twistedLiftGradient.{u} (twistAffine z) ⬝ᵥ (fun i => twistTimeDirection i) = _
    rw [← pairing_eq_dotProduct, ← boxLinearPart_time]
    have hh := twistLift_box_pairing t x y 1 0 0 hz
    change directionalPartial twistedRealLift.{u} (boxLinearPart boxTimeDirection) (twistAffine z) = _ at hh
    rw [hh, one_mul, zero_mul, zero_mul, add_zero, add_zero,
      (twistLift_hasDerivAt_t t x y).deriv, twistContrast_deriv_eq_zero ht, zero_mul, add_zero]
    have hc := (radialCut_plateau hs).1
    unfold twistRadialCut at hc
    dsimp [d, r, z, innerRoot, twistRadiusSq, twistRadial]
    rw [hc]
    ring
  have hx : X ⬝ᵥ a = x * innerSlopeX z := by
    rw [dotProduct_comm]
    change twistedLiftGradient.{u} (twistAffine z) ⬝ᵥ (fun i => twistXDirection i) = _
    rw [← pairing_eq_dotProduct, ← boxLinearPart_x]
    have hh := twistLift_box_pairing t x y 0 1 0 hz
    change directionalPartial twistedRealLift.{u} (boxLinearPart boxXDirection) (twistAffine z) = _ at hh
    rw [hh, zero_mul, one_mul, zero_mul, zero_add, add_zero,
      (twistLift_hasDerivAt_x_of_radial t x y hs).deriv, twistContrast_eq_two ht]
    dsimp [z, innerSlopeX, innerRoot, twistRadiusSq]
    ring
  have hy : Y ⬝ᵥ a = -y * innerSlopeY z := by
    rw [dotProduct_comm]
    change twistedLiftGradient.{u} (twistAffine z) ⬝ᵥ (fun i => twistYDirection i) = _
    rw [← pairing_eq_dotProduct, ← boxLinearPart_y]
    have hh := twistLift_box_pairing t x y 0 0 1 hz
    change directionalPartial twistedRealLift.{u} (boxLinearPart boxYDirection) (twistAffine z) = _ at hh
    rw [hh, zero_mul, zero_mul, one_mul, zero_add, zero_add,
      (twistLift_hasDerivAt_y_of_radial t x y hs).deriv, twistContrast_eq_two ht]
    dsimp [z, innerSlopeY, innerRoot, twistRadiusSq]
    ring
  rw [twistFlux_inner_formula_closed boost saddle t x y hz ht hs]
  change (vecMulVec T T + b • vecMulVec X X + c • vecMulVec Y Y) *ᵥ a = _
  rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
  simp only [op_smul_eq_smul]
  rw [hd, hx, hy, smul_smul, smul_smul]
  have hb : b * (x * innerSlopeX z) = (saddle - innerFluxCorrection z) * x := by
    dsimp [b]
    field_simp [(innerSlopeX_pos z).ne']
  have hc : c * (-y * innerSlopeY z) = (-saddle - innerFluxCorrection z) * y := by
    dsimp [c]
    field_simp [(innerSlopeY_pos z).ne']
    ring
  rw [hb, hc]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, T, X, Y, boxLinearPart, PiLp.add_apply, PiLp.smul_apply]
  change _ = d * twistTimeDirection i +
    ((saddle - innerFluxCorrection z) * x * twistXDirection i +
      (-saddle - innerFluxCorrection z) * y * twistYDirection i)
  ring
/- Glue the two positive densities with a cutoff supported on the inner profile. -/
private noncomputable def innerWeight (z : BoxCoords) : ℝ :=
  Real.smoothTransition ((4 - z.1 ^ 2) / (7 / 4)) *
    Real.smoothTransition ((16 - twistRadiusSq z) / 15)

private theorem innerWeight_smooth : ContDiff ℝ ∞ innerWeight := by
  unfold innerWeight twistRadiusSq
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem innerWeight_mem_Icc (z : BoxCoords) : innerWeight z ∈ Icc (0 : ℝ) 1 := by
  unfold innerWeight
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

private theorem innerWeight_one {z : BoxCoords} (ht : z.1 ^ 2 ≤ 9 / 4)
    (hs : twistRadiusSq z ≤ 1) : innerWeight z = 1 := by
  unfold innerWeight
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (4 - z.1 ^ 2) / (7 / 4)),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (16 - twistRadiusSq z) / 15), one_mul]

private theorem innerWeight_nonzero {z : BoxCoords} (hz : innerWeight z ≠ 0) :
    z.1 ^ 2 < 4 ∧ twistRadiusSq z < 16 := by
  unfold innerWeight at hz
  constructor
  · exact lt_of_not_ge fun hn => hz (by rw [Real.smoothTransition.zero_of_nonpos
      (by linarith : (4 - z.1 ^ 2) / (7 / 4) ≤ 0), zero_mul])
  · exact lt_of_not_ge fun hn => hz (by rw [Real.smoothTransition.zero_of_nonpos
      (by linarith : (16 - twistRadiusSq z) / 15 ≤ 0), mul_zero])

private theorem innerWeight_zero_outside {z : BoxCoords} (hz : z ∉ twistFluxSupport) :
    innerWeight z = 0 := by
  by_contra h
  obtain ⟨ht, hs⟩ := innerWeight_nonzero h
  obtain ⟨t, x, y⟩ := z
  change x ^ 2 + y ^ 2 < 16 at hs
  change t ^ 2 < 4 at ht
  exact hz ⟨⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
    ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩

private noncomputable def liftedInnerWeight (y : E3) : ℝ :=
  extendFromTwistTube.{u} innerWeight 0 (torusQuotient.{u} y)

private noncomputable def liftedInnerDensity (saddle : ℝ) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => extendFromTwistTube.{u} (fun z => innerWeight z * innerDensity saddle z i j)
    0 (torusQuotient.{u} y)

private theorem liftedInnerWeight_smooth : ContDiff ℝ ∞ liftedInnerWeight.{u} :=
  extendFromTwistTube_comp_smooth innerWeight_smooth 0
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) twistFluxSupport_subset_tube
    (fun _ hz => innerWeight_zero_outside hz)

private theorem liftedInnerDensity_smooth (saddle : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun y => liftedInnerDensity.{u} saddle y i j) :=
  extendFromTwistTube_comp_smooth (innerWeight_smooth.mul (innerDensity_smooth saddle i j)) 0
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) twistFluxSupport_subset_tube
    (fun _ hz => by rw [innerWeight_zero_outside hz, zero_mul])

private theorem liftedInnerWeight_value (y : E3) : liftedInnerWeight.{u} y ∈ Icc (0 : ℝ) 1 := by
  unfold liftedInnerWeight extendFromTwistTube
  split
  · exact innerWeight_mem_Icc _
  · norm_num

private theorem liftedInnerWeight_one_near_critical {y : E3} (hy : twistedLiftGradient.{u} y = 0) :
    liftedInnerWeight.{u} =ᶠ[𝓝 y] fun _ => 1 := by
  by_cases hq : torusQuotient.{u} y ∈ twistTubeMap.{u} '' twistSupport
  · obtain ⟨z, hz, hq⟩ := hq
    let d := twistAffine z - y
    have hd : torusQuotient.{u} d = 0 := by
      change torusQuotient.{u} (twistAffine z - y) = 0
      rw [map_sub, show torusQuotient.{u} (twistAffine z) = torusQuotient.{u} y from hq, sub_self]
    have hdy : y + d = twistAffine z := by dsimp [d]; abel
    have hy' : twistedLiftGradient.{u} (twistAffine z) = 0 := by
      rw [← hdy, twistedLiftGradient_periodic hd y, hy]
    have hTube := twistSupport_subset_tube hz
    have hc : fderiv ℝ twistLift z = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      have he := twistedRealLift_partial_in_tube.{u} (v := v) hTube
      rw [pairing_eq_dotProduct, hy', zero_dotProduct] at he
      simpa [directionalPartial] using he.symm
    obtain ⟨ht, hx, hw⟩ := twistLift_critical_coordinates z hc
    have hs : twistRadiusSq z = 0 := by simp [twistRadiusSq, hx, hw]
    have hp : ∀ᶠ q : BoxCoords in 𝓝 z, innerWeight q = 1 := by
      have ht' : ∀ᶠ q : BoxCoords in 𝓝 z, q.1 ^ 2 < 9 / 4 :=
        ((continuous_fst : Continuous (Prod.fst : BoxCoords → ℝ)).pow 2).continuousAt
          (Iio_mem_nhds (by change z.1 ^ 2 < 9 / 4; rw [ht]; norm_num))
      have hs' : ∀ᶠ q : BoxCoords in 𝓝 z, twistRadiusSq q < 1 := by
        have hh : Continuous twistRadiusSq := by unfold twistRadiusSq; fun_prop
        exact hh.continuousAt (Iio_mem_nhds (by rw [hs]; norm_num))
      filter_upwards [ht', hs'] with q hqt hqs
      exact innerWeight_one hqt.le hqs.le
    have hp' : ∀ᶠ w : E3 in 𝓝 (twistAffine z), innerWeight (twistAffineInv w) = 1 := by
      have hl : twistAffineInv (twistAffine z) = z := twistAffineHomeomorph.left_inv z
      rw [← hl] at hp
      exact twistAffineHomeomorph.symm.continuous.continuousAt hp
    have he := extendFromTwistTube_comp_eventuallyEq.{u} innerWeight 0 hTube
    have hh : ∀ᶠ w : E3 in 𝓝 (twistAffine z), liftedInnerWeight.{u} w = 1 := by
      filter_upwards [he, hp'] with w h₁ h₂
      exact h₁.trans h₂
    rw [← hdy] at hh
    filter_upwards [(continuous_id.add continuous_const).continuousAt hh] with w hw
    change extendFromTwistTube.{u} innerWeight 0 (torusQuotient.{u} (w + d)) = 1 at hw
    simpa only [map_add, hd, add_zero, liftedInnerWeight] using hw
  · have he := (twistedRealLift_eq_outside.{u} hq).fderiv_eq (𝕜 := ℝ)
    have hh := congrFun hy 0
    change fderiv ℝ twistedRealLift.{u} y (PiLp.single 2 0 1) = 0 at hh
    let p : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0
    rw [he] at hh
    change fderiv ℝ p y (PiLp.single 2 0 1) = 0 at hh
    rw [p.fderiv] at hh
    have hfalse : (1 : ℝ) = 0 := by simpa [p, PiLp.single_apply] using hh
    exact (one_ne_zero hfalse).elim

private theorem liftedInnerDensity_spec (boost saddle : ℝ)
    (hbd : ∀ t : ℝ, |deriv (deriv twistTime) t| < saddle) (y : E3) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.PosDef ∧
      liftedInnerDensity.{u} saddle y = liftedInnerWeight.{u} y • Q ∧
      (liftedInnerWeight.{u} y ≠ 0 →
        Q *ᵥ twistedLiftGradient.{u} y = fun i => twistFlux.{u} boost saddle y i) := by
  by_cases hp : torusQuotient.{u} y ∈ twistTubeMap.{u} '' twistTube
  · obtain ⟨⟨t, x, q⟩, hz, hq⟩ := hp
    let z : BoxCoords := (t, x, q)
    let d := y - twistAffine z
    have hd : torusQuotient.{u} d = 0 := by
      change torusQuotient.{u} (y - twistAffine z) = 0
      rw [map_sub, show torusQuotient.{u} (twistAffine z) = torusQuotient.{u} y from hq, sub_self]
    have hy' : y = twistAffine z + d := by dsimp [d]; abel
    have hW : liftedInnerWeight.{u} y = innerWeight z := by
      unfold liftedInnerWeight
      rw [← hq, extendFromTwistTube_eq _ _ hz]
    have hL (i j : Fin 3) : liftedInnerDensity.{u} saddle y i j =
        innerWeight z * innerDensity saddle z i j := by
      unfold liftedInnerDensity
      rw [← hq, extendFromTwistTube_eq _ _ hz]
    refine ⟨innerDensity saddle z, innerDensity_pos saddle hbd z, ?_, ?_⟩
    · ext i j
      rw [hL, hW]
      rfl
    · rw [hW]
      intro hne
      obtain ⟨ht, hs⟩ := innerWeight_nonzero hne
      rw [hy', twistedLiftGradient_periodic hd, twistFlux_periodic boost saddle hd]
      exact innerDensity_mul_gradient boost saddle t x q hz ht.le hs.le
  · have hW : liftedInnerWeight.{u} y = 0 := by
      unfold liftedInnerWeight extendFromTwistTube
      rw [dif_neg hp]
    have hL (i j : Fin 3) : liftedInnerDensity.{u} saddle y i j = 0 := by
      unfold liftedInnerDensity extendFromTwistTube
      rw [dif_neg hp]
    refine ⟨1, Matrix.PosDef.one, ?_, fun hn => (hn hW).elim⟩
    ext i j
    rw [hL, hW, zero_smul]
    rfl

private theorem exists_torus_density :
    ∃ (boost saddle : ℝ) (A : E3 → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun y => A y i j)) ∧
      (∀ y, (A y).PosDef) ∧
      (∀ d : E3, torusQuotient.{u} d = 0 → ∀ y : E3, A (y + d) = A y) ∧
      (∀ y : E3, A y *ᵥ twistedLiftGradient.{u} y = fun j => twistFlux.{u} boost saddle y j) := by
  obtain ⟨boost, saddle, hbd, hp⟩ := exists_positive_flux.{u}
  let a := twistedLiftGradient.{u}
  let v := fun y : E3 => fun j => twistFlux.{u} boost saddle y j
  let R := fun y => densityOfFlux (a y) (v y)
  let W := liftedInnerWeight.{u}
  let L := liftedInnerDensity.{u} saddle
  let A := fun y : E3 => L y + (1 - W y) • R y
  refine ⟨boost, saddle, A, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : a y = 0
    · apply (liftedInnerDensity_smooth.{u} saddle i j).contDiffAt.congr_of_eventuallyEq
      filter_upwards [liftedInnerWeight_one_near_critical hy] with w hw
      change W w = 1 at hw
      simp [A, L, hw]
    · exact (liftedInnerDensity_smooth.{u} saddle i j).contDiffAt.add
        (((contDiff_const.sub liftedInnerWeight_smooth.{u}).contDiffAt).mul
          ((local_density_from_pairing boost saddle y (hp y hy)).1 i j))
  · intro y
    obtain ⟨Q, hQ, hL, _⟩ := liftedInnerDensity_spec boost saddle hbd y
    have hW := liftedInnerWeight_value.{u} y
    change W y ∈ Icc (0 : ℝ) 1 at hW
    change (L y + (1 - W y) • R y).PosDef
    change L y = W y • Q at hL
    rw [hL]
    by_cases h₀ : W y = 0
    · have hy : a y ≠ 0 := by
        intro hy
        have h₁ := (liftedInnerWeight_one_near_critical hy).eq_of_nhds
        change W y = 1 at h₁
        linarith
      simpa [h₀] using densityOfFlux_posDef (a y) (v y) (hp y hy)
    · have hWp : 0 < W y := lt_of_le_of_ne hW.1 (fun h => h₀ h.symm)
      by_cases h₁ : W y = 1
      · simpa [h₁] using hQ
      have hy : a y ≠ 0 := fun hy => h₁ (liftedInnerWeight_one_near_critical hy).eq_of_nhds
      have hR := densityOfFlux_posDef (a y) (v y) (hp y hy)
      exact (hQ.smul hWp).add (hR.smul (sub_pos.mpr (lt_of_le_of_ne hW.2 h₁)))
  · intro d hd y
    ext i j
    simp only [A, L, W, R, Matrix.add_apply, Matrix.smul_apply,
      liftedInnerDensity, liftedInnerWeight, map_add, hd, add_zero,
      a, v, twistedLiftGradient_periodic hd, twistFlux_periodic boost saddle hd]
  · intro y
    obtain ⟨Q, _, hL, hQ⟩ := liftedInnerDensity_spec boost saddle hbd y
    change (L y + (1 - W y) • R y) *ᵥ a y = v y
    change L y = W y • Q at hL
    rw [hL, add_mulVec, smul_mulVec, smul_mulVec]
    by_cases h₀ : W y = 0
    · have hy : a y ≠ 0 := by
        intro hy
        have h₁ := (liftedInnerWeight_one_near_critical hy).eq_of_nhds
        change W y = 1 at h₁
        linarith
      simp [h₀, R, densityOfFlux_mulVec (a y) (v y) (hp y hy)]
    · have he : Q *ᵥ a y = v y := hQ h₀
      rw [he]
      by_cases h₁ : W y = 1
      · simp [h₁]
      have hy : a y ≠ 0 := fun hy => h₁ (liftedInnerWeight_one_near_critical hy).eq_of_nhds
      rw [show R y *ᵥ a y = v y from densityOfFlux_mulVec _ _ (hp y hy), ← add_smul]
      simp

open OMA.S_mo_485642 Set Filter Topology Matrix
open scoped Manifold ContDiff Topology Matrix RealInnerProductSpace

private def puncturedE3 : TopologicalSpace.Opens E3 :=
  ⟨{x | x ≠ 0}, isClosed_singleton.isOpen_compl⟩

private noncomputable def normalizedVector (x : E3) : E3 := ‖x‖⁻¹ • x

private theorem normalizedVector_mem_sphere {x : E3} (hx : x ≠ 0) :
    normalizedVector x ∈ Metric.sphere 0 1 := by
  rw [normalizedVector, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem normalizedVector_contDiffAt {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ normalizedVector x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private noncomputable def radialProjection (x : puncturedE3) : UnitSphere :=
  ⟨normalizedVector x, normalizedVector_mem_sphere x.property⟩

private theorem radialProjection_smooth :
    ContMDiff Model3 (𝓡 2) ∞ radialProjection := by
  haveI : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [finrank_euclideanSpace_fin]⟩
  apply ContMDiff.codRestrict_sphere
  intro x
  exact (normalizedVector_contDiffAt x.property).contMDiffAt.comp x
    (contMDiff_subtype_val x)

private theorem sphereInPunctured_ne (x : UnitSphere) : (x : E3) ≠ 0 := by
  have hn : ‖(x : E3)‖ = 1 := by simpa using x.property
  exact fun h => by simpa [h] using hn

private noncomputable def sphereInPunctured (x : UnitSphere) : puncturedE3 :=
  ⟨x, sphereInPunctured_ne x⟩

private theorem radialProjection_sphereInPunctured (x : UnitSphere) :
    radialProjection (sphereInPunctured x) = x := by
  apply Subtype.ext
  have hn : ‖(x : E3)‖ = 1 := by simpa using x.property
  simp [radialProjection, normalizedVector, sphereInPunctured, hn]

private noncomputable def homogeneousExtension (e : UnitSphere → E3) (x : E3) : E3 :=
  if h : x ≠ 0 then e (radialProjection ⟨x, h⟩) else 0

private theorem homogeneousExtension_smooth {e : UnitSphere → E3}
    (he : ContMDiff (𝓡 2) Model3 ∞ e) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (homogeneousExtension e) x := by
  let y : puncturedE3 := ⟨x, hx⟩
  apply ContMDiffAt.contDiffAt
  change ContMDiffAt Model3 Model3 ∞ (homogeneousExtension e) (y : E3)
  apply (contMDiffAt_subtype_iff (U := puncturedE3) (x := y)).mp
  have h : homogeneousExtension e ∘ (Subtype.val : puncturedE3 → E3) =
      e ∘ radialProjection := by
    funext z
    exact dif_pos z.property
  change ContMDiffAt Model3 Model3 ∞ (homogeneousExtension e ∘ Subtype.val) y
  rw [h]
  exact (he.comp radialProjection_smooth) y

private theorem homogeneousExtension_sphere (e : UnitSphere → E3) (x : UnitSphere) :
    homogeneousExtension e x = e x := by
  rw [homogeneousExtension, dif_pos (sphereInPunctured_ne x)]
  exact congrArg e (radialProjection_sphereInPunctured x)

private theorem homogeneousExtension_smul {e : UnitSphere → E3} {x : E3}
    (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    homogeneousExtension e (t • x) = homogeneousExtension e x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  rw [homogeneousExtension, dif_pos htx, homogeneousExtension, dif_pos hx]
  congr 1
  apply Subtype.ext
  change normalizedVector (t • x) = normalizedVector x
  unfold normalizedVector
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul]
  congr 1
  field_simp [ht.ne', norm_ne_zero_iff.mpr hx]

private theorem homogeneousExtension_fderiv_radial {e : UnitSphere → E3}
    (he : ContMDiff (𝓡 2) Model3 ∞ e) {x : E3} (hx : x ≠ 0) :
    fderiv ℝ (homogeneousExtension e) x x = 0 := by
  have hs : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hd := ((homogeneousExtension_smooth he hx).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt (homogeneousExtension e) (fderiv ℝ (homogeneousExtension e) x)
      ((1 : ℝ) • x) := by simpa using hd
  have hcomp : HasDerivAt (fun t : ℝ => homogeneousExtension e (t • x))
      (fderiv ℝ (homogeneousExtension e) x x) 1 := by
    simpa only [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (1 : ℝ) hd' hs
  have hloc : (fun t : ℝ => homogeneousExtension e (t • x)) =ᶠ[𝓝 1]
      fun _ => homogeneousExtension e x := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    exact homogeneousExtension_smul hx ht
  exact (hcomp.congr_of_eventuallyEq hloc.symm).unique (hasDerivAt_const _ _)

private theorem homogeneousExtension_mfderiv {e : UnitSphere → E3}
    (he : ContMDiff (𝓡 2) Model3 ∞ e) (x : UnitSphere) :
    mfderiv (𝓡 2) Model3 e x =
      (fderiv ℝ (homogeneousExtension e) (x : E3)).comp
        (mfderiv (𝓡 2) Model3 (Subtype.val : UnitSphere → E3) x) := by
  haveI : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [finrank_euclideanSpace_fin]⟩
  have hh := (homogeneousExtension_smooth he (sphereInPunctured_ne x)).contMDiffAt
  have hcoe := (contMDiff_coe_sphere (E := E3) (n := 2) (m := ∞) x).mdifferentiableAt
    (by simp)
  have heq : homogeneousExtension e ∘ (Subtype.val : UnitSphere → E3) = e :=
    funext (homogeneousExtension_sphere e)
  conv_lhs => rw [← heq]
  rw [mfderiv_comp x (hh.mdifferentiableAt (by simp)) hcoe, mfderiv_eq_fderiv]
  rfl

private theorem homogeneousExtension_fderiv_ker {e : UnitSphere → E3}
    (he : ContMDiff (𝓡 2) Model3 ∞ e) (x : UnitSphere)
    (hi : Function.Injective (mfderiv (𝓡 2) Model3 e x)) :
    (fderiv ℝ (homogeneousExtension e) (x : E3)).toLinearMap.ker = ℝ ∙ (x : E3) := by
  let D := fderiv ℝ (homogeneousExtension e) (x : E3)
  let J := mfderiv (𝓡 2) Model3 (Subtype.val : UnitSphere → E3) x
  have hDx : D x = 0 := homogeneousExtension_fderiv_radial he (sphereInPunctured_ne x)
  have hDJ : Function.Injective (D.comp J) := (homogeneousExtension_mfderiv he x) ▸ hi
  have hr₁ : Module.finrank ℝ (D.comp J).toLinearMap.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hDJ]
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    simp [finrank_euclideanSpace_fin]
  have hr₂ : 2 ≤ Module.finrank ℝ D.toLinearMap.range := by
    rw [← hr₁]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range J.toLinearMap D.toLinearMap)
  have hsum := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  have hdim : Module.finrank ℝ E3 = 3 := by simp [finrank_euclideanSpace_fin]
  rw [hdim] at hsum
  have hker : Module.finrank ℝ D.toLinearMap.ker ≤ 1 := by omega
  symm
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (singleton_subset_iff.mpr hDx))
  rwa [finrank_span_singleton (sphereInPunctured_ne x)]


private abbrev Coordinates3 := Fin 3 → ℝ

private noncomputable def determinantNormal (A : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Coordinates3) : Coordinates3 :=
  fun i => (A + vecMulVec (Pi.single i 1) x).det

private theorem det_update_eq_dotProduct (A : Matrix (Fin 3) (Fin 3) ℝ)
    (x v : Coordinates3) (hA : A.det = 0) :
    (A + vecMulVec v x).det = determinantNormal A x ⬝ᵥ v := by
  unfold determinantNormal
  rw [dotProduct, Fin.sum_univ_three]
  simp only [det_fin_three, Matrix.add_apply, vecMulVec_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), zero_mul, one_mul, add_zero]
  rw [det_fin_three] at hA
  linear_combination (1 - v 0 - v 1 - v 2) * hA

private theorem mulVec_update (A : Matrix (Fin 3) (Fin 3) ℝ) (v x y : Coordinates3) :
    (A + vecMulVec v x) *ᵥ y = A *ᵥ y + (x ⬝ᵥ y) • v := by
  rw [add_mulVec, vecMulVec_mulVec]
  congr 1
  ext i
  change v i * (x ⬝ᵥ y) = (x ⬝ᵥ y) * v i
  exact mul_comm _ _

private theorem injective_mulVec_update
    (A : Matrix (Fin 3) (Fin 3) ℝ) (x v : Coordinates3) (hx : x ≠ 0)
    (hk : ∀ y, A *ᵥ y = 0 → ∃ a : ℝ, y = a • x)
    (hv : v ∉ range A.mulVec) :
    Function.Injective (A + vecMulVec v x).mulVec := by
  change Function.Injective ⇑(A + vecMulVec v x).toLin'
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro y hy
  rw [LinearMap.mem_ker, toLin'_apply, mulVec_update] at hy
  have hs : x ⬝ᵥ y = 0 := by
    by_contra h
    apply hv
    have he : A *ᵥ y = -(x ⬝ᵥ y) • v := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hy
    refine ⟨(-(x ⬝ᵥ y))⁻¹ • y, ?_⟩
    rw [Matrix.mulVec_smul, he, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr h), one_smul]
  rw [hs, zero_smul, add_zero] at hy
  obtain ⟨a, rfl⟩ := hk y hy
  have ha : a = 0 := by
    rw [dotProduct_smul, smul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_right (fun h => hx (dotProduct_self_eq_zero.mp h))
  simp [ha]

private theorem determinantNormal_transverse
    (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Coordinates3) (hx : x ≠ 0)
    (hAx : A *ᵥ x = 0) (hk : ∀ y, A *ᵥ y = 0 → ∃ a : ℝ, y = a • x) :
    determinantNormal A x ∉ range A.mulVec := by
  have hAdet : A.det = 0 := by
    by_contra hd
    have hi := mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd))
    exact hx (hi (by simpa using hAx))
  have hsurj : ¬ Function.Surjective A.mulVec := by
    intro h
    have hs : Function.Surjective (A.toLin' : Coordinates3 →ₗ[ℝ] Coordinates3) :=
      fun y => by simpa only [toLin'_apply] using h y
    have hi := LinearMap.injective_iff_surjective.mpr hs
    apply hx
    apply hi
    simpa only [toLin'_apply, Matrix.mulVec_zero] using hAx
  have hnormal : determinantNormal A x ≠ 0 := by
    intro hzero
    obtain ⟨v, hv⟩ : ∃ v, v ∉ range A.mulVec := by
      by_contra h
      push_neg at h
      exact hsurj h
    have hi := injective_mulVec_update A x v hx hk hv
    have hd := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hi)
    rw [det_update_eq_dotProduct A x v hAdet, hzero, zero_dotProduct] at hd
    exact not_isUnit_zero hd
  rintro ⟨v, hv⟩
  have he : (A + vecMulVec (A *ᵥ v) x) = A * (1 + vecMulVec v x) := by
    rw [mul_add, mul_one, mul_vecMulVec]
  have hzero : (A + vecMulVec (determinantNormal A x) x).det = 0 := by
    rw [← hv, he, det_mul, hAdet, zero_mul]
  rw [det_update_eq_dotProduct A x (determinantNormal A x) hAdet] at hzero
  exact hnormal (dotProduct_self_eq_zero.mp hzero)

private noncomputable def euclideanBasis3 : Module.Basis (Fin 3) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private noncomputable def derivativeMatrix (e : UnitSphere → E3) (z : E3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (fderiv ℝ (homogeneousExtension e) z (euclideanBasis3 j)).ofLp i

private theorem derivativeMatrix_mulVec (e : UnitSphere → E3) (z v : E3) :
    derivativeMatrix e z *ᵥ v.ofLp = (fderiv ℝ (homogeneousExtension e) z v).ofLp := by
  have h : derivativeMatrix e z = LinearMap.toMatrix euclideanBasis3 euclideanBasis3
      (fderiv ℝ (homogeneousExtension e) z).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact (EuclideanSpace.basisFun_repr (Fin 3) ℝ _ i).symm
  rw [h]
  exact LinearMap.toMatrix_mulVec_repr euclideanBasis3 euclideanBasis3 _ _

private noncomputable def sphereNormal (e : UnitSphere → E3) (z : E3) : E3 :=
  WithLp.toLp 2 (determinantNormal (derivativeMatrix e z) z.ofLp)

private theorem sphereNormal_smooth {e : UnitSphere → E3}
    (he : ContMDiff (𝓡 2) Model3 ∞ e) {z : E3} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (sphereNormal e) z := by
  apply (contDiffAt_piLp 2).2
  intro i
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (homogeneousExtension e)) z :=
    (homogeneousExtension_smooth he hz).fderiv_right (by simp)
  have hm (i j : Fin 3) : ContDiffAt ℝ ∞ (fun w => derivativeMatrix e w i j) z := by
    change ContDiffAt ℝ ∞ (fun w => (fderiv ℝ (homogeneousExtension e) w (euclideanBasis3 j)).ofLp i) z
    exact (contDiffAt_piLp_apply 2).comp z (hD.clm_apply contDiffAt_const)
  have hp (j : Fin 3) : ContDiffAt ℝ ∞ (fun w : E3 => w.ofLp j) z :=
    contDiffAt_piLp_apply 2
  have ht (j k : Fin 3) : ContDiffAt ℝ ∞
      (fun w => (derivativeMatrix e w + vecMulVec (Pi.single i 1) w.ofLp) j k) z :=
    (hm j k).add (contDiffAt_const.mul (hp k))
  change ContDiffAt ℝ ∞
    (fun w => (derivativeMatrix e w + vecMulVec (Pi.single i 1) w.ofLp).det) z
  simp only [det_fin_three]
  repeat first | exact ht _ _ | apply ContDiffAt.add | apply ContDiffAt.sub |
    apply ContDiffAt.mul | apply ContDiffAt.neg

private noncomputable def embeddedCollarExtension (e : UnitSphere → E3) (z : E3) : E3 :=
  homogeneousExtension e z + ((1 / 2 : ℝ) * (‖z‖ ^ 2 - 1)) • sphereNormal e z

private theorem embeddedCollarExtension_val (e : UnitSphere → E3) (x : UnitSphere) :
    embeddedCollarExtension e x = e x := by
  have hn : ‖(x : E3)‖ = 1 := by simpa using x.property
  simp [embeddedCollarExtension, hn, homogeneousExtension_sphere]

private theorem embeddedCollarExtension_smooth {e : UnitSphere → E3}
    (he : ContMDiff (𝓡 2) Model3 ∞ e) {z : E3} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (embeddedCollarExtension e) z := by
  apply (homogeneousExtension_smooth he hz).add
  exact (contDiffAt_const.mul ((contDiffAt_id.norm_sq ℝ).sub contDiffAt_const)).smul
    (sphereNormal_smooth he hz)

private theorem embeddedCollarExtension_derivative {e : UnitSphere → E3}
    (he : ContMDiff (𝓡 2) Model3 ∞ e) (x : UnitSphere) :
    HasFDerivAt (embeddedCollarExtension e)
      (fderiv ℝ (homogeneousExtension e) x + (innerSL ℝ (x : E3)).smulRight (sphereNormal e x))
      (x : E3) := by
  have hx := sphereInPunctured_ne x
  have hF := ((homogeneousExtension_smooth he hx).differentiableAt (by simp)).hasFDerivAt
  have hN := ((sphereNormal_smooth he hx).differentiableAt (by simp)).hasFDerivAt
  have hn : ‖(x : E3)‖ = 1 := by simpa using x.property
  have hc : HasFDerivAt (fun z : E3 => (1 / 2 : ℝ) * (‖z‖ ^ 2 - 1))
      (innerSL ℝ (x : E3)) (x : E3) := by
    have h := (((hasFDerivAt_id (x : E3)).norm_sq).sub_const 1).const_smul (1 / 2 : ℝ)
    apply h.congr_fderiv
    ext v
    simp [smul_smul]
  change HasFDerivAt (homogeneousExtension e +
    (fun z : E3 => (1 / 2 : ℝ) * (‖z‖ ^ 2 - 1)) • sphereNormal e) _ _
  simpa [hn] using hF.add (hc.smul hN)

private theorem embeddedCollarExtension_fderiv_injective {e : UnitSphere → E3}
    (he : ContMDiff (𝓡 2) Model3 ∞ e) (x : UnitSphere)
    (hi : Function.Injective (mfderiv (𝓡 2) Model3 e x)) :
    Function.Injective (fderiv ℝ (embeddedCollarExtension e) x) := by
  let A := derivativeMatrix e x
  let u := (x : E3).ofLp
  have hu : u ≠ 0 := by
    intro h
    exact sphereInPunctured_ne x (congrArg (WithLp.toLp 2) h)
  have hAu : A *ᵥ u = 0 := by
    rw [derivativeMatrix_mulVec, homogeneousExtension_fderiv_radial he (sphereInPunctured_ne x)]
    rfl
  have hk (v : Coordinates3) (hv : A *ᵥ v = 0) : ∃ a : ℝ, v = a • u := by
    let w : E3 := WithLp.toLp 2 v
    have hd : fderiv ℝ (homogeneousExtension e) x w = 0 := by
      apply_fun WithLp.toLp 2 at hv
      rw [show A *ᵥ v = (fderiv ℝ (homogeneousExtension e) x w).ofLp
        from derivativeMatrix_mulVec e x w] at hv
      exact hv
    have hw : w ∈ ℝ ∙ (x : E3) := by
      rw [← homogeneousExtension_fderiv_ker he x hi]
      exact hd
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨a, (congrArg WithLp.ofLp ha).symm⟩
  have hmat := injective_mulVec_update A u (determinantNormal A u) hu hk
    (determinantNormal_transverse A u hu hAu hk)
  have hcoord (v : E3) :
      (fderiv ℝ (embeddedCollarExtension e) x v).ofLp =
        (A + vecMulVec (determinantNormal A u) u) *ᵥ v.ofLp := by
    rw [(embeddedCollarExtension_derivative he x).fderiv, mulVec_update, derivativeMatrix_mulVec]
    change (fderiv ℝ (homogeneousExtension e) x v).ofLp +
      (innerSL ℝ (x : E3) v) • determinantNormal A u =
      (fderiv ℝ (homogeneousExtension e) x v).ofLp +
        (u ⬝ᵥ v.ofLp) • determinantNormal A u
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, dotProduct_comm]
  intro v w h
  have eq := congrArg WithLp.ofLp h
  rw [hcoord, hcoord] at eq
  exact congrArg (WithLp.toLp 2) (hmat eq)

private theorem openNeighborhood_of_compact_localHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) (f : X → Y) (hi : InjOn f K)
    (q : K → OpenPartialHomeomorph X Y)
    (hq : ∀ x : K, (x : X) ∈ (q x).source)
    (he : ∀ x : K, ∀ z ∈ (q x).source, q x z = f z) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ InjOn f U ∧ ContinuousOn f U ∧
      ∀ V : Set X, IsOpen V → V ⊆ U → IsOpen (f '' V) := by
  let D : Set (X × X) := {p | f p.1 = f p.2 → p.1 = p.2}
  have hD : K ×ˢ K ⊆ interior D := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    let u := q ⟨a, ha⟩
    let v := q ⟨b, hb⟩
    have hau : a ∈ u.source := hq ⟨a, ha⟩
    have hbv : b ∈ v.source := hq ⟨b, hb⟩
    by_cases h : a = b
    · have hsub : u.source ×ˢ u.source ⊆ D := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
        exact u.injOn hx hy ((he ⟨a, ha⟩ x hx).trans (hxy.trans (he ⟨a, ha⟩ y hy).symm))
      exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((u.open_source.prod u.open_source).mem_nhds ⟨hau, h ▸ hau⟩) hsub)
    have hab : u a ≠ v b := by
      rw [he ⟨a, ha⟩ a hau, he ⟨b, hb⟩ b hbv]
      exact fun eq => h (hi ha hb eq)
    obtain ⟨A, B, hA, hB, haA, hbB, hAB⟩ := t2_separation hab
    let U := u.source ∩ u ⁻¹' A
    let V := v.source ∩ v ⁻¹' B
    have hU : IsOpen U := u.continuousOn.isOpen_inter_preimage u.open_source hA
    have hV : IsOpen V := v.continuousOn.isOpen_inter_preimage v.open_source hB
    have hsub : U ×ˢ V ⊆ D := by
      rintro ⟨x, y⟩ ⟨⟨hx, hxA⟩, hy, hyB⟩ hxy
      have eq : u x = v y := (he ⟨a, ha⟩ x hx).trans (hxy.trans (he ⟨b, hb⟩ y hy).symm)
      exact (Set.disjoint_left.mp hAB hxA (eq.symm ▸ hyB)).elim
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset ((hU.prod hV).mem_nhds ⟨⟨hau, haA⟩, hbv, hbB⟩) hsub)
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
    generalized_tube_lemma hK hK isOpen_interior hD
  let Q := ⋃ x : K, (q x).source
  let W := (U ∩ V) ∩ Q
  have hW : IsOpen W := (hU.inter hV).inter (isOpen_iUnion (fun x => (q x).open_source))
  refine ⟨W, hW, fun x hx => ⟨⟨hKU hx, hKV hx⟩, mem_iUnion.mpr ⟨⟨x, hx⟩, hq ⟨x, hx⟩⟩⟩,
    ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hm : (x, y) ∈ D := interior_subset (hUV ⟨hx.1.1, hy.1.2⟩)
    exact hm hxy
  · intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx.2
    have hEq : q a =ᶠ[𝓝 x] f :=
      Filter.Eventually.mono ((q a).open_source.mem_nhds ha) fun z hz => he a z hz
    exact ((q a).continuousAt ha |>.congr hEq).continuousWithinAt
  · intro P hP hPW
    have hcover : P = ⋃ x : K, P ∩ (q x).source := by
      ext z
      constructor
      · intro hz
        obtain ⟨a, ha⟩ := mem_iUnion.mp (hPW hz).2
        exact mem_iUnion.mpr ⟨a, hz, ha⟩
      · intro hz
        obtain ⟨a, ha⟩ := mem_iUnion.mp hz
        exact ha.1
    rw [hcover, image_iUnion]
    apply isOpen_iUnion
    intro x
    have hEq : f '' (P ∩ (q x).source) = q x '' (P ∩ (q x).source) :=
      image_congr fun z hz => (he x z hz.2).symm
    rw [hEq]
    exact (q x).isOpen_image_of_subset_source (hP.inter (q x).open_source) inter_subset_right

private theorem exists_ambientCollarNeighborhood {e : UnitSphere → E3}
    (he : ContMDiff (𝓡 2) Model3 ∞ e) (hi : Function.Injective e)
    (hd : ∀ x : UnitSphere, Function.Injective (mfderiv (𝓡 2) Model3 e x)) :
    ∃ U : Set E3, IsOpen U ∧ Metric.sphere 0 1 ⊆ U ∧
      InjOn (embeddedCollarExtension e) U ∧ ContinuousOn (embeddedCollarExtension e) U ∧
      ∀ V : Set E3, IsOpen V → V ⊆ U → IsOpen (embeddedCollarExtension e '' V) := by
  let f := embeddedCollarExtension e
  have hInjective : InjOn f (Metric.sphere 0 1) := by
    intro a ha b hb h
    have ea := embeddedCollarExtension_val e ⟨a, ha⟩
    have eb := embeddedCollarExtension_val e ⟨b, hb⟩
    exact congrArg Subtype.val (hi (ea.symm.trans (h.trans eb)))
  let D (x : UnitSphere) := fderiv ℝ f x
  have hD (x : UnitSphere) : Function.Injective (D x) :=
    embeddedCollarExtension_fderiv_injective he x (hd x)
  let L (x : UnitSphere) : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.ofBijective (D x)
    (LinearMap.ker_eq_bot.mpr (hD x))
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (hD x)))
  have hf (x : UnitSphere) : ContDiffAt ℝ ∞ f x :=
    embeddedCollarExtension_smooth he (sphereInPunctured_ne x)
  have hL (x : UnitSphere) : HasFDerivAt f (L x).toContinuousLinearMap (x : E3) :=
    ((hf x).differentiableAt (by simp)).hasFDerivAt
  let q (x : UnitSphere) :=
    ContDiffAt.toOpenPartialHomeomorph f (f' := L x) (hf x) (hL x) (by simp)
  have hq (x : UnitSphere) : (x : E3) ∈ (q x).source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source (f' := L x) (hf x) (hL x) (by simp)
  exact openNeighborhood_of_compact_localHomeomorph (isCompact_sphere 0 1) f hInjective q hq
    (fun _ _ _ => rfl)

private theorem exists_smoothSphere_bicollar {e : UnitSphere → E3}
    (he : ContMDiff (𝓡 2) Model3 ∞ e) (hi : Function.Injective e)
    (hd : ∀ x : UnitSphere, Function.Injective (mfderiv (𝓡 2) Model3 e x)) :
    ∃ C : UnitSphere × Icc (0 : ℝ) 1 → E3, IsEmbedding C ∧
      IsOpen (C '' {p | p.2.val ∈ Ioo (0 : ℝ) 1}) ∧
      ∀ x : UnitSphere, C (x, ⟨1 / 2, by norm_num⟩) = e x := by
  obtain ⟨U, hU, hSU, hfi, hfc, hfo⟩ := exists_ambientCollarNeighborhood he hi hd
  let N : Set (E3 × ℝ) := (fun p => p.2 • p.1) ⁻¹' U
  have hN : IsOpen N := ((continuous_snd.smul continuous_fst) : Continuous
    (fun p : E3 × ℝ => p.2 • p.1)).isOpen_preimage U hU
  have hsub : Metric.sphere (0 : E3) 1 ×ˢ ({1} : Set ℝ) ⊆ N := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    have hr' : r = 1 := hr
    exact (show (r • x) ∈ U by rw [hr', one_smul]; exact hSU hx)
  obtain ⟨A, B, _, hB, hSA, h1B, hAB⟩ :=
    generalized_tube_lemma (isCompact_sphere 0 1) isCompact_singleton hN hsub
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hB 1 (h1B (mem_singleton 1))
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  let r (t : ℝ) := 1 + ε * (2 * t - 1)
  have hrMono : StrictMono r := by
    intro a b hab
    dsimp [r]
    gcongr
  have hr0 : r 0 = 1 - ε := by simp [r]; ring
  have hr1 : r 1 = 1 + ε := by norm_num [r]
  have hrMem (t : Icc (0 : ℝ) 1) : 1 - ε ≤ r t.val ∧ r t.val ≤ 1 + ε := by
    rw [← hr0, ← hr1]
    exact ⟨hrMono.monotone t.property.1, hrMono.monotone t.property.2⟩
  have hrPos (t : Icc (0 : ℝ) 1) : 0 < r t.val := by
    have h := (hrMem t).1
    linarith
  let P (p : UnitSphere × Icc (0 : ℝ) 1) : E3 := r p.2.val • (p.1 : E3)
  have hPnorm (p) : ‖P p‖ = r p.2.val := by
    have hpn : ‖(p.1 : E3)‖ = 1 := by simpa using p.1.property
    simp [P, norm_smul, hpn, abs_of_pos (hrPos p.2)]
  have hPU : MapsTo P univ U := by
    intro p _
    have hB' : r p.2.val ∈ B := by
      apply hBall
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h := hrMem p.2
      constructor <;> linarith
    exact hAB (show ((p.1 : E3), r p.2.val) ∈ A ×ˢ B from ⟨hSA p.1.property, hB'⟩)
  have hPi : Function.Injective P := by
    intro p q h
    have ht : r p.2.val = r q.2.val := by
      rw [← hPnorm p, ← hPnorm q, h]
    apply Prod.ext
    · apply Subtype.ext
      have h' := congrArg ((r p.2.val)⁻¹ • ·) h
      change (r p.2.val)⁻¹ • (r p.2.val • (p.1 : E3)) =
        (r p.2.val)⁻¹ • (r q.2.val • (q.1 : E3)) at h'
      rwa [← ht, smul_smul, smul_smul, inv_mul_cancel₀ (hrPos p.2).ne', one_smul, one_smul] at h'
    · exact Subtype.ext (hrMono.injective ht)
  have hPc : Continuous P := by
    dsimp [P, r]
    fun_prop
  let C := embeddedCollarExtension e ∘ P
  have hC : Continuous C := hfc.comp_continuous hPc (fun x => hPU (mem_univ x))
  let middleStrip : Set (UnitSphere × Icc (0 : ℝ) 1) := {p | p.2.val ∈ Ioo (0 : ℝ) 1}
  have hAnn : P '' middleStrip = {z | ‖z‖ ∈ Ioo (1 - ε) (1 + ε)} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change 0 < p.2.val ∧ p.2.val < 1 at hp
      change ‖P p‖ ∈ Ioo (1 - ε) (1 + ε)
      rw [hPnorm, ← hr0, ← hr1]
      exact ⟨hrMono hp.1, hrMono hp.2⟩
    · intro hz
      change 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε at hz
      have hzn : 0 < ‖z‖ := by linarith [hz.1]
      let t := (‖z‖ - 1 + ε) / (2 * ε)
      have ht₀ : 0 < t := div_pos (by linarith [hz.1]) (by positivity)
      have ht₁ : t < 1 := by
        apply (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mpr
        linarith [hz.2]
      let x : UnitSphere := ⟨normalizedVector z,
        normalizedVector_mem_sphere (norm_ne_zero_iff.mp hzn.ne')⟩
      let p : UnitSphere × Icc (0 : ℝ) 1 := (x, ⟨t, ht₀.le, ht₁.le⟩)
      have hrt : r t = ‖z‖ := by
        dsimp [r, t]
        field_simp
        <;> ring
      refine ⟨p, ⟨ht₀, ht₁⟩, ?_⟩
      change r t • (‖z‖⁻¹ • z) = z
      rw [hrt, smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
  have hI : IsOpen (P '' middleStrip) := by
    rw [hAnn]
    exact continuous_norm.isOpen_preimage _ isOpen_Ioo
  haveI : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨C, (hC.isClosedEmbedding (fun p q h => hPi (hfi (hPU (mem_univ p))
    (hPU (mem_univ q)) h))).isEmbedding, ?_, ?_⟩
  · change IsOpen ((embeddedCollarExtension e ∘ P) '' middleStrip)
    have hImage : embeddedCollarExtension e '' (P '' middleStrip) =
        (embeddedCollarExtension e ∘ P) '' middleStrip := image_image (embeddedCollarExtension e) P middleStrip
    rw [← hImage]
    exact hfo _ hI (fun _ ⟨p, _, eq⟩ => eq ▸ hPU (mem_univ p))
  · intro x
    have hr : r (1 / 2) = 1 := by simp [r]
    change embeddedCollarExtension e (r (1 / 2) • (x : E3)) = e x
    rw [hr, one_smul, embeddedCollarExtension_val]

open OMA.S_mo_485642 Set Filter Topology
open scoped Topology

private theorem realLift_of_collaredInterval
    {X S : Type*} [TopologicalSpace X] [T2Space X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    (C : S × Icc (0 : ℝ) 1 → X) (hC : IsEmbedding C)
    (ho : IsOpen (C '' {p | p.2.val ∈ Ioo (0 : ℝ) 1})) :
    ∃ g : C(X, ℝ), (∀ p, g (C p) = p.2.val) ∧
      (∀ x ∉ range C, g x = 0 ∨ g x = 1) := by
  classical
  haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hclosed : IsClosed (range C) := (isCompact_range hC.continuous).isClosed
  let invC := hC.toHomeomorph.symm
  let intC := C '' {p | p.2.val ∈ Ioo (0 : ℝ) 1}
  let q : ℝ →+ AngularCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have hq : IsCoveringMap q := AddCircle.isCoveringMap_coe (1 : ℝ)
  let F (x : X) : AngularCircle :=
    if h : x ∈ range C then q (invC ⟨x, h⟩).2.val else 0
  have hq0 : q 0 = 0 := map_zero _
  have hq1 : q 1 = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨1, one_zsmul _⟩
  have hCeq (p : S × Icc (0 : ℝ) 1) : F (C p) = q p.2.val := by
    rw [show F (C p) = q (invC ⟨C p, mem_range_self p⟩).2.val from dif_pos (mem_range_self p)]
    exact congrArg (fun t : S × Icc (0 : ℝ) 1 => q t.2.val)
      (hC.toHomeomorph.symm_apply_apply p)
  have hF₁ : ContinuousOn F (range C) := by
    rw [continuousOn_iff_continuous_restrict]
    exact ((AddCircle.continuous_mk' 1).comp
      (continuous_subtype_val.comp (continuous_snd.comp invC.continuous))).congr
      (fun x => (show F x = q (invC x).2.val from dif_pos x.property).symm)
  have hFzero {x : X} (hx : x ∉ intC) : F x = 0 := by
    by_cases hr : x ∈ range C
    · obtain ⟨p, rfl⟩ := hr
      have hp : p.2.val ∉ Ioo (0 : ℝ) 1 := fun hp => hx ⟨p, hp, rfl⟩
      have he : p.2.val = 0 ∨ p.2.val = 1 := by
        have hm := p.2.property
        by_contra h
        push_neg at h
        exact hp ⟨lt_of_le_of_ne hm.1 h.1.symm, lt_of_le_of_ne hm.2 h.2⟩
      rw [hCeq]
      rcases he with he | he
      · rw [he, hq0]
      · rw [he, hq1]
    · exact dif_neg hr
  have hcover : range C ∪ intCᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ intC
    · obtain ⟨p, _, rfl⟩ := h
      exact Or.inl (mem_range_self p)
    · exact Or.inr h
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← hcover]
    have hF₂ : ContinuousOn F intCᶜ :=
      continuousOn_const.congr (fun _ hx => hFzero hx)
    exact hF₁.union_of_isClosed hF₂ hclosed ho.isClosed_compl
  let s : S := Classical.choice (inferInstance : Nonempty S)
  let p₀ : S × Icc (0 : ℝ) 1 := (s, ⟨0, by simp⟩)
  obtain ⟨g, ⟨hg₀, hqg⟩, _⟩ :=
    hq.existsUnique_continuousMap_lifts (⟨F, hFc⟩ : C(X, AngularCircle))
      (C p₀) 0 ((hCeq p₀).symm)
  have hgp : ∀ p, g (C p) = p.2.val := by
    have hc₁ : Continuous (g ∘ C) := g.continuous.comp hC.continuous
    have hc₂ : Continuous (fun p : S × Icc (0 : ℝ) 1 => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have he : q ∘ (g ∘ C) = q ∘ fun p : S × Icc (0 : ℝ) 1 => p.2.val := by
      funext p
      exact (congr_fun hqg (C p)).trans (hCeq p)
    exact congr_fun (hq.eq_of_comp_eq hc₁ hc₂ he p₀ hg₀)
  refine ⟨g, hgp, ?_⟩
  intro x hx
  have hgint : ∀ y ∉ range C, ∃ n : ℤ, g y = n := by
    intro y hy
    have hqy : (g y : AngularCircle) = 0 :=
      (congr_fun hqg y).trans (dif_neg hy)
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hqy
    exact ⟨n, by simpa using hn.symm⟩
  obtain ⟨n, hn⟩ := hgint x hx
  have havoid (t : ℝ) (ht : ¬ ∃ m : ℤ, t = m) (ht' : t ∉ Icc (0 : ℝ) 1) :
      t ∉ range g := by
    rintro ⟨y, rfl⟩
    by_cases hy : y ∈ range C
    · obtain ⟨p, rfl⟩ := hy
      exact ht' (hgp p ▸ p.2.property)
    · exact ht (hgint y hy)
  have hconn : _root_.IsPreconnected (range g) := (isConnected_range g.continuous).isPreconnected
  have hzero : (0 : ℝ) ∈ range g := ⟨C p₀, hgp p₀⟩
  have hnonhalf (t : ℝ) (h : t = -(1 / 2 : ℝ) ∨ t = (3 / 2 : ℝ)) :
      ¬ ∃ m : ℤ, t = m := by
    rintro ⟨m, hm⟩
    rcases h with h | h
    · have h₁ : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
      have h₂ : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
      omega
    · have h₁ : (1 : ℤ) < m := by exact_mod_cast (show (1 : ℝ) < m by linarith)
      have h₂ : m < (2 : ℤ) := by exact_mod_cast (show (m : ℝ) < 2 by linarith)
      omega
  have h₀ : 0 ≤ n := by
    by_contra h
    have h' : n ≤ (-1 : ℤ) := by omega
    have h'R : (n : ℝ) ≤ -1 := by exact_mod_cast h'
    refine havoid (-1 / 2) (hnonhalf _ (Or.inl (by ring))) (by norm_num) ?_
    exact hconn.ordConnected.out (show g x ∈ range g from mem_range_self x) hzero
      ⟨by rw [hn]; linarith, by norm_num⟩
  have h₁ : n ≤ 1 := by
    by_contra h
    have h' : (2 : ℤ) ≤ n := by omega
    have h'R : (2 : ℝ) ≤ n := by exact_mod_cast h'
    refine havoid (3 / 2) (hnonhalf _ (Or.inr rfl)) (by norm_num) ?_
    exact hconn.ordConnected.out hzero (show g x ∈ range g from mem_range_self x)
      ⟨by norm_num, by rw [hn]; linarith⟩
  have he : n = 0 ∨ n = 1 := by omega
  rcases he with rfl | rfl <;> simp [hn]

open OMA.S_mo_485642 Set Filter Topology
open scoped OnePoint Manifold ContDiff

private abbrev CompactE3 := OnePoint E3
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private noncomputable def compactE3Sphere : CompactE3 ≃ₜ Metric.sphere (0 : E4) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [finrank_euclideanSpace_fin])

private noncomputable def compactE3Metric : MetricSpace CompactE3 :=
  compactE3Sphere.isEmbedding.comapMetricSpace compactE3Sphere

private noncomputable def puncturedCompactE3 (p : CompactE3) :
    ({p}ᶜ : Set CompactE3) ≃ₜ E3 := by
  let v := compactE3Sphere p
  have hv : ‖(v : E4)‖ = 1 := by simpa using v.property
  have hv0 : (v : E4) ≠ 0 := by
    intro h
    simp [h] at hv
  let A := (ℝ ∙ (v : E4))ᗮ
  letI : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by
    simp [finrank_euclideanSpace_fin]⟩
  have hdim : Module.finrank ℝ A = Module.finrank ℝ E3 := by
    rw [finrank_euclideanSpace_fin]
    exact Submodule.finrank_orthogonal_span_singleton hv0
  let e₁ := compactE3Sphere.subtype
    (p := fun x => x ∈ ({p}ᶜ : Set CompactE3))
    (q := fun x => x ∈ ({v}ᶜ : Set (Metric.sphere (0 : E4) 1)))
    (fun x => by simp [v, compactE3Sphere.injective.eq_iff])
  exact e₁.trans ((Homeomorph.setCongr (stereographic_source hv).symm).trans
    ((stereographic hv).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic_target hv)).trans
        ((Homeomorph.Set.univ A).trans
          (ContinuousLinearEquiv.ofFinrankEq hdim).toHomeomorph))))

private theorem unitSphere_connected : ConnectedSpace UnitSphere := by
  have h : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]
    simp [finrank_euclideanSpace_fin]
  exact isConnected_iff_connectedSpace.mp (isConnected_sphere h _ zero_le_one)

private theorem isConnected_norm_gt {R : ℝ} (hR : 0 ≤ R) :
    IsConnected {x : E3 | R < ‖x‖} := by
  letI := unitSphere_connected
  letI : ConnectedSpace (Ioi R) := isConnected_iff_connectedSpace.mp
    ((convex_Ioi R).isConnected nonempty_Ioi)
  let P (p : UnitSphere × Ioi R) : E3 := p.2.val • (p.1 : E3)
  have hP : Continuous P := (continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)
  have he : range P = {x : E3 | R < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨s, t⟩, rfl⟩
      have hs : ‖(s : E3)‖ = 1 := by simpa using s.property
      have ht : R < t.val := t.property
      simpa [P, norm_smul, hs, abs_of_pos (hR.trans_lt ht)] using ht
    · intro hx
      have hr : 0 < ‖x‖ := hR.trans_lt hx
      have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E3) 1 := by
        simpa [norm_smul, abs_of_pos (inv_pos.mpr hr), hr.ne']
      exact ⟨(⟨_, hs⟩, ⟨_, hx⟩), by simp [P, smul_smul, hr.ne']⟩
  exact he ▸ isConnected_range hP

private theorem compactify_collaredInterval
    (C : UnitSphere × Icc (0 : ℝ) 1 → E3) (hC : IsEmbedding C)
    (ho : IsOpen (C '' {p | p.2.val ∈ Ioo (0 : ℝ) 1}))
    (e : UnitSphere → E3) (he : ∀ s, C (s, ⟨1 / 2, by norm_num, by norm_num⟩) = e s) :
    ∃ (L : UnitSphere × Icc (0 : ℝ) 1 → CompactE3) (g : C(CompactE3, ℝ)),
      IsEmbedding L ∧ IsOpen (L '' {p | p.2.val ∈ Ioo (0 : ℝ) 1}) ∧
      (∀ p, g (L p) = p.2.val) ∧ (∀ x ∉ range L, g x = 0 ∨ g x = 1) ∧
      g ∞ = 1 ∧ (∀ s, L (s, ⟨1 / 2, by norm_num, by norm_num⟩) = ↑(e s)) := by
  classical
  letI := unitSphere_connected
  letI : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨f, hf, hfends⟩ := realLift_of_collaredInterval C hC ho
  obtain ⟨R, hR⟩ := (isCompact_range hC.continuous).isBounded.subset_closedBall (0 : E3)
  let S := max R 0
  have hS : 0 ≤ S := le_max_right _ _
  have hfS {x : E3} (hx : S < ‖x‖) : f x = 0 ∨ f x = 1 := by
    apply hfends
    intro h
    have h' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR h
    exact (not_lt_of_ge (h'.trans (le_max_left _ _))) hx
  have hcon := (isConnected_norm_gt hS).image f f.continuous.continuousOn
  have hsub : f '' {x : E3 | S < ‖x‖} ⊆ ({0, 1} : Set ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hfS hx
  obtain ⟨v, hv, hconst⟩ : ∃ v : ℝ, (v = 0 ∨ v = 1) ∧
      ∀ x : E3, S < ‖x‖ → f x = v := by
    obtain ⟨v, hv⟩ := hcon.nonempty
    have hconst : ∀ w ∈ f '' {x : E3 | S < ‖x‖}, w = v := by
      intro w hw
      by_contra hn
      have hw' : w = 0 ∨ w = 1 := by simpa using hsub hw
      have hv' : v = 0 ∨ v = 1 := by simpa using hsub hv
      have hm : (1 / 2 : ℝ) ∈ f '' {x : E3 | S < ‖x‖} := by
        rcases hw' with rfl | rfl <;> rcases hv' with rfl | rfl
        · contradiction
        · exact hcon.isPreconnected.ordConnected.out hw hv (by norm_num)
        · exact hcon.isPreconnected.ordConnected.out hv hw (by norm_num)
        · contradiction
      have hh : (1 / 2 : ℝ) ∈ ({0, 1} : Set ℝ) := hsub hm
      norm_num at hh
    exact ⟨v, by simpa using hsub hv, fun x hx => hconst _ ⟨x, hx, rfl⟩⟩
  let F : CompactE3 → ℝ := fun x => OnePoint.rec v f x
  have hF : Continuous F := by
    rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine ⟨tendsto_const_nhds.congr' ?_, f.continuous⟩
    filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : E3)).mem_of_mem
      (i := S) trivial] with x hx
    exact (hconst x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).symm
  let j : (Icc (0 : ℝ) 1) → (Icc (0 : ℝ) 1) := fun t =>
    ⟨1 - t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩
  let J : (Icc (0 : ℝ) 1) ≃ₜ Icc (0 : ℝ) 1 :=
    { toFun := j, invFun := j
      left_inv := fun t => Subtype.ext (by dsimp [j]; ring)
      right_inv := fun t => Subtype.ext (by dsimp [j]; ring)
      continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _ }
  let K := (Homeomorph.refl UnitSphere).prodCongr J
  let L := OnePoint.some ∘ C
  have hL : IsEmbedding L := OnePoint.isOpenEmbedding_coe.isEmbedding.comp hC
  have hLo : IsOpen (L '' {p | p.2.val ∈ Ioo (0 : ℝ) 1}) := by
    exact (image_image OnePoint.some C _).symm ▸
      OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
  have hLg (p) : F (L p) = p.2.val := hf p
  have hLend (x : CompactE3) (hx : x ∉ range L) : F x = 0 ∨ F x = 1 := by
    cases x with
    | none => exact hv
    | some x =>
      exact hfends x (fun ⟨p, hp⟩ => hx ⟨p, congrArg OnePoint.some hp⟩)
  have hmid (s) : L (s, ⟨1 / 2, by norm_num, by norm_num⟩) = ↑(e s) :=
    congrArg OnePoint.some (he s)
  rcases hv with hv | hv
  · refine ⟨L ∘ K, ⟨fun x => 1 - F x, continuous_const.sub hF⟩,
      hL.comp K.isEmbedding, ?_, ?_, ?_, ?_, ?_⟩
    · have hk : K '' {p | p.2.val ∈ Ioo (0 : ℝ) 1} = {p | p.2.val ∈ Ioo (0 : ℝ) 1} := by
        rw [K.image_eq_preimage_symm]
        ext p
        change 1 - p.2.val ∈ Ioo (0 : ℝ) 1 ↔ p.2.val ∈ Ioo (0 : ℝ) 1
        simp only [mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      exact (image_image L K _).symm ▸ (by rw [hk]; exact hLo :
        IsOpen (L '' (K '' {p | p.2.val ∈ Ioo (0 : ℝ) 1})))
    · intro p
      change 1 - F (L (K p)) = p.2.val
      rw [hLg]
      change 1 - (1 - p.2.val) = p.2.val
      ring
    · intro x hx
      have h : x ∉ range L := fun ⟨p, hp⟩ => hx ⟨K.symm p, by simp [Function.comp_def, hp]⟩
      change 1 - F x = 0 ∨ 1 - F x = 1
      rcases hLend x h with h | h <;> simp [h]
    · change 1 - v = 1
      simp [hv]
    · intro s
      have hk : K (s, ⟨1 / 2, by norm_num, by norm_num⟩) =
          (s, ⟨1 / 2, by norm_num, by norm_num⟩) :=
        Prod.ext rfl (Subtype.ext (by change 1 - 1 / 2 = (1 / 2 : ℝ); norm_num))
      change L (K (s, _)) = _
      rw [hk]
      exact hmid s
  · exact ⟨L, ⟨F, hF⟩, hL, hLo, hLg, hLend, hv, hmid⟩

open OMA.S_mo_485642 Set Filter Topology
open scoped Topology

private noncomputable def planarTurn (t : ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 ![Real.cos t * x 0 - Real.sin t * x 1,
    Real.sin t * x 0 + Real.cos t * x 1, x 2]

private theorem planarTurn_norm (t : ℝ) (x : E3) : ‖planarTurn t x‖ = ‖x‖ := by
  have h : ‖planarTurn t x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (Real.cos t * x 0 - Real.sin t * x 1)^2 +
      (Real.sin t * x 0 + Real.cos t * x 1)^2 + (x 2)^2 = _
    linear_combination ((x 0)^2 + (x 1)^2) * Real.sin_sq_add_cos_sq t
  nlinarith [norm_nonneg (planarTurn t x), norm_nonneg x]

private theorem planarTurn_inv (t : ℝ) (x : E3) :
    planarTurn (-t) (planarTurn t x) = x := by
  ext i
  fin_cases i
  · change Real.cos (-t) * (Real.cos t * x 0 - Real.sin t * x 1) -
      Real.sin (-t) * (Real.sin t * x 0 + Real.cos t * x 1) = x 0
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination (x 0) * Real.sin_sq_add_cos_sq t
  · change Real.sin (-t) * (Real.cos t * x 0 - Real.sin t * x 1) +
      Real.cos (-t) * (Real.sin t * x 0 + Real.cos t * x 1) = x 1
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination (x 1) * Real.sin_sq_add_cos_sq t
  · rfl

private theorem planarTurn_continuous {X : Type*} [TopologicalSpace X]
    {t : X → ℝ} (ht : Continuous t) {x : X → E3} (hx : Continuous x) :
    Continuous (fun a => planarTurn (t a) (x a)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have hc (j : Fin 3) : Continuous (fun a => x a j) :=
    (PiLp.continuous_apply 2 _ j).comp hx
  fin_cases i <;> dsimp
  · exact ((Real.continuous_cos.comp ht).mul (hc 0)).sub ((Real.continuous_sin.comp ht).mul (hc 1))
  · exact ((Real.continuous_sin.comp ht).mul (hc 0)).add ((Real.continuous_cos.comp ht).mul (hc 1))
  · exact hc 2

private noncomputable def turnCenter : E3 := PiLp.single 2 (0 : Fin 3) (1 / 8 : ℝ)

private theorem turnCenter_norm : ‖turnCenter‖ = 1 / 8 := by
  norm_num [turnCenter, PiLp.norm_single]

private noncomputable def turnAngle (x : E3) : ℝ :=
  Real.pi * min 1 (max 0 ((1 / 2 - ‖x‖) * 4))

private noncomputable def turnAround (s : ℝ) (x : E3) : E3 :=
  turnCenter + planarTurn (s * turnAngle (x - turnCenter)) (x - turnCenter)

private theorem turnAround_centerDist (s : ℝ) (x : E3) :
    ‖turnAround s x - turnCenter‖ = ‖x - turnCenter‖ := by
  rw [turnAround, add_sub_cancel_left, planarTurn_norm]

private theorem turnAround_inv (s : ℝ) (x : E3) :
    turnAround (-s) (turnAround s x) = x := by
  have hv : turnAround s x - turnCenter =
      planarTurn (s * turnAngle (x - turnCenter)) (x - turnCenter) :=
    add_sub_cancel_left _ _
  have hang : turnAngle (turnAround s x - turnCenter) = turnAngle (x - turnCenter) := by
    unfold turnAngle
    rw [turnAround_centerDist]
  rw [turnAround, hang, hv, neg_mul, planarTurn_inv, add_sub_cancel]

private theorem turnAround_continuous (s : ℝ) : Continuous (turnAround s) := by
  unfold turnAround
  refine continuous_const.add (planarTurn_continuous ?_ (continuous_id.sub continuous_const))
  unfold turnAngle
  fun_prop

private noncomputable def supportedTurn : E3 ≃ₜ E3 where
  toFun := turnAround 1
  invFun := turnAround (-1)
  left_inv := turnAround_inv 1
  right_inv := fun x => by simpa only [neg_neg] using turnAround_inv (-1) x
  continuous_toFun := turnAround_continuous _
  continuous_invFun := turnAround_continuous _

private theorem turnAround_eq_self {s : ℝ} {x : E3} (hx : 5 / 8 ≤ ‖x‖) :
    turnAround s x = x := by
  have h := norm_sub_norm_le x turnCenter
  have hd : 1 / 2 ≤ ‖x - turnCenter‖ := by linarith [turnCenter_norm]
  have hz : (1 / 2 - ‖x - turnCenter‖) * 4 ≤ 0 := by linarith
  unfold turnAround turnAngle
  rw [max_eq_left hz, min_eq_right zero_le_one, mul_zero, mul_zero]
  have hr : planarTurn 0 (x - turnCenter) = x - turnCenter := by
    ext i
    fin_cases i <;> simp [planarTurn]
  rw [hr, add_sub_cancel]

private theorem supportedTurn_eq_self {x : E3} (hx : 5 / 8 ≤ ‖x‖) :
    supportedTurn x = x := turnAround_eq_self hx

private theorem supportedTurn_mem_ball (x : E3) :
    x ∈ Metric.ball (0 : E3) 1 ↔ supportedTurn x ∈ Metric.ball (0 : E3) 1 := by
  have hfix := fun y (hy : y ∉ Metric.ball (0 : E3) 1) =>
    supportedTurn_eq_self (x := y) (by simp [Metric.mem_ball, dist_zero_right] at hy; linarith)
  constructor
  · intro hx
    by_contra hy
    have h := supportedTurn.injective (hfix _ hy).symm
    exact hy (h ▸ hx)
  · intro hx
    by_contra hy
    exact hy (hfix _ hy ▸ hx)

private theorem supportedTurn_zero : supportedTurn 0 = 2 • turnCenter := by
  have ha : turnAngle (0 - turnCenter) = Real.pi := by
    unfold turnAngle
    rw [zero_sub, norm_neg, turnCenter_norm]
    norm_num
  change turnAround 1 0 = _
  rw [turnAround, ha, one_mul, two_nsmul]
  congr 1
  ext i
  fin_cases i <;> norm_num [planarTurn, turnCenter, PiLp.single_apply] <;> decide

private theorem supportedTurn_swapped : supportedTurn (2 • turnCenter) = 0 := by
  have hn : ‖(2 • turnCenter : E3) - turnCenter‖ = 1 / 8 := by
    rw [two_nsmul, add_sub_cancel_right, turnCenter_norm]
  have ha : turnAngle ((2 • turnCenter : E3) - turnCenter) = Real.pi := by
    unfold turnAngle
    rw [hn]
    norm_num
  change turnAround 1 (2 • turnCenter) = _
  rw [turnAround, ha, one_mul, two_nsmul, add_sub_cancel_right]
  ext i
  fin_cases i <;> norm_num [planarTurn, turnCenter, PiLp.single_apply] <;> decide

open OMA.S_mo_485642 Set Filter Topology
open scoped Topology

private abbrev CollarParameters := UnitSphere × Icc (0 : ℝ) 1

private def puncturedUnitBall : Set E3 := {x | ‖x‖ ∈ Ioo (0 : ℝ) 1}

private noncomputable def polarBall (p : CollarParameters) : UnitBall :=
  ⟨p.2.val • (p.1 : E3), by
    have hs : ‖(p.1 : E3)‖ = 1 := by simpa using p.1.property
    simpa [Metric.mem_closedBall, dist_zero_right, norm_smul, hs,
      abs_of_nonneg p.2.property.1] using p.2.property.2⟩

private theorem polarBall_norm (p : CollarParameters) : ‖(polarBall p : E3)‖ = p.2.val := by
  have hs : ‖(p.1 : E3)‖ = 1 := by simpa using p.1.property
  simp [polarBall, norm_smul, hs, abs_of_nonneg p.2.property.1]

private theorem polarBall_continuous : Continuous polarBall :=
  ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

private theorem polarBall_eq_iff (p q : CollarParameters) :
    polarBall p = polarBall q ↔ p = q ∨ p.2.val = 0 ∧ q.2.val = 0 := by
  constructor
  · intro h
    have ht : p.2.val = q.2.val := by rw [← polarBall_norm p, ← polarBall_norm q, h]
    by_cases hp : p.2.val = 0
    · exact Or.inr ⟨hp, ht.symm.trans hp⟩
    refine Or.inl (Prod.ext (Subtype.ext ?_) (Subtype.ext ht))
    have he := congrArg (fun x : UnitBall => (p.2.val)⁻¹ • (x : E3)) h
    change p.2.val⁻¹ • (p.2.val • (p.1 : E3)) =
      p.2.val⁻¹ • (q.2.val • (q.1 : E3)) at he
    rwa [← ht, smul_smul, smul_smul, inv_mul_cancel₀ hp, one_smul, one_smul] at he
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · apply Subtype.ext
      change p.2.val • (p.1 : E3) = q.2.val • (q.1 : E3)
      simp [hp, hq]

private theorem polarBall_surjective : Function.Surjective polarBall := by
  intro x
  have hx : ‖(x : E3)‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
  by_cases hz : (x : E3) = 0
  · obtain ⟨s, hs⟩ := (NormedSpace.sphere_nonempty (E := E3) (x := 0) (r := 1)).mpr zero_le_one
    exact ⟨(⟨s, hs⟩, ⟨0, le_rfl, zero_le_one⟩), Subtype.ext (by simpa [polarBall] using hz.symm)⟩
  · have hr : 0 < ‖(x : E3)‖ := norm_pos_iff.mpr hz
    have hs : ‖(x : E3)‖⁻¹ • (x : E3) ∈ Metric.sphere (0 : E3) 1 := by
      simp [norm_smul, abs_of_pos (inv_pos.mpr hr), hr.ne']
    refine ⟨(⟨_, hs⟩, ⟨_, norm_nonneg _, hx⟩), Subtype.ext ?_⟩
    simp [polarBall, smul_smul, hr.ne']

private theorem polarBall_quotient : IsQuotientMap polarBall := by
  letI : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : IsClosedMap polarBall := fun s hs => (hs.isCompact.image polarBall_continuous).isClosed
  exact hc.isQuotientMap polarBall_continuous polarBall_surjective

private noncomputable def collarRescale (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (p : CollarParameters) : CollarParameters :=
  (p.1, ⟨a + (b - a) * p.2.val,
    by nlinarith [p.2.property.1],
    by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr p.2.property.2)]⟩)

private theorem collarRescale_continuous {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Continuous (collarRescale a b ha hab hb) :=
  continuous_fst.prodMk ((continuous_const.add (continuous_const.mul
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _)

private theorem collarRescale_injective {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Function.Injective (collarRescale a b ha hab.le hb) := by
  intro p q h
  refine Prod.ext (show (collarRescale a b ha hab.le hb p).1 =
    (collarRescale a b ha hab.le hb q).1 from congrArg Prod.fst h) (Subtype.ext ?_)
  have ht := congrArg (fun z : CollarParameters => z.2.val) h
  change a + (b - a) * p.2.val = a + (b - a) * q.2.val at ht
  exact mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') (add_left_cancel ht)

private theorem exists_collarRescale {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {p : CollarParameters} (hpa : a ≤ p.2.val) (hpb : p.2.val ≤ b) :
    ∃ q, collarRescale a b ha hab.le hb q = p := by
  let t := (p.2.val - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hpa) (sub_nonneg.mpr hab.le)
  have ht1 : t ≤ 1 := (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  refine ⟨(p.1, ⟨t, ht0, ht1⟩), Prod.ext rfl (Subtype.ext ?_)⟩
  change a + (b - a) * t = p.2.val
  dsimp [t]
  field_simp [sub_ne_zero.mpr hab.ne']
  <;> ring

private noncomputable def polarStrip {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : CollarParameters → X) (hC : IsEmbedding C) (g : C(X, ℝ))
    (hg : ∀ p, g (C p) = p.2.val) (he : ∀ x ∉ range C, g x = 0 ∨ g x = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    {e : puncturedUnitBall ≃ₜ {x : X | g x ∈ Ioo a b} //
      ∀ x, g (e x) = a + (b - a) * ‖(x : E3)‖} := by
  let P : Set CollarParameters := {p | p.2.val ∈ Ioo (0 : ℝ) 1}
  let R : CollarParameters → X := C ∘ collarRescale a b ha.le hab.le hb.le
  letI : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcR : Continuous R := hC.continuous.comp (collarRescale_continuous ha.le hab.le hb.le)
  have hi : IsEmbedding R :=
    (hcR.isClosedEmbedding (hC.injective.comp (collarRescale_injective ha.le hab hb.le))).isEmbedding
  have hR (p : CollarParameters) : g (R p) = a + (b - a) * p.2.val := hg _
  have hP (p : CollarParameters) : p ∈ P ↔ g (R p) ∈ Ioo a b := by
    rw [hR]
    change (0 < p.2.val ∧ p.2.val < 1) ↔
      (a < a + (b - a) * p.2.val ∧ a + (b - a) * p.2.val < b)
    constructor
    · intro h
      constructor <;> nlinarith [mul_pos (sub_pos.mpr hab) h.1,
        mul_pos (sub_pos.mpr hab) (sub_pos.mpr h.2)]
    · intro h
      constructor
      · exact pos_of_mul_pos_right (by linarith [h.1] : 0 < (b - a) * p.2.val)
          (sub_nonneg.mpr hab.le)
      · have hh : 0 < (b - a) * (1 - p.2.val) := by linarith [h.2]
        exact sub_pos.mp (pos_of_mul_pos_right hh (sub_nonneg.mpr hab.le))
  have hS : ∀ x : {x : X | g x ∈ Ioo a b}, ∃ p : P, R p = x.val := by
    intro x
    have hx : g x ∈ Ioo a b := x.property
    have hc : x.val ∈ range C := by
      by_contra hn
      rcases he _ hn with hz | hz <;> rw [hz] at hx
      · exact (not_lt_of_ge ha.le) hx.1
      · exact (not_lt_of_ge hb.le) hx.2
    obtain ⟨p, hp⟩ := hc
    have heq : g x = p.2.val := hp ▸ hg p
    obtain ⟨q, hq⟩ := exists_collarRescale ha.le hab hb.le
      (heq ▸ hx.1.le) (heq ▸ hx.2.le)
    have hh : R q = x.val := (congrArg C hq).trans hp
    exact ⟨⟨q, (hP q).mpr (hh ▸ hx)⟩, hh⟩
  let stripMap : P → {x : X | g x ∈ Ioo a b} := fun p =>
    ⟨R p.val, (hP p.val).mp p.property⟩
  have hiI : IsEmbedding stripMap := IsEmbedding.of_comp (g := Subtype.val)
    (hcR.comp continuous_subtype_val |>.subtype_mk _) continuous_subtype_val
    (hi.comp IsEmbedding.subtypeVal)
  let IH := hiI.toHomeomorph.trans (Homeomorph.setCongr
    (show range stripMap = univ by
      apply eq_univ_of_forall
      intro x
      obtain ⟨p, hp⟩ := hS x
      exact ⟨p, Subtype.ext hp⟩))
  let J : P → puncturedUnitBall := fun p => ⟨polarBall p.val, by
    change ‖(polarBall p.val : E3)‖ ∈ Ioo _ _
    rw [polarBall_norm]
    exact p.property⟩
  let Jinv : puncturedUnitBall → P := fun x => by
    have hx := x.property
    have hpos : 0 < ‖(x : E3)‖ := hx.1
    have hs : ‖(x : E3)‖⁻¹ • (x : E3) ∈ Metric.sphere (0 : E3) 1 := by
      simp [norm_smul, abs_of_pos (inv_pos.mpr hpos), hpos.ne']
    exact ⟨(⟨_, hs⟩, ⟨_, hpos.le, hx.2.le⟩), hx⟩
  have hJinj : Function.Injective J := by
    intro p q hpq
    have he : polarBall p.val = polarBall q.val :=
      Subtype.ext (congrArg (fun x : puncturedUnitBall => x.val) hpq)
    rcases (polarBall_eq_iff p.val q.val).mp he with hh | hh
    · exact Subtype.ext hh
    · exact (ne_of_gt p.property.1 hh.1).elim
  have hinv (x : puncturedUnitBall) : J (Jinv x) = x := by
    apply Subtype.ext
    have hn : ‖(x : E3)‖ ≠ 0 := ne_of_gt x.property.1
    change ‖(x : E3)‖ • (‖(x : E3)‖⁻¹ • (x : E3)) = x.val
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  let JH : P ≃ₜ puncturedUnitBall :=
    { toFun := J, invFun := Jinv, left_inv := fun p => hJinj (hinv (J p)), right_inv := hinv
      continuous_toFun := ((continuous_subtype_val.comp polarBall_continuous).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        apply Continuous.subtype_mk
        have hn : Continuous (fun x : puncturedUnitBall => ‖(x : E3)‖) :=
          continuous_norm.comp continuous_subtype_val
        have hv : Continuous (fun x : puncturedUnitBall => ‖(x : E3)‖⁻¹ • (x : E3)) :=
          (hn.inv₀ fun x => ne_of_gt x.property.1).smul continuous_subtype_val
        exact (hv.subtype_mk _).prodMk (hn.subtype_mk _) }
  let H := JH.symm.trans (IH.trans (Homeomorph.Set.univ _))
  refine ⟨H, fun x => ?_⟩
  have ht : (Jinv x).val.2.val = ‖(x : E3)‖ := rfl
  change g (R (Jinv x).val) = _
  rw [hR, ht]

open Set Filter Topology
open scoped Topology

private theorem extendById_openEmbedding
    {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {f : X → X}
    (hfU : IsOpenEmbedding (fun x : U => f x))
    (hfV : EqOn f id V) (hfUU : MapsTo f U U) (hc : Uᶜ ⊆ V) :
    IsOpenEmbedding f := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact ((continuousOn_iff_continuous_restrict.mpr hfU.continuous) x hx).continuousAt
        (hU.mem_nhds hx)
    · exact continuousAt_id.congr (Filter.eventuallyEq_of_mem (hV.mem_nhds (hc hx)) hfV.symm)
  · intro a b hab
    by_cases ha : a ∈ U
    · have hb : b ∈ U := by
        by_contra hb
        have he := hfV (hc hb)
        change f b = b at he
        exact hb ((hab.trans he) ▸ hfUU ha)
      exact congrArg Subtype.val (hfU.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
    · have hea := hfV (hc ha)
      change f a = a at hea
      by_cases hb : b ∈ U
      · exact (ha ((hab.symm.trans hea) ▸ hfUU hb)).elim
      · exact hea.symm.trans (hab.trans (hfV (hc hb)))
  · intro W hW
    have hWU : IsOpen ((fun x : U => f x) '' (Subtype.val ⁻¹' W)) :=
      hfU.isOpenMap _ (hW.preimage continuous_subtype_val)
    have hWV : IsOpen (W ∩ V) := hW.inter hV
    have heq : f '' W = (fun x : U => f x) '' (Subtype.val ⁻¹' W) ∪ (W ∩ V) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨⟨x, hxU⟩, hx, rfl⟩
        · have hxV := hc hxU
          have he : f x = x := hfV hxV
          exact Or.inr (he.symm ▸ ⟨hx, hxV⟩)
      · rintro (⟨x, hx, rfl⟩ | ⟨hyW, hyV⟩)
        · exact ⟨x, hx, rfl⟩
        · exact ⟨y, hyW, hfV hyV⟩
    rw [heq]
    exact hWU.union hWV

private theorem openCell_of_endExchange
    {X : Type*} [TopologicalSpace X] {B N : Set X}
    (hB : IsClosed B) (hN : IsOpen N) (hBN : B ⊆ N)
    (F : (Bᶜ : Set X) ≃ₜ (Bᶜ : Set X)) (k : X ≃ₜ X)
    (hk : MapsTo k Bᶜ Bᶜ)
    (hnear : ∃ V : Set X, IsOpen V ∧ B ⊆ V ∧
      ∀ x : (Bᶜ : Set X), x.val ∈ V → k (F.symm x).val = (F.symm x).val)
    (hsmall : ∀ x : (Bᶜ : Set X), (F ⟨k x.val, hk x.property⟩).val ∈ N) :
    ∃ j : X → X, IsOpenEmbedding j ∧ EqOn j id B ∧ range j ⊆ N := by
  classical
  obtain ⟨V, hV, hBV, hfix⟩ := hnear
  let K : (Bᶜ : Set X) → (Bᶜ : Set X) := fun x => ⟨k x.val, hk x.property⟩
  let g : (Bᶜ : Set X) → X := fun x => F (K (F.symm x))
  let j (x : X) : X := if h : x ∈ Bᶜ then g ⟨x, h⟩ else x
  have hK : IsOpenEmbedding K := by
    apply IsOpenEmbedding.of_comp (g := (Subtype.val : (Bᶜ : Set X) → X))
    · exact hB.isOpen_compl.isOpenEmbedding_subtypeVal
    · exact k.isOpenEmbedding.comp hB.isOpen_compl.isOpenEmbedding_subtypeVal
  have hg : IsOpenEmbedding g :=
    hB.isOpen_compl.isOpenEmbedding_subtypeVal.comp
      (F.isOpenEmbedding.comp (hK.comp F.symm.isOpenEmbedding))
  have hjg (x : (Bᶜ : Set X)) : j x = g x := dif_pos x.property
  have hjV : EqOn j id V := by
    intro x hx
    by_cases h : x ∈ Bᶜ
    · rw [show j x = g ⟨x, h⟩ from hjg ⟨x, h⟩]
      have he : K (F.symm ⟨x, h⟩) = F.symm ⟨x, h⟩ :=
        Subtype.ext (hfix ⟨x, h⟩ hx)
      unfold g
      rw [he, F.apply_symm_apply]
      rfl
    · exact dif_neg h
  have hU : Bᶜ ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ B
    · exact Or.inr (hBV h)
    · exact Or.inl h
  have hjU : MapsTo j Bᶜ Bᶜ := by
    intro x hx
    rw [show j x = g ⟨x, hx⟩ from hjg ⟨x, hx⟩]
    exact (F (K (F.symm ⟨x, hx⟩))).property
  have hjopen : IsOpenEmbedding j := by
    have he : (fun x : (Bᶜ : Set X) => j x) = g := funext hjg
    have hJ : IsOpenEmbedding (fun x : (Bᶜ : Set X) => j x) := he ▸ hg
    exact extendById_openEmbedding hB.isOpen_compl hV hU hJ hjV hjU
      (by simpa only [compl_compl] using hBV)
  refine ⟨j, hjopen, hjV.mono hBV, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ Bᶜ
  · rw [show j x = g ⟨x, hx⟩ from hjg ⟨x, hx⟩]
    exact hsmall (F.symm ⟨x, hx⟩)
  · rw [show j x = x from dif_neg hx]
    exact hBN (Classical.not_not.mp hx)

open OMA.S_mo_485642 Set Filter Topology
open scoped Topology

private noncomputable def localizedDilation (L t : ℝ) (x : E3) : E3 :=
  (t * L / (L + (t - 1) * min ‖x‖ L)) • x

private theorem localizedDilation_denom_pos {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (x : E3) : 0 < L + (t - 1) * min ‖x‖ L := by
  have hm₀ : 0 ≤ min ‖x‖ L := le_min (norm_nonneg _) hL.le
  have hm₁ : min ‖x‖ L ≤ L := min_le_right _ _
  have hprod := mul_nonneg ht.le hm₀
  by_cases h : min ‖x‖ L = 0
  · simpa [h] using hL
  have hpos := mul_pos ht (lt_of_le_of_ne hm₀ (Ne.symm h))
  linarith

private theorem localizedDilation_continuous {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    Continuous (localizedDilation L t) := by
  unfold localizedDilation
  exact (continuous_const.div
    (continuous_const.add (continuous_const.mul (continuous_norm.min continuous_const)))
    (fun x => (localizedDilation_denom_pos hL ht x).ne')).smul continuous_id

private theorem localizedDilation_eq_self {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    {x : E3} (hx : L ≤ ‖x‖) : localizedDilation L t x = x := by
  unfold localizedDilation
  rw [min_eq_right hx, show L + (t - 1) * L = t * L by ring,
    div_self (mul_ne_zero ht.ne' hL.ne'), one_smul]

private theorem localizedDilation_norm_of_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    {x : E3} (hx : ‖x‖ ≤ L) :
    ‖localizedDilation L t x‖ = t * L * ‖x‖ / (L + (t - 1) * ‖x‖) := by
  have hd : 0 < L + (t - 1) * ‖x‖ := by
    simpa only [min_eq_left hx] using localizedDilation_denom_pos hL ht x
  unfold localizedDilation
  rw [min_eq_left hx, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg ht.le hL.le) hd.le), div_mul_eq_mul_div]

private theorem localizedDilation_in_closedBall {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    {x : E3} (hx : ‖x‖ ≤ L) : ‖localizedDilation L t x‖ ≤ L := by
  have hd : 0 < L + (t - 1) * ‖x‖ := by
    simpa only [min_eq_left hx] using localizedDilation_denom_pos hL ht x
  rw [localizedDilation_norm_of_le hL ht hx, div_le_iff₀ hd]
  nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hx)]

private theorem localizedDilation_comp_inv {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (x : E3) :
    localizedDilation L t⁻¹ (localizedDilation L t x) = x := by
  by_cases hx : L ≤ ‖x‖
  · rw [localizedDilation_eq_self hL ht hx, localizedDilation_eq_self hL (inv_pos.mpr ht) hx]
  have hx' := le_of_lt (lt_of_not_ge hx)
  have hD : L + (t - 1) * ‖x‖ ≠ 0 := by
    simpa only [min_eq_left hx'] using (localizedDilation_denom_pos hL ht x).ne'
  have hn := localizedDilation_in_closedBall hL ht hx'
  conv_rhs => rw [← one_smul ℝ x]
  unfold localizedDilation at *
  rw [min_eq_left hn]
  change ‖localizedDilation L t x‖ ≤ L at hn
  rw [show ‖(t * L / (L + (t - 1) * min ‖x‖ L)) • x‖ =
    t * L * ‖x‖ / (L + (t - 1) * ‖x‖) from localizedDilation_norm_of_le hL ht hx',
    min_eq_left hx', smul_smul]
  have hd : L + (t⁻¹ - 1) * (t * L * ‖x‖ / (L + (t - 1) * ‖x‖)) =
      L ^ 2 / (L + (t - 1) * ‖x‖) := by
    have hnum : (t⁻¹ - 1) * (t * L * ‖x‖) = L * ‖x‖ - t * L * ‖x‖ := by
      calc
        _ = (t⁻¹ * t) * L * ‖x‖ - t * L * ‖x‖ := by ring
        _ = _ := by rw [inv_mul_cancel₀ ht.ne', one_mul]
    apply (eq_div_iff hD).2
    rw [add_mul, mul_assoc (t⁻¹ - 1), div_mul_cancel₀ _ hD, hnum]
    ring
  rw [hd]
  congr 1
  field_simp [hL.ne', ht.ne', hD]
  <;> ring

private noncomputable def localizedDilationHomeomorph {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    E3 ≃ₜ E3 where
  toFun := localizedDilation L t
  invFun := localizedDilation L t⁻¹
  left_inv := localizedDilation_comp_inv hL ht
  right_inv := fun x => by
    simpa only [inv_inv] using localizedDilation_comp_inv hL (inv_pos.mpr ht) x
  continuous_toFun := localizedDilation_continuous hL ht
  continuous_invFun := localizedDilation_continuous hL (inv_pos.mpr ht)

private theorem exists_localizedDilation {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (k : E3 ≃ₜ E3) (L : ℝ),
      (∀ x : E3, L ≤ ‖x‖ → k x = x) ∧
      (∀ x : E3, r ≤ ‖x‖ → R ≤ ‖k x‖) := by
  let L := R + 1
  let t := R * L / r
  have hR : 0 < R := hr.trans hrR
  have hL : 0 < L := by dsimp [L]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨localizedDilationHomeomorph hL ht, L, fun x hx => ?_, fun x hx => ?_⟩
  · exact localizedDilation_eq_self hL ht hx
  change R ≤ ‖localizedDilation L t x‖
  by_cases h : L ≤ ‖x‖
  · rw [localizedDilation_eq_self hL ht h]
    exact (by dsimp [L]; linarith : R ≤ L).trans h
  have hh := le_of_lt (lt_of_not_ge h)
  have hd : 0 < L + (t - 1) * ‖x‖ := by
    simpa only [min_eq_left hh] using localizedDilation_denom_pos hL ht x
  rw [localizedDilation_norm_of_le hL ht hh, le_div_iff₀ hd]
  have ht' : t * r = R * L := by dsimp [t]; field_simp
  have he : t * L * ‖x‖ - R * (L + (t - 1) * ‖x‖) =
      t * (‖x‖ - r) + R * ‖x‖ := by
    dsimp [L] at ht' ⊢
    nlinarith
  have hp : 0 ≤ t * (‖x‖ - r) + R * ‖x‖ := by positivity
  linarith

open Set Filter Topology
open scoped Topology

private theorem collapse_of_nested_neighborhoods
    {X : Type*} [MetricSpace X] [CompactSpace X] {B : Set X} (hB : B.Nonempty)
    (U : ℕ → Set X) (H : ℕ → (X ≃ₜ X))
    (hUopen : ∀ n, IsOpen (U n))
    (hUnest : ∀ n, closure (U (n + 1)) ⊆ U n)
    (hBU : ∀ n, B ⊆ U n)
    (hBclosure : (⋂ n, closure (U n)) ⊆ B)
    (hH : ∀ n, EqOn (H (n + 1)) (H n) (U n)ᶜ)
    (hD : ∀ n (x y : X), x ∈ closure (U n) → y ∈ closure (U n) →
      dist (H n x) (H n y) ≤ (1 : ℝ) / (n + 1)) :
    ∃ q : X → X, Continuous q ∧ Function.Surjective q ∧
      EqOn q (H 0) (U 0)ᶜ ∧
      ∀ x y, q x = q y ↔ x = y ∨ x ∈ B ∧ y ∈ B := by
  classical
  let K (n : ℕ) := H n '' closure (U n)
  have hKclosed (n : ℕ) : IsClosed (K n) := (H n).isClosedMap _ isClosed_closure
  have hKcompact (n : ℕ) : IsCompact (K n) := (hKclosed n).isCompact
  have hKn (n : ℕ) : (K n).Nonempty := (hB.mono ((hBU n).trans subset_closure)).image (H n)
  have himage {f g : X ≃ₜ X} {W : Set X} (he : EqOn f g Wᶜ) :
      f '' W = g '' W := by
    have hsubset {f g : X ≃ₜ X} (h : EqOn f g Wᶜ) : f '' W ⊆ g '' W := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := g.surjective (f x)
      refine ⟨y, ?_, hy⟩
      by_contra hy'
      exact hy' (f.injective ((h hy').trans hy) ▸ hx)
    exact subset_antisymm (hsubset he) (hsubset he.symm)
  have hKstep (n : ℕ) : K (n + 1) ⊆ H n '' U n := by
    rw [← himage (hH n)]
    exact image_mono (hUnest n)
  have hKanti : Antitone K := antitone_nat_of_succ_le fun n =>
    (hKstep n).trans (image_mono subset_closure)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K (fun n => hKanti (Nat.le_succ n)) hKn (hKcompact 0) hKclosed
  have hzK (n : ℕ) : z ∈ K n := mem_iInter.mp hz n
  have hzd (ε : ℝ) (hε : 0 < ε) :
      ∃ n : ℕ, (1 : ℝ) / (n + 1) < ε := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨n, (div_lt_iff₀ (by positivity)).mpr ?_⟩
    have hp := (div_lt_iff₀ hε).mp hn
    nlinarith
  have hKunique {y : X} (hy : ∀ n, y ∈ K n) : y = z := by
    apply eq_of_dist_eq_zero
    by_contra hne
    obtain ⟨n, hn⟩ := hzd (dist y z) (lt_of_le_of_ne dist_nonneg (Ne.symm hne))
    obtain ⟨a, ha, rfl⟩ := hy n
    obtain ⟨b, hb, hzb⟩ := hzK n
    rw [← hzb] at hn
    exact (not_lt_of_ge (hD n a b ha hb)) hn
  have hUanti : Antitone U := antitone_nat_of_succ_le fun n =>
    subset_closure.trans (hUnest n)
  have hstable {x : X} {n m : ℕ} (hnm : n ≤ m) (hx : x ∉ U n) :
      H m x = H n x := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => exact (hH m (fun hx' => hx (hUanti hnm hx'))).trans ih
  have hex (x : X) (hx : x ∉ B) : ∃ n, x ∉ closure (U n) := by
    by_contra h
    push_neg at h
    exact hx (hBclosure (mem_iInter.mpr h))
  let q (x : X) : X := if h : x ∈ B then z else H ((hex x h).choose) x
  have hqB {x : X} (hx : x ∈ B) : q x = z := dif_pos hx
  have hqH {x : X} {n : ℕ} (hx : x ∉ U n) : q x = H n x := by
    have hxB : x ∉ B := fun h => hx (hBU n h)
    let m := (hex x hxB).choose
    rw [show q x = H m x from dif_neg hxB]
    have hxm : x ∉ U m := fun hm => (hex x hxB).choose_spec (subset_closure hm)
    rcases le_total m n with h | h
    · exact (hstable h hxm).symm
    · exact hstable h hx
  have hqK {x : X} {n : ℕ} (hx : x ∈ U n) : q x ∈ K n := by
    by_cases hxB : x ∈ B
    · rw [hqB hxB]
      exact hzK n
    · let m := (hex x hxB).choose
      have hxm : x ∉ U m := fun hm => (hex x hxB).choose_spec (subset_closure hm)
      have hnm : n ≤ m := le_of_not_ge fun h => hxm (hUanti h hx)
      have he : H m '' U n = H n '' U n := himage (fun _ hp => hstable hnm hp)
      have hy : H m x ∈ K n :=
        image_mono subset_closure (he ▸ mem_image_of_mem (H m) hx)
      exact hqH hxm ▸ hy
  have hqcontinuous : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ B
    · rw [Metric.continuousAt_iff, hqB hx]
      intro ε hε
      obtain ⟨n, hn⟩ := hzd ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hUopen n).mem_nhds (hBU n hx))
      refine ⟨δ, hδ, fun y hy => ?_⟩
      obtain ⟨a, ha, hea⟩ := hqK (hball hy)
      obtain ⟨b, hb, heb⟩ := hzK n
      rw [← hea, ← heb]
      exact (hD n a b ha hb).trans_lt hn
    · obtain ⟨n, hn⟩ := hex x hx
      apply (H n).continuous.continuousAt.congr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      exact (hqH (fun hy' => hy (subset_closure hy'))).symm
  have hqz {x : X} : q x = z ↔ x ∈ B := by
    refine ⟨fun h => ?_, hqB⟩
    by_contra hx
    obtain ⟨n, hn⟩ := hex x hx
    obtain ⟨y, hy, he⟩ := hzK n
    have hxy : H n x = H n y :=
      (hqH (fun hx' => hn (subset_closure hx'))).symm.trans (h.trans he.symm)
    exact hn ((H n).injective hxy ▸ hy)
  refine ⟨q, hqcontinuous, ?_, fun _ h => hqH h, ?_⟩
  · intro y
    by_cases hy : y = z
    · obtain ⟨x, hx⟩ := hB
      exact ⟨x, (hqB hx).trans hy.symm⟩
    · obtain ⟨n, hn⟩ : ∃ n, y ∉ K n := by
        by_contra h
        push_neg at h
        exact hy (hKunique h)
      let x := (H n).symm y
      have hx : x ∉ U n := fun h => hn ⟨x, subset_closure h, (H n).apply_symm_apply y⟩
      exact ⟨x, (hqH hx).trans ((H n).apply_symm_apply y)⟩
  · intro x y
    refine ⟨fun h => ?_, ?_⟩
    · by_cases hx : x ∈ B
      · exact Or.inr ⟨hx, hqz.mp (h.symm.trans (hqB hx))⟩
      have hy : y ∉ B := fun hy => hx (hqz.mp (h.trans (hqB hy)))
      obtain ⟨n, hn⟩ := hex x hx
      obtain ⟨m, hm⟩ := hex y hy
      have hx' : x ∉ U (max n m) := fun hp => hn (subset_closure (hUanti (le_max_left _ _) hp))
      have hy' : y ∉ U (max n m) := fun hp => hm (subset_closure (hUanti (le_max_right _ _) hp))
      exact Or.inl ((H (max n m)).injective ((hqH hx').symm.trans (h.trans (hqH hy'))))
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · exact (hqB hx).trans (hqB hy).symm

open OMA.S_mo_485642 Set Filter Topology
open scoped Topology

private theorem extendSupportedHomeomorph {X : Type*} [TopologicalSpace X]
    {U K : Set X} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (k : U ≃ₜ U) (hk : ∀ x : U, x.val ∉ K → k x = x) :
    ∃ G : X ≃ₜ X, (∀ x : U, G x.val = (k x).val) ∧ EqOn G id Kᶜ := by
  classical
  let f (x : X) : X := if h : x ∈ U then (k ⟨x, h⟩).val else x
  have hfe (x : U) : f x = (k x).val := dif_pos x.property
  have hfix : EqOn f id Kᶜ := by
    intro x hx
    by_cases hu : x ∈ U
    · rw [hfe ⟨x, hu⟩, hk ⟨x, hu⟩ hx]
      rfl
    · exact dif_neg hu
  have hsub : Uᶜ ⊆ Kᶜ := compl_subset_compl.mpr hKU
  have hcover : U ∪ Kᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · exact Or.inr (hsub hx)
  have hUe : IsOpenEmbedding (fun x : U => f x) := by
    rw [show (fun x : U => f x) = (Subtype.val ∘ k : U → X) from funext hfe]
    exact hU.isOpenEmbedding_subtypeVal.comp k.isOpenEmbedding
  have hf : IsOpenEmbedding f :=
    extendById_openEmbedding hU hK.isOpen_compl hcover hUe hfix
      (fun x hx => (hfe ⟨x, hx⟩).symm ▸ (k ⟨x, hx⟩).property) hsub
  have hs : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ U
    · let y := k.symm ⟨x, hx⟩
      exact ⟨y.val, (hfe y).trans (congrArg Subtype.val (k.apply_symm_apply ⟨x, hx⟩))⟩
    · exact ⟨x, dif_neg hx⟩
  exact ⟨hf.isEmbedding.toHomeomorphOfSurjective hs, hfe, hfix⟩

private def HasSmallEuclideanNeighborhoods {X : Type*} [TopologicalSpace X]
    (B : Set X) : Prop :=
  ∀ N : Set X, IsOpen N → B ⊆ N →
    ∃ j : E3 → X, IsOpenEmbedding j ∧ B ⊆ range j ∧ range j ⊆ N

private theorem shrink_of_euclideanNeighborhood
    {X : Type*} [MetricSpace X] {B N : Set X}
    (hB : IsCompact B) (hN : IsOpen N) (hBN : B ⊆ N)
    (hchart : HasSmallEuclideanNeighborhoods B) (ε : ℝ) (hε : 0 < ε) :
    ∃ (G : X ≃ₜ X) (z : X), EqOn G id Nᶜ ∧ G '' B ⊆ Metric.ball z ε := by
  obtain ⟨j, hj, hBj, hjN⟩ := hchart N hN hBN
  let c := hj.isEmbedding.toHomeomorph
  let B' : Set (range j) := Subtype.val ⁻¹' B
  have hB' : IsCompact B' := (IsEmbedding.subtypeVal (p := (· ∈ range j))).isCompact_iff.mpr (by
    have he : Subtype.val '' B' = B := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · exact fun hx => ⟨⟨x, hBj hx⟩, hx, rfl⟩
    exact he.symm ▸ hB)
  obtain ⟨R₀, hR₀⟩ := (hB'.image c.symm.continuous).isBounded.subset_closedBall (0 : E3)
  let R := max R₀ 1
  let L := R + 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL : 0 < L := by dsimp [L]; positivity
  have hRL : R < L := by dsimp [L]; linarith
  have hevent : j ⁻¹' Metric.ball (j 0) ε ∈ 𝓝 (0 : E3) :=
    hj.continuous.continuousAt (Metric.ball_mem_nhds (j 0) hε)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hevent
  let t := δ / (2 * L * R)
  have ht : 0 < t := by dsimp [t]; positivity
  let k := localizedDilationHomeomorph hL ht
  let K := j '' Metric.closedBall (0 : E3) L
  have hK : IsClosed K := ((isCompact_closedBall _ _).image hj.continuous).isClosed
  have hKj : K ⊆ range j := image_subset_range _ _
  let k' : (range j) ≃ₜ (range j) := c.symm.trans (k.trans c)
  obtain ⟨G, hG, hGfix⟩ := extendSupportedHomeomorph (hj.isOpen_range) hK hKj k'
    (fun x hx => by
      have hx' : L ≤ ‖c.symm x‖ := by
        by_contra hh
        apply hx
        exact ⟨c.symm x, by simpa using (lt_of_not_ge hh).le,
          congrArg Subtype.val (c.apply_symm_apply x)⟩
      change c (k (c.symm x)) = x
      rw [show k (c.symm x) = c.symm x from localizedDilation_eq_self hL ht hx', Homeomorph.apply_symm_apply])
  refine ⟨G, j 0, hGfix.mono (compl_subset_compl.mpr (hKj.trans hjN)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  let y : range j := ⟨x, hBj hx⟩
  let w := c.symm y
  have hw₀ : ‖w‖ ≤ R₀ := by
    simpa using hR₀ (mem_image_of_mem c.symm (show y ∈ B' from hx))
  have hw : ‖w‖ ≤ R := hw₀.trans (le_max_left _ _)
  have hwL := hw.trans hRL.le
  have hden : 1 ≤ L + (t - 1) * ‖w‖ := by
    dsimp [L]
    nlinarith [mul_nonneg ht.le (norm_nonneg w)]
  have hsmall : ‖k w‖ < δ := by
    change ‖localizedDilation L t w‖ < δ
    rw [localizedDilation_norm_of_le hL ht hwL]
    have he : t * L * R = δ / 2 := calc
      _ = t * (2 * L * R) / 2 := by ring
      _ = δ / 2 := by dsimp [t]; rw [div_mul_cancel₀ _ (by positivity : 2 * L * R ≠ 0)]
    rw [div_lt_iff₀ (by linarith : 0 < L + (t - 1) * ‖w‖)]
    nlinarith [mul_nonneg (mul_nonneg ht.le hL.le) (sub_nonneg.mpr hw),
      mul_nonneg hδ.le (sub_nonneg.mpr hden)]
  rw [hG y]
  change j (k w) ∈ _
  exact hδsub (by simpa using hsmall)

private theorem collapse_of_euclideanNeighborhoods
    {X : Type*} [MetricSpace X] [CompactSpace X] {B N : Set X}
    (hB : IsClosed B) (hn : B.Nonempty) (hN : IsOpen N) (hBN : B ⊆ N)
    (hchart : HasSmallEuclideanNeighborhoods B) :
    ∃ q : X → X, Continuous q ∧ Function.Surjective q ∧ EqOn q id Nᶜ ∧
      ∀ x y, q x = q y ↔ x = y ∨ x ∈ B ∧ y ∈ B := by
  classical
  let ρ (n : ℕ) := (1 : ℝ) / (n + 1)
  have hρ (n : ℕ) : 0 < ρ n := by dsimp [ρ]; positivity
  let State := {U : Set X // IsOpen U ∧ B ⊆ U} × (X ≃ₜ X)
  have step (s : State) (n : ℕ) :
      ∃ t : State, closure t.1.val ⊆ s.1.val ∩ Metric.thickening (ρ n) B ∧
        EqOn t.2 s.2 s.1.valᶜ ∧
        ∀ x y, x ∈ closure t.1.val → y ∈ closure t.1.val → dist (t.2 x) (t.2 y) ≤ ρ n := by
    let W := s.2 '' s.1.val
    let B' := s.2 '' B
    have hchart' : HasSmallEuclideanNeighborhoods B' := by
      intro V hV hBV
      obtain ⟨j, hj, hjB, hjV⟩ := hchart (s.2 ⁻¹' V) (hV.preimage s.2.continuous)
        (fun x hx => hBV ⟨x, hx, rfl⟩)
      refine ⟨s.2 ∘ j, s.2.isOpenEmbedding.comp hj, ?_,
        by rintro _ ⟨x, rfl⟩; exact hjV (mem_range_self x)⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, rfl⟩ := hjB hx
      exact ⟨w, rfl⟩
    obtain ⟨G, z, hGfix, hsmall⟩ := shrink_of_euclideanNeighborhood
      (hB.isCompact.image s.2.continuous) (s.2.isOpenMap _ s.1.property.1)
      (image_mono s.1.property.2) hchart' (ρ n / 2) (by positivity [hρ n])
    let H := s.2.trans G
    let O := (s.1.val ∩ Metric.thickening (ρ n) B) ∩ H ⁻¹' Metric.ball z (ρ n / 2)
    have hO : IsOpen O := (s.1.property.1.inter Metric.isOpen_thickening).inter
      (Metric.isOpen_ball.preimage H.continuous)
    have hBO : B ⊆ O := fun x hx =>
      ⟨⟨s.1.property.2 hx, Metric.self_subset_thickening (hρ n) _ hx⟩,
        hsmall ⟨s.2 x, ⟨x, hx, rfl⟩, rfl⟩⟩
    obtain ⟨δ, hδ, hδO⟩ := hB.isCompact.exists_thickening_subset_open hO hBO
    let U := Metric.thickening (δ / 2) B
    have hBU : B ⊆ U := Metric.self_subset_thickening (by positivity) _
    have hUO : closure U ⊆ O := (Metric.closure_thickening_subset_cthickening (δ / 2) B).trans
      ((Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hδO)
    refine ⟨(⟨U, Metric.isOpen_thickening, hBU⟩, H), fun x hx => (hUO hx).1, ?_, ?_⟩
    · intro x hx
      change G (s.2 x) = s.2 x
      exact hGfix (fun ⟨w, hw, he⟩ => hx (s.2.injective he ▸ hw))
    · intro x y hx hy
      have h₁ : dist (H x) z < ρ n / 2 := (hUO hx).2
      have h₂ : dist (H y) z < ρ n / 2 := (hUO hy).2
      linarith [dist_triangle_right (H x) (H y) z]
  let initial : State := (⟨N, hN, hBN⟩, Homeomorph.refl X)
  let S : ℕ → State := Nat.rec (step initial 0).choose (fun n s => (step s (n + 1)).choose)
  have hs₀ := (step initial 0).choose_spec
  have hs (n : ℕ) := (step (S n) (n + 1)).choose_spec
  let U (n : ℕ) := (S n).1.val
  let H (n : ℕ) := (S n).2
  have hthick (n : ℕ) : closure (U n) ⊆ Metric.thickening (ρ n) B := by
    cases n with
    | zero => exact fun _ hx => (hs₀.1 hx).2
    | succ n => exact fun _ hx => ((hs n).1 hx).2
  have hUB : (⋂ n, closure (U n)) ⊆ B := by
    intro x hx
    by_contra hxB
    obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp (hB.isOpen_compl.mem_nhds hxB)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn' : ρ n < δ := by
      dsimp [ρ]
      have hh := (div_lt_iff₀ hδ).mp hn
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith
    obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp
      (hthick n (mem_iInter.mp hx n))
    exact hδB (show y ∈ Metric.ball x δ from (by
      change dist y x < δ
      rw [dist_comm]
      exact hd.trans hn')) hy
  obtain ⟨q, hq, hqs, hqH, hx⟩ := collapse_of_nested_neighborhoods hn U H
    (fun n => (S n).1.property.1) (fun n _ hx => ((hs n).1 hx).1)
    (fun n => (S n).1.property.2) hUB (fun n => (hs n).2.1) (by
      intro n
      cases n with
      | zero => exact hs₀.2.2
      | succ n => exact (hs n).2.2)
  refine ⟨q, hq, hqs, fun x hxN => ?_, hx⟩
  have hxU : x ∉ U 0 := fun hx => hxN (hs₀.1 (subset_closure hx)).1
  exact (hqH hxU).trans (hs₀.2.1 hxN)

open OMA.S_mo_485642 Set Filter Topology

private abbrev Punctured {X : Type*} (p : X) := ({p}ᶜ : Set X)

private abbrev PuncturedOutside {X : Type*} (p : X) (B : Set X) :=
  ((Subtype.val : Punctured p → X) ⁻¹' B)ᶜ

private theorem euclideanNeighborhoods_of_endExchange
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {B : Set X}
    (hB : IsClosed B) (hBi : (interior B).Nonempty)
    (p : X) (hp : p ∉ B) (e : Punctured p ≃ₜ E3)
    (F : PuncturedOutside p B ≃ₜ PuncturedOutside p B)
    (hF : ∀ N : Set X, IsOpen N → B ⊆ N →
      ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
        ∀ x : PuncturedOutside p B, x.val.val ∈ V → (F x).val.val ∈ N)
    (hFinv : ∀ V : Set X, IsOpen V → p ∈ V →
      ∃ N : Set X, IsOpen N ∧ B ⊆ N ∧
        ∀ x : PuncturedOutside p B, x.val.val ∈ N → (F.symm x).val.val ∈ V) :
    HasSmallEuclideanNeighborhoods B := by
  obtain ⟨z, hz⟩ := hBi
  let Y := Punctured p
  let z' : Y := ⟨z, fun hz' => hp ((mem_singleton_iff.mp hz') ▸ interior_subset hz)⟩
  let c := e.trans (Homeomorph.addLeft (-e z'))
  have hcz : c z' = 0 := neg_add_cancel _
  let B' : Set Y := Subtype.val ⁻¹' B
  have hB' : IsClosed B' := hB.preimage continuous_subtype_val
  have hz' : z' ∈ (Subtype.val : Y → X) ⁻¹' interior B := hz
  have hball : c.symm ⁻¹' ((Subtype.val : Y → X) ⁻¹' interior B) ∈ 𝓝 (0 : E3) := by
    apply (isOpen_interior.preimage (continuous_subtype_val.comp c.symm.continuous)).mem_nhds
    change (c.symm 0).val ∈ interior B
    rw [← hcz, c.symm_apply_apply]
    exact hz
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp hball
  have hrB' (x : Y) (hx : x ∉ B') : r ≤ ‖c x‖ := by
    by_contra hn
    have hh := hrB (show c x ∈ Metric.ball 0 r from by
      simpa only [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hn)
    change (c.symm (c x)).val ∈ interior B at hh
    rw [c.symm_apply_apply] at hh
    exact hx (show x.val ∈ B from interior_subset hh)
  intro N hN hBN
  obtain ⟨V₀, hV₀, hpV₀, hFV⟩ := hF N hN hBN
  let V := V₀ ∩ Bᶜ
  have hV : IsOpen V := hV₀.inter hB.isOpen_compl
  have hpV : p ∈ V := ⟨hpV₀, hp⟩
  let E : Set Y := Subtype.val ⁻¹' Vᶜ
  have hE : IsCompact E := (IsEmbedding.subtypeVal (p := (· ∈ ({p}ᶜ : Set X)))).isCompact_iff.mpr (by
    have heq : Subtype.val '' E = Vᶜ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        have hxp : x ∈ ({p}ᶜ : Set X) := fun he => hx ((mem_singleton_iff.mp he).symm ▸ hpV)
        exact ⟨⟨x, hxp⟩, hx, rfl⟩
    rw [heq]
    exact hV.isClosed_compl.isCompact)
  obtain ⟨R₀, hR₀⟩ := (hE.image c.continuous).isBounded.subset_closedBall (0 : E3)
  let R := max R₀ r + 1
  have hrR : r < R := by dsimp [R]; linarith [le_max_right R₀ r]
  have hRV (x : Y) (hx : R ≤ ‖c x‖) : x.val ∈ V := by
    by_contra hn
    have hb : ‖c x‖ ≤ R₀ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR₀ (mem_image_of_mem c (show x ∈ E from hn))
    dsimp [R] at hx
    linarith [le_max_left R₀ r]
  obtain ⟨k, L, hkfix, hklarge⟩ := exists_localizedDilation hr hrR
  let K := c.trans (k.trans c.symm)
  have hKlarge (x : Y) (hx : x ∉ B') : R ≤ ‖c (K x)‖ := by
    change R ≤ ‖c (c.symm (k (c x)))‖
    rw [c.apply_symm_apply]
    exact hklarge _ (hrB' x hx)
  have hKB : MapsTo K B'ᶜ B'ᶜ := fun x hx => (hRV _ (hKlarge x hx)).2
  let V' : Set X := ((Subtype.val ∘ c.symm) '' Metric.closedBall (0 : E3) L)ᶜ
  have hV' : IsOpen V' :=
    ((isCompact_closedBall _ _).image (continuous_subtype_val.comp c.symm.continuous)).isClosed.isOpen_compl
  have hpV' : p ∈ V' := by
    rintro ⟨w, _, hw⟩
    exact (c.symm w).property (mem_singleton_iff.mpr hw)
  obtain ⟨N', hN', hBN', hFN'⟩ := hFinv V' hV' hpV'
  have hfixNear : ∃ W : Set Y, IsOpen W ∧ B' ⊆ W ∧
      ∀ x : (B'ᶜ : Set Y), x.val ∈ W → K (F.symm x).val = (F.symm x).val := by
    refine ⟨Subtype.val ⁻¹' N', hN'.preimage continuous_subtype_val,
      fun x hx => hBN' hx, fun x hx => ?_⟩
    have hv := hFN' x hx
    have hnorm : L ≤ ‖c (F.symm x).val‖ := by
      by_contra hn
      exact hv ⟨c (F.symm x).val,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using (lt_of_not_ge hn).le,
        congrArg Subtype.val (c.symm_apply_apply (F.symm x).val)⟩
    change c.symm (k (c (F.symm x).val)) = _
    rw [hkfix _ hnorm, c.symm_apply_apply]
  have hsmall (x : (B'ᶜ : Set Y)) :
      (F ⟨K x.val, hKB x.property⟩).val ∈ (Subtype.val : Y → X) ⁻¹' N :=
    hFV _ (hRV _ (hKlarge x.val x.property)).1
  obtain ⟨j, hj, hjB, hjN⟩ := openCell_of_endExchange hB'
    (hN.preimage (continuous_subtype_val : Continuous (Subtype.val : Y → X)))
      (fun _ hx => hBN hx) F K hKB hfixNear hsmall
  refine ⟨Subtype.val ∘ j ∘ c.symm,
    isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp
      (hj.comp c.symm.isOpenEmbedding), ?_, ?_⟩
  · intro x hx
    let x' : Y := ⟨x, fun h => hp ((mem_singleton_iff.mp h) ▸ hx)⟩
    exact ⟨c x', by change (j (c.symm (c x'))).val = x; rw [c.symm_apply_apply, hjB (show x' ∈ B' from hx)]; rfl⟩
  · rintro _ ⟨w, rfl⟩
    exact hjN (mem_range_self (c.symm w))

open OMA.S_mo_485642 Set Filter Topology

private theorem cap_endExchange {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (C : CollarParameters → X) (hC : IsEmbedding C) (g : C(X, ℝ))
    (hg : ∀ p, g (C p) = p.2.val) (he : ∀ x ∉ range C, g x = 0 ∨ g x = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    let B : Set X := {x | g x ≤ a}
    ∃ (p : X) (F : PuncturedOutside p B ≃ₜ PuncturedOutside p B), p ∉ B ∧
      (∀ N : Set X, IsOpen N → B ⊆ N →
        ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
          ∀ x : PuncturedOutside p B, x.val.val ∈ V → (F x).val.val ∈ N) ∧
      (∀ V : Set X, IsOpen V → p ∈ V →
        ∃ N : Set X, IsOpen N ∧ B ⊆ N ∧
          ∀ x : PuncturedOutside p B, x.val.val ∈ N → (F.symm x).val.val ∈ V) := by
  classical
  intro B
  let S : Set X := {x | g x ∈ Ioo a b}
  have hS : IsOpen S := isOpen_Ioo.preimage g.continuous
  let ρ := (polarStrip C hC g hg he ha hab hb).val
  have hρ (x : puncturedUnitBall) :
      g (ρ x).val = a + (b - a) * ‖(x : E3)‖ :=
    (polarStrip C hC g hg he ha hab hb).property x
  let w : E3 := 2 • turnCenter
  have hwn : ‖w‖ = 1 / 4 := by
    change ‖(2 : ℕ) • turnCenter‖ = _
    rw [two_nsmul, ← two_smul ℝ, norm_smul, turnCenter_norm]
    norm_num
  let w' : puncturedUnitBall := ⟨w, by change ‖w‖ ∈ Ioo _ _; rw [hwn]; norm_num⟩
  let p : X := (ρ w').val
  have hpS : p ∈ S := (ρ w').property
  have hpB : p ∉ B := fun h => (not_lt_of_ge h) hpS.1
  let Y := Punctured p
  let D := PuncturedOutside p B
  let v : D → X := fun x => x.val.val
  have hv : Continuous v := continuous_subtype_val.comp continuous_subtype_val
  let U : Set D := v ⁻¹' S
  have hU : IsOpen U := hS.preimage hv
  let P : Set E3 := puncturedUnitBall ∩ ({w}ᶜ : Set E3)
  have hpres (x : E3) : x ∈ P ↔ supportedTurn x ∈ P := by
    have h0 (y : E3) : y ∈ P ↔ y ∈ Metric.ball (0 : E3) 1 ∧ y ≠ 0 ∧ y ≠ w := by
      simp only [P, mem_inter_iff, mem_compl_iff, puncturedUnitBall, mem_setOf_eq, mem_Ioo, mem_singleton_iff,
        Metric.mem_ball, dist_zero_right, norm_pos_iff]
      tauto
    rw [h0, h0, supportedTurn_mem_ball]
    have hzero : supportedTurn w = 0 := supportedTurn_swapped
    have hw : supportedTurn 0 = w := supportedTurn_zero
    have h1 : supportedTurn x = 0 ↔ x = w :=
      ⟨fun h => supportedTurn.injective (h.trans hzero.symm), fun h => h.symm ▸ hzero⟩
    have h2 : supportedTurn x = w ↔ x = 0 := by
      exact ⟨fun h => supportedTurn.injective (h.trans hw.symm), fun h => h.symm ▸ hw⟩
    simp only [ne_eq, h1, h2]
    tauto
  let T := supportedTurn.subtype hpres
  let A : Set puncturedUnitBall := {x | x.val ≠ w}
  let A' : Set S := {x | x.val ≠ p}
  let PA : P ≃ₜ A :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, ⟨x.val.property, x.property⟩⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let AA : A ≃ₜ A' := ρ.subtype (fun x => by
    change x.val ≠ w ↔ (ρ x).val ≠ (ρ w').val
    exact not_congr ⟨fun h => congrArg Subtype.val (congrArg ρ (Subtype.ext h)),
      fun h => congrArg Subtype.val (ρ.injective (Subtype.ext h))⟩)
  let AU : A' ≃ₜ U :=
    { toFun := fun x => ⟨⟨⟨x.val.val, x.property⟩, fun h => (not_lt_of_ge h) x.val.property.1⟩, x.val.property⟩
      invFun := fun x => ⟨⟨v x.val, x.property⟩, x.val.val.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _
      continuous_invFun := ((hv.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let J := PA.trans (AA.trans AU)
  have hJ (x : P) : v (J x).val = (ρ ⟨x.val, x.property.1⟩).val := rfl
  let K : Set D := {x | g (v x) ≤ a + (b-a) * (5/8)}
  have hK : IsClosed K := isClosed_le (g.continuous.comp hv) continuous_const
  have hKU : K ⊆ U := by
    intro x hx
    refine ⟨lt_of_not_ge x.property, lt_of_le_of_lt hx ?_⟩
    nlinarith
  let k := J.symm.trans (T.trans J)
  obtain ⟨F, hF, _⟩ := extendSupportedHomeomorph hU hK hKU k (fun x hx => by
    let y := J.symm x
    have heq : g (v x.val) = a + (b-a) * ‖(y : E3)‖ := by
      rw [← J.apply_symm_apply x, hJ, hρ]
    have hn : 5 / 8 ≤ ‖(y : E3)‖ := by
      by_contra hn
      exact hx (by change g (v x.val) ≤ _; rw [heq]; nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr (lt_of_not_ge hn))])
    have ht : T y = y := Subtype.ext (supportedTurn_eq_self hn)
    change J (T y) = x
    rw [ht, J.apply_symm_apply])
  have hFinv (x : U) : F.symm x.val = (k.symm x).val := by
    apply F.injective
    rw [F.apply_symm_apply, hF, k.apply_symm_apply]
  have hFk (y : P) : F (J y).val = (J (T y)).val := by
    rw [hF]
    change (J (T (J.symm (J y)))).val = _
    rw [J.symm_apply_apply]
  have hFkinv (y : P) : F.symm (J y).val = (J (T.symm y)).val := by
    rw [hFinv]
    change (J (T.symm (J.symm (J y)))).val = _
    rw [J.symm_apply_apply]
  refine ⟨p, F, hpB, ?_, ?_⟩
  · intro N hN hBN
    by_cases hNu : N = univ
    · exact ⟨univ, isOpen_univ, mem_univ _, fun x hx => hNu.symm ▸ mem_univ _⟩
    have hn : (Nᶜ : Set X).Nonempty := by simpa [nonempty_compl] using hNu
    obtain ⟨x₀, hx₀, hmin⟩ := hN.isClosed_compl.isCompact.exists_isMinOn hn g.continuous.continuousOn
    have hm : a < g x₀ := lt_of_not_ge fun hx => hx₀ (hBN hx)
    let δ := (g x₀ - a) / (b - a)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hm) (sub_pos.mpr hab)
    let V₁ : Set S := {x | ‖supportedTurn (ρ.symm x)‖ < δ}
    have hV₁ : IsOpen V₁ := isOpen_lt
      (continuous_norm.comp (supportedTurn.continuous.comp
        (continuous_subtype_val.comp ρ.symm.continuous))) continuous_const
    have hwV : ρ w' ∈ V₁ := by
      change ‖supportedTurn (ρ.symm (ρ w'))‖ < δ
      rw [ρ.symm_apply_apply]
      change ‖supportedTurn (2 • turnCenter)‖ < δ
      rwa [supportedTurn_swapped, norm_zero]
    let V := Subtype.val '' V₁
    refine ⟨V, hS.isOpenEmbedding_subtypeVal.isOpenMap _ hV₁, ⟨ρ w', hwV, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨xS, hxS, hxval⟩ := hx
    let u : U := ⟨x, by
      change x.val.val ∈ S
      rw [← hxval]
      exact xS.property⟩
    let y := J.symm u
    have hy : J y = u := J.apply_symm_apply u
    have hs : ρ (⟨y.val, y.property.1⟩ : puncturedUnitBall) = xS :=
      Subtype.ext ((hJ y).symm.trans (by rw [hy]; exact hxval.symm))
    have hyn : ‖supportedTurn (y : E3)‖ < δ := by
      change ‖supportedTurn (ρ.symm xS)‖ < δ at hxS
      rw [← hs, ρ.symm_apply_apply] at hxS
      exact hxS
    have hbound : g (v (F x)) < g x₀ := by
      change g (v (F u.val)) < _
      rw [← hy, hFk, hJ, hρ]
      change a + (b-a) * ‖supportedTurn (y : E3)‖ < _
      have hh : (b-a) * δ = g x₀ - a := by
        dsimp [δ]
        rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
      nlinarith [mul_lt_mul_of_pos_left hyn (sub_pos.mpr hab)]
    by_contra hxn
    exact (not_lt_of_ge (hmin hxn)) hbound
  · intro V hV hpV
    have hpre : IsOpen ((Subtype.val ∘ ρ) ⁻¹' V) :=
      hV.preimage (continuous_subtype_val.comp ρ.continuous)
    obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.mp hpre
    have hwW : w ∈ W := by
      have hh : w' ∈ (Subtype.val ∘ ρ) ⁻¹' V := hpV
      rw [← hWe] at hh
      exact hh
    have h0W : supportedTurn.symm 0 ∈ W := by
      have hh : supportedTurn.symm 0 = w := by
        rw [← (show supportedTurn w = 0 from supportedTurn_swapped), supportedTurn.symm_apply_apply]
      rwa [hh]
    obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp
      ((hW.preimage supportedTurn.symm.continuous).mem_nhds h0W)
    let ε := min δ (1/2)
    have hε : 0 < ε := lt_min hδ (by norm_num)
    let N : Set X := {z | g z < a + (b-a) * ε}
    refine ⟨N, isOpen_lt g.continuous continuous_const, ?_, ?_⟩
    · intro z hz
      change g z ≤ a at hz
      change g z < a + (b-a) * ε
      exact hz.trans_lt (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hab) hε))
    intro x hx
    have hxS : v x ∈ S := by
      refine ⟨lt_of_not_ge x.property, lt_trans hx ?_⟩
      have hle : ε ≤ 1/2 := min_le_right _ _
      nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hle)]
    let u : U := ⟨x, hxS⟩
    let y := J.symm u
    have hy : J y = u := J.apply_symm_apply u
    have hey : g (v x) = a + (b-a) * ‖(y : E3)‖ := by
      change g (v u.val) = _
      rw [← hy, hJ, hρ]
    have hyn : ‖(y : E3)‖ < ε := by
      change g (v x) < _ at hx
      rw [hey] at hx
      exact lt_of_mul_lt_mul_left (by linarith : (b-a) * ‖(y : E3)‖ < (b-a) * ε) (sub_nonneg.mpr hab.le)
    have hyW : (T.symm y).val ∈ W := hδW (by
      simpa only [Metric.mem_ball, dist_zero_right] using hyn.trans_le (min_le_left _ _))
    change v (F.symm u.val) ∈ V
    rw [← hy, hFkinv, hJ]
    change (⟨(T.symm y).val, (T.symm y).property.1⟩ : puncturedUnitBall) ∈
      (Subtype.val ∘ ρ) ⁻¹' V
    rw [← hWe]
    exact hyW

open Set Filter Topology

private theorem frontier_image_of_collapsing
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {B D : Set X} (hD : IsClosed D) (hBD : B ⊆ interior D)
    (q : X → Y) (hq : Continuous q) (hqs : Function.Surjective q)
    (hqx : ∀ x y, q x = q y ↔ x = y ∨ x ∈ B ∧ y ∈ B) :
    frontier (q '' D) = q '' frontier D := by
  have hqClosed : IsClosedMap q := by
    intro s hs
    exact (hs.isCompact.image hq).isClosed
  have hDimage : IsClosed (q '' D) := hqClosed _ hD
  have hpreimage (S : Set X) (hBS : B ⊆ S) : q ⁻¹' (q '' S) = S := by
    ext x
    constructor
    · rintro ⟨z, hz, he⟩
      rcases (hqx z x).mp he with rfl | ⟨_, hxB⟩
      · exact hz
      · exact hBS hxB
    · exact fun hx => ⟨x, hx, rfl⟩
  have hInteriorOpen : IsOpen (q '' interior D) := by
    have h : q '' (interior D)ᶜ = (q '' interior D)ᶜ := calc
      _ = q '' (q ⁻¹' (q '' interior D))ᶜ :=
        congrArg (fun s : Set X => q '' sᶜ) (hpreimage _ hBD).symm
      _ = _ := by rw [← preimage_compl, image_preimage_eq _ hqs]
    exact isClosed_compl_iff.mp (h ▸ hqClosed _ isOpen_interior.isClosed_compl)
  have hInterior : interior (q '' D) = q '' interior D := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨x, rfl⟩ := hqs y
      refine ⟨x, ?_, rfl⟩
      have hsub : q ⁻¹' interior (q '' D) ⊆ D := calc
        _ ⊆ q ⁻¹' (q '' D) := preimage_mono interior_subset
        _ = D := hpreimage D (hBD.trans interior_subset)
      exact interior_maximal hsub (isOpen_interior.preimage hq) hy
    · exact interior_maximal (image_mono interior_subset) hInteriorOpen
  rw [frontier, frontier, hD.closure_eq, hDimage.closure_eq, hInterior]
  ext y
  constructor
  · rintro ⟨⟨x, hxD, rfl⟩, hx⟩
    exact ⟨x, ⟨hxD, fun hx' => hx ⟨x, hx', rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hxD, hx⟩, rfl⟩
    refine ⟨⟨x, hxD, rfl⟩, ?_⟩
    change x ∉ q ⁻¹' (q '' interior D)
    rwa [hpreimage _ hBD]

private theorem frontier_collar_cap
    {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    (C : S × Icc (0 : ℝ) 1 → X) (hC : Continuous C)
    (g : C(X, ℝ)) (hg : ∀ p, g (C p) = p.2.val)
    (hends : ∀ x ∉ range C, g x = 0 ∨ g x = 1)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    frontier {x | g x ≤ a} = range (fun s => C (s, ⟨a, ha₀.le, ha₁.le⟩)) := by
  let D : Set X := {x | g x ≤ a}
  have hDc : IsClosed D := isClosed_le g.continuous continuous_const
  change frontier D = _
  rw [frontier, hDc.closure_eq]
  ext x
  constructor
  · rintro ⟨hD, hI⟩
    have hge : g x = a := le_antisymm hD (le_of_not_gt fun hlt =>
      hI (interior_maximal (show {y | g y < a} ⊆ D from fun y hy =>
        show g y ≤ a from le_of_lt hy)
        (isOpen_lt g.continuous continuous_const) hlt))
    have hCr : x ∈ range C := by
      by_contra hn
      rcases hends x hn with h | h <;> linarith
    obtain ⟨⟨s, t⟩, rfl⟩ := hCr
    refine ⟨s, ?_⟩
    rw [hg] at hge
    exact congrArg C (Prod.ext rfl (Subtype.ext hge.symm))
  · rintro ⟨s, rfl⟩
    refine ⟨(hg _).le, ?_⟩
    let z : Icc (0 : ℝ) 1 := ⟨a, ha₀.le, ha₁.le⟩
    let F (t : Icc (0 : ℝ) 1) := C (s, t)
    have hF : Continuous F := hC.comp (continuous_const.prodMk continuous_id)
    intro hmem
    have hFmem : F ⁻¹' interior D ∈ 𝓝 z :=
      ((isOpen_interior.preimage hF).mem_nhds hmem)
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hFmem
    let r := min (δ / 2) ((1 - a) / 2)
    have hr : 0 < r := lt_min (by positivity) (by linarith)
    have hr₁ : a + r ≤ 1 := by linarith [min_le_right (δ / 2) ((1 - a) / 2)]
    have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let t : Icc (0 : ℝ) 1 := ⟨a + r, by linarith, hr₁⟩
    have ht : t ∈ Metric.ball z δ := by
      change dist (a + r) a < δ
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
      exact hrδ
    have hle : g (F t) ≤ a := show F t ∈ D from interior_subset (hBall ht)
    change g (C (s, t)) ≤ a at hle
    rw [hg] at hle
    change a + r ≤ a at hle
    linarith

open OMA.S_mo_485642 Set Filter Topology
open scoped OnePoint Manifold ContDiff

private theorem fill_collared_sphere
    (L : CollarParameters → CompactE3) (g : C(CompactE3, ℝ)) (hL : IsEmbedding L)
    (hg : ∀ p, g (L p) = p.2.val) (hends : ∀ x ∉ range L, g x = 0 ∨ g x = 1)
    (hinf : g ∞ = 1) (e : UnitSphere → E3)
    (hmid : ∀ s, L (s, ⟨1 / 2, by norm_num, by norm_num⟩) = ↑(e s)) :
    ∃ b : UnitBall → E3, IsEmbedding b ∧ frontier (range b) = range e ∧
      ∀ x : UnitSphere, b ⟨x.val, Metric.sphere_subset_closedBall x.property⟩ = e x := by
  classical
  have hcompact : CompactSpace CompactE3 := inferInstance
  let B : Set CompactE3 := {x | g x ≤ 1 / 4}
  let D : Set CompactE3 := {x | g x ≤ 1 / 2}
  let N : Set CompactE3 := {x | g x < 1 / 2}
  have hB : IsClosed B := isClosed_le g.continuous continuous_const
  have hD : IsClosed D := isClosed_le g.continuous continuous_const
  have hN : IsOpen N := isOpen_lt g.continuous continuous_const
  have hBN : B ⊆ N := fun x hx =>
    show g x < 1 / 2 from (show g x ≤ 1 / 4 from hx).trans_lt (by norm_num)
  have hBD : B ⊆ interior D :=
    hBN.trans (interior_maximal (fun x hx => show g x ≤ 1 / 2 from le_of_lt hx) hN)
  let C₀ : Set CompactE3 := {x | g x < 1 / 4}
  have hC₀ : IsOpen C₀ := isOpen_lt g.continuous continuous_const
  have hC₀B : C₀ ⊆ B := fun x hx => show g x ≤ 1 / 4 from le_of_lt hx
  letI := unitSphere_connected
  let s : UnitSphere := Classical.choice (inferInstance : Nonempty UnitSphere)
  let x₀ := L (s, ⟨0, by norm_num, by norm_num⟩)
  have hx₀ : x₀ ∈ C₀ := by change g (L _) < _; rw [hg]; norm_num
  have hBi : (interior B).Nonempty := ⟨x₀, interior_maximal hC₀B hC₀ hx₀⟩
  obtain ⟨p, F, hp, hF, hFi⟩ := cap_endExchange L hL g hg hends
    (a := 1 / 4) (b := 3 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hchart : HasSmallEuclideanNeighborhoods B :=
    euclideanNeighborhoods_of_endExchange hB hBi p hp (puncturedCompactE3 p) F hF hFi
  obtain ⟨q, hq, hqs, hqfix, hqeq⟩ := @collapse_of_euclideanNeighborhoods CompactE3
    compactE3Metric hcompact B N hB (hBi.mono interior_subset) hN hBN hchart
  let R := collarRescale (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hRi : Function.Injective R := collarRescale_injective _ (by norm_num) _
  have hRc : Continuous R := collarRescale_continuous _ _ _
  have hR (u : CollarParameters) : g (L (R u)) = 1 / 4 + (1 / 2 - 1 / 4) * u.2.val :=
    hg _
  have hRB (u : CollarParameters) : L (R u) ∈ B ↔ u.2.val = 0 := by
    change g (L (R u)) ≤ 1 / 4 ↔ u.2.val = 0
    rw [hR]
    constructor
    · intro h
      linarith [u.2.property.1]
    · intro h
      rw [h]
      norm_num
  have hRD (u : CollarParameters) : L (R u) ∈ D := by
    change g (L (R u)) ≤ 1 / 2
    rw [hR]
    linarith [u.2.property.2]
  let Q := q ∘ L ∘ R
  have hQuv (u w : CollarParameters) : Q u = Q w ↔ polarBall u = polarBall w := by
    change q (L (R u)) = q (L (R w)) ↔ _
    rw [hqeq, polarBall_eq_iff, hRB, hRB, hL.injective.eq_iff, hRi.eq_iff]
  let f (x : UnitBall) := Q ((polarBall_surjective x).choose)
  have hf (x : CollarParameters) : f (polarBall x) = Q x :=
    (hQuv _ _).mpr (polarBall_surjective (polarBall x)).choose_spec
  have hfcomp : f ∘ polarBall = Q := funext hf
  have hfc : Continuous f := polarBall_quotient.continuous_iff.mpr
    (hfcomp.symm ▸ hq.comp (hL.continuous.comp hRc))
  have hfi : Function.Injective f := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := polarBall_surjective x
    obtain ⟨w, rfl⟩ := polarBall_surjective y
    exact (hQuv u w).mp ((hf u).symm.trans (hxy.trans (hf w)))
  have hr : range f = q '' D := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, rfl⟩ := polarBall_surjective x
      exact ⟨L (R u), hRD u, (hf u).symm⟩
    · rintro ⟨x, hx, rfl⟩
      by_cases hxB : x ∈ B
      · let u : CollarParameters := (s, ⟨0, by norm_num, by norm_num⟩)
        exact ⟨polarBall u, (hf u).trans ((hqeq _ _).mpr
          (Or.inr ⟨(hRB u).mpr rfl, hxB⟩))⟩
      · have hxg : 1 / 4 < g x := lt_of_not_ge hxB
        have hxD : g x ≤ 1 / 2 := hx
        have hxr : x ∈ range L := by
          by_contra hne
          rcases hends x hne with hh | hh <;> linarith
        obtain ⟨t, rfl⟩ := hxr
        rw [hg] at hxg hxD
        obtain ⟨u, hu⟩ := exists_collarRescale (a := 1 / 4) (b := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num) hxg.le hxD
        exact ⟨polarBall u, (hf u).trans (congrArg (q ∘ L) hu)⟩
  have hInfN : (∞ : CompactE3) ∉ N := by change ¬ g ∞ < _; rw [hinf]; norm_num
  have hInfD : (∞ : CompactE3) ∉ D := by change ¬ g ∞ ≤ _; rw [hinf]; norm_num
  have hInfB : (∞ : CompactE3) ∉ B := fun h => hInfD (interior_subset (hBD h))
  have hqinf : q (∞ : CompactE3) = (∞ : CompactE3) := hqfix hInfN
  have hrf : (∞ : CompactE3) ∉ range f := by
    rw [hr]
    rintro ⟨x, hx, he⟩
    rcases (hqeq x ∞).mp (he.trans hqinf.symm) with rfl | hh
    · exact hInfD hx
    · exact hInfB hh.2
  let j : E3 → CompactE3 := OnePoint.some
  have hj : IsOpenEmbedding j := OnePoint.isOpenEmbedding_coe
  let jH := hj.isEmbedding.toHomeomorph
  have hjrange (x : UnitBall) : f x ∈ range j := by
    cases h : f x with
    | none => exact (hrf ⟨x, h⟩).elim
    | some y => exact ⟨y, rfl⟩
  let b (x : UnitBall) : E3 := jH.symm ⟨f x, hjrange x⟩
  have hb (x : UnitBall) : j (b x) = f x :=
    congrArg Subtype.val (jH.apply_symm_apply ⟨f x, hjrange x⟩)
  have hbcont : Continuous b := jH.symm.continuous.comp (hfc.subtype_mk hjrange)
  letI : CompactSpace UnitBall := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hbe : IsEmbedding b := (hbcont.isClosedEmbedding (fun x y h =>
    hfi ((hb x).symm.trans ((congrArg j h).trans (hb y))))).isEmbedding
  have hpull : j ⁻¹' range f = range b := by
    ext v
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, hj.injective ((hb x).trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, (hb x).symm⟩
  have hRmid (x : UnitSphere) :
      R (x, ⟨1, by norm_num, by norm_num⟩) = (x, ⟨1 / 2, by norm_num, by norm_num⟩) :=
    Prod.ext rfl (Subtype.ext (by change (1/4 : ℝ) + (1/2 - 1/4) * 1 = 1/2; norm_num))
  have hqmid (x : UnitSphere) : q (L (x, ⟨1 / 2, by norm_num, by norm_num⟩)) = j (e x) := by
    have hx : L (x, ⟨1 / 2, by norm_num, by norm_num⟩) ∉ N := by
      change ¬ g (L _) < _
      rw [hg]
      exact lt_irrefl _
    exact (hqfix hx).trans (hmid x)
  refine ⟨b, hbe, ?_, ?_⟩
  · have hfrontier : frontier (q '' D) = q '' frontier D :=
      frontier_image_of_collapsing hD hBD q hq hqs hqeq
    have hfrontierD : frontier D = range (fun x : UnitSphere =>
        L (x, ⟨1 / 2, by norm_num, by norm_num⟩)) :=
      frontier_collar_cap L hL.continuous g hg hends (a := 1 / 2) (by norm_num) (by norm_num)
    rw [← hpull, ← hj.isOpenMap.preimage_frontier_eq_frontier_preimage hj.continuous, hr,
      hfrontier, hfrontierD]
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, he⟩
      exact ⟨x, hj.injective ((hqmid x).symm.trans he)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, mem_range_self x, hqmid x⟩
  · intro x
    let u : CollarParameters := (x, ⟨1, by norm_num, by norm_num⟩)
    have hu : polarBall u = ⟨x.val, Metric.sphere_subset_closedBall x.property⟩ :=
      Subtype.ext (one_smul ℝ (x : E3))
    rw [← hu]
    apply hj.injective
    rw [hb, hf]
    change q (L (R u)) = _
    rw [show R u = _ from hRmid x, hqmid]

private theorem euclideanSphereBoundsBall : EuclideanSphereBoundsBall := by
  intro e heSmooth he heDerivative
  obtain ⟨C, hC, hOpen, hMid⟩ :=
    exists_smoothSphere_bicollar heSmooth he.injective heDerivative
  obtain ⟨L, g, hL, _, hg, hEnds, hInf, hMiddle⟩ :=
    compactify_collaredInterval C hC hOpen e hMid
  exact fill_collared_sphere L g hL hg hEnds hInf e hMiddle


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485642.main) := by
  intro hmain
  obtain ⟨boost, saddle, A, hsmooth, hpos, hperiodic, hflux⟩ := exists_torus_density
  obtain ⟨g, hharm⟩ := exists_torus_harmonic_of_density boost saddle A hsmooth hpos hperiodic hflux
  have hregular : ∃ θ, IsRegularValue twistPhase θ :=
    ⟨((1 / 2 : ℝ) : AngularCircle),
      twistPhase_isRegularValue_of_profile _ (fun z _ => twistLift_half_regular z)⟩
  obtain ⟨hs, hf, _⟩ := twistPhase_spec
  obtain ⟨θ, hθ, hmin⟩ := exists_min_regular_value twistPhase hregular
  obtain ⟨c, hc, rfl⟩ := exists_centered_angular_lift θ
  obtain ⟨x, hx⟩ := not_injective_of_innerProfile twistTime twistTubeMap_openEmbedding hf
    fiberCore_subset_twistTube twistLift_eqOn_core hc twistTime_abs_le twistTime_le_one
    (twistTime_eq_zero_of_sq (by norm_num)) twistTime_at_left twistTime_at_middle
    (twistTime_eq_zero_of_sq (by norm_num))
  exact hx (hmain Torus3 (torus_irreducible_of_schoenflies euclideanSphereBoundsBall) g twistPhase
    (no_lift_of_section twistPhase torusAxis hs) hharm _ hθ hmin x)
