import OMAStatements.S_mo_417225

open scoped ContDiff Manifold Topology
open Manifold Topology Bundle OMA.S_mo_417225

noncomputable section

namespace OMA.Counterexample417225

section

variable {E F N M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace E N] [Unique N]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

private lemma smoothPoint [Unique E] [IsManifold 𝓘(ℝ, E) ∞ N] (m : M) (hm : chartAt F m m = 0) :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun _ : N => m) := by
  constructor
  · have hi : IsImmersionOfComplement F 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun _ : N => m) := by
      intro x
      refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_const.continuousAt
        (ContinuousLinearEquiv.uniqueProd ℝ F E) (chartAt E x) (chartAt F m)
        (mem_chart_source E x) (mem_chart_source F m)
        (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas m) ?_
      intro y hy
      simpa [Function.comp_def, OpenPartialHomeomorph.extend_coe] using hm
    exact hi.isImmersion
  · exact ⟨IsInducing.of_subsingleton _, fun _ _ _ => Subsingleton.elim _ _⟩

private def fiberCoord (m : M) (x : N) :
    NormalFiber (E := E) (F := F) (fun _ : N => m) x ≃ₗ[ℝ] F :=
  Submodule.quotEquivOfEqBot _ (by rw [mfderiv_const]; simp)

private def normalCoord (m : M) :
    NormalBundle (E := E) (F := F) (fun _ : N => m) ≃ₜ F where
  toFun p := fiberCoord m p.proj p.2
  invFun v := ⟨default, (fiberCoord m (default : N)).symm v⟩
  left_inv := by
    rintro ⟨x, v⟩
    obtain rfl : x = default := Subsingleton.elim _ _
    exact congrArg (TotalSpace.mk default) ((fiberCoord m (default : N)).symm_apply_apply v)
  right_inv := fun v => (fiberCoord m (default : N)).apply_symm_apply v
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    have hc : Continuous (fun p : PullbackTangent (F := F) (fun _ : N => m) => (p.2 : F)) :=
      (FiberBundle.totalSpaceMk_isInducing F (TangentSpace 𝓘(ℝ, F)) m).continuous_iff.mpr
        (Pullback.continuous_lift F (TangentSpace 𝓘(ℝ, F)) (fun _ : N => m))
    let coord := (fun p : NormalBundle (E := E) (F := F) (fun _ : N => m) =>
      fiberCoord m p.proj p.2) ∘ normalQuotient (E := E) (F := F) (fun _ : N => m)
    have hcoord : coord = (fun p => (p.2 : F)) := by
      funext p
      exact Submodule.quotEquivOfEqBot_apply_mk (M := F) _ _ p.2
    change Continuous coord
    rw [hcoord]
    exact hc
  continuous_invFun := by
    have hc : Continuous (fun v : F =>
        (⟨default, v⟩ : PullbackTangent (F := F) (fun _ : N => m))) :=
      Pullback.continuous_totalSpaceMk F (TangentSpace 𝓘(ℝ, F))
    have hq : Continuous (normalQuotient (E := E) (F := F) (fun _ : N => m)) :=
      continuous_coinduced_rng
    convert hq.comp hc using 2
    rename_i v
    change (⟨default, (fiberCoord m (default : N)).symm v⟩ :
      NormalBundle (E := E) (F := F) (fun _ : N => m)) = ⟨default, Submodule.Quotient.mk v⟩
    exact congrArg (TotalSpace.mk default) (Submodule.quotEquivOfEqBot_symm_apply _ _ _)

private lemma noIsotopy (a : M ≃ₜ ℝ) (b : F ≃L[ℝ] ℝ)
    (h : ∀ (n : FiberNorm (E := E) (F := F) (fun _ : N => a.symm 0))
      (e₀ e₁ : TubularEmbedding n), Isotopic e₀ e₁) : False := by
  let m := a.symm 0
  let c : NormalBundle (E := E) (F := F) (fun _ : N => m) ≃ₜ ℝ :=
    (normalCoord m).trans b.toHomeomorph
  let n : FiberNorm (E := E) (F := F) (fun _ : N => m) :=
    { fiber := fun x => (normSeminorm ℝ ℝ).comp
        (b.toLinearEquiv.toLinearMap.comp (fiberCoord m x).toLinearMap)
      separates := by
        intro x v hv
        change ‖b (fiberCoord m x v)‖ = 0 at hv
        exact (fiberCoord m x).injective (b.injective (by
          simpa only [map_zero] using norm_eq_zero.mp hv))
      continuous_norm := c.continuous.norm }
  have ho : IsOpen {p : NormalBundle (E := E) (F := F) (fun _ : N => m) | ‖c p‖ < 1} :=
    isOpen_lt c.continuous.norm continuous_const
  have he : IsOpenEmbedding (fun p : OpenDiskBundle n => c p.1) :=
    c.isOpenEmbedding.comp ho.isOpenEmbedding_subtypeVal
  have hz (x : N) : c (diskZero n x).1 = 0 := by
    change b (fiberCoord (E := E) m x 0) = 0
    simp
  let e₀ : TubularEmbedding n :=
    ⟨fun p => a.symm (c p.1), a.symm.isOpenEmbedding.comp he, fun x => congrArg a.symm (hz x)⟩
  let e₁ : TubularEmbedding n :=
    ⟨fun p => a.symm (-c p.1),
      a.symm.isOpenEmbedding.comp ((Homeomorph.neg ℝ).isOpenEmbedding.comp he),
      fun x => by rw [hz, neg_zero]⟩
  let p : OpenDiskBundle n := ⟨c.symm (1 / 2), by
    change ‖c (c.symm (1 / 2))‖ < 1
    rw [c.apply_symm_apply, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    norm_num⟩
  have hp : c p.1 = 1 / 2 := c.apply_symm_apply _
  obtain ⟨H, H₀, H₁, Hemb, Hzero⟩ := h n e₀ e₁
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t => a (H (t, p))
  have hf : Continuous f := a.continuous.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hf₀ : f 0 = 1 / 2 := by
    change a (H (0, p)) = _
    rw [H₀]
    exact (a.apply_symm_apply _).trans hp
  have hf₁ : f 1 = -(1 / 2) := by
    change a (H (1, p)) = _
    rw [H₁]
    exact (a.apply_symm_apply _).trans (congrArg Neg.neg hp)
  have hc : IsPreconnected (Set.range f) :=
    isPreconnected_range hf
  have h0 : (0 : ℝ) ∈ Set.range f := by
    apply hc.ordConnected.out (show f 1 ∈ Set.range f from ⟨1, rfl⟩)
      (show f 0 ∈ Set.range f from ⟨0, rfl⟩)
    rw [hf₀, hf₁]
    constructor <;> norm_num
  obtain ⟨t, ht⟩ := h0
  have hfix : H (t, p) = H (t, diskZero n default) := by
    rw [Hzero]
    apply a.injective
    exact ht.trans (a.apply_symm_apply 0).symm
  have hpeq := (Hemb t).injective hfix
  have hhalf : (1 / 2 : ℝ) = 0 :=
    hp.symm.trans ((congrArg (fun q : OpenDiskBundle n => c q.1) hpeq).trans (hz default))
  norm_num at hhalf

end

universe uE uF uN uM

private abbrev Point.{u} := ULift.{u} (Fin 0 → ℝ)
private abbrev Line.{u} := ULift.{u} ℝ

private lemma counterexample (h :
    ∀ {E : Type uE} {F : Type uF} {N : Type uN} {M : Type uM}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace M] [ChartedSpace F M]
      [IsManifold 𝓘(ℝ, F) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
      [T2Space N] [SecondCountableTopology N] [T2Space M] [SecondCountableTopology M]
      [IsManifold 𝓘(ℝ, E) ∞ N] (i : N → M),
      IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ i →
      ∀ (n : FiberNorm (E := E) (F := F) i) (e₀ e₁ : TubularEmbedding n), Isotopic e₀ e₁) :
    False := by
  let eN : Point.{uN} ≃ₜ Point.{uE} := Homeomorph.ulift.trans Homeomorph.ulift.symm
  let eM : Line.{uM} ≃ₜ Line.{uF} := Homeomorph.ulift.trans Homeomorph.ulift.symm
  let : ChartedSpace Point.{uE} Point.{uN} := eN.isOpenEmbedding.singletonChartedSpace
  let : ChartedSpace Line.{uF} Line.{uM} := eM.isOpenEmbedding.singletonChartedSpace
  let : IsManifold 𝓘(ℝ, Point.{uE}) ∞ Point.{uN} := eN.isOpenEmbedding.isManifold_singleton
  let : IsManifold 𝓘(ℝ, Line.{uF}) ∞ Line.{uM} := eM.isOpenEmbedding.isManifold_singleton
  let a : Line.{uM} ≃ₜ ℝ := Homeomorph.ulift
  let b : Line.{uF} ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
  have hm : chartAt Line.{uF} (a.symm 0) (a.symm 0) = 0 := by
    rw [eM.isOpenEmbedding.singletonChartedSpace_chartAt_eq]
    rfl
  exact noIsotopy (E := Point.{uE}) (N := Point.{uN}) a b
    (h (fun _ : Point.{uN} => a.symm 0) (smoothPoint (E := Point.{uE}) (N := Point.{uN}) _ hm))

end OMA.Counterexample417225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417225.main) :=
  OMA.Counterexample417225.counterexample
