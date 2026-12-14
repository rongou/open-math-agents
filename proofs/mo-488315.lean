import OMAStatements.S_mo_488315

/-
Crux. For every pair of real normed model spaces EB and EE with EE finite-dimensional,
every pair of smooth manifolds B and E over EB and EE, every smooth submersion
p : E → B, every Ehresmann connection H for p, all a < b in ℝ, every curve γ smooth
on [a,b], every c ∈ [a,b], and every e ∈ E with p e = γ c, the following hold.
There exist ε > 0 and an open neighborhood W of e such that for every
s ∈ [a,b] ∩ (c−ε,c+ε) and every y ∈ W with p y = γ s, there is a horizontal lift
of γ on [a,b] ∩ (c−ε,c+ε) with value y at s.
For every order-connected J ⊆ [a,b] containing c and every pair of horizontal
lifts f and g of γ on J with f c = e = g c, the lifts agree on a relative
neighborhood of c in J.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology NNReal
open OMA.S_mo_488315

namespace OMA

variable {EB EE : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  {B E : Type*} [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace E] [ChartedSpace EE E]
  [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EE) ∞ E]
  {p : E → B}

private structure LiftCoordinates (H : EhresmannConnection (EB := EB) (EE := EE) p)
    (e : E) where
  chart : OpenPartialHomeomorph E EE
  baseChart : OpenPartialHomeomorph B EB
  mem_source : e ∈ chart.source
  chartSmooth : ContMDiffOn 𝓘(ℝ, EE) 𝓘(ℝ, EE) ∞ chart chart.source
  invSmooth : ContMDiffOn 𝓘(ℝ, EE) 𝓘(ℝ, EE) ∞ chart.symm chart.target
  baseSmooth : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EB) ∞ baseChart baseChart.source
  mapsBase : MapsTo p chart.source baseChart.source
  linearBase : EE →L[ℝ] EB
  baseFormula : ∀ x ∈ chart.source, baseChart (p x) = linearBase (chart x)
  field : EE × EB → EE
  smoothField : ContDiffOn ℝ ∞ field (chart.target ×ˢ univ)
  fieldBase : ∀ z ∈ chart.target, ∀ u, linearBase (field (z, u)) = u
  horizontal : ∀ x ∈ chart.source, ∀ v : TangentSpace 𝓘(ℝ, EE) x,
    H.project x v = v ↔
      mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) chart x v =
        field (chart x, linearBase (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) chart x v))

private noncomputable def liftCoordinates (hp : Manifold.IsSubmersion 𝓘(ℝ, EE) 𝓘(ℝ, EB) ∞ p)
    (H : EhresmannConnection (EB := EB) (EE := EE) p) (e : E) : LiftCoordinates H e := by
  let h := hp.isSubmersionAt e
  let χ := h.domChart
  let ψ := h.codChart
  let L : EE →L[ℝ] EB := (ContinuousLinearMap.fst ℝ EB h.complement).comp h.equiv.toContinuousLinearMap
  let R : EB →L[ℝ] EE := h.equiv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ EB h.complement)
  have hLR (u : EB) : L (R u) = u := by simp [L, R]
  have hχ : ContMDiffOn 𝓘(ℝ, EE) 𝓘(ℝ, EE) ∞ χ χ.source :=
    contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
  have hχi : ContMDiffOn 𝓘(ℝ, EE) 𝓘(ℝ, EE) ∞ χ.symm χ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
  have hψ : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EB) ∞ ψ ψ.source :=
    contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  have hbase (z : EE) (hz : z ∈ χ.target) : ψ (p (χ.symm z)) = L z := by
    have hz' : z ∈ (h.domChart.extend 𝓘(ℝ, EE)).target := by
      simpa [OpenPartialHomeomorph.extend_target', mfld_simps] using hz
    simpa [χ, ψ, L, mfld_simps] using h.writtenInCharts hz'
  have hχd (x : E) (hx : x ∈ χ.source) :=
    (hχ.contMDiffAt (χ.open_source.mem_nhds hx)).mdifferentiableAt (by norm_num)
  have hχid (z : EE) (hz : z ∈ χ.target) :=
    (hχi.contMDiffAt (χ.open_target.mem_nhds hz)).mdifferentiableAt (by norm_num)
  let A (x : E) : EE →L[ℝ] EE := mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) χ x
  let C (z : EE) : EE →L[ℝ] EE := mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) χ.symm z
  have hAC (z : EE) (hz : z ∈ χ.target) (v : EE) : A (χ.symm z) (C z v) = v := by
    have he : χ ∘ χ.symm =ᶠ[𝓝 z] id :=
      Filter.mem_of_superset (χ.open_target.mem_nhds hz) fun _ hy ↦ χ.right_inv hy
    have hd := he.mfderiv_eq (I := 𝓘(ℝ, EE)) (I' := 𝓘(ℝ, EE))
    rw [mfderiv_comp _ (hχd _ (χ.map_target hz)) (hχid _ hz), mfderiv_id] at hd
    exact DFunLike.congr_fun hd v
  have hCA (x : E) (hx : x ∈ χ.source) (v : EE) : C (χ x) (A x v) = v := by
    have he : χ.symm ∘ χ =ᶠ[𝓝 x] id :=
      Filter.mem_of_superset (χ.open_source.mem_nhds hx) fun _ hy ↦ χ.left_inv hy
    have hd := he.mfderiv_eq (I := 𝓘(ℝ, EE)) (I' := 𝓘(ℝ, EE))
    rw [mfderiv_comp _ (hχid _ (χ.map_source hx)) (hχd _ hx), mfderiv_id] at hd
    exact DFunLike.congr_fun hd v
  have hkernel (z : EE) (hz : z ∈ χ.target) (v : EE) :
      L v = 0 ↔ H.project (χ.symm z) (C z v) = 0 := by
    have hx := χ.map_target hz
    have hb := h.source_subset_preimage_source hx
    have hdψ := (hψ.contMDiffAt (ψ.open_source.mem_nhds hb)).mdifferentiableAt (by norm_num)
    have hdψi := ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hb))).mdifferentiableAt (by norm_num)
    let DP : EE →L[ℝ] EB := mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EB) p (χ.symm z)
    let Dψ : EB →L[ℝ] EB := mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ (p (χ.symm z))
    have hj : Function.LeftInverse
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm (ψ (p (χ.symm z)))) Dψ := by
      have he : ψ.symm ∘ ψ =ᶠ[𝓝 (p (χ.symm z))] id :=
        Filter.mem_of_superset (ψ.open_source.mem_nhds hb) fun _ hy ↦ ψ.left_inv hy
      have hd := he.mfderiv_eq (I := 𝓘(ℝ, EB)) (I' := 𝓘(ℝ, EB))
      rw [mfderiv_comp _ hdψi hdψ, mfderiv_id] at hd
      exact fun u ↦ DFunLike.congr_fun hd u
    have he : ψ ∘ (p ∘ χ.symm) =ᶠ[𝓝 z] L :=
      Filter.mem_of_superset (χ.open_target.mem_nhds hz) fun _ hy ↦ hbase _ hy
    have hp' := hp.contMDiff.mdifferentiable (by norm_num) (χ.symm z)
    have hd := he.mfderiv_eq (I := 𝓘(ℝ, EE)) (I' := 𝓘(ℝ, EB))
    rw [mfderiv_comp z hdψ (hp'.comp _ (hχid _ hz))] at hd
    rw [mfderiv_comp z hp' (hχid _ hz), mfderiv_eq_fderiv, L.fderiv] at hd
    have hv : Dψ (DP (C z v)) = L v := DFunLike.congr_fun hd v
    have hzero : Dψ (DP (C z v)) = 0 ↔ DP (C z v) = 0 :=
      ⟨fun hv' ↦ hj.injective (hv'.trans Dψ.map_zero.symm), fun hv' ↦ by rw [hv', map_zero]⟩
    rw [← hv, hzero]
    change C z v ∈ DP.ker ↔ C z v ∈ (H.project (χ.symm z)).ker
    exact Iff.of_eq (congrArg (fun K : Submodule ℝ EE ↦ C z v ∈ K)
      (H.verticalKernel (χ.symm z)).symm)
  let W (zu : EE × EB) : EE :=
    A (χ.symm zu.1) (H.project (χ.symm zu.1) (C zu.1 (R zu.2)))
  refine
    { chart := χ, baseChart := ψ, mem_source := h.mem_domChart_source
      chartSmooth := hχ, invSmooth := hχi, baseSmooth := hψ
      mapsBase := h.source_subset_preimage_source
      linearBase := L, baseFormula := ?_, field := W, smoothField := ?_, fieldBase := ?_,
      horizontal := ?_ }
  · intro x hx
    simpa only [χ.left_inv hx] using hbase (χ x) (χ.map_source hx)
  · let P : TangentBundle 𝓘(ℝ, EE) E → TangentBundle 𝓘(ℝ, EE) E :=
      fun v ↦ ⟨v.1, H.project v.1 v.2⟩
    let R' (zu : EE × EB) : TangentBundle 𝓘(ℝ, EE) EE := ⟨zu.1, R zu.2⟩
    let A' := tangentMap 𝓘(ℝ, EE) 𝓘(ℝ, EE) χ
    let C' := tangentMap 𝓘(ℝ, EE) 𝓘(ℝ, EE) χ.symm
    have hR' : ContMDiff 𝓘(ℝ, EE × EB) (𝓘(ℝ, EE).tangent) ∞ R' := by
      intro zu
      apply Bundle.contMDiffAt_totalSpace.mpr
      exact ⟨((ContinuousLinearMap.fst ℝ EE EB).contDiff.contMDiff).contMDiffAt,
        by simpa [R', Function.comp_def] using
          (R.contDiff.comp (ContinuousLinearMap.snd ℝ EE EB).contDiff).contMDiff.contMDiffAt
            (x := zu)⟩
    have hA' : ContMDiffOn (𝓘(ℝ, EE).tangent) (𝓘(ℝ, EE).tangent) ∞ A'
        {v | v.1 ∈ χ.source} := by
      refine (hχ.contMDiffOn_tangentMapWithin (by simp) χ.open_source.uniqueMDiffOn).congr ?_
      intro v hv
      exact (tangentMapWithin_eq_tangentMap
        (χ.open_source.uniqueMDiffOn _ hv) (hχd _ hv)).symm
    have hC' : ContMDiffOn (𝓘(ℝ, EE).tangent) (𝓘(ℝ, EE).tangent) ∞ C'
        {v | v.1 ∈ χ.target} := by
      refine (hχi.contMDiffOn_tangentMapWithin (by simp) χ.open_target.uniqueMDiffOn).congr ?_
      intro v hv
      exact (tangentMapWithin_eq_tangentMap
        (χ.open_target.uniqueMDiffOn _ hv) (hχid _ hv)).symm
    have hc := hC'.comp hR'.contMDiffOn
      (show MapsTo R' (χ.target ×ˢ (univ : Set EB)) {v | v.1 ∈ χ.target} from fun _ hz ↦ hz.1)
    have hp' := H.smooth.comp_contMDiffOn hc
    have ha := hA'.comp hp'
      (show MapsTo (P ∘ C' ∘ R') (χ.target ×ˢ (univ : Set EB)) {v | v.1 ∈ χ.source} from
        fun _ hz ↦ χ.map_target hz.1)
    exact ((contMDiff_snd_tangentBundle_modelSpace EE 𝓘(ℝ, EE)).comp_contMDiffOn ha).contDiffOn
  · intro z hz u
    let x := χ.symm z
    have hx : x ∈ χ.source := χ.map_target hz
    change L (A x (H.project x (C z (R u)))) = u
    have hi := hCA x hx (H.project x (C z (R u)))
    have hj : χ x = z := χ.right_inv hz
    rw [hj] at hi
    have hv : L ((A x (H.project x (C z (R u))) : EE) - R u) = 0 :=
      (hkernel z hz _).mpr (by
        let P : EE →L[ℝ] EE := H.project x
        have hP : P (P (C z (R u))) = P (C z (R u)) := H.idempotent x _
        change C z (A x (P (C z (R u)))) = P (C z (R u)) at hi
        change P (C z (A x (P (C z (R u))) - R u)) = 0
        rw [(C z).map_sub, P.map_sub, hi, hP, sub_self])
    rw [map_sub, hLR, sub_eq_zero] at hv
    exact hv
  · intro x hx v
    change EE at v
    have hz := χ.map_source hx
    have hleft : χ.symm (χ x) = x := χ.left_inv hx
    change H.project x v = v ↔ A x v =
      A (χ.symm (χ x)) (H.project (χ.symm (χ x)) (C (χ x) (R (L (A x v)))))
    rw [hleft]
    have he := (hkernel (χ x) hz (R (L (A x v)) - (A x v : EE))).mp (by rw [map_sub, hLR, sub_self])
    rw [hleft] at he
    let P : EE →L[ℝ] EE := H.project x
    change P (C (χ x) (R (L (A x v)) - A x v)) = 0 at he
    have hCv : C (χ x) (A x v) = v := hCA x hx v
    rw [(C (χ x)).map_sub, P.map_sub, hCv, sub_eq_zero] at he
    change P v = v ↔ A x v = A x (P (C (χ x) (R (L (A x v)))))
    rw [he]
    have hinj : Function.Injective (A x) := (show Function.LeftInverse (C (χ x)) (A x) from hCA x hx).injective
    rw [hinj.eq_iff, eq_comm]

variable {H : EhresmannConnection (EB := EB) (EE := EE) p} {e : E}
  {γ : ℝ → B} {a b : ℝ} {J : Set ℝ} {η ξ : ℝ → E}

private theorem liftMono (h : IsHorizontalLift H γ J η) {K : Set ℝ} (hK : K ⊆ J) :
    IsHorizontalLift H γ K η := by
  refine ⟨h.1.mono hK, fun t ht ↦ h.2.1 t (hK ht), ?_⟩
  intro t ht
  obtain ⟨D, hD, hHD⟩ := h.2.2 t (hK ht)
  exact ⟨D, hD.mono hK, hHD⟩

private theorem liftLocality {S : Set ℝ}
    (hloc : ∀ t ∈ S, ∃ K ∈ 𝓝[S] t, t ∈ K ∧ ∃ f : ℝ → E,
      IsHorizontalLift H γ K f ∧ EqOn η f K) :
    IsHorizontalLift H γ S η := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨K, hK, hm, f, hl, he⟩ := hloc t ht
    exact ((hl.1 t hm).congr_of_mem he hm).mono_of_mem_nhdsWithin hK
  · intro t ht
    obtain ⟨K, hK, hm, f, hl, he⟩ := hloc t ht
    exact (congrArg p (he hm)).trans (hl.2.1 t hm)
  · intro t ht
    obtain ⟨K, hK, hm, f, hl, he⟩ := hloc t ht
    obtain ⟨D, hD, hHD⟩ := hl.2.2 t hm
    change ℝ →L[ℝ] EE at D
    refine ⟨D, (HasMFDerivWithinAt.congr_mono hD he (he hm) (Subset.refl _)).mono_of_mem_nhdsWithin hK, ?_⟩
    change H.project (η t) (D 1) = D 1
    rw [he hm]
    exact hHD

private theorem liftSingleton {t : ℝ} {e : E} (h : p e = γ t) :
    IsHorizontalLift H γ (Icc t t) (fun _ ↦ e) := by
  rw [Icc_self]
  refine ⟨contMDiff_const.contMDiffOn, ?_, fun _ _ ↦
    ⟨0, hasMFDerivWithinAt_const _ _ _, by simp⟩⟩
  intro u hu
  simpa [eq_of_mem_singleton hu] using h

private theorem sectionLift {U : TopologicalSpace.Opens B} {σ : U → E}
    (hσ : IsHorizontalSection H U σ) {S : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EB) ∞ γ S)
    (hU : MapsTo γ S (U : Set B)) {s : ℝ} (hs : s ∈ S) :
    ∃ f : ℝ → E, IsHorizontalLift H γ S f ∧
      ∀ t (ht : t ∈ S), f t = σ ⟨γ t, hU ht⟩ := by
  classical
  let g (t : ℝ) : U := if ht : t ∈ S then ⟨γ t, hU ht⟩ else ⟨γ s, hU hs⟩
  have hg : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EB) ∞ g S := by
    intro t ht
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff U]
    exact (hγ t ht).congr_of_mem (fun u hu ↦ by simp [g, hu]) ht
  refine ⟨σ ∘ g, ⟨hσ.1.comp_contMDiffOn hg, ?_, ?_⟩, ?_⟩
  · intro t ht
    simpa [g, ht] using hσ.2.1 (g t)
  · intro t ht
    have hd := hσ.1.mdifferentiable (by simp) (g t)
    have hgd := (hg t ht).mdifferentiableWithinAt (by simp)
    have hderiv := hd.hasMFDerivAt.comp_hasMFDerivWithinAt t hgd.hasMFDerivWithinAt
    exact ⟨_, hderiv, hσ.2.2 _ _⟩
  · intro t ht
    simp [g, ht]

private theorem liftUniqueness [T2Space E] (hJ : OrdConnected J)
    (hη : IsHorizontalLift H γ J η) (hξ : IsHorizontalLift H γ J ξ)
    (hlocal : ∀ t ∈ J, η t = ξ t → η =ᶠ[𝓝[J] t] ξ)
    {s : ℝ} (hs : s ∈ J) (he : η s = ξ s) : EqOn η ξ J := by
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ.isPreconnected
  let Q : Set J := {t | η t = ξ t}
  have hco : IsClosed Q :=
    isClosed_eq hη.1.continuousOn.restrict hξ.1.continuousOn.restrict
  have hop : IsOpen Q := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hc : Tendsto (Subtype.val : J → ℝ) (𝓝 t) (𝓝[J] t.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt, Eventually.of_forall Subtype.property⟩
    exact hc (hlocal t t.property ht)
  have h := IsClopen.eq_univ ⟨hco, hop⟩ (show Q.Nonempty from ⟨⟨s, hs⟩, he⟩)
  intro t ht
  exact show (⟨t, ht⟩ : J) ∈ Q by rw [h]; trivial

private theorem compactContinuation [T2Space E] [T2Space B] (hp : Continuous p)
    (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (e₀ : E) (he₀ : p e₀ = γ a)
    {K : Set E} (hK : IsCompact K)
    (hbound : ∀ r ∈ Icc a b, ∀ f : ℝ → E, IsHorizontalLift H γ (Icc a r) f →
      f a = e₀ → f r ∈ K)
    (hunique : ∀ S ⊆ Icc a b, OrdConnected S → ∀ f g : ℝ → E,
      IsHorizontalLift H γ S f → IsHorizontalLift H γ S g →
      ∀ s ∈ S, f s = g s → EqOn f g S)
    (hexists : ∀ c ∈ Icc a b, ∀ x : E, p x = γ c →
      ∃ ε > 0, ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
        ∀ s ∈ Icc a b ∩ Ioo (c - ε) (c + ε), ∀ y ∈ W, p y = γ s →
          ∃ f : ℝ → E, IsHorizontalLift H γ (Icc a b ∩ Ioo (c - ε) (c + ε)) f ∧ f s = y) :
    ∃ f : ℝ → E, IsHorizontalLift H γ (Icc a b) f ∧ f a = e₀ := by
  classical
  let G : Set (ℝ × E) := {z | z.1 ∈ Icc a b ∧
    ∃ f : ℝ → E, IsHorizontalLift H γ (Icc a z.1) f ∧ f a = e₀ ∧ f z.1 = z.2}
  let S := Prod.fst '' G
  have hG : G ⊆ Icc a b ×ˢ K := by
    rintro ⟨r, e⟩ ⟨hr, f, hf, hfa, hfr⟩
    exact ⟨hr, hfr ▸ hbound r hr f hf hfa⟩
  have hGne : (a, e₀) ∈ G := ⟨left_mem_Icc.mpr hab.le, _, liftSingleton he₀, rfl, rfl⟩
  have hS : S ⊆ Icc a b := fun _ ⟨z, hz, h⟩ ↦ h ▸ (hG hz).1
  have hSne : S.Nonempty := ⟨a, _, hGne, rfl⟩
  have hSb : BddAbove S := ⟨b, fun _ ht ↦ (hS ht).2⟩
  let c := sSup S
  have hc : c ∈ Icc a b := ⟨le_csSup hSb ⟨_, hGne, rfl⟩, csSup_le hSne fun _ ht ↦ (hS ht).2⟩
  have hCG : IsCompact (closure G) :=
    (isCompact_Icc.prod hK).of_isClosed_subset isClosed_closure
      (((isCompact_Icc.prod hK).isClosed.closure_subset_iff).mpr hG)
  have hcG : c ∈ Prod.fst '' closure G :=
    ((hCG.image continuous_fst).isClosed.closure_subset_iff.mpr
      (image_mono subset_closure)) (csSup_mem_closure hSne hSb)
  obtain ⟨⟨_, x⟩, hx, rfl⟩ := hcG
  have hpx : p x = γ c := by
    have htime : closure G ⊆ Icc a b ×ˢ K :=
      ((isCompact_Icc.prod hK).isClosed.closure_subset_iff).mpr hG
    have hp' : ContinuousOn (fun z : ℝ × E ↦ p z.2) (Icc a b ×ˢ K) :=
      (hp.comp continuous_snd).continuousOn
    have hγ' : ContinuousOn (fun z : ℝ × E ↦ γ z.1) (Icc a b ×ˢ K) :=
      hγ.comp continuous_fst.continuousOn fun _ ht ↦ ht.1
    let D := Icc a b ×ˢ K
    let Q : Set D := {z | p z.val.2 = γ z.val.1}
    have hQ : IsClosed Q := isClosed_eq hp'.restrict hγ'.restrict
    have hQ' : (⟨(c, x), htime hx⟩ : D) ∈ closure ((↑) ⁻¹' G : Set D) := by
      rw [closure_subtype]
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr (show G ⊆ D from hG)]
      exact hx
    have hQS : ((↑) ⁻¹' G : Set D) ⊆ Q := by
      rintro ⟨⟨t, y⟩, hty⟩ ⟨ht, f, hf, hfa, hft⟩
      change f t = y at hft
      change p y = γ t
      rw [← hft]
      exact hf.2.1 t ⟨ht.1, le_rfl⟩
    exact closure_minimal hQS hQ hQ'
  obtain ⟨ε, hε, W, hW, hxW, hlocal⟩ := hexists c hc x hpx
  let V := Ioo (c - ε) (c + ε)
  have hVc : c ∈ V := ⟨by linarith, by linarith⟩
  have hN : V ×ˢ W ∈ 𝓝 (c, x) := (isOpen_Ioo.prod hW).mem_nhds ⟨hVc, hxW⟩
  obtain ⟨⟨s, y⟩, hsy, hsG⟩ := (mem_closure_iff_nhds.mp hx) _ hN
  have hsS : s ∈ S := ⟨_, hsG, rfl⟩
  obtain ⟨hs, f, hf, hfa, hfs⟩ := hsG
  change f s = y at hfs
  obtain ⟨g, hg, hgs⟩ := hlocal s ⟨hs, hsy.1⟩ y hsy.2
    (by rw [← hfs]; exact hf.2.1 s ⟨hs.1, le_rfl⟩)
  have hsc : s ≤ c := le_csSup hSb hsS
  let r := min b (c + ε / 2)
  have hcr : c ≤ r := le_min hc.2 (by linarith)
  have hr : r ∈ Icc a b := ⟨hc.1.trans hcr, min_le_left _ _⟩
  have hrV : r ∈ V := ⟨by linarith, (min_le_right _ _).trans_lt (by linarith)⟩
  have hcomp : EqOn f g (Icc a s ∩ V) := by
    have hsmall : Icc a s ∩ V ⊆ Icc a b ∩ V :=
      inter_subset_inter (Icc_subset_Icc_right hs.2) (Subset.refl _)
    have hord : OrdConnected (Icc a s ∩ V) := inferInstance
    exact hunique _ (hsmall.trans inter_subset_left) hord f g
      (liftMono hf inter_subset_left) (liftMono hg hsmall)
      s ⟨⟨hs.1, le_rfl⟩, hsy.1⟩ (hfs.trans hgs.symm)
  let k := (Icc a s).piecewise f g
  have hk : IsHorizontalLift H γ (Icc a r) k := by
    apply liftLocality
    intro t ht
    by_cases hts : t < s
    · refine ⟨Icc a r ∩ Iio s, ?_, ⟨ht, hts⟩, f, ?_, ?_⟩
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts))
      · exact liftMono hf fun u hu ↦ ⟨hu.1.1, hu.2.le⟩
      · exact fun u hu ↦ piecewise_eq_of_mem _ _ _ ⟨hu.1.1, hu.2.le⟩
    · have htV : t ∈ V := (show OrdConnected V from inferInstance).out hsy.1 hrV
        ⟨le_of_not_gt hts, ht.2⟩
      refine ⟨Icc a r ∩ V, ?_, ⟨ht, htV⟩, g, ?_, ?_⟩
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htV))
      · exact liftMono hg (inter_subset_inter (Icc_subset_Icc_right hr.2) (Subset.refl _))
      · intro u hu
        by_cases hu' : u ∈ Icc a s
        · exact (piecewise_eq_of_mem _ _ _ hu').trans (hcomp ⟨hu', hu.2⟩)
        · exact piecewise_eq_of_notMem _ _ _ hu'
  have hka : k a = e₀ := (piecewise_eq_of_mem _ _ _ (left_mem_Icc.mpr hs.1)).trans hfa
  have hrS : r ∈ S := ⟨(r, k r), ⟨hr, k, hk, hka, rfl⟩, rfl⟩
  have hrc : r ≤ c := le_csSup hSb hrS
  have hcb : c = b := by
    by_contra hne
    have : c < r := lt_min (lt_of_le_of_ne hc.2 hne) (by linarith)
    exact (not_lt_of_ge hrc) this
  have hrb : r = b := (le_antisymm hrc hcr).trans hcb
  exact ⟨k, hrb ▸ hk, hka⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem fieldBounds {f : ℝ → X → X} {l r : ℝ} (hlr : l < r)
    {V : Set X} (hV : IsOpen V) {x : X} (hx : x ∈ V)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Icc l r ×ˢ V)) :
    ∃ (ρ M K : ℝ≥0), 0 < ρ ∧ closedBall x ρ ⊆ V ∧
      (∀ t ∈ Icc l r, LipschitzOnWith K (f t) (closedBall x ρ)) ∧
      (∀ t ∈ Icc l r, ∀ y ∈ closedBall x ρ, ‖f t y‖ ≤ M) := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  let ρ : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hρ : 0 < ρ := by exact_mod_cast half_pos hε
  have hsub : closedBall x ρ ⊆ V :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεV
  let S := Icc l r ×ˢ V
  let D := fderivWithin ℝ (uncurry f) S
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hlr).prod hV.uniqueDiffOn
  have hT : IsCompact (Icc l r ×ˢ closedBall x ρ) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hTS : Icc l r ×ˢ closedBall x ρ ⊆ S := fun _ h ↦ ⟨h.1, hsub h.2⟩
  have hD : ContinuousOn D S := hf.continuousOn_fderivWithin hS (by simp)
  obtain ⟨k, hk⟩ := hT.bddAbove_image ((hD.mono hTS).norm)
  obtain ⟨m, hm⟩ := hT.bddAbove_image ((hf.continuousOn.mono hTS).norm)
  let K : ℝ≥0 := ⟨max k 0, le_max_right _ _⟩
  let M : ℝ≥0 := ⟨max m 0, le_max_right _ _⟩
  refine ⟨ρ, M, K, hρ, hsub, ?_, fun t ht y hy ↦ (hm ⟨(t, y), ⟨ht, hy⟩, rfl⟩).trans (le_max_left _ _)⟩
  intro t ht
  let A := ContinuousLinearMap.inr ℝ ℝ X
  have hA (y : X) : HasFDerivAt (fun z : X ↦ (t, z)) A y := by
    have he : (fun z : X ↦ (t, z)) = fun z ↦ (t, (0 : X)) + A z := by
      funext z
      change (t, z) = (t, (0 : X)) + (0, z)
      simp
    rw [he]
    exact A.hasFDerivAt.const_add _
  have hmaps : MapsTo (fun z : X ↦ (t, z)) (closedBall x ρ) S :=
    fun _ hz ↦ ⟨ht, hsub hz⟩
  refine (convex_closedBall x (ρ : ℝ)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := fun y ↦ (D (t, y)).comp A) ?_ ?_
  · intro y hy
    exact ((hf.differentiableOn (by simp) _ (hmaps hy)).hasFDerivWithinAt).comp y
      (hA y).hasFDerivWithinAt hmaps
  · intro y hy
    change ‖(D (t, y)).comp A‖ ≤ (K : ℝ)
    calc
      _ ≤ ‖D (t, y)‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖D (t, y)‖ := mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ℝ ℝ X)
      _ ≤ k := hk ⟨(t, y), ⟨ht, hy⟩, rfl⟩
      _ ≤ _ := le_max_left _ _

private theorem picardWithRange {f : ℝ → X → X} {l r : ℝ} {s : Icc l r}
    {x y : X} {ρ δ M K : ℝ≥0} (hf : IsPicardLindelof f s x ρ δ M K)
    (hy : y ∈ closedBall x δ) :
    ∃ z : ℝ → X, z s = y ∧ MapsTo z (Icc l r) (closedBall x ρ) ∧
      ∀ t ∈ Icc l r, HasDerivWithinAt z (f t (z t)) (Icc l r) t := by
  obtain ⟨z, hz⟩ := ODE.FunSpace.exists_isFixedPt_next hf hy
  refine ⟨z.compProj, ?_, fun _ ht ↦ z.compProj_mem_closedBall hf.mul_max_le, ?_⟩
  · rw [ODE.FunSpace.compProj_val, ← hz, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc s.2 hf.continuousOn_uncurry
      z.continuous_compProj.continuousOn (fun _ ht' ↦ z.compProj_mem_closedBall hf.mul_max_le)
      y ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hz]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]


private noncomputable def liftVelocity (C : LiftCoordinates H e) (γ : ℝ → B) (T : Set ℝ)
    (t : ℝ) (z : EE) : EE :=
  C.field (z, derivWithin (C.baseChart ∘ γ) T t)

private theorem liftToODE (C : LiftCoordinates H e) {T J : Set ℝ} {γ : ℝ → B} {f : ℝ → E}
    (hβ : DifferentiableOn ℝ (C.baseChart ∘ γ) T) (hJT : J ⊆ T)
    (hJ : UniqueDiffOn ℝ J)
    (hf : IsHorizontalLift H γ J f) (hmap : MapsTo f J C.chart.source) :
    ∀ t ∈ J, HasDerivWithinAt (C.chart ∘ f)
      (liftVelocity C γ T t (C.chart (f t))) J t := by
  intro t ht
  obtain ⟨D, hD, hhor⟩ := hf.2.2 t ht
  have hχd := (C.chartSmooth.contMDiffAt
    (C.chart.open_source.mem_nhds (hmap ht))).mdifferentiableAt (by simp)
  change ℝ →L[ℝ] EE at D
  let A : EE →L[ℝ] EE := mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) C.chart (f t)
  let v : EE := A (D 1)
  have hd : HasDerivWithinAt (C.chart ∘ f) v J t := by
    have hh := hχd.hasMFDerivAt.comp_hasMFDerivWithinAt t hD
    rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at hh
    change HasFDerivWithinAt (C.chart ∘ f) (A.comp D) J t at hh
    exact hh.hasDerivWithinAt
  have hLin := C.linearBase.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hEq : EqOn (C.baseChart ∘ γ) (C.linearBase ∘ (C.chart ∘ f)) J := by
    intro u hu
    change C.baseChart (γ u) = C.linearBase (C.chart (f u))
    rw [← hf.2.1 u hu]
    exact C.baseFormula _ (hmap hu)
  have hv : C.linearBase v = derivWithin (C.baseChart ∘ γ) T t := by
    rw [← (hLin.congr_of_mem hEq ht).derivWithin (hJ t ht),
      ← ((hβ t (hJT ht)).hasDerivWithinAt.mono hJT).derivWithin (hJ t ht)]
  have hW : v = C.field (C.chart (f t), C.linearBase v) :=
    (C.horizontal (f t) (hmap ht) (D 1)).mp hhor
  rw [hv] at hW
  change HasDerivWithinAt (C.chart ∘ f) (C.field (C.chart (f t), derivWithin (C.baseChart ∘ γ) T t)) J t
  rwa [← hW]

private theorem odeToLift (C : LiftCoordinates H e) {l r : ℝ} {T : Set ℝ} (hlr : l < r) {γ : ℝ → B}
    {z : ℝ → EE} {s : ℝ} (hs : s ∈ Icc l r)
    (hβ : DifferentiableOn ℝ (C.baseChart ∘ γ) T) (hST : Icc l r ⊆ T)
    (hbase : MapsTo γ (Icc l r) C.baseChart.source)
    (hz₀ : C.linearBase (z s) = C.baseChart (γ s))
    (hz : MapsTo z (Icc l r) C.chart.target)
    (hm : ContDiffOn ℝ ∞ z (Icc l r))
    (hd : ∀ t ∈ Icc l r, HasDerivWithinAt z (liftVelocity C γ T t (z t)) (Icc l r) t) :
    IsHorizontalLift H γ (Icc l r) (C.chart.symm ∘ z) := by
  have hu := uniqueDiffOn_Icc hlr
  have hLin (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivWithinAt (C.linearBase ∘ z) (derivWithin (C.baseChart ∘ γ) T t)
        (Icc l r) t := by
    have h := C.linearBase.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
    simpa only [liftVelocity, C.fieldBase _ (hz ht)] using h
  have hlin : EqOn (C.linearBase ∘ z) (C.baseChart ∘ γ) (Icc l r) :=
    (convex_Icc l r).eqOn_of_fderivWithin_eq
      (fun t ht ↦ (hLin t ht).differentiableWithinAt) (hβ.mono hST) hu
      (fun t ht ↦ ((hLin t ht).hasFDerivWithinAt.fderivWithin (hu t ht)).trans
        (((hβ t (hST ht)).hasDerivWithinAt.mono hST).hasFDerivWithinAt.fderivWithin (hu t ht)).symm) hs hz₀
  refine ⟨C.invSmooth.comp hm.contMDiffOn hz, ?_, ?_⟩
  · intro t ht
    have hzt := hz ht
    have hsrc := C.chart.map_target hzt
    refine C.baseChart.injOn (C.mapsBase hsrc) (hbase ht) ?_
    rw [C.baseFormula _ hsrc, C.chart.right_inv hzt]
    exact hlin ht
  · intro t ht
    have hzt := hz ht
    have hχid := (C.invSmooth.contMDiffAt
      (C.chart.open_target.mem_nhds hzt)).mdifferentiableAt (by simp)
    have hχd := (C.chartSmooth.contMDiffAt
      (C.chart.open_source.mem_nhds (C.chart.map_target hzt))).mdifferentiableAt (by simp)
    let M := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (liftVelocity C γ T t (z t))
    have hMz : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, EE) z (Icc l r) t M :=
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt).mpr (hd t ht).hasFDerivWithinAt
    have hD := hχid.hasMFDerivAt.comp_hasMFDerivWithinAt t hMz
    refine ⟨_, hD, (C.horizontal _ (C.chart.map_target hzt) _).mpr ?_⟩
    have hcomp := hχd.hasMFDerivAt.comp_hasMFDerivWithinAt t hD
    rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at hcomp
    have hc : EqOn z (C.chart ∘ (C.chart.symm ∘ z)) (Icc l r) :=
      fun u hu' ↦ (C.chart.right_inv (hz hu')).symm
    let A : EE →L[ℝ] EE := mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) C.chart (C.chart.symm (z t))
    let Ainv : EE →L[ℝ] EE := mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) C.chart.symm (z t)
    change HasFDerivWithinAt (C.chart ∘ (C.chart.symm ∘ z)) (A.comp (Ainv.comp M)) (Icc l r) t at hcomp
    have hder := (hcomp.hasDerivWithinAt.congr_of_mem hc ht).derivWithin (hu t ht)
    rw [(hd t ht).derivWithin (hu t ht)] at hder
    change mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) C.chart (C.chart.symm (z t))
        (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) C.chart.symm (z t) (M 1)) =
      C.field (C.chart (C.chart.symm (z t)), C.linearBase
        (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) C.chart (C.chart.symm (z t))
          (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) C.chart.symm (z t) (M 1))))
    change liftVelocity C γ T t (z t) =
      mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) C.chart (C.chart.symm (z t))
        (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) C.chart.symm (z t) (M 1)) at hder
    rw [← hder, C.chart.right_inv hzt]
    exact congrArg (fun u ↦ C.field (z t, u)) (C.fieldBase _ hzt _).symm



private theorem localTimeBox (C : LiftCoordinates H e) {a b c : ℝ} {γ : ℝ → B}
    (hab : a < b) (hc : c ∈ Icc a b) (hpc : p e = γ c)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EB) ∞ γ (Icc a b)) :
    ∃ d > 0, let l := max a (c - d); let r := min b (c + d)
      l < r ∧
      MapsTo γ (Icc l r) C.baseChart.source ∧
      ContDiffOn ℝ ∞ (C.baseChart ∘ γ) (Icc l r) := by
  have hsrc : γ c ∈ C.baseChart.source := hpc ▸ C.mapsBase C.mem_source
  have hn := hγ.continuousOn c hc (C.baseChart.open_source.mem_nhds hsrc)
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  let d := ε / 2
  have hd : 0 < d := half_pos hε
  have hlr : max a (c - d) < min b (c + d) :=
    max_lt (lt_min hab (by linarith [hc.1])) (lt_min (by linarith [hc.2]) (by linarith))
  have hT : Icc (max a (c - d)) (min b (c + d)) ⊆ Icc a b :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hm : MapsTo γ (Icc (max a (c - d)) (min b (c + d))) C.baseChart.source := by
    intro t ht
    have ht' : t ∈ ball c ε := by
      rw [Real.ball_eq_Ioo]
      have hl := (le_max_right a (c - d)).trans ht.1
      have hr := ht.2.trans (min_le_right b (c + d))
      exact ⟨by dsimp [d] at hl; linarith, by dsimp [d] at hr; linarith⟩
    exact hsub ⟨hεU ht', hT ht⟩
  exact ⟨d, hd, hlr, hm, (C.baseSmooth.comp (hγ.mono hT) hm).contDiffOn⟩

private theorem fieldSmooth (C : LiftCoordinates H e) {l r : ℝ} {γ : ℝ → B}
    (hlr : l < r) (hβ : ContDiffOn ℝ ∞ (C.baseChart ∘ γ) (Icc l r)) :
    ContDiffOn ℝ ∞ (uncurry (liftVelocity C γ (Icc l r))) (Icc l r ×ˢ C.chart.target) := by
  have hv : ContDiffOn ℝ ∞ (derivWithin (C.baseChart ∘ γ) (Icc l r)) (Icc l r) :=
    hβ.derivWithin (uniqueDiffOn_Icc hlr) (by simp)
  have ht : MapsTo Prod.fst (Icc l r ×ˢ C.chart.target) (Icc l r) := fun _ h ↦ h.1
  have hpair := (contDiff_snd.contDiffOn (s := Icc l r ×ˢ C.chart.target)).prodMk
    (hv.comp contDiff_fst.contDiffOn ht)
  exact C.smoothField.comp hpair (fun _ ht' ↦ ⟨ht'.2, mem_univ _⟩)

private theorem localLiftData [FiniteDimensional ℝ EE]
    (hp : Manifold.IsSubmersion 𝓘(ℝ, EE) 𝓘(ℝ, EB) ∞ p)
    {a b c : ℝ} {γ : ℝ → B} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EB) ∞ γ (Icc a b))
    (hc : c ∈ Icc a b) (e : E) (he : p e = γ c) :
    (∃ ε > 0, ∃ W : Set E, IsOpen W ∧ e ∈ W ∧
      ∀ s ∈ Icc a b ∩ Ioo (c - ε) (c + ε), ∀ y ∈ W, p y = γ s →
        ∃ f : ℝ → E, IsHorizontalLift H γ (Icc a b ∩ Ioo (c - ε) (c + ε)) f ∧ f s = y) ∧
    (∀ J ⊆ Icc a b, OrdConnected J → c ∈ J → ∀ f g : ℝ → E,
      IsHorizontalLift H γ J f → IsHorizontalLift H γ J g →
      f c = e → g c = e → f =ᶠ[𝓝[J] c] g) := by
  let C := liftCoordinates hp H e
  obtain ⟨d, hd, hT, hsrc, hβ⟩ := localTimeBox C hab hc he hγ
  let l := max a (c - d)
  let r := min b (c + d)
  let T := Icc l r
  change l < r at hT
  change MapsTo γ T C.baseChart.source at hsrc
  change ContDiffOn ℝ ∞ (C.baseChart ∘ γ) T at hβ
  let x₀ := C.chart e
  let F := liftVelocity C γ T
  have hF : ContDiffOn ℝ ∞ (uncurry F) (T ×ˢ C.chart.target) := fieldSmooth C hT hβ
  obtain ⟨ρ, M, K, hρ, hρV, hK, hM⟩ :=
    fieldBounds hT C.chart.open_target (C.chart.map_source C.mem_source) hF
  let W := C.chart.source ∩ C.chart ⁻¹' ball x₀ ((ρ : ℝ) / 2)
  have hW : IsOpen W :=
    C.chart.continuousOn.isOpen_inter_preimage C.chart.open_source isOpen_ball
  have heW : e ∈ W := ⟨C.mem_source, mem_ball_self (by positivity)⟩
  have hsub (δ : ℝ) (hδ : δ ≤ d) :
      Icc (max a (c - δ)) (min b (c + δ)) ⊆ T :=
    Icc_subset_Icc (max_le_max_left _ (by linarith)) (min_le_min_left _ (by linarith))
  have hβ' : DifferentiableOn ℝ (C.baseChart ∘ γ) T := hβ.differentiableOn (by simp)
  constructor
  · let δ := min d ((ρ : ℝ) / (4 * ((M : ℝ) + 1)))
    have hδ : 0 < δ := lt_min hd (by positivity)
    have hδd : δ ≤ d := min_le_left _ _
    let l' := max a (c - δ)
    let r' := min b (c + δ)
    let T' := Icc l' r'
    have hT' : l' < r' :=
      max_lt (lt_min hab (by linarith [hc.1])) (lt_min (by linarith [hc.2]) (by linarith))
    have hT'T : T' ⊆ T := hsub δ hδd
    have hI : Icc a b ∩ Ioo (c - δ) (c + δ) ⊆ T' :=
      fun _ ht ↦ ⟨max_le ht.1.1 ht.2.1.le, le_min ht.1.2 ht.2.2.le⟩
    refine ⟨δ, hδ, W, hW, heW, ?_⟩
    intro s hs y hy hyγ
    let s' : T' := ⟨s, hI hs⟩
    have hy' : C.chart y ∈ closedBall x₀ ((ρ / 2 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_div, NNReal.coe_ofNat]
      exact ball_subset_closedBall hy.2
    have hPL : IsPicardLindelof F s' x₀ ρ (ρ / 2) M K := by
      refine ⟨fun t ht ↦ hK t (hT'T ht), ?_, fun t ht ↦ hM t (hT'T ht), ?_⟩
      · intro z hz
        exact hF.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn (fun _ ht ↦ ⟨hT'T ht, hρV hz⟩)
      · change (M : ℝ) * max (r' - s) (s - l') ≤ (ρ : ℝ) - ((ρ / 2 : ℝ≥0) : ℝ)
        rw [NNReal.coe_div, NNReal.coe_ofNat]
        have hls : c - δ ≤ s := hs.2.1.le
        have hsr : s ≤ c + δ := hs.2.2.le
        have hl' : c - δ ≤ l' := le_max_right _ _
        have hr' : r' ≤ c + δ := min_le_right _ _
        have hmax : max (r' - s) (s - l') ≤ 2 * δ := max_le (by linarith) (by linarith)
        have hbnd : δ ≤ (ρ : ℝ) / (4 * ((M : ℝ) + 1)) := min_le_right _ _
        have hbnd' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((M : ℝ) + 1))).mp hbnd
        calc
          _ ≤ (M : ℝ) * (2 * δ) := mul_le_mul_of_nonneg_left hmax M.coe_nonneg
          _ ≤ _ := by linarith
    obtain ⟨z, hzs, hz, hz'⟩ := picardWithRange hPL hy'
    have hmap : MapsTo z T' C.chart.target := fun _ ht ↦ hρV (hz ht)
    have hz₀ : C.linearBase (z s) = C.baseChart (γ s) := by
      change z s = C.chart y at hzs
      rw [hzs, ← hyγ]
      exact (C.baseFormula y hy.1).symm
    have hsm : ContDiffOn ℝ ∞ z T' :=
      ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
        (hF.mono (prod_subset_prod_left hT'T)) hz' hmap
    have hsol := odeToLift C hT' (hI hs) hβ' hT'T
      (fun _ ht ↦ hsrc (hT'T ht)) hz₀ hmap hsm hz'
    exact ⟨C.chart.symm ∘ z, liftMono hsol hI,
      (congrArg C.chart.symm hzs).trans (C.chart.left_inv hy.1)⟩
  · intro J hJI hJ hcJ f g hf hg hfc hgc
    have hnear (v : ℝ → E) (hv : IsHorizontalLift H γ J v) (hvc : v c = e) :
        ∀ᶠ t in 𝓝[J] c, v t ∈ W := by
      have h : W ∈ 𝓝 (v c) := hW.mem_nhds (hvc.symm ▸ heW)
      exact hv.1.continuousOn c hcJ h
    have hnt : Ioo (c - d) (c + d) ∈ 𝓝 c := Ioo_mem_nhds (by linarith) (by linarith)
    have hevent : ∀ᶠ t in 𝓝[J] c, f t ∈ W ∧ g t ∈ W ∧ t ∈ Ioo (c - d) (c + d) :=
      (hnear f hf hfc).and ((hnear g hg hgc).and (mem_nhdsWithin_of_mem_nhds hnt))
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hevent)
    have hcε : c ∈ ball c ε := mem_ball_self hε
    have hB {t : ℝ} (ht : t ∈ J ∩ ball c ε) :
        f t ∈ W ∧ g t ∈ W ∧ t ∈ T := by
      have hh := hεN ht.2 ht.1
      have hi := hJI ht.1
      exact ⟨hh.1, hh.2.1, max_le hi.1 hh.2.2.1.le, le_min hi.2 hh.2.2.2.le⟩
    have hfv {t : ℝ} (ht : t ∈ J ∩ ball c ε) : C.chart (f t) ∈ closedBall x₀ ρ :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self ρ.coe_nonneg))) (hB ht).1.2
    have hgv {t : ℝ} (ht : t ∈ J ∩ ball c ε) : C.chart (g t) ∈ closedBall x₀ ρ :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self ρ.coe_nonneg))) (hB ht).2.1.2
    have hinit : C.chart (f c) = C.chart (g c) := congrArg C.chart (hfc.trans hgc.symm)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ball_mem_nhds c hε] with t ht hJt
    have hIcc {u v : ℝ} (hu : u ∈ J ∩ ball c ε) (hv : v ∈ J ∩ ball c ε) :
        Icc u v ⊆ J ∩ ball c ε := fun _ hw ↦
      ⟨hJ.out hu.1 hv.1 hw, (show OrdConnected (ball c ε) by rw [Real.ball_eq_Ioo]; infer_instance).out hu.2 hv.2 hw⟩
    have hc' : c ∈ J ∩ ball c ε := ⟨hcJ, hcε⟩
    have ht' : t ∈ J ∩ ball c ε := ⟨hJt, ht⟩
    apply C.chart.injOn (hB ht').1.1 (hB ht').2.1.1
    rcases lt_trichotomy c t with hct | rfl | htc
    · have hI := hIcc hc' ht'
      have hST : Icc c t ⊆ T := fun _ hu ↦ (hB (hI hu)).2.2
      have hf' := liftToODE C hβ' hST (uniqueDiffOn_Icc hct)
        (liftMono hf (hI.trans inter_subset_left)) (fun _ hu ↦ (hB (hI hu)).1.1)
      have hg' := liftToODE C hβ' hST (uniqueDiffOn_Icc hct)
        (liftMono hg (hI.trans inter_subset_left)) (fun _ hu ↦ (hB (hI hu)).2.1.1)
      have heq := ODE_solution_unique_of_mem_Icc_right
        (v := F) (s := fun _ ↦ closedBall x₀ ρ)
        (fun u hu ↦ hK u (hST (mem_Icc_of_Ico hu)))
        (HasDerivWithinAt.continuousOn hf')
        (fun u hu ↦ (hf' u (mem_Icc_of_Ico hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
        (fun _ hu ↦ hfv (hI (mem_Icc_of_Ico hu)))
        (HasDerivWithinAt.continuousOn hg')
        (fun u hu ↦ (hg' u (mem_Icc_of_Ico hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
        (fun _ hu ↦ hgv (hI (mem_Icc_of_Ico hu))) hinit
      exact heq ⟨hct.le, le_rfl⟩
    · exact hinit
    · have hI := hIcc ht' hc'
      have hST : Icc t c ⊆ T := fun _ hu ↦ (hB (hI hu)).2.2
      have hf' := liftToODE C hβ' hST (uniqueDiffOn_Icc htc)
        (liftMono hf (hI.trans inter_subset_left)) (fun _ hu ↦ (hB (hI hu)).1.1)
      have hg' := liftToODE C hβ' hST (uniqueDiffOn_Icc htc)
        (liftMono hg (hI.trans inter_subset_left)) (fun _ hu ↦ (hB (hI hu)).2.1.1)
      have heq := ODE_solution_unique_of_mem_Icc_left
        (v := F) (s := fun _ ↦ closedBall x₀ ρ)
        (fun u hu ↦ hK u (hST (mem_Icc_of_Ioc hu)))
        (HasDerivWithinAt.continuousOn hf')
        (fun u hu ↦ (hf' u (mem_Icc_of_Ioc hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hu))
        (fun _ hu ↦ hfv (hI (mem_Icc_of_Ioc hu)))
        (HasDerivWithinAt.continuousOn hg')
        (fun u hu ↦ (hg' u (mem_Icc_of_Ioc hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hu))
        (fun _ hu ↦ hgv (hI (mem_Icc_of_Ioc hu))) hinit
      exact heq ⟨le_rfl, htc.le⟩


end OMA

theorem OMA.solution : type_of% @OMA.S_mo_488315.main := by
  classical
  intro EB EE EF _ _ _ _ _ _ B E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    p bundle H U ι σ hσ hdisc a b γ hγ hU J hJ hJI ha η hη he
  have hab : a ≤ b := (hJI ha).2
  rcases hab.lt_or_eq with hab | hab
  · have hunique : ∀ S ⊆ Icc a b, OrdConnected S → ∀ f g : ℝ → _,
        IsHorizontalLift H γ S f → IsHorizontalLift H γ S g →
        ∀ s ∈ S, f s = g s → EqOn f g S := by
      intro S hS hord f g hf hg s hs hfg
      refine liftUniqueness hord hf hg (fun t ht hft ↦ ?_) hs hfg
      exact (localLiftData (H := H) bundle.2.1 hab hγ (hS ht) (f t) (hf.2.1 t ht)).2
        S hS hord ht f g hf hg rfl hft.symm
    let D := SectionComplement p U σ
    let K := closure (connectedComponentIn D (η a))
    have hK : IsCompact K := hdisc _ he
    have hbound : ∀ r ∈ Icc a b, ∀ f : ℝ → _, IsHorizontalLift H γ (Icc a r) f →
        f a = η a → f r ∈ K := by
      intro r hr f hf hfa
      have hS : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hr.2
      have haf : a ∈ Icc a r := left_mem_Icc.mpr hr.1
      have hfD : MapsTo f (Icc a r) D := by
        intro t ht
        refine ⟨?_, ?_⟩
        · change p (f t) ∈ (U : Set _)
          rw [hf.2.1 t ht]
          exact hU (hS ht)
        · intro hi
          obtain ⟨i, u, hu⟩ := mem_iUnion.mp hi
          obtain ⟨g, hg, hgr⟩ := sectionLift (hσ i) (hγ.mono hS) (hU.mono_left hS) haf
          have htu : (⟨γ t, hU (hS ht)⟩ : U) = u := Subtype.ext (by
            change γ t = u.val
            rw [← hf.2.1 t ht, ← hu, (hσ i).2.1])
          have hfg : f t = g t := (hu.symm.trans (congrArg (σ i) htu.symm)).trans (hgr t ht).symm
          have heq := hunique _ hS (by infer_instance) f g hf hg t ht hfg
          exact he.2 (mem_iUnion.mpr ⟨i, ⟨⟨γ a, hU (hS haf)⟩,
            (hgr a haf).symm.trans ((heq haf).symm.trans hfa)⟩⟩)
      have hi := (isPreconnected_Icc.image f hf.1.continuousOn).subset_connectedComponentIn
        (show η a ∈ f '' Icc a r from ⟨a, haf, hfa⟩) (image_subset_iff.mpr hfD)
      exact subset_closure (hi ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩)
    obtain ⟨f, hf, hfa⟩ := compactContinuation bundle.2.1.contMDiff.continuous hab hγ.continuousOn
      (η a) (hη.2.1 a ha) hK hbound hunique
      (fun c hc x hx ↦ (localLiftData (H := H) bundle.2.1 hab hγ hc x hx).1)
    exact ⟨f, hf, hunique J hJI hJ f η (liftMono hf hJI) hη a ha hfa⟩
  · subst b
    refine ⟨fun _ ↦ η a, liftSingleton (hη.2.1 a ha), ?_⟩
    intro t ht
    have hta : t = a := le_antisymm (hJI ht).2 (hJI ht).1
    simp [hta]
