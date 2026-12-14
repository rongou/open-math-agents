import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1
import Mathlib

/-!
Reduce Moise's PL structure theorem for compact connected topological 3-manifolds
(`R1.H3.R2.H1.R1.H1.R1.H1`) into three classical components:
* `H1`: 3D open injective PL approximation (Moise 35.2 core) — every homeomorphism between
  second-countable PL 3-manifolds can be arbitrarily closely approximated by a continuous
  injective piecewise-linear map;
* `H2`: Brouwer's invariance of domain in dimension 3 — every continuous injective map on an
  open subset of `ℝ³` has open image;
* `H3`: PL chart gluing — PL homeomorphism approximation between second-countable PL 3-manifolds
  implies every compact connected topological 3-manifold admits a global PL atlas.

In `main`, `H2` upgrades continuous injective maps between 3-manifolds to open maps, and a
`CompactExhaustion` frontier-disjointness argument (adapted from `Transition361.lean` in
`liao9yuan/differential-geometry-mathdb`, `9f65eaf9`, Apache-2.0, Copyright (c) 2026
DifferentialGeometry contributors) upgrades close continuous injective open maps to
homeomorphisms, turning `H1` into PL homeomorphism approximation for `H3`.
-/

open Set Topology
open scoped Manifold Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let isHPoly (C : Set E3) : Prop :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → E3 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
      C = {x | ∀ i, l i x ≤ c i}
  let isPA (f : E3 → E3) (s : Set E3) : Prop :=
    ∀ x ∈ s, ∃ (m : ℕ) (C : Fin m → Set E3) (A : Fin m → E3 →ᵃ[ℝ] E3),
      (∀ i, isHPoly (C i) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  let isPAAt (f : E3 → E3) (y : E3) : Prop :=
    ∃ (m : ℕ) (C : Fin m → Set E3) (A : Fin m → E3 →ᵃ[ℝ] E3),
      (∀ i, isHPoly (C i) ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝 y
  ∀ (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂]
    (a₁ : ChartedSpace E3 M₁) (a₂ : ChartedSpace E3 M₂),
    (∀ e ∈ a₁.atlas, ∀ e' ∈ a₁.atlas, isPA (e.symm.trans e') (e.symm.trans e').source) →
    (∀ e ∈ a₂.atlas, ∀ e' ∈ a₂.atlas, isPA (e.symm.trans e') (e.symm.trans e').source) →
    ∀ (h : M₁ ≃ₜ M₂) (φ : M₁ → ℝ), Continuous φ → (∀ x : M₁, 0 < φ x) →
      ∃ f : M₁ → M₂, Continuous f ∧ Function.Injective f ∧
        (∀ x : M₁, isPAAt (a₂.chartAt (f x) ∘ f ∘ (a₁.chartAt x).symm) (a₁.chartAt x x)) ∧
        ∀ x : M₁, dist (f x) (h x) < φ x

def H2 : Prop :=
  ∀ (U : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    IsOpen U → ContinuousOn f U → InjOn f U → IsOpen (f '' U)

def H3 : Prop :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let isHPoly (C : Set E3) : Prop :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → E3 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
      C = {x | ∀ i, l i x ≤ c i}
  let isPA (f : E3 → E3) (s : Set E3) : Prop :=
    ∀ x ∈ s, ∃ (m : ℕ) (C : Fin m → Set E3) (A : Fin m → E3 →ᵃ[ℝ] E3),
      (∀ i, isHPoly (C i) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  let isPAAt (f : E3 → E3) (y : E3) : Prop :=
    ∃ (m : ℕ) (C : Fin m → Set E3) (A : Fin m → E3 →ᵃ[ℝ] E3),
      (∀ i, isHPoly (C i) ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝 y
  (∀ (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
      [MetricSpace M₂] [SecondCountableTopology M₂]
      (a₁ : ChartedSpace E3 M₁) (a₂ : ChartedSpace E3 M₂),
      (∀ e ∈ a₁.atlas, ∀ e' ∈ a₁.atlas, isPA (e.symm.trans e') (e.symm.trans e').source) →
      (∀ e ∈ a₂.atlas, ∀ e' ∈ a₂.atlas, isPA (e.symm.trans e') (e.symm.trans e').source) →
      ∀ (h : M₁ ≃ₜ M₂) (φ : M₁ → ℝ), Continuous φ → (∀ x : M₁, 0 < φ x) →
        ∃ f : M₁ ≃ₜ M₂,
          (∀ x : M₁, isPAAt (a₂.chartAt (f x) ∘ f ∘ (a₁.chartAt x).symm) (a₁.chartAt x x)) ∧
          ∀ x : M₁, dist (f x) (h x) < φ x) →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace E3 M] [ConnectedSpace M],
    ∃ a : ChartedSpace E3 M,
      ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, isPA (e.symm.trans e') (e.symm.trans e').source

section Helpers

private theorem isOpenMap_of_invarianceOfDomain (hIoD : H2)
    {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    (a₁ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁)
    (a₂ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂)
    {f : M₁ → M₂} (hf : Continuous f) (hinj : Function.Injective f) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  let e₁ := a₁.chartAt x
  let e₂ := a₂.chartAt (f x)
  have hx₁ : x ∈ e₁.source := a₁.mem_chart_source x
  have hx₂ : f x ∈ e₂.source := a₂.mem_chart_source (f x)
  let W : Set (EuclideanSpace ℝ (Fin 3)) := e₁.target ∩ e₁.symm ⁻¹' (U ∩ f ⁻¹' e₂.source)
  have hWopen : IsOpen W := e₁.isOpen_inter_preimage_symm (hU.inter (e₂.open_source.preimage hf))
  have hgcont : ContinuousOn (e₂ ∘ f ∘ e₁.symm) W := by
    have h1 : ContinuousOn (f ∘ e₁.symm) W :=
      hf.continuousOn.comp (e₁.continuousOn_symm.mono inter_subset_left) (fun _ _ => mem_univ _)
    exact e₂.continuousOn.comp h1 (fun _ hz => hz.2.2)
  have hginj : InjOn (e₂ ∘ f ∘ e₁.symm) W := fun z hz w hw hzw =>
    e₁.symm.injOn hz.1 hw.1 (hinj (e₂.injOn hz.2.2 hw.2.2 hzw))
  have himg_open : IsOpen ((e₂ ∘ f ∘ e₁.symm) '' W) := hIoD W (e₂ ∘ f ∘ e₁.symm) hWopen hgcont hginj
  let V : Set M₂ := e₂.source ∩ e₂ ⁻¹' ((e₂ ∘ f ∘ e₁.symm) '' W)
  have hVopen : IsOpen V := e₂.isOpen_inter_preimage himg_open
  have hxW : e₁ x ∈ W := by
    refine ⟨e₁.map_source hx₁, ?_, ?_⟩
    · rwa [e₁.left_inv hx₁]
    · change f (e₁.symm (e₁ x)) ∈ e₂.source
      rwa [e₁.left_inv hx₁]
  have hfxV : f x ∈ V := by
    refine ⟨hx₂, ?_⟩
    change e₂ (f x) ∈ (e₂ ∘ f ∘ e₁.symm) '' W
    exact ⟨e₁ x, hxW, by simp [e₁.left_inv hx₁]⟩
  refine Filter.mem_of_superset (hVopen.mem_nhds hfxV) ?_
  rintro y ⟨hy₂, w, hwW, hyw⟩
  have hyeq : f (e₁.symm w) = y := e₂.injOn hwW.2.2 hy₂ hyw
  exact ⟨e₁.symm w, hwW.2.1, hyeq⟩

private theorem image_frontier_of_compact {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {g : X → Y} (hg : Continuous g)
    (hinj : Function.Injective g) (hopen : IsOpenMap g) {C : Set X} (hC : IsCompact C) :
    g '' frontier C = frontier (g '' C) := by
  have hpre : g ⁻¹' frontier (g '' C) = frontier C := by
    rw [hopen.preimage_frontier_eq_frontier_preimage hg, preimage_image_eq _ hinj]
  rw [← hpre, image_preimage_eq_of_subset]
  exact (hC.image hg).isClosed.frontier_subset.trans (image_subset_range _ _)

private theorem locallyFinite_frontier_exhaustion {X : Type} [TopologicalSpace X]
    (K : CompactExhaustion X) : LocallyFinite (fun i => frontier (K (i + 1))) := by
  intro x
  obtain ⟨k, hk⟩ := K.exists_mem x
  refine ⟨interior (K (k + 1)), isOpen_interior.mem_nhds (K.subset_interior_succ k hk), ?_⟩
  apply (Set.finite_Iio (k + 1)).subset
  rintro i ⟨y, hy, hyk⟩
  change i < k + 1
  by_contra hle
  have hki : k + 1 ≤ i + 1 := by omega
  exact hy.2 (interior_mono (K.subset hki) hyk)

private theorem exists_continuous_pos_ball_subset_component {X : Type} [MetricSpace X]
    [LocallyConnectedSpace X] :
    ∃ δ : C(X, ℝ), (∀ x : X, 0 < δ x) ∧
      ∀ x : X, Metric.closedBall x (δ x) ⊆ connectedComponent x := by
  let C : ConnectedComponents X → Set X := fun c => ConnectedComponents.mk ⁻¹' {c}
  have hC : ∀ c : ConnectedComponents X, IsClopen (C c) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simpa only [C, connectedComponents_preimage_singleton] using
      (isClopen_connectedComponent (x := x))
  have hfin : LocallyFinite C := by
    intro x
    refine ⟨C (ConnectedComponents.mk x), (hC _).isOpen.mem_nhds rfl, ?_⟩
    apply (finite_singleton (ConnectedComponents.mk x)).subset
    rintro c ⟨y, hyc, hyx⟩
    exact hyc.symm.trans hyx
  obtain ⟨δ, hδpos, hδ⟩ := Metric.exists_continuous_real_forall_closedBall_subset
    (fun c => (hC c).isClosed) (fun c => (hC c).isOpen) (fun _ => Subset.rfl) hfin
  refine ⟨δ, hδpos, fun x => ?_⟩
  simpa only [C, connectedComponents_preimage_singleton] using hδ (ConnectedComponents.mk x) x rfl

private theorem surjective_of_exhaustion_frontier_disjoint {X : Type} [TopologicalSpace X]
    [T2Space X] (K : CompactExhaustion X) {g : X → X} (hg : Continuous g)
    (hinj : Function.Injective g) (hopen : IsOpenMap g)
    (hjoined : ∀ x : X, Joined x (g x))
    (hfrontier : ∀ i : ℕ, Disjoint (g '' frontier (K (i + 1))) (K i)) :
    Function.Surjective g := by
  intro y
  let p : Path y (g y) := (hjoined y).somePath
  obtain ⟨i, hi⟩ := K.exists_superset_of_isCompact (isCompact_range p.continuous)
  have hclosed : IsClosed (g '' K (i + 1)) := ((K.isCompact _).image hg).isClosed
  have hav : Disjoint (range p) (frontier (g '' K (i + 1))) := by
    rw [← image_frontier_of_compact hg hinj hopen (K.isCompact _)]
    exact (hfrontier i).symm.mono_left hi
  have hcover : range p ⊆ interior (g '' K (i + 1)) ∪ (g '' K (i + 1))ᶜ := by
    intro z hz
    by_cases hgz : z ∈ g '' K (i + 1)
    · left
      by_contra hn
      exact Set.disjoint_left.mp hav hz (hclosed.frontier_eq ▸ ⟨hgz, hn⟩)
    · exact Or.inr hgz
  have hbase : g y ∈ interior (g '' K (i + 1)) := by
    rcases hcover p.target_mem_range with hmem | hmem
    · exact hmem
    · exact False.elim (hmem ⟨y, K.subset_succ i (hi p.source_mem_range), rfl⟩)
  have hsub := (isConnected_range p.continuous).isPreconnected.subset_left_of_subset_union
    isOpen_interior hclosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover
    ⟨g y, p.target_mem_range, hbase⟩
  obtain ⟨x, _, hx⟩ := interior_subset (hsub p.source_mem_range)
  exact ⟨x, hx⟩

private theorem exists_continuous_pos_surjective_of_dist_lt {X : Type} [MetricSpace X]
    [LocallyPathConnectedSpace X] (K : CompactExhaustion X) :
    ∃ δ : C(X, ℝ), (∀ x : X, 0 < δ x) ∧
      ∀ g : X → X, Continuous g → Function.Injective g → IsOpenMap g →
        (∀ x : X, dist (g x) x < δ x) → Function.Surjective g := by
  have hdis : ∀ i : ℕ, frontier (K (i + 1)) ⊆ (K i)ᶜ := by
    intro i x hx hxi
    exact hx.2 (K.subset_interior_succ i hxi)
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.exists_continuous_real_forall_closedBall_subset
    (fun i => isClosed_frontier (s := K (i + 1)))
    (fun i => (K.isCompact i).isClosed.isOpen_compl) hdis (locallyFinite_frontier_exhaustion K)
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := exists_continuous_pos_ball_subset_component (X := X)
  refine ⟨⟨fun x => min (δ₁ x) (δ₂ x), δ₁.continuous.min δ₂.continuous⟩,
    fun x => lt_min (hδ₁pos x) (hδ₂pos x), ?_⟩
  intro g hg hinj hopen hclose
  apply surjective_of_exhaustion_frontier_disjoint K hg hinj hopen
  · intro x
    have hx := hδ₂ x (Metric.mem_closedBall.mpr ((hclose x).trans_le (min_le_right _ _)).le)
    have hcomp : connectedComponent x = connectedComponent (g x) := connectedComponent_eq hx
    exact (connectedComponent_eq_iff_joined x (g x)).mp hcomp
  · intro i
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hz
    exact hδ₁ i x hx (Metric.mem_closedBall.mpr ((hclose x).trans_le (min_le_left _ _)).le) hz

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro hApprox hIoD hGlue
  apply hGlue
  intro M₁ M₂ _ _ _ _ _ a₁ a₂ ha₁ ha₂ h φ hφ hφpos
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂ := a₂
  have : LocallyCompactSpace M₂ := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M₂
  have : LocallyPathConnectedSpace M₂ :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M₂
  obtain ⟨δ, hδpos, hδsurj⟩ :=
    exists_continuous_pos_surjective_of_dist_lt (CompactExhaustion.choice M₂)
  let ψ : M₁ → ℝ := fun x => min (φ x) (δ (h x))
  have hψcont : Continuous ψ := hφ.min (δ.continuous.comp h.continuous)
  have hψpos : ∀ x : M₁, 0 < ψ x := fun x => lt_min (hφpos x) (hδpos (h x))
  obtain ⟨f, hfcont, hfinj, hfpl, hfclose⟩ := hApprox M₁ M₂ a₁ a₂ ha₁ ha₂ h ψ hψcont hψpos
  have hfopen : IsOpenMap f := isOpenMap_of_invarianceOfDomain hIoD a₁ a₂ hfcont hfinj
  have hgsurj : Function.Surjective (f ∘ h.symm) := by
    apply hδsurj (f ∘ h.symm) (hfcont.comp h.symm.continuous) (hfinj.comp h.symm.injective)
      (hfopen.comp h.symm.isOpenMap)
    intro y
    have hlt := (hfclose (h.symm y)).trans_le (min_le_right _ _)
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hlt
  have hfsurj : Function.Surjective f := fun y => by
    obtain ⟨z, hz⟩ := hgsurj y
    exact ⟨h.symm z, hz⟩
  let g : M₁ ≃ₜ M₂ := (Equiv.ofBijective f ⟨hfinj, hfsurj⟩).toHomeomorphOfContinuousOpen
    hfcont hfopen
  exact ⟨g, hfpl, fun x => (hfclose x).trans_le (min_le_left _ _)⟩

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1
