import FormalConjectures.HilbertProblems.«5»
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Logic.Small.List
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Dimensional Reduction of `Hilbert5.hilbert_fifth_problem` (Hilbert's Fifth Problem)

We decompose Hilbert's fifth problem (`Hilbert5.hilbert_fifth_problem`, for a Hausdorff topological
group `G : Type u` modeled on `EuclideanSpace ℝ (Fin n)` in an arbitrary universe `u` with
arbitrarily many connected components) by dimension `n`:

- **Dimension `n = 0` (proved unconditionally in `main`)**: every topological group `G : Type u`
  modeled on `EuclideanSpace ℝ (Fin 0)` has `DiscreteTopology G` and hence carries a `0`-dimensional
  real-analytic `LieGroup (𝓡 0) ω G` structure directly in `Type u`.
- **Reduction to connected groups in `Type 0` (proved in `main`)**: for every `n`, the identity
  component `G₀ = Subgroup.connectedComponentOfOne G` is an open normal connected subgroup of `G`
  modeled on `EuclideanSpace ℝ (Fin n)` and satisfies `Small.{0} G₀`, so `G₀` is continuously
  isomorphic to a connected Hausdorff topological group `H : Type` modeled on `ℝ^n`.
- **Dimension `n = 1` (`H1`, Brouwer 1909 — provable special case)**: every connected Hausdorff
  topological group in `Type` modeled on `EuclideanSpace ℝ (Fin 1)` is continuously isomorphic
  either to `Multiplicative ℝ` or to `Circle`. Inside `main`, we equip `Multiplicative ℝ` with its
  `1`-dimensional real-analytic `LieGroup (𝓡 1) ω` structure, prove `1`-dimensional Cartan automatic
  analyticity unconditionally for both `Multiplicative ℝ` (via `AddMonoidHom.toRealLinearMap`) and
  `Circle` (via universal-cover lifting `IsCoveringMap.existsUnique_continuousMap_lifts` along
  `Circle.exp` together with `map_real_smul`), and glue coset-translated charts to obtain a
  `LieGroupPresentation G 1` on all of `G : Type u` without using `H2` or `H3`.
- **Dimensions `n ≥ 2` (`H2` and `H3` — complementary open remainder)**: Gleason–Montgomery–Zippin
  for connected locally Euclidean groups of dimension `n ≥ 2` (`H2`), combined with Cartan's
  automatic analyticity for continuous endomorphisms of real-analytic Lie groups of dimension
  `n ≥ 2` (`H3`), yields `LieGroupPresentation G n` for all `G : Type u` and `n ≥ 2`.
-/

-- Credit: @bigdegenenergy

open Set Topology Filter TopologicalSpace
open scoped Manifold ContDiff Pointwise Classical

noncomputable section

namespace OMA.R_Hilbert5_hilbert_fifth_problem_R2

/- ### Step 1: Dimension `n = 0` is discrete and unconditionally real-analytic -/

private lemma lieGroupPresentation_zero {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) G] :
    Nonempty (LieGroupPresentation G 0) := by
  have hdisc : DiscreteTopology (EuclideanSpace ℝ (Fin 0)) := inferInstance
  have : DiscreteTopology G :=
    @ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) G _ _ _ hdisc
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G :=
    ChartedSpace.ofDiscreteTopology (M := G) (H := EuclideanSpace ℝ (Fin 0))
  have : IsManifold (𝓡 0) ω G :=
    IsManifold.of_discreteTopology (𝕜 := ℝ) (M := G) (E := EuclideanSpace ℝ (Fin 0)) ω
  have : LieGroup (𝓡 0) ω G :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  exact ⟨{ carrier := G, equiv := ContinuousMulEquiv.refl G }⟩

/- ### Step 2: Identity component is open, normal, connected, and `Small.{0}` -/

private lemma isOpen_connectedComponent_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] :
    IsOpen (connectedComponent (1 : G)) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hmem_t : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) hmem_t
  let U : Set G := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have hU_open : IsOpen U := e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hxU : x ∈ U := ⟨mem_chart_source _ x, Metric.mem_ball_self hr⟩
  have hU_eq : U = e.symm '' Metric.ball (e x) r := by
    ext y
    constructor
    · rintro ⟨hy_s, hy_b⟩
      exact ⟨e y, hy_b, e.left_inv hy_s⟩
    · rintro ⟨z, hz_b, rfl⟩
      have hz_t : z ∈ e.target := hball hz_b
      exact ⟨e.map_target hz_t, by
        show e (e.symm z) ∈ Metric.ball (e x) r
        rw [e.right_inv hz_t]
        exact hz_b⟩
  have hU_conn : IsConnected U := by
    rw [hU_eq]
    have hb_conn : IsConnected (Metric.ball (e x) r) :=
      (convex_ball (e x) r).isConnected (Metric.nonempty_ball.mpr hr)
    exact hb_conn.image e.symm (e.continuousOn_invFun.mono hball)
  have hU_sub : U ⊆ connectedComponent (1 : G) := by
    have h1 : U ⊆ connectedComponent x :=
      hU_conn.isPreconnected.subset_connectedComponent hxU
    have h2 : connectedComponent x = connectedComponent (1 : G) :=
      (connectedComponent_eq hx).symm
    rwa [← h2]
  exact Filter.mem_of_superset (hU_open.mem_nhds hxU) hU_sub

private lemma connectedComponentOfOne_normal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    (Subgroup.connectedComponentOfOne G).Normal where
  conj_mem a ha g := by
    have hcont : Continuous (fun x : G => g * x * g⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have himg := hcont.image_connectedComponent_subset (1 : G)
    simp only [mul_one, mul_inv_cancel] at himg
    exact himg ⟨a, ha, rfl⟩

private lemma connectedSpace_connectedComponentOfOne {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
  Subtype.connectedSpace isConnected_connectedComponent

private lemma small_connectedComponentOfOne {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] :
    Small.{0} (Subgroup.connectedComponentOfOne G) := by
  let G₀ := Subgroup.connectedComponentOfOne G
  have hG₀_open : IsOpen (G₀ : Set G) := isOpen_connectedComponent_one (n := n)
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (1 : G)
  let W : Set G := e.source ∩ (G₀ : Set G)
  have hW_open : IsOpen W := e.open_source.inter hG₀_open
  have h1W : (1 : G) ∈ W := ⟨mem_chart_source _ 1, mem_connectedComponent⟩
  let V : Set G₀ := ((↑) : G₀ → G) ⁻¹' (W ∩ W⁻¹)
  have hV_open : IsOpen V :=
    (hW_open.inter hW_open.inv).preimage continuous_subtype_val
  have h1V : (1 : G₀) ∈ V := ⟨h1W, by simpa using h1W⟩
  have hV_symm : ∀ v : G₀, v ∈ V → v⁻¹ ∈ V := fun _ hv =>
    ⟨by simpa using hv.2, by simpa using hv.1⟩
  have hV_small : Small.{0} V := by
    refine small_of_injective (f := fun v : V => e (v.1 : G)) ?_
    intro v₁ v₂ heq
    exact Subtype.ext (Subtype.ext (e.injOn v₁.2.1.1 v₂.2.1.1 heq))
  let K : Subgroup G₀ := Subgroup.closure V
  have hK_open : IsOpen (K : Set G₀) := by
    rw [isOpen_iff_mem_nhds]
    intro k hk
    have hsub : (fun x : G₀ => k * x) '' V ⊆ (K : Set G₀) := by
      rintro _ ⟨v, hv, rfl⟩
      exact K.mul_mem hk (Subgroup.subset_closure hv)
    have himg_open : IsOpen ((fun x : G₀ => k * x) '' V) :=
      (Homeomorph.mulLeft k).isOpenMap V hV_open
    exact Filter.mem_of_superset (himg_open.mem_nhds ⟨1, h1V, mul_one k⟩) hsub
  have hK_closed : IsClosed (K : Set G₀) := Subgroup.isClosed_of_isOpen K hK_open
  have : ConnectedSpace G₀ := connectedSpace_connectedComponentOfOne
  have hK_top : K = ⊤ := by
    have huniv : (K : Set G₀) = Set.univ :=
      IsClopen.eq_univ ⟨hK_closed, hK_open⟩ ⟨1, K.one_mem⟩
    ext x
    simp only [Subgroup.mem_top, iff_true]
    show x ∈ (K : Set G₀)
    rw [huniv]
    trivial
  have hsurj : Function.Surjective (fun l : List V => (l.map fun v => v.1).prod) := by
    intro x
    have hxK : x ∈ K := by rw [hK_top]; trivial
    refine Subgroup.closure_induction (p := fun y _ => ∃ l : List V, (l.map fun v => v.1).prod = y)
      ?_ ?_ ?_ ?_ hxK
    · intro v hv; exact ⟨[⟨v, hv⟩], by simp⟩
    · exact ⟨[], by simp⟩
    · rintro y z _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
      exact ⟨l₁ ++ l₂, by simp⟩
    · rintro y _ ⟨l, rfl⟩
      refine ⟨(l.map fun v => ⟨v.1⁻¹, hV_symm v.1 v.2⟩).reverse, ?_⟩
      have hrev : ∀ l' : List V,
          ((l'.map fun v => (⟨v.1⁻¹, hV_symm v.1 v.2⟩ : V)).reverse.map fun v => v.1).prod =
            (l'.map fun v => v.1).prod⁻¹ := by
        intro l'
        induction l' with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
          rw [ih]
      exact hrev l
  have : Small.{0} V := hV_small
  exact small_of_surjective hsurj

/- ### Step 3: Coset-translated real-analytic Lie group structure on `G : Type u` -/

private lemma lieGroupPresentation_of_connectedComponent {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {n : ℕ}
    (hG₀_open : IsOpen ((Subgroup.connectedComponentOfOne G : Set G)))
    {L : Type} [Group L] [TopologicalSpace L] [T2Space L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [LieGroup (𝓡 n) ω L]
    (ψ : Subgroup.connectedComponentOfOne G ≃ₜ* L)
    (hEnd : ∀ α : L →* L, Continuous α → ContMDiff (𝓡 n) (𝓡 n) ω α) :
    Nonempty (LieGroupPresentation G n) := by
  let G₀ := Subgroup.connectedComponentOfOne G
  have hG₀_normal : G₀.Normal := connectedComponentOfOne_normal
  have : IsTopologicalGroup L :=
    { continuous_mul := (contMDiff_mul (I := 𝓡 n) (n := ω) (G := L)).continuous
      continuous_inv := (contMDiff_inv (𝓡 n) ω (G := L)).continuous }
  let τ : G → OpenPartialHomeomorph G L := fun g =>
    { toFun := fun x => if hx : g⁻¹ * x ∈ G₀ then ψ ⟨g⁻¹ * x, hx⟩ else 1
      invFun := fun y => g * (ψ.symm y : G)
      source := (fun x : G => g⁻¹ * x) ⁻¹' (G₀ : Set G)
      target := Set.univ
      map_source' := fun _ _ => trivial
      map_target' := fun y _ => by
        show g⁻¹ * (g * (ψ.symm y : G)) ∈ G₀
        rw [inv_mul_cancel_left]
        exact (ψ.symm y).2
      left_inv' := fun x hx => by
        have hx' : g⁻¹ * x ∈ G₀ := hx
        simp only [dif_pos hx', ContinuousMulEquiv.symm_apply_apply]
        exact mul_inv_cancel_left g x
      right_inv' := fun y _ => by
        have hm : g⁻¹ * (g * (ψ.symm y : G)) ∈ G₀ := by
          rw [inv_mul_cancel_left]; exact (ψ.symm y).2
        rw [dif_pos hm]
        have hsub : (⟨g⁻¹ * (g * (ψ.symm y : G)), hm⟩ : G₀) = ψ.symm y :=
          Subtype.ext (inv_mul_cancel_left g (ψ.symm y : G))
        rw [hsub, ContinuousMulEquiv.apply_symm_apply]
      open_source := hG₀_open.preimage (continuous_const.mul continuous_id)
      open_target := isOpen_univ
      continuousOn_toFun := by
        let φ_dom : ((fun x : G => g⁻¹ * x) ⁻¹' (G₀ : Set G)) → L :=
          fun x => ψ ⟨g⁻¹ * x.1, x.2⟩
        have hφ_cont : Continuous φ_dom :=
          ψ.continuous.comp (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)
        rw [continuousOn_iff_continuous_domRestrict]
        refine hφ_cont.congr fun x => ?_
        have hx : g⁻¹ * x.1 ∈ G₀ := x.2
        change ψ ⟨g⁻¹ * x.1, hx⟩ = if h : g⁻¹ * x.1 ∈ G₀ then ψ ⟨g⁻¹ * x.1, h⟩ else 1
        rw [dif_pos hx]
      continuousOn_invFun :=
        (continuous_const.mul (continuous_subtype_val.comp ψ.symm.continuous)).continuousOn }
  let csG : ChartedSpace (EuclideanSpace ℝ (Fin n)) G :=
    { atlas := { e | ∃ (g : G) (c : OpenPartialHomeomorph L (EuclideanSpace ℝ (Fin n))),
        c ∈ atlas (EuclideanSpace ℝ (Fin n)) L ∧ e = (τ g).trans c }
      chartAt := fun x => (τ x).trans (chartAt (EuclideanSpace ℝ (Fin n)) (1 : L))
      mem_chart_source := fun x => by
        have hm : x⁻¹ * x ∈ G₀ := by rw [inv_mul_cancel]; exact G₀.one_mem
        refine ⟨hm, ?_⟩
        show (if h : x⁻¹ * x ∈ G₀ then ψ ⟨x⁻¹ * x, h⟩ else 1) ∈
          (chartAt (EuclideanSpace ℝ (Fin n)) (1 : L)).source
        rw [dif_pos hm]
        have h1 : (⟨x⁻¹ * x, hm⟩ : G₀) = 1 := Subtype.ext (inv_mul_cancel x)
        rw [h1, map_one]
        exact mem_chart_source _ (1 : L)
      chart_mem_atlas := fun x =>
        ⟨x, chartAt (EuclideanSpace ℝ (Fin n)) (1 : L), chart_mem_atlas _ 1, rfl⟩ }
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) G := csG
  have : IsManifold (𝓡 n) ω G := by
    refine isManifold_of_contDiffOn (𝓡 n) ω G fun e₁ e₂ he₁ he₂ => ?_
    obtain ⟨g₁, c₁, hc₁, rfl⟩ := he₁
    obtain ⟨g₂, c₂, hc₂, rfl⟩ := he₂
    simp only [modelWithCornersSelf_coe, Function.comp_id, Function.id_comp,
      modelWithCornersSelf_coe_symm, Set.preimage_id, Set.range_id, Set.inter_univ]
    by_cases hne : (((τ g₁).trans c₁).symm ≫ₕ ((τ g₂).trans c₂)).source.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      have hy₀_t1 : y₀ ∈ ((τ g₁).trans c₁).target := hy₀.1
      have hx₀_s1 : ((τ g₁).trans c₁).symm y₀ ∈ ((τ g₁).trans c₁).source :=
        ((τ g₁).trans c₁).map_target hy₀_t1
      have hx₀_s2 : ((τ g₁).trans c₁).symm y₀ ∈ ((τ g₂).trans c₂).source := hy₀.2
      have h1 : g₁⁻¹ * ((τ g₁).trans c₁).symm y₀ ∈ G₀ := hx₀_s1.1
      have h2 : g₂⁻¹ * ((τ g₁).trans c₁).symm y₀ ∈ G₀ := hx₀_s2.1
      have hu : g₂⁻¹ * g₁ ∈ G₀ := by
        have heq : g₂⁻¹ * g₁ =
            (g₂⁻¹ * ((τ g₁).trans c₁).symm y₀) * (g₁⁻¹ * ((τ g₁).trans c₁).symm y₀)⁻¹ := by
          group
        rw [heq]
        exact G₀.mul_mem h2 (G₀.inv_mem h1)
      let h : L := ψ ⟨g₂⁻¹ * g₁, hu⟩
      have hmul_mdiff : ContMDiff (𝓡 n) (𝓡 n) ω (fun z : L => h * z) := contMDiff_mul_left
      let s : Set L := c₁.source ∩ (fun z : L => h * z) ⁻¹' c₂.source
      have hs_sub : s ⊆ c₁.source := Set.inter_subset_left
      have hs_maps : MapsTo (fun z : L => h * z) s c₂.source := fun _ hz => hz.2
      have hcd : ContDiffOn ℝ ω (c₂.extend (𝓡 n) ∘ (fun z : L => h * z) ∘ (c₁.extend (𝓡 n)).symm)
          (c₁.extend (𝓡 n) '' s) :=
        (contMDiffOn_iff_of_mem_maximalAtlas'
          ((contDiffGroupoid ω (𝓡 n)).subset_maximalAtlas hc₁)
          ((contDiffGroupoid ω (𝓡 n)).subset_maximalAtlas hc₂)
          hs_sub hs_maps).mp hmul_mdiff.contMDiffOn
      have hsrc_eq : (((τ g₁).trans c₁).symm ≫ₕ ((τ g₂).trans c₂)).source = c₁.extend (𝓡 n) '' s := by
        ext y
        constructor
        · intro hy
          have hy_t1 : y ∈ c₁.target := hy.1.1
          have hz_s1 : c₁.symm y ∈ c₁.source := c₁.map_target hy_t1
          have hx_s2 : g₁ * (ψ.symm (c₁.symm y) : G) ∈ ((τ g₂).trans c₂).source := hy.2
          have hhz : h * c₁.symm y ∈ c₂.source := by
            have hmem : g₂⁻¹ * (g₁ * (ψ.symm (c₁.symm y) : G)) ∈ G₀ := hx_s2.1
            have hval : τ g₂ (g₁ * (ψ.symm (c₁.symm y) : G)) = h * c₁.symm y := by
              show (if hm : g₂⁻¹ * (g₁ * (ψ.symm (c₁.symm y) : G)) ∈ G₀ then
                ψ ⟨g₂⁻¹ * (g₁ * (ψ.symm (c₁.symm y) : G)), hm⟩ else 1) = h * c₁.symm y
              rw [dif_pos hmem]
              have hprod : (⟨g₂⁻¹ * (g₁ * (ψ.symm (c₁.symm y) : G)), hmem⟩ : G₀) =
                  ⟨g₂⁻¹ * g₁, hu⟩ * ψ.symm (c₁.symm y) :=
                Subtype.ext (by simp [mul_assoc])
              rw [hprod, map_mul, ContinuousMulEquiv.apply_symm_apply]
            have hmem2 : τ g₂ (g₁ * (ψ.symm (c₁.symm y) : G)) ∈ c₂.source := hx_s2.2
            rwa [hval] at hmem2
          refine ⟨c₁.symm y, ⟨hz_s1, hhz⟩, ?_⟩
          simpa using c₁.right_inv hy_t1
        · rintro ⟨z, ⟨hz_s1, hhz⟩, rfl⟩
          have hy_t1 : c₁ z ∈ c₁.target := c₁.map_source hz_s1
          have hinv : c₁.symm (c₁ z) = z := c₁.left_inv hz_s1
          have hmem : g₂⁻¹ * (g₁ * (ψ.symm z : G)) ∈ G₀ := by
            rw [← mul_assoc]; exact G₀.mul_mem hu (ψ.symm z).2
          have hval : τ g₂ (g₁ * (ψ.symm z : G)) = h * z := by
            show (if hm : g₂⁻¹ * (g₁ * (ψ.symm z : G)) ∈ G₀ then
              ψ ⟨g₂⁻¹ * (g₁ * (ψ.symm z : G)), hm⟩ else 1) = h * z
            rw [dif_pos hmem]
            have hprod : (⟨g₂⁻¹ * (g₁ * (ψ.symm z : G)), hmem⟩ : G₀) =
                ⟨g₂⁻¹ * g₁, hu⟩ * ψ.symm z :=
              Subtype.ext (by simp [mul_assoc])
            rw [hprod, map_mul, ContinuousMulEquiv.apply_symm_apply]
          refine ⟨⟨hy_t1, trivial⟩, ?_⟩
          show g₁ * (ψ.symm (c₁.symm (c₁ z)) : G) ∈ ((τ g₂).trans c₂).source
          rw [hinv]
          exact ⟨hmem, by show τ g₂ (g₁ * (ψ.symm z : G)) ∈ c₂.source; rwa [hval]⟩
      rw [hsrc_eq]
      refine hcd.congr fun y hy => ?_
      obtain ⟨z, ⟨hz_s1, _⟩, rfl⟩ := hy
      have hinv : c₁.symm (c₁ z) = z := c₁.left_inv hz_s1
      have hmem : g₂⁻¹ * (g₁ * (ψ.symm z : G)) ∈ G₀ := by
        rw [← mul_assoc]; exact G₀.mul_mem hu (ψ.symm z).2
      have hval : τ g₂ (g₁ * (ψ.symm z : G)) = h * z := by
        show (if hm : g₂⁻¹ * (g₁ * (ψ.symm z : G)) ∈ G₀ then
          ψ ⟨g₂⁻¹ * (g₁ * (ψ.symm z : G)), hm⟩ else 1) = h * z
        rw [dif_pos hmem]
        have hprod : (⟨g₂⁻¹ * (g₁ * (ψ.symm z : G)), hmem⟩ : G₀) =
            ⟨g₂⁻¹ * g₁, hu⟩ * ψ.symm z :=
          Subtype.ext (by simp [mul_assoc])
        rw [hprod, map_mul, ContinuousMulEquiv.apply_symm_apply]
      show c₂ (τ g₂ (g₁ * (ψ.symm (c₁.symm (c₁ z)) : G))) = c₂ (h * c₁.symm (c₁ z))
      rw [hinv, hval]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact contDiffOn_empty
  have hconj_mdiff : ∀ g : G,
      let α : L →* L :=
        { toFun := fun z => ψ ⟨g⁻¹ * (ψ.symm z : G) * g, by
            have := hG₀_normal.conj_mem (ψ.symm z : G) (ψ.symm z).2 g⁻¹
            simpa [inv_inv] using this⟩
          map_one' := by simp
          map_mul' := fun z₁ z₂ => by
            rw [← map_mul]; congr 1; apply Subtype.ext; simp [mul_assoc] }
      ContMDiff (𝓡 n) (𝓡 n) ω α := by
    intro g α
    refine hEnd α (ψ.continuous.comp (Continuous.subtype_mk ?_ _))
    exact (continuous_const.mul (continuous_subtype_val.comp ψ.symm.continuous)).mul continuous_const
  have : LieGroup (𝓡 n) ω G := by
    let c₀ := chartAt (EuclideanSpace ℝ (Fin n)) (1 : L)
    have hchart_self : ∀ g : G, chartAt (EuclideanSpace ℝ (Fin n)) g g = c₀ 1 := by
      intro g
      change c₀ (τ g g) = c₀ 1
      have hm : g⁻¹ * g ∈ G₀ := by rw [inv_mul_cancel]; exact G₀.one_mem
      have hτ : τ g g = 1 := by
        show (if h : g⁻¹ * g ∈ G₀ then ψ ⟨g⁻¹ * g, h⟩ else 1) = 1
        rw [dif_pos hm]
        have : (⟨g⁻¹ * g, hm⟩ : G₀) = 1 := Subtype.ext (inv_mul_cancel g)
        rw [this, map_one]
      rw [hτ]
    have hmulG : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ω (fun p : G × G => p.1 * p.2) := by
      intro ⟨g₁, g₂⟩
      rw [contMDiffAt_iff]
      refine ⟨continuous_mul.continuousAt, ?_⟩
      let α : L →* L :=
        { toFun := fun z => ψ ⟨g₂⁻¹ * (ψ.symm z : G) * g₂, by
            have := hG₀_normal.conj_mem (ψ.symm z : G) (ψ.symm z).2 g₂⁻¹
            simpa [inv_inv] using this⟩
          map_one' := by simp
          map_mul' := fun z₁ z₂ => by
            rw [← map_mul]; congr 1; apply Subtype.ext; simp [mul_assoc] }
      have hα_mdiff : ContMDiff (𝓡 n) (𝓡 n) ω α := hconj_mdiff g₂
      let F : L × L → L := fun p => α p.1 * p.2
      have hF_mdiff : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ω F :=
        (hα_mdiff.comp contMDiff_fst).mul contMDiff_snd
      have hF_at := (contMDiffAt_iff.mp (hF_mdiff (1, 1))).2
      have hchart_at1 : extChartAt ((𝓡 n).prod (𝓡 n)) (g₁, g₂) (g₁, g₂) =
          extChartAt ((𝓡 n).prod (𝓡 n)) ((1 : L), (1 : L)) (1, 1) := by
        simp [extChartAt, hchart_self g₁, hchart_self g₂, c₀]
      rw [hchart_at1]
      have hF1 : F (1, 1) = 1 := by simp [F]
      rw [hF1] at hF_at
      have hfun : (extChartAt (𝓡 n) ((g₁, g₂).1 * (g₁, g₂).2) ∘ (fun p : G × G => p.1 * p.2) ∘
          (extChartAt ((𝓡 n).prod (𝓡 n)) (g₁, g₂)).symm) =
          (extChartAt (𝓡 n) (1 : L) ∘ F ∘ (extChartAt ((𝓡 n).prod (𝓡 n)) ((1 : L), (1 : L))).symm) := by
        funext ⟨y₁, y₂⟩
        show c₀ (τ (g₁ * g₂) ((g₁ * (ψ.symm (c₀.symm y₁) : G)) * (g₂ * (ψ.symm (c₀.symm y₂) : G)))) =
          c₀ (α (c₀.symm y₁) * c₀.symm y₂)
        congr 1
        have hconj_mem : g₂⁻¹ * (ψ.symm (c₀.symm y₁) : G) * g₂ ∈ G₀ := by
          have := hG₀_normal.conj_mem (ψ.symm (c₀.symm y₁) : G) (ψ.symm (c₀.symm y₁)).2 g₂⁻¹
          simpa [inv_inv] using this
        have hprod_eq : (g₁ * g₂)⁻¹ *
            ((g₁ * (ψ.symm (c₀.symm y₁) : G)) * (g₂ * (ψ.symm (c₀.symm y₂) : G))) =
            (g₂⁻¹ * (ψ.symm (c₀.symm y₁) : G) * g₂) * (ψ.symm (c₀.symm y₂) : G) := by
          group
        have hmem : (g₁ * g₂)⁻¹ *
            ((g₁ * (ψ.symm (c₀.symm y₁) : G)) * (g₂ * (ψ.symm (c₀.symm y₂) : G))) ∈ G₀ := by
          rw [hprod_eq]
          exact G₀.mul_mem hconj_mem (ψ.symm (c₀.symm y₂)).2
        show (if hm : (g₁ * g₂)⁻¹ *
            ((g₁ * (ψ.symm (c₀.symm y₁) : G)) * (g₂ * (ψ.symm (c₀.symm y₂) : G))) ∈ G₀ then
          ψ ⟨_, hm⟩ else 1) = α (c₀.symm y₁) * c₀.symm y₂
        rw [dif_pos hmem]
        have hsub : (⟨(g₁ * g₂)⁻¹ *
            ((g₁ * (ψ.symm (c₀.symm y₁) : G)) * (g₂ * (ψ.symm (c₀.symm y₂) : G))), hmem⟩ : G₀) =
            ⟨g₂⁻¹ * (ψ.symm (c₀.symm y₁) : G) * g₂, hconj_mem⟩ * ψ.symm (c₀.symm y₂) :=
          Subtype.ext hprod_eq
        rw [hsub, map_mul, ContinuousMulEquiv.apply_symm_apply]
        rfl
      rw [hfun]
      exact hF_at
    have hinvG : ContMDiff (𝓡 n) (𝓡 n) ω (fun a : G => a⁻¹) := by
      intro g
      rw [contMDiffAt_iff]
      refine ⟨continuous_inv.continuousAt, ?_⟩
      let α : L →* L :=
        { toFun := fun z => ψ ⟨(g⁻¹)⁻¹ * (ψ.symm z : G) * g⁻¹, by
            have := hG₀_normal.conj_mem (ψ.symm z : G) (ψ.symm z).2 g
            simpa [inv_inv] using this⟩
          map_one' := by simp
          map_mul' := fun z₁ z₂ => by
            rw [← map_mul]; congr 1; apply Subtype.ext; simp [mul_assoc] }
      have hα_mdiff : ContMDiff (𝓡 n) (𝓡 n) ω α := hconj_mdiff g⁻¹
      let F : L → L := fun z => α z⁻¹
      have hF_mdiff : ContMDiff (𝓡 n) (𝓡 n) ω F := hα_mdiff.comp (contMDiff_inv (𝓡 n) ω)
      have hF_at := (contMDiffAt_iff.mp (hF_mdiff (1 : L))).2
      have hchart_at1 : extChartAt (𝓡 n) g g = extChartAt (𝓡 n) (1 : L) (1 : L) := by
        simp [extChartAt, hchart_self g, c₀]
      rw [hchart_at1]
      have hF1 : F 1 = 1 := by simp [F]
      rw [hF1] at hF_at
      have hfun : (extChartAt (𝓡 n) g⁻¹ ∘ (fun a : G => a⁻¹) ∘ (extChartAt (𝓡 n) g).symm) =
          (extChartAt (𝓡 n) (1 : L) ∘ F ∘ (extChartAt (𝓡 n) (1 : L)).symm) := by
        funext y
        show c₀ (τ g⁻¹ (g * (ψ.symm (c₀.symm y) : G))⁻¹) = c₀ (α (c₀.symm y)⁻¹)
        congr 1
        have hinv_eq : (g⁻¹)⁻¹ * (g * (ψ.symm (c₀.symm y) : G))⁻¹ =
            (g⁻¹)⁻¹ * (ψ.symm (c₀.symm y)⁻¹ : G) * g⁻¹ := by
          have hsymm_inv : (ψ.symm (c₀.symm y)⁻¹ : G) = (ψ.symm (c₀.symm y) : G)⁻¹ := by
            rw [map_inv]; rfl
          rw [hsymm_inv]
          group
        have hmem : (g⁻¹)⁻¹ * (g * (ψ.symm (c₀.symm y) : G))⁻¹ ∈ G₀ := by
          rw [hinv_eq]
          have := hG₀_normal.conj_mem (ψ.symm (c₀.symm y)⁻¹ : G) (ψ.symm (c₀.symm y)⁻¹).2 g
          simpa [inv_inv] using this
        show (if hm : (g⁻¹)⁻¹ * (g * (ψ.symm (c₀.symm y) : G))⁻¹ ∈ G₀ then
          ψ ⟨_, hm⟩ else 1) = α (c₀.symm y)⁻¹
        rw [dif_pos hmem]
        have hsub : (⟨(g⁻¹)⁻¹ * (g * (ψ.symm (c₀.symm y) : G))⁻¹, hmem⟩ : G₀) =
            ⟨(g⁻¹)⁻¹ * (ψ.symm (c₀.symm y)⁻¹ : G) * g⁻¹, by
              have := hG₀_normal.conj_mem (ψ.symm (c₀.symm y)⁻¹ : G) (ψ.symm (c₀.symm y)⁻¹).2 g
              simpa [inv_inv] using this⟩ :=
          Subtype.ext hinv_eq
        rw [hsub]
        rfl
      rw [hfun]
      exact hF_at
    exact { contMDiff_mul := hmulG, contMDiff_inv := hinvG }
  exact ⟨{ carrier := G, equiv := ContinuousMulEquiv.refl G }⟩

/- ### Step 4: `1`-dimensional automatic analyticity for `Multiplicative ℝ` and `Circle` -/

private lemma lieGroupPresentation_of_multiplicative_real {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (hG₀_open : IsOpen ((Subgroup.connectedComponentOfOne G : Set G)))
    (ψ : Subgroup.connectedComponentOfOne G ≃ₜ* Multiplicative ℝ) :
    Nonempty (LieGroupPresentation G 1) := by
  let eLin : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm
  let hAdd : Multiplicative ℝ ≃ₜ ℝ :=
    { toEquiv := Multiplicative.toAdd
      continuous_toFun := continuous_toAdd
      continuous_invFun := continuous_ofAdd }
  let eChart : OpenPartialHomeomorph (Multiplicative ℝ) (EuclideanSpace ℝ (Fin 1)) :=
    (hAdd.trans eLin.toHomeomorph).toOpenPartialHomeomorph
  let csR : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Multiplicative ℝ) :=
    eChart.singletonChartedSpace rfl
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Multiplicative ℝ) := csR
  have : IsManifold (𝓡 1) ω (Multiplicative ℝ) := eChart.isManifold_singleton rfl
  have : LieGroup (𝓡 1) ω (Multiplicative ℝ) := by
    have hmul : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ω
        (fun p : Multiplicative ℝ × Multiplicative ℝ => p.1 * p.2) := by
      rw [contMDiff_iff]
      refine ⟨continuous_mul, fun x y => ?_⟩
      have hfun : (extChartAt (𝓡 1) y ∘
          (fun p : Multiplicative ℝ × Multiplicative ℝ => p.1 * p.2) ∘
          (extChartAt ((𝓡 1).prod (𝓡 1)) x).symm) =
          fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => p.1 + p.2 := by
        funext ⟨u, v⟩
        change eLin (Multiplicative.toAdd
          (Multiplicative.ofAdd (eLin.symm u) * Multiplicative.ofAdd (eLin.symm v))) = u + v
        rw [← ofAdd_add, toAdd_ofAdd, map_add, eLin.apply_symm_apply, eLin.apply_symm_apply]
      rw [hfun]
      exact contDiff_add.contDiffOn
    have hinv : ContMDiff (𝓡 1) (𝓡 1) ω (fun a : Multiplicative ℝ => a⁻¹) := by
      rw [contMDiff_iff]
      refine ⟨continuous_inv, fun x y => ?_⟩
      have hfun : (extChartAt (𝓡 1) y ∘ (fun a : Multiplicative ℝ => a⁻¹) ∘
          (extChartAt (𝓡 1) x).symm) =
          fun u : EuclideanSpace ℝ (Fin 1) => -u := by
        funext u
        change eLin (Multiplicative.toAdd (Multiplicative.ofAdd (eLin.symm u))⁻¹) = -u
        rw [← ofAdd_neg, toAdd_ofAdd, map_neg, eLin.apply_symm_apply]
      rw [hfun]
      exact contDiff_neg.contDiffOn
    exact { contMDiff_mul := hmul, contMDiff_inv := hinv }
  refine lieGroupPresentation_of_connectedComponent hG₀_open ψ fun α hα => ?_
  rw [contMDiff_iff]
  refine ⟨hα, fun x y => ?_⟩
  let fAdd : ℝ →+ ℝ :=
    { toFun := fun t => Multiplicative.toAdd (α (Multiplicative.ofAdd t))
      map_zero' := by simp
      map_add' := fun s t => by simp [ofAdd_add, map_mul, toAdd_mul] }
  have hf_cont : Continuous fAdd := continuous_toAdd.comp (hα.comp continuous_ofAdd)
  let Lmap : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    eLin.toContinuousLinearMap.comp
      ((fAdd.toRealLinearMap hf_cont).comp eLin.symm.toContinuousLinearMap)
  have hfun : (extChartAt (𝓡 1) y ∘ α ∘ (extChartAt (𝓡 1) x).symm) = Lmap := by
    funext u
    change eLin (Multiplicative.toAdd (α (Multiplicative.ofAdd (eLin.symm u)))) = Lmap u
    rfl
  rw [hfun]
  exact Lmap.contDiff.contDiffOn

private lemma contMDiff_zpow_circle (m : ℤ) :
    ContMDiff (𝓡 1) (𝓡 1) ω (fun z : Circle => z ^ m) := by
  have hnat : ∀ k : ℕ, ContMDiff (𝓡 1) (𝓡 1) ω (fun z : Circle => z ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      exact contMDiff_const
    | succ k ih =>
      simp only [pow_succ]
      exact ih.mul contMDiff_id
  cases m with
  | ofNat k =>
    simpa using hnat k
  | negSucc k =>
    simp only [zpow_negSucc]
    exact (hnat (k + 1)).inv

private lemma contMDiff_monoidHom_circle (α : Circle →* Circle) (hα : Continuous α) :
    ContMDiff (𝓡 1) (𝓡 1) ω α := by
  have : ContractibleSpace ℝ := RealTopologicalVectorSpace.contractibleSpace
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  let f : C(ℝ, Circle) := ⟨fun t => α (Circle.exp t), hα.comp Circle.exp.continuous⟩
  have hf0 : Circle.exp (0 : ℝ) = f 0 := by simp [f]
  obtain ⟨F, ⟨hF0, hF_comp⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 hf0
  have hF_eq : ∀ t : ℝ, Circle.exp (F t) = α (Circle.exp t) := fun t => congr_fun hF_comp t
  have hF_add : ∀ s t : ℝ, F (s + t) = F s + F t := by
    intro s t
    let g : C(ℝ, Circle) := ⟨fun u => f (s + u), f.continuous.comp (continuous_const.add continuous_id)⟩
    have hg0 : Circle.exp (F s) = g 0 := by
      show Circle.exp (F s) = α (Circle.exp (s + 0))
      rw [add_zero]
      exact hF_eq s
    obtain ⟨G_lift, _, hG_uniq⟩ :=
      Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 (F s) hg0
    let F₁ : C(ℝ, ℝ) := ⟨fun u => F (s + u), F.continuous.comp (continuous_const.add continuous_id)⟩
    let F₂ : C(ℝ, ℝ) := ⟨fun u => F s + F u, continuous_const.add F.continuous⟩
    have h1 : F₁ = G_lift := hG_uniq F₁ ⟨by simp [F₁], funext fun u => hF_eq (s + u)⟩
    have h2 : F₂ = G_lift := hG_uniq F₂ ⟨by simp [F₂, hF0], funext fun u => by
      show Circle.exp (F s + F u) = α (Circle.exp (s + u))
      rw [Circle.exp_add, Circle.exp_add, map_mul, hF_eq s, hF_eq u]⟩
    exact congr_arg (fun H : C(ℝ, ℝ) => H t) (h1.trans h2.symm)
  let φ_add : ℝ →+ ℝ :=
    { toFun := F
      map_zero' := hF0
      map_add' := hF_add }
  have hF_lin : ∀ t : ℝ, F t = F 1 * t := by
    intro t
    have h := map_real_smul φ_add F.continuous t (1 : ℝ)
    change F (t • (1 : ℝ)) = t • F 1 at h
    simpa [smul_eq_mul, mul_comm] using h
  have hexp_period : Circle.exp (F 1 * (2 * Real.pi)) = 1 := by
    rw [← hF_lin (2 * Real.pi), hF_eq (2 * Real.pi), Circle.exp_two_pi, map_one]
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexp_period
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hF1 : F 1 = (m : ℝ) := mul_right_cancel₀ h2pi hm
  have hα_eq : (α : Circle → Circle) = fun z => z ^ m := by
    funext z
    calc
      α z = α (Circle.exp (Complex.arg z)) := by rw [Circle.exp_arg]
      _ = Circle.exp (F (Complex.arg z)) := (hF_eq (Complex.arg z)).symm
      _ = Circle.exp ((m : ℝ) * Complex.arg z) := by rw [hF_lin, hF1]
      _ = (Circle.exp (Complex.arg z)) ^ m := Circle.exp_intCast_mul (Complex.arg z) m
      _ = z ^ m := by rw [Circle.exp_arg]
  rw [hα_eq]
  exact contMDiff_zpow_circle m

/- ### Hypotheses and main reduction theorem -/

/-- **Brouwer's classification of connected `1`-dimensional locally Euclidean groups** (1909):
every connected Hausdorff topological group in `Type` modeled on `EuclideanSpace ℝ (Fin 1)` is
continuously isomorphic either to `Multiplicative ℝ` or to `Circle`. -/
def H1 : Prop :=
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [ConnectedSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) H],
    Nonempty (H ≃ₜ* Multiplicative ℝ) ∨ Nonempty (H ≃ₜ* Circle)

/-- **Higher-dimensional Hilbert's fifth problem for connected groups**
(Gleason–Montgomery–Zippin, 1952): for every `n ≥ 2`, every connected Hausdorff topological group
in `Type` modeled on `EuclideanSpace ℝ (Fin n)` admits an `n`-dimensional real-analytic
`LieGroupPresentation`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [ConnectedSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H],
    Nonempty (LieGroupPresentation H n)

/-- **Cartan's automatic analyticity in higher dimensions**: for every `n ≥ 2`, every continuous
group endomorphism of an `n`-dimensional real-analytic Lie group in `Type` is real-analytic. -/
def H3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (L : Type) [Group L] [TopologicalSpace L] [T2Space L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) ω L] [LieGroup (𝓡 n) ω L]
    (α : L →* L), Continuous α → ContMDiff (𝓡 n) (𝓡 n) ω α

theorem main : H1 → H2 → H3 → type_of% @Hilbert5.hilbert_fifth_problem := by
  intro h1 h2 h3 G _ _ n _ _
  match n with
  | 0 =>
    intro _
    exact lieGroupPresentation_zero
  | 1 =>
    intro _
    let G₀ := Subgroup.connectedComponentOfOne G
    have hG₀_open : IsOpen (G₀ : Set G) := isOpen_connectedComponent_one (n := 1)
    have hG₀_conn : ConnectedSpace G₀ := connectedSpace_connectedComponentOfOne
    have : Small.{0} G₀ := small_connectedComponentOfOne (n := 1)
    let inc : OpenPartialHomeomorph G₀ G :=
      hG₀_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph ((↑) : G₀ → G)
    let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) G₀ :=
      { atlas := { inc.trans e | e ∈ atlas (EuclideanSpace ℝ (Fin 1)) G }
        chartAt := fun x => inc.trans (chartAt (EuclideanSpace ℝ (Fin 1)) (x : G))
        mem_chart_source := fun x => ⟨trivial, mem_chart_source _ (x : G)⟩
        chart_mem_atlas := fun x =>
          ⟨chartAt (EuclideanSpace ℝ (Fin 1)) (x : G), chart_mem_atlas _ _, rfl⟩ }
    let H : Type := Shrink.{0} G₀
    let eMul : G₀ ≃* H := (Shrink.mulEquiv (α := G₀)).symm
    let : TopologicalSpace H := TopologicalSpace.coinduced eMul inferInstance
    let φ : G₀ ≃ₜ* H :=
      { toMulEquiv := eMul
        continuous_toFun := continuous_coinduced_rng
        continuous_invFun := by
          rw [continuous_coinduced_dom]
          convert continuous_id
          ext x; simp }
    have : IsTopologicalGroup H :=
      { continuous_mul := by
          have h : (fun p : H × H => p.1 * p.2) = fun p => φ (φ.symm p.1 * φ.symm p.2) := by
            ext ⟨x, y⟩; simp [map_mul]
          rw [h]
          exact φ.continuous.comp ((φ.symm.continuous.comp continuous_fst).mul
            (φ.symm.continuous.comp continuous_snd))
        continuous_inv := by
          have h : (fun x : H => x⁻¹) = fun x => φ (φ.symm x)⁻¹ := by
            ext x; simp [map_inv]
          rw [h]
          exact φ.continuous.comp φ.symm.continuous.inv }
    have : T2Space H := φ.toHomeomorph.symm.isEmbedding.t2Space
    have : ConnectedSpace H := φ.toHomeomorph.connectedSpace_iff.mp hG₀_conn
    let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) H := φ.toHomeomorph.chartedSpace
    rcases h1 H with ⟨⟨eR⟩⟩ | ⟨⟨eC⟩⟩
    · exact lieGroupPresentation_of_multiplicative_real hG₀_open (φ.trans eR)
    · exact lieGroupPresentation_of_connectedComponent hG₀_open (φ.trans eC)
        contMDiff_monoidHom_circle
  | m + 2 =>
    intro _
    have hm2 : 2 ≤ m + 2 := Nat.le_add_left 2 m
    let G₀ := Subgroup.connectedComponentOfOne G
    have hG₀_open : IsOpen (G₀ : Set G) := isOpen_connectedComponent_one (n := m + 2)
    have hG₀_conn : ConnectedSpace G₀ := connectedSpace_connectedComponentOfOne
    have : Small.{0} G₀ := small_connectedComponentOfOne (n := m + 2)
    let inc : OpenPartialHomeomorph G₀ G :=
      hG₀_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph ((↑) : G₀ → G)
    let : ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) G₀ :=
      { atlas := { inc.trans e | e ∈ atlas (EuclideanSpace ℝ (Fin (m + 2))) G }
        chartAt := fun x => inc.trans (chartAt (EuclideanSpace ℝ (Fin (m + 2))) (x : G))
        mem_chart_source := fun x => ⟨trivial, mem_chart_source _ (x : G)⟩
        chart_mem_atlas := fun x =>
          ⟨chartAt (EuclideanSpace ℝ (Fin (m + 2))) (x : G), chart_mem_atlas _ _, rfl⟩ }
    let H : Type := Shrink.{0} G₀
    let eMul : G₀ ≃* H := (Shrink.mulEquiv (α := G₀)).symm
    let : TopologicalSpace H := TopologicalSpace.coinduced eMul inferInstance
    let φ : G₀ ≃ₜ* H :=
      { toMulEquiv := eMul
        continuous_toFun := continuous_coinduced_rng
        continuous_invFun := by
          rw [continuous_coinduced_dom]
          convert continuous_id
          ext x; simp }
    have : IsTopologicalGroup H :=
      { continuous_mul := by
          have h : (fun p : H × H => p.1 * p.2) = fun p => φ (φ.symm p.1 * φ.symm p.2) := by
            ext ⟨x, y⟩; simp [map_mul]
          rw [h]
          exact φ.continuous.comp ((φ.symm.continuous.comp continuous_fst).mul
            (φ.symm.continuous.comp continuous_snd))
        continuous_inv := by
          have h : (fun x : H => x⁻¹) = fun x => φ (φ.symm x)⁻¹ := by
            ext x; simp [map_inv]
          rw [h]
          exact φ.continuous.comp φ.symm.continuous.inv }
    have : T2Space H := φ.toHomeomorph.symm.isEmbedding.t2Space
    have : ConnectedSpace H := φ.toHomeomorph.connectedSpace_iff.mp hG₀_conn
    let : ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) H := φ.toHomeomorph.chartedSpace
    obtain ⟨pres⟩ := h2 (m + 2) hm2 H
    let L : Type := pres.carrier
    let : TopologicalSpace L := pres.topologicalSpace
    let : Group L := pres.group
    have : T2Space L := pres.t2Space
    let : ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) L := pres.chartedSpace
    have : IsManifold (𝓡 (m + 2)) ω L := pres.isManifold
    have : LieGroup (𝓡 (m + 2)) ω L := pres.lieGroup
    exact lieGroupPresentation_of_connectedComponent hG₀_open (φ.trans pres.equiv) (h3 (m + 2) hm2 L)

end OMA.R_Hilbert5_hilbert_fifth_problem_R2
