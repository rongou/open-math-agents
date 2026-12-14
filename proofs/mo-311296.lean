import OMAStatements.S_mo_311296
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/- Crux. For every g : ℕ, hg : 2 ≤ g, and a : PolygonCoordinates g with a ∈ vertex g,
let φ : PolygonCoordinates g → ℍ be polygonMap g hg and let x : GenusSurface g
be Quot.mk (PolygonGluing g) a. There exist n : ℕ, compact sets K i : Set (PolygonCoordinates g) and
positive-determinant Möbius maps m i for i : Fin n, and y : ℍ, with
the following properties. For every i j : Fin n and a b : PolygonCoordinates g
with a ∈ K i and b ∈ K j, the images of a and b in the quotient agree
if and only if mob (m i) (φ a) = mob (m j) (φ b). The fiber of x lies
in interior (⋃ i, K i), and y lies in interior (⋃ i, (mob (m i) ∘ φ) '' K i).
For some i : Fin n and a ∈ K i, the quotient image of a equals x and
mob (m i) (φ a) = y.
-/

section
open Bundle Set Topology Metric Matrix UpperHalfPlane
open scoped MatrixGroups

private theorem covering_sheet {X S F : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [TopologicalSpace F] [DiscreteTopology F] {p : X → S} (t : Trivialization F p)
    (x : X) (hx : p x ∈ t.baseSet) :
    ∃ e : OpenPartialHomeomorph X S, x ∈ e.source ∧ e.target = t.baseSet ∧
      e.source.EqOn e p := by
  let j := (t x).2
  let u : OpenPartialHomeomorph (S × F) S :=
    { toFun := Prod.fst
      invFun := fun y => (y, j)
      source := t.baseSet ×ˢ ({j} : Set F)
      target := t.baseSet
      open_source := t.open_baseSet.prod (isOpen_discrete _)
      open_target := t.open_baseSet
      map_source' := fun _ h => h.1
      map_target' := fun _ h => ⟨h, rfl⟩
      left_inv' := fun _ h => Prod.ext rfl h.2.symm
      right_inv' := fun _ _ => rfl
      continuousOn_toFun := continuousOn_fst
      continuousOn_invFun := by fun_prop }
  let e := t.toOpenPartialHomeomorph.trans u
  refine ⟨e, ?_, ?_, fun z hz => ?_⟩
  · change x ∈ t.source ∧ (t x).1 ∈ t.baseSet ∧ (t x).2 = j
    exact ⟨t.mem_source.mpr hx, (t.proj_toFun x (t.mem_source.mpr hx)).symm ▸ hx, rfl⟩
  · rw [show e = t.toOpenPartialHomeomorph.trans u from rfl,
      OpenPartialHomeomorph.trans_target, t.target_eq]
    change t.baseSet ∩ (fun y => (y, j)) ⁻¹' (t.baseSet ×ˢ univ) = t.baseSet
    ext y
    simp
  · exact t.proj_toFun z hz.1

private theorem compact_uniform_radius {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [Nonempty S] (U : S → Set S) (ho : ∀ i, IsOpen (U i)) (hU : ∀ i, i ∈ U i)
    (r : S → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : S, ∃ i : S, x ∈ U i ∧ ε ≤ r i := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hU x⟩)
  have hs (x : S) : ∃ i ∈ t, x ∈ U i := by
    simpa only [mem_iUnion, exists_prop] using ht (mem_univ x)
  obtain ⟨i, hi, him⟩ := t.exists_min_image r (by
    obtain ⟨i, hi, _⟩ := hs (Classical.arbitrary S)
    exact ⟨i, hi⟩)
  exact ⟨r i, hr i, fun x => by
    obtain ⟨j, hj, hx⟩ := hs x
    exact ⟨j, hx, him j hj⟩⟩

private theorem positive_gl_isometry (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) :
    Isometry (fun z : ℍ => g • z) := by
  let s : ℝ := (Real.sqrt g.det.val)⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hg)
  have hdet : (s • (g : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    change s ^ 2 * g.det.val = 1
    rw [show s ^ 2 = g.det.val⁻¹ by
      change (Real.sqrt g.det.val)⁻¹ ^ 2 = g.det.val⁻¹
      rw [inv_pow, Real.sq_sqrt hg.le]]
    exact inv_mul_cancel₀ hg.ne'
  let m : SL(2, ℝ) := ⟨s • (g : Matrix (Fin 2) (Fin 2) ℝ), hdet⟩
  convert (isometry_smul ℍ m : Isometry (fun z : ℍ => m • z)) using 1
  funext z
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos hg, coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply]
  change num g z / denom g z =
    (((s * g 0 0 : ℝ) : ℂ) * z + ((s * g 0 1 : ℝ) : ℂ)) /
      (((s * g 1 0 : ℝ) : ℂ) * z + ((s * g 1 1 : ℝ) : ℂ))
  push_cast
  simp only [mul_assoc, ← mul_add, num, denom]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hs.ne')]

private theorem upperHalfPlane_ball_preconnected (z : ℍ) (r : ℝ) :
    IsPreconnected (ball z r) := by
  rw [← isEmbedding_coe.isInducing.isPreconnected_image, image_coe_ball]
  exact isPreconnected_ball

private theorem covering_of_uniform_charts {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [MetricSpace Y]
    (f : X → Y) (r : ℝ) (hr : 0 < r)
    (hb : ∀ y : Y, IsPreconnected (ball y (r / 3)))
    (hc : ∀ x : X, ∃ e : OpenPartialHomeomorph X Y,
      x ∈ e.source ∧ e.target = ball (f x) r ∧ e.source.EqOn e f) :
    IsCoveringMap f := by
  classical
  choose e he ht heq using hc
  have hinj : IsLocallyInjective f := isLocallyInjective_iff_nhds.mpr fun x =>
    ⟨(e x).source, (e x).open_source.mem_nhds (he x), fun a ha b hb h =>
      (e x).injOn ha hb ((heq x ha).trans (h.trans (heq x hb).symm))⟩
  have hsec {x : X} {z : Y} (hz : z ∈ (e x).target) :
      f ((e x).symm z) = z :=
    (heq x ((e x).map_target hz)).symm.trans ((e x).right_inv hz)
  have hinv {x z : X} (hz : z ∈ (e x).source) : (e x).symm (f z) = z := by
    rw [← heq x hz, (e x).left_inv hz]
  intro y
  let V := ball y (r / 3)
  have hy : y ∈ V := mem_ball_self (by positivity)
  have hV {z : Y} (hz : z ∈ V) : V ⊆ ball z r := by
    intro w hw
    calc
      dist w z ≤ dist w y + dist z y := dist_triangle_right _ _ _
      _ < r := by
        have h1 := mem_ball.mp hw
        have h2 := mem_ball.mp hz
        linarith
  let F := f ⁻¹' ({y} : Set Y)
  have hF (a : F) : f a = y := a.property
  have htar (a : F) : V ⊆ (e a).target := by rw [ht, hF]; exact hV hy
  have huniq {x x' : X} (hx : V ⊆ (e x).target) (hx' : V ⊆ (e x').target)
      {z : Y} (hz : z ∈ V) (heq' : (e x).symm z = (e x').symm z) :
      V.EqOn (e x).symm (e x').symm :=
    (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hinj (hb y)
      ((e x).continuousOn_symm.mono hx) ((e x').continuousOn_symm.mono hx')
      (fun w hw => (hsec (hx hw)).trans (hsec (hx' hw)).symm) hz heq'
  let K (a : F) : Set X := (e a).symm '' V
  have hsource (a : F) {x : X} (hx : x ∈ K a) : x ∈ (e a).source ∧ f x ∈ V := by
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨(e a).map_target (htar a hw), (hsec (htar a hw)).symm ▸ hw⟩
  have hcover : f ⁻¹' V ⊆ ⋃ a, K a := by
    intro x hx
    have htx : V ⊆ (e x).target := by rw [ht]; exact hV hx
    let a : F := ⟨(e x).symm y, hsec (htx hy)⟩
    have ha := hinv (he a)
    rw [hF a] at ha
    exact mem_iUnion.mpr ⟨a, ⟨f x, hx, (huniq (htar a) htx hy ha hx).trans (hinv (he x))⟩⟩
  by_cases hne : Nonempty F
  · letI : Nonempty (Y → X) := ⟨fun _ => hne.some.val⟩
    letI : DiscreteTopology F := by
      rw [discreteTopology_iff_singleton_mem_nhds]
      intro a
      refine Filter.mem_of_superset (continuous_subtype_val.continuousAt
        ((e a).open_source.mem_nhds (he a))) ?_
      intro b hb
      exact Subtype.ext ((e a).injOn hb (he a)
        ((heq a hb).trans ((hF b).trans ((hF a).symm.trans (heq a (he a)).symm))))
    apply IsEvenlyCovered.of_trivialization (t :=
      IsOpen.trivializationDiscrete K V isOpen_ball ?_ ?_ ?_ ?_ hcover)
    rotate_left
    · intro a W hW
      have heqW : f ⁻¹' W ∩ K a = (e a).symm '' W := by
        ext x
        constructor
        · rintro ⟨hx, hK⟩
          exact ⟨f x, hx, hinv (hsource a hK).1⟩
        · rintro ⟨w, hw, rfl⟩
          refine ⟨?_, ⟨w, hW hw, rfl⟩⟩
          change f ((e a).symm w) ∈ W
          rwa [hsec (htar a (hW hw))]
      rw [heqW]
      exact ((e a).isOpen_symm_image_iff_of_subset_target (hW.trans (htar a))).symm
    · intro a x hx x' hx' h
      exact (e a).injOn (hsource a hx).1 (hsource a hx').1
        ((heq a (hsource a hx).1).trans (h.trans (heq a (hsource a hx').1).symm))
    · intro a w hw
      exact ⟨(e a).symm w, ⟨w, hw, rfl⟩, hsec (htar a hw)⟩
    · intro a b hab
      refine Set.disjoint_left.mpr fun x hax hbx => hab (Subtype.ext ?_)
      have hx := (hsource a hax).2
      have hs := huniq (htar a) (htar b) hx
        ((hinv (hsource a hax).1).trans (hinv (hsource b hbx).1).symm) hy
      have hya := hinv (he a)
      have hyb := hinv (he b)
      rw [hF a] at hya
      rw [hF b] at hyb
      exact hya.symm.trans (hs.trans hyb)
    · exact hy
  · haveI : IsEmpty F := not_nonempty_iff.mp hne
    refine IsEvenlyCovered.of_preimage_eq_empty F (isOpen_ball.mem_nhds hy) ?_
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      let ⟨a, _⟩ := mem_iUnion.mp (hcover hx)
      isEmptyElim a

namespace MO311296

private def mobiusGroup : Subgroup (ℍ ≃ₜ ℍ) where
  carrier := {h | ∃ m : GL (Fin 2) ℝ, 0 < m.det.val ∧ ∀ z : ℍ, h z = m • z}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' := by
    rintro f h ⟨m, hm, hmf⟩ ⟨n, hn, hnh⟩
    exact ⟨m * n, by simpa using mul_pos hm hn, fun z => by
      change f (h z) = _
      rw [hmf, hnh, mul_smul]⟩
  inv_mem' := by
    rintro f ⟨m, hm, hmf⟩
    exact ⟨m⁻¹, by simpa using inv_pos.mpr hm, fun z => by
      apply (Homeomorph.smul m).injective
      change m • f.symm z = m • (m⁻¹ • z)
      rw [← hmf, f.apply_symm_apply, smul_inv_smul]⟩

private noncomputable abbrev mob (g : mobiusGroup) (z : ℍ) : ℍ := g.val z

private theorem mobius_eq_on_open {g h : mobiusGroup} {U : Set ℍ} (hU : IsOpen U)
    (hne : U.Nonempty) (he : U.EqOn (mob g) (mob h)) : g = h := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨w, ⟨_, hw⟩, hwz⟩ := accPt_iff_nhds.mp (hU.preperfect z hz) univ Filter.univ_mem
  obtain ⟨m, hm, hM⟩ := (h⁻¹ * g : mobiusGroup).property
  have hfix (a : ℍ) (ha : a ∈ U) : m • a = a := by
    rw [← hM]
    change h.val.symm (g.val a) = a
    rw [show g.val a = h.val a from he ha, h.val.symm_apply_apply]
  by_cases hcent : m ∈ Subgroup.center _
  · have hm' := forall_smul_eq_self_iff_mem_center.mpr hcent
    have hmult : (h⁻¹ * g : mobiusGroup) = 1 := by
      apply Subtype.ext
      apply Homeomorph.ext
      intro a
      exact (hM a).trans (hm' a)
    exact inv_mul_eq_one.mp hmult |>.symm
  · have hell := isElliptic_of_exists_smul_eq_self hm hcent ⟨z, hfix z hz⟩
    have hf (a : ℍ) := gl_smul_eq_self_iff_eq_fixedPt (z := a) hm hell
    exact (hwz (((hf w).mp (hfix w hw)).trans ((hf z).mp (hfix z hz)).symm)).elim

private def ChangeAt {S : Type*} [TopologicalSpace S] (e e' : OpenPartialHomeomorph S ℍ)
    (x : S) (m : mobiusGroup) : Prop :=
  ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∩ e'.source ∧ U.EqOn (mob m ∘ e) e'

private theorem ChangeAt.unique {S : Type*} [TopologicalSpace S]
    {e e' : OpenPartialHomeomorph S ℍ} {x : S} {m n : mobiusGroup}
    (hm : ChangeAt e e' x m) (hn : ChangeAt e e' x n) : m = n := by
  obtain ⟨U, hU, hx, hu, he⟩ := hm
  obtain ⟨V, hV, hx', hv, he'⟩ := hn
  apply mobius_eq_on_open (U := e '' (U ∩ V))
    (e.isOpen_image_of_subset_source (hU.inter hV) (inter_subset_left.trans (hu.trans inter_subset_left)))
    ⟨e x, mem_image_of_mem _ ⟨hx, hx'⟩⟩
  rintro z ⟨w, ⟨hwu, hwv⟩, rfl⟩
  exact (he hwu).trans (he' hwv).symm

private structure MobiusAtlas (S : Type*) [TopologicalSpace S] where
  chart : S → OpenPartialHomeomorph S ℍ
  mem_source : ∀ x, x ∈ (chart x).source
  compatible : ∀ i j x, x ∈ (chart i).source ∩ (chart j).source →
    ∃ m, ChangeAt (chart i) (chart j) x m

namespace MobiusAtlas

variable {S : Type*} [TopologicalSpace S] (A : MobiusAtlas S)

private noncomputable def change (i j x : S) : mobiusGroup := by
  classical
  exact if hx : x ∈ (A.chart i).source ∩ (A.chart j).source then
    (A.compatible i j x hx).choose else 1

private theorem change_spec {i j x : S} (hx : x ∈ (A.chart i).source ∩ (A.chart j).source) :
    ChangeAt (A.chart i) (A.chart j) x (A.change i j x) := by
  classical
  unfold change
  rw [dif_pos hx]
  exact (A.compatible i j x hx).choose_spec

private theorem change_apply {i j x : S} (hx : x ∈ (A.chart i).source ∩ (A.chart j).source) :
    mob (A.change i j x) (A.chart i x) = A.chart j x := by
  obtain ⟨_, _, h, _, hEq⟩ := A.change_spec hx
  exact hEq h

private theorem change_self (i x : S) (hx : x ∈ (A.chart i).source) : A.change i i x = 1 :=
  (A.change_spec ⟨hx, hx⟩).unique
    ⟨(A.chart i).source, (A.chart i).open_source, hx, fun _ hz => ⟨hz, hz⟩, fun _ _ => rfl⟩

private theorem change_trans {i j k x : S} (hi : x ∈ (A.chart i).source)
    (hj : x ∈ (A.chart j).source) (hk : x ∈ (A.chart k).source) :
    A.change j k x * A.change i j x = A.change i k x := by
  obtain ⟨U, hU, hxU, hsubU, hEqU⟩ := A.change_spec ⟨hi, hj⟩
  obtain ⟨V, hV, hxV, hsubV, hEqV⟩ := A.change_spec ⟨hj, hk⟩
  apply ChangeAt.unique _ (A.change_spec ⟨hi, hk⟩)
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
    fun y hy => ⟨(hsubU hy.1).1, (hsubV hy.2).2⟩, ?_⟩
  intro y hy
  change mob (A.change j k x) (mob (A.change i j x) (A.chart i y)) = A.chart k y
  exact (congrArg (mob (A.change j k x)) (hEqU hy.1)).trans (hEqV hy.2)

private theorem change_locally_constant {i j x : S}
    (hx : x ∈ (A.chart i).source ∩ (A.chart j).source) :
    (fun y => A.change i j y) =ᶠ[nhds x] fun _ => A.change i j x := by
  obtain ⟨U, hU, hxU, hsub, hEq⟩ := A.change_spec hx
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact (A.change_spec (hsub hy)).unique ⟨U, hU, hy, hsub, hEq⟩

local instance : TopologicalSpace mobiusGroup := ⊥
local instance : DiscreteTopology mobiusGroup := ⟨rfl⟩

private noncomputable def continuation : FiberBundleCore S S mobiusGroup where
  baseSet i := (A.chart i).source
  isOpen_baseSet i := (A.chart i).open_source
  indexAt := id
  mem_baseSet_at := A.mem_source
  coordChange i j x v := v * A.change j i x
  coordChange_self i x hx v := by rw [A.change_self i x hx, mul_one]
  coordChange_comp i j k x hx v := by
    rw [mul_assoc, A.change_trans hx.2 hx.1.2 hx.1.1]
  continuousOn_coordChange i j := by
    intro x hx
    have h := A.change_locally_constant (i := j) (j := i) ⟨hx.1.2, hx.1.1⟩
    apply (continuous_of_discreteTopology (f := fun v : mobiusGroup => v * A.change j i x.1)
      |>.comp continuous_snd).continuousWithinAt.congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [continuous_fst.continuousWithinAt h] with y hy
    rw [hy]
    rfl

private theorem continuation_cover : IsCoveringMap A.continuation.proj := by
  intro x
  refine (IsEvenlyCovered.of_trivialization (t := A.continuation.localTriv x) ?_).to_isEvenlyCovered_preimage
  exact A.mem_source x


private noncomputable def evaluate (u : A.continuation.TotalSpace) : ℍ :=
  mob u.2 (A.chart u.1 u.1)

private theorem evaluate_eq (i : S) {u : A.continuation.TotalSpace}
    (hu : u.1 ∈ (A.chart i).source) :
    A.evaluate u = mob ((A.continuation.localTriv i u).2) (A.chart i u.1) := by
  change mob u.2 (A.chart u.1 u.1) =
    mob u.2 (mob (A.change i u.1 u.1) (A.chart i u.1))
  rw [A.change_apply ⟨hu, A.mem_source _⟩]

private noncomputable def act (m : mobiusGroup)
    (u : A.continuation.TotalSpace) : A.continuation.TotalSpace := ⟨u.1, m * (show mobiusGroup from u.2)⟩

private theorem continuous_act (m : mobiusGroup) : Continuous (A.act m) := by
  rw [continuous_iff_continuousAt]
  intro u
  let t := A.continuation.localTriv u.1
  have hsrc : t.source = A.continuation.proj ⁻¹' (A.chart u.1).source := rfl
  have hu : u ∈ t.source := A.mem_source u.1
  have hact : A.act m ⁻¹' t.source = t.source := by ext v; simp [hsrc, act]
  have hdom : A.act m ⁻¹' t.source ∈ nhds u := by
    rw [hact]
    exact t.open_source.mem_nhds hu
  refine (t.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hdom).mpr ?_
  change ContinuousAt (fun v => (A.continuation.proj v,
    m * (show mobiusGroup from v.2) * A.change u.1 v.1 v.1)) u
  simp only [mul_assoc]
  exact A.continuation.continuous_proj.continuousAt.prodMk
    ((continuous_of_discreteTopology (f := fun v : mobiusGroup => m * v)).continuousAt.comp
      ((t.continuousAt hu).snd))

private theorem exists_development {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (p : C(X, S)) :
    ∃ L : C(X, A.continuation.TotalSpace), (∀ x, (L x).1 = p x) ∧
      ∀ d : X ≃ₜ X, (∀ x, p (d x) = p x) →
        ∃ m : mobiusGroup, ∀ x, A.evaluate (L (d x)) = mob m (A.evaluate (L x)) := by
  classical
  let x₀ : X := Classical.arbitrary X
  obtain ⟨L, ⟨_, hL⟩, _⟩ :=
    A.continuation_cover.existsUnique_continuousMap_lifts p x₀ ⟨p x₀, (1 : mobiusGroup)⟩ rfl
  have hL' (x : X) : (L x).1 = p x := congrFun hL x
  refine ⟨L, hL', fun d hd => ?_⟩
  let m : mobiusGroup := (show mobiusGroup from (L (d x₀)).2) * (show mobiusGroup from (L x₀).2)⁻¹
  refine ⟨m, fun x => ?_⟩
  have h : (fun z => L (d z)) = fun z => A.act m (L z) := by
    have hproj : A.continuation.proj ∘ (fun z => L (d z)) =
        A.continuation.proj ∘ (fun z => A.act m (L z)) :=
      funext fun z => (hL' _).trans ((hd z).trans (hL' z).symm)
    refine A.continuation_cover.eq_of_comp_eq (L.continuous.comp d.continuous)
      ((A.continuous_act m).comp L.continuous) hproj x₀ ?_
    apply Bundle.TotalSpace.ext
    · exact (hL' _).trans ((hd x₀).trans (hL' _).symm)
    · change HEq (show mobiusGroup from (L (d x₀)).2) (m * (show mobiusGroup from (L x₀).2))
      apply heq_of_eq
      let v : mobiusGroup := (L (d x₀)).2
      let w : mobiusGroup := (L x₀).2
      change v = v * w⁻¹ * w
      simpa only [inv_inv] using (mul_inv_cancel_right v w⁻¹).symm
  rw [congrFun h x]
  change mob (m * (show mobiusGroup from (L x).2)) (A.chart (L x).1 (L x).1) = _
  rfl

private theorem local_development {X : Type*} [TopologicalSpace X] {p : X → S}
    (L : C(X, A.continuation.TotalSpace)) (hL : ∀ x, (L x).1 = p x)
    (i : S) {W : Set X} (hW : IsPreconnected W)
    (hi : W.MapsTo p (A.chart i).source) (x : X) (hx : x ∈ W) :
    ∃ m : mobiusGroup, W.EqOn (A.evaluate ∘ L) (mob m ∘ A.chart i ∘ p) := by
  let t := A.continuation.localTriv i
  have hs (w : X) (hw : w ∈ W) : L w ∈ t.source := by
    change (L w).1 ∈ (A.chart i).source
    rw [hL]
    exact hi hw
  let V := fun w : X => (t (L w)).2
  have hcont : ContinuousOn V W := by
    exact (t.continuousOn.comp L.continuous.continuousOn hs).snd
  have hconst : W.EqOn V (fun _ => V x) := fun w hw =>
    (hW.image V hcont).subsingleton ⟨w, hw, rfl⟩ ⟨x, hx, rfl⟩
  refine ⟨V x, fun w hw => ?_⟩
  change A.evaluate (L w) = mob (V x) (A.chart i (p w))
  rw [A.evaluate_eq i (hs w hw), hL]
  exact congrArg (fun g => mob g (A.chart i (p w))) (hconst hw)

private theorem cover_development {S X : Type*}
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace X] [T2Space X]
    (A : MobiusAtlas S) {p : X → S} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (L : C(X, A.continuation.TotalSpace)) (hL : ∀ x, (L x).1 = p x) :
    IsCoveringMap (A.evaluate ∘ L) := by
  classical
  let t (i : S) : Trivialization (p ⁻¹' {i}) p := by
    letI : Nonempty (p ⁻¹' {i}) :=
      ⟨⟨(hs i).choose, (hs i).choose_spec⟩⟩
    exact (hp i).toTrivialization
  have ht (i : S) : i ∈ (t i).baseSet := by
    letI : Nonempty (p ⁻¹' {i}) :=
      ⟨⟨(hs i).choose, (hs i).choose_spec⟩⟩
    exact (hp i).mem_toTrivialization_baseSet
  let c (i : S) := (A.chart i).restrOpen (t i).baseSet (t i).open_baseSet
  have hc (i : S) : i ∈ (c i).source := ⟨A.mem_source i, ht i⟩
  have hb (i : S) : ∃ r : ℝ, 0 < r ∧ ball (c i i) (2 * r) ⊆ (c i).target := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (c i).open_target _ ((c i).map_source (hc i))
    exact ⟨r / 2, by positivity, by rwa [show 2 * (r / 2) = r by ring]⟩
  choose r hr hball using hb
  let U (i : S) := (c i).source ∩ (c i) ⁻¹' ball (c i i) (r i)
  have hU (i : S) : IsOpen (U i) :=
    (c i).continuousOn_toFun.isOpen_inter_preimage (c i).open_source isOpen_ball
  obtain ⟨ε, hε, he⟩ := compact_uniform_radius U hU
    (fun i => ⟨hc i, mem_ball_self (hr i)⟩) r hr
  refine covering_of_uniform_charts _ ε hε (fun z => upperHalfPlane_ball_preconnected z _) fun x => ?_
  obtain ⟨i, hpx, her⟩ := he (p x)
  letI : DiscreteTopology (p ⁻¹' {i}) := (hp i).1
  obtain ⟨v, hv, hvt, hvp⟩ := covering_sheet (t i) x hpx.1.2
  let B := ball (c i i) (2 * r i)
  let c' := ((c i).symm.restrOpen B isOpen_ball).symm
  have hct : c'.target = B := inter_eq_right.mpr (hball i)
  let w := v.trans c'
  have hsrc : c'.source ⊆ v.target := by
    rw [hvt]
    exact fun y hy => hy.1.2
  have hwt : w.target = B := by
    rw [OpenPartialHomeomorph.trans_target'', inter_eq_left.mpr hsrc,
      OpenPartialHomeomorph.image_source_eq_target, hct]
  have hwp {y : X} (hy : y ∈ w.source) : w y = A.chart i (p y) := by
    change c i (v y) = _
    rw [hvp hy.1]
    rfl
  have hw : x ∈ w.source := by
    refine ⟨hv, ?_⟩
    change v x ∈ c'.source
    rw [hvp hv]
    have hh : c i (p x) ∈ c'.symm.source :=
      ⟨(c i).map_source hpx.1, (ball_subset_ball (by linarith [hr i])) hpx.2⟩
    exact (c i).left_inv hpx.1 ▸ c'.symm.map_source hh
  have hpre : IsPreconnected w.source := by
    change IsPreconnected w.symm.target
    rw [← w.symm.image_source_eq_target, show w.symm.source = w.target from rfl, hwt]
    apply (upperHalfPlane_ball_preconnected _ _).image
    exact w.continuousOn_symm.mono (by rw [hwt])
  obtain ⟨m, hm⟩ := A.local_development L hL i hpre
    (fun y hy => by
      rw [← hvp hy.1]
      exact hy.2.1.1) x hw
  let D := A.evaluate ∘ L
  let w' := w.transHomeomorph m.val
  have hD : w'.source.EqOn w' D := fun y hy =>
    (congrArg (mob m) (hwp hy)).trans (hm hy).symm
  obtain ⟨M, hM, hmM⟩ := m.property
  let k : ℍ ≃ᵢ ℍ :=
    { m.val.toEquiv with
      isometry_toFun := by
        change Isometry (fun z : ℍ => m.val z)
        simpa only [← hmM] using positive_gl_isometry M hM }
  have htarget : w'.target = ball (k (c i i)) (2 * r i) := by
    change m.val.symm ⁻¹' w.target = _
    rw [hwt]
    change k.symm ⁻¹' ball (c i i) (2 * r i) = _
    rw [k.symm.preimage_ball, IsometryEquiv.symm_symm]
  let V := ball (D x) ε
  have hV : V ⊆ w'.target := by
    intro y hy
    rw [htarget]
    have hh := mem_ball.mp hpx.2
    have hx' : D x = k (c i (p x)) := (hm hw)
    rw [← k.dist_eq] at hh
    rw [← hx'] at hh
    exact mem_ball.mpr ((dist_triangle y (D x) (k (c i i))).trans_lt (by
      have hyy := mem_ball.mp hy
      linarith))
  let E := (w'.symm.restrOpen V isOpen_ball).symm
  refine ⟨E, ?_, inter_eq_right.mpr hV, fun y hy => hD ?_⟩
  · have hx : w' x ∈ w'.symm.source ∩ V := by
      exact ⟨w'.map_source hw, hD hw ▸ mem_ball_self hε⟩
    exact w'.left_inv hw ▸ (w'.symm.restrOpen V isOpen_ball).map_source hx
  · exact hy.1

end MobiusAtlas
end MO311296

namespace MO311296
namespace MobiusAtlas

private theorem covering_t2 {S X : Type*} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace X] {p : X → S} (hp : IsCoveringMap p) : T2Space X := by
  constructor
  intro x y hxy
  by_cases h : p x = p y
  · exact hp.isSeparatedMap x y h hxy
  · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation h
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hp.continuous, hV.preimage hp.continuous, hx, hy,
      hUV.preimage p⟩

private theorem develop_homeomorph {S X : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (A : MobiusAtlas S) {p : X → S} (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ∃ E : X ≃ₜ ℍ, ∀ d : X ≃ₜ X, (∀ x, p (d x) = p x) →
      ∃ m : mobiusGroup, ∀ x, E (d x) = mob m (E x) := by
  classical
  let x₀ : X := Classical.arbitrary X
  letI : Nonempty S := ⟨p x₀⟩
  letI : T2Space X := covering_t2 hp
  obtain ⟨L, hL, hM⟩ := A.exists_development ⟨p, hp.continuous⟩
  let D := A.evaluate ∘ L
  have hD : IsCoveringMap D := A.cover_development hp hs L hL
  obtain ⟨k, ⟨hk, hright⟩, _⟩ :=
    hD.existsUnique_continuousMap_lifts (ContinuousMap.id ℍ) (D x₀) x₀ rfl
  have hleft : k ∘ D = id :=
    hD.eq_of_comp_eq (k.continuous.comp hD.continuous) continuous_id
      (funext fun x => congrFun hright (D x)) x₀ hk
  exact ⟨⟨⟨D, k, congrFun hleft, congrFun hright⟩, hD.continuous, k.continuous⟩, hM⟩

end MobiusAtlas
end MO311296

namespace MO311296

private theorem mobius_collision_subsingleton {m n : mobiusGroup} (hne : m ≠ n) :
    {z : ℍ | mob m z = mob n z}.Subsingleton := by
  intro z hz w hw
  obtain ⟨M, hM, he⟩ := (n⁻¹ * m : mobiusGroup).property
  have hfix (a : ℍ) (ha : mob m a = mob n a) : M • a = a := by
    rw [← he]
    change n.val.symm (m.val a) = a
    rw [show m.val a = n.val a from ha, n.val.symm_apply_apply]
  have hnc : M ∉ Subgroup.center _ := by
    intro hc
    have hId := forall_smul_eq_self_iff_mem_center.mpr hc
    apply hne
    apply Subtype.ext
    apply Homeomorph.ext
    intro a
    apply n.val.symm.injective
    rw [n.val.symm_apply_apply]
    exact (he a).trans (hId a)
  have hell := isElliptic_of_exists_smul_eq_self hM hnc ⟨z, hfix z hz⟩
  have h' (a : ℍ) := gl_smul_eq_self_iff_eq_fixedPt (z := a) hM hell
  exact ((h' z).mp (hfix z hz)).trans ((h' w).mp (hfix w hw)).symm

private theorem finite_mobius_branches {ι : Type*} [Finite ι]
    (m : ι → mobiusGroup) {k f : ℂ → ℍ} (hk : Continuous k)
    (hki : Function.Injective k) (hf : Continuous f)
    (h : ∀ z, ∃ i, f z = mob (m i) (k z)) :
    ∃ i, ∀ z, f z = mob (m i) (k z) := by
  classical
  let B (i j : ι) : Set ℂ :=
    if m i = m j then ∅ else {z | mob (m i) (k z) = mob (m j) (k z)}
  let V : Set ℂ := (⋃ i, ⋃ j, B i j)ᶜ
  have hB (i j : ι) : (B i j).Finite := by
    by_cases hij : m i = m j
    · simp [B, hij]
    · simp only [B, if_neg hij]
      exact (show {z | mob (m i) (k z) = mob (m j) (k z)}.Subsingleton from
        fun z hz w hw => hki (mobius_collision_subsingleton hij hz hw)).finite
  have hV : (⋃ i, ⋃ j, B i j).Countable :=
    (finite_iUnion fun i => finite_iUnion (hB i)).countable
  have hdim : 1 < Module.rank ℝ ℂ := Complex.rank_real_complex ▸ (by norm_num : (1 : Cardinal) < 2)
  have hVc : IsConnected V := hV.isConnected_compl_of_one_lt_rank hdim
  obtain ⟨z, hz⟩ := hVc.nonempty
  obtain ⟨i, hi⟩ := h z
  let C (i : ι) : Set ℂ := {z | f z = mob (m i) (k z)}
  let D : Set ℂ := ⋃ j : {j // m j ≠ m i}, C j
  have hC (i : ι) : IsClosed (C i) := isClosed_eq hf ((m i).val.continuous.comp hk)
  have hD : IsClosed D := isClosed_iUnion_of_finite fun j => hC j
  have hcover : V ⊆ C i ∪ D := by
    intro w _
    obtain ⟨j, hj⟩ := h w
    by_cases he : m j = m i
    · exact Or.inl (show f w = mob (m i) (k w) from he ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  have hdis : V ∩ (C i ∩ D) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro w ⟨hw, hi', hj'⟩
    obtain ⟨⟨j, hj⟩, hwj⟩ := mem_iUnion.mp hj'
    apply hw
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, by
      simp only [B, if_neg hj]
      exact hwj.symm.trans hi'⟩⟩
  have hsub : V ⊆ C i := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hVc.2 _ _ (hC i) hD hcover hdis with h₁ | h₂
    · exact h₁
    · exact (show z ∉ V ∩ (C i ∩ D) by simp [hdis]) ⟨hz, hi, h₂ hz⟩ |>.elim
  have hd : Dense V := hV.dense_compl ℝ
  exact ⟨i, fun w => (closure_minimal hsub (hC i)) (hd w)⟩

private theorem exists_mobius_neighborhood {U : Set ℍ} (hU : IsOpen U) {x : ℍ} (hx : x ∈ U)
    {ι : Type*} [Finite ι] (m : ι → mobiusGroup) {f : ℍ → ℍ} (hf : ContinuousOn f U)
    (h : ∀ z ∈ U, ∃ i, f z = mob (m i) z) :
    ∃ i W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ W.EqOn f (mob (m i)) := by
  have hU' := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU' (x : ℂ) ⟨x, hx, rfl⟩
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall (x : ℂ) r
  have he : e.target = Metric.ball (x : ℂ) r := OpenPartialHomeomorph.univBall_target _ hr
  let k := e.trans UpperHalfPlane.ofComplex
  have hmem (z : ℂ) : z ∈ k.source := by
    have hz : z ∈ e.source := by simp [e]
    exact ⟨hz, by
      obtain ⟨a, _, ha⟩ := hrU (he ▸ e.map_source hz)
      change e z ∈ UpperHalfPlane.ofComplex.source
      rw [← ha]
      unfold UpperHalfPlane.ofComplex
      change (a : ℂ) ∈ (UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph _).target
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact mem_range_self a⟩
  have hsrc : k.source = univ := eq_univ_of_forall hmem
  have hk := k.isOpenEmbedding hsrc
  have hmaps : MapsTo k univ U := by
    intro z _
    have hz := (hmem z).1
    obtain ⟨a, ha, ha'⟩ := hrU (he ▸ e.map_source hz)
    change UpperHalfPlane.ofComplex (e z) ∈ U
    rw [← ha', UpperHalfPlane.ofComplex_apply]
    exact ha
  have hc : Continuous (f ∘ k) :=
    continuousOn_univ.mp (hf.comp hk.continuous.continuousOn hmaps)
  obtain ⟨i, hi⟩ := finite_mobius_branches m hk.continuous hk.injective hc
    (fun z => h (k z) (hmaps (mem_univ z)))
  have hkx : k 0 = x := by
    change UpperHalfPlane.ofComplex (OpenPartialHomeomorph.univBall (x : ℂ) r 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero, UpperHalfPlane.ofComplex_apply]
  exact ⟨i, range k, hk.isOpen_range, ⟨0, hkx⟩,
    (fun a ⟨z, hz⟩ => hz ▸ hmaps (mem_univ z)),
    (fun a ⟨z, hz⟩ => hz ▸ hi z)⟩

private theorem changeAt_of_finite {S : Type*} [TopologicalSpace S]
    (e e' : OpenPartialHomeomorph S ℍ) {x : S} (hx : x ∈ e.source ∩ e'.source)
    {ι : Type*} [Finite ι] (m : ι → mobiusGroup)
    (hm : ∀ a ∈ e.source ∩ e'.source, ∃ i, e' a = mob (m i) (e a)) :
    ∃ n, ChangeAt e e' x n := by
  let P := e.source ∩ e'.source
  let U := e '' P
  have hP : IsOpen P := e.open_source.inter e'.open_source
  have hU : IsOpen U := e.isOpen_image_of_subset_source hP inter_subset_left
  have hUt : U ⊆ e.target := image_subset_iff.mpr fun _ ha => e.map_source ha.1
  have hmap : MapsTo e.symm U e'.source := by
    rintro _ ⟨a, ha, rfl⟩
    change e.symm (e a) ∈ e'.source
    rw [e.left_inv ha.1]
    exact ha.2
  have hc : ContinuousOn (e' ∘ e.symm) U :=
    e'.continuousOn_toFun.comp (e.continuousOn_symm.mono hUt) hmap
  have h' (z : ℍ) (hz : z ∈ U) : ∃ i, e' (e.symm z) = mob (m i) z := by
    obtain ⟨a, ha, rfl⟩ := hz
    rw [e.left_inv ha.1]
    exact hm a ha
  obtain ⟨i, W, hW, hex, hWU, he⟩ :=
    exists_mobius_neighborhood hU (mem_image_of_mem e hx) m hc h'
  let V := P ∩ e ⁻¹' W
  have hV : IsOpen V := (e.continuousOn_toFun.mono (show P ⊆ e.source from inter_subset_left))
    |>.isOpen_inter_preimage hP hW
  refine ⟨m i, V, hV, ⟨hx, hex⟩, inter_subset_left, fun a ha => ?_⟩
  have hh := he ha.2
  change e' (e.symm (e a)) = mob (m i) (e a) at hh
  rw [e.left_inv ha.1.1] at hh
  exact hh.symm

private theorem atlas_of_finite_pieces {P S : Type*} [TopologicalSpace S]
    {q : P → S} (hq : Function.Surjective q) (φ : P → ℍ)
    (h : ∀ x : S, ∃ (e : OpenPartialHomeomorph S ℍ) (n : ℕ) (m : Fin n → mobiusGroup),
      x ∈ e.source ∧ ∀ a : P, q a ∈ e.source → ∃ i, e (q a) = mob (m i) (φ a)) :
    Nonempty (MobiusAtlas S) := by
  classical
  choose e n m hx hpiece using h
  refine ⟨⟨e, hx, fun i j x hix => ?_⟩⟩
  apply changeAt_of_finite (e i) (e j) hix
    (fun ij : Fin (n i) × Fin (n j) => m j ij.2 * (m i ij.1)⁻¹)
  intro a ha
  obtain ⟨p, rfl⟩ := hq a
  obtain ⟨a, ha'⟩ := hpiece i p ha.1
  obtain ⟨b, hb'⟩ := hpiece j p ha.2
  refine ⟨(a, b), ?_⟩
  rw [ha', hb']
  change (m j b).val (φ p) = (m j b).val ((m i a).val.symm ((m i a).val (φ p)))
  rw [(m i a).val.symm_apply_apply]

end MO311296

namespace MO311296

private theorem openEmbedding_restrict_interior {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → B} (hf : IsEmbedding f) {W : Set A} (hW : IsOpen W)
    (hi : W ⊆ f ⁻¹' interior (range f)) :
    IsOpenEmbedding (f ∘ (Subtype.val : W → A)) := by
  refine ⟨hf.comp IsEmbedding.subtypeVal, ?_⟩
  obtain ⟨U, hU, he⟩ := hf.isInducing.isOpen_iff.mp hW
  have hr : range (f ∘ (Subtype.val : W → A)) = U ∩ interior (range f) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(show (a : A) ∈ f ⁻¹' U by rw [he]; exact a.property), hi a.property⟩
    · rintro ⟨hx, hx'⟩
      obtain ⟨a, rfl⟩ := interior_subset hx'
      refine ⟨⟨a, ?_⟩, rfl⟩
      rw [← he]
      exact hx
  rw [hr]
  exact hU.inter isOpen_interior

private theorem compact_graph_chart {S Y : Type*} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace Y] [T2Space Y]
    {G : Set (S × Y)} (hG : IsCompact G)
    (h₁ : InjOn Prod.fst G) (h₂ : InjOn Prod.snd G)
    {x : S} {y : Y} (hxy : (x, y) ∈ G)
    (hx : x ∈ interior (Prod.fst '' G)) (hy : y ∈ interior (Prod.snd '' G)) :
    ∃ e : OpenPartialHomeomorph S Y, x ∈ e.source ∧ ∀ a ∈ e.source, (a, e a) ∈ G := by
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let f₁ : G → S := fun a => a.val.1
  let f₂ : G → Y := fun a => a.val.2
  have hf₁ : IsClosedEmbedding f₁ := (continuous_fst.comp continuous_subtype_val).isClosedEmbedding
    (fun a b h => Subtype.ext (h₁ a.property b.property h))
  have hf₂ : IsClosedEmbedding f₂ := (continuous_snd.comp continuous_subtype_val).isClosedEmbedding
    (fun a b h => Subtype.ext (h₂ a.property b.property h))
  let W : Set G := f₁ ⁻¹' interior (Prod.fst '' G) ∩ f₂ ⁻¹' interior (Prod.snd '' G)
  have hW : IsOpen W := (isOpen_interior.preimage hf₁.continuous).inter
    (isOpen_interior.preimage hf₂.continuous)
  let w₀ : W := ⟨⟨(x, y), hxy⟩, ⟨hx, hy⟩⟩
  letI : Nonempty W := ⟨w₀⟩
  let j₁ : W → S := f₁ ∘ Subtype.val
  let j₂ : W → Y := f₂ ∘ Subtype.val
  have hr₁ : range f₁ = Prod.fst '' G := by
    ext a
    exact ⟨fun ⟨b, hb⟩ => ⟨b.val, b.property, hb⟩,
      fun ⟨b, hb, he⟩ => ⟨⟨b, hb⟩, he⟩⟩
  have hr₂ : range f₂ = Prod.snd '' G := by
    ext a
    exact ⟨fun ⟨b, hb⟩ => ⟨b.val, b.property, hb⟩,
      fun ⟨b, hb, he⟩ => ⟨⟨b, hb⟩, he⟩⟩
  have he₁' : IsOpenEmbedding j₁ := openEmbedding_restrict_interior hf₁.isEmbedding hW
    (fun _ ha => by rw [hr₁]; exact ha.1)
  have he₂' : IsOpenEmbedding j₂ := openEmbedding_restrict_interior hf₂.isEmbedding hW
    (fun _ ha => by rw [hr₂]; exact ha.2)
  let u₁ := he₁'.toOpenPartialHomeomorph j₁
  let u₂ := he₂'.toOpenPartialHomeomorph j₂
  have hu₂ : u₂.source = univ := he₂'.toOpenPartialHomeomorph_source j₂
  have ht₁ : u₁.target = range j₁ := he₁'.toOpenPartialHomeomorph_target j₁
  let e := u₁.symm.trans u₂
  refine ⟨e, ?_, fun a ha => ?_⟩
  · change x ∈ u₁.target ∧ u₁.symm x ∈ u₂.source
    exact ⟨ht₁.symm ▸ ⟨w₀, rfl⟩, hu₂.symm ▸ mem_univ _⟩
  · have hh : u₁ (u₁.symm a) = a := u₁.right_inv ha.1
    have hg : (u₁ (u₁.symm a), u₂ (u₁.symm a)) ∈ G := (u₁.symm a).val.property
    rw [hh] at hg
    exact hg

private theorem finite_pieces_chart {P S : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [T2Space S] {q : P → S}
    (hq : Continuous q) (hqs : Function.Surjective q) (hqc : IsClosedMap q)
    {φ : P → ℍ} (hφ : Continuous φ) {I : Type*} [Finite I]
    (K : I → Set P) (hK : ∀ i, IsCompact (K i)) (m : I → mobiusGroup)
    (heq : ∀ i j a b, a ∈ K i → b ∈ K j →
      (q a = q b ↔ mob (m i) (φ a) = mob (m j) (φ b)))
    {x : S} {y : ℍ}
    (hx : q ⁻¹' {x} ⊆ interior (⋃ i, K i))
    (hy : y ∈ interior (⋃ i, (mob (m i) ∘ φ) '' K i))
    (hxy : ∃ i a, a ∈ K i ∧ q a = x ∧ mob (m i) (φ a) = y) :
    ∃ e : OpenPartialHomeomorph S ℍ, x ∈ e.source ∧
      ∀ a : P, q a ∈ e.source → ∃ i, a ∈ K i ∧ e (q a) = mob (m i) (φ a) := by
  let W := ⋃ i, K i
  let G : Set (S × ℍ) := ⋃ i, (fun a => (q a, mob (m i) (φ a))) '' K i
  have hG : IsCompact G := isCompact_iUnion fun i => (hK i).image
    (hq.prodMk ((m i).val.continuous.comp hφ))
  have hf : Prod.fst '' G = q '' W := by
    simp only [G, W, image_iUnion, image_image, Function.comp_def]
  have hs : Prod.snd '' G = ⋃ i, (mob (m i) ∘ φ) '' K i := by
    simp only [G, image_iUnion, image_image, Function.comp_def]
  let U := (q '' (interior W)ᶜ)ᶜ
  have hU : IsOpen U := (hqc _ isOpen_interior.isClosed_compl).isOpen_compl
  have hxU : x ∈ U := fun ⟨a, ha, hax⟩ => ha (hx hax)
  have hUW : U ⊆ q '' W := by
    intro a ha
    obtain ⟨p, rfl⟩ := hqs a
    refine ⟨p, interior_subset ?_, rfl⟩
    by_contra hp
    exact ha ⟨p, hp, rfl⟩
  have h₁ : InjOn Prod.fst G := by
    intro a ha b hb h
    obtain ⟨i, hi⟩ := mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := mem_iUnion.mp hb
    obtain ⟨a, ha', rfl⟩ := hi
    obtain ⟨b, hb', rfl⟩ := hj
    exact Prod.ext h ((heq i j a b ha' hb').mp h)
  have h₂ : InjOn Prod.snd G := by
    intro a ha b hb h
    obtain ⟨i, hi⟩ := mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := mem_iUnion.mp hb
    obtain ⟨a, ha', rfl⟩ := hi
    obtain ⟨b, hb', rfl⟩ := hj
    exact Prod.ext ((heq i j a b ha' hb').mpr h) h
  obtain ⟨i, a, ha, rfl, rfl⟩ := hxy
  have hxy : (q a, mob (m i) (φ a)) ∈ G := mem_iUnion.mpr ⟨i, a, ha, rfl⟩
  obtain ⟨e, he, heG⟩ := compact_graph_chart hG h₁ h₂ hxy
    (hf.symm ▸ interior_maximal hUW hU hxU) (hs.symm ▸ hy)
  let e' := e.restrOpen U hU
  refine ⟨e', ⟨he, hxU⟩, fun b hb => ?_⟩
  have hbW : b ∈ W := interior_subset (by
    by_contra hbi
    exact hb.2 ⟨b, hbi, rfl⟩)
  obtain ⟨j, hj⟩ := mem_iUnion.mp hbW
  have hjG : (q b, mob (m j) (φ b)) ∈ G := mem_iUnion.mpr ⟨j, b, hj, rfl⟩
  exact ⟨j, hj, congrArg Prod.snd (h₁ (heG _ hb.1) hjG rfl)⟩

end MO311296

end

section
open Set Topology OMA.S_mo_311296

namespace MO311296

private def side (g : ℕ) (i : Fin g) (j : Fin 4) (t : unitInterval) :
    PolygonCoordinates g :=
  boundaryPoint g (4 * (i.val : ℝ) + (j.val : ℝ) + t)

private def vertex (g : ℕ) : Set (PolygonCoordinates g) :=
  Set.range fun ij : Fin g × Fin 4 => side g ij.1 ij.2 0

private def mate (j : Fin 4) : Fin 4 := j + 2

private theorem mate_mate (j : Fin 4) : mate (mate j) = j := by
  fin_cases j <;> decide

private theorem side_tag_lt (g : ℕ) (i : Fin g) (j : Fin 4) :
    4 * i.val + j.val < 4 * g := by omega

private theorem side_angle_mem (g : ℕ) (i : Fin g) (j : Fin 4) (t : unitInterval)
    (ht : (t : ℝ) < 1) :
    4 * (i.val : ℝ) + (j.val : ℝ) + t ∈ Ico 0 (0 + 4 * (g : ℝ)) := by
  have h : 4 * i.val + j.val + 1 ≤ 4 * g := by
    have := side_tag_lt g i j
    omega
  have h' : (4 * (i.val : ℝ) + (j.val : ℝ) + 1) ≤ 4 * (g : ℝ) := by exact_mod_cast h
  exact ⟨by positivity [t.property.1], by linarith⟩

private theorem side_inj (g : ℕ) [Fact (0 < 4 * (g : ℝ))]
    {i i' : Fin g} {j j' : Fin 4} {t t' : unitInterval}
    (ht : (t : ℝ) < 1) (ht' : (t' : ℝ) < 1)
    (h : side g i j t = side g i' j' t') : i = i' ∧ j = j' ∧ t = t' := by
  have ha := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (side_angle_mem g i j t ht) (side_angle_mem g i' j' t' ht')).mp (congrArg Prod.snd h)
  have hN : 4 * i.val + j.val = 4 * i'.val + j'.val := by
    have h1 : t.val ≥ 0 := t.property.1
    have h2 : t'.val ≥ 0 := t'.property.1
    rcases lt_trichotomy (4 * i.val + j.val) (4 * i'.val + j'.val) with hh | hh | hh
    · have h1' : (4 * (i.val : ℝ) + (j.val : ℝ) + 1) ≤
          4 * (i'.val : ℝ) + (j'.val : ℝ) := by
        exact_mod_cast (show 4 * i.val + j.val + 1 ≤ 4 * i'.val + j'.val by omega)
      exfalso
      linarith
    · exact hh
    · have h2' : (4 * (i'.val : ℝ) + (j'.val : ℝ) + 1) ≤
          4 * (i.val : ℝ) + (j.val : ℝ) := by
        exact_mod_cast (show 4 * i'.val + j'.val + 1 ≤ 4 * i.val + j.val by omega)
      exfalso
      linarith
  have hi : i = i' := Fin.ext (by omega)
  have hj : j = j' := Fin.ext (by omega)
  subst i' j'
  exact ⟨rfl, rfl, Subtype.ext (by linarith)⟩

private theorem boundary_period (g : ℕ) : boundaryPoint g (4 * (g : ℝ)) = boundaryPoint g 0 := by
  change (1, ((4 * (g : ℝ) : ℝ) : AddCircle (4 * (g : ℝ)))) =
    (1, ((0 : ℝ) : AddCircle (4 * (g : ℝ))))
  rw [AddCircle.coe_zero, AddCircle.coe_period]

private theorem side_one_vertex (g : ℕ) (i : Fin g) (j : Fin 4) :
    side g i j 1 ∈ vertex g := by
  by_cases hj : j.val + 1 < 4
  · refine ⟨(i, ⟨j.val + 1, hj⟩), ?_⟩
    simp only [side, show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl, Nat.cast_add, Nat.cast_one]
    apply congrArg (boundaryPoint g)
    ring
  · have hj' : j.val = 3 := by omega
    by_cases hi : i.val + 1 < g
    · refine ⟨(⟨i.val + 1, hi⟩, 0), ?_⟩
      simp only [side, hj', Fin.val_zero, show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      apply congrArg (boundaryPoint g)
      norm_num <;> ring
    · have hi' : i.val + 1 = g := by omega
      let i0 : Fin g := ⟨0, i.isLt |> Nat.zero_lt_of_lt⟩
      refine ⟨(i0, 0), ?_⟩
      have hg : (i.val : ℝ) + 1 = g := by exact_mod_cast hi'
      simp only [side, hj', i0, Fin.val_zero, show ((1 : unitInterval) : ℝ) = 1 from rfl,
        show ((0 : unitInterval) : ℝ) = 0 from rfl, Nat.cast_zero, add_zero, mul_zero, Nat.cast_ofNat]
      rw [show 4 * (i.val : ℝ) + 3 + 1 = 4 * (g : ℝ) by linarith, boundary_period]

private theorem side_vertex_iff (g : ℕ) [Fact (0 < 4 * (g : ℝ))]
    (i : Fin g) (j : Fin 4) (t : unitInterval) :
    side g i j t ∈ vertex g ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨⟨i', j'⟩, h⟩
    by_cases h1 : t = 1
    · exact Or.inr h1
    have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he => h1 (Subtype.ext he))
    exact Or.inl (side_inj g ht (by norm_num) h.symm).2.2
  · rintro (rfl | rfl)
    · exact ⟨(i, j), rfl⟩
    · exact side_one_vertex g i j

private theorem symm_endpoint (t : unitInterval) :
    (unitInterval.symm t = 0 ∨ unitInterval.symm t = 1) ↔ t = 0 ∨ t = 1 := by
  simp only [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]

private theorem side_mate_sound (g : ℕ) (i : Fin g) (j : Fin 4) (t : unitInterval) :
    (Quot.mk (PolygonGluing g) (side g i j t)) =
      Quot.mk _ (side g i (mate j) (unitInterval.symm t)) := by
  have h0 (t : unitInterval) :
      Quot.mk (PolygonGluing g) (side g i 0 t) = Quot.mk _ (side g i 2 (unitInterval.symm t)) := by
    convert Quot.sound (PolygonGluing.first i t) using 2
    · simp [side]
    · simp only [side, unitInterval.coe_symm_eq]
      apply congrArg (boundaryPoint g)
      norm_num <;> ring
  have h1 (t : unitInterval) :
      Quot.mk (PolygonGluing g) (side g i 1 t) = Quot.mk _ (side g i 3 (unitInterval.symm t)) := by
    convert Quot.sound (PolygonGluing.second i t) using 2
    · simp [side]
    · simp only [side, unitInterval.coe_symm_eq]
      apply congrArg (boundaryPoint g)
      norm_num <;> ring
  fin_cases j
  · exact h0 t
  · exact h1 t
  · change Quot.mk _ (side g i 2 t) = Quot.mk _ (side g i 0 (unitInterval.symm t))
    simpa only [unitInterval.symm_symm] using (h0 (unitInterval.symm t)).symm
  · change Quot.mk _ (side g i 3 t) = Quot.mk _ (side g i 1 (unitInterval.symm t))
    simpa only [unitInterval.symm_symm] using (h1 (unitInterval.symm t)).symm

private theorem vertex_block_sound (g : ℕ) (i : Fin g) :
    ∀ j : Fin 4, Quot.mk (PolygonGluing g) (side g i j 0) =
      Quot.mk _ (side g i 0 0) := by
  have h0 := Quot.sound (PolygonGluing.first i 0)
  have h1 := Quot.sound (PolygonGluing.first i 1)
  have h2 := Quot.sound (PolygonGluing.second i 1)
  simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl, add_zero, sub_zero] at h0 h1 h2
  rw [show 4 * (i.val : ℝ) + 3 - 1 = 4 * (i.val : ℝ) + 2 by ring] at h1
  rw [show 4 * (i.val : ℝ) + 1 + 1 = 4 * (i.val : ℝ) + 2 by ring,
      show 4 * (i.val : ℝ) + 4 - 1 = 4 * (i.val : ℝ) + 3 by ring] at h2
  intro j
  fin_cases j
  · rfl
  · simpa [side] using h1.trans (h2.trans h0.symm)
  · simpa [side] using h2.trans h0.symm
  · simpa [side] using h0.symm

private theorem vertex_next_sound (g : ℕ) (i : Fin g) (hi : i.val + 1 < g) :
    Quot.mk (PolygonGluing g) (side g ⟨i.val + 1, hi⟩ 0 0) =
      Quot.mk _ (side g i 0 0) := by
  have h := Quot.sound (PolygonGluing.second i 0)
  have he : 4 * ((i.val + 1 : ℕ) : ℝ) = 4 * (i.val : ℝ) + 4 := by push_cast; ring
  exact (by
    simpa only [side, Fin.val_zero, Fin.val_one, show ((0 : unitInterval) : ℝ) = 0 from rfl,
      Nat.cast_zero, Nat.cast_one, add_zero, he, sub_zero] using h.symm :
      Quot.mk (PolygonGluing g) (side g ⟨i.val + 1, hi⟩ 0 0) = Quot.mk _ (side g i 1 0)).trans
    (vertex_block_sound g i 1)

private theorem vertex_sound (g : ℕ) {x y : PolygonCoordinates g}
    (hx : x ∈ vertex g) (hy : y ∈ vertex g) :
    Quot.mk (PolygonGluing g) x = Quot.mk _ y := by
  rcases hx with ⟨⟨i, j⟩, rfl⟩
  rcases hy with ⟨⟨i', j'⟩, rfl⟩
  let i0 : Fin g := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hA (n : ℕ) (hn : n < g) :
      Quot.mk (PolygonGluing g) (side g ⟨n, hn⟩ 0 0) = Quot.mk _ (side g i0 0 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (vertex_next_sound g ⟨n, by omega⟩ hn).trans (ih (by omega))
  exact ((vertex_block_sound g i j).trans (hA i.val i.isLt)).trans
    (((vertex_block_sound g i' j').trans (hA i'.val i'.isLt)).symm)


private def surfaceRel (g : ℕ) (x y : PolygonCoordinates g) : Prop :=
  x = y ∨ (x.1 = 0 ∧ y.1 = 0) ∨ (x ∈ vertex g ∧ y ∈ vertex g) ∨
    ∃ (i : Fin g) (j : Fin 4) (t : unitInterval),
      x = side g i j t ∧ y = side g i (mate j) (unitInterval.symm t)

private theorem vertex_radius {g : ℕ} {x : PolygonCoordinates g} (h : x ∈ vertex g) :
    x.1 = 1 := by
  obtain ⟨_, rfl⟩ := h
  rfl

private theorem side_mate_vertex (g : ℕ) [Fact (0 < 4 * (g : ℝ))]
    (i : Fin g) (j : Fin 4) (t : unitInterval) :
    side g i (mate j) (unitInterval.symm t) ∈ vertex g ↔ side g i j t ∈ vertex g := by
  rw [side_vertex_iff, side_vertex_iff, symm_endpoint]

private theorem surfaceRel_symm (g : ℕ) {x y : PolygonCoordinates g} :
    surfaceRel g x y → surfaceRel g y x := by
  rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨i, j, t, rfl, rfl⟩)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨h', h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h', h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, mate j, unitInterval.symm t, rfl, by
      rw [mate_mate, unitInterval.symm_symm]⟩))

private theorem surfaceRel_center (g : ℕ) {x y : PolygonCoordinates g}
    (h : surfaceRel g x y) (hx : x.1 = 0) : y.1 = 0 := by
  rcases h with rfl | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, rfl, _⟩
  · exact hx
  · exact h
  · exact (one_ne_zero ((vertex_radius h).symm.trans hx)).elim
  · exact (one_ne_zero hx).elim

private theorem surfaceRel_vertex (g : ℕ) [Fact (0 < 4 * (g : ℝ))]
    {x y : PolygonCoordinates g} (h : surfaceRel g x y) (hx : x ∈ vertex g) :
    y ∈ vertex g := by
  rcases h with rfl | ⟨h, _⟩ | ⟨_, h⟩ | ⟨i, j, t, rfl, rfl⟩
  · exact hx
  · exact (one_ne_zero ((vertex_radius hx).symm.trans h)).elim
  · exact h
  · exact (side_mate_vertex g i j t).mpr hx

private theorem surfaceRel_trans (g : ℕ) [Fact (0 < 4 * (g : ℝ))]
    {x y z : PolygonCoordinates g} (hxy : surfaceRel g x y) (hyz : surfaceRel g y z) :
    surfaceRel g x z := by
  rcases hxy with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨i, j, t, rfl, rfl⟩
  · exact hyz
  · exact Or.inr (Or.inl ⟨hx, surfaceRel_center g hyz hy⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx, surfaceRel_vertex g hyz hy⟩))
  · by_cases hv : side g i (mate j) (unitInterval.symm t) ∈ vertex g
    · exact Or.inr (Or.inr (Or.inl
        ⟨(side_mate_vertex g i j t).mp hv, surfaceRel_vertex g hyz hv⟩))
    · rcases hyz with rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨i', j', t', h, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨i, j, t, rfl, rfl⟩))
      · exact (one_ne_zero h).elim
      · exact (hv h).elim
      · have hlt {i : Fin g} {j : Fin 4} {v : unitInterval}
            (hh : side g i j v ∉ vertex g) : (v : ℝ) < 1 :=
          lt_of_le_of_ne v.property.2 (fun e => hh (by
            have he : v = 1 := Subtype.ext e
            simpa only [he] using side_one_vertex g i j))
        obtain ⟨rfl, rfl, rfl⟩ := side_inj g (hlt hv) (hlt (h ▸ hv)) h
        exact Or.inl (by rw [mate_mate, unitInterval.symm_symm])

private theorem surfaceRel_gluing (g : ℕ) {x y : PolygonCoordinates g}
    (h : PolygonGluing g x y) : surfaceRel g x y := by
  cases h with
  | center a b => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | first i t =>
    refine Or.inr (Or.inr (Or.inr ⟨i, 0, t, ?_, ?_⟩))
    · simp [side]
    · change boundaryPoint g (4 * (i.val : ℝ) + 3 - (t : ℝ)) = side g i 2 (unitInterval.symm t)
      simp only [side, unitInterval.coe_symm_eq]
      congr 1
      norm_num
      ring
  | second i t =>
    refine Or.inr (Or.inr (Or.inr ⟨i, 1, t, ?_, ?_⟩))
    · simp [side]
    · change boundaryPoint g (4 * (i.val : ℝ) + 4 - (t : ℝ)) = side g i 3 (unitInterval.symm t)
      simp only [side, unitInterval.coe_symm_eq]
      congr 1
      norm_num
      ring

private theorem surfaceRel_iff (g : ℕ) [Fact (0 < 4 * (g : ℝ))]
    (x y : PolygonCoordinates g) :
    Quot.mk (PolygonGluing g) x = Quot.mk _ y ↔ surfaceRel g x y := by
  constructor
  · intro h
    have he := Quot.eq.mp h
    clear h
    induction he with
    | rel _ _ h => exact surfaceRel_gluing g h
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => exact surfaceRel_symm g ih
    | trans _ _ _ _ _ ih ih' => exact surfaceRel_trans g ih ih'
  · rintro (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨i, j, t, rfl, rfl⟩)
    · rfl
    · rcases x with ⟨xr, xa⟩
      rcases y with ⟨yr, ya⟩
      change xr = 0 at hx
      change yr = 0 at hy
      subst xr yr
      exact Quot.sound (.center xa ya)
    · exact vertex_sound g hx hy
    · exact side_mate_sound g i j t

private theorem continuous_side (g : ℕ) (i : Fin g) (j : Fin 4) :
    Continuous (side g i j) := by
  change Continuous (fun t : unitInterval => ((1 : unitInterval),
    (↑((4 * (i.val : ℝ) + (j.val : ℝ) + (t : ℝ)) : ℝ) : AddCircle (4 * (g : ℝ)))))
  apply continuous_const.prodMk
  apply (AddCircle.continuous_mk' _).comp
  exact continuous_const.add continuous_subtype_val

private theorem closed_surfaceRel (g : ℕ) [Fact (0 < 4 * (g : ℝ))] :
    IsClosed {z : PolygonCoordinates g × PolygonCoordinates g | surfaceRel g z.1 z.2} := by
  let C : Set (PolygonCoordinates g) := Prod.fst ⁻¹' {0}
  let E (i : Fin g) (j : Fin 4) : Set (PolygonCoordinates g × PolygonCoordinates g) :=
    range fun t : unitInterval => (side g i j t, side g i (mate j) (unitInterval.symm t))
  have hC : IsClosed C := isClosed_singleton.preimage continuous_fst
  have hV : IsClosed (vertex g) := (Set.finite_range _).isClosed
  have hE (i : Fin g) (j : Fin 4) : IsClosed (E i j) :=
    (isCompact_range ((continuous_side g i j).prodMk
      ((continuous_side g i (mate j)).comp unitInterval.continuous_symm))).isClosed
  have heq : {z : PolygonCoordinates g × PolygonCoordinates g | surfaceRel g z.1 z.2} =
      {z | z.1 = z.2} ∪ C ×ˢ C ∪ (vertex g) ×ˢ (vertex g) ∪ (⋃ i, ⋃ j, E i j) := by
    ext ⟨x, y⟩
    simp only [mem_setOf_eq, surfaceRel, mem_union, mem_prod, C, mem_preimage,
      mem_singleton_iff, mem_iUnion, E, mem_range, Prod.mk.injEq]
    tauto
  rw [heq]
  exact (((isClosed_eq continuous_fst continuous_snd).union (hC.prod hC)).union
    (hV.prod hV)).union (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite (hE i))

private theorem quotient_closed_of_closedRel {P S : Type*}
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [TopologicalSpace S]
    {q : P → S} (hq : IsQuotientMap q)
    (hrel : IsClosed {z : P × P | q z.1 = q z.2}) :
    IsClosedMap q := by
  intro C hC
  apply hq.isCoinducing.isClosed_preimage.mp
  have hpre : q ⁻¹' (q '' C) =
      Prod.fst '' ({z : P × P | q z.1 = q z.2} ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · rintro ⟨y, hy, hy'⟩
      exact ⟨(x, y), ⟨hy'.symm, hy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨h, hy⟩, rfl⟩
      exact ⟨y, hy, h.symm⟩
  rw [hpre]
  exact ((hrel.inter (hC.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

private theorem quotient_t2_of_closedRel {P S : Type*}
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [TopologicalSpace S]
    {q : P → S} (hq : IsQuotientMap q)
    (hrel : IsClosed {z : P × P | q z.1 = q z.2}) : T2Space S := by
  have hcl := quotient_closed_of_closedRel hq hrel
  have hfiber (x : S) : IsClosed (q ⁻¹' {x}) := by
    obtain ⟨a, rfl⟩ := hq.surjective x
    exact hrel.preimage (continuous_id.prodMk continuous_const)
  constructor
  intro x y hxy
  have hdis : Disjoint (q ⁻¹' {x}) (q ⁻¹' {y}) :=
    disjoint_singleton.mpr hxy |>.preimage q
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := normal_separation (hfiber x) (hfiber y) hdis
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hcl _ hU.isClosed_compl).isOpen_compl,
    (hcl _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨a, ha, he⟩
    exact ha (hxU he)
  · rintro ⟨a, ha, he⟩
    exact ha (hyV he)
  · refine disjoint_left.mpr fun z hz h'z => ?_
    obtain ⟨a, rfl⟩ := hq.surjective z
    exact disjoint_left.mp hUV (by
      by_contra ha
      exact hz ⟨a, ha, rfl⟩) (by
      by_contra ha
      exact h'z ⟨a, ha, rfl⟩)

private theorem genusSurface_t2 (g : ℕ) [Fact (0 < 4 * (g : ℝ))] :
    T2Space (GenusSurface g) := by
  apply quotient_t2_of_closedRel (P := PolygonCoordinates g) isQuotientMap_quot_mk
  convert closed_surfaceRel g using 1
  ext ⟨a, b⟩
  exact surfaceRel_iff g a b

private theorem open_edge_fiber (g : ℕ) [Fact (0 < 4 * (g : ℝ))]
    (i : Fin g) (j : Fin 4) (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    Quot.mk (PolygonGluing g) ⁻¹' {Quot.mk _ (side g i j t)} =
      {side g i j t, side g i (mate j) (unitInterval.symm t)} := by
  ext b
  change Quot.mk (PolygonGluing g) b = Quot.mk _ (side g i j t) ↔ _
  rw [eq_comm, surfaceRel_iff]
  have hv : side g i j t ∉ vertex g :=
    fun h => ((side_vertex_iff g i j t).mp h).elim h₀ h₁
  constructor
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨i', j', t', he, rfl⟩)
    · exact Or.inl rfl
    · exact (one_ne_zero h).elim
    · exact (hv h).elim
    · have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e => h₁ (Subtype.ext e))
      have ht' : (t' : ℝ) < 1 := lt_of_le_of_ne t'.property.2 (fun e => hv
        (he ▸ (side_vertex_iff g i' j' t').mpr (Or.inr (Subtype.ext e))))
      obtain ⟨rfl, rfl, rfl⟩ := side_inj g ht ht' he
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, t, rfl, rfl⟩))

private theorem vertex_fiber (g : ℕ) [Fact (0 < 4 * (g : ℝ))]
    (a : PolygonCoordinates g) (ha : a ∈ vertex g) :
    Quot.mk (PolygonGluing g) ⁻¹' {Quot.mk _ a} = vertex g := by
  ext b
  change Quot.mk (PolygonGluing g) b = Quot.mk _ a ↔ _
  rw [eq_comm, surfaceRel_iff]
  exact ⟨fun h => surfaceRel_vertex g h ha, fun hb => Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))⟩

end MO311296

end

open Set Topology OMA.S_mo_311296

namespace MO311296

variable {G : Type*} [Group G]

private abbrev cent (a : G) := Subgroup.centralizer ({a} : Set G)

private theorem mem_cent {a b : G} : b ∈ cent a ↔ Commute b a :=
  Subgroup.mem_centralizer_singleton_iff

private def CyclicCentralizers (G : Type*) [Group G] :=
  ∀ a : G, a ≠ 1 → ∃ r : G, cent a = Subgroup.zpowers r

private theorem commute_of_commute_same (H : CyclicCentralizers G)
    {a b c : G} (ha : a ≠ 1) (hb : Commute b a) (hc : Commute c a) : Commute b c := by
  obtain ⟨r, hr⟩ := H a ha
  have hb' : b ∈ Subgroup.zpowers r := hr ▸ mem_cent.mpr hb
  have hc' : c ∈ Subgroup.zpowers r := hr ▸ mem_cent.mpr hc
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb'
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc'
  exact (Commute.refl r).zpow_zpow i j

private theorem cent_eq_of_commute (H : CyclicCentralizers G)
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (h : Commute a b) : cent a = cent b := by
  ext x
  simp only [mem_cent]
  exact ⟨fun hx => commute_of_commute_same H ha hx h.symm,
    fun hx => commute_of_commute_same H hb hx h⟩

private theorem cent_conj (d a : G) :
    (cent a).map (MulAut.conj d).toMonoidHom = cent (MulAut.conj d a) := by
  ext x
  change (∃ y ∈ cent a, MulAut.conj d y = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_cent.mpr ((mem_cent.mp hy).map (MulAut.conj d).toMonoidHom)
  · intro hx
    refine ⟨(MulAut.conj d).symm x, mem_cent.mpr ?_, (MulAut.conj d).apply_symm_apply x⟩
    have hh := (mem_cent.mp hx).map (MulAut.conj d).symm.toMonoidHom
    change Commute ((MulAut.conj d).symm x) ((MulAut.conj d).symm (MulAut.conj d a)) at hh
    simpa only [MulEquiv.symm_apply_apply] using hh

private theorem conj_eq_self_of_commute
    (hord : ∀ a : G, a ≠ 1 → ¬ IsOfFinOrder a) (H : CyclicCentralizers G)
    {a d : G} (ha : a ≠ 1) (h : Commute (MulAut.conj d a) a) : Commute d a := by
  obtain ⟨r, hr⟩ := H a ha
  have hdac : MulAut.conj d a ≠ 1 := by
    rw [← (MulAut.conj d).map_one, ne_eq, (MulAut.conj d).injective.eq_iff]
    exact ha
  have hmap : (Subgroup.zpowers r).map (MulAut.conj d).toMonoidHom = Subgroup.zpowers r := by
    rw [← hr, cent_conj, cent_eq_of_commute H hdac ha h]
  rw [MonoidHom.map_zpowers] at hmap
  have hra : r ≠ 1 := by
    intro he
    have ham : a ∈ Subgroup.zpowers r := hr ▸ mem_cent.mpr (Commute.refl a)
    subst r
    exact ha (by simpa using ham)
  have hinv : MulAut.conj d r = r ∨ MulAut.conj d r = r⁻¹ := by
    have hh := (Subgroup.zpowers_eq_zpowers_iff (hord r hra)).mp hmap.symm
    simpa [eq_comm] using hh
  have hdr : Commute d r := by
    rcases hinv with hh | hh
    · show d * r = r * d
      have e := congrArg (· * d) hh
      simpa [MulAut.conj_apply, mul_assoc] using e
    · by_cases hd : d = 1
      · simp [hd]
      have he : MulAut.conj (d ^ 2) r = r := by
        rw [map_pow, pow_two, MulAut.mul_apply, hh, map_inv, hh, inv_inv]
      have hc : Commute r (d ^ 2) := by
        symm
        show d ^ 2 * r = r * d ^ 2
        have e := congrArg (· * d ^ 2) he
        change (d ^ 2 * r * (d ^ 2)⁻¹) * d ^ 2 = r * d ^ 2 at e
        simpa [mul_assoc] using e
      have hd2 : d ^ 2 ≠ 1 := by
        exact fun he => hord d hd
          (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, he⟩)
      exact commute_of_commute_same H hd2 ((Commute.refl d).pow_right 2) hc
  have ham : a ∈ Subgroup.zpowers r := hr ▸ mem_cent.mpr (Commute.refl a)
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ham
  exact hdr.zpow_right i


private theorem unitInterval_locallyPathConnected : LocallyPathConnectedSpace unitInterval := by
  refine .of_bases (fun x => Metric.nhds_basis_ball) fun x r hr => ?_
  rw [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_ball]
  exact ((convex_ball (x : ℝ) r).inter (convex_Icc 0 1)).isPathConnected
    ⟨x, Metric.mem_ball_self hr, x.property⟩


variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

private def deck (p : X → S) : Subgroup (X ≃ₜ X) where
  carrier := {f | ∀ x, p (f x) = p x}
  one_mem' := fun _ => rfl
  mul_mem' hf hg x := (hf _).trans (hg x)
  inv_mem' {f} hf x := by simpa using (hf (f.symm x)).symm

private abbrev deval {p : X → S} (d : deck p) (x : X) := d.val x

@[simp] private theorem deval_one {p : X → S} (x : X) : deval (1 : deck p) x = x := rfl

@[simp] private theorem deval_mul {p : X → S} (d e : deck p) (x : X) :
    deval (d * e) x = deval d (deval e x) := rfl

@[simp] private theorem p_deval {p : X → S} (d : deck p) (x : X) :
    p (deval d x) = p x := d.property x

@[simp] private theorem deval_inv_apply {p : X → S} (d : deck p) (x : X) :
    deval d⁻¹ (deval d x) = x := d.val.symm_apply_apply x

@[simp] private theorem deval_apply_inv {p : X → S} (d : deck p) (x : X) :
    deval d (deval d⁻¹ x) = x := d.val.apply_symm_apply x

private theorem deck_ext {p : X → S} (hp : IsCoveringMap p) [PreconnectedSpace X]
    {d e : deck p} {x : X} (h : deval d x = deval e x) : d = e := by
  apply Subtype.ext
  apply Homeomorph.ext
  exact congrFun (hp.eq_of_comp_eq d.val.continuous e.val.continuous
    (funext fun y => (p_deval d y).trans (p_deval e y).symm) x h)

private theorem covering_locallyPathConnected {p : X → S} (hp : IsCoveringMap p)
    [LocallyPathConnectedSpace S] : LocallyPathConnectedSpace X := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr fun x U hU hx => ?_
  obtain ⟨e, he, _⟩ := hp.isLocalHomeomorph x
  letI := e.isOpenEmbedding_restrict.locallyPathConnectedSpace
  let x' : e.source := ⟨x, he⟩
  let V : Set e.source := Subtype.val ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtype_val
  have hxV : x' ∈ V := hx
  have hc := isPathConnected_pathComponentIn hxV
  let K : Set X := Subtype.val '' pathComponentIn V x'
  have hK : IsOpen K := e.open_source.isOpenMap_subtype_val _ (hV.pathComponentIn x')
  have hxK : x ∈ K := ⟨x', mem_pathComponentIn_self hxV, rfl⟩
  refine Filter.mem_of_superset (hK.mem_nhds hxK) ?_
  exact (hc.image continuous_subtype_val).subset_pathComponentIn hxK
    (image_subset_iff.mpr pathComponentIn_subset)

private theorem universal_cover_equiv {p : X → S} {Y : Type*} [TopologicalSpace Y]
    {q : Y → S} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {x : X} {y : Y} (h : p x = q y) :
    ∃ e : X ≃ₜ Y, (∀ z, q (e z) = p z) ∧ e x = y := by
  obtain ⟨g, ⟨hg, hgp⟩, _⟩ :=
    hq.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x y h.symm
  obtain ⟨k, ⟨hk, hkp⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ y x h
  have hgp' : ∀ z, q (g z) = p z := congrFun hgp
  have hkp' : ∀ z, p (k z) = q z := congrFun hkp
  have left : Function.LeftInverse k g := by
    have hl := hp.eq_of_comp_eq (k.continuous.comp g.continuous) continuous_id
      (funext fun z => (hkp' (g z)).trans (hgp' z)) x (by simp [Function.comp_apply, hg, hk])
    exact congrFun hl
  have right : Function.RightInverse k g := by
    have hr := hq.eq_of_comp_eq (g.continuous.comp k.continuous) continuous_id
      (funext fun z => (hgp' (k z)).trans (hkp' z)) y (by simp [Function.comp_apply, hg, hk])
    exact congrFun hr
  exact ⟨⟨⟨g, k, left, right⟩, g.continuous, k.continuous⟩, hgp', hg⟩

private theorem deck_exists {p : X → S} (hp : IsCoveringMap p)
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {x y : X} (h : p x = p y) : ∃ d : deck p, deval d x = y := by
  obtain ⟨e, he, hxy⟩ := universal_cover_equiv hp hp h
  exact ⟨⟨e, he⟩, hxy⟩

private theorem lift_eq {p : X → S} (hp : IsCoveringMap p)
    {c : C(AddCircle (1 : ℝ), S)} {l k : C(ℝ, X)}
    (hl : ∀ t : ℝ, p (l t) = c (t : AddCircle (1 : ℝ)))
    (hk : ∀ t : ℝ, p (k t) = c (t : AddCircle (1 : ℝ)))
    (h : l 0 = k 0) : l = k :=
  ContinuousMap.coe_injective <|
    hp.eq_of_comp_eq l.continuous k.continuous (funext fun t => (hl t).trans (hk t).symm) 0 h

private theorem lift_shift {p : X → S} (hp : IsCoveringMap p)
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {c : C(AddCircle (1 : ℝ), S)} {l : C(ℝ, X)}
    (hl : ∀ t : ℝ, p (l t) = c (t : AddCircle (1 : ℝ))) :
    ∃ d : deck p, ∀ t : ℝ, deval d (l t) = l (t + 1) := by
  have hperiod (t : ℝ) : p (l (t + 1)) = c (t : AddCircle (1 : ℝ)) := by
    rw [hl, AddCircle.coe_add_period]
  obtain ⟨d, hd⟩ := deck_exists hp ((hl 0).trans (by simpa using (hperiod 0).symm))
  let u : C(ℝ, X) := ⟨fun t => deval d (l t), d.val.continuous.comp l.continuous⟩
  let v : C(ℝ, X) := ⟨fun t => l (t + 1), l.continuous.comp (continuous_id.add continuous_const)⟩
  have huv : u = v := lift_eq hp (fun t => (p_deval d _).trans (hl t)) hperiod
    (by simpa [u, v] using hd)
  exact ⟨d, fun t => DFunLike.congr_fun huv t⟩

private theorem lift_zpow {p : X → S} {l : C(ℝ, X)} {d : deck p}
    (hd : ∀ t : ℝ, deval d (l t) = l (t + 1)) (n : ℤ) (t : ℝ) :
    deval (d ^ n) (l t) = l (t + n) := by
  induction n using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, deval_mul, hd, ih]
    push_cast
    congr 1
    ring
  | pred n ih =>
    have hh : deval d⁻¹ (l t) = l (t - 1) := by
      have he := hd (t - 1)
      rw [sub_add_cancel] at he
      rw [← he, deval_inv_apply]
    rw [zpow_sub_one, deval_mul, hh, ih]
    push_cast
    congr 1
    ring


variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

private theorem image_zpow_eq {p : X → S} (f : deck p) (A : Set X)
    (hf : f.val '' A = A) (n : ℤ) : (f ^ n : deck p).val '' A = A := by
  have hi : (f⁻¹ : deck p).val '' A = A := by
    calc
      (f⁻¹ : deck p).val '' A = (f⁻¹ : deck p).val '' (f.val '' A) := congrArg _ hf.symm
      _ = A := by
        rw [image_image]
        change (fun x => deval f⁻¹ (deval f x)) '' A = A
        simp only [deval_inv_apply, image_id']
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact image_id' A
  | succ n ih =>
    rw [zpow_add_one]
    change (fun x => deval (f ^ (n : ℤ)) (deval f x)) '' A = A
    rw [← image_image, hf, ih]
  | pred n ih =>
    rw [zpow_sub_one]
    change (fun x => deval (f ^ (-(n : ℤ))) (deval f⁻¹ x)) '' A = A
    rw [← image_image, hi, ih]

private theorem invariant_shift {p : X → S} (hp : IsCoveringMap p)
    [PreconnectedSpace X] [T1Space S]
    (hord : ∀ a : deck p, a ≠ 1 → ¬ IsOfFinOrder a)
    (H : CyclicCentralizers (deck p)) {l : C(ℝ, X)} {f d : deck p}
    (hf : f ≠ 1) (hA : f.val '' range l = range l)
    (hd : ∀ t : ℝ, deval d (l t) = l (t + 1)) : d ≠ 1 ∧ Commute d f := by
  classical
  let K := l '' Icc 0 1 ∩ p ⁻¹' ({p (l 0)} : Set S)
  have hK : IsCompact K := (isCompact_Icc.image l.continuous).inter_right
    (isClosed_singleton.preimage hp.continuous)
  have hD : IsDiscrete (p ⁻¹' ({p (l 0)} : Set S)) :=
    ⟨(hp (p (l 0))).discreteTopology_fiber⟩
  letI : Finite K := (hK.finite (hD.mono inter_subset_right)).to_subtype
  have step (n : ℤ) : ∃ y : K, ∃ j : ℤ, deval (f ^ n) (l 0) = deval (d ^ j) y := by
    have hm : deval (f ^ n) (l 0) ∈ range l :=
      image_zpow_eq f _ hA n ▸ mem_image_of_mem _ (mem_range_self 0)
    obtain ⟨t, ht⟩ := hm
    have h : deval (d ^ ⌊t⌋) (l (Int.fract t)) = deval (f ^ n) (l 0) := by
      rw [lift_zpow hd, Int.fract_add_floor, ht]
    refine ⟨⟨l (Int.fract t), mem_image_of_mem _ ⟨Int.fract_nonneg t,
      (Int.fract_lt_one t).le⟩, ?_⟩, ⌊t⌋, h.symm⟩
    change p (l (Int.fract t)) = p (l 0)
    exact (p_deval (d ^ ⌊t⌋) (l (Int.fract t))).symm.trans
      ((congrArg p h).trans (p_deval (f ^ n) (l 0)))
  choose y k hy using step
  obtain ⟨i, j, hij, hyij⟩ := Finite.exists_ne_map_eq_of_infinite y
  have eval_eq (n : ℤ) : deval (d ^ (-k n) * f ^ n) (l 0) = (y n : X) := by
    rw [deval_mul, hy n, zpow_neg, deval_inv_apply]
  have he : d ^ (-k i) * f ^ i = d ^ (-k j) * f ^ j :=
    deck_ext hp ((eval_eq i).trans ((congrArg Subtype.val hyij).trans (eval_eq j).symm))
  have hpow : f ^ (i - j) = d ^ (k i - k j) := by
    rw [zpow_sub, zpow_sub]
    calc
      f ^ i * (f ^ j)⁻¹ = d ^ k i * (d ^ (-k i) * f ^ i) * (f ^ j)⁻¹ := by
        rw [zpow_neg]
        group
      _ = d ^ k i * (d ^ (-k j) * f ^ j) * (f ^ j)⁻¹ := by rw [he]
      _ = d ^ k i * (d ^ k j)⁻¹ := by rw [zpow_neg]; group
  have hn : f ^ (i - j) ≠ 1 := fun hh =>
    hord f hf
      (isOfFinOrder_iff_zpow_eq_one.mpr ⟨i - j, sub_ne_zero.mpr hij, hh⟩)
  have hc : Commute d (f ^ (i - j)) := by
    rw [hpow]
    exact (Commute.refl d).zpow_right _
  exact ⟨fun hh => hn (by simp [hpow, hh]),
    commute_of_commute_same H hn hc ((Commute.refl f).zpow_right _)⟩

private theorem finite_invariant_ranges {p : X → S} (hp : IsCoveringMap p)
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [T1Space S]
    (hord : ∀ a : deck p, a ≠ 1 → ¬ IsOfFinOrder a) (H : CyclicCentralizers (deck p))
    (c : C(AddCircle (1 : ℝ), S)) (f : deck p) (hf : f ≠ 1) :
    {A : Set X | (∃ l : C(ℝ, X),
      (∀ t : ℝ, p (l t) = c (t : AddCircle (1 : ℝ))) ∧ range l = A) ∧
      f.val '' A = A}.Finite := by
  classical
  let F := {A : Set X | (∃ l : C(ℝ, X),
    (∀ t : ℝ, p (l t) = c (t : AddCircle (1 : ℝ))) ∧ range l = A) ∧ f.val '' A = A}
  change F.Finite
  by_cases hF : F.Nonempty
  · obtain ⟨A, ⟨l, hl, rfl⟩, hA⟩ := hF
    obtain ⟨d, hd⟩ := lift_shift hp hl
    obtain ⟨hdn, hdf⟩ := invariant_shift hp hord H hf hA hd
    obtain ⟨r, hr⟩ := H f hf
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
      (show f ∈ Subgroup.zpowers r from hr ▸ mem_cent.mpr (Commute.refl f))
    have hjn : j ≠ 0 := by intro h; exact hf (by simpa [h] using hj.symm)
    let translated (n : ℤ) : Set X := (r ^ n : deck p).val '' range l
    refine ((finite_Ico (0 : ℤ) |j|).image translated).subset ?_
    rintro B ⟨⟨m, hm, rfl⟩, hB⟩
    obtain ⟨e, he⟩ := deck_exists hp ((hl 0).trans (hm 0).symm)
    let u : C(ℝ, X) := ⟨fun t => deval e (l t), e.val.continuous.comp l.continuous⟩
    have hum : u = m := lift_eq hp (fun t => (p_deval e _).trans (hl t)) hm he
    have hmap (t : ℝ) : deval e (l t) = m t := DFunLike.congr_fun hum t
    have hconj (t : ℝ) : deval (MulAut.conj e d) (m t) = m (t + 1) := by
      rw [MulAut.conj_apply, deval_mul, deval_mul, ← hmap t, deval_inv_apply, hd, hmap]
    have hcf := (invariant_shift hp hord H hf hB hconj).2
    have hed := conj_eq_self_of_commute hord H hdn (commute_of_commute_same H hf hcf hdf)
    have hef := commute_of_commute_same H hdn hed hdf.symm
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp
      (show e ∈ Subgroup.zpowers r from hr ▸ mem_cent.mpr hef)
    have hR : e.val '' range l = range m := by
      rw [← range_comp]
      exact congrArg range (funext hmap : (fun t => deval e (l t)) = m)
    refine ⟨i % j, ⟨Int.emod_nonneg i hjn, Int.emod_lt_abs i hjn⟩, ?_⟩
    have hdiv : r ^ i = r ^ (i % j) * f ^ (i / j) := calc
      r ^ i = r ^ (i % j + j * (i / j)) := by rw [Int.emod_add_mul_ediv]
      _ = r ^ (i % j) * f ^ (i / j) := by rw [zpow_add, zpow_mul, hj]
    have hR' : (r ^ i : deck p).val '' range l = range m := hi ▸ hR
    rw [hdiv] at hR'
    change (fun x => deval (r ^ (i % j)) (deval (f ^ (i / j)) x)) '' range l = range m at hR'
    rwa [← image_image, image_zpow_eq f _ hA] at hR'
  · rw [Set.not_nonempty_iff_eq_empty.mp hF]
    exact finite_empty

open Matrix UpperHalfPlane
open scoped MatrixGroups

private theorem denom_normSq (g : GL (Fin 2) ℝ) (z : ℍ) :
    Complex.normSq (denom g z) =
      (g 1 0 * z.re + g 1 1)^2 + (g 1 0 * z.im)^2 := by
  simp only [Complex.normSq_apply, denom, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    pow_two, UpperHalfPlane.re, UpperHalfPlane.im]

private theorem mobius_affine (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (hc : g 1 0 = 0) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 / g 1 1 : ℝ) : ℂ) * z + (g 0 1 / g 1 1 : ℝ) := by
  rw [coe_smul_of_det_pos hg]
  simp only [num, denom, hc, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_div]
  rw [add_div, div_mul_eq_mul_div]

private theorem mobius_commutes_dilation (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (s : {x : ℝ // 0 < x}) (hs : (s : ℝ) ≠ 1)
    (h : ∀ z : ℍ, g • (s • z) = s • (g • z)) :
    ∀ z : ℍ, g • z = (⟨(g • I).im, (g • I).im_pos⟩ : {x : ℝ // 0 < x}) • z := by
  have h₁ := congrArg UpperHalfPlane.im (h I)
  rw [pos_real_im, im_smul_eq_div_normSq, im_smul_eq_div_normSq,
    abs_of_pos hg, pos_real_im, I_im, mul_one, mul_one, ← mul_div_assoc, mul_comm (s : ℝ)] at h₁
  have hn := (div_eq_div_iff (normSq_denom_ne_zero g (s • I).im_ne_zero)
    (normSq_denom_ne_zero g I.im_ne_zero)).mp h₁
  have hn' := mul_left_cancel₀ (mul_ne_zero hg.ne' s.2.ne') hn
  simp only [denom_normSq, I_re, I_im, pos_real_re, pos_real_im, mul_zero, zero_add,
    mul_one, add_right_inj] at hn'
  have hc : g 1 0 = 0 := by
    have hfactor : (g 1 0)^2 * (((s : ℝ) - 1) * ((s : ℝ) + 1)) = 0 := by
      linear_combination -hn'
    rcases mul_eq_zero.mp hfactor with hzero | hzero
    · exact sq_eq_zero_iff.mp hzero
    · exact (mul_ne_zero (sub_ne_zero.mpr hs) (by linarith [s.2]) hzero).elim
  have hreal (z : ℍ) : (g • z).re = (g 0 0 / g 1 1) * z.re + g 0 1 / g 1 1 := by
    change (((g • z : ℍ) : ℂ)).re = _
    rw [mobius_affine g hg hc]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, UpperHalfPlane.re]
  have him (z : ℍ) : (g • z).im = (g 0 0 / g 1 1) * z.im := by
    change (((g • z : ℍ) : ℂ)).im = _
    rw [mobius_affine g hg hc]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.im]
  have h₂ := congrArg UpperHalfPlane.re (h I)
  rw [pos_real_re, hreal, hreal, pos_real_re, I_re] at h₂
  simp only [mul_zero, zero_add] at h₂
  have hb : g 0 1 / g 1 1 = 0 := by
    have ht : ((s : ℝ) - 1) * (g 0 1 / g 1 1) = 0 := by linear_combination -h₂
    exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hs)
  intro z
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (g • z).re = _
    simp [hreal, him, hb]
  · change (g • z).im = _
    simp [him]


private theorem mobius_triangularize (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (hfree : ∀ z : ℍ, g • z ≠ z) :
    ∃ k : GL (Fin 2) ℝ, 0 < k.det.val ∧ (k * g * k⁻¹) 1 0 = 0 := by
  by_cases hc : g 1 0 = 0
  · exact ⟨1, by simp, by simpa using hc⟩
  have hell : ¬ g.IsElliptic := fun he =>
    hfree _ ((gl_smul_eq_self_iff_eq_fixedPt hg he).2 rfl)
  have hdisc : 0 ≤ g.val.discr := le_of_not_gt hell
  let r := (g 0 0 - g 1 1 + Real.sqrt g.val.discr) / (2 * g 1 0)
  have hr : g 1 0 * r^2 + (g 1 1 - g 0 0) * r - g 0 1 = 0 := by
    have hf : g.val.discr =
        (g 0 0 + g 1 1)^2 - 4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
      rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    have h := (Real.sq_sqrt hdisc).trans hf
    dsimp only [r]
    field_simp
    linear_combination h
  let k : GL (Fin 2) ℝ := ⟨!![0, -1; 1, -r], !![-r, 1; -1, 0],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  refine ⟨k, ?_, ?_⟩
  · change 0 < Matrix.det (!![0, -1; 1, -r] : Matrix (Fin 2) (Fin 2) ℝ)
    simp
  · change ((!![0, -1; 1, -r] * g.val) * !![-r, 1; -1, 0]) 1 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    change (1 * g 0 0 + (-r) * g 1 0) * (-r) +
      (1 * g 0 1 + (-r) * g 1 1) * (-1) = 0
    linear_combination hr

private theorem mobius_upperRight (t : ℝ) (z : ℍ) :
    GeneralLinearGroup.upperRightHom t • z = t +ᵥ z := by
  let k : GL (Fin 2) ℝ := GeneralLinearGroup.upperRightHom t
  have hk : 0 < k.det.val := by
    change 0 < (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det
    simp
  have h0 : k 1 0 = 0 := rfl
  apply UpperHalfPlane.ext
  rw [mobius_affine k hk h0, coe_vadd]
  change (((1 / 1 : ℝ) : ℂ) * (z : ℂ) + ((t / 1 : ℝ) : ℂ)) = _
  simp [add_comm]

private theorem mobius_det_conj_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (k : GL (Fin 2) ℝ) : 0 < (k * g * k⁻¹).det.val := by
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  exact hg

private theorem mobius_affine_form (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (hc : g 1 0 = 0) :
    ∃ s : {x : ℝ // 0 < x}, ∃ t : ℝ, ∀ z : ℍ, g • z = t +ᵥ (s • z) := by
  let s : {x : ℝ // 0 < x} := ⟨(g • I).im, (g • I).im_pos⟩
  have hs : (s : ℝ) = g 0 0 / g 1 1 := by
    change ((((g • I : ℍ) : ℂ))).im = _
    rw [mobius_affine g hg hc]
    simp
  refine ⟨s, g 0 1 / g 1 1, fun z => UpperHalfPlane.ext ?_⟩
  rw [mobius_affine g hg hc, coe_vadd, coe_pos_real_smul, hs, Complex.real_smul, add_comm]

private theorem centralizer_of_line {p : X → S} (hp : IsCoveringMap p)
    [PreconnectedSpace X] (a : deck p) (ha : a ≠ 1)
    (F : Additive (cent a) →+ ℝ) (axis : ℝ → X)
    (haxis : Continuous axis) (hinj : Function.Injective axis)
    (horbit : ∀ b : cent a, axis (F (Additive.ofMul b)) = deval b.val (axis 0)) :
    ¬ IsOfFinOrder a ∧ ∃ r : deck p, cent a = Subgroup.zpowers r := by
  have hF : Function.Injective F := by
    intro b d h
    change b.toMul = d.toMul
    apply Subtype.ext
    apply deck_ext hp
    rw [← horbit b.toMul, ← horbit d.toMul]
    exact congrArg axis h
  constructor
  · intro h
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    let b : cent a := ⟨a, mem_cent.mpr (Commute.refl a)⟩
    have hb : n • Additive.ofMul b = 0 := by
      change b ^ n = 1
      exact Subtype.ext he
    have hsum : n • F (Additive.ofMul b) = 0 := by rw [← map_nsmul, hb, map_zero]
    have hz : F (Additive.ofMul b) = 0 := by
      rw [nsmul_eq_mul, mul_eq_zero] at hsum
      exact hsum.resolve_left (by exact_mod_cast hn.ne')
    exact ha (congrArg (fun c : Additive (cent a) => c.toMul.val) (hF (hz.trans F.map_zero.symm)))
  · have hfiber : IsDiscrete (p ⁻¹' ({p (axis 0)} : Set S)) :=
      ⟨(hp (p (axis 0))).discreteTopology_fiber⟩
    have hdis : IsDiscrete (F.range : Set ℝ) := by
      apply (hfiber.preimage haxis.continuousOn hinj).mono
      rintro _ ⟨b, rfl⟩
      change p (axis (F b)) = p (axis 0)
      exact (congrArg p (horbit b.toMul)).trans (p_deval b.toMul.val (axis 0))
    letI : IsAddCyclic F.range := (AddSubgroup.discrete_iff_addCyclic (H := F.range)).mpr hdis.1
    have hcyc : IsAddCyclic (Additive (cent a)) :=
      isAddCyclic_of_injective F.rangeRestrict (fun _ _ h => hF (congrArg Subtype.val h))
    obtain ⟨r, hr⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
      (isAddCyclic_additive_iff.mp hcyc)
    refine ⟨r.val, ?_⟩
    ext b
    constructor
    · intro hb
      let c : cent a := ⟨b, hb⟩
      have hc : c ∈ Subgroup.zpowers r := hr.symm ▸ Subgroup.mem_top c
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hc
      exact Subgroup.mem_zpowers_iff.mpr ⟨j, congrArg Subtype.val hj⟩
    · intro hb
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      exact (cent a).zpow_mem r.property j

private theorem deck_dilation {p : X → S} (hp : IsCoveringMap p)
    [PreconnectedSpace X] (a : deck p) (ha : a ≠ 1) (E : X ≃ₜ ℍ)
    (s : {x : ℝ // 0 < x}) (hs : (s : ℝ) ≠ 1)
    (h : ∀ x, E (deval a x) = s • E x)
    (hM : ∀ b : deck p, ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
      ∀ x, E (deval b x) = g • E x) :
    ¬ IsOfFinOrder a ∧ ∃ r : deck p, cent a = Subgroup.zpowers r := by
  let x₀ : X := E.symm I
  have hI : E x₀ = I := E.apply_symm_apply _
  let scale (b : cent a) : {x : ℝ // 0 < x} :=
    ⟨(E (deval b.val x₀)).im, (E (deval b.val x₀)).im_pos⟩
  have hscale (b : cent a) (x : X) : E (deval b.val x) = scale b • E x := by
    obtain ⟨g, hg, hgx⟩ := hM b.val
    have hcomm := mem_cent.mp b.property
    have hcomm' (z : ℍ) : g • (s • z) = s • (g • z) := by
      let y := E.symm z
      have hy : E y = z := E.apply_symm_apply _
      rw [← hy, ← h, ← hgx, ← hgx, ← h]
      exact congrArg (fun d : deck p => E (deval d y)) hcomm.eq
    simpa only [scale, hgx, hI] using mobius_commutes_dilation g hg s hs hcomm' (E x)
  let F : Additive (cent a) →+ ℝ :=
    { toFun := fun b => Real.log (scale b.toMul)
      map_zero' := by simp [scale, hI]
      map_add' := by
        intro b d
        change Real.log (scale (b.toMul * d.toMul)) =
          Real.log (scale b.toMul) + Real.log (scale d.toMul)
        have hm : (scale (b.toMul * d.toMul) : ℝ) = scale b.toMul * scale d.toMul := by
          change (E (deval b.toMul.val (deval d.toMul.val x₀))).im = _
          rw [hscale b.toMul, pos_real_im]
        rw [hm, Real.log_mul (scale b.toMul).2.ne' (scale d.toMul).2.ne'] }
  let line (t : ℝ) : ℍ := ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩
  have hline : Isometry line := isometry_vertical_line 0
  have hx₀ : E.symm (line 0) = x₀ := by
    congr 1
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [line]
  apply centralizer_of_line hp a ha F (E.symm ∘ line)
    (E.symm.continuous.comp hline.continuous) (E.symm.injective.comp hline.injective)
  intro b
  apply E.injective
  change E (E.symm (line (F (Additive.ofMul b)))) = E (deval b.val (E.symm (line 0)))
  rw [E.apply_symm_apply, hx₀, hscale b, hI]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (line _).re = _
    simp [line]
  · change Real.exp (Real.log (scale b)) = (scale b • I).im
    simp [Real.exp_log (scale b).2]


private theorem mobius_commutes_translation (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (t : ℝ) (ht : t ≠ 0) (h : ∀ z : ℍ, g • (t +ᵥ z) = t +ᵥ (g • z)) :
    ∀ z : ℍ, g • z = (g • I).re +ᵥ z := by
  have hden (z : ℍ) :
      Complex.normSq (denom g (t +ᵥ z)) = Complex.normSq (denom g z) := by
    have he := congrArg UpperHalfPlane.im (h z)
    rw [vadd_im, im_smul_eq_div_normSq, im_smul_eq_div_normSq, vadd_im,
      abs_of_pos hg] at he
    have hne := (mul_pos hg z.im_pos).ne'
    exact (mul_left_cancel₀ hne ((div_eq_div_iff (normSq_denom_ne_zero g (t +ᵥ z).im_ne_zero)
      (normSq_denom_ne_zero g z.im_ne_zero)).mp he)).symm
  have htI := hden I
  have hnI := hden ((-t) +ᵥ I)
  rw [← add_vadd, add_neg_cancel, zero_vadd] at hnI
  simp only [denom_normSq, vadd_re, vadd_im, I_re, I_im, add_zero, mul_zero, zero_add,
    mul_one, add_left_inj] at htI hnI
  have hc : g 1 0 = 0 := by
    have he : (g 1 0 * t)^2 = 0 := by linear_combination (htI - hnI) / 2
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp he)).resolve_right ht
  have hreal (z : ℍ) : (g • z).re = (g 0 0 / g 1 1) * z.re + g 0 1 / g 1 1 := by
    change (((g • z : ℍ) : ℂ)).re = _
    rw [mobius_affine g hg hc]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, UpperHalfPlane.re]
  have he := congrArg UpperHalfPlane.re (h I)
  simp only [vadd_re, hreal, I_re, add_zero, mul_zero, zero_add] at he
  have hsl : g 0 0 / g 1 1 = 1 := by
    have ht' : (g 0 0 / g 1 1 - 1) * t = 0 := by linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_right ht)
  intro z
  apply UpperHalfPlane.ext
  rw [mobius_affine g hg hc, coe_vadd, hsl, hreal]
  simp [add_comm]

private theorem deck_translation {p : X → S} (hp : IsCoveringMap p)
    [PreconnectedSpace X] (a : deck p) (ha : a ≠ 1) (E : X ≃ₜ ℍ)
    (t : ℝ) (ht : t ≠ 0) (h : ∀ x, E (deval a x) = t +ᵥ E x)
    (hM : ∀ b : deck p, ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
      ∀ x, E (deval b x) = g • E x) :
    ¬ IsOfFinOrder a ∧ ∃ r : deck p, cent a = Subgroup.zpowers r := by
  let x₀ : X := E.symm I
  have hI : E x₀ = I := E.apply_symm_apply _
  let shift (b : cent a) : ℝ := (E (deval b.val x₀)).re
  have hshift (b : cent a) (x : X) : E (deval b.val x) = shift b +ᵥ E x := by
    obtain ⟨g, hg, hgx⟩ := hM b.val
    have hcomm := mem_cent.mp b.property
    have hcomm' (z : ℍ) : g • (t +ᵥ z) = t +ᵥ (g • z) := by
      let y := E.symm z
      have hy : E y = z := E.apply_symm_apply _
      rw [← hy, ← h, ← hgx, ← hgx, ← h]
      exact congrArg (fun d : deck p => E (deval d y)) hcomm.eq
    simpa only [shift, hgx, hI] using mobius_commutes_translation g hg t ht hcomm' (E x)
  let F : Additive (cent a) →+ ℝ :=
    { toFun := fun b => shift b.toMul
      map_zero' := by simp [shift, hI]
      map_add' := by
        intro b d
        change (E (deval b.toMul.val (deval d.toMul.val x₀))).re = _
        rw [hshift b.toMul, vadd_re] }
  let line (t : ℝ) : ℍ := t +ᵥ I
  have hline : Continuous line := by
    apply UpperHalfPlane.isEmbedding_coe.isInducing.continuous_iff.mpr
    change Continuous fun t : ℝ => (t : ℂ) + (I : ℂ)
    fun_prop
  have hx₀ : E.symm (line 0) = x₀ := by simp [line, x₀]
  apply centralizer_of_line hp a ha F (E.symm ∘ line)
    (E.symm.continuous.comp hline) (E.symm.injective.comp (UpperHalfPlane.vadd_left_injective I))
  intro b
  apply E.injective
  change E (E.symm (line (F (Additive.ofMul b)))) = E (deval b.val (E.symm (line 0)))
  rw [E.apply_symm_apply, hx₀, hshift b, hI]
  rfl


private theorem conj_chart {p : X → S} (E : X ≃ₜ ℍ) (k : GL (Fin 2) ℝ)
    (hM : ∀ b : deck p, ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
      ∀ x, E (deval b x) = g • E x) :
    ∀ b : deck p, ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
      ∀ x, (E.trans (Homeomorph.smul k)) (deval b x) = g • (E.trans (Homeomorph.smul k)) x := by
  intro b
  obtain ⟨g, hg, h⟩ := hM b
  refine ⟨k * g * k⁻¹, mobius_det_conj_pos g hg k, fun x => ?_⟩
  change k • E (deval b x) = (k * g * k⁻¹) • (k • E x)
  simp only [h, ← mul_smul, inv_mul_cancel_right]

private theorem deck_mobius_structure {p : X → S} (hp : IsCoveringMap p)
    [PreconnectedSpace X] (E : X ≃ₜ ℍ)
    (hM : ∀ b : deck p, ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
      ∀ x, E (deval b x) = g • E x)
    (a : deck p) (ha : a ≠ 1) :
    ¬ IsOfFinOrder a ∧ ∃ r : deck p, cent a = Subgroup.zpowers r := by
  obtain ⟨g, hg, h⟩ := hM a
  have hfree (z : ℍ) : g • z ≠ z := by
    intro hz
    apply ha
    apply deck_ext hp (x := E.symm z)
    apply E.injective
    simpa [h] using hz
  obtain ⟨k, _, hk⟩ := mobius_triangularize g hg hfree
  let E' := E.trans (Homeomorph.smul k)
  have hM' : ∀ b : deck p, ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
      ∀ x, E' (deval b x) = g • E' x := conj_chart E k hM
  obtain ⟨s, t, hst⟩ := mobius_affine_form (k * g * k⁻¹) (mobius_det_conj_pos g hg k) hk
  have ha' (x : X) : E' (deval a x) = t +ᵥ (s • E' x) := by
    rw [← hst]
    change k • E (deval a x) = (k * g * k⁻¹) • (k • E x)
    simp only [h, ← mul_smul, inv_mul_cancel_right]
  by_cases hs : (s : ℝ) = 1
  · have hs' : s = 1 := Subtype.ext hs
    simp only [hs', one_smul] at ha'
    have ht : t ≠ 0 := by
      intro ht
      apply ha
      let x := E'.symm I
      apply deck_ext hp (x := x)
      apply E'.injective
      simp [ha', ht]
    exact deck_translation hp a ha E' t ht ha' hM'
  · let u := t / ((s : ℝ) - 1)
    let T : GL (Fin 2) ℝ := GeneralLinearGroup.upperRightHom u
    let E'' := E'.trans (Homeomorph.smul T)
    have hE (x : X) : E'' x = u +ᵥ E' x := mobius_upperRight u _
    have hsc : u + t = (s : ℝ) * u := by
      dsimp only [u]
      field_simp [sub_ne_zero.mpr hs]
      ring
    apply deck_dilation hp a ha E'' s hs _ (conj_chart E' T hM')
    intro x
    rw [hE, hE, ha']
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (u +ᵥ (t +ᵥ (s • E' x))).re = (s • (u +ᵥ E' x)).re
      simp only [vadd_re, pos_real_re]
      rw [← add_assoc, hsc, mul_add]
    · change (u +ᵥ (t +ᵥ (s • E' x))).im = (s • (u +ᵥ E' x)).im
      simp

private theorem polygon_period_pos (g : ℕ) (hg : 2 ≤ g) : Fact (0 < 4 * (g : ℝ)) := by
  constructor
  have hp : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  positivity

section

open Complex Metric

private abbrev Disk := ball (0 : ℂ) 1

private theorem disk_norm (w : Disk) : ‖(w : ℂ)‖ < 1 := by
  simpa only [mem_ball, dist_zero_right] using w.property

private theorem disk_one_sub_ne (w : Disk) : 1 - (w : ℂ) ≠ 0 := by
  intro h
  have hw := disk_norm w
  rw [← eq_of_sub_eq_zero h, norm_one] at hw
  exact lt_irrefl _ hw

private theorem halfPlane_add_I_ne (z : ℍ) : (z : ℂ) + Complex.I ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  simp only [add_im, Complex.I_im, zero_im] at h'
  linarith [show (0 : ℝ) < (z : ℂ).im from z.im_pos]

private noncomputable def fromDisk (w : Disk) : ℍ :=
  ⟨Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ)), by
    rw [Complex.div_im]
    have hn : Complex.normSq (1 - (w : ℂ)) > 0 :=
      Complex.normSq_pos.mpr (disk_one_sub_ne w)
    rw [← sub_div]
    apply div_pos _ hn
    simp only [mul_im, mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub,
      add_re, add_im, sub_re, sub_im, one_re, one_im]
    have hw := disk_norm w
    have hh : Complex.normSq (w : ℂ) < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (w : ℂ)]
    rw [Complex.normSq_apply] at hh
    nlinarith⟩

private noncomputable def toDisk (z : ℍ) : Disk :=
  ⟨((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I), by
    rw [mem_ball, dist_zero_right, norm_div]
    have hpos := norm_pos_iff.mpr (halfPlane_add_I_ne z)
    apply (div_lt_one hpos).mpr
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, sub_im, add_im, Complex.I_re, Complex.I_im, add_zero, sub_zero]
    nlinarith [show (0 : ℝ) < (z : ℂ).im from z.im_pos]⟩

private theorem disk_left_inv (w : Disk) : toDisk (fromDisk w) = w := by
  apply Subtype.ext
  have h := halfPlane_add_I_ne (fromDisk w)
  change Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ)) + Complex.I ≠ 0 at h
  change (Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ)) - Complex.I) /
    (Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ)) + Complex.I) = _
  apply (div_eq_iff h).2
  field_simp [disk_one_sub_ne w]
  ring

private theorem disk_right_inv (z : ℍ) : fromDisk (toDisk z) = z := by
  apply UpperHalfPlane.ext
  have h := disk_one_sub_ne (toDisk z)
  change 1 - ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) ≠ 0 at h
  change Complex.I * (1 + ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) /
    (1 - ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) = _
  apply (div_eq_iff h).2
  field_simp [halfPlane_add_I_ne z]
  ring

private noncomputable def cayley : Disk ≃ₜ ℍ where
  toFun := fromDisk
  invFun := toDisk
  left_inv := disk_left_inv
  right_inv := disk_right_inv
  continuous_toFun := by
    apply UpperHalfPlane.isEmbedding_coe.isInducing.continuous_iff.mpr
    exact (continuous_const.mul (continuous_const.add continuous_subtype_val)).div
      (continuous_const.sub continuous_subtype_val) disk_one_sub_ne
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact (UpperHalfPlane.continuous_coe.sub continuous_const).div
      (UpperHalfPlane.continuous_coe.add continuous_const) halfPlane_add_I_ne

private noncomputable def direction {g : ℕ} (s : AddCircle (4 * (g : ℝ))) : ℂ :=
  (AddCircle.toCircle s : Circle)

private theorem direction_continuous (g : ℕ) :
    Continuous (direction (g := g)) :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private theorem direction_norm {g : ℕ} (s : AddCircle (4 * (g : ℝ))) :
    ‖direction s‖ = 1 := Circle.norm_coe _

private noncomputable def angleStep (g : ℕ) : ℝ := Real.pi / (4 * (g : ℝ))

private theorem angleStep_bounds (g : ℕ) (hg : 2 ≤ g) :
    0 < angleStep g ∧ angleStep g ≤ Real.pi / 8 := by
  have h : (2 : ℝ) ≤ g := by exact_mod_cast hg
  constructor
  · unfold angleStep
    positivity
  · unfold angleStep
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    linarith

private noncomputable def vertexR (g : ℕ) : ℝ := Real.sqrt (Real.cos (2 * angleStep g))

private theorem vertexR_bounds (g : ℕ) (hg : 2 ≤ g) :
    0 < vertexR g ∧ vertexR g < Real.cos (angleStep g) := by
  obtain ⟨ha, ha'⟩ := angleStep_bounds g hg
  have hc : 0 < Real.cos (angleStep g) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc2 : 0 < Real.cos (2 * angleStep g) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc' : Real.cos (angleStep g) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos]) ha
  refine ⟨Real.sqrt_pos.2 hc2, ?_⟩
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hc.le).mp
  rw [Real.sq_sqrt hc2.le, Real.cos_two_mul]
  nlinarith

private noncomputable def kleInside (g : ℕ) : ℝ := vertexR g / Real.cos (angleStep g)

private theorem kleInside_bounds (g : ℕ) (hg : 2 ≤ g) :
    0 < kleInside g ∧ kleInside g < Real.cos (angleStep g) := by
  obtain ⟨h, h'⟩ := vertexR_bounds g hg
  have hc := h.trans h'
  have hcos := Real.cos_le_one (angleStep g)
  have hr : vertexR g < 1 := h'.trans_le hcos
  have he : vertexR g ^ 2 = 2 * Real.cos (angleStep g) ^ 2 - 1 := by
    unfold vertexR
    have hn : 0 ≤ Real.cos (2 * angleStep g) :=
      (Real.cos_pos_of_mem_Ioo (show 2 * angleStep g ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) by
        obtain ⟨ha, hb⟩ := angleStep_bounds g hg
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)).le
    rw [Real.sq_sqrt hn, Real.cos_two_mul]
  refine ⟨div_pos h hc, (div_lt_iff₀ hc).2 ?_⟩
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hr.ne)]

private noncomputable def sideNormal (g : ℕ) (k : Fin (4 * g)) : ℂ :=
  Circle.exp ((2 * (k.val : ℝ) + 1) * angleStep g)

private noncomputable def sideSupport (g : ℕ) (k : Fin (4 * g))
    (s : AddCircle (4 * (g : ℝ))) : ℝ :=
  (starRingEnd ℂ (sideNormal g k) * direction s).re

private noncomputable def maxSupport (g : ℕ) (hg : 2 ≤ g)
    (s : AddCircle (4 * (g : ℝ))) : ℝ :=
  max (Real.cos (angleStep g))
    (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun k : Fin (4 * g) => sideSupport g k s))

private theorem maxSupport_continuous (g : ℕ) (hg : 2 ≤ g) :
    Continuous (maxSupport g hg) := by
  apply continuous_const.max
  apply Continuous.finset_sup'_apply
  intro i _
  exact Complex.continuous_re.comp (continuous_const.mul (direction_continuous g))

private noncomputable def kleinRadius (g : ℕ) (hg : 2 ≤ g)
    (s : AddCircle (4 * (g : ℝ))) : ℝ :=
  kleInside g / maxSupport g hg s

private theorem kleinRadius_bounds (g : ℕ) (hg : 2 ≤ g)
    (s : AddCircle (4 * (g : ℝ))) :
    0 < kleinRadius g hg s ∧ kleinRadius g hg s < 1 := by
  have hc : 0 < Real.cos (angleStep g) :=
    (vertexR_bounds g hg).1.trans (vertexR_bounds g hg).2
  have hs : Real.cos (angleStep g) ≤ maxSupport g hg s := le_max_left _ _
  obtain ⟨h₁, h₂⟩ := kleInside_bounds g hg
  exact ⟨div_pos h₁ (hc.trans_le hs),
    (div_lt_one (hc.trans_le hs)).mpr (h₂.trans_le hs)⟩

private noncomputable def polygonRadius (g : ℕ) (hg : 2 ≤ g)
    (s : AddCircle (4 * (g : ℝ))) : ℝ :=
  kleinRadius g hg s / (1 + Real.sqrt (1 - kleinRadius g hg s ^ 2))

private theorem polygonRadius_bounds (g : ℕ) (hg : 2 ≤ g)
    (s : AddCircle (4 * (g : ℝ))) :
    0 < polygonRadius g hg s ∧ polygonRadius g hg s < 1 := by
  obtain ⟨h, h'⟩ := kleinRadius_bounds g hg s
  have hs := Real.sqrt_nonneg (1 - kleinRadius g hg s ^ 2)
  have hd : 0 < 1 + Real.sqrt (1 - kleinRadius g hg s ^ 2) := by linarith
  exact ⟨div_pos h hd, (div_lt_one hd).2 (by linarith)⟩

private theorem polygonRadius_continuous (g : ℕ) (hg : 2 ≤ g) :
    Continuous (polygonRadius g hg) := by
  have hc : 0 < Real.cos (angleStep g) :=
    (vertexR_bounds g hg).1.trans (vertexR_bounds g hg).2
  have h : Continuous (kleinRadius g hg) := continuous_const.div (maxSupport_continuous g hg)
    (fun s => (hc.trans_le (le_max_left _ _)).ne')
  exact h.div (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub (h.pow 2))))
    (fun _ => by positivity)

private noncomputable def polarValue (g : ℕ) (R : AddCircle (4 * (g : ℝ)) → ℝ)
    (a : PolygonCoordinates g) : ℂ :=
  ((a.1 : ℝ) * R a.2 : ℝ) • direction a.2

private theorem polarValue_continuous (g : ℕ) {R : AddCircle (4 * (g : ℝ)) → ℝ}
    (hR : Continuous R) : Continuous (polarValue g R) :=
  ((continuous_subtype_val.comp continuous_fst).mul (hR.comp continuous_snd)).smul
    ((direction_continuous g).comp continuous_snd)

private theorem polarValue_norm (g : ℕ) {R : AddCircle (4 * (g : ℝ)) → ℝ}
    (hR : ∀ s, 0 < R s) (a : PolygonCoordinates g) :
    ‖polarValue g R a‖ = (a.1 : ℝ) * R a.2 := by
  simp [polarValue, norm_smul, direction_norm,
    abs_of_nonneg a.1.property.1, abs_of_pos (hR _)]

private theorem polarValue_eq_iff (g : ℕ) (hg : 2 ≤ g) {R : AddCircle (4 * (g : ℝ)) → ℝ}
    (hR : ∀ s, 0 < R s) (a b : PolygonCoordinates g) :
    polarValue g R a = polarValue g R b ↔ a = b ∨ (a.1 = 0 ∧ b.1 = 0) := by
  constructor
  · intro h
    have hnorm := congrArg norm h
    rw [polarValue_norm g hR, polarValue_norm g hR] at hnorm
    by_cases ha : a.1 = 0
    · right
      refine ⟨ha, Subtype.ext ?_⟩
      have hb := (mul_eq_zero.mp (by simpa [ha] using hnorm.symm :
        (b.1 : ℝ) * R b.2 = 0)).resolve_right (hR b.2).ne'
      exact hb
    · left
      have h₀ : (a.1 : ℝ) * R a.2 ≠ 0 := mul_ne_zero
        (fun h => ha (Subtype.ext h)) (hR _).ne'
      unfold polarValue at h
      rw [← hnorm] at h
      have hangle := (smul_right_injective ℂ h₀) h
      have hperiod : 4 * (g : ℝ) ≠ 0 := by
        have hg' : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
        positivity
      have hab : a.2 = b.2 := (AddCircle.injective_toCircle hperiod) (Circle.ext hangle)
      rw [← hab] at hnorm
      exact Prod.ext (Subtype.ext ((mul_left_inj' (hR _).ne').mp hnorm)) hab
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · simp [polarValue, ha, hb]

private noncomputable def polygonMap (g : ℕ) (hg : 2 ≤ g)
    (a : PolygonCoordinates g) : ℍ :=
  cayley ⟨polarValue g (polygonRadius g hg) a, by
    rw [mem_ball, dist_zero_right, polarValue_norm g (fun s => (polygonRadius_bounds g hg s).1)]
    exact (mul_le_of_le_one_left (polygonRadius_bounds g hg a.2).1.le a.1.property.2).trans_lt
      (polygonRadius_bounds g hg a.2).2⟩

private theorem polygonMap_continuous (g : ℕ) (hg : 2 ≤ g) :
    Continuous (polygonMap g hg) :=
  cayley.continuous.comp (continuous_induced_rng.mpr
    (polarValue_continuous g (polygonRadius_continuous g hg)))

private theorem nonzero_period (g : ℕ) (hg : 2 ≤ g) : 4 * (g : ℝ) ≠ 0 := by
  have h : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  exact mul_ne_zero (by norm_num) h.ne'

private noncomputable def polarAngle (g : ℕ) (hg : 2 ≤ g) (z : ℂ) :
    AddCircle (4 * (g : ℝ)) :=
  (AddCircle.homeomorphCircle (nonzero_period g hg)).symm
    (AddCircle.homeomorphCircle' ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi)))

private theorem polarAngle_continuousAt (g : ℕ) (hg : 2 ≤ g) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (polarAngle g hg) z :=
  ((AddCircle.homeomorphCircle (nonzero_period g hg)).symm.continuous.continuousAt.comp
    (AddCircle.homeomorphCircle'.continuous.continuousAt.comp
      (Complex.continuousAt_arg_coe_angle hz)))

private theorem norm_smul_polarAngle (g : ℕ) (hg : 2 ≤ g) (z : ℂ) :
    ‖z‖ • direction (polarAngle g hg z) = z := by
  unfold direction polarAngle
  rw [← AddCircle.homeomorphCircle_apply (nonzero_period g hg)]
  rw [(AddCircle.homeomorphCircle (nonzero_period g hg)).apply_symm_apply,
    AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp, Complex.real_smul]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem polarAngle_polarValue (g : ℕ) (hg : 2 ≤ g)
    {R : AddCircle (4 * (g : ℝ)) → ℝ} (hR : ∀ s, 0 < R s)
    (a : PolygonCoordinates g) (ha : a.1 ≠ 0) :
    polarAngle g hg (polarValue g R a) = a.2 := by
  apply AddCircle.injective_toCircle (nonzero_period g hg)
  apply Circle.ext
  change direction (polarAngle g hg (polarValue g R a)) = direction a.2
  have he := norm_smul_polarAngle g hg (polarValue g R a)
  rw [polarValue_norm g hR] at he
  change ((a.1 : ℝ) * R a.2) • _ = ((a.1 : ℝ) * R a.2) • direction a.2 at he
  exact (smul_right_injective ℂ (mul_ne_zero (fun h => ha (Subtype.ext h)) (hR _).ne')) he

private theorem polarValue_mem_image (g : ℕ) (hg : 2 ≤ g)
    {R : AddCircle (4 * (g : ℝ)) → ℝ} (hR : ∀ s, 0 < R s)
    (b : unitInterval) (z : ℂ) (hz : ‖z‖ ≤ (b : ℝ) * R (polarAngle g hg z)) :
    z ∈ polarValue g R '' {a : PolygonCoordinates g | a.1 ≤ b} := by
  let s := polarAngle g hg z
  have hn : 0 ≤ ‖z‖ / R s := div_nonneg (norm_nonneg z) (hR s).le
  have hu : ‖z‖ / R s ≤ (b : ℝ) := (div_le_iff₀ (hR s)).mpr hz
  let a : PolygonCoordinates g := (⟨‖z‖ / R s, hn, hu.trans b.property.2⟩, s)
  refine ⟨a, hu, ?_⟩
  change ((‖z‖ / R s) * R s) • direction s = z
  rw [div_mul_cancel₀ _ (hR s).ne']
  exact norm_smul_polarAngle g hg z

private theorem polarValue_interior_image (g : ℕ) (hg : 2 ≤ g)
    {R : AddCircle (4 * (g : ℝ)) → ℝ} (hR : ∀ s, 0 < R s)
    (hc : Continuous R) (a : PolygonCoordinates g) (b : unitInterval) (ha : a.1 < b) :
    polarValue g R a ∈ interior (polarValue g R '' {a : PolygonCoordinates g | a.1 ≤ b}) := by
  let z := polarValue g R a
  letI : Fact (0 < 4 * (g : ℝ)) := ⟨by
    have h : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    positivity⟩
  by_cases h : a.1 = 0
  · have hb : (0 : ℝ) < b := by exact_mod_cast (h ▸ ha : (0 : unitInterval) < b)
    obtain ⟨s, _, hmin⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty (α := AddCircle (4 * (g : ℝ)))) hc.continuousOn
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset
      (Metric.ball_mem_nhds z (show 0 < (b : ℝ) * R s from mul_pos hb (hR s)))
    intro w hw
    have hz : z = 0 := by simp [z, polarValue, h]
    rw [hz, mem_ball, dist_zero_right] at hw
    apply polarValue_mem_image g hg hR b
    exact hw.le.trans (mul_le_mul_of_nonneg_left (hmin (mem_univ _)) b.property.1)
  · have hz : z ≠ 0 := by
      have hp : 0 < (a.1 : ℝ) := lt_of_le_of_ne a.1.property.1 (fun he => h (Subtype.ext he.symm))
      exact norm_pos_iff.mp (by rw [show z = polarValue g R a from rfl, polarValue_norm g hR]
                                exact mul_pos hp (hR _))
    have hh : ‖z‖ < (b : ℝ) * R (polarAngle g hg z) := by
      change ‖polarValue g R a‖ < _
      rw [polarValue_norm g hR, show z = polarValue g R a from rfl, polarAngle_polarValue g hg hR a h]
      exact mul_lt_mul_of_pos_right ha (hR _)
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset
      (continuous_norm.continuousAt.eventually_lt
        (continuousAt_const.mul (hc.continuousAt.comp (polarAngle_continuousAt g hg hz))) hh)
    exact fun w hw => polarValue_mem_image g hg hR b w (le_of_lt hw)


private theorem sideSupport_formula (g : ℕ) (k : Fin (4 * g)) (t : ℝ) :
    sideSupport g k (t : AddCircle (4 * (g : ℝ))) =
      Real.cos (2 * angleStep g * (t - (k.val : ℝ) - 1/2)) := by
  unfold sideSupport sideNormal direction
  rw [← Circle.coe_inv_eq_conj, AddCircle.toCircle_apply_mk, ← Circle.coe_mul,
    ← div_eq_inv_mul, ← Circle.exp_sub, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  congr 1
  unfold angleStep
  ring

private theorem support_at_own_side (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g))
    (t : unitInterval) :
    Real.cos (angleStep g) ≤
      sideSupport g k (((k.val : ℝ) + t : ℝ) : AddCircle (4 * (g : ℝ))) := by
  rw [sideSupport_formula, show (k.val : ℝ) + t - k.val - 1/2 = (t : ℝ) - 1/2 by ring,
    ← Real.cos_abs (2 * angleStep g * ((t : ℝ) - 1/2)), abs_mul (2 * angleStep g), abs_of_pos (by linarith [(angleStep_bounds g hg).1] :
      0 < 2 * angleStep g)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by linarith [(angleStep_bounds g hg).1])
    (abs_nonneg _)) (by linarith [(angleStep_bounds g hg).2, Real.pi_pos])
  have h := (abs_le.mpr (show -(1/2 : ℝ) ≤ (t : ℝ) - 1/2 ∧ (t : ℝ) - 1/2 ≤ 1/2 by
    constructor <;> linarith [t.property.1, t.property.2]))
  nlinarith [(angleStep_bounds g hg).1]

private noncomputable def sideAngle (g : ℕ) (k : Fin (4 * g)) (t : unitInterval) :
    AddCircle (4 * (g : ℝ)) := (((k.val : ℝ) + t : ℝ) : AddCircle (4 * (g : ℝ)))

private theorem support_order_full (g : ℕ) (hg : 2 ≤ g) (k j : Fin (4 * g))
    (t : unitInterval) :
    let s := (((k.val : ℝ) + t : ℝ) : AddCircle (4 * (g : ℝ)))
    sideSupport g j s ≤ sideSupport g k s ∧
      (sideSupport g j s = sideSupport g k s →
        ∃ v : unitInterval, sideAngle g k t = sideAngle g j v) := by
  dsimp only
  rw [sideSupport_formula, sideSupport_formula]
  have hp : 0 < 4 * (g : ℝ) := by
    have hg' : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    positivity
  let p := 4 * (g : ℝ)
  let δ : ℝ := t - 1/2
  let x : ℝ := (k.val : ℝ) + t - j.val - 1/2
  let m : ℤ := toIcoDiv hp (-p/2) x
  let d : ℤ := (k.val : ℤ) - j.val - m * (4 * g : ℕ)
  have he : toIcoMod hp (-p/2) x = δ + d := by
    rw [← self_sub_toIcoDiv_zsmul]
    change x - m • p = δ + d
    simp only [zsmul_eq_mul, d, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_ofNat]
    dsimp [p, x, δ]
    ring
  have hI := toIcoMod_mem_Ico hp (-p/2) x
  rw [he] at hI
  have hab : |δ + (d : ℝ)| ≤ p/2 := abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hδ : |δ| ≤ 1/2 := abs_le.mpr (by
    dsimp [δ]
    constructor <;> linarith [t.property.1, t.property.2])
  have hl (hd : d ≠ 0) : 1 - |δ| ≤ |δ + (d : ℝ)| := by
    have hm : 1 ≤ |(d : ℝ)| := by
      have h : (1 : ℤ) ≤ |d| := by rw [le_abs]; omega
      exact_mod_cast h
    have htri : |(d : ℝ)| ≤ |δ + (d : ℝ)| + |δ| := by
      simpa only [add_sub_cancel_left, abs_sub_comm] using abs_sub (δ + (d : ℝ)) δ
    linarith
  have hA := (angleStep_bounds g hg).1
  have hA' : 0 < 2 * angleStep g := by linarith
  have hπ : 2 * angleStep g * (p / 2) = Real.pi := by
    unfold angleStep
    change 2 * (Real.pi / p) * (p / 2) = _
    have hp' : p ≠ 0 := hp.ne'
    calc
      _ = Real.pi * (p / p) := by ring
      _ = _ := by simp [hp']
  have he' : 2 * angleStep g * (δ + d) = 2 * angleStep g * x - m * (2 * Real.pi) := by
    rw [← he, ← self_sub_toIcoDiv_zsmul]
    change 2 * angleStep g * (x - m • p) = _
    rw [zsmul_eq_mul, mul_sub]
    have h : (2 * angleStep g) * p = 2 * Real.pi := by
      calc
        _ = 2 * (2 * angleStep g * (p / 2)) := by ring
        _ = _ := by rw [hπ]
    rw [show 2 * angleStep g * ((m : ℝ) * p) = m * ((2 * angleStep g) * p) by ring, h]
  change Real.cos (2 * angleStep g * x) ≤ Real.cos (2 * angleStep g * ((k.val : ℝ) + t - k.val - 1/2)) ∧ _
  have hw : (k.val : ℝ) + t - k.val - 1/2 = δ := by dsimp [δ]; ring
  have hcos : Real.cos (2 * angleStep g * x) = Real.cos (2 * angleStep g * (δ + d)) :=
    (by rw [he', Real.cos_sub_int_mul_two_pi])
  rw [hw, hcos, ← Real.cos_abs (2 * angleStep g * (δ + d)),
    ← Real.cos_abs (2 * angleStep g * δ), abs_mul (2 * angleStep g),
    abs_mul (2 * angleStep g), abs_of_pos hA']
  have hb : 2 * angleStep g * |δ + (d : ℝ)| ≤ Real.pi := by
    rw [← hπ]
    exact mul_le_mul_of_nonneg_left hab hA'.le
  refine ⟨Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hA'.le (abs_nonneg _)) hb ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hA'.le
    by_cases hd : d = 0
    · simp [hd]
    · linarith [hl hd]
  · intro hc
    have heq : |δ + (d : ℝ)| = |δ| := by
      apply le_antisymm
      · by_contra! h
        exact (Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hA'.le (abs_nonneg _)) hb
          (mul_lt_mul_of_pos_left h hA')).ne hc
      · by_cases hd : d = 0
        · simp [hd]
        · linarith [hl hd]
    have hB := abs_le.mp (heq.trans_le hδ)
    refine ⟨⟨(t : ℝ) + d, by dsimp [δ] at hB; constructor <;> linarith [hB.1, hB.2]⟩, ?_⟩
    have hsum : (k.val : ℝ) + t = ((j.val : ℝ) + ((t : ℝ) + d)) + m • (4 * (g : ℝ)) := by
      simp only [d, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat,
        zsmul_eq_mul]
      ring
    unfold sideAngle
    change (↑((k.val : ℝ) + t) : AddCircle (4 * (g : ℝ))) =
      ↑((j.val : ℝ) + ((t : ℝ) + d))
    rw [hsum]
    simp

private def edgeTag (g : ℕ) (i : Fin g) (j : Fin 4) : Fin (4 * g) :=
  ⟨4 * i.val + j.val, side_tag_lt g i j⟩

private def edgeBlock {g : ℕ} (k : Fin (4 * g)) : Fin g := ⟨k.val / 4, by omega⟩

private def edgeLocal {g : ℕ} (k : Fin (4 * g)) : Fin 4 := ⟨k.val % 4, by omega⟩

private theorem edgeTag_parts (g : ℕ) (k : Fin (4 * g)) :
    edgeTag g (edgeBlock k) (edgeLocal k) = k := by
  apply Fin.ext
  dsimp [edgeTag, edgeBlock, edgeLocal]
  omega

private theorem side_tag_form (g : ℕ) (i : Fin g) (j : Fin 4) (t : unitInterval) :
    side g i j t = (1, sideAngle g (edgeTag g i j) t) := by
  refine Prod.ext rfl ?_
  change (↑(4 * (i.val : ℝ) + j.val + (t : ℝ)) : AddCircle (4 * (g : ℝ))) =
    ↑(((4 * i.val + j.val : ℕ) : ℝ) + (t : ℝ))
  push_cast
  rfl

private theorem tagged_side (g : ℕ) (k : Fin (4 * g)) (t : unitInterval) :
    (1, sideAngle g k t) = side g (edgeBlock k) (edgeLocal k) t := by
  rw [side_tag_form, edgeTag_parts]

private theorem support_order (g : ℕ) (hg : 2 ≤ g) (k j : Fin (4 * g))
    (t : unitInterval) :
    let s := sideAngle g k t
    sideSupport g j s ≤ sideSupport g k s ∧
      (j ≠ k → (0 : ℝ) < t → (t : ℝ) < 1 → sideSupport g j s < sideSupport g k s) := by
  letI := polygon_period_pos g hg
  obtain ⟨hle, heq⟩ := support_order_full g hg k j t
  refine ⟨hle, fun hj h₀ h₁ => lt_of_le_of_ne hle (fun h => ?_)⟩
  obtain ⟨u, hu⟩ := heq h
  have hp : ((1 : unitInterval), sideAngle g k t) = (1, sideAngle g j u) := Prod.ext rfl hu
  rw [tagged_side, tagged_side] at hp
  by_cases hu' : u = 1
  · have hv : side g (edgeBlock k) (edgeLocal k) t ∈ vertex g :=
      hp ▸ ((side_vertex_iff g _ _ _).mpr (Or.inr hu'))
    exact ((side_vertex_iff g _ _ _).mp hv).elim
      (fun h => h₀.ne' (congrArg Subtype.val h)) (fun h => h₁.ne (congrArg Subtype.val h))
  · obtain ⟨hB, hL, _⟩ := side_inj g h₁
      (lt_of_le_of_ne u.property.2 (fun e => hu' (Subtype.ext e))) hp
    exact hj (by rw [← edgeTag_parts g j, ← edgeTag_parts g k, hB, hL])

private theorem maxSupport_on_side (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g))
    (t : unitInterval) :
    let s := (((k.val : ℝ) + t : ℝ) : AddCircle (4 * (g : ℝ)))
    maxSupport g hg s = sideSupport g k s := by
  dsimp only
  unfold maxSupport
  apply le_antisymm
  · exact max_le (support_at_own_side g hg k t)
      (Finset.sup'_le _ _ fun j _ => (support_order g hg k j t).1)
  · exact (Finset.le_sup' (fun j => sideSupport g j _) (Finset.mem_univ k)).trans (le_max_right _ _)

private noncomputable def flipDisk (b : ℝ) (z : ℂ) : ℂ :=
  ((b : ℂ) - z) / (1 - (b : ℂ) * z)

private noncomputable def chordValue (b : ℝ) (z : ℂ) : ℝ :=
  2 * z.re - b * (1 + Complex.normSq z)

private theorem boost_denom_ne (b : ℝ) {z : ℂ} (hb : |b| < 1) (hz : ‖z‖ < 1) :
    1 - (b : ℂ) * z ≠ 0 := by
  intro he
  have hh := congrArg norm (eq_of_sub_eq_zero he)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hh
  have h : |b| * ‖z‖ < 1 := calc
    _ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg _) hb.le
    _ < 1 := hz
  exact h.ne hh.symm

private theorem flipDisk_on_chord (b : ℝ) {z : ℂ} (hd : 1 - (b : ℂ) * z ≠ 0) :
    flipDisk b z = starRingEnd ℂ z ↔ chordValue b z = 0 := by
  rw [flipDisk, div_eq_iff hd]
  let cz := starRingEnd ℂ z
  have he : cz * z = (Complex.normSq z : ℂ) := by rw [mul_comm]; exact Complex.mul_conj z
  have ha : z + cz = ((2 * z.re : ℝ) : ℂ) := Complex.add_conj z
  have hr : cz * (1 - (b : ℂ) * z) = cz - (b : ℂ) * Complex.normSq z := by
    rw [mul_sub, mul_one, mul_left_comm, he]
  rw [hr]
  have heq : (b : ℂ) - z = cz - (b : ℂ) * Complex.normSq z ↔
      z + cz = (b : ℂ) * (1 + Complex.normSq z) := by
    constructor <;> intro h <;> linear_combination -h
  rw [heq, ha, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    Complex.ofReal_inj, chordValue, sub_eq_zero]

private theorem flipDisk_chordValue (b : ℝ) {z : ℂ} (hd : 1 - (b : ℂ) * z ≠ 0) :
    chordValue b (flipDisk b z) =
      -(1 - b ^ 2) * chordValue b z / normSq (1 - (b : ℂ) * z) := by
  let D := normSq (1 - (b : ℂ) * z)
  have hD : 0 < D := normSq_pos.mpr hd
  have hr : (flipDisk b z).re =
      (b * (1 + normSq z) - (1 + b ^ 2) * z.re) / D := by
    rw [flipDisk, Complex.div_re, ← add_div]
    change _ / D = _
    congr 1
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hn : 1 + normSq (flipDisk b z) =
      ((1 + b ^ 2) * (1 + normSq z) - 4 * b * z.re) / D := by
    rw [flipDisk, normSq_div]
    change 1 + normSq ((b : ℂ) - z) / D = _
    calc
      _ = (D + normSq ((b : ℂ) - z)) / D := by field_simp
      _ = _ := by
        congr 1
        dsimp only [D]
        simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
        ring
  unfold chordValue
  rw [hr, hn, ← mul_div_assoc 2, ← mul_div_assoc b, ← sub_div]
  congr 1
  ring

private theorem toDisk_pos_smul (b : ℝ) (hb : |b| < 1) (w : Disk) :
    let s : {r : ℝ // 0 < r} := ⟨(1-b)/(1+b), by
      have hb' := abs_lt.mp hb
      exact div_pos (by linarith [hb'.2]) (by linarith [hb'.1])⟩
    (toDisk (s • fromDisk w) : ℂ) = -flipDisk b w := by
  dsimp only
  let s : {r : ℝ // 0 < r} := ⟨(1-b)/(1+b), by
      have hb' := abs_lt.mp hb
      exact div_pos (by linarith [hb'.2]) (by linarith [hb'.1])⟩
  have h₁ := halfPlane_add_I_ne (s • fromDisk w)
  have h₂ := boost_denom_ne b hb (disk_norm w)
  change ((↑(s • fromDisk w) : ℂ) - Complex.I) /
    (↑(s • fromDisk w) + Complex.I) = _
  unfold flipDisk
  rw [div_eq_iff h₁]
  simp only [coe_pos_real_smul, Complex.real_smul] at *
  change (↑(s : ℝ) : ℂ) * (Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ))) - Complex.I =
    _ * ((↑(s : ℝ) : ℂ) * (Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ))) + Complex.I)
  have h₃ : (1 : ℂ) + (b : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + b ≠ 0 by linarith [(abs_lt.mp hb).1])
  simp only [s, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [h₂, h₃, disk_one_sub_ne w]
  ring

private theorem circle_side_parameter (g : ℕ) (hg : 2 ≤ g)
    (s : AddCircle (4 * (g : ℝ))) :
    ∃ (k : Fin (4 * g)) (t : unitInterval),
      s = (((k.val : ℝ) + t : ℝ) : AddCircle (4 * (g : ℝ))) := by
  letI : Fact (0 < 4 * (g : ℝ)) := ⟨by
    have h : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    positivity⟩
  let a := AddCircle.equivIco (4 * (g : ℝ)) 0 s
  have ha : 0 ≤ (a : ℝ) := a.property.1
  have hb : (a : ℝ) < ((4 * g : ℕ) : ℝ) := by
    simpa only [zero_add, Nat.cast_mul, Nat.cast_ofNat] using a.property.2
  let k : Fin (4 * g) := ⟨⌊(a : ℝ)⌋₊, (Nat.floor_lt ha).mpr hb⟩
  let t : unitInterval := ⟨(a : ℝ) - k.val,
    sub_nonneg.mpr (Nat.floor_le ha), (Nat.self_sub_floor_lt_one (a : ℝ)).le⟩
  refine ⟨k, t, ?_⟩
  rw [show (k.val : ℝ) + t = a by dsimp [t]; ring]
  exact AddCircle.coe_equivIco.symm

private theorem kleinRadius_support (g : ℕ) (hg : 2 ≤ g)
    (s : AddCircle (4 * (g : ℝ))) :
    kleinRadius g hg s * maxSupport g hg s = kleInside g := by
  have hc : 0 < maxSupport g hg s :=
    ((vertexR_bounds g hg).1.trans (vertexR_bounds g hg).2).trans_le (le_max_left _ _)
  exact div_mul_cancel₀ _ hc.ne'

private theorem klein_radius_conversion (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let v := u / (1 + Real.sqrt (1 - u ^ 2))
    2 * v / (1 + v ^ 2) = u := by
  let s := Real.sqrt (1 - u ^ 2)
  have hs : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
  have hp : 0 < 1 + s := by linarith [Real.sqrt_nonneg (1 - u ^ 2)]
  change 2 * (u / (1 + s)) / (1 + (u / (1 + s)) ^ 2) = u
  apply (div_eq_iff (show (1 + (u / (1 + s)) ^ 2) ≠ 0 by positivity)).mpr
  field_simp [hp.ne']
  linear_combination -u * hs

private theorem klein_radial_le {u v : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hv : 0 ≤ v) (hv' : v < 1) :
    2 * u / (1 + u^2) ≤ 2 * v / (1 + v^2) ↔ u ≤ v := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  have hp : 0 < 1 - u * v := by
    have h : u * v ≤ u := mul_le_of_le_one_right hu hv'.le
    linarith
  rw [show 2 * v * (1 + u ^ 2) - 2 * u * (1 + v ^ 2) =
      (2 * (1 - u * v)) * (v - u) by ring]
  rw [mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

private theorem diskPolygon_halfspaces (g : ℕ) (hg : 2 ≤ g) (w : Disk) :
    (w : ℂ) ∈ Set.range (polarValue g (polygonRadius g hg)) ↔
      ∀ k : Fin (4 * g), chordValue (kleInside g) (starRingEnd ℂ (sideNormal g k) * (w : ℂ)) ≤ 0 := by
  let z := (w : ℂ)
  let s := polarAngle g hg z
  let r := ‖z‖
  let R := polygonRadius g hg s
  let u := kleinRadius g hg s
  let M := maxSupport g hg s
  let b := kleInside g
  have hU : 0 < u ∧ u < 1 := kleinRadius_bounds g hg _
  have hR : 0 < R ∧ R < 1 := polygonRadius_bounds g hg _
  have hM : 0 < M :=
    ((vertexR_bounds g hg).1.trans (vertexR_bounds g hg).2).trans_le (le_max_left _ _)
  have hb : 0 < b := (kleInside_bounds g hg).1
  have hh : u * M = b := kleinRadius_support g hg s
  have hK : 2 * R / (1 + R ^ 2) = u := klein_radius_conversion u hU.1.le hU.2.le
  have hF (k : Fin (4 * g)) :
      chordValue (kleInside g) (starRingEnd ℂ (sideNormal g k) * z) ≤ 0 ↔
        (2 * r / (1 + r^2)) * sideSupport g k s ≤ b := by
    unfold chordValue
    have hN : normSq (starRingEnd ℂ (sideNormal g k) * z) = r ^ 2 := by
      rw [normSq_mul, normSq_conj]
      change normSq ((Circle.exp _ : Circle) : ℂ) * normSq z = _
      rw [Circle.normSq_coe, one_mul, normSq_eq_norm_sq]
    rw [hN]
    have hZ := norm_smul_polarAngle g hg z
    have hRe : (starRingEnd ℂ (sideNormal g k) * z).re = r * sideSupport g k s := by
      calc
        _ = (r • (starRingEnd ℂ (sideNormal g k) * direction s)).re := by
          rw [← mul_smul_comm, hZ]
        _ = _ := Complex.smul_re _ _
    rw [hRe, sub_nonpos, ← mul_div_right_comm, div_le_iff₀ (by positivity)]
    rw [mul_assoc]
  have hsmall : r ≤ R ↔ ∀ k, (2 * r / (1 + r^2)) * sideSupport g k s ≤ b := by
    rw [← klein_radial_le (norm_nonneg _) (disk_norm w) hR.1.le hR.2, hK,
      ← mul_le_mul_iff_left₀ hM, hh]
    constructor
    · intro h k
      apply le_trans _ h
      exact mul_le_mul_of_nonneg_left
        ((Finset.le_sup' (fun j => sideSupport g j s) (Finset.mem_univ k)).trans (le_max_right _ _))
        (by positivity)
    · intro h
      obtain ⟨k, t, he⟩ := circle_side_parameter g hg s
      have he' : M = sideSupport g k s := by
        dsimp only [M]
        rw [he, maxSupport_on_side g hg k t]
      rw [he']
      exact h k
  have hrange : z ∈ Set.range (polarValue g (polygonRadius g hg)) ↔ r ≤ R := by
    constructor
    · rintro ⟨a, ha⟩
      by_cases h : a.1 = 0
      · simp [h, polarValue] at ha
        change ‖z‖ ≤ R
        rw [← ha, norm_zero]
        exact hR.1.le
      · have he := polarAngle_polarValue g hg (fun s => (polygonRadius_bounds g hg s).1) a h
        change ‖z‖ ≤ polygonRadius g hg (polarAngle g hg z)
        rw [← ha, he, polarValue_norm g (fun s => (polygonRadius_bounds g hg s).1)]
        exact mul_le_of_le_one_left (polygonRadius_bounds g hg a.2).1.le a.1.property.2
    · intro h
      have hc : ‖z‖ ≤ ((1 : unitInterval) : ℝ) * polygonRadius g hg (polarAngle g hg z) := by
        simpa [R, r, s] using h
      exact image_subset_range _ _ (polarValue_mem_image g hg
        (fun s => (polygonRadius_bounds g hg s).1) 1 z hc)
  exact hrange.trans (hsmall.trans (forall_congr' fun k => (hF k).symm))

private theorem normalized_chord (c s r : ℝ) (hr : r ^ 2 = 2 * c ^ 2 - 1)
    (hcs : c ^ 2 + s ^ 2 = 1) (hr' : r ^ 2 < 1) (hc : 0 < c) (u : ℂ)
    (hd : 1 + (r : ℂ) * u ≠ 0) :
    let w := (u + (r : ℂ)) / (1 + (r : ℂ) * u)
    (2 * (c * w.re + s * w.im) ≤ (r / c) * (1 + normSq w) ↔
      c * (s * u.im) + s ^ 2 * u.re ≤ 0) ∧
    (2 * (c * w.re + s * w.im) = (r / c) * (1 + normSq w) ↔
      c * (s * u.im) + s ^ 2 * u.re = 0) := by
  dsimp only
  let D := normSq (1 + (r : ℂ) * u)
  have hD : 0 < D := normSq_pos.mpr hd
  let x := u.re
  let y := u.im
  let Q := x ^ 2 + y ^ 2
  have hre : ((u + (r : ℂ)) / (1 + (r : ℂ) * u)).re =
      ((1 + r ^ 2) * x + r * (1 + Q)) / D := by
    rw [Complex.div_re, ← add_div]
    change _ / D = _
    congr 1
    simp only [add_re, ofReal_re, one_re, mul_re, ofReal_im, zero_mul, sub_zero,
      add_im, one_im, add_zero, zero_add, mul_im]
    dsimp [x, y, Q]
    ring
  have him : ((u + (r : ℂ)) / (1 + (r : ℂ) * u)).im = (1 - r ^ 2) * y / D := by
    rw [Complex.div_im, ← sub_div]
    change _ / D = _
    congr 1
    simp only [add_re, ofReal_re, one_re, mul_re, ofReal_im, zero_mul, sub_zero,
      add_im, one_im, add_zero, zero_add, mul_im]
    dsimp [x, y]
    ring
  have hN : 1 + normSq ((u + (r : ℂ)) / (1 + (r : ℂ) * u)) =
      ((1 + r ^ 2) * (1 + Q) + 4 * r * x) / D := by
    rw [normSq_div]
    change 1 + normSq (u + (r : ℂ)) / D = _
    calc
      _ = (D + normSq (u + (r : ℂ))) / D := by field_simp
      _ = _ := by
        congr 1
        dsimp only [D, Q, x, y]
        simp only [Complex.normSq_apply, add_re, ofReal_re, one_re, mul_re, ofReal_im, zero_mul,
          sub_zero, add_im, one_im, add_zero, zero_add, mul_im]
        ring
  have hF :
      c * (2 * (c * ((1 + r ^ 2) * x + r * (1 + Q)) + s * ((1 - r ^ 2) * y))) -
        r * ((1 + r ^ 2) * (1 + Q) + 4 * r * x) =
      (2 * (1 - r ^ 2)) * (c * (s * y) + s ^ 2 * x) := by
    linear_combination (2 * x + r * (1 + Q)) * (-hr) -
      2 * (1 - r^2) * x * hcs
  have hc' : 0 < 2 * (1 - r ^ 2) := by linarith
  constructor <;> rw [hre, him, hN, ← mul_div_assoc c, ← mul_div_assoc s, ← add_div,
    ← mul_div_assoc 2, ← mul_div_assoc (r / c)]
  · rw [div_le_div_iff_of_pos_right hD, ← mul_le_mul_iff_right₀ hc]
    rw [← mul_assoc c (r / c), show c * (r / c) = r by field_simp]
    rw [← sub_nonpos, hF]
    simpa only [mul_zero] using
      (mul_le_mul_iff_right₀ hc' :
        (2 * (1 - r ^ 2)) * (c * (s * y) + s ^ 2 * x) ≤ (2 * (1 - r ^ 2)) * 0 ↔
          c * (s * y) + s ^ 2 * x ≤ 0)
  · rw [div_left_inj' hD.ne', ← mul_right_inj' hc.ne']
    rw [← mul_assoc c (r / c), show c * (r / c) = r by field_simp]
    rw [← sub_eq_zero, hF, mul_eq_zero, or_iff_right hc'.ne']

private noncomputable def rotationGL (θ : ℝ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero
    !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] (by
      rw [det_fin_two]
      change Real.cos θ * Real.cos θ - Real.sin θ * (-Real.sin θ) ≠ 0
      nlinarith [Real.sin_sq_add_cos_sq θ])

private theorem rotationGL_pos (θ : ℝ) : 0 < (rotationGL θ).det.val := by
  change 0 < Matrix.det (!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] : Matrix (Fin 2) (Fin 2) ℝ)
  rw [det_fin_two]
  change _ < Real.cos θ * Real.cos θ - Real.sin θ * (-Real.sin θ)
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem toDisk_rotation (θ : ℝ) (z : ℍ) :
    (toDisk (rotationGL θ • z) : ℂ) =
      (Circle.exp (2 * θ) : ℂ) * (toDisk z : ℂ) := by
  let c : ℂ := Real.cos θ
  let s : ℂ := Real.sin θ
  let N := c * (z : ℂ) + s
  let D := -s * (z : ℂ) + c
  let U := c + s * Complex.I
  let V := c - s * Complex.I
  have hsum : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hUV : U * V = 1 := by
    dsimp [U, V]
    linear_combination hsum - s ^ 2 * Complex.I_mul_I
  have hD : D ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (rotationGL θ) z
    change ((↑(-Real.sin θ) : ℂ) * (z : ℂ) + (Real.cos θ : ℂ)) ≠ 0 at h
    simpa only [Complex.ofReal_neg] using h
  have hN₁ : N - Complex.I * D = U * ((z : ℂ) - Complex.I) := by
    dsimp [N, D, U]
    linear_combination s * Complex.I_mul_I
  have hN₂ : N + Complex.I * D = V * ((z : ℂ) + Complex.I) := by
    dsimp [N, D, V]
    linear_combination s * Complex.I_mul_I
  have hz : ((rotationGL θ • z : ℍ) : ℂ) = N / D := by
    rw [coe_smul_of_det_pos (rotationGL_pos θ)]
    change (c * (z : ℂ) + s) / (((↑(-Real.sin θ) : ℂ) * (z : ℂ) + c)) = _
    rw [Complex.ofReal_neg]
  have hU : (Circle.exp (2 * θ) : ℂ) = U ^ 2 := by
    rw [show 2 * θ = θ + θ by ring, Circle.exp_add, Circle.coe_mul, Circle.coe_exp, pow_two]
    have h : Complex.exp ((θ : ℂ) * Complex.I) = U := by
      dsimp [U, c, s]
      simpa only [Complex.ofReal_sin, Complex.ofReal_cos] using Complex.exp_mul_I (θ : ℂ)
    rw [h]
  have h₁ := halfPlane_add_I_ne (rotationGL θ • z)
  have h₂ := halfPlane_add_I_ne z
  change (((rotationGL θ • z : ℍ) : ℂ) - Complex.I) /
    (((rotationGL θ • z : ℍ) : ℂ) + Complex.I) = _
  rw [div_eq_iff h₁, hz, hU]
  change N / D - Complex.I =
    U ^ 2 * (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) * (N / D + Complex.I)
  rw [sub_eq_iff_eq_add] at hN₁
  have h₃ : N / D - Complex.I = (U * ((z : ℂ) - Complex.I)) / D := by
    apply (eq_div_iff hD).mpr
    rw [sub_mul, div_mul_cancel₀ _ hD, ← sub_eq_iff_eq_add] at *
    exact hN₁
  have h₄ : N / D + Complex.I = (V * ((z : ℂ) + Complex.I)) / D := by
    apply (eq_div_iff hD).mpr
    rw [add_mul, div_mul_cancel₀ _ hD, hN₂]
  rw [h₃, h₄]
  calc
    _ = (U * (U * V)) * ((z : ℂ) - Complex.I) / D := by rw [hUV, mul_one]
    _ = _ := by field_simp [hD, h₂]

private noncomputable def matrixMob (m : GL (Fin 2) ℝ) (hm : 0 < m.det.val) : mobiusGroup :=
  ⟨Homeomorph.smul m, ⟨m, hm, fun _ => rfl⟩⟩

private noncomputable def rotationMob (θ : ℝ) : mobiusGroup :=
  matrixMob (rotationGL θ) (rotationGL_pos θ)

private theorem toDisk_rotationMob (θ : ℝ) (z : ℍ) :
    (toDisk (mob (rotationMob θ) z) : ℂ) =
      (Circle.exp (2 * θ) : ℂ) * (toDisk z : ℂ) :=
  toDisk_rotation θ z

private noncomputable def stretchRatio (b : ℝ) (hb : |b| < 1) : {r : ℝ // 0 < r} :=
  ⟨(1-b)/(1+b), by
    have hb' := abs_lt.mp hb
    exact div_pos (by linarith [hb'.2]) (by linarith [hb'.1])⟩

private noncomputable def stretchGL (s : {r : ℝ // 0 < r}) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(s : ℝ), 0; 0, 1] (by
    rw [Matrix.det_fin_two]
    change (s : ℝ) * 1 - 0 * 0 ≠ 0
    simpa using s.property.ne')

private theorem stretchGL_pos (s : {r : ℝ // 0 < r}) : 0 < (stretchGL s).det.val := by
  change 0 < Matrix.det (!![(s : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
  rw [Matrix.det_fin_two]
  change 0 < (s : ℝ) * 1 - 0 * 0
  simpa using s.property

private theorem stretchGL_smul (s : {r : ℝ // 0 < r}) (z : ℍ) : stretchGL s • z = s • z := by
  apply UpperHalfPlane.ext
  rw [mobius_affine (stretchGL s) (stretchGL_pos s) (by rfl), coe_pos_real_smul, Complex.real_smul]
  change (((s : ℝ) / 1 : ℝ) : ℂ) * z + ((0 / 1 : ℝ) : ℂ) = _
  simp

private noncomputable def flipMob (b : ℝ) (hb : |b| < 1) : mobiusGroup :=
  rotationMob (Real.pi / 2) *
    matrixMob (stretchGL (stretchRatio b hb)) (stretchGL_pos (stretchRatio b hb))

private theorem toDisk_flipMob (b : ℝ) (hb : |b| < 1) (z : ℍ) :
    (toDisk (mob (flipMob b hb) z) : ℂ) = flipDisk b (toDisk z : ℂ) := by
  change (toDisk (mob (rotationMob (Real.pi / 2)) (stretchGL (stretchRatio b hb) • z)) : ℂ) = _
  rw [toDisk_rotationMob, stretchGL_smul]
  have h := toDisk_pos_smul b hb (toDisk z)
  rw [disk_right_inv] at h
  rw [show (toDisk (stretchRatio b hb • z) : ℂ) = -flipDisk b (toDisk z : ℂ) from h]
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
  ring


private theorem polygonRadius_reverse (g : ℕ) (hg : 2 ≤ g) (k j : Fin (4 * g))
    (t : unitInterval) :
    polygonRadius g hg (sideAngle g k t) =
      polygonRadius g hg (sideAngle g j (unitInterval.symm t)) := by
  unfold polygonRadius kleinRadius sideAngle
  rw [maxSupport_on_side g hg k t, maxSupport_on_side g hg j (unitInterval.symm t),
    sideSupport_formula, sideSupport_formula, unitInterval.coe_symm_eq]
  rw [show 2 * angleStep g * ((j.val : ℝ) + (1 - (t : ℝ)) - j.val - 1/2) =
    -(2 * angleStep g * ((k.val : ℝ) + t - k.val - 1/2)) by ring, Real.cos_neg]

private theorem side_direction_formula (g : ℕ) (k : Fin (4 * g)) (t : unitInterval) :
    starRingEnd ℂ (sideNormal g k) * direction (sideAngle g k t) =
      (Circle.exp (2 * angleStep g * ((t : ℝ) - 1/2)) : ℂ) := by
  unfold sideAngle sideNormal direction
  rw [← Circle.coe_inv_eq_conj, AddCircle.toCircle_apply_mk, ← Circle.coe_mul,
    ← div_eq_inv_mul, ← Circle.exp_sub]
  congr 2
  unfold angleStep
  ring

private theorem polygon_chord_measure (g : ℕ) (hg : 2 ≤ g)
    (k j : Fin (4 * g)) (t : unitInterval) :
    let s := sideAngle g k t
    let a : PolygonCoordinates g := (1, s)
    let R := polygonRadius g hg s
    let u := kleinRadius g hg s
    let z := polarValue g (polygonRadius g hg) a
    chordValue (kleInside g) (starRingEnd ℂ (sideNormal g j) * z) =
      (1 + R ^ 2) * u * (sideSupport g j s - sideSupport g k s) := by
  dsimp only
  let s := sideAngle g k t
  let R := polygonRadius g hg s
  let u := kleinRadius g hg s
  let z := polarValue g (polygonRadius g hg) (1, s)
  have hz : z = R • direction s := by simp [z, R, polarValue]
  have hn : Complex.normSq (starRingEnd ℂ (sideNormal g j) * z) = R ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_conj]
    change normSq ((Circle.exp _ : Circle) : ℂ) * normSq z = _
    rw [Circle.normSq_coe, one_mul, Complex.normSq_eq_norm_sq]
    have h := polarValue_norm g (fun s => (polygonRadius_bounds g hg s).1) (1, s)
    simpa [z, R] using congrArg (fun v : ℝ => v ^ 2) h
  have he : (starRingEnd ℂ (sideNormal g j) * z).re = R * sideSupport g j s := by
    rw [hz, mul_smul_comm, Complex.smul_re]
    rfl
  have hK : 2 * R = (1 + R ^ 2) * u := by
    have hu := kleinRadius_bounds g hg s
    have h := klein_radius_conversion u hu.1.le hu.2.le
    have hh : 2 * R / (1 + R ^ 2) = u := h
    have hk := (div_eq_iff (show (1 + R ^ 2) ≠ 0 by positivity)).mp hh
    simpa [mul_comm] using hk
  have hM : u * sideSupport g k s = kleInside g := by
    have h := kleinRadius_support g hg s
    have he : maxSupport g hg s = sideSupport g k s := maxSupport_on_side g hg k t
    rwa [he] at h
  change chordValue (kleInside g) (starRingEnd ℂ (sideNormal g j) * z) = _
  unfold chordValue
  rw [hn, he, ← mul_assoc, hK, ← hM]
  ring

private theorem boundary_flip_formula (g : ℕ) (hg : 2 ≤ g)
    (k j : Fin (4 * g)) (t : unitInterval) :
    let z := polarValue g (polygonRadius g hg) (1, sideAngle g k t)
    let w := polarValue g (polygonRadius g hg) (1, sideAngle g j (unitInterval.symm t))
    flipDisk (kleInside g) (starRingEnd ℂ (sideNormal g k) * z) =
      starRingEnd ℂ (sideNormal g j) * w := by
  dsimp only
  let b := kleInside g
  let r := polygonRadius g hg (sideAngle g k t)
  let z := polarValue g (polygonRadius g hg) (1, sideAngle g k t)
  let w := polarValue g (polygonRadius g hg) (1, sideAngle g j (unitInterval.symm t))
  let n := starRingEnd ℂ (sideNormal g k) * z
  have hb : |b| < 1 := by
    obtain ⟨h, h'⟩ := kleInside_bounds g hg
    rw [abs_of_pos h]
    exact h'.trans_le (Real.cos_le_one _)
  have hn : ‖n‖ < 1 := by
    dsimp only [n, z]
    rw [norm_mul, norm_conj]
    change ‖((Circle.exp _ : Circle) : ℂ)‖ * ‖polarValue g (polygonRadius g hg) _‖ < 1
    rw [Circle.norm_coe, one_mul,
      polarValue_norm g (fun s => (polygonRadius_bounds g hg s).1)]
    simpa using (polygonRadius_bounds g hg (sideAngle g k t)).2
  have hchord : chordValue b n = 0 := by
    dsimp only [b, n, z]
    rw [polygon_chord_measure]
    ring
  have he := (flipDisk_on_chord b (boost_denom_ne b hb hn)).mpr hchord
  change flipDisk b n = starRingEnd ℂ (sideNormal g j) * w
  rw [he]
  have hz' : n = r • (Circle.exp (2 * angleStep g * ((t : ℝ) - 1/2)) : ℂ) := by
    dsimp only [n, z, polarValue]
    rw [show (((1 : unitInterval) : ℝ)) = 1 from rfl, one_mul, mul_smul_comm,
      side_direction_formula]
  have hw' : starRingEnd ℂ (sideNormal g j) * w =
      r • (Circle.exp (-(2 * angleStep g * ((t : ℝ) - 1/2))) : ℂ) := by
    dsimp only [w, polarValue]
    rw [show (((1 : unitInterval) : ℝ)) = 1 from rfl, one_mul, mul_smul_comm,
      side_direction_formula, ← polygonRadius_reverse g hg k j t, unitInterval.coe_symm_eq]
    congr 3
    ring
  rw [hz', hw', Circle.exp_neg, Circle.coe_inv_eq_conj]
  simp [Complex.real_smul]

private theorem polygonRadius_vertex (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g)) :
    polygonRadius g hg (sideAngle g k 0) = vertexR g := by
  let a := angleStep g
  let r := vertexR g
  let s := sideAngle g k 0
  let R := polygonRadius g hg s
  let u := kleinRadius g hg s
  have hr : 0 < r ∧ r < 1 := by
    obtain ⟨h, h'⟩ := vertexR_bounds g hg
    exact ⟨h, h'.trans_le (Real.cos_le_one _)⟩
  have hc : 0 < Real.cos a := (vertexR_bounds g hg).1.trans (vertexR_bounds g hg).2
  have hrSq : r ^ 2 = 2 * Real.cos a ^ 2 - 1 := by
    obtain ⟨ha, hb⟩ := angleStep_bounds g hg
    have h : 0 < Real.cos (2 * a) :=
      Real.cos_pos_of_mem_Ioo ⟨by dsimp [a]; linarith [Real.pi_pos],
        by dsimp [a]; linarith [Real.pi_pos]⟩
    change (Real.sqrt (Real.cos (2 * a))) ^ 2 = _
    rw [Real.sq_sqrt h.le, Real.cos_two_mul]
  have hs : maxSupport g hg s = Real.cos a := by
    have he : maxSupport g hg s = sideSupport g k s := maxSupport_on_side g hg k 0
    rw [he]
    unfold s sideAngle
    rw [sideSupport_formula]
    change Real.cos (2 * a * ((k.val : ℝ) + 0 - k.val - 1/2)) = Real.cos a
    rw [show 2 * a * ((k.val : ℝ) + 0 - k.val - 1/2) = -a by ring, Real.cos_neg]
  have hu : u = 2 * r / (1 + r ^ 2) := by
    unfold u kleinRadius
    rw [hs]
    change (r / Real.cos a) / Real.cos a = _
    rw [hrSq]
    field_simp
    ring
  have hR := polygonRadius_bounds g hg s
  have hh : 2 * R / (1 + R ^ 2) = 2 * r / (1 + r ^ 2) := by
    have h := kleinRadius_bounds g hg s
    exact (klein_radius_conversion u h.1.le h.2.le).trans hu
  exact le_antisymm ((klein_radial_le hR.1.le hR.2 hr.1.le hr.2).mp hh.le)
    ((klein_radial_le hr.1.le hr.2 hR.1.le hR.2).mp hh.ge)

private noncomputable def sideNormalize (g : ℕ) (k : Fin (4 * g)) : mobiusGroup :=
  rotationMob (-((2 * (k.val : ℝ) + 1) * angleStep g) / 2)

private theorem toDisk_sideNormalize (g : ℕ) (k : Fin (4 * g)) (z : ℍ) :
    (toDisk (mob (sideNormalize g k) z) : ℂ) =
      starRingEnd ℂ (sideNormal g k) * (toDisk z : ℂ) := by
  rw [sideNormalize, toDisk_rotationMob, sideNormal, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  congr 3
  ring

private theorem kleInside_abs_lt (g : ℕ) (hg : 2 ≤ g) : |kleInside g| < 1 := by
  obtain ⟨h, h'⟩ := kleInside_bounds g hg
  rw [abs_of_pos h]
  exact h'.trans_le (Real.cos_le_one _)

private theorem toDisk_polygonMap (g : ℕ) (hg : 2 ≤ g) (a : PolygonCoordinates g) :
    (toDisk (polygonMap g hg a) : ℂ) = polarValue g (polygonRadius g hg) a := by
  unfold polygonMap
  exact congrArg Subtype.val (disk_left_inv _)

private theorem polygon_side_pairing (g : ℕ) (hg : 2 ≤ g) (k j : Fin (4 * g))
    (t : unitInterval) :
    mob (flipMob (kleInside g) (kleInside_abs_lt g hg) * sideNormalize g k)
      (polygonMap g hg (1, sideAngle g k t)) =
        mob (sideNormalize g j) (polygonMap g hg (1, sideAngle g j (unitInterval.symm t))) := by
  apply cayley.symm.injective
  apply Subtype.ext
  change (toDisk (mob (flipMob (kleInside g) (kleInside_abs_lt g hg))
    (mob (sideNormalize g k) (polygonMap g hg (1, sideAngle g k t)))) : ℂ) =
      (toDisk (mob (sideNormalize g j)
        (polygonMap g hg (1, sideAngle g j (unitInterval.symm t)))) : ℂ)
  rw [toDisk_flipMob, toDisk_sideNormalize, toDisk_sideNormalize, toDisk_polygonMap, toDisk_polygonMap]
  exact boundary_flip_formula g hg k j t

private theorem boundary_has_side (g : ℕ) (hg : 2 ≤ g) (a : PolygonCoordinates g)
    (ha : a.1 = 1) :
    ∃ (i : Fin g) (j : Fin 4) (t : unitInterval), a = side g i j t := by
  obtain ⟨k, t, ht⟩ := circle_side_parameter g hg a.2
  let i : Fin g := ⟨k.val / 4, by omega⟩
  let j : Fin 4 := ⟨k.val % 4, by omega⟩
  refine ⟨i, j, t, Prod.ext ha ?_⟩
  change a.2 = (((4 * (i.val : ℝ) + j.val + t : ℝ)) : AddCircle (4 * (g : ℝ)))
  rw [ht]
  have h : (k.val : ℝ) = 4 * (i.val : ℝ) + j.val := by
    exact_mod_cast (show k.val = 4 * i.val + j.val by dsimp [i, j]; omega)
  rw [h]

private noncomputable def planeChord (g : ℕ) (k : Fin (4 * g)) (z : ℍ) : ℝ :=
  chordValue (kleInside g) (starRingEnd ℂ (sideNormal g k) * (toDisk z : ℂ))

private theorem planeChord_continuous (g : ℕ) (k : Fin (4 * g)) :
    Continuous (planeChord g k) := by
  unfold planeChord chordValue
  have h : Continuous (fun z : ℍ => (toDisk z : ℂ)) :=
    continuous_subtype_val.comp cayley.symm.continuous
  fun_prop

private theorem polygonMap_range (g : ℕ) (hg : 2 ≤ g) (z : ℍ) :
    z ∈ Set.range (polygonMap g hg) ↔ ∀ k : Fin (4 * g), planeChord g k z ≤ 0 := by
  unfold planeChord
  rw [← diskPolygon_halfspaces g hg (toDisk z)]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (toDisk_polygonMap g hg a).symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, cayley.symm.injective (Subtype.ext ((toDisk_polygonMap g hg a).trans ha))⟩

private theorem planeChord_side (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g)) (t : unitInterval) :
    planeChord g k (polygonMap g hg (1, sideAngle g k t)) = 0 := by
  rw [planeChord, toDisk_polygonMap, polygon_chord_measure, sub_self, mul_zero]

private theorem planeChord_radial_strict (g : ℕ) (hg : 2 ≤ g)
    (k : Fin (4 * g)) (a : PolygonCoordinates g) (ha : (a.1 : ℝ) < 1) :
    planeChord g k (polygonMap g hg a) < 0 := by
  let ρ := (a.1 : ℝ)
  let b := kleInside g
  let z := starRingEnd ℂ (sideNormal g k) *
    (toDisk (polygonMap g hg (1, a.2)) : ℂ)
  have h₀ : 0 ≤ ρ := a.1.property.1
  have hb : 0 < b := (kleInside_bounds g hg).1
  have hz : normSq z < 1 := by
    dsimp only [z]
    rw [normSq_mul, normSq_conj]
    change normSq ((Circle.exp _ : Circle) : ℂ) * normSq _ < _
    rw [Circle.normSq_coe, one_mul, normSq_eq_norm_sq]
    nlinarith [disk_norm (toDisk (polygonMap g hg (1, a.2))),
      norm_nonneg ((toDisk (polygonMap g hg (1, a.2)) : Disk) : ℂ)]
  have hbase : chordValue b z ≤ 0 :=
    (polygonMap_range g hg _).mp ⟨(1, a.2), rfl⟩ k
  have ht : starRingEnd ℂ (sideNormal g k) * (toDisk (polygonMap g hg a) : ℂ) =
      (ρ : ℂ) * z := by
    dsimp only [z]
    rw [toDisk_polygonMap, toDisk_polygonMap]
    simp [polarValue, Complex.real_smul, ρ]
    ring
  have hcalc : chordValue b ((ρ : ℂ) * z) =
      ρ * chordValue b z - b * (1 - ρ) * (1 - ρ * normSq z) := by
    unfold chordValue
    rw [normSq_mul, normSq_ofReal, Complex.mul_re, ofReal_re, ofReal_im]
    ring
  have hp : 0 < b * (1 - ρ) * (1 - ρ * normSq z) := by
    apply mul_pos (mul_pos hb (sub_pos.mpr ha))
    have h : ρ * normSq z ≤ normSq z :=
      mul_le_of_le_one_left (normSq_nonneg _) ha.le
    linarith
  rw [planeChord, ht, hcalc]
  linarith [mul_nonpos_of_nonneg_of_nonpos h₀ hbase]

private theorem planeChord_eq_zero (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g))
    (a : PolygonCoordinates g) :
    planeChord g k (polygonMap g hg a) = 0 ↔
      ∃ t : unitInterval, a = (1, sideAngle g k t) := by
  constructor
  · intro h
    have hr : a.1 = 1 := by
      by_contra hn
      exact (planeChord_radial_strict g hg k a
        (lt_of_le_of_ne a.1.property.2 (fun e => hn (Subtype.ext e)))).ne h
    obtain ⟨j, t, ht⟩ := circle_side_parameter g hg a.2
    have ha : a = (1, sideAngle g j t) := Prod.ext hr ht
    rw [ha, planeChord, toDisk_polygonMap, polygon_chord_measure] at h
    have h' : sideSupport g k (sideAngle g j t) = sideSupport g j (sideAngle g j t) := by
      have hp : 0 < (1 + polygonRadius g hg (sideAngle g j t) ^ 2) *
          kleinRadius g hg (sideAngle g j t) :=
        mul_pos (by positivity) (kleinRadius_bounds g hg _).1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne')
    obtain ⟨u, hu⟩ := (support_order_full g hg j k t).2 h'
    exact ⟨u, ha.trans (Prod.ext rfl hu)⟩
  · rintro ⟨t, rfl⟩
    exact planeChord_side g hg k t

private noncomputable def unmob (m : mobiusGroup) (z : ℍ) : ℍ := m.val.symm z

private theorem unmob_mob (m : mobiusGroup) (z : ℍ) : unmob m (mob m z) = z :=
  m.val.symm_apply_apply z

private theorem mob_unmob (m : mobiusGroup) (z : ℍ) : mob m (unmob m z) = z :=
  m.val.apply_symm_apply z

private theorem mob_range_iff (g : ℕ) (hg : 2 ≤ g) (m : mobiusGroup) (z : ℍ) :
    z ∈ Set.range (mob m ∘ polygonMap g hg) ↔
      ∀ k : Fin (4 * g), planeChord g k (unmob m z) ≤ 0 := by
  rw [← polygonMap_range g hg]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (unmob_mob m _).symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (congrArg (mob m) ha).trans (mob_unmob m _)⟩

private theorem edgeTag_injective (g : ℕ) {i i' : Fin g} {j j' : Fin 4}
    (h : edgeTag g i j = edgeTag g i' j') : i = i' ∧ j = j' := by
  have he := congrArg Fin.val h
  dsimp [edgeTag] at he
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem chart_localization {ι : Type*} [Finite ι]
    (m : ι → mobiusGroup) (y : ℍ) (V : ι → Set ℍ)
    (hV : ∀ i, IsOpen (V i)) (hy : ∀ i, unmob (m i) y ∈ V i)
    (hinj : Function.Injective (fun i => unmob (m i) y)) :
    ∃ U : Set ℍ, IsOpen U ∧ y ∈ U ∧
      (∀ i z, z ∈ U → unmob (m i) z ∈ V i) ∧
      (∀ i j z w, z ∈ U → w ∈ U → unmob (m i) z = unmob (m j) w → i = j) := by
  let c (i : ι) := unmob (m i) y
  let W (i : ι) := ⋂ j : {j : ι // j ≠ i},
    {z : ℍ | dist z (c i) < dist z (c j.val)}
  have hW (i : ι) : IsOpen (W i) := isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  let U := ⋂ i, unmob (m i) ⁻¹' (V i ∩ W i)
  refine ⟨U, isOpen_iInter_of_finite fun i => ((hV i).inter (hW i)).preimage
    (m i).val.symm.continuous, ?_, ?_, ?_⟩
  · refine mem_iInter.mpr fun i => ⟨hy i, mem_iInter.mpr fun j => ?_⟩
    change dist (c i) (c i) < dist (c i) (c j.val)
    rw [dist_self, dist_pos]
    exact fun h => j.property (hinj h).symm
  · exact fun i z hz => ((mem_iInter.mp hz) i).1
  · intro i j z w hz hw h
    by_contra hn
    have h₁ : dist (unmob (m i) z) (c i) < dist (unmob (m i) z) (c j) :=
      (mem_iInter.mp ((mem_iInter.mp hz) i).2) ⟨j, Ne.symm hn⟩
    have h₂ : dist (unmob (m j) w) (c j) < dist (unmob (m j) w) (c i) :=
      (mem_iInter.mp ((mem_iInter.mp hw) j).2) ⟨i, hn⟩
    rw [h] at h₁
    exact (h₁.trans h₂).false

private theorem open_edge_chords (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g))
    (t : unitInterval) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    let z := polygonMap g hg (1, sideAngle g k t)
    planeChord g k z = 0 ∧
      ∀ j : Fin (4 * g), j ≠ k → planeChord g j z < 0 := by
  dsimp only
  simp only [planeChord, toDisk_polygonMap]
  constructor
  · rw [polygon_chord_measure, sub_self, mul_zero]
  · intro j hj
    rw [polygon_chord_measure]
    exact mul_neg_of_pos_of_neg
      (mul_pos (by positivity) (kleinRadius_bounds g hg _).1)
      (sub_neg.mpr ((support_order g hg k j t).2 hj ht₀ ht₁))

private theorem edge_flip_chord (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g)) (z : ℍ) :
    let b := kleInside g
    let m := flipMob b (kleInside_abs_lt g hg) * sideNormalize g k
    let h := chordValue b (toDisk (mob m z) : ℂ)
    (0 ≤ h ↔ planeChord g k z ≤ 0) ∧ (h = 0 ↔ planeChord g k z = 0) := by
  dsimp only
  let b := kleInside g
  let hb := kleInside_abs_lt g hg
  let w := toDisk (mob (sideNormalize g k) z)
  have hd := boost_denom_ne b hb (disk_norm w)
  have hD := normSq_pos.mpr hd
  have hB : 0 < 1 - b ^ 2 := by
    have h := abs_lt.mp hb
    nlinarith [mul_pos (show 0 < 1 - b by linarith [h.2]) (show 0 < 1 + b by linarith [h.1])]
  have h : (toDisk (mob (flipMob b hb * sideNormalize g k) z) : ℂ) = flipDisk b (w : ℂ) :=
    toDisk_flipMob b hb _
  unfold planeChord
  rw [← toDisk_sideNormalize, h, flipDisk_chordValue b hd]
  change (0 ≤ -(1 - b ^ 2) * chordValue b (w : ℂ) / _ ↔ chordValue b (w : ℂ) ≤ 0) ∧
    (-(1 - b ^ 2) * chordValue b (w : ℂ) / _ = 0 ↔ chordValue b (w : ℂ) = 0)
  constructor
  · rw [div_nonneg_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · by_contra! hn
        exact (mul_neg_of_neg_of_pos (show -(1 - b ^ 2) < 0 by linarith) hn).not_ge h
      · exact (hD.not_ge h).elim
    · exact fun h => Or.inl ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) h, hD.le⟩
  · rw [div_eq_zero_iff, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hB.ne'), or_iff_left hD.ne']

private def edgeNext (g : ℕ) (k : Fin (4 * g)) : Fin (4 * g) :=
  ⟨if k.val + 1 < 4 * g then k.val + 1 else 0, by split <;> omega⟩

private def edgePrev (g : ℕ) (k : Fin (4 * g)) : Fin (4 * g) :=
  ⟨if k.val = 0 then 4 * g - 1 else k.val - 1, by split <;> omega⟩

private theorem edgeNext_prev (g : ℕ) (k : Fin (4 * g)) :
    edgeNext g (edgePrev g k) = k := by
  apply Fin.ext
  by_cases h : k.val = 0
  · have h' : ¬ (4 * g - 1 + 1 < 4 * g) := by omega
    simp [edgeNext, edgePrev, h, h']
  · have h' : k.val - 1 + 1 < 4 * g := by omega
    simp [edgeNext, edgePrev, h, h']
    omega

private theorem edgePrev_next (g : ℕ) (k : Fin (4 * g)) :
    edgePrev g (edgeNext g k) = k := by
  have hk := k.isLt
  apply Fin.ext
  by_cases h : k.val + 1 < 4 * g
  · simp [edgeNext, edgePrev, h]
  · simp [edgeNext, edgePrev, h]
    omega

private theorem edgePrev_ne (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g)) :
    edgePrev g k ≠ k := by
  intro h
  have he := congrArg Fin.val h
  dsimp [edgePrev] at he
  split at he <;> omega

private theorem sideAngle_next (g : ℕ) (k : Fin (4 * g)) :
    sideAngle g k 1 = sideAngle g (edgeNext g k) 0 := by
  unfold sideAngle
  change (↑((k.val : ℝ) + 1) : AddCircle (4 * (g : ℝ))) =
    ↑(((edgeNext g k).val : ℝ) + 0)
  rw [add_zero]
  by_cases hk : k.val + 1 < 4 * g
  · simp [edgeNext, hk]
  · have he : (k.val : ℝ) + 1 = 4 * (g : ℝ) := by
      exact_mod_cast (show k.val + 1 = 4 * g by omega)
    simp [edgeNext, hk, he, AddCircle.coe_period]

private theorem sideAngle_zero_inj (g : ℕ) (hg : 2 ≤ g)
    {k j : Fin (4 * g)} (h : sideAngle g k 0 = sideAngle g j 0) : k = j := by
  letI := polygon_period_pos g hg
  have hp : ((1 : unitInterval), sideAngle g k 0) = (1, sideAngle g j 0) := Prod.ext rfl h
  rw [tagged_side, tagged_side] at hp
  obtain ⟨h₁, h₂, _⟩ := side_inj g (by norm_num : ((0 : unitInterval) : ℝ) < 1)
    (by norm_num : ((0 : unitInterval) : ℝ) < 1) hp
  rw [← edgeTag_parts g k, ← edgeTag_parts g j, h₁, h₂]

private theorem sideAngle_zero_cases (g : ℕ) (hg : 2 ≤ g)
    {k j : Fin (4 * g)} {t : unitInterval} (h : sideAngle g k 0 = sideAngle g j t) :
    (j = k ∧ t = 0) ∨ (j = edgePrev g k ∧ t = 1) := by
  letI := polygon_period_pos g hg
  by_cases ht : t = 1
  · subst t
    rw [sideAngle_next] at h
    have he := sideAngle_zero_inj g hg h
    rw [he, edgePrev_next]
    exact Or.inr ⟨rfl, rfl⟩
  · have hp : ((1 : unitInterval), sideAngle g k 0) = (1, sideAngle g j t) := Prod.ext rfl h
    rw [tagged_side, tagged_side] at hp
    obtain ⟨h₁, h₂, h₃⟩ := side_inj g (by norm_num : ((0 : unitInterval) : ℝ) < 1)
      (lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))) hp
    refine Or.inl ⟨?_, h₃.symm⟩
    rw [← edgeTag_parts g k, ← edgeTag_parts g j, h₁, h₂]

private def chartVertex (g : ℕ) (k : Fin (4 * g)) : Fin (4 * g) :=
  ⟨4 * (k.val / 4) + (4 - k.val % 4) % 4, by omega⟩

private def edgeMate (g : ℕ) (k : Fin (4 * g)) : Fin (4 * g) :=
  ⟨4 * (k.val / 4) + (k.val + 2) % 4, by omega⟩

private theorem edgeMate_tag (g : ℕ) (i : Fin g) (j : Fin 4) :
    edgeMate g (edgeTag g i j) = edgeTag g i (mate j) := by
  apply Fin.ext
  change 4 * ((4 * i.val + j.val) / 4) + (4 * i.val + j.val + 2) % 4 =
    4 * i.val + (j.val + 2) % 4
  omega

private theorem chartVertex_invol (g : ℕ) (k : Fin (4 * g)) :
    chartVertex g (chartVertex g k) = k := by
  apply Fin.ext
  dsimp [chartVertex]
  omega

private theorem chartVertex_step (g : ℕ) (k : Fin (4 * g)) :
    chartVertex g (edgeNext g k) = edgeNext g (edgeMate g (chartVertex g k)) := by
  have hk := k.isLt
  by_cases h : k.val + 1 < 4 * g <;>
    by_cases h' : (edgeMate g (chartVertex g k)).val + 1 < 4 * g
  all_goals
    apply Fin.ext
    simp only [edgeNext, h, h', if_true, if_false, Fin.val_mk]
    dsimp [chartVertex, edgeMate] at * <;> omega

private theorem edgeMate_mate (g : ℕ) (k : Fin (4 * g)) :
    edgeMate g (edgeMate g k) = k := by
  apply Fin.ext
  dsimp [edgeMate]
  omega

private theorem tagged_pair (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g)) (t : unitInterval) :
    mob (flipMob (kleInside g) (kleInside_abs_lt g hg) * sideNormalize g k)
      (polygonMap g hg (1, sideAngle g k t)) =
    mob (sideNormalize g (edgeMate g k))
      (polygonMap g hg (1, sideAngle g (edgeMate g k) (unitInterval.symm t))) :=
  polygon_side_pairing g hg k (edgeMate g k) t

private theorem tagged_pair_sound (g : ℕ) (k : Fin (4 * g)) (t : unitInterval) :
    Quot.mk (PolygonGluing g) (1, sideAngle g k t) =
      Quot.mk _ (1, sideAngle g (edgeMate g k) (unitInterval.symm t)) := by
  have h : edgeMate g k = edgeTag g (edgeBlock k) (mate (edgeLocal k)) := by
    exact (congrArg (edgeMate g) (edgeTag_parts g k).symm).trans (edgeMate_tag g _ _)
  rw [tagged_side g k, h, ← side_tag_form]
  exact side_mate_sound g _ _ t

private theorem vertex_chords_strict (g : ℕ) (hg : 2 ≤ g) (k j : Fin (4 * g))
    (h₁ : j ≠ k) (h₂ : j ≠ edgePrev g k) :
    planeChord g j (polygonMap g hg (1, sideAngle g k 0)) < 0 := by
  have h : planeChord g j (polygonMap g hg (1, sideAngle g k 0)) ≤ 0 :=
    (polygonMap_range g hg _).mp ⟨_, rfl⟩ _
  apply lt_of_le_of_ne h
  intro he
  obtain ⟨t, ht⟩ := (planeChord_eq_zero g hg j _).mp he
  exact (sideAngle_zero_cases g hg (congrArg Prod.snd ht)).elim
    (fun h => h₁ h.1) (fun h => h₂ h.1)

private noncomputable def radialBoost (b : ℝ) (hb : |b| < 1) : mobiusGroup :=
  matrixMob (stretchGL (stretchRatio b hb)) (stretchGL_pos (stretchRatio b hb))

private theorem toDisk_radialBoost (b : ℝ) (hb : |b| < 1) (z : ℍ) :
    (toDisk (mob (radialBoost b hb) z) : ℂ) =
      ((toDisk z : ℂ) - (b : ℂ)) / (1 - (b : ℂ) * (toDisk z : ℂ)) := by
  change (toDisk (stretchGL (stretchRatio b hb) • z) : ℂ) = _
  rw [stretchGL_smul]
  have h := toDisk_pos_smul b hb (toDisk z)
  rw [disk_right_inv] at h
  change (toDisk (stretchRatio b hb • z) : ℂ) = -flipDisk b (toDisk z : ℂ) at h
  rw [h]
  unfold flipDisk
  ring

private theorem vertexR_abs_lt (g : ℕ) (hg : 2 ≤ g) : |vertexR g| < 1 :=
  (abs_of_pos (vertexR_bounds g hg).1).trans_lt
    ((vertexR_bounds g hg).2.trans_le (Real.cos_le_one _))

private noncomputable def radialVertex (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g)) : mobiusGroup :=
  radialBoost (vertexR g) (vertexR_abs_lt g hg) * rotationMob (-(k.val : ℝ) * angleStep g)

private theorem direction_sideAngle (g : ℕ) (k : Fin (4 * g)) (t : unitInterval) :
    direction (sideAngle g k t) =
      (Circle.exp (2 * angleStep g * ((k.val : ℝ) + t)) : ℂ) := by
  unfold direction sideAngle
  rw [AddCircle.toCircle_apply_mk]
  congr 2
  unfold angleStep
  ring

private theorem vertex_unrotate (g : ℕ) (k : Fin (4 * g)) (z : ℍ) :
    ((toDisk (mob (rotationMob (-(k.val : ℝ) * angleStep g)) z) : ℂ)) =
      starRingEnd ℂ (direction (sideAngle g k 0)) * (toDisk z : ℂ) := by
  rw [toDisk_rotationMob, direction_sideAngle, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  congr 3
  change 2 * (-(k.val : ℝ) * angleStep g) = -(2 * angleStep g * ((k.val : ℝ) + 0))
  ring

private theorem toDisk_I_complex : (toDisk UpperHalfPlane.I : ℂ) = 0 := by
  change (Complex.I - Complex.I) / (Complex.I + Complex.I) = 0
  rw [sub_self, zero_div]

private theorem radialVertex_center (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g)) :
    mob (radialVertex g hg k) (polygonMap g hg (1, sideAngle g k 0)) = UpperHalfPlane.I := by
  apply cayley.symm.injective
  apply Subtype.ext
  change (toDisk (mob (radialBoost (vertexR g) (vertexR_abs_lt g hg))
      (mob (rotationMob (-(k.val : ℝ) * angleStep g))
        (polygonMap g hg (1, sideAngle g k 0)))) : ℂ) = (toDisk UpperHalfPlane.I : ℂ)
  rw [toDisk_radialBoost, vertex_unrotate, toDisk_polygonMap, toDisk_I_complex]
  have h : (starRingEnd ℂ (direction (sideAngle g k 0))) * direction (sideAngle g k 0) = 1 := by
    unfold direction
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have he : polarValue g (polygonRadius g hg) (1, sideAngle g k 0) =
      (vertexR g : ℂ) * direction (sideAngle g k 0) := by
    simp [polarValue, Complex.real_smul, polygonRadius_vertex]
  rw [he, mul_left_comm, h, mul_one, sub_self, zero_div]

private theorem vertex_chord_rotated (g : ℕ) (k : Fin (4 * g)) (z : ℍ) :
    let w := (toDisk (mob (rotationMob (-(k.val : ℝ) * angleStep g)) z) : ℂ)
    starRingEnd ℂ (sideNormal g k) * (toDisk z : ℂ) =
        (Circle.exp (-angleStep g) : ℂ) * w ∧
    starRingEnd ℂ (sideNormal g (edgePrev g k)) * (toDisk z : ℂ) =
        (Circle.exp (angleStep g) : ℂ) * w := by
  dsimp only
  rw [vertex_unrotate]
  have hd : direction (sideAngle g k 0) * starRingEnd ℂ (direction (sideAngle g k 0)) = 1 := by
    unfold direction
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have h₁ := side_direction_formula g k 0
  have h₂ := side_direction_formula g (edgePrev g k) 1
  rw [sideAngle_next, edgeNext_prev] at h₂
  change _ = (Circle.exp (2 * angleStep g * (0 - 1 / 2)) : ℂ) at h₁
  change _ = (Circle.exp (2 * angleStep g * (1 - 1 / 2)) : ℂ) at h₂
  rw [show 2 * angleStep g * (0 - 1 / 2) = -angleStep g by ring] at h₁
  rw [show 2 * angleStep g * (1 - 1 / 2) = angleStep g by ring] at h₂
  constructor
  · rw [← h₁, ← mul_assoc, mul_assoc (starRingEnd ℂ (sideNormal g k)), hd, mul_one]
  · rw [← h₂, ← mul_assoc, mul_assoc (starRingEnd ℂ (sideNormal g (edgePrev g k))), hd, mul_one]

private theorem vertexR_sq (g : ℕ) (hg : 2 ≤ g) :
    vertexR g ^ 2 = 2 * Real.cos (angleStep g) ^ 2 - 1 := by
  obtain ⟨ha, hb⟩ := angleStep_bounds g hg
  have h : 0 < Real.cos (2 * angleStep g) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  unfold vertexR
  rw [Real.sq_sqrt h.le, Real.cos_two_mul]

private theorem radialVertex_chords (g : ℕ) (hg : 2 ≤ g) (k : Fin (4 * g)) (z : ℍ) :
    let u : ℂ := (toDisk (mob (radialVertex g hg k) z) : ℂ)
    let c := Real.cos (angleStep g)
    let s := Real.sin (angleStep g)
    (planeChord g k z ≤ 0 ↔ s * u.re + c * u.im ≤ 0) ∧
    (planeChord g (edgePrev g k) z ≤ 0 ↔ s * u.re - c * u.im ≤ 0) ∧
    (planeChord g k z = 0 ↔ s * u.re + c * u.im = 0) ∧
    (planeChord g (edgePrev g k) z = 0 ↔ s * u.re - c * u.im = 0) := by
  dsimp only
  let a := angleStep g
  let c := Real.cos a
  let s := Real.sin a
  let r := vertexR g
  let w := toDisk (mob (rotationMob (-(k.val : ℝ) * a)) z)
  let u := toDisk (mob (radialVertex g hg k) z)
  have hc : 0 < c := (vertexR_bounds g hg).1.trans (vertexR_bounds g hg).2
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (angleStep_bounds g hg).1
    (by dsimp [a]; linarith [(angleStep_bounds g hg).2, Real.pi_pos])
  have hr : r ^ 2 < 1 := by
    have h := abs_lt.mp (vertexR_abs_lt g hg)
    dsimp [r]
    nlinarith [mul_pos (show 0 < 1 - vertexR g by linarith [h.2])
      (show 0 < 1 + vertexR g by linarith [h.1])]
  have hu : (u : ℂ) = ((w : ℂ) - (r : ℂ)) / (1 - (r : ℂ) * (w : ℂ)) :=
    toDisk_radialBoost r (vertexR_abs_lt g hg) _
  have hd := boost_denom_ne r (vertexR_abs_lt g hg) (disk_norm w)
  have he : 1 + (r : ℂ) * (u : ℂ) ≠ 0 := by
    have h := boost_denom_ne (-r) (by rw [abs_neg]; exact vertexR_abs_lt g hg) (disk_norm u)
    simpa only [ofReal_neg, neg_mul, sub_neg_eq_add] using h
  have hw : ((u : ℂ) + (r : ℂ)) / (1 + (r : ℂ) * (u : ℂ)) = (w : ℂ) := by
    apply (div_eq_iff he).mpr
    rw [hu]
    let D : ℂ := 1 - (r : ℂ) * (w : ℂ)
    change ((w : ℂ) - (r : ℂ)) / D + (r : ℂ) =
      (w : ℂ) * (1 + (r : ℂ) * (((w : ℂ) - (r : ℂ)) / D))
    apply (mul_right_cancel₀ (show D ≠ 0 from hd))
    rw [add_mul, div_mul_cancel₀ _ hd, mul_assoc (w : ℂ), add_mul, one_mul,
      mul_assoc (r : ℂ), div_mul_cancel₀ _ hd]
    dsimp [D]
    ring
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq a
  have he₁ := normalized_chord c s r (vertexR_sq g hg) hcs hr hc (u : ℂ) he
  have he₂ := normalized_chord c (-s) r (vertexR_sq g hg)
    (by rw [neg_sq]; exact hcs) hr hc (u : ℂ) he
  dsimp only at he₁ he₂
  rw [hw] at he₁ he₂
  have hRe (θ : ℝ) :
      ((Circle.exp θ : ℂ) * (w : ℂ)).re =
        Real.cos θ * (w : ℂ).re - Real.sin θ * (w : ℂ).im := by
    rw [Circle.coe_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hN (θ : ℝ) : normSq ((Circle.exp θ : ℂ) * (w : ℂ)) = normSq (w : ℂ) := by
    rw [normSq_mul, Circle.normSq_coe, one_mul]
  obtain ⟨h₁, h₂⟩ := vertex_chord_rotated g k z
  change starRingEnd ℂ (sideNormal g k) * (toDisk z : ℂ) = (Circle.exp (-a) : ℂ) * (w : ℂ) at h₁
  change starRingEnd ℂ (sideNormal g (edgePrev g k)) * (toDisk z : ℂ) =
    (Circle.exp a : ℂ) * (w : ℂ) at h₂
  have hf₁ : planeChord g k z =
      2 * (c * (w : ℂ).re + s * (w : ℂ).im) - (r / c) * (1 + normSq (w : ℂ)) := by
    rw [planeChord, chordValue, h₁, hN, hRe, Real.cos_neg, Real.sin_neg]
    change 2 * (c * (w : ℂ).re - -s * (w : ℂ).im) - (r / c) * (1 + normSq (w : ℂ)) = _
    rw [neg_mul, sub_neg_eq_add]
  have hf₂ : planeChord g (edgePrev g k) z =
      2 * (c * (w : ℂ).re + (-s) * (w : ℂ).im) - (r / c) * (1 + normSq (w : ℂ)) := by
    rw [planeChord, chordValue, h₂, hN, hRe]
    change 2 * (c * (w : ℂ).re - s * (w : ℂ).im) - (r / c) * (1 + normSq (w : ℂ)) = _
    simp only [neg_mul, sub_eq_add_neg]
  have hfac₁ : c * (s * (u : ℂ).im) + s ^ 2 * (u : ℂ).re =
      s * (s * (u : ℂ).re + c * (u : ℂ).im) := by ring
  have hfac₂ : c * (-s * (u : ℂ).im) + (-s) ^ 2 * (u : ℂ).re =
      s * (s * (u : ℂ).re - c * (u : ℂ).im) := by ring
  rw [hfac₁] at he₁
  rw [hfac₂] at he₂
  change (planeChord g k z ≤ 0 ↔ s * (u : ℂ).re + c * (u : ℂ).im ≤ 0) ∧
    (planeChord g (edgePrev g k) z ≤ 0 ↔ s * (u : ℂ).re - c * (u : ℂ).im ≤ 0) ∧
    (planeChord g k z = 0 ↔ s * (u : ℂ).re + c * (u : ℂ).im = 0) ∧
    (planeChord g (edgePrev g k) z = 0 ↔ s * (u : ℂ).re - c * (u : ℂ).im = 0)
  rw [hf₁, hf₂, sub_nonpos, sub_nonpos, sub_eq_zero, sub_eq_zero, he₁.1, he₂.1, he₁.2, he₂.2]
  have hs' (x : ℝ) : s * x ≤ 0 ↔ x ≤ 0 := by
    constructor
    · intro h
      by_contra! hn
      exact (mul_pos hs hn).not_ge h
    · exact fun h => mul_nonpos_of_nonneg_of_nonpos hs.le h
  simp only [hs', mul_eq_zero, hs.ne', false_or, and_self]

private theorem mob_isometry (m : mobiusGroup) : Isometry (mob m) := by
  obtain ⟨M, hM, H⟩ := m.property
  convert positive_gl_isometry M hM using 1
  exact funext H

private theorem diskNorm_of_dist (z : ℍ) :
    normSq (toDisk z : ℂ) =
      (Real.cosh (dist z UpperHalfPlane.I) - 1) / (Real.cosh (dist z UpperHalfPlane.I) + 1) := by
  rw [UpperHalfPlane.cosh_dist, UpperHalfPlane.I_im, mul_one, UpperHalfPlane.coe_I,
    Complex.dist_eq, Complex.sq_norm]
  change normSq (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) = _
  rw [normSq_div]
  have he : normSq ((z : ℂ) + Complex.I) = normSq ((z : ℂ) - Complex.I) + 4 * z.im := by
    simp only [normSq_apply, add_re, sub_re, add_im, sub_im, Complex.I_re, Complex.I_im,
      add_zero, sub_zero, coe_im]
    ring
  rw [he]
  have h₁ : 0 < (2 : ℝ) * z.im := by positivity [z.im_pos]
  have h₂ : 0 < normSq ((z : ℂ) - Complex.I) + 4 * z.im := by
    linarith [normSq_nonneg ((z : ℂ) - Complex.I), z.im_pos]
  have h₃ : 0 < 1 + normSq ((z : ℂ) - Complex.I) / (2 * z.im) + 1 := by
    linarith [div_nonneg (normSq_nonneg ((z : ℂ) - Complex.I)) h₁.le]
  let Q := normSq ((z : ℂ) - Complex.I)
  let d := (2 : ℝ) * z.im
  change Q / (Q + 4 * z.im) = (1 + Q / d - 1) / (1 + Q / d + 1)
  rw [show 1 + Q / d - 1 = Q / d by ring]
  apply (div_eq_div_iff h₂.ne' h₃.ne').mpr
  change Q * (1 + Q / d + 1) = Q / d * (Q + 4 * z.im)
  have hcancel : Q / d * d = Q := div_mul_cancel₀ _ h₁.ne'
  calc
    Q * (1 + Q / d + 1) = Q / d * Q + 2 * Q := by ring
    _ = Q / d * Q + 2 * (Q / d * d) := by rw [hcancel]
    _ = Q / d * (Q + 4 * z.im) := by dsimp only [d]; ring

private noncomputable def unitRay (θ : ℝ) : ℂ := (Circle.exp θ : ℂ)

private theorem unitRay_add (θ φ : ℝ) : unitRay (θ + φ) = unitRay θ * unitRay φ := by
  unfold unitRay
  rw [Circle.exp_add, Circle.coe_mul]

private theorem unitRay_norm (θ : ℝ) : ‖unitRay θ‖ = 1 := Circle.norm_coe _

private theorem unitRay_principal (z : ℂ) : (‖z‖ : ℂ) * unitRay z.arg = z :=
  Complex.norm_mul_exp_arg_mul_I z

private theorem wedge_on_ray (a : ℝ) (ha : 0 < a) (ha' : a ≤ Real.pi / 8)
    (t : unitInterval) (ρ : ℝ) (hρ : 0 ≤ ρ) (z : ℂ)
    (hz : z = (ρ : ℂ) * unitRay (a - 2 * a * (t : ℝ))) :
    (0 ≤ Real.sin a * z.re + Real.cos a * z.im) ∧
    (0 ≤ Real.sin a * z.re - Real.cos a * z.im) ∧
    (Real.sin a * z.re + Real.cos a * z.im = 0 ↔ ρ = 0 ∨ t = 1) ∧
    (Real.sin a * z.re - Real.cos a * z.im = 0 ↔ ρ = 0 ∨ t = 0) := by
  let θ := a - 2 * a * (t : ℝ)
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  have hlo : -a ≤ θ := by dsimp [θ]; nlinarith
  have hhi : θ ≤ a := by dsimp [θ]; nlinarith
  have hre : z.re = ρ * Real.cos θ := by
    rw [hz, unitRay, Circle.coe_exp, Complex.mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have him : z.im = ρ * Real.sin θ := by
    rw [hz, unitRay, Circle.coe_exp, Complex.mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  have hp : Real.sin a * z.re + Real.cos a * z.im = ρ * Real.sin (a + θ) := by
    rw [hre, him, Real.sin_add]
    ring
  have hm : Real.sin a * z.re - Real.cos a * z.im = ρ * Real.sin (a - θ) := by
    rw [hre, him, Real.sin_sub a θ]
    ring
  have hsin (x : ℝ) (hx : 0 ≤ x) (hx' : x < Real.pi) :
      0 ≤ Real.sin x ∧ (Real.sin x = 0 ↔ x = 0) := by
    rcases hx.eq_or_lt with he | he
    · simp [← he]
    · have hh := Real.sin_pos_of_pos_of_lt_pi he hx'
      exact ⟨hh.le, iff_of_false hh.ne' he.ne'⟩
  obtain ⟨h₁, he₁⟩ := hsin (a + θ) (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨h₂, he₂⟩ := hsin (a - θ) (by linarith) (by linarith [Real.pi_pos])
  rw [hp, hm, mul_eq_zero, mul_eq_zero, he₁, he₂]
  refine ⟨mul_nonneg hρ h₁, mul_nonneg hρ h₂, or_congr Iff.rfl ?_, or_congr Iff.rfl ?_⟩
  · constructor
    · intro h
      apply Subtype.ext
      change (t : ℝ) = 1
      dsimp [θ] at h
      by_contra! hn
      have h' : (t : ℝ) < 1 := lt_of_le_of_ne ht₁ hn
      nlinarith [mul_pos ha (sub_pos.mpr h')]
    · rintro rfl
      dsimp [θ]
      change a + (a - 2 * a * 1) = 0
      ring
  · constructor
    · intro h
      apply Subtype.ext
      change (t : ℝ) = 0
      dsimp [θ] at h
      by_contra! hn
      nlinarith [mul_pos ha (lt_of_le_of_ne ht₀ hn.symm)]
    · rintro rfl
      dsimp [θ]
      change a - (a - 2 * a * 0) = 0
      ring

private theorem wedge_parameter (a : ℝ) (ha : 0 < a) (ha' : a ≤ Real.pi / 8) (z : ℂ) :
    (0 ≤ Real.sin a * z.re + Real.cos a * z.im ∧
     0 ≤ Real.sin a * z.re - Real.cos a * z.im) ↔
      ∃ t : unitInterval, z = (‖z‖ : ℂ) * unitRay (a - 2 * a * (t : ℝ)) := by
  constructor
  · rintro ⟨hp, hm⟩
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    let θ := z.arg
    have hs : 0 < Real.sin a :=
      Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
    have hRe : 0 ≤ z.re := by
      by_contra! h
      have h' := mul_neg_of_pos_of_neg hs h
      linarith
    have hθ : |θ| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hRe
    have hθ' := abs_le.mp hθ
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hre : ‖z‖ * Real.cos θ = z.re := by
      rw [Complex.cos_arg hz, mul_comm]
      exact div_mul_cancel₀ _ hn.ne'
    have him : ‖z‖ * Real.sin θ = z.im := by
      rw [Complex.sin_arg, mul_comm]
      exact div_mul_cancel₀ _ hn.ne'
    have hp' : ‖z‖ * Real.sin (a + θ) =
        Real.sin a * z.re + Real.cos a * z.im := by
      rw [Real.sin_add a θ, ← hre, ← him]
      ring
    have hm' : ‖z‖ * Real.sin (a - θ) =
        Real.sin a * z.re - Real.cos a * z.im := by
      rw [Real.sin_sub a θ, ← hre, ← him]
      ring
    have hsp : 0 ≤ Real.sin (a + θ) :=
      (mul_nonneg_iff_of_pos_left hn).mp (by rwa [hp'])
    have hsm : 0 ≤ Real.sin (a - θ) :=
      (mul_nonneg_iff_of_pos_left hn).mp (by rwa [hm'])
    have hlo : -a ≤ θ := by
      by_contra! h
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (show a + θ < 0 by linarith)
        (by linarith [hθ'.1, Real.pi_pos])).not_ge hsp
    have hhi : θ ≤ a := by
      by_contra! h
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (show a - θ < 0 by linarith)
        (by linarith [hθ'.2, Real.pi_pos])).not_ge hsm
    have h2 : 0 < 2 * a := by positivity
    refine ⟨⟨(a - θ) / (2 * a), div_nonneg (by linarith) h2.le,
      (div_le_one h2).mpr (by linarith)⟩, ?_⟩
    change z = (‖z‖ : ℂ) * unitRay (a - 2 * a * ((a - θ) / (2 * a)))
    have hcancel : 2 * a * ((a - θ) / (2 * a)) = a - θ := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ h2.ne'
    rw [hcancel, show a - (a - θ) = θ by ring]
    exact (unitRay_principal z).symm
  · rintro ⟨t, ht⟩
    obtain ⟨h₁, h₂, _⟩ := wedge_on_ray a ha ha' t ‖z‖ (norm_nonneg _) z ht
    exact ⟨h₁, h₂⟩

private noncomputable def sectorRay (g : ℕ) (k : Fin (4 * g)) (t : unitInterval) : ℂ :=
  starRingEnd ℂ (direction (sideAngle g k t))

private theorem sectorRay_norm (g : ℕ) (k : Fin (4 * g)) (t : unitInterval) :
    ‖sectorRay g k t‖ = 1 := by
  rw [sectorRay, Complex.norm_conj, direction_norm]

private theorem sectorRay_next (g : ℕ) (k : Fin (4 * g)) :
    sectorRay g k 1 = sectorRay g (edgeNext g k) 0 := by
  rw [sectorRay, sectorRay, sideAngle_next]

private theorem sectorRay_inj (g : ℕ) (hg : 2 ≤ g) {i j : Fin (4 * g)} {t u : unitInterval}
    (he : sectorRay g i t = sectorRay g j u) : sideAngle g i t = sideAngle g j u := by
  have h := (starRingEnd ℂ).injective he
  apply (AddCircle.homeomorphCircle (nonzero_period g hg)).injective
  apply Subtype.ext
  simpa only [AddCircle.homeomorphCircle_apply, direction] using h

private theorem sideAngle_overlap (g : ℕ) (hg : 2 ≤ g) {i j : Fin (4 * g)}
    (hij : i ≠ j) {t u : unitInterval} (h : sideAngle g i t = sideAngle g j u) :
    (j = edgeNext g i ∧ t = 1 ∧ u = 0) ∨ (i = edgeNext g j ∧ t = 0 ∧ u = 1) := by
  letI := polygon_period_pos g hg
  by_cases ht : t = 1
  · subst t
    rw [sideAngle_next] at h
    rcases sideAngle_zero_cases g hg h with ⟨he, hu⟩ | ⟨he, _⟩
    · exact Or.inl ⟨he, rfl, hu⟩
    · rw [edgePrev_next] at he
      exact (hij he.symm).elim
  · by_cases hu : u = 1
    · subst u
      rw [sideAngle_next] at h
      rcases sideAngle_zero_cases g hg h.symm with ⟨he, ht⟩ | ⟨he, _⟩
      · exact Or.inr ⟨he, ht, rfl⟩
      · rw [edgePrev_next] at he
        exact (hij he).elim
    · exfalso
      have hp : ((1 : unitInterval), sideAngle g i t) = (1, sideAngle g j u) := Prod.ext rfl h
      rw [tagged_side, tagged_side] at hp
      obtain ⟨h₁, h₂, _⟩ := side_inj g
        (lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e)))
        (lt_of_le_of_ne u.property.2 (fun e => hu (Subtype.ext e))) hp
      exact hij (by rw [← edgeTag_parts g i, ← edgeTag_parts g j, h₁, h₂])

private noncomputable def vertexPlace (g : ℕ) (n : Fin (4 * g)) : mobiusGroup :=
  rotationMob (-(2 * angleStep g * n.val + Real.pi + angleStep g) / 2)

private noncomputable def vertexMob (g : ℕ) (hg : 2 ≤ g) (n : Fin (4 * g)) : mobiusGroup :=
  vertexPlace g n * radialVertex g hg (chartVertex g n)

private theorem vertexPlace_ray (g : ℕ) (n : Fin (4 * g)) (t : unitInterval)
    (z : ℍ) (ρ : ℝ) :
    (toDisk (mob (vertexPlace g n) z) : ℂ) = (ρ : ℂ) * sectorRay g n t ↔
      -(toDisk z : ℂ) = (ρ : ℂ) * unitRay (angleStep g - 2 * angleStep g * (t : ℝ)) := by
  let a := angleStep g
  let θ := -(2 * a * n.val + Real.pi + a)
  let φ := a - 2 * a * (t : ℝ)
  have hθ : unitRay θ ≠ 0 := fun h => by simpa [h] using unitRay_norm θ
  have hπ : unitRay Real.pi = -1 := Complex.exp_pi_mul_I
  have hs : sectorRay g n t = unitRay θ * (-unitRay φ) := by
    rw [sectorRay, direction_sideAngle, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
    change unitRay (-(2 * a * ((n.val : ℝ) + (t : ℝ)))) = _
    have h : -(2 * a * ((n.val : ℝ) + (t : ℝ))) = θ + (Real.pi + φ) := by
      dsimp [θ, φ]
      ring
    rw [h, unitRay_add, unitRay_add, hπ, neg_one_mul]
  rw [vertexPlace, toDisk_rotationMob]
  change unitRay (2 * (-(2 * a * n.val + Real.pi + a) / 2)) * (toDisk z : ℂ) = _ ↔ _
  rw [show 2 * (-(2 * a * n.val + Real.pi + a) / 2) = θ by dsimp [θ]; ring,
    hs, mul_left_comm (ρ : ℂ), mul_right_inj' hθ, mul_neg, ← neg_eq_iff_eq_neg]

private theorem vertexMob_norm (g : ℕ) (hg : 2 ≤ g) (i : Fin (4 * g)) (z : ℍ) :
    ‖(toDisk (mob (vertexMob g hg i) z) : ℂ)‖ =
      ‖(toDisk (mob (radialVertex g hg (chartVertex g i)) z) : ℂ)‖ := by
  change ‖(toDisk (mob (vertexPlace g i) (mob (radialVertex g hg (chartVertex g i)) z)) : ℂ)‖ = _
  rw [vertexPlace, toDisk_rotationMob, norm_mul, Circle.norm_coe, one_mul]

private theorem vertexMob_center (g : ℕ) (hg : 2 ≤ g) (i : Fin (4 * g)) :
    mob (vertexMob g hg i) (polygonMap g hg (1, sideAngle g (chartVertex g i) 0)) =
      UpperHalfPlane.I := by
  apply cayley.symm.injective
  apply Subtype.ext
  change (toDisk (mob (vertexPlace g i) (mob (radialVertex g hg (chartVertex g i))
      (polygonMap g hg (1, sideAngle g (chartVertex g i) 0)))) : ℂ) =
    (toDisk UpperHalfPlane.I : ℂ)
  rw [radialVertex_center, vertexPlace, toDisk_rotationMob]
  simp only [toDisk_I_complex, mul_zero]

private theorem vertexMob_sector (g : ℕ) (hg : 2 ≤ g) (i : Fin (4 * g)) (z : ℍ) :
    let k := chartVertex g i
    let w := (toDisk (mob (vertexMob g hg i) z) : ℂ)
    (planeChord g k z ≤ 0 ∧ planeChord g (edgePrev g k) z ≤ 0) ↔
      ∃ t : unitInterval, w = (‖w‖ : ℂ) * sectorRay g i t := by
  dsimp only
  obtain ⟨h₁, h₂, _, _⟩ := radialVertex_chords g hg (chartVertex g i) z
  let v := mob (radialVertex g hg (chartVertex g i)) z
  let w := (toDisk (mob (vertexMob g hg i) z) : ℂ)
  let a := angleStep g
  change _ ↔ ∃ t : unitInterval, (toDisk (mob (vertexPlace g i) v) : ℂ) = (‖w‖ : ℂ) * _
  rw [h₁, h₂]
  have he₁ : 0 ≤ Real.sin a * (-(toDisk v : ℂ)).re + Real.cos a * (-(toDisk v : ℂ)).im ↔
      Real.sin a * (toDisk v : ℂ).re + Real.cos a * (toDisk v : ℂ).im ≤ 0 := by
    simp only [neg_re, neg_im]
    constructor <;> intro h <;> linarith
  have he₂ : 0 ≤ Real.sin a * (-(toDisk v : ℂ)).re - Real.cos a * (-(toDisk v : ℂ)).im ↔
      Real.sin a * (toDisk v : ℂ).re - Real.cos a * (toDisk v : ℂ).im ≤ 0 := by
    simp only [neg_re, neg_im]
    constructor <;> intro h <;> linarith
  rw [← he₁, ← he₂, wedge_parameter a (angleStep_bounds g hg).1 (angleStep_bounds g hg).2]
  rw [norm_neg, show ‖w‖ = ‖(toDisk v : ℂ)‖ from vertexMob_norm g hg i z]
  exact exists_congr fun t => (vertexPlace_ray g i t v _).symm

private theorem vertexMob_sector_edge (g : ℕ) (hg : 2 ≤ g) (i : Fin (4 * g)) (z : ℍ)
    (t : unitInterval) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : (toDisk (mob (vertexMob g hg i) z) : ℂ) = (ρ : ℂ) * sectorRay g i t) :
    (planeChord g (chartVertex g i) z = 0 ↔ ρ = 0 ∨ t = 1) ∧
    (planeChord g (edgePrev g (chartVertex g i)) z = 0 ↔ ρ = 0 ∨ t = 0) := by
  let v := mob (radialVertex g hg (chartVertex g i)) z
  have h' := (vertexPlace_ray g i t v ρ).mp h
  obtain ⟨_, _, h₁, h₂⟩ := wedge_on_ray _ (angleStep_bounds g hg).1 (angleStep_bounds g hg).2
    t ρ (by exact hρ) _ h'
  obtain ⟨_, _, e₁, e₂⟩ := radialVertex_chords g hg (chartVertex g i) z
  rw [e₁, e₂, ← h₁, ← h₂]
  simp only [neg_re, neg_im]
  constructor <;> constructor <;> intro h <;> linarith

private noncomputable def vertexPoint (g : ℕ) (k : Fin (4 * g)) : PolygonCoordinates g :=
  (1, sideAngle g k 0)

private theorem vertexPoint_mem (g : ℕ) (k : Fin (4 * g)) : vertexPoint g k ∈ vertex g := by
  change (1, sideAngle g k 0) ∈ vertex g
  rw [tagged_side]
  exact ⟨(edgeBlock k, edgeLocal k), rfl⟩

private theorem disk_ray_cover (g : ℕ) (hg : 2 ≤ g) (z : ℂ) :
    ∃ (i : Fin (4 * g)) (t : unitInterval), z = (‖z‖ : ℂ) * sectorRay g i t := by
  obtain ⟨i, t, ht⟩ := circle_side_parameter g hg (polarAngle g hg (starRingEnd ℂ z))
  refine ⟨i, t, ?_⟩
  have h := norm_smul_polarAngle g hg (starRingEnd ℂ z)
  change polarAngle g hg (starRingEnd ℂ z) = sideAngle g i t at ht
  rw [ht, Complex.real_smul, Complex.norm_conj] at h
  have he := congrArg (starRingEnd ℂ) h
  simpa only [map_mul, Complex.conj_ofReal, Complex.conj_conj, sectorRay] using he.symm

private theorem vertexMob_on_ray (g : ℕ) (hg : 2 ≤ g) (i : Fin (4 * g)) (a : PolygonCoordinates g) :
    let z := polygonMap g hg a
    let w := (toDisk (mob (vertexMob g hg i) z) : ℂ)
    (planeChord g (chartVertex g i) z = 0 →
      w = (‖w‖ : ℂ) * sectorRay g i 1) ∧
    (planeChord g (edgePrev g (chartVertex g i)) z = 0 →
      w = (‖w‖ : ℂ) * sectorRay g i 0) := by
  dsimp only
  let z := polygonMap g hg a
  let w := (toDisk (mob (vertexMob g hg i) z) : ℂ)
  have hP := (polygonMap_range g hg z).mp ⟨a, rfl⟩
  obtain ⟨t, ht⟩ := (vertexMob_sector g hg i z).mp ⟨hP _, hP _⟩
  obtain ⟨h₁, h₂⟩ := vertexMob_sector_edge g hg i z t ‖w‖ (norm_nonneg _) ht
  change (_ = 0 → w = _) ∧ (_ = 0 → w = _)
  constructor
  · intro h
    rcases h₁.mp h with hz | rfl
    · change w = _ at ht
      rwa [hz, ofReal_zero, zero_mul] at ht ⊢
    · exact ht
  · intro h
    rcases h₂.mp h with hz | rfl
    · change w = _ at ht
      rwa [hz, ofReal_zero, zero_mul] at ht ⊢
    · exact ht

private theorem vertex_pair (g : ℕ) (hg : 2 ≤ g) (i : Fin (4 * g)) (t : unitInterval) :
    let k := chartVertex g i
    let l := edgeMate g k
    mob (vertexMob g hg i) (polygonMap g hg (1, sideAngle g k t)) =
      mob (vertexMob g hg (edgeNext g i))
        (polygonMap g hg (1, sideAngle g l (unitInterval.symm t))) := by
  dsimp only
  let j := edgeNext g i
  let k := chartVertex g i
  let l := edgeMate g k
  let φ := polygonMap g hg
  let a : PolygonCoordinates g := (1, sideAngle g k t)
  let b : PolygonCoordinates g := (1, sideAngle g l (unitInterval.symm t))
  let x := φ (vertexPoint g k)
  let y := φ (vertexPoint g (chartVertex g j))
  let xi := mob (vertexMob g hg i) (φ a)
  let yj := mob (vertexMob g hg j) (φ b)
  let M := flipMob (kleInside g) (kleInside_abs_lt g hg) * sideNormalize g k
  let N := sideNormalize g l
  have hstep : chartVertex g j = edgeNext g l := chartVertex_step g i
  have hp : mob M (φ a) = mob N (φ b) := tagged_pair g hg k t
  have hc : mob M x = mob N y := by
    have H := tagged_pair g hg k 0
    rw [unitInterval.symm_zero, sideAngle_next, ← hstep] at H
    exact H
  have hxi : mob (vertexMob g hg i) x = UpperHalfPlane.I := vertexMob_center g hg i
  have hyj : mob (vertexMob g hg j) y = UpperHalfPlane.I := vertexMob_center g hg j
  have hD : dist xi UpperHalfPlane.I = dist yj UpperHalfPlane.I := by
    calc
      _ = dist (φ a) x := by
        rw [← hxi]
        exact (mob_isometry (vertexMob g hg i)).dist_eq _ _
      _ = dist (mob M (φ a)) (mob M x) := ((mob_isometry M).dist_eq _ _).symm
      _ = dist (mob N (φ b)) (mob N y) := by rw [hp, hc]
      _ = dist (φ b) y := (mob_isometry N).dist_eq _ _
      _ = _ := by
        rw [← hyj]
        exact ((mob_isometry (vertexMob g hg j)).dist_eq _ _).symm
  have hn : ‖(toDisk xi : ℂ)‖ = ‖(toDisk yj : ℂ)‖ := by
    have H : normSq (toDisk xi : ℂ) = normSq (toDisk yj : ℂ) := by
      rw [diskNorm_of_dist, diskNorm_of_dist, hD]
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at H
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H
  have ha : (toDisk xi : ℂ) = (‖(toDisk xi : ℂ)‖ : ℂ) * sectorRay g i 1 :=
    (vertexMob_on_ray g hg i a).1 (planeChord_side g hg k t)
  have hb : (toDisk yj : ℂ) = (‖(toDisk yj : ℂ)‖ : ℂ) * sectorRay g j 0 := by
    apply (vertexMob_on_ray g hg j b).2
    change planeChord g (edgePrev g (chartVertex g j)) (φ b) = 0
    rw [hstep, edgePrev_next]
    exact planeChord_side g hg l _
  apply cayley.symm.injective
  apply Subtype.ext
  change (toDisk xi : ℂ) = (toDisk yj : ℂ)
  rw [ha, hb, hn, sectorRay_next]

end

private def PolygonPiecesAt (g : ℕ) (φ : PolygonCoordinates g → ℍ)
    (x : GenusSurface g) : Prop :=
  ∃ (n : ℕ) (K : Fin n → Set (PolygonCoordinates g))
    (m : Fin n → mobiusGroup) (y : ℍ),
    (∀ i, IsCompact (K i)) ∧
    (∀ i j a b, a ∈ K i → b ∈ K j →
      (Quot.mk (PolygonGluing g) a = Quot.mk (PolygonGluing g) b ↔
        mob (m i) (φ a) = mob (m j) (φ b))) ∧
    (Quot.mk (PolygonGluing g) ⁻¹' {x} ⊆ interior (⋃ i, K i)) ∧
    y ∈ interior (⋃ i, (mob (m i) ∘ φ) '' K i) ∧
    ∃ i a, a ∈ K i ∧ Quot.mk (PolygonGluing g) a = x ∧ mob (m i) (φ a) = y

private theorem pieces_of_neighborhood (g n : ℕ) (hg : 2 ≤ g)
    (x : GenusSurface g) (m : Fin n → mobiusGroup) (y : ℍ)
    (r : Fin n → PolygonCoordinates g)
    (hr : ∀ i, Quot.mk (PolygonGluing g) (r i) = x ∧ mob (m i) (polygonMap g hg (r i)) = y)
    (hpre : Quot.mk (PolygonGluing g) ⁻¹' {x} ⊆ Set.range r)
    (hn : Nonempty (Fin n)) (U : Set ℍ) (hU : IsOpen U) (hy : y ∈ U)
    (hcover : U ⊆ ⋃ i, Set.range (mob (m i) ∘ polygonMap g hg))
    (hmatch : ∀ i j a b, mob (m i) (polygonMap g hg a) ∈ U →
      mob (m j) (polygonMap g hg b) ∈ U →
      (Quot.mk (PolygonGluing g) a = Quot.mk (PolygonGluing g) b ↔
        mob (m i) (polygonMap g hg a) = mob (m j) (polygonMap g hg b))) :
    PolygonPiecesAt g (polygonMap g hg) x := by
  letI := polygon_period_pos g hg
  let F (i : Fin n) := mob (m i) ∘ polygonMap g hg
  have hF (i : Fin n) : Continuous (F i) := (m i).val.continuous.comp (polygonMap_continuous g hg)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy)
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεU : Metric.closedBall y ε ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [ε]; linarith)).trans hδU
  let K (i : Fin n) := F i ⁻¹' Metric.closedBall y ε
  have hin (i : Fin n) : r i ∈ F i ⁻¹' Metric.ball y ε := by
    change mob (m i) (polygonMap g hg (r i)) ∈ Metric.ball y ε
    rw [(hr i).2]
    exact Metric.mem_ball_self hε
  refine ⟨n, K, m, y, fun i => (Metric.isClosed_closedBall.preimage (hF i)).isCompact,
    ?_, ?_, ?_, ?_⟩
  · exact fun i j a b ha hb => hmatch i j a b (hεU ha) (hεU hb)
  · intro a ha
    obtain ⟨i, rfl⟩ := hpre ha
    refine interior_maximal (t := F i ⁻¹' Metric.ball y ε) ?_
      (Metric.isOpen_ball.preimage (hF i)) (hin i)
    exact fun b hb => mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall hb⟩
  · refine interior_maximal (t := Metric.ball y ε) ?_ Metric.isOpen_ball (Metric.mem_ball_self hε)
    intro z hz
    obtain ⟨i, a, ha⟩ := mem_iUnion.mp (hcover (hεU (Metric.ball_subset_closedBall hz)))
    exact mem_iUnion.mpr ⟨i, a, show F i a ∈ Metric.closedBall y ε by
      change (mob (m i) ∘ polygonMap g hg) a ∈ Metric.closedBall y ε
      rw [ha]
      exact Metric.ball_subset_closedBall hz, ha⟩
  · obtain ⟨i⟩ := hn
    exact ⟨i, r i, Metric.ball_subset_closedBall (hin i), (hr i).1, (hr i).2⟩

private theorem surfaceRel_interior (g : ℕ) {a b : PolygonCoordinates g} (ha : a.1 ≠ 1) :
    surfaceRel g a b ↔ a = b ∨ (a.1 = 0 ∧ b.1 = 0) := by
  constructor
  · rintro (h | h | ⟨h, _⟩ | ⟨i, j, t, rfl, _⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact (ha (vertex_radius h)).elim
    · exact (ha rfl).elim
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private theorem polygonMap_eq_iff (g : ℕ) (hg : 2 ≤ g) (a b : PolygonCoordinates g) :
    polygonMap g hg a = polygonMap g hg b ↔ a = b ∨ (a.1 = 0 ∧ b.1 = 0) := by
  unfold polygonMap
  rw [cayley.injective.eq_iff, Subtype.mk.injEq]
  exact polarValue_eq_iff g hg (fun s => (polygonRadius_bounds g hg s).1) a b

private theorem interior_polygon_pieces (g : ℕ) (hg : 2 ≤ g)
    (a : PolygonCoordinates g) (ha : a.1 < 1) :
    PolygonPiecesAt g (polygonMap g hg) (Quot.mk _ a) := by
  letI := polygon_period_pos g hg
  have ha' : (a.1 : ℝ) < 1 := ha
  let r : unitInterval := ⟨((a.1 : ℝ) + 1) / 2, by
    constructor <;> linarith [a.1.property.1, a.1.property.2]⟩
  have har : a.1 < r := show (a.1 : ℝ) < ((a.1 : ℝ) + 1) / 2 by linarith
  have hr : r < 1 := show ((a.1 : ℝ) + 1) / 2 < 1 by linarith
  let K : Set (PolygonCoordinates g) := {b | b.1 ≤ r}
  let φ := polygonMap g hg
  refine ⟨1, fun _ => K, fun _ => 1, φ a, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ => (isClosed_Iic.preimage continuous_fst).isCompact
  · intro i j b c hb hc
    change Quot.mk (PolygonGluing g) b = Quot.mk (PolygonGluing g) c ↔ φ b = φ c
    rw [surfaceRel_iff, surfaceRel_interior g ((hb.trans_lt hr).ne), polygonMap_eq_iff]
  · intro b hb
    have he := (surfaceRel_interior g ha.ne).mp ((surfaceRel_iff g a b).mp hb.symm)
    have hb' : b.1 < r := by
      rcases he with rfl | ⟨h₁, h₂⟩
      · exact har
      · rw [h₂, ← h₁]
        exact har
    have hs : (Prod.fst ⁻¹' Iio r : Set (PolygonCoordinates g)) ⊆ (⋃ _ : Fin 1, K) := by
      intro c hc
      exact mem_iUnion.mpr ⟨(0 : Fin 1), show c.1 ≤ r from le_of_lt hc⟩
    exact interior_maximal hs (isOpen_Iio.preimage continuous_fst) hb'
  · let V := ((↑) : Disk → ℂ) ⁻¹' interior (polarValue g (polygonRadius g hg) '' K)
    have hV : IsOpen V := isOpen_interior.preimage continuous_subtype_val
    have hU : IsOpen (cayley '' V) := cayley.isOpenMap _ hV
    have hs : cayley '' V ⊆ ⋃ _ : Fin 1, φ '' K := by
      rintro y ⟨w, hw, rfl⟩
      obtain ⟨b, hb, he⟩ := interior_subset hw
      exact mem_iUnion.mpr ⟨(0 : Fin 1), b, hb, congrArg cayley (Subtype.ext he)⟩
    change φ a ∈ interior (⋃ _ : Fin 1, φ '' K)
    apply interior_maximal hs hU
    refine ⟨⟨polarValue g (polygonRadius g hg) a, ?_⟩, ?_, rfl⟩
    · rw [Metric.mem_ball, dist_zero_right, polarValue_norm g (fun s => (polygonRadius_bounds g hg s).1)]
      exact (mul_le_of_le_one_left (polygonRadius_bounds g hg a.2).1.le a.1.property.2).trans_lt
        (polygonRadius_bounds g hg a.2).2
    · exact polarValue_interior_image g hg (fun s => (polygonRadius_bounds g hg s).1)
        (polygonRadius_continuous g hg) a r har
  · exact ⟨0, a, har.le, rfl, rfl⟩

section

open Complex

set_option maxHeartbeats 1000000 in
private theorem open_edge_polygon_pieces (g : ℕ) (hg : 2 ≤ g) (i : Fin g) (j : Fin 4)
    (t : unitInterval) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
    PolygonPiecesAt g (polygonMap g hg) (Quot.mk _ (side g i j t)) := by
  letI := polygon_period_pos g hg
  let φ := polygonMap g hg
  let b := kleInside g
  let hb := kleInside_abs_lt g hg
  let k := edgeTag g i j
  let l := edgeTag g i (mate j)
  have hkl : k ≠ l := by
    intro h
    have he := (edgeTag_injective g h).2
    fin_cases j
    · exact (by decide : (0 : Fin 4) ≠ mate 0) he
    · exact (by decide : (1 : Fin 4) ≠ mate 1) he
    · exact (by decide : (2 : Fin 4) ≠ mate 2) he
    · exact (by decide : (3 : Fin 4) ≠ mate 3) he
  let m : Fin 2 → mobiusGroup := ![flipMob b hb * sideNormalize g k, sideNormalize g l]
  let r : Fin 2 → PolygonCoordinates g := ![side g i j t, side g i (mate j) (unitInterval.symm t)]
  let tags : Fin 2 → Fin (4 * g) := ![k, l]
  let y := mob (m 1) (φ (r 1))
  have hpair (v : unitInterval) : mob (m 0) (φ (side g i j v)) =
      mob (m 1) (φ (side g i (mate j) (unitInterval.symm v))) := by
    simp only [side_tag_form]
    exact polygon_side_pairing g hg k l v
  have hy (d : Fin 2) : mob (m d) (φ (r d)) = y := by
    fin_cases d
    · exact hpair t
    · rfl
  have hyr (d : Fin 2) : unmob (m d) y = φ (r d) := by rw [← hy d, unmob_mob]
  have hnot (d : Fin 2) : r d ∉ vertex g := by
    have hv : r 0 ∉ vertex g := fun h => ((side_vertex_iff g i j t).mp h).elim ht₀ ht₁
    fin_cases d
    · exact hv
    · exact fun h => hv ((side_mate_vertex g i j t).mp h)
  have h01 : φ (r 0) ≠ φ (r 1) := by
    intro h
    rcases (polygonMap_eq_iff g hg _ _).mp h with he | ⟨he, _⟩
    · have hj := (side_inj g
          (lt_of_le_of_ne t.property.2 (fun e => ht₁ (Subtype.ext e)))
          (lt_of_le_of_ne (unitInterval.symm t).property.2
            (fun e => ht₀ (unitInterval.symm_eq_one.mp (Subtype.ext e)))) he).2.1
      exact hkl (congrArg (edgeTag g i) hj)
    · exact one_ne_zero he
  have hinj : Function.Injective (fun d => unmob (m d) y) := by
    intro d e h
    change unmob (m d) y = unmob (m e) y at h
    rw [hyr, hyr] at h
    fin_cases d <;> fin_cases e
    · rfl
    · exact (h01 h).elim
    · exact (h01 h.symm).elim
    · rfl
  let V (d : Fin 2) : Set ℍ :=
    (φ '' vertex g)ᶜ ∩ ⋂ a : {a // a ≠ tags d}, {z | planeChord g a.val z < 0}
  have hV (d : Fin 2) : IsOpen (V d) :=
    ((Set.finite_range _).image φ).isClosed.isOpen_compl.inter
      (isOpen_iInter_of_finite fun a => isOpen_lt (planeChord_continuous g a.val) continuous_const)
  have hyV (d : Fin 2) : unmob (m d) y ∈ V d := by
    rw [hyr]
    refine ⟨?_, mem_iInter.mpr fun a => ?_⟩
    · rintro ⟨c, hc, h⟩
      rcases (polygonMap_eq_iff g hg c (r d)).mp h with he | ⟨he, _⟩
      · exact hnot d (he ▸ hc)
      · exact one_ne_zero ((vertex_radius hc).symm.trans he)
    · have h₀ : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (fun e => ht₀ (Subtype.ext e.symm))
      have h₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e => ht₁ (Subtype.ext e))
      fin_cases d
      · change planeChord g a.val (φ (side g i j t)) < 0
        rw [side_tag_form]
        exact (open_edge_chords g hg k t h₀ h₁).2 _ a.property
      · change planeChord g a.val (φ (side g i (mate j) (unitInterval.symm t))) < 0
        rw [side_tag_form]
        exact (open_edge_chords g hg l (unitInterval.symm t)
          (by rw [unitInterval.coe_symm_eq]; linarith)
          (by rw [unitInterval.coe_symm_eq]; linarith)).2 _ a.property
  obtain ⟨U, hU, hyU, hVU, hsep⟩ := chart_localization m y V hV hyV hinj
  have hnovert (d : Fin 2) (a : PolygonCoordinates g) (ha : mob (m d) (φ a) ∈ U) :
      a ∉ vertex g := by
    have h := (hVU d _ ha).1
    rw [unmob_mob] at h
    exact fun e => h ⟨a, e, rfl⟩
  have hside (d : Fin 2) (i' : Fin g) (j' : Fin 4) (v : unitInterval)
      (hv : mob (m d) (φ (side g i' j' v)) ∈ U) : edgeTag g i' j' = tags d := by
    by_contra hn
    have h : planeChord g (edgeTag g i' j') (unmob (m d) (mob (m d) (φ (side g i' j' v)))) < 0 :=
      (mem_iInter.mp (hVU d _ hv).2) ⟨_, hn⟩
    rw [unmob_mob, side_tag_form, planeChord_side] at h
    exact (lt_irrefl _ h)
  let H (z : ℍ) := chordValue b (toDisk z : ℂ)
  have hright (z : ℍ) : planeChord g l (unmob (m 1) z) = H z := by
    unfold planeChord
    rw [← toDisk_sideNormalize]
    change chordValue b (toDisk (mob (m 1) (unmob (m 1) z)) : ℂ) = H z
    rw [mob_unmob]
  have hleft (z : ℍ) : 0 ≤ H z ↔ planeChord g k (unmob (m 0) z) ≤ 0 := by
    have h := (edge_flip_chord g hg k (unmob (m 0) z)).1
    change (0 ≤ H (mob (m 0) (unmob (m 0) z)) ↔ _) at h
    rwa [mob_unmob] at h
  have hc (d : Fin 2) (z : ℍ) (hz : z ∈ U) :
      z ∈ Set.range (mob (m d) ∘ φ) ↔ planeChord g (tags d) (unmob (m d) z) ≤ 0 := by
    rw [mob_range_iff]
    refine ⟨fun h => h _, fun h a => ?_⟩
    by_cases ha : a = tags d
    · rwa [ha]
    · exact le_of_lt ((mem_iInter.mp (hVU d z hz).2) ⟨a, ha⟩)
  refine pieces_of_neighborhood g 2 hg _ m y r ?_ ?_ ⟨0⟩ U hU hyU ?_ ?_
  · intro d
    refine ⟨?_, hy d⟩
    fin_cases d
    · rfl
    · exact (side_mate_sound g i j t).symm
  · rw [open_edge_fiber g i j t ht₀ ht₁]
    rintro a (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro z hz
    rcases le_total (H z) 0 with h | h
    · apply mem_iUnion.mpr
      refine ⟨1, (hc 1 z hz).mpr ?_⟩
      exact (hright z).trans_le h
    · exact mem_iUnion.mpr ⟨0, (hc 0 z hz).mpr ((hleft z).mp h)⟩
  · intro d e a c ha hc'
    constructor
    · intro h
      rcases (surfaceRel_iff g a c).mp h with rfl | hzero | ⟨hv, _⟩ | ⟨i', j', v, rfl, rfl⟩
      · have he := hsep d e _ _ ha hc' ((unmob_mob _ _).trans (unmob_mob _ _).symm)
        subst e
        rfl
      · have hφ := (polygonMap_eq_iff g hg a c).mpr (Or.inr hzero)
        have he := hsep d e _ _ ha hc' ((unmob_mob _ _).trans (hφ.trans (unmob_mob _ _).symm))
        subst e
        exact congrArg (mob (m d)) hφ
      · exact (hnovert d a ha hv).elim
      · have hd := hside d i' j' v ha
        have ht : ∃ e', mob (m d) (φ (side g i' j' v)) =
            mob (m e') (φ (side g i' (mate j') (unitInterval.symm v))) := by
          fin_cases d
          · obtain ⟨hi, hj⟩ := edgeTag_injective g hd
            subst i' j'
            exact ⟨1, hpair v⟩
          · obtain ⟨hi, hj⟩ := edgeTag_injective g hd
            subst i' j'
            refine ⟨0, ?_⟩
            rw [mate_mate]
            change mob (m 1) (φ (side g i (mate j) v)) =
              mob (m 0) (φ (side g i j (unitInterval.symm v)))
            simpa only [unitInterval.symm_symm] using (hpair (unitInterval.symm v)).symm
        obtain ⟨e', he⟩ := ht
        have heU : mob (m e') (φ (side g i' (mate j') (unitInterval.symm v))) ∈ U := he ▸ ha
        have he' := hsep e e' _ _ hc' heU ((unmob_mob _ _).trans (unmob_mob _ _).symm)
        subst e'
        exact he
    · intro h
      have hs (a' c' : PolygonCoordinates g)
          (hh : mob (m 0) (φ a') = mob (m 1) (φ c')) :
          Quot.mk (PolygonGluing g) a' = Quot.mk _ c' := by
        let z := mob (m 0) (φ a')
        have hzero : H z = 0 := by
          apply le_antisymm
          · rw [← hright, show z = mob (m 1) (φ c') from hh, unmob_mob]
            exact (polygonMap_range g hg _).mp ⟨c', rfl⟩ l
          · exact (edge_flip_chord g hg k (φ a')).1.mpr
              ((polygonMap_range g hg _).mp ⟨a', rfl⟩ k)
        have hz' : planeChord g k (φ a') = 0 :=
          (edge_flip_chord g hg k (φ a')).2.mp hzero
        obtain ⟨v, hv⟩ := (planeChord_eq_zero g hg k a').mp hz'
        have hv' : a' = side g i j v := hv.trans (side_tag_form g i j v).symm
        rw [hv'] at hh ⊢
        have hp := (m 1).val.injective ((hpair v).symm.trans hh)
        rcases (polygonMap_eq_iff g hg _ _).mp hp with hp | ⟨hp, _⟩
        · rw [← hp]
          exact side_mate_sound g i j v
        · exact (one_ne_zero hp).elim
      fin_cases d <;> fin_cases e
      · exact (surfaceRel_iff g a c).mpr
          (((polygonMap_eq_iff g hg a c).mp ((m 0).val.injective h)).elim
            Or.inl (fun h => Or.inr (Or.inl h)))
      · exact hs a c h
      · exact (hs c a h.symm).symm
      · exact (surfaceRel_iff g a c).mpr
          (((polygonMap_eq_iff g hg a c).mp ((m 1).val.injective h)).elim
            Or.inl (fun h => Or.inr (Or.inl h)))

end

section

open Complex

set_option maxHeartbeats 1000000 in
private theorem vertex_polygon_pieces (g : ℕ) (hg : 2 ≤ g) (a : PolygonCoordinates g)
    (ha : a ∈ vertex g) : PolygonPiecesAt g (polygonMap g hg) (Quot.mk _ a) := by
  letI := polygon_period_pos g hg
  let φ := polygonMap g hg
  let r (i : Fin (4 * g)) := vertexPoint g (chartVertex g i)
  let m := vertexMob g hg
  let F (i : Fin (4 * g)) (b : PolygonCoordinates g) := mob (m i) (φ b)
  let y := UpperHalfPlane.I
  let V (i : Fin (4 * g)) : Set ℍ :=
    ⋂ k : {k // k ≠ chartVertex g i ∧ k ≠ edgePrev g (chartVertex g i)},
      {z | planeChord g k.val z < 0}
  have hV (i : Fin (4 * g)) : IsOpen (V i) :=
    isOpen_iInter_of_finite fun k => isOpen_lt (planeChord_continuous g k.val) continuous_const
  have hr (i : Fin (4 * g)) : r i ∈ vertex g := vertexPoint_mem g _
  have hcenter (i : Fin (4 * g)) : F i (r i) = y := vertexMob_center g hg i
  have hy (i : Fin (4 * g)) : unmob (m i) y = φ (r i) := by
    change unmob (m i) y = _
    rw [← hcenter i, show F i (r i) = mob (m i) (φ (r i)) from rfl, unmob_mob]
  have hφ (i : Fin (4 * g)) (b : PolygonCoordinates g) (h : φ (r i) = φ b) : r i = b := by
    rcases (polygonMap_eq_iff g hg _ _).mp h with h | ⟨h, _⟩
    · exact h
    · exact (one_ne_zero h).elim
  have hinj : Function.Injective (fun i => unmob (m i) y) := by
    intro i j h
    change unmob (m i) y = unmob (m j) y at h
    rw [hy, hy] at h
    have he := sideAngle_zero_inj g hg (congrArg Prod.snd (hφ i (r j) h))
    simpa only [chartVertex_invol] using congrArg (chartVertex g) he
  have hyV (i : Fin (4 * g)) : unmob (m i) y ∈ V i := by
    rw [hy]
    exact mem_iInter.mpr fun k => vertex_chords_strict g hg _ _ k.property.1 k.property.2
  obtain ⟨U, hU, hyU, hVU, hsep⟩ := chart_localization m y V hV hyV hinj
  have hrv : vertex g ⊆ Set.range r := by
    rintro b ⟨⟨i, j⟩, rfl⟩
    refine ⟨chartVertex g (edgeTag g i j), ?_⟩
    change vertexPoint g (chartVertex g (chartVertex g (edgeTag g i j))) = side g i j 0
    rw [chartVertex_invol, side_tag_form]
    rfl
  have hvertex (i : Fin (4 * g)) (b : PolygonCoordinates g) (hb : b ∈ vertex g) (h : F i b ∈ U) :
      F i b = y := by
    obtain ⟨j, rfl⟩ := hrv hb
    have h' : F j (r j) ∈ U := (hcenter j).symm ▸ hyU
    have he : i = j := hsep i j _ _ h h'
      ((unmob_mob _ _).trans (unmob_mob _ _).symm)
    subst j
    exact hcenter i
  have hside (i k : Fin (4 * g)) (t : unitInterval)
      (h : F i (1, sideAngle g k t) ∈ U) :
      k = chartVertex g i ∨ k = edgePrev g (chartVertex g i) := by
    by_contra! hn
    have hh : planeChord g k (unmob (m i) (F i (1, sideAngle g k t))) < 0 :=
      (mem_iInter.mp (hVU i _ h)) ⟨k, hn⟩
    change planeChord g k (unmob (m i) (mob (m i) (φ (1, sideAngle g k t)))) < 0 at hh
    rw [unmob_mob, planeChord_side] at hh
    exact (lt_irrefl _ hh)
  have hincoming (i : Fin (4 * g)) :
      edgeMate g (edgePrev g (chartVertex g i)) = chartVertex g (edgePrev g i) := by
    have h := chartVertex_step g (edgePrev g i)
    rw [edgeNext_prev] at h
    rw [h, edgePrev_next, edgeMate_mate]
  have hpair (i k : Fin (4 * g)) (t : unitInterval)
      (hk : k = chartVertex g i ∨ k = edgePrev g (chartVertex g i)) :
      ∃ j, F i (1, sideAngle g k t) =
        F j (1, sideAngle g (edgeMate g k) (unitInterval.symm t)) := by
    rcases hk with rfl | rfl
    · exact ⟨edgeNext g i, vertex_pair g hg i t⟩
    · refine ⟨edgePrev g i, ?_⟩
      have h := (vertex_pair g hg (edgePrev g i) (unitInterval.symm t)).symm
      rw [edgeNext_prev, unitInterval.symm_symm, ← hincoming i, edgeMate_mate] at h
      exact h
  have hsame (i : Fin (4 * g)) (b c : PolygonCoordinates g) (h : F i b = F i c) :
      Quot.mk (PolygonGluing g) b = Quot.mk _ c := by
    exact (surfaceRel_iff g b c).mpr (((polygonMap_eq_iff g hg b c).mp
      ((m i).val.injective h)).elim Or.inl (fun h => Or.inr (Or.inl h)))
  have hzero (i : Fin (4 * g)) (b : PolygonCoordinates g)
      (h : (toDisk (F i b) : ℂ) = 0) : b ∈ vertex g := by
    have h' : F i b = F i (r i) := by
      apply cayley.symm.injective
      apply Subtype.ext
      change (toDisk (F i b) : ℂ) = (toDisk (F i (r i)) : ℂ)
      rw [hcenter, toDisk_I_complex, h]
    exact ((hφ i b ((m i).val.injective h'.symm)) ▸ hr i)
  have hedge (i : Fin (4 * g)) (b c : PolygonCoordinates g)
      (h : F i b = F (edgeNext g i) c)
      (hb : planeChord g (chartVertex g i) (φ b) = 0) :
      Quot.mk (PolygonGluing g) b = Quot.mk _ c := by
    obtain ⟨t, rfl⟩ := (planeChord_eq_zero g hg _ b).mp hb
    have he := (vertex_pair g hg i t).symm.trans h
    exact (tagged_pair_sound g (chartVertex g i) t).trans (hsame _ _ _ he)
  refine pieces_of_neighborhood g (4 * g) hg _ m y r
    (fun i => ⟨vertex_sound g (hr i) ha, hcenter i⟩)
    (by rw [vertex_fiber g a ha]; exact hrv)
    ⟨⟨0, by omega⟩⟩ U hU hyU ?_ ?_
  · intro z hz
    obtain ⟨i, t, ht⟩ := disk_ray_cover g hg (toDisk z : ℂ)
    apply mem_iUnion.mpr
    refine ⟨i, (mob_range_iff g hg (m i) z).mpr ?_⟩
    have h : mob (m i) (unmob (m i) z) = z := mob_unmob (m i) z
    have ht' : ∃ t : unitInterval,
        (toDisk (mob (m i) (unmob (m i) z)) : ℂ) =
          (‖(toDisk (mob (m i) (unmob (m i) z)) : ℂ)‖ : ℂ) * sectorRay g i t := by
      rw [h]
      exact ⟨t, ht⟩
    obtain ⟨h₁, h₂⟩ := (vertexMob_sector g hg i (unmob (m i) z)).mpr ht'
    intro k
    by_cases hk₁ : k = chartVertex g i
    · rwa [hk₁]
    · by_cases hk₂ : k = edgePrev g (chartVertex g i)
      · rwa [hk₂]
      · exact le_of_lt ((mem_iInter.mp (hVU i z hz)) ⟨k, hk₁, hk₂⟩)
  · intro i j b c hb hc
    change F i b ∈ U at hb
    change F j c ∈ U at hc
    change Quot.mk (PolygonGluing g) b = Quot.mk _ c ↔ F i b = F j c
    constructor
    · intro h
      rcases (surfaceRel_iff g b c).mp h with rfl | hzero' | ⟨hv, hv'⟩ | ⟨p, q, t, rfl, rfl⟩
      · have he := hsep i j _ _ hb hc ((unmob_mob _ _).trans (unmob_mob _ _).symm)
        subst j
        rfl
      · have he := (polygonMap_eq_iff g hg b c).mpr (Or.inr hzero')
        have hi := hsep i j _ _ hb hc ((unmob_mob _ _).trans (he.trans (unmob_mob _ _).symm))
        subst j
        exact congrArg (mob (m i)) he
      · exact (hvertex i b hv hb).trans (hvertex j c hv' hc).symm
      · rw [side_tag_form g p q] at hb ⊢
        rw [side_tag_form g p (mate q), ← edgeMate_tag] at hc ⊢
        let k := edgeTag g p q
        obtain ⟨j', hj'⟩ := hpair i k t (hside i k t hb)
        have hm : F j' (1, sideAngle g (edgeMate g k) (unitInterval.symm t)) ∈ U :=
          hj' ▸ hb
        have he := hsep j j' _ _ hc hm ((unmob_mob _ _).trans (unmob_mob _ _).symm)
        subst j'
        exact hj'
    · intro h
      by_cases hij : i = j
      · subst j
        exact hsame i b c h
      let z := (toDisk (F i b) : ℂ)
      by_cases hz : z = 0
      · exact vertex_sound g (hzero i b hz) (hzero j c (by rwa [← h]))
      have hb' := (polygonMap_range g hg (φ b)).mp ⟨b, rfl⟩
      have hc' := (polygonMap_range g hg (φ c)).mp ⟨c, rfl⟩
      obtain ⟨t, ht⟩ := (vertexMob_sector g hg i (φ b)).mp ⟨hb' _, hb' _⟩
      obtain ⟨u, hu⟩ := (vertexMob_sector g hg j (φ c)).mp ⟨hc' _, hc' _⟩
      change z = (‖z‖ : ℂ) * sectorRay g i t at ht
      change (toDisk (F j c) : ℂ) = (‖(toDisk (F j c) : ℂ)‖ : ℂ) * sectorRay g j u at hu
      rw [← h] at hu
      change z = (‖z‖ : ℂ) * sectorRay g j u at hu
      have hray : sectorRay g i t = sectorRay g j u :=
        mul_left_cancel₀ (ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne') (ht.symm.trans hu)
      rcases sideAngle_overlap g hg hij (sectorRay_inj g hg hray)
        with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hedge i b c h ((vertexMob_sector_edge g hg i (φ b) 1 ‖z‖
          (norm_nonneg _) ht).1.mpr (Or.inr rfl))
      · exact (hedge j c b h.symm ((vertexMob_sector_edge g hg j (φ c) 1 ‖z‖
          (norm_nonneg _) (by
            change (toDisk (F j c) : ℂ) = _
            rw [← h]
            exact hu)).1.mpr (Or.inr rfl))).symm

end

private theorem boundary_polygon_pieces (g : ℕ) (hg : 2 ≤ g)
    (a : PolygonCoordinates g) (ha : a.1 = 1) :
    PolygonPiecesAt g (polygonMap g hg) (Quot.mk _ a) := by
  letI := polygon_period_pos g hg
  obtain ⟨i, j, t, rfl⟩ := boundary_has_side g hg a ha
  by_cases h₀ : t = 0
  · exact vertex_polygon_pieces g hg _ ((side_vertex_iff g i j t).mpr (Or.inl h₀))
  · by_cases h₁ : t = 1
    · exact vertex_polygon_pieces g hg _ ((side_vertex_iff g i j t).mpr (Or.inr h₁))
    · exact open_edge_polygon_pieces g hg i j t h₀ h₁

private theorem polygon_atlas (g : ℕ) (hg : 2 ≤ g) :
    Nonempty (MobiusAtlas (GenusSurface g)) := by
  letI := polygon_period_pos g hg
  letI := genusSurface_t2 g
  let q := Quot.mk (PolygonGluing g)
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  have hqc : IsClosedMap q := by
    apply quotient_closed_of_closedRel hq
    convert closed_surfaceRel g using 1
    ext ⟨a, b⟩
    exact surfaceRel_iff g a b
  apply atlas_of_finite_pieces hq.surjective (polygonMap g hg)
  intro x
  obtain ⟨a, rfl⟩ := hq.surjective x
  have h : PolygonPiecesAt g (polygonMap g hg) (q a) := by
    by_cases ha : a.1 = 1
    · exact boundary_polygon_pieces g hg a ha
    · exact interior_polygon_pieces g hg a (lt_of_le_of_ne a.1.property.2 ha)
  obtain ⟨n, K, m, y, hK, heq, hx, hy, hxy⟩ := h
  obtain ⟨e, he, hpiece⟩ := finite_pieces_chart hq.continuous hq.surjective hqc
    (polygonMap_continuous g hg)
    K hK m heq hx hy hxy
  exact ⟨e, n, m, he, fun a ha => by
    obtain ⟨i, _, hi⟩ := hpiece a ha
    exact ⟨i, hi⟩⟩

private theorem surface_deck_structure (g : ℕ) (hg : 2 ≤ g)
    {S : Type*} [TopologicalSpace S] (hs : Nonempty (S ≃ₜ GenusSurface g))
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → S} (hp : IsCoveringMap p) (hps : Function.Surjective p) :
    (∀ a : deck p, a ≠ 1 → ¬ IsOfFinOrder a) ∧ CyclicCentralizers (deck p) := by
  obtain ⟨e⟩ := hs
  letI := polygon_period_pos g hg
  letI := genusSurface_t2 g
  obtain ⟨A⟩ := polygon_atlas g hg
  obtain ⟨E, hM⟩ := A.develop_homeomorph (hp.homeomorph_comp e) (e.surjective.comp hps)
  have hM' (d : deck p) : ∃ m : GL (Fin 2) ℝ, 0 < m.det.val ∧
      ∀ x, E (deval d x) = m • E x := by
    obtain ⟨m, hm⟩ := hM d.val (fun x => congrArg e (p_deval d x))
    obtain ⟨M, hM, hMm⟩ := m.property
    exact ⟨M, hM, fun x => (hm x).trans (hMm _)⟩
  exact ⟨fun a ha => (deck_mobius_structure hp E hM' a ha).1,
    fun a ha => (deck_mobius_structure hp E hM' a ha).2⟩

end MO311296

theorem OMA.solution : type_of% @OMA.S_mo_311296.main := by
  classical
  intro g hg S _ hs X _ _ p hp hps c f hf hne
  let ⟨e⟩ := hs
  letI := MO311296.unitInterval_locallyPathConnected
  letI : LocallyPathConnectedSpace (AddCircle (4 * (g : ℝ))) :=
    (QuotientAddGroup.isQuotientMap_mk _).locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (GenusSurface g) := Quot.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace S := e.isOpenEmbedding.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace X := MO311296.covering_locallyPathConnected hp
  letI := MO311296.polygon_period_pos g hg
  letI := MO311296.genusSurface_t2 g
  letI : T1Space S := e.symm.t1Space
  obtain ⟨hord, hcent⟩ := MO311296.surface_deck_structure g hg hs hp hps
  let d : MO311296.deck p := ⟨f, hf⟩
  exact MO311296.finite_invariant_ranges hp hord hcent c d
    (fun h => hne (congrArg Subtype.val h))
