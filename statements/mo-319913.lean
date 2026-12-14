import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Bases

/-!
# Representability Criterion for Sheaves on the Site of Smooth Manifolds

Formalization of MathOverflow 319913 (Behrend–Xu, *Differentiable stacks and gerbes*):
Let `S` be the category of smooth manifolds (Hausdorff, second-countable, `C^∞` manifolds)
and smooth maps, equipped with the Grothendieck topology of open covers.
If `F` is a sheaf on `S`, `p : F → X` is a morphism to a smooth manifold `X`, `{U_i}` is an
open cover of `X`, and each fiber product `F_i = U_i ×_X F` is representable by a smooth
manifold of dimension `n`, then `F` is representable by a smooth manifold of dimension `n`.
-/

namespace OMA.S_mo_319913

open TopologicalSpace

noncomputable section

/-- A smooth (`C^∞`), Hausdorff, second-countable manifold modeled on `ℝ^dim`. -/
structure SmoothManifold where
  dim : ℕ
  carrier : Type
  top : TopologicalSpace carrier
  t2 : @T2Space carrier top
  sc : @SecondCountableTopology carrier top
  charted : @ChartedSpace (Fin dim → ℝ) _ carrier top
  smooth : @IsManifold ℝ _ (Fin dim → ℝ) _ _ (Fin dim → ℝ) _
    (modelWithCornersSelf ℝ (Fin dim → ℝ)) ⊤ carrier top charted

instance instTopSmoothManifold (M : SmoothManifold) : TopologicalSpace M.carrier := M.top
instance instT2SmoothManifold (M : SmoothManifold) : T2Space M.carrier := M.t2
instance instSCSmoothManifold (M : SmoothManifold) : SecondCountableTopology M.carrier := M.sc
instance instChartedSmoothManifold (M : SmoothManifold) :
    ChartedSpace (Fin M.dim → ℝ) M.carrier := M.charted
instance instIsManifoldSmoothManifold (M : SmoothManifold) :
    IsManifold (modelWithCornersSelf ℝ (Fin M.dim → ℝ)) ⊤ M.carrier := M.smooth

/-- An open subset `U` of a smooth manifold `M` equipped with its canonical open submanifold
structure. -/
def openSubmanifold (M : SmoothManifold) (U : Opens M.carrier) : SmoothManifold where
  dim := M.dim
  carrier := U
  top := inferInstance
  t2 := inferInstance
  sc := inferInstance
  charted := inferInstance
  smooth := inferInstance

/-- Smooth (`C^∞`) maps between smooth manifolds. -/
structure SmoothMap (M N : SmoothManifold) where
  toFun : M.carrier → N.carrier
  smooth : ContMDiff (modelWithCornersSelf ℝ (Fin M.dim → ℝ))
    (modelWithCornersSelf ℝ (Fin N.dim → ℝ)) ⊤ toFun

/-- Identity smooth map. -/
def SmoothMap.id (M : SmoothManifold) : SmoothMap M M where
  toFun := _root_.id
  smooth := contMDiff_id

/-- Composition of smooth maps. -/
def SmoothMap.comp {L M N : SmoothManifold} (g : SmoothMap M N) (f : SmoothMap L M) :
    SmoothMap L N where
  toFun := g.toFun ∘ f.toFun
  smooth := g.smooth.comp f.smooth

/-- Canonical smooth inclusion of an open submanifold `U ⊆ M`. -/
def SmoothMap.openInclusion (M : SmoothManifold) (U : Opens M.carrier) :
    SmoothMap (openSubmanifold M U) M where
  toFun := (Subtype.val : U → M.carrier)
  smooth := contMDiff_subtype_val (I := modelWithCornersSelf ℝ (Fin M.dim → ℝ)) (U := U)

/-- Canonical smooth inclusion between nested open submanifolds `U ⊆ V ⊆ M`. -/
def SmoothMap.openInclusionLe (M : SmoothManifold) {U V : Opens M.carrier} (h : U ≤ V) :
    SmoothMap (openSubmanifold M U) (openSubmanifold M V) where
  toFun x := ⟨x.1, h x.2⟩
  smooth := fun (x : U) => by
    have h1 : ContMDiffAt (modelWithCornersSelf ℝ (Fin M.dim → ℝ))
        (modelWithCornersSelf ℝ (Fin M.dim → ℝ)) ⊤
        (Subtype.val : U → M.carrier) x :=
      contMDiff_subtype_val (I := modelWithCornersSelf ℝ (Fin M.dim → ℝ)) (U := U) x
    change ContMDiffAt (modelWithCornersSelf ℝ (Fin M.dim → ℝ))
      (modelWithCornersSelf ℝ (Fin M.dim → ℝ)) ⊤ (fun y : U => (⟨y.1, h y.2⟩ : V)) x
    rw [contMDiffAt_iff] at h1 ⊢
    refine ⟨(continuous_subtype_val.comp continuous_id).subtype_mk (fun y => h y.2) |>.continuousAt, ?_⟩
    exact h1.2

/-- A sheaf of sets on the site of smooth manifolds with the open-cover Grothendieck topology. -/
structure ManifoldSheaf where
  obj : SmoothManifold → Type
  map : ∀ {M N : SmoothManifold}, SmoothMap M N → obj N → obj M
  map_id : ∀ {M : SmoothManifold} (x : obj M), map (SmoothMap.id M) x = x
  map_comp : ∀ {L M N : SmoothManifold} (f : SmoothMap L M) (g : SmoothMap M N) (x : obj N),
    map (g.comp f) x = map f (map g x)
  isSheaf :
    ∀ (M : SmoothManifold) (ι : Type) (U : ι → Opens M.carrier),
      (⋃ i, (U i : Set M.carrier) = Set.univ) →
      ∀ (s : ∀ i, obj (openSubmanifold M (U i))),
        (∀ i j,
          map (SmoothMap.openInclusionLe M (inf_le_left : U i ⊓ U j ≤ U i)) (s i) =
          map (SmoothMap.openInclusionLe M (inf_le_right : U i ⊓ U j ≤ U j)) (s j)) →
        ∃! t : obj M, ∀ i, map (SmoothMap.openInclusion M (U i)) t = s i

/-- A morphism (natural transformation) between sheaves on the site of smooth manifolds. -/
structure SheafMorphism (F G : ManifoldSheaf) where
  app : ∀ (M : SmoothManifold), F.obj M → G.obj M
  naturality : ∀ {M N : SmoothManifold} (f : SmoothMap M N) (x : F.obj N),
    app M (F.map f x) = G.map f (app N x)

/-- An isomorphism of sheaves on the site of smooth manifolds. -/
structure SheafIso (F G : ManifoldSheaf) where
  hom : SheafMorphism F G
  inv : SheafMorphism G F
  hom_inv : ∀ M x, inv.app M (hom.app M x) = x
  inv_hom : ∀ M y, hom.app M (inv.app M y) = y

/-- The representable sheaf `Hom(-, Y)` associated to a smooth manifold `Y`. -/
def representableSheaf (Y : SmoothManifold) : ManifoldSheaf where
  obj M := SmoothMap M Y
  map f g := g.comp f
  map_id _ := rfl
  map_comp _ _ _ := rfl
  isSheaf M ι U hcover s hcompat := by
    have hex : ∀ x : M.carrier, ∃ i : ι, x ∈ U i := fun x => by
      have hx : x ∈ ⋃ i, (U i : Set M.carrier) := hcover ▸ Set.mem_univ x
      exact Set.mem_iUnion.mp hx
    let fFun : M.carrier → Y.carrier := fun x =>
      let i := Classical.choose (hex x)
      (s i).toFun ⟨x, Classical.choose_spec (hex x)⟩
    have hfFun : ∀ (i : ι) (x : U i), fFun x.1 = (s i).toFun x := fun i x => by
      dsimp only [fFun]
      let j := Classical.choose (hex x.1)
      have hj : x.1 ∈ U j := Classical.choose_spec (hex x.1)
      have h := congr_arg (fun m : SmoothMap (openSubmanifold M (U j ⊓ U i)) Y =>
        m.toFun ⟨x.1, ⟨hj, x.2⟩⟩) (hcompat j i)
      exact h
    have hfSmooth : ContMDiff (modelWithCornersSelf ℝ (Fin M.dim → ℝ))
        (modelWithCornersSelf ℝ (Fin Y.dim → ℝ)) ⊤ fFun := fun x => by
      obtain ⟨i, hi⟩ := hex x
      have hloc : ContMDiffAt (modelWithCornersSelf ℝ (Fin M.dim → ℝ))
          (modelWithCornersSelf ℝ (Fin Y.dim → ℝ)) ⊤
          (fun y : U i => fFun y.1) ⟨x, hi⟩ := by
        have heq : (fun y : U i => fFun y.1) = (s i).toFun := funext (hfFun i)
        rw [heq]
        exact (s i).smooth ⟨x, hi⟩
      exact contMDiffAt_subtype_iff.mp hloc
    refine ⟨⟨fFun, hfSmooth⟩, fun i => ?_, fun t ht => ?_⟩
    · cases hsi : s i with
      | mk g hg =>
        have hfun : (fun x : U i => fFun x.1) = g := funext fun x => by
          simpa [hsi] using hfFun i x
        change SmoothMap.mk (fun x : U i => fFun x.1) _ = SmoothMap.mk g hg
        congr 1
    · cases t with
      | mk g hg =>
        have hfun : g = fFun := funext fun x => by
          obtain ⟨i, hi⟩ := hex x
          have h1 := congr_arg (fun m => m.toFun ⟨x, hi⟩) (ht i)
          exact h1.trans (hfFun i ⟨x, hi⟩).symm
        change SmoothMap.mk g hg = SmoothMap.mk fFun hfSmooth
        congr 1

/-- The fiber product sheaf `U ×_X F` for a morphism `p : F → X` and an open subset `U ⊆ X`. -/
def fiberProductSheaf (F : ManifoldSheaf) (X : SmoothManifold)
    (p : SheafMorphism F (representableSheaf X)) (U : Opens X.carrier) : ManifoldSheaf where
  obj M :=
    { pair : F.obj M × SmoothMap M (openSubmanifold X U) //
        p.app M pair.1 = (SmoothMap.openInclusion X U).comp pair.2 }
  map f pair :=
    ⟨(F.map f pair.1.1, pair.1.2.comp f), by
      rw [p.naturality, pair.2]
      rfl⟩
  map_id pair := by
    apply Subtype.ext
    ext
    · exact F.map_id pair.1.1
    · rfl
  map_comp f g pair := by
    apply Subtype.ext
    ext
    · exact F.map_comp f g pair.1.1
    · rfl
  isSheaf M ι V hcover s hcompat := by
    have hcompatF : ∀ i j,
        F.map (SmoothMap.openInclusionLe M (inf_le_left : V i ⊓ V j ≤ V i)) (s i).1.1 =
        F.map (SmoothMap.openInclusionLe M (inf_le_right : V i ⊓ V j ≤ V j)) (s j).1.1 :=
      fun i j => congr_arg (fun q => q.1.1) (hcompat i j)
    have hcompatU : ∀ i j,
        (representableSheaf (openSubmanifold X U)).map
          (SmoothMap.openInclusionLe M (inf_le_left : V i ⊓ V j ≤ V i)) (s i).1.2 =
        (representableSheaf (openSubmanifold X U)).map
          (SmoothMap.openInclusionLe M (inf_le_right : V i ⊓ V j ≤ V j)) (s j).1.2 :=
      fun i j => congr_arg (fun q => q.1.2) (hcompat i j)
    obtain ⟨tF, htF, htF_uniq⟩ := F.isSheaf M ι V hcover (fun i => (s i).1.1) hcompatF
    obtain ⟨tU, htU, htU_uniq⟩ :=
      (representableSheaf (openSubmanifold X U)).isSheaf M ι V hcover (fun i => (s i).1.2) hcompatU
    have hcompatX : ∀ i j,
        (representableSheaf X).map
          (SmoothMap.openInclusionLe M (inf_le_left : V i ⊓ V j ≤ V i))
          (p.app (openSubmanifold M (V i)) (s i).1.1) =
        (representableSheaf X).map
          (SmoothMap.openInclusionLe M (inf_le_right : V i ⊓ V j ≤ V j))
          (p.app (openSubmanifold M (V j)) (s j).1.1) := fun i j => by
      rw [← p.naturality, ← p.naturality, hcompatF i j]
    obtain ⟨_, _, htX_uniq⟩ := (representableSheaf X).isSheaf M ι V hcover
      (fun i => p.app (openSubmanifold M (V i)) (s i).1.1) hcompatX
    have hp_eq : p.app M tF = (SmoothMap.openInclusion X U).comp tU := by
      have h1 : ∀ i, (representableSheaf X).map (SmoothMap.openInclusion M (V i)) (p.app M tF) =
          p.app (openSubmanifold M (V i)) (s i).1.1 := fun i => by
        rw [← p.naturality, htF i]
      have h2 : ∀ i, (representableSheaf X).map (SmoothMap.openInclusion M (V i))
          ((SmoothMap.openInclusion X U).comp tU) =
          p.app (openSubmanifold M (V i)) (s i).1.1 := fun i => by
        rw [(s i).2, ← htU i]
        rfl
      exact (htX_uniq _ h1).trans (htX_uniq _ h2).symm
    refine ⟨⟨(tF, tU), hp_eq⟩, fun i => ?_, fun t ht => ?_⟩
    · apply Subtype.ext
      exact Prod.ext (htF i) (htU i)
    · apply Subtype.ext
      exact Prod.ext
        (htF_uniq t.1.1 (fun i => congr_arg (fun q => q.1.1) (ht i)))
        (htU_uniq t.1.2 (fun i => congr_arg (fun q => q.1.2) (ht i)))

/-- Main statement for MO 319913:
If `F` is a sheaf on the site of smooth manifolds with a morphism `p : F → X` to a smooth
manifold `X`, and `{U_i}` is an open cover of `X` such that every fiber product `U_i ×_X F`
is representable by a smooth manifold of dimension `n`, then `F` is representable by a smooth
manifold of dimension `n`. -/
theorem main :
    ∀ (F : ManifoldSheaf) (X : SmoothManifold)
      (p : SheafMorphism F (representableSheaf X))
      (ι : Type) (U : ι → Opens X.carrier),
      (⋃ i, (U i : Set X.carrier) = Set.univ) →
      ∀ (n : ℕ),
      (∀ i, ∃ Y : SmoothManifold, Y.dim = n ∧
        Nonempty (SheafIso (fiberProductSheaf F X p (U i)) (representableSheaf Y))) →
      ∃ Y : SmoothManifold, Y.dim = n ∧ Nonempty (SheafIso F (representableSheaf Y)) := by
  sorry

end

end OMA.S_mo_319913
