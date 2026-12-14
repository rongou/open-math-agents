import OMAStatements.S_mo_380555

/- References:
Chetan Vuppulury, Is the category of covering spaces always a topos?, 2021, https://mathoverflow.net/questions/380555/is-the-category-of-covering-spaces-always-a-topos
-/

open CategoryTheory Limits
open OMA.S_mo_380555 (Cov)

namespace OMA.CoveringEqualizer

universe u

theorem prod_fst_cover (X : Type u) [TopologicalSpace X] :
    IsCoveringMap (Prod.fst : X × ℕ → X) := by
  let t : Bundle.Trivialization ℕ (Prod.fst : X × ℕ → X) :=
    { toOpenPartialHomeomorph := (Homeomorph.refl (X × ℕ)).toOpenPartialHomeomorph
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := by simp
      proj_toFun := fun _ _ => rfl }
  exact IsCoveringMap.mk _ (fun _ => ℕ) (fun _ => t) (fun _ => Set.mem_univ _)

theorem covering_range_closed {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) : IsClosed (Set.range p) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨_, U, hxU, hU, _, e, _⟩ := hp x
  refine Filter.mem_of_superset (hU.mem_nhds hxU) ?_
  rintro y hy ⟨z, rfl⟩
  let w := (e ⟨z, hy⟩).2
  exact hx ⟨w.val, w.property⟩

abbrev Base := OnePoint (ULift.{u} ℕ)

abbrev base : TopCat.{u} := TopCat.of Base.{u}

abbrev point (n : ℕ) : Base.{u} := OnePoint.some ⟨n⟩

theorem clopen_point (n : ℕ) : IsClopen ({point n} : Set Base.{u}) := by
  refine ⟨isClosed_singleton, ?_⟩
  simpa only [Set.image_singleton] using
    (OnePoint.isOpenMap_coe ({ULift.up n} : Set (ULift.{u} ℕ)) (isOpen_discrete _))

theorem dense_points : DenseRange (point : ℕ → Base.{u}) := by
  letI : NoncompactSpace (ULift.{u} ℕ) :=
    ⟨fun h => Set.infinite_univ (isCompact_iff_finite.mp h)⟩
  have h : Set.range (point : ℕ → Base.{u}) =
      Set.range (OnePoint.some : ULift.{u} ℕ → Base.{u}) := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n⟩, rfl⟩
    · rintro ⟨⟨n⟩, rfl⟩
      exact ⟨n, rfl⟩
  intro x
  change x ∈ closure (Set.range (point : ℕ → Base.{u}))
  rw [h]
  exact OnePoint.denseRange_coe x

abbrev total {X : TopCat.{u}} (A : Cov X) : TopCat.{u} := A.obj.left

abbrev projection {X : TopCat.{u}} (A : Cov X) : total A ⟶ X := A.obj.hom

abbrev underlying {X : TopCat.{u}} {A B : Cov X} (f : A ⟶ B) : total A ⟶ total B :=
  f.hom.left

theorem projection_underlying {X : TopCat.{u}} {A B : Cov X} (f : A ⟶ B) (x : total A) :
    projection B (underlying f x) = projection A x :=
  congrArg (fun g : total A ⟶ X => g x) (Over.w f.hom)

def coverOf {X : TopCat.{u}} {Y : Type u} [TopologicalSpace Y]
    (p : ContinuousMap Y X) (hp : IsCoveringMap p) : Cov X :=
  ⟨Over.mk (TopCat.ofHom p), hp⟩

def arrow {X : TopCat.{u}} {A B : Cov X} (g : total A ⟶ total B)
    (hg : ∀ x : total A, projection B (g x) = projection A x) : A ⟶ B :=
  ObjectProperty.homMk (Over.homMk g (TopCat.ext hg))

theorem arrow_ext {X : TopCat.{u}} {A B : Cov X} {f g : A ⟶ B}
    (h : ∀ x : total A, underlying f x = underlying g x) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (TopCat.ext h))

theorem no_finite_limits : ¬ HasFiniteLimits (Cov base.{u}) := by
  classical
  intro hLimits
  letI : HasFiniteLimits (Cov base.{u}) := hLimits
  let A : Cov base.{u} :=
    coverOf ⟨Prod.fst, continuous_fst⟩ (prod_fst_cover Base.{u})
  let code : Base.{u} × ℕ → ℕ := fun p => if p.1 = point p.2 then 0 else 1
  have code_continuous : Continuous code := by
    apply continuous_prod_of_discrete_right.mpr
    intro n
    change Continuous (fun x : Base.{u} => if x = point n then (0 : ℕ) else 1)
    apply Continuous.if _ continuous_const continuous_const
    intro x hx
    change x ∈ frontier ({point n} : Set Base.{u}) at hx
    rw [(clopen_point n).frontier_eq] at hx
    exact False.elim hx
  let f : A ⟶ A :=
    arrow (TopCat.ofHom ⟨fun p : Base.{u} × ℕ => (p.1, 0),
      continuous_fst.prodMk continuous_const⟩) (fun _ => rfl)
  let g : A ⟶ A :=
    arrow (TopCat.ofHom ⟨fun p : Base.{u} × ℕ => (p.1, code p),
      continuous_fst.prodMk code_continuous⟩) (fun _ => rfl)
  let E := equalizer f g
  let i : E ⟶ A := equalizer.ι f g
  have all_points (n : ℕ) : point n ∈ Set.range (projection E) := by
    let S : Set Base.{u} := {point n}
    letI : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_singleton
    have hp : IsCoveringMap (Subtype.val : S → Base.{u}) :=
      isLocalHomeomorph_iff_isCoveringMap.mp
        ((clopen_point n).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    let D : Cov base.{u} := coverOf ⟨Subtype.val, continuous_subtype_val⟩ hp
    let k : D ⟶ A :=
      arrow (TopCat.ofHom ⟨fun x : S => (x.val, n),
        continuous_subtype_val.prodMk continuous_const⟩) (fun _ => rfl)
    have hk : k ≫ f = k ≫ g := by
      apply arrow_ext
      intro x
      change (x.val, 0) = (x.val, code (x.val, n))
      have hx : x.val = point n := x.property
      simp [code, hx]
    let w : total D := ⟨point n, Set.mem_singleton _⟩
    let l : D ⟶ E := equalizer.lift k hk
    exact ⟨underlying l w, projection_underlying l w⟩
  have no_infty : OnePoint.infty ∉ Set.range (projection E) := by
    rintro ⟨z, hz⟩
    have hz' : (underlying i z).1 = OnePoint.infty :=
      (projection_underlying i z).trans hz
    have he := congrArg (fun m : E ⟶ A => (underlying m z).2) (equalizer.condition f g)
    change 0 = code (underlying i z) at he
    simpa only [code, hz', OnePoint.infty_ne_coe, if_false, Nat.zero_ne_one] using he
  apply no_infty
  have hClosed : IsClosed (Set.range (projection E)) := covering_range_closed E.property
  apply closure_minimal _ hClosed (dense_points OnePoint.infty)
  rintro _ ⟨n, rfl⟩
  exact all_points n

end OMA.CoveringEqualizer

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380555.main) := by
  intro h
  obtain ⟨hLimits, _⟩ := h OMA.CoveringEqualizer.base
  exact OMA.CoveringEqualizer.no_finite_limits hLimits
