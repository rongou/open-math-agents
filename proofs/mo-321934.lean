import OMAStatements.S_mo_321934
import Mathlib

-- Problem: mo-321934
-- Upstream: https://mathoverflow.net/questions/321934
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_321934

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

theorem finiteClosedPoints {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (S : Set X) (hS : S.Finite) (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X),
      IsClosedImmersion i ∧ AlgebraicGeometry.IsReduced Z ∧
      Set.range i = S ∧
      (∀ U : X.affineOpens, (RingHom.ker (i.app U.1).hom).FG) ∧
      (letI : Algebra k Γ(Z, ⊤) :=
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (i ≫ f).appTop).hom.toAlgebra
       Module.finrank k Γ(Z, ⊤) = Nat.card ↥S) := by
  classical
  let K := CommRingCat.of k
  let : Fintype S := hS.fintype
  let g : S → Scheme.{u} := fun _ ↦ Spec K
  let a (s : S) : g s ⟶ X := pointOfClosedPoint f s.1 (hclosed _ s.2)
  let Z := ∐ g
  let i : Z ⟶ X := Sigma.desc a
  have ha (s : S) (x : g s) : i (Sigma.ι g s x) = s.1 := by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    exact pointOfClosedPoint_apply f _ _ x
  have hr : Set.range i = S := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨s, y⟩, rfl⟩ := (sigmaMk g).surjective z
      rw [sigmaMk_mk, ha]
      exact s.2
    · intro hx
      exact ⟨Sigma.ι g ⟨x, hx⟩ (IsLocalRing.closedPoint k), ha ⟨x, hx⟩ _⟩
  have hι : IsClosedImmersion i := by
    refine { toSurjectiveOnStalks := ?_, isClosedEmbedding := ?_ }
    · constructor
      intro z
      obtain ⟨⟨s, y⟩, rfl⟩ := (sigmaMk g).surjective z
      rw [sigmaMk_mk]
      have hclosedA : IsClosedImmersion (a s) := by
        dsimp [a, pointOfClosedPoint]
        have := (isClosed_singleton_iff_isClosedImmersion (x := s.1)).mp (hclosed _ s.2)
        infer_instance
      have hcomp : Function.Surjective (((Sigma.ι g s) ≫ i).stalkMap y) := by
        rw [Sigma.ι_desc]
        exact (a s).stalkMap_surjective y
      rw [Scheme.Hom.stalkMap_comp] at hcomp
      change Function.Surjective
        (((Sigma.ι g s).stalkMap y) ∘ (i.stalkMap (Sigma.ι g s y))) at hcomp
      exact hcomp.of_comp_left (ConcreteCategory.bijective_of_isIso ((Sigma.ι g s).stalkMap y)).1
    · refine IsClosedEmbedding.of_continuous_injective_isClosedMap i.continuous ?_ ?_
      · intro z w h
        obtain ⟨⟨s, x⟩, rfl⟩ := (sigmaMk g).surjective z
        obtain ⟨⟨t, y⟩, rfl⟩ := (sigmaMk g).surjective w
        rw [sigmaMk_mk, sigmaMk_mk, ha, ha] at h
        obtain rfl : s = t := Subtype.ext h
        have : Subsingleton (g s) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
        rw [Subsingleton.elim x y]
      · intro T _
        have hsub : i '' T ⊆ S := hr ▸ Set.image_subset_range i T
        have hfinite := hS.subset hsub
        have he : (⋃ x ∈ i '' T, ({x} : Set X)) = i '' T := by ext x; simp [eq_comm]
        rw [← he]
        exact hfinite.isClosed_biUnion (fun x hx ↦ hclosed x (hsub hx))
  let P := CommRingCat.of (S → k)
  let p : Z ⟶ Spec P := sigmaSpec (fun _ : S ↦ K)
  have hp : IsIso p := inferInstanceAs (IsIso (sigmaSpec fun _ : S ↦ K))
  have hred : AlgebraicGeometry.IsReduced Z := isReduced_of_isOpenImmersion p
  let diag : K ⟶ P := CommRingCat.ofHom (algebraMap k (S → k))
  have hf : i ≫ f = p ≫ Spec.map diag := by
    apply Sigma.hom_ext
    intro s
    rw [← Category.assoc, Sigma.ι_desc, ← Category.assoc, ι_sigmaSpec, ← Spec.map_comp]
    have he : diag ≫ CommRingCat.ofHom (Pi.evalRingHom (fun _ : S ↦ k) s) = 𝟙 K := by
      ext r
      rfl
    rw [he, Spec.map_id]
    exact pointOfClosedPoint_comp f _ _
  refine ⟨Z, i, hι, hred, hr, ?_, ?_⟩
  · intro U
    have := LocallyOfFiniteType.isLocallyNoetherian f
    let : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
    exact IsNoetherian.noetherian _
  · let : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso K).inv ≫ (i ≫ f).appTop).hom.toAlgebra
    have : IsIso p.appTop := inferInstanceAs (IsIso (Scheme.Γ.map p.op))
    let e : P ≅ Γ(Z, ⊤) := (Scheme.ΓSpecIso P).symm ≪≫ asIso p.appTop
    have he : diag ≫ e.hom = (Scheme.ΓSpecIso K).inv ≫ (i ≫ f).appTop := by
      change diag ≫ ((Scheme.ΓSpecIso P).inv ≫ p.appTop) = _
      rw [hf, Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality,
        Category.assoc]
    let E : (S → k) ≃ₐ[k] Γ(Z, ⊤) := AlgEquiv.ofRingEquiv
      (f := e.commRingCatIsoToRingEquiv) (fun r ↦ congrArg (fun m : K ⟶ Γ(Z, ⊤) ↦ m r) he)
    rw [← E.toLinearEquiv.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

end OMA.Aux_mo_321934

theorem OMA.solution : type_of% @OMA.S_mo_321934.main := by
  intro k _ _ X C D f _ c d _ _ hfinite hclosed
  exact OMA.Aux_mo_321934.finiteClosedPoints f _ hfinite hclosed
