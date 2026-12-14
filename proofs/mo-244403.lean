import OMAStatements.S_mo_244403

open OMA.S_mo_244403

namespace OMA.P_mo_244403

open CategoryTheory CategoryTheory.PreGaloisCategory

universe u v w

variable {C : Type u} [Category.{v} C] [GaloisCategory C]

lemma isIso_of_closed (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (X : C) [IsConnected X]
    (hc : ∀ (Y : C) [IsConnected Y] (f : Y ⟶ X) [Epi f], ∃ s : X ⟶ Y, s ≫ f = 𝟙 X)
    (A : C) [IsConnected A] (f : A ⟶ X) : IsIso f := by
  haveI : Epi f := epi_of_nonempty_of_isConnected F f
  obtain ⟨s, hs⟩ := hc A f
  haveI : Epi s := epi_of_nonempty_of_isConnected F s
  haveI : IsSplitMono s := IsSplitMono.mk' ⟨f, hs⟩
  haveI : IsIso s := isIso_of_epi_of_isSplitMono s
  have hf : f = inv s := by
    rw [← cancel_epi s, hs, IsIso.hom_inv_id]
  rw [hf]
  infer_instance

lemma isGalois_of_iso (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {A X : C} [IsGalois A]
    [IsConnected X] (g : A ⟶ X) [IsIso g] : IsGalois X := by
  rw [isGalois_iff_pretransitive F]
  refine ⟨fun x y => ?_⟩
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut A) (F.map (inv g) x) (F.map (inv g) y)
  have hσ' : F.map σ.hom (F.map (inv g) x) = F.map (inv g) y := hσ
  refine ⟨(asIso g).symm ≪≫ σ ≪≫ asIso g, ?_⟩
  change F.map (inv g ≫ σ.hom ≫ g) x = y
  rw [Functor.map_comp, Functor.map_comp, FintypeCat.comp_apply, FintypeCat.comp_apply, hσ',
    ← FintypeCat.comp_apply, ← Functor.map_comp, IsIso.inv_hom_id, F.map_id]
  first | rfl | simp

lemma main' (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (X : C) [IsConnected X] :
    ((∀ (Y : C) [IsConnected Y] (f : Y ⟶ X) [Epi f], ∃ s : X ⟶ Y, s ≫ f = 𝟙 X) ↔
      ∀ (A : C) [IsGalois A] (f : A ⟶ X), IsIso f) ∧
    ((∀ (Y : C) [IsConnected Y] (f : Y ⟶ X) [Epi f], ∃ s : X ⟶ Y, s ≫ f = 𝟙 X) →
      IsGalois X) := by
  refine ⟨⟨fun hc A _ f => isIso_of_closed F X hc A f, fun h Y _ f _ => ?_⟩, fun hc => ?_⟩
  · obtain ⟨A, g, hA⟩ := exists_hom_from_galois_of_connected F Y
    haveI := hA
    haveI := h A (g ≫ f)
    exact ⟨inv (g ≫ f) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  · obtain ⟨A, g, hA⟩ := exists_hom_from_galois_of_connected F X
    haveI := hA
    haveI := isIso_of_closed F X hc A g
    exact isGalois_of_iso F g

end OMA.P_mo_244403

theorem OMA.solution : type_of% @OMA.S_mo_244403.main := by
  intro C _ _ X _
  exact OMA.P_mo_244403.main' (CategoryTheory.PreGaloisCategory.GaloisCategory.getFiberFunctor C) X
