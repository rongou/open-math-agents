import OMAStatements.S_mo_424472
import Mathlib

-- Problem: mo-424472
-- Upstream: https://mathoverflow.net/questions/424472
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_424472
open OMA.S_mo_424472
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory
universe u₁ v₁ u₂ v₂ u₃ v₃ u

section
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
  {F : C ⥤ D} {G : D ⥤ E}

theorem left_hom (S : FoobarMonoidal F) (X : C) :
    S.δ (𝟙_ C) X = F.map (λ_ X).hom ≫ (λ_ (F.obj X)).inv ≫ (S.ε ▷ F.obj X) := by
  rw [← S.left_unitality, ← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]

theorem right_hom (S : FoobarMonoidal F) (X : C) :
    S.δ X (𝟙_ C) = F.map (ρ_ X).hom ≫ (ρ_ (F.obj X)).inv ≫ (F.obj X ◁ S.ε) := by
  rw [← S.right_unitality, ← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]

theorem symm_unit (S : FoobarMonoidal F) :
    (λ_ (F.obj (𝟙_ C))).inv ≫ (S.ε ▷ F.obj (𝟙_ C)) =
      (ρ_ (F.obj (𝟙_ C))).inv ≫ (F.obj (𝟙_ C) ◁ S.ε) := by
  have h : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := by
    apply (cancel_mono (ρ_ (𝟙_ C)).hom).mp
    simp only [← unitors_equal, Iso.inv_hom_id]
    rw [unitors_equal, Iso.inv_hom_id]
  rw [← S.left_unitality, ← S.right_unitality, h]

def idF (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    FoobarMonoidal (𝟭 C) where
  ε := 𝟙 _
  δ _ _ := 𝟙 _
  δ_natural_left := by intros; simp
  δ_natural_right := by intros; simp
  left_unitality := by intros; simp
  right_unitality := by intros; simp
  coassociativity := by intros; simp

theorem natural_left_assoc (S : FoobarMonoidal F) {X Y : C} (f : X ⟶ Y) (Z : C)
    {W : D} (h : F.obj Y ⊗ F.obj Z ⟶ W) :
    S.δ X Z ≫ (F.map f ▷ F.obj Z) ≫ h = F.map (f ▷ Z) ≫ S.δ Y Z ≫ h := by
  simp only [← Category.assoc, S.δ_natural_left]

theorem natural_right_assoc (S : FoobarMonoidal F) (Z : C) {X Y : C} (f : X ⟶ Y)
    {W : D} (h : F.obj Z ⊗ F.obj Y ⟶ W) :
    S.δ Z X ≫ (F.obj Z ◁ F.map f) ≫ h = F.map (Z ◁ f) ≫ S.δ Z Y ≫ h := by
  simp only [← Category.assoc, S.δ_natural_right]

def composeF (SF : FoobarMonoidal F) (SG : FoobarMonoidal G) : FoobarMonoidal (F ⋙ G) where
  ε := SG.ε ≫ G.map SF.ε
  δ X Y := G.map (SF.δ X Y) ≫ SG.δ (F.obj X) (F.obj Y)
  δ_natural_left := by
    intros
    dsimp
    rw [Category.assoc, SG.δ_natural_left, ← G.map_comp_assoc, SF.δ_natural_left,
      G.map_comp, Category.assoc]
  δ_natural_right := by
    intros
    dsimp
    rw [Category.assoc, SG.δ_natural_right, ← G.map_comp_assoc, SF.δ_natural_right,
      G.map_comp, Category.assoc]
  left_unitality X := by
    dsimp
    rw [← G.map_comp_assoc, SF.left_unitality, G.map_comp, Category.assoc,
      ← SG.δ_natural_left, ← Category.assoc, SG.left_unitality, Category.assoc,
      comp_whiskerRight]
  right_unitality X := by
    dsimp
    rw [← G.map_comp_assoc, SF.right_unitality, G.map_comp, Category.assoc,
      ← SG.δ_natural_right, ← Category.assoc, SG.right_unitality, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
  coassociativity X Y Z := by
    dsimp
    rw [comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc,
      natural_left_assoc SG, SG.coassociativity,
      ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, SF.coassociativity,
      G.map_comp, G.map_comp, Category.assoc, Category.assoc,
      MonoidalCategory.whiskerLeft_comp, natural_right_assoc SG]

theorem nat_tensor (S : FoobarMonoidal F) {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.δ X Y ≫ (F.map f ⊗ₘ F.map g) = F.map (f ⊗ₘ g) ≫ S.δ X' Y' := by
  simp only [MonoidalCategory.tensorHom_def, natural_left_assoc S, S.δ_natural_right, ← F.map_comp_assoc]

theorem toO (S : FoobarMonoidal F) [IsIso S.ε] :
    ∃ O : F.OplaxMonoidal, O.η = inv S.ε ∧ ∀ X Y, O.δ X Y = S.δ X Y := by
  let O : F.OplaxMonoidal := {
    η := inv S.ε
    δ := S.δ
    δ_natural_left := S.δ_natural_left
    δ_natural_right := S.δ_natural_right
    oplax_associativity := S.coassociativity
    oplax_left_unitality := by
      intro X
      rw [← Category.assoc, S.left_unitality, Category.assoc, ← comp_whiskerRight]
      simp
    oplax_right_unitality := by
      intro X
      rw [← Category.assoc, S.right_unitality, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      simp }
  exact ⟨O, rfl, fun _ _ => rfl⟩

theorem fromO (O : F.OplaxMonoidal) [IsIso O.η] :
    ∃ S : FoobarMonoidal F, S.ε = inv O.η ∧ ∀ X Y, S.δ X Y = O.δ X Y := by
  let S : FoobarMonoidal F := {
    ε := inv O.η
    δ := O.δ
    δ_natural_left := O.δ_natural_left
    δ_natural_right := O.δ_natural_right
    coassociativity := O.oplax_associativity
    left_unitality := by
      intro X
      rw [O.oplax_left_unitality X, Category.assoc, Category.assoc, ← comp_whiskerRight]
      simp
    right_unitality := by
      intro X
      rw [O.oplax_right_unitality X, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      simp }
  exact ⟨S, rfl, fun _ _ => rfl⟩
end

end OMA.Aux_mo_424472

namespace OMA.Aux_mo_424472
open OMA.S_mo_424472
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory
universe u₁ v₁ u₂ v₂ u₃ v₃ u
section
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
  {F₁ F₂ F₃ : C ⥤ D} {G₁ G₂ : D ⥤ E}
  {S₁ : FoobarMonoidal F₁} {S₂ : FoobarMonoidal F₂} {S₃ : FoobarMonoidal F₃}
  {T₁ : FoobarMonoidal G₁} {T₂ : FoobarMonoidal G₂}

theorem nat_id (S : FoobarMonoidal F₁) : IsFoobarNatTrans S S (𝟙 F₁) := by
  constructor
  · simp
  · intros; simp

theorem nat_comp (θ : F₁ ⟶ F₂) (η : F₂ ⟶ F₃)
    (hθ : IsFoobarNatTrans S₁ S₂ θ) (hη : IsFoobarNatTrans S₂ S₃ η) :
    IsFoobarNatTrans S₁ S₃ (θ ≫ η) := by
  constructor
  · simp only [NatTrans.comp_app, ← Category.assoc, hθ.1, hη.1]
  · intro X Y
    simp only [NatTrans.comp_app, ← tensorHom_comp_tensorHom, ← Category.assoc, hθ.2]
    rw [Category.assoc, hη.2, ← Category.assoc]

theorem nat_hcomp (U₁ : FoobarMonoidal (F₁ ⋙ G₁)) (U₂ : FoobarMonoidal (F₂ ⋙ G₂))
    (h₁ : U₁.ε = T₁.ε ≫ G₁.map S₁.ε)
    (h₂ : ∀ X Y, U₁.δ X Y = G₁.map (S₁.δ X Y) ≫ T₁.δ (F₁.obj X) (F₁.obj Y))
    (h₃ : U₂.ε = T₂.ε ≫ G₂.map S₂.ε)
    (h₄ : ∀ X Y, U₂.δ X Y = G₂.map (S₂.δ X Y) ≫ T₂.δ (F₂.obj X) (F₂.obj Y))
    (θ : F₁ ⟶ F₂) (η : G₁ ⟶ G₂)
    (hθ : IsFoobarNatTrans S₁ S₂ θ) (hη : IsFoobarNatTrans T₁ T₂ η) :
    IsFoobarNatTrans U₁ U₂ (θ ◫ η) := by
  constructor
  · rw [h₁, h₃, NatTrans.hcomp_app, Category.assoc, η.naturality_assoc,
        ← G₂.map_comp, hθ.1, ← Category.assoc, hη.1]
  · intro X Y
    simp only [h₂, h₄, NatTrans.hcomp_app, ← tensorHom_comp_tensorHom, Category.assoc]
    rw [← Category.assoc (T₁.δ _ _), hη.2, Category.assoc, η.naturality_assoc,
      nat_tensor T₂, ← G₂.map_comp_assoc, hθ.2, G₂.map_comp, Category.assoc]
end

theorem type_iso {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (F : C ⥤ Type u) (S : FoobarMonoidal F) : IsIso S.ε := by
  rw [CategoryTheory.isIso_iff_bijective]
  constructor
  · intro a b _
    exact @Subsingleton.elim PUnit inferInstance a b
  · intro x
    have h := congrArg (fun f => f x) (symm_unit S)
    change (S.ε PUnit.unit, x) = (x, S.ε PUnit.unit) at h
    exact ⟨PUnit.unit, congrArg Prod.fst h⟩

open scoped TensorProduct
theorem module_iso {k : Type u} [Field k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat k) (S : FoobarMonoidal F) (hn : S.ε ≠ 0) : IsIso S.ε := by
  let e := S.ε 1
  have he : e ≠ 0 := by
    intro hz
    apply hn
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change S.ε r = 0
    have hh : S.ε r = r • e := by
      change S.ε.hom r = r • S.ε.hom 1
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hh, hz, smul_zero]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k he
  have hspan (x : F.obj (𝟙_ C)) : x = f x • e := by
    have h := congrArg (fun g => g x) (symm_unit S)
    change e ⊗ₜ[k] x = x ⊗ₜ[k] e at h
    have h' := congrArg (fun t => TensorProduct.lid k _ (TensorProduct.map f LinearMap.id t)) h
    simpa [hf] using h'
  rw [ConcreteCategory.isIso_iff_bijective]
  have hscalar (r : k) : S.ε r = r • e := by
    change S.ε.hom r = r • S.ε.hom 1
    rw [← map_smul, smul_eq_mul, mul_one]
  constructor
  · intro a b hab
    have h := congrArg f hab
    change f (S.ε a) = f (S.ε b) at h
    simpa [hscalar, hf, smul_eq_mul] using h
  · intro x
    exact ⟨f x, (hscalar (f x)).trans (hspan x).symm⟩

theorem module_dichotomy {k : Type u} [Field k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat k) (S : FoobarMonoidal F) :
    (S.ε = 0 ∧ ∀ X : C, S.δ (𝟙_ C) X = 0 ∧ S.δ X (𝟙_ C) = 0) ∨ IsIso S.ε := by
  by_cases h : S.ε = 0
  · left
    refine ⟨h, fun X => ⟨?_, ?_⟩⟩
    · simp [left_hom, h]
    · simp [right_hom, h]
  · exact Or.inr (module_iso F S h)

noncomputable def zeroF {k : Type u} [Field k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (F : C ⥤ ModuleCat k) :
    FoobarMonoidal F where
  ε := 0
  δ _ _ := 0
  δ_natural_left := by intros; simp
  δ_natural_right := by intros; simp
  left_unitality := by intros; simp
  right_unitality := by intros; simp
  coassociativity := by intros; simp

def shiftF : FoobarMonoidal shiftOne where
  ε := ⟨by decide⟩
  δ X Y := ⟨by change X.val + Y.val + 1 ≤ X.val + 1 + (Y.val + 1); omega⟩
  δ_natural_left := by intros; rfl
  δ_natural_right := by intros; rfl
  left_unitality := by intros; rfl
  right_unitality := by intros; rfl
  coassociativity := by intros; rfl

theorem shift_sep :
    (∃ S : FoobarMonoidal shiftOne, ¬ IsIso S.ε) ∧
      IsEmpty shiftOne.LaxMonoidal ∧ IsEmpty shiftOne.OplaxMonoidal := by
  refine ⟨⟨shiftF, ?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro h
    have h' := (inv shiftF.ε).down
    change 1 ≤ 0 at h'
    omega
  · intro h
    have h' := (h.μ (𝟙_ NatAdd) (𝟙_ NatAdd)).down
    change 2 ≤ 1 at h'
    omega
  · intro h
    have h' := h.η.down
    change 1 ≤ 0 at h'
    omega
end OMA.Aux_mo_424472

open CategoryTheory
open scoped MonoidalCategory
open OMA.S_mo_424472 OMA.Aux_mo_424472 in
theorem OMA.solution : type_of% @OMA.S_mo_424472.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, shift_sep⟩
  · intro C _ _
    exact ⟨idF C, rfl, fun _ _ => rfl⟩
  · intro C _ _ D _ _ E _ _ F G SF SG
    exact ⟨composeF SF SG, rfl, fun _ _ => rfl⟩
  · intro C _ _ D _ _ E _ _ F₁ F₂ F₃ G₁ G₂ S₁ S₂ S₃ T₁ T₂ U₁ U₂ h₁ h₂ h₃ h₄
    exact ⟨nat_id S₁, fun θ η hθ hη => nat_comp θ η hθ hη,
      fun θ η hθ hη => nat_hcomp U₁ U₂ h₁ h₂ h₃ h₄ θ η hθ hη⟩
  · intro C _ _ D _ _ F S
    exact symm_unit S
  · intro C _ _ D _ _ F
    exact ⟨fun S _ => toO S, fun O _ => fromO O⟩
  · intro C _ _ F S
    exact type_iso F S
  · intro k _ C _ _ F
    exact ⟨module_dichotomy F, ⟨zeroF F, rfl, fun _ _ => rfl⟩⟩
