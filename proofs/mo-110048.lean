import OMAStatements.S_mo_110048
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_110048.main := by
  intro C _
  have h_eqToHom_left : ∀ {t : C} {A B : Over t} (e : A = B),
      (eqToHom e).left = eqToHom (congrArg Comma.left e) := by
    rintro t A _ rfl
    simp
  have h_comp_left : ∀ {t : C} {A B D : Over t} (g : A ⟶ B) (h : B ⟶ D),
      (g ≫ h).left = g.left ≫ h.left := fun _ _ => rfl
  have h_map_id : ∀ t : C, Over.map (𝟙 t) = 𝟭 (Over t) := by
    intro t
    apply CategoryTheory.Functor.ext
    · intro X Y f
      apply Over.OverMorphism.ext
      rw [h_comp_left, h_comp_left, h_eqToHom_left, h_eqToHom_left]
      simp
    · intro X
      rcases X with ⟨l, ⟨⟨⟩⟩, h⟩
      exact congrArg (Over.mk (X := t)) (Category.comp_id h)
  have h_map_comp : ∀ {r s t : C} (α : r ⟶ s) (β : s ⟶ t),
      Over.map (α ≫ β) = Over.map α ⋙ Over.map β := by
    intro r s t α β
    apply CategoryTheory.Functor.ext
    · intro X Y f
      apply Over.OverMorphism.ext
      rw [h_comp_left, h_comp_left, h_eqToHom_left, h_eqToHom_left]
      simp
    · intro X
      rcases X with ⟨l, ⟨⟨⟩⟩, h⟩
      exact congrArg (Over.mk (X := t)) (Category.assoc h α β).symm
  let F : C ⥤ Cat.{0, 0} :=
    { obj := fun t => Cat.of (Over t)
      map := fun {s t} α => (Over.map α).toCatHom
      map_id := fun t => by
        apply Cat.Hom.ext
        exact h_map_id t
      map_comp := fun {r s t} α β => by
        apply Cat.Hom.ext
        exact h_map_comp α β }
  refine ⟨F, ?_⟩
  constructor
  intro s t α β h
  have hfun : Over.map α = Over.map β := congrArg Cat.Hom.toFunctor h
  have hobj : Over.mk (𝟙 s ≫ α) = Over.mk (𝟙 s ≫ β) :=
    congrArg (fun G : Over s ⥤ Over t => G.obj (Over.mk (𝟙 s))) hfun
  rw [Category.id_comp, Category.id_comp] at hobj
  cases hobj
  rfl
