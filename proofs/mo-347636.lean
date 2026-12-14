import OMAStatements.S_mo_347636
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.NatIso

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_347636.main := by
  intro C _ F σ hwp hiso
  have : ∀ X : C, IsIso (σ.app (F.obj X)) := hiso
  let μ : F ⋙ F ⟶ F :=
    { app := fun X => inv (σ.app (F.obj X))
      naturality := fun X Y f => by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        have hnat := σ.naturality (F.map f)
        simpa using hnat.symm }
  have hμ_iso : IsIso μ := NatIso.isIso_of_isIso_app μ
  let M : CategoryTheory.Monad C :=
    { toFunctor := F
      η := σ
      μ := μ
      assoc := fun X => by
        change F.map (inv (σ.app (F.obj X))) ≫ inv (σ.app (F.obj X)) =
          inv (σ.app (F.obj (F.obj X))) ≫ inv (σ.app (F.obj X))
        congr 1
        apply IsIso.eq_inv_of_inv_hom_id
        rw [hwp (F.obj X), ← F.map_comp, IsIso.inv_hom_id, F.map_id]
      left_unit := fun X => by
        change σ.app (F.obj X) ≫ inv (σ.app (F.obj X)) = 𝟙 (F.obj X)
        exact IsIso.hom_inv_id _
      right_unit := fun X => by
        change F.map (σ.app X) ≫ inv (σ.app (F.obj X)) = 𝟙 (F.obj X)
        rw [← hwp X]
        exact IsIso.hom_inv_id _ }
  exact ⟨M, rfl, rfl, hμ_iso⟩
