import OMAStatements.S_mo_403014
import Mathlib

-- Problem: mo-403014
-- Upstream: https://mathoverflow.net/questions/403014
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj
open CategoryTheory.MonoidalPreadditive OMA.S_mo_403014

theorem OMA.solution : type_of% @OMA.S_mo_403014.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ _ _ X Y f g
    simp [biprod.lift_desc, add_comm]
  · intro C _ _ _ _ R _ f g h
    unfold globalMul
    refine ⟨?_, by simp, ?_, ?_, ?_⟩
    · calc
        _ = (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ (𝟙_ C) ≫
            ((f ⊗ₘ g) ⊗ₘ h) ≫ μ[R] ▷ R ≫ μ[R] := by monoidal
        _ = _ := by rw [MonObj.mul_assoc]; monoidal
    · rw [mul_one_hom]
      monoidal
    · rw [add_tensor, Preadditive.add_comp, Preadditive.comp_add]
    · rw [tensor_add, Preadditive.add_comp, Preadditive.comp_add]
  · intro C _ _ _ _ _ R X Y _ f g h
    simp [biprod.lift_desc, add_tensor, tensor_add, Preadditive.add_comp]
  · intro C _ _ _ X a b hu hi
    have inter {A B D E : C} (f : A ⟶ X) (g : B ⟶ X) (h : D ⟶ X) (k : E ⟶ X) :
        (((f ⊗ₘ g) ≫ a.mul) ⊗ₘ ((h ⊗ₘ k) ≫ a.mul)) ≫ b.mul =
        tensorμ A B D E ≫ (((f ⊗ₘ h) ≫ b.mul) ⊗ₘ ((g ⊗ₘ k) ≫ b.mul)) ≫ a.mul := by
      rw [← tensorHom_comp_tensorHom_assoc, hi, tensorμ_natural_assoc,
        tensorHom_comp_tensorHom_assoc]
    have eq := inter (𝟙 X) a.one a.one (𝟙 X)
    rw [tensorHom_id, id_tensorHom, a.mul_one, a.one_mul, hu,
      b.mul_one, b.one_mul] at eq
    unfold tensorμ at eq
    rw [braiding_tensorUnit_left] at eq
    have same : a.mul = b.mul := by
      calc
        _ = ((ρ_ X).inv ⊗ₘ (λ_ X).inv) ≫ ((ρ_ X).hom ⊗ₘ (λ_ X).hom) ≫ b.mul := by
          rw [eq]
          monoidal
        _ = _ := by monoidal
    refine ⟨same, ?_⟩
    have e := inter a.one (𝟙 X) (𝟙 X) a.one
    rw [tensorHom_id, id_tensorHom, a.mul_one, a.one_mul, hu,
      b.mul_one, b.one_mul, ← same] at e
    unfold tensorμ at e
    calc
      _ = ((λ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ ((λ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ a.mul := by
        rw [e]
        monoidal
      _ = _ := by monoidal
