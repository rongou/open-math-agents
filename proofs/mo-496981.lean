import OMAStatements.S_mo_496981
import Mathlib
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_496981.main := by
  intro C _ G _ _ _ identify
  let K := Subgroup.connectedComponentOfOne G
  refine ⟨fun X Y f => ∃ (h : X = Y) (a : Aut X), identify X a ∈ K ∧ f = a.hom ≫ eqToHom h, fun X => ⟨rfl, 1, by simp, by simp <;> rfl⟩, ?_, ?_, fun X a => ⟨fun ⟨_, b, hb, hab⟩ => ?_, fun ha => ⟨rfl, a, ha, by simp⟩⟩⟩
  · rintro X Y Z f g ⟨rfl, a, ha, rfl⟩ ⟨rfl, b, hb, rfl⟩
    exact ⟨rfl, b * a, by simpa using K.mul_mem hb ha, by simp <;> rfl⟩
  · rintro X Y f ⟨rfl, a, ha, rfl⟩
    exact ⟨rfl, a⁻¹, by simpa using K.inv_mem ha, by simp; exact IsIso.inv_eq_of_hom_inv_id a.hom_inv_id⟩
  rwa [show a = b from Iso.ext (by simpa using hab)]
