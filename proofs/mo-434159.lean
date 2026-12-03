import OMAStatements.S_mo_434159
import Mathlib

open OMA.S_mo_434159
private def witnesses {A B : Type*} (R : A → B → Prop) (x : Faces R) : Faces (fun b a => R a b) :=
  ⟨{b | ∀ a ∈ x.val, R a b}, x.property.2, by
    obtain ⟨a, ha⟩ := x.property.1
    exact ⟨a, fun b hb => hb a ha⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_434159.main := by
  intro A B _ _ R
  let f : Faces R →o (Faces (fun b a => R a b))ᵒᵈ :=
    ⟨witnesses R, fun _ _ h _ hb a ha => hb a (h ha)⟩
  let g : (Faces (fun b a => R a b))ᵒᵈ →o Faces R :=
    ⟨witnesses (fun b a => R a b), fun _ _ h _ ha b hb => ha b (h hb)⟩
  exact ⟨f, g, fun _ _ ha _ hb => hb _ ha, fun _ _ hb _ ha => ha _ hb⟩
