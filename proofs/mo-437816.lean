import OMAStatements.S_mo_437816

open OMA.S_mo_437816

namespace OMA.P_mo_437816
open CategoryTheory

theorem key.{u, w} (α : Type w) (e : Ana.{u} ≌ Discrete α) : False := by
  let x0 : Ana.{u} := ⟨PUnit, ⟨PUnit.unit⟩, fun _ => false, fun _ _ => le_refl _⟩
  let x1 : Ana.{u} := ⟨PUnit, ⟨PUnit.unit⟩, fun _ => true, fun _ _ => le_refl _⟩
  let f : x0 ⟶ x1 := show Trans x0 x1 from ⟨PUnit.unit, fun _ _ => by simp [x0, x1]⟩
  have h := Discrete.eq_of_hom (e.functor.map f)
  let g : e.functor.obj x1 ⟶ e.functor.obj x0 := eqToHom (Discrete.ext h.symm)
  let g' : x1 ⟶ x0 := e.fullyFaithfulFunctor.preimage g
  have hc := Trans.component (a := x1) (b := x0) g' PUnit.unit PUnit.unit
  simp [x0, x1] at hc
  exact absurd hc (by decide)

end OMA.P_mo_437816

theorem OMA.solution : type_of% @OMA.S_mo_437816.main := by
  rintro ⟨C, cat, a, b, ⟨e⟩⟩
  exact OMA.P_mo_437816.key _ e
