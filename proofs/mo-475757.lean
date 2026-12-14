import OMAStatements.S_mo_475757
import Mathlib

open CategoryTheory MonoidalCategory MonoidalClosed in
theorem OMA.solution : type_of% @OMA.S_mo_475757.main := by
  intro C _ _ _ D _ _ _ F _ X Y
  apply uncurry_injective
  simp only [OMA.S_mo_475757.dualToHom, OMA.S_mo_475757.homComparison,
    OMA.S_mo_475757.dualComparison]
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_natural_left,
    uncurry_curry]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, whiskerLeft_curry_ihom_ev_app]
  rw [F.map_comp, Functor.LaxMonoidal.associativity_inv_assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← uncurry_eq, uncurry_natural_right, uncurry_curry]
  simp only [F.map_comp, Functor.Monoidal.map_leftUnitor, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc]
  erw [Functor.Monoidal.μ_δ_assoc]
  simp
