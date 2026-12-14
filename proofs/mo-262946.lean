import OMAStatements.S_mo_262946

open scoped TensorProduct
open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262946.main) := by
  intro h
  letI : Algebra ℤ[X] ℤ := (evalRingHom (0 : ℤ)).toAlgebra
  haveI : IsScalarTower ℤ ℤ[X] ℤ := IsScalarTower.of_algebraMap_eq' (by ext; simp)
  obtain ⟨d, hd⟩ := h ℤ ℤ[X] ℤ ℤ
  have hx := hd X
  rw [show algebraMap ℤ[X] ℤ X = 0 by change eval 0 X = 0; simp,
    show d 0 = 0 by simpa using hd 0] at hx
  have e := congrArg (fun z => TensorProduct.rid ℤ[X] ℤ (LinearMap.baseChange ℤ (derivative' (R := ℤ)).liftKaehlerDifferential z)) hx
  simp only [map_zero] at e
  rw [LinearMap.baseChange_tmul (derivative' (R := ℤ)).liftKaehlerDifferential (1 : ℤ), Derivation.liftKaehlerDifferential_comp_D, derivative'_apply, derivative_X, TensorProduct.rid_tmul, one_smul] at e
  exact zero_ne_one e

