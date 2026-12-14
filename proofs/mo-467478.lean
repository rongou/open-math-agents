import OMAStatements.S_mo_467478
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_467478.main := fun k _ _ => by
  refine ⟨⟨.polynomial k, .polynomial k k⟩, fun h => ?_⟩
  let := (evalRingHom (X : k[X])).toAlgebra
  have : Module.Flat k[X][X] k[X] := h.flat
  have hs := IsSMulRegular.of_flat (S := k[X]) (x := (X - C X : k[X][X])) fun a b e => mul_left_cancel₀ (X_sub_C_ne_zero _) e
  exact one_ne_zero (hs (by simp [RingHom.algebraMap_toAlgebra]) : (1 : k[X]) = 0)
