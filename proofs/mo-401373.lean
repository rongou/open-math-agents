import OMAStatements.S_mo_401373
import Mathlib.RingTheory.Bialgebra.Convolution

open OMA.S_mo_401373

theorem OMA.solution : type_of% @OMA.S_mo_401373.main := by
  intro R _ H _ _ S₁ S₂ h₁ h₂
  apply WithConv.toConv_injective
  exact left_inv_eq_right_inv (a := WithConv.toConv (LinearMap.id : H →ₗ[R] H))
    (congrArg WithConv.toConv h₁) (congrArg WithConv.toConv h₂)
