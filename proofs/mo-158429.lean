import OMAStatements.S_mo_158429
import Mathlib

open OMA.S_mo_158429

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158429.main) := by
  intro h
  have : IsCyclic (ULift.{_} (Multiplicative (ZMod 2))) :=
    isCyclic_of_surjective (MulEquiv.ulift (α := Multiplicative (ZMod 2))).symm.toMonoidHom
      (MulEquiv.ulift (α := Multiplicative (ZMod 2))).symm.surjective
  have h' := congrFun (h (ULift.{_} (Multiplicative (ZMod 2))))
    (CategoryTheory.SingleObj.star Unit)
  simp only [pushforward, atlasDegree, fundamentalClass, LinearMap.coe_mk, AddHom.coe_mk] at h'
  change ((Fintype.card Unit : ℚ) /
      (Fintype.card (ULift.{_} (Multiplicative (ZMod 2))) : ℚ)) * 1 = 1 at h'
  rw [Fintype.card_ulift] at h'
  simp at h'
