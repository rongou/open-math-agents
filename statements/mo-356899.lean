import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.End

/-!
# Baer sum and endomorphisms

Source: https://mathoverflow.net/questions/356899
Credit: @marcusbuffett
-/

namespace OMA.S_mo_356899

open scoped BigOperators

/-- Reduction modulo three in the two extensions with middle group Z/9. -/
def reduceThree : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide) (ZMod 3)

/-- The pullback of the two quotient maps. -/
def middlePullback : Submodule ℤ (ZMod 9 × ZMod 9) where
  carrier := {x | reduceThree x.1 = reduceThree x.2}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change reduceThree a.1 = reduceThree a.2 at ha
    change reduceThree b.1 = reduceThree b.2 at hb
    change reduceThree (a.1 + b.1) = reduceThree (a.2 + b.2)
    rw [map_add, map_add, ha, hb]
  smul_mem' k a ha := by
    change reduceThree a.1 = reduceThree a.2 at ha
    change reduceThree (k • a.1) = reduceThree (k • a.2)
    rw [map_zsmul, map_zsmul, ha]

/-- In the pushout by addition, the subgroup killed is the image of the
anti-diagonal of the kernel. Reversing the second injection replaces it
by the diagonal. -/
def killedInBaerSum (reverseSecond : Bool) : Submodule ℤ middlePullback where
  carrier := {x | reduceThree x.val.1 = 0 ∧
    x.val.2 = if reverseSecond then x.val.1 else -x.val.1}
  zero_mem' := by cases reverseSecond <;> simp [add_comm]
  add_mem' {a b} ha hb := by
    change (_ = 0 ∧ _) at ha hb
    change reduceThree (a.val.1 + b.val.1) = 0 ∧
      a.val.2 + b.val.2 = if reverseSecond then a.val.1 + b.val.1 else -(a.val.1 + b.val.1)
    refine ⟨by rw [map_add, ha.1, hb.1, add_zero], ?_⟩
    rw [ha.2, hb.2]
    cases reverseSecond <;> simp [add_comm]
  smul_mem' k a ha := by
    change (_ = 0 ∧ _) at ha
    change reduceThree (k • a.val.1) = 0 ∧
      k • a.val.2 = if reverseSecond then k • a.val.1 else -(k • a.val.1)
    refine ⟨by rw [map_zsmul, ha.1, smul_zero], ?_⟩
    rw [ha.2]
    cases reverseSecond <;> simp [add_comm]

/-- The Baer sums of the same two middle groups with equal or opposite
injections can have nonisomorphic endomorphism rings. Both extensions use
the kernel of reduction as the left group, Z/9 as the middle group and
Z/3 as the right group. -/
theorem main :
    ¬ Nonempty
      (Module.End ℤ (middlePullback ⧸ killedInBaerSum false) ≃+*
       Module.End ℤ (middlePullback ⧸ killedInBaerSum true)) := by
  sorry

end OMA.S_mo_356899
