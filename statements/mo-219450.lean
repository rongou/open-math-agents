import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.GroupWithZero.Invertible

/-!
# Dual involution on Ext^1(F, F*) via transpose on Hom(F, F*)

Source: https://mathoverflow.net/questions/219450
Credit: @yhay81

The question asks for an explicit description of the dual involution on
`Ext^1(F, F*)` for a vector bundle `F` on a smooth complex curve `X`, sending
an extension `0 -> F* -> E -> F -> 0` to its dual extension. As noted in the
first comment, under `Ext^1(F, F*) = H^1(X, Hom(F, F*))`, this involution is
induced by the transpose involution `u ↦ u^t` on `Hom(F, F*)` (where
`(u^t x) y = u y x`).

We formalize this underlying algebraic involution on `Hom_R(F, F*)` over any
commutative ring `R` in which `2` is invertible and any `R`-module `F`:
1. The transpose map `T : Hom_R(F, F*) ->ₗ[R] Hom_R(F, F*)` is an `R`-linear
   involution (`T ∘ₗ T = id`).
2. The `+1` eigenspace (symmetric bilinear forms) and `-1` eigenspace
   (skew-symmetric bilinear forms) are complementary submodules
   (`IsCompl (symSubmodule R F) (skewSubmodule R F)`).
3. Every `u : Hom_R(F, F*)` decomposes explicitly into its symmetric part
   `⅟2 • (u + T u)` and skew-symmetric part `⅟2 • (u - T u)`.
-/

namespace OMA.S_mo_219450

/-- The transpose involution `u ↦ u^t` on `Hom_R(F, F*)`, defined by
`(u^t x) y = u y x`. -/
def transposeMap (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F] :
    (F →ₗ[R] (F →ₗ[R] R)) →ₗ[R] (F →ₗ[R] (F →ₗ[R] R)) where
  toFun u :=
    { toFun := fun x =>
        { toFun := fun y => u y x
          map_add' := fun y₁ y₂ => by simp
          map_smul' := fun r y => by simp }
      map_add' := fun x₁ x₂ => by
        ext y
        simp
      map_smul' := fun r x => by
        ext y
        simp }
  map_add' u₁ u₂ := by
    ext x y
    simp
  map_smul' r u := by
    ext x y
    simp

/-- The submodule of symmetric elements (`T u = u`) in `Hom_R(F, F*)`. -/
def symSubmodule (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F] :
    Submodule R (F →ₗ[R] (F →ₗ[R] R)) where
  carrier := {u | transposeMap R F u = u}
  add_mem' {u v} hu hv := by
    change transposeMap R F (u + v) = u + v
    rw [map_add, hu, hv]
  zero_mem' := by
    change transposeMap R F 0 = 0
    exact map_zero _
  smul_mem' r {u} hu := by
    change transposeMap R F (r • u) = r • u
    rw [map_smul, hu]

/-- The submodule of skew-symmetric elements (`T u = -u`) in `Hom_R(F, F*)`. -/
def skewSubmodule (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F] :
    Submodule R (F →ₗ[R] (F →ₗ[R] R)) where
  carrier := {u | transposeMap R F u = -u}
  add_mem' {u v} hu hv := by
    change transposeMap R F (u + v) = -(u + v)
    rw [map_add, hu, hv]
    ext x y
    simp [add_comm]
  zero_mem' := by
    change transposeMap R F 0 = -0
    ext x y
    simp
  smul_mem' r {u} hu := by
    change transposeMap R F (r • u) = -(r • u)
    rw [map_smul, hu]
    ext x y
    simp

theorem main :
    ∀ (R : Type) [CommRing R] [Invertible (2 : R)]
      (F : Type) [AddCommGroup F] [Module R F],
      (transposeMap R F ∘ₗ transposeMap R F = LinearMap.id) ∧
      IsCompl (symSubmodule R F) (skewSubmodule R F) ∧
      ∀ u : F →ₗ[R] (F →ₗ[R] R),
        (⅟(2 : R) • (u + transposeMap R F u) ∈ symSubmodule R F) ∧
        (⅟(2 : R) • (u - transposeMap R F u) ∈ skewSubmodule R F) ∧
        (⅟(2 : R) • (u + transposeMap R F u) + ⅟(2 : R) • (u - transposeMap R F u) = u) := by
  sorry

end OMA.S_mo_219450
