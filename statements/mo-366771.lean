import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.PresentedGroup

/-!
# The kernels of two extra-special quotients of a surface braid group

Source: https://mathoverflow.net/questions/366771
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The domain is the presented group B from the post, including the
relation z^2 = 1. The targets are G(32,49) and G(32,50). The
images of the nine generators determine the two epimorphisms.
-/

namespace OMA.S_mo_366771

/-- The commutator convention in the source. -/
def commutator {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

/-- Relators of B in generator order r11, t11, r12, t12, r21, t21, r22, t22, z. -/
def sourceRelations : Set (FreeGroup (Fin 9)) :=
  let r11 := FreeGroup.of (0 : Fin 9)
  let t11 := FreeGroup.of (1 : Fin 9)
  let r12 := FreeGroup.of (2 : Fin 9)
  let t12 := FreeGroup.of (3 : Fin 9)
  let r21 := FreeGroup.of (4 : Fin 9)
  let t21 := FreeGroup.of (5 : Fin 9)
  let r22 := FreeGroup.of (6 : Fin 9)
  let t22 := FreeGroup.of (7 : Fin 9)
  let z := FreeGroup.of (8 : Fin 9)
  let c := @commutator (FreeGroup (Fin 9)) _
  {w | w ∈ [
    z ^ 2,
    c r12⁻¹ t12⁻¹ * t12⁻¹ * c r11⁻¹ t11⁻¹ * t12 * z⁻¹,
    c r21⁻¹ t21 * t21 * c r22⁻¹ t22 * t21⁻¹ * z,
    c r11 r22,
    c r11 r21,
    c r11 t22,
    c r11 t21 * z,
    c r11 z * (c r21⁻¹ z)⁻¹,
    c r12 r22,
    c r12 r21 * (z⁻¹ * r21 * r22⁻¹ * z * r22 * r21⁻¹)⁻¹,
    c r12 t22 * z,
    c r12 t21 * (c z⁻¹ t21)⁻¹,
    c r12 z * (c r22⁻¹ z)⁻¹,
    c t11 r22,
    c t11 r21 * (t21⁻¹ * z * t21)⁻¹,
    c t11 t22,
    c t11 t21 * (c t21⁻¹ z)⁻¹,
    c t11 z * (c t21⁻¹ z)⁻¹,
    c t12 r22 * (t22⁻¹ * z * t22)⁻¹,
    c t12 r21 * (c t22⁻¹ z)⁻¹,
    c t12 t22 * (c t22⁻¹ z)⁻¹,
    c t12 t21 * (t22⁻¹ * z * t22 * z⁻¹ * t21 * z * t22⁻¹ * z⁻¹ * t22 * t21⁻¹)⁻¹,
    c t12 z * (c t22⁻¹ z)⁻¹]}

/-- The extra-special presentations in generator order r1, t1, r2, t2, z. -/
def targetRelations (minusType : Bool) : Set (FreeGroup (Fin 5)) :=
  let r1 := FreeGroup.of (0 : Fin 5)
  let t1 := FreeGroup.of (1 : Fin 5)
  let r2 := FreeGroup.of (2 : Fin 5)
  let t2 := FreeGroup.of (3 : Fin 5)
  let z := FreeGroup.of (4 : Fin 5)
  let c := @commutator (FreeGroup (Fin 5)) _
  let square := if minusType then z else 1
  {w | w ∈ [
    r1 ^ 2, t1 ^ 2, r2 ^ 2 * square⁻¹, t2 ^ 2 * square⁻¹, z ^ 2,
    c r1 z, c t1 z, c r2 z, c t2 z, c r1 r2, c t1 t2,
    c r1 t1 * z, c r1 t2, c r2 t1, c r2 t2 * z]}

/-- The images of the nine generators in either target. -/
def generatorImages (minusType : Bool) : Fin 9 → PresentedGroup (targetRelations minusType) :=
  let r1 := PresentedGroup.of (0 : Fin 5)
  let t1 := PresentedGroup.of (1 : Fin 5)
  let r2 := PresentedGroup.of (2 : Fin 5)
  let t2 := PresentedGroup.of (3 : Fin 5)
  let z := PresentedGroup.of (4 : Fin 5)
  ![t2, t1, t1 * r2, r1, t2 * r1, r2, t1, t2, z]

theorem main :
    ∃ (f49 : PresentedGroup sourceRelations →* PresentedGroup (targetRelations false))
      (f50 : PresentedGroup sourceRelations →* PresentedGroup (targetRelations true)),
      Function.Surjective f49 ∧ Function.Surjective f50 ∧
      (∀ i, f49 (PresentedGroup.of i) = generatorImages false i) ∧
      (∀ i, f50 (PresentedGroup.of i) = generatorImages true i) ∧
      Nonempty (f49.ker ≃* f50.ker) := by
  sorry

end OMA.S_mo_366771
