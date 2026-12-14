import OMAStatements.S_mo_292634
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Jacobson.Ring

open OMA.S_mo_292634

open AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_292634
end OMA.P_mo_292634

theorem OMA.solution : type_of% @OMA.S_mo_292634.main := by
  let φ : CommRingCat.of (ZMod 2) ⟶ CommRingCat.of (AlgebraicClosure (ZMod 2)) :=
    CommRingCat.ofHom (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))
  have hI : IsIntegralHom (Spec.map φ) := by
    rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hS : IsSeparated (Spec.map φ) := inferInstance
  refine ⟨_, _, Spec.map φ, inferInstance, inferInstance, ?_, ?_⟩
  · rw [ValuativeCriterion.iff]
    refine ⟨?_, IsSeparated.valuativeCriterion (Spec.map φ)⟩
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) (Spec.map φ) := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact h.1
  · intro h
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h
    have h2 : Algebra.FiniteType (ZMod 2) (AlgebraicClosure (ZMod 2)) :=
      RingHom.finiteType_algebraMap.mp h
    have h3 : Module.Finite (ZMod 2) (AlgebraicClosure (ZMod 2)) :=
      finite_of_finite_type_of_isJacobsonRing _ _
    have h4 : Finite (AlgebraicClosure (ZMod 2)) := Module.finite_of_finite (ZMod 2)
    exact not_finite (AlgebraicClosure (ZMod 2))
