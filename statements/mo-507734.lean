import Mathlib
/-! # Universal Hopf symmetry of fraction fields over their domains
https://mathoverflow.net/questions/507734 -/
namespace OMA.S_mo_507734
open scoped TensorProduct
open Coalgebra
structure ModuleAlgAction (R H A : Type*) [CommRing R] [Ring H] [HopfAlgebra R H] [Ring A] [Algebra R A] where
  rep : H →ₐ[R] Module.End R A
  unit_law : ∀ h, rep h 1 = counit (R := R) h • (1 : A)
  mul_law : ∀ h a b, rep h (a*b) = TensorProduct.lift (LinearMap.mul R A) (TensorProduct.map ((LinearMap.applyₗ a).comp rep.toLinearMap) ((LinearMap.applyₗ b).comp rep.toLinearMap) (comul (R := R) h))

theorem main : ∀ (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K], ∃ u : ModuleAlgAction R R K, ∀ (H : Type*) [Ring H] [HopfAlgebra R H] (v : ModuleAlgAction R H K), ∃! f : H →ₐc[R] R, ∀ h a, v.rep h a = u.rep (f h) a := by sorry
end OMA.S_mo_507734
