import Mathlib

/-!
# The real form of the root system of a complex semisimple Lie algebra

Source: https://mathoverflow.net/questions/446100

For a finite-dimensional complex Lie algebra with nondegenerate Killing form, the roots of a
Cartan subalgebra a priori lie in a complex dual space. The theorem confirms the explanation
proposed in the question: the roots span a distinguished real subspace, the restricted root
datum is a real root system, every root is an integer combination of the simple roots of any
base, and the inverse transport of the Killing form to that real root space is a real
symmetric positive-definite bilinear form.
-/

namespace OMA.S_mo_446100

open LieAlgebra
open LieModule

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
variable (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]

/-- The real subspace of the complex weight space spanned by the roots. -/
noncomputable abbrev RealRootSpace :=
  Submodule.span ℝ (Set.range (LieAlgebra.IsKilling.rootSystem H).root)

/-- The real subspace of the Cartan subalgebra spanned by the coroots. -/
noncomputable abbrev RealCorootSpace :=
  Submodule.span ℝ (Set.range (LieAlgebra.IsKilling.rootSystem H).coroot)

/-- The root datum restricted to the real spans of the roots and coroots. -/
noncomputable abbrev realRootSystem :
    RootPairing H.root ℝ (RealRootSpace H) (RealCorootSpace H) :=
  (LieAlgebra.IsKilling.rootSystem H).restrictScalars ℝ

/-- The inverse transport of the real coroot form to the real root space. Since the coroot
form is the Killing form restricted to the Cartan subalgebra, this is the real dual Killing
form on the real span of the roots. -/
noncomputable def dualKillingForm :
    LinearMap.BilinForm ℝ (RealRootSpace H) :=
  (realRootSystem H).CorootForm.comp
    (realRootSystem H).flip.PolarizationEquiv.symm.toLinearMap
    (realRootSystem H).flip.PolarizationEquiv.symm.toLinearMap

theorem main :
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
      (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L],
      (realRootSystem H).IsRootSystem ∧
      Nonempty (LieAlgebra.IsKilling.rootSystem H).Base ∧
      (∀ b : (LieAlgebra.IsKilling.rootSystem H).Base, ∀ i,
        (LieAlgebra.IsKilling.rootSystem H).root i ∈
          Submodule.span ℤ ((LieAlgebra.IsKilling.rootSystem H).root '' b.support)) ∧
      (∀ x y : RealCorootSpace H,
        (((realRootSystem H).CorootForm x y : ℝ) : ℂ) =
          (killingForm ℂ L).restrict H.toSubmodule x y) ∧
      (∀ x y : RealRootSpace H,
        dualKillingForm H x y = dualKillingForm H y x) ∧
      (∀ x : RealRootSpace H, x ≠ 0 → 0 < dualKillingForm H x x) := by
  sorry

end OMA.S_mo_446100
