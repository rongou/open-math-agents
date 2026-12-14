import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The forgetful functor from modules to types preserves kernels (limits) but not cokernels

Source: https://mathoverflow.net/questions/321785 (question body)

The question asks whether kernels and cokernels (along with intermediate extension) commute
with a forgetful functor. As a concrete algebraic analogue, we formalize the behavior of
the forgetful functor `forget (ModuleCat.{0} R) : ModuleCat.{0} R ⥤ Type`:
1. For every ring `R`, `forget (ModuleCat.{0} R)` preserves all small limits, and in
   particular preserves kernels (`Limits.PreservesLimit (Limits.parallelPair f 0)` for
   every morphism `f : M ⟶ N`).
2. In contrast, for `R = ℤ`, `forget (ModuleCat.{0} ℤ)` does not preserve all cokernels:
   for `M = ModuleCat.of ℤ ℤ` and `f = (2 : ℤ) • 𝟙 M`,
   `¬ Limits.PreservesColimit (Limits.parallelPair f 0) (forget (ModuleCat.{0} ℤ))`.

Conventions: `ModuleCat.{0}`, `forget`, `Limits.PreservesLimitsOfSize`,
`Limits.PreservesLimit`, `Limits.PreservesColimit`, and `Limits.parallelPair` from Mathlib.

Credit: @yhay81

Not stated: equivariant derived categories `D^b_G(X)`, perverse sheaves `Perv_G(X)`,
intermediate extension functors, and intersection homology of toric varieties.
-/

open CategoryTheory Limits

namespace OMA.S_mo_321785

theorem main :
    (∀ (R : Type) [Ring R],
      PreservesLimitsOfSize.{0, 0} (forget (ModuleCat.{0} R)) ∧
      ∀ (M N : ModuleCat.{0} R) (f : M ⟶ N),
        PreservesLimit (parallelPair f 0) (forget (ModuleCat.{0} R))) ∧
    (∃ (M : ModuleCat.{0} ℤ) (f : M ⟶ M),
      ¬ PreservesColimit (parallelPair f 0) (forget (ModuleCat.{0} ℤ))) := by
  sorry

end OMA.S_mo_321785
