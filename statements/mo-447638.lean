import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Stability of finitely generated projective modules under tensor product

Source: https://mathoverflow.net/questions/447638
Credit: @yhay81

In the discussion of symmetric monoidal categories on MO 447638 (comment 3),
the prototypical example is the category of modules over a commutative ring `R`,
whose subcategory of rigid objects is the subcategory of finitely generated
projective `R`-modules, which is stable under the tensor product `⊗[R]` (and
contains the monoidal unit `R`).

This formalizes that stability claim from comment 3 (not the broader open-ended
reference request in the question body).
-/

open scoped TensorProduct

namespace OMA.S_mo_447638

theorem main :
    ∀ (R M N : Type) [CommRing R] [AddCommGroup M] [AddCommGroup N]
      [Module R M] [Module R N]
      [Module.Finite R M] [Module.Projective R M]
      [Module.Finite R N] [Module.Projective R N],
      Module.Finite R (M ⊗[R] N) ∧ Module.Projective R (M ⊗[R] N) := by
  sorry

end OMA.S_mo_447638
