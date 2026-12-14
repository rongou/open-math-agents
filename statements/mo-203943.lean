import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Endomorphisms of the identity functor on `R`-modules

Source: https://mathoverflow.net/questions/203943 (question body).
The question recalls that for a ring `R`, the end of `Hom : Mod(R)^op × Mod(R) → Mod(R)`
is the ring of endonatural transformations of the identity functor on `R`-modules, and asks
for the end of the derived functors `Ext^n`.

Conventions: An endonatural transformation of the identity functor on left `R`-modules (in
`Type`) is a family of `R`-linear maps `η M : M →ₗ[R] M` commuting with all `R`-linear maps
`f : M →ₗ[R] N`. The center of `R` is `Subring.center R`. We state the canonical bijection
identifying such natural transformations with `Subring.center R` via `η ↦ η R 1` (with the
action `η M m = (η R 1) • m`).

Credit: @yhay81

Not stated: the question's main query asking for an explicit description of the end of
`Ext^n`.
-/

namespace OMA.S_mo_203943

theorem main :
    ∀ (R : Type) [Ring R],
      (∀ (η : ∀ (M : Type) [AddCommGroup M] [Module R M], M →ₗ[R] M),
        (∀ (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
            (f : M →ₗ[R] N) (m : M), η N (f m) = f (η M m)) →
        η R 1 ∈ Subring.center R ∧
        ∀ (M : Type) [AddCommGroup M] [Module R M] (m : M), η M m = (η R 1) • m) ∧
      (∀ z ∈ Subring.center R,
        ∃ (η : ∀ (M : Type) [AddCommGroup M] [Module R M], M →ₗ[R] M),
          (∀ (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
              (f : M →ₗ[R] N) (m : M), η N (f m) = f (η M m)) ∧
          η R 1 = z) := by
  sorry

end OMA.S_mo_203943
