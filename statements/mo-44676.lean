import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Adjoint functors preserving injective and projective objects

Source: https://mathoverflow.net/questions/44676 (comments on the question by Leonid)

Comments on the question note that a right adjoint functor `F_*` preserves injective
objects whenever its left adjoint `F^*` is exact (in particular, preserves monomorphisms).

We formalize this categorical principle together with its dual: for any adjunction
`adj : L ⊣ R` between small categories `C` and `D`:
1. If `L` preserves monomorphisms (`L.PreservesMonomorphisms`), then `R` preserves
   injective objects (`Injective X → Injective (R.obj X)`).
2. Dually, if `R` preserves epimorphisms (`R.PreservesEpimorphisms`), then `L` preserves
   projective objects (`Projective X → Projective (L.obj X)`).

Conventions: `CategoryTheory.SmallCategory`, `CategoryTheory.Adjunction`,
`CategoryTheory.Injective`, `CategoryTheory.Projective`, `Functor.PreservesMonomorphisms`,
and `Functor.PreservesEpimorphisms` from Mathlib.

Credit: @yhay81

Not stated: étale cohomology of regular local rings, henselian rings, Artin's theorem on
good covers, and comparison with profinite group cohomology.
-/

open CategoryTheory

namespace OMA.S_mo_44676

theorem main :
    (∀ (C D : Type) [SmallCategory C] [SmallCategory D] (L : C ⥤ D) (R : D ⥤ C),
      (L ⊣ R) → L.PreservesMonomorphisms →
      ∀ X : D, Injective X → Injective (R.obj X)) ∧
    (∀ (C D : Type) [SmallCategory C] [SmallCategory D] (L : C ⥤ D) (R : D ⥤ C),
      (L ⊣ R) → R.PreservesEpimorphisms →
      ∀ X : C, Projective X → Projective (L.obj X)) := by
  sorry

end OMA.S_mo_44676
