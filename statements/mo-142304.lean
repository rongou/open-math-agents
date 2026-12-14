import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Contravariant Hom sends right exact sequences to left exact sequences in an abelian category

Source: https://mathoverflow.net/questions/142304 (question body)

The question notes that representable functors lie in the class `L` of functors converting
every right exact sequence `A'' → A' → A → 0` into a left exact sequence
`0 → Hom(A, B) → Hom(A', B) → Hom(A'', B)`.

We formalize this for an abelian category `C`, a short complex `S : ShortComplex C`
with `S.Exact` and `Epi S.g`, and any object `B : C`:
1. Precomposition with `S.g`, `(fun h : S.X₃ ⟶ B => S.g ≫ h)`, is injective.
2. A morphism `k : S.X₂ ⟶ B` satisfies `S.f ≫ k = 0` if and only if `k` factors through
   `S.g` (i.e., `∃ h : S.X₃ ⟶ B, S.g ≫ h = k`).

Conventions: `CategoryTheory.Abelian`, `CategoryTheory.ShortComplex`,
`ShortComplex.Exact`, and `CategoryTheory.Epi` from Mathlib.

Credit: @yhay81

Not stated: Kelly's tensor product of finitely cocomplete `k`-linear categories,
orthogonality and reflectivity of `L`, and finite colimits in `L`.
-/

open CategoryTheory

namespace OMA.S_mo_142304

theorem main :
    ∀ (C : Type) [Category C] [Abelian C] (S : ShortComplex C),
      S.Exact → Epi S.g →
      ∀ B : C,
        Function.Injective (fun h : S.X₃ ⟶ B => S.g ≫ h) ∧
        (∀ k : S.X₂ ⟶ B, S.f ≫ k = 0 ↔ ∃ h : S.X₃ ⟶ B, S.g ≫ h = k) := by
  sorry

end OMA.S_mo_142304
