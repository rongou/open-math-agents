import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# A conservative localization functor is an equivalence of categories

Source: https://mathoverflow.net/questions/358665 (question body).

In setting up an orthogonal factorization system on categories consisting of localizations (left
adjoints whose right adjoint is fully faithful) and embeddings (conservative functors, i.e.,
functors reflecting isomorphisms), the overlap of the two classes consists of equivalences: any
functor that is both a localization and conservative is an equivalence of categories.

This formalization states this categorical fact for small categories `C` and `D`: given an
adjunction `adj : F ⊣ G` where `G` is full and faithful and `F` reflects isomorphisms, `F` is an
equivalence (`F.IsEquivalence`).

Credit: @yhay81

Not stated here: the main question on whether every domain in `PrSt^{L,⊗}` embeds into a field,
and the `∞`-categorical symmetric monoidal context.
-/

namespace OMA.S_mo_358665

open CategoryTheory

/-- If `adj : F ⊣ G` is an adjunction between small categories where `G` is full and faithful
and `F` reflects isomorphisms, then `F` is an equivalence of categories. -/
theorem main :
    ∀ {C D : Type} [SmallCategory C] [SmallCategory D] {F : C ⥤ D} {G : D ⥤ C}
      (_adj : F ⊣ G), G.Full → G.Faithful → F.ReflectsIsomorphisms → F.IsEquivalence := by
  sorry

end OMA.S_mo_358665
