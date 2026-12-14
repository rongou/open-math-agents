import Mathlib

/-!
# Finitely presented flat modules descend along faithfully flat ring maps

Source: https://mathoverflow.net/questions/256923 (Elementary question: Sheaf on quotient is
locally free), comments by abx. The first says that for a flat surjective morphism
`p : X → Y`, a coherent sheaf `F` on `Y` with `p^* F` locally free is itself locally free. A
later comment reduces this to the affine case: an `R`-module `M` is finitely presented and
flat iff its sheaf on `Spec R` is locally free of finite rank, and for `R → S` faithfully flat
each of these properties holds for `M` over `R` iff it holds for `S ⊗_R M` over `S`.

This file states that affine claim: for a faithfully flat `R`-algebra `S` (commutative rings)
and an `R`-module `M`, `M` is finitely presented and flat over `R` iff `S ⊗[R] M` is finitely
presented and flat over `S`. Conventions: `Module.FaithfullyFlat`, `Module.FinitePresentation`
and `Module.Flat` from Mathlib.

Credit: @yhay81

Not stated: the scheme-level statement for flat surjective morphisms and coherent sheaves,
the identification of finitely presented flat modules with locally free sheaves of finite
rank, and the question's own setting of principal bundles.
-/

namespace OMA.S_mo_256923

open TensorProduct

theorem main : ∀ (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M],
    (Module.FinitePresentation R M ∧ Module.Flat R M) ↔
      (Module.FinitePresentation S (S ⊗[R] M) ∧ Module.Flat S (S ⊗[R] M)) := by
  sorry

end OMA.S_mo_256923
