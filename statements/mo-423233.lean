import Mathlib.RingTheory.LocalRing.Module

/-!
# Finitely presented flat modules over a local commutative ring are free

Source: https://mathoverflow.net/questions/423233 (question body).

In listing known cases where a morphism `π : X → Y` descends ampleness, the question recalls the
equivalence between being locally free and being flat of finite presentation (on stalks over a
local ring `R`, a finitely presented flat `R`-module is free, and conversely every free module is
flat).

This formalization states that over any local commutative ring `R`, a finitely presented `R`-module
`M` is flat if and only if it is free (`Module.Flat R M ↔ Module.Free R M`).

Credit: @yhay81

Not stated here: the main question on whether a universal homeomorphism descends ampleness of
invertible sheaves.
-/

namespace OMA.S_mo_423233

/-- Over a local commutative ring `R`, a finitely presented `R`-module `M` is flat if and only if
it is free. -/
theorem main :
    ∀ {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
      [Module.FinitePresentation R M],
      Module.Flat R M ↔ Module.Free R M := by
  sorry

end OMA.S_mo_423233
