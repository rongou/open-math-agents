import Mathlib

/-!
# MathOverflow 510143

Source: https://mathoverflow.net/questions/510143

Is the category of schemes over a commutative ring `k` well-copowered?
In other words, for every `k`-scheme `X`, is the category of epimorphisms
`X → Y` essentially small?
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_510143

theorem main :
    ∀ (k : Type) [CommRing k],
      WellPowered (Over (Spec (.of k)))ᵒᵖ := by
  sorry

end OMA.S_mo_510143
