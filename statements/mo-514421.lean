import Mathlib

/-!
# MathOverflow 514421

Source: https://mathoverflow.net/questions/514421

Let `f : X → Y` be a morphism of schemes such that the pullback functor
`f* : QCoh(O_Y) → QCoh(O_X)` is exact. Does this imply that `f` is flat?

(Exactness of pullback on all `O`-modules is known to imply flatness;
the question is about the restriction to quasi-coherent modules, without
a quasi-separatedness hypothesis on `Y`.)
-/

open AlgebraicGeometry CategoryTheory
open Scheme.Modules

namespace OMA.S_mo_514421

theorem main :
    ∀ {X Y : Scheme} (f : X ⟶ Y),
      (∀ (S : ShortComplex Y.Modules),
        S.X₁.IsQuasicoherent →
          S.X₂.IsQuasicoherent →
            S.X₃.IsQuasicoherent →
              S.Exact → (S.map (pullback f)).Exact) →
      Flat f := by
  sorry

end OMA.S_mo_514421
