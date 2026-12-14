import Mathlib

/-!
# Nonunits in all but finitely many maximal right ideals

Source: https://mathoverflow.net/questions/231256
Credit: @harryxo

The question asks for consequences of requiring every nonzero nonunit of a
possibly noncommutative Noetherian domain to lie in all but finitely many
maximal right ideals. It asks specifically how this relates to finiteness of
the set of maximal right ideals. The two conditions are equivalent.

Formalization notes:
* Noetherianity is imposed on both sides of the domain.
* A maximal right ideal of `R` is a maximal left ideal of the opposite ring.
  Elements are likewise taken in the opposite ring, where zero and units
  correspond to zero and units of `R`.
* For each nonzero nonunit, the exceptional set is the set of maximal right
  ideals that omit that element.
-/

namespace OMA.S_mo_231256

theorem main : ∀ (R : Type) [Ring R] [IsDomain R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∀ a : Rᵐᵒᵖ, a ≠ 0 → ¬ IsUnit a →
      {I : Ideal Rᵐᵒᵖ | I.IsMaximal ∧ a ∉ I}.Finite) ↔
    {I : Ideal Rᵐᵒᵖ | I.IsMaximal}.Finite := by
  sorry

end OMA.S_mo_231256
