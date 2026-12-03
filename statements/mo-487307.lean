import Mathlib

/-!
# A fixed-point-free transformation with a nonfree action on L∞

Source: https://mathoverflow.net/questions/487307

The question asks for a nonseparable measure space with a bimeasurable bijection
that preserves null sets in both directions, has a null fixed-point set, and
induces a nonfree automorphism of the complex algebra L∞.

Formalization notes:
* The source defines separability by a countable family of measurable sets
  separating points. This is `MeasurableSpace.CountablySeparated`.
* A `MeasurableEquiv` represents the bimeasurable bijection. The equivalence
  of the two null-set conditions is imposed on every measurable set.
* The source comments clarify the need for measurability of the fixed-point
  set. We require it explicitly for the example.
* `Lp ℂ ∞ μ` represents L∞. The source defines freeness using multiplication
  and pullback by the inverse. Its failure is the existence of a nonzero
  `f` for which the pointwise products agree almost everywhere for each `g`.
  This expresses equality of the products as L∞ classes.
* A disproof of `main` would show that no example with these properties exists.
-/

namespace OMA.S_mo_487307

open MeasureTheory Set
open scoped ENNReal

theorem main :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (μ : Measure Ω) (T : Ω ≃ᵐ Ω),
        ¬ MeasurableSpace.CountablySeparated Ω ∧
        (∀ s : Set Ω, MeasurableSet s → (μ (T ⁻¹' s) = 0 ↔ μ s = 0)) ∧
        MeasurableSet {ω | T ω = ω} ∧
        μ {ω | T ω = ω} = 0 ∧
        ∃ f : Lp ℂ ∞ μ, f ≠ 0 ∧
          ∀ g : Lp ℂ ∞ μ,
            (fun ω ↦ f ω * g ω) =ᵐ[μ] (fun ω ↦ g (T.symm ω) * f ω) := by
  sorry

end OMA.S_mo_487307
