import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# First Term of the Lower Central and Derived Series Is the Characteristic Commutator Subgroup

Source: https://mathoverflow.net/questions/308575 (question body).
In discussing outer Galois actions on quotients of an étale fundamental group by characteristic
subgroups (specifically members of the derived series and the lower central series), the
question notes that the first member of both series is the commutator subgroup, which is
characteristic and whose quotient is the abelianization.

Conventions: for any group `G`, the lower central series is `lowerCentralSeries G`, the derived
series is `derivedSeries G`, the commutator subgroup is `commutator G`, characteristicness is
`Subgroup.Characteristic`, and the abelianization is `Abelianization G`.

Credit: @yhay81

Not stated here: lifting automorphy of Galois representations to higher nilpotent or solvable
quotients of étale fundamental groups.
-/

namespace OMA.S_mo_308575

/-- For any group `G`, the first terms of the lower central series and the derived series both
equal `commutator G`, which is characteristic in `G`, and `G ⧸ commutator G` is abelian and
isomorphic to `Abelianization G`. -/
theorem main :
    ∀ (G : Type*) [Group G],
      (⊤ : Subgroup G).lowerCentralSeries 1 = commutator G ∧
      derivedSeries G 1 = commutator G ∧
      (commutator G).Characteristic ∧
      (∀ x y : G ⧸ commutator G, x * y = y * x) ∧
      Nonempty ((G ⧸ commutator G) ≃* Abelianization G) := by
  sorry

end OMA.S_mo_308575
