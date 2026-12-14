import Mathlib.GroupTheory.Abelianization.Defs

/-! # Universal property of the abelianization of a group
Source: https://mathoverflow.net/questions/441174 (question body)

For any group `G` and commutative group `A`, precomposition with the canonical map
`Abelianization.of : G →* Abelianization G` induces a bijection between group
homomorphisms `Abelianization G →* A` and group homomorphisms `G →* A`.

Credit: @yhay81

This formalizes the remark in the question body that the abelianization of a group
controls all homomorphisms to abelian groups; it does not address the question's
main problem of describing the maximal abelian subgroups of absolute Galois groups
of local or global fields.
-/

namespace OMA.S_mo_441174

theorem main :
    ∀ (G A : Type) [Group G] [CommGroup A],
      Function.Bijective
        (fun φ : Abelianization G →* A => φ.comp (Abelianization.of : G →* Abelianization G)) := by
  sorry

end OMA.S_mo_441174
